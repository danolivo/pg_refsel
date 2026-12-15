-- pg_refsel regression test.  Tables are small enough for ANALYZE to read
-- them whole, so estimates are deterministic.  Names follow the 1C scheme.
CREATE EXTENSION pg_refsel;
SET max_parallel_workers_per_gather = 0;

-- 16-byte references, 4-byte kind codes, all-zero "empty" reference
CREATE FUNCTION ref(i int) RETURNS bytea IMMUTABLE LANGUAGE sql
	AS $$ SELECT decode(lpad(to_hex(i), 32, '0'), 'hex') $$;
CREATE FUNCTION code(i int) RETURNS bytea IMMUTABLE LANGUAGE sql
	AS $$ SELECT decode(lpad(to_hex(i), 8, '0'), 'hex') $$;

CREATE TABLE _document1 (_idrref bytea, _number int);	-- kind 1: 50 heavy documents
INSERT INTO _document1 SELECT ref(i), i FROM generate_series(1, 50) i;
CREATE UNIQUE INDEX ON _document1 (_idrref);
CREATE TABLE _document2 (_idrref bytea PRIMARY KEY);		-- kind 2: 10000 light documents
INSERT INTO _document2 SELECT ref(100000 + i) FROM generate_series(1, 10000) i;
CREATE TABLE _reference3 (_idrref bytea);			-- no unique index: not a target
INSERT INTO _reference3 SELECT ref(i) FROM generate_series(1, 50) i;

-- a register: the recorder points to _document1 or _document2; _fld11rref
-- is a single-kind reference to _document1; _fld12 is a composite field
CREATE TABLE _accumrg10 (_recordertref bytea, _recorderrref bytea,
	_fld11rref bytea, _fld12_rtref bytea, _fld12_rrref bytea, _lineno int);
INSERT INTO _accumrg10 SELECT code(1), ref(1 + i % 50), ref(0), code(0), ref(0), i
	FROM generate_series(1, 5000) i;			-- 100 rows per _document1
INSERT INTO _accumrg10 SELECT code(1), ref(0), ref(0), code(0), ref(0), i
	FROM generate_series(1, 5000) i;			-- empty recorder of kind 1
INSERT INTO _accumrg10 SELECT code(2), ref(100001 + i % 10000), ref(0), code(0), ref(0), i
	FROM generate_series(1, 15000) i;
UPDATE _accumrg10 SET _fld11rref = ref(1 + _lineno % 50) WHERE _lineno % 5 <> 0;	-- 20% empty
UPDATE _accumrg10 SET _fld12_rtref = code(2), _fld12_rrref = ref(100001 + _lineno % 10000)
	WHERE _lineno % 10 = 1;					-- 10% point to _document2, the rest are undefined
CREATE INDEX ON _accumrg10 (_recordertref, _recorderrref);
CREATE INDEX ON _accumrg10 (_fld11rref);
CREATE STATISTICS _accumrg10_rec (mcv) ON _recordertref, _recorderrref FROM _accumrg10;
CREATE STATISTICS _accumrg10_f12 (mcv) ON _fld12_rtref, _fld12_rrref FROM _accumrg10;
VACUUM ANALYZE _document1, _document2, _reference3, _accumrg10;

-- join estimator only (the default)
SELECT refsel_attach('=(bytea,bytea)');
SELECT opr, oldrest, oldjoin, restrict_too FROM refsel_operator;

-- estimated rows of the topmost join node, and of the scan of the register
CREATE FUNCTION est(q text, OUT join_rows float8, OUT reg_rows float8) LANGUAGE plpgsql AS $$
DECLARE p jsonb;
BEGIN
	EXECUTE 'EXPLAIN (FORMAT JSON) ' || q INTO p;
	SELECT (n->>'Plan Rows')::float8 INTO join_rows
	  FROM jsonb_path_query(p, 'lax $.**') n
	 WHERE n ? 'Node Type' AND n->>'Node Type' ~ 'Join|Nested Loop' LIMIT 1;
	SELECT (n->>'Plan Rows')::float8 INTO reg_rows
	  FROM jsonb_path_query(p, 'lax $.**') n
	 WHERE n ? 'Node Type' AND n->>'Relation Name' = '_accumrg10' LIMIT 1;
END $$;

CREATE TABLE q (id int, descr text, sql text);
INSERT INTO q VALUES
 (1, 'recorder, 9 documents of kind 1',
	$$SELECT 1 FROM _document1 d JOIN _accumrg10 r ON r._recordertref = '\x00000001' AND r._recorderrref = d._idrref WHERE d._number < 10$$),
 (2, 'recorder, all documents of kind 1',
	$$SELECT 1 FROM _document1 d JOIN _accumrg10 r ON r._recordertref = '\x00000001' AND r._recorderrref = d._idrref$$),
 (3, 'EXISTS',
	$$SELECT 1 FROM _accumrg10 r WHERE r._recordertref = '\x00000001' AND EXISTS (SELECT 1 FROM _document1 d WHERE d._idrref = r._recorderrref)$$),
 (4, 'NOT EXISTS',
	$$SELECT 1 FROM _accumrg10 r WHERE r._recordertref = '\x00000001' AND NOT EXISTS (SELECT 1 FROM _document1 d WHERE d._idrref = r._recorderrref)$$),
 (5, 'recorder, no condition on its kind',
	$$SELECT 1 FROM _document1 d JOIN _accumrg10 r ON r._recorderrref = d._idrref$$),
 (6, 'contradiction: kind 2 against _document1',
	$$SELECT 1 FROM _document1 d JOIN _accumrg10 r ON r._recordertref = '\x00000002' AND r._recorderrref = d._idrref$$),
 (7, 'kind IN (1, 2)',
	$$SELECT 1 FROM _document1 d JOIN _accumrg10 r ON r._recordertref IN ('\x00000001', '\x00000002') AND r._recorderrref = d._idrref$$),
 (8, 'kind 2, 1000 documents',
	$$SELECT 1 FROM _document2 d JOIN _accumrg10 r ON r._recordertref = '\x00000002' AND r._recorderrref = d._idrref WHERE d._idrref < '\x000000000000000000000000000187a1'$$),
 (9, 'single-kind field, 20% empty',
	$$SELECT 1 FROM _document1 d JOIN _accumrg10 r ON r._fld11rref = d._idrref$$),
 (10, 'NOT EXISTS on the single-kind field',
	$$SELECT 1 FROM _accumrg10 r WHERE NOT EXISTS (SELECT 1 FROM _document1 d WHERE d._idrref = r._fld11rref)$$),
 (11, 'composite field, mostly undefined',
	$$SELECT 1 FROM _document2 d JOIN _accumrg10 r ON r._fld12_rrref = d._idrref$$),
 (12, 'constant: recorder = empty (must not change)',
	$$SELECT 1 FROM _accumrg10 r WHERE r._recorderrref = '\x00000000000000000000000000000000'$$),
 (13, 'reference = reference (must not change)',
	$$SELECT 1 FROM _accumrg10 a JOIN _accumrg10 b ON a._recorderrref = b._fld11rref WHERE a._lineno < 10$$),
 (14, 'target without a unique index (must not change)',
	$$SELECT 1 FROM _reference3 c JOIN _accumrg10 r ON r._fld11rref = c._idrref$$);

CREATE FUNCTION report() RETURNS TABLE (id int, descr text, actual bigint, est_off float8, est_on float8)
LANGUAGE plpgsql AS $$
DECLARE r record; n bigint; e1 float8; e2 float8; d1 float8; d2 float8;
BEGIN
	FOR r IN SELECT * FROM q ORDER BY q.id LOOP
		EXECUTE 'SELECT count(*) FROM (' || r.sql || ') s' INTO n;
		SET LOCAL pg_refsel.enabled = off;
		SELECT * INTO e1, d1 FROM est(r.sql);
		SET LOCAL pg_refsel.enabled = on;
		SELECT * INTO e2, d2 FROM est(r.sql);
		id := r.id; descr := r.descr; actual := n;
		est_off := coalesce(e1, d1); est_on := coalesce(e2, d2);
		RETURN NEXT;
	END LOOP;
END $$;
SELECT * FROM report();

-- parameterized scan: rows per probe of the inner index scan.  The join
-- estimator alone does not reach it.
CREATE FUNCTION per_probe() RETURNS float8 LANGUAGE plpgsql AS $$
DECLARE r float8;
BEGIN
	SET LOCAL enable_hashjoin = off;
	SET LOCAL enable_mergejoin = off;
	SELECT reg_rows INTO r FROM est((SELECT sql FROM q WHERE id = 1));
	RETURN r;
END $$;
SELECT per_probe() AS per_probe_join_only;	-- actual: 100

-- extended statistics before the restriction estimator is replaced
SELECT reg_rows FROM est($$SELECT 1 FROM _accumrg10 WHERE _recordertref = '\x00000001' AND _recorderrref = '\x00000000000000000000000000000000'$$);	-- actual: 5000

SELECT refsel_detach('=(bytea,bytea)');
SELECT refsel_attach('=(bytea,bytea)', with_restrict => true);
SELECT opr, oldrest, oldjoin, restrict_too FROM refsel_operator;
SELECT per_probe() AS per_probe_with_restrict;	-- actual: 100
-- the price: extended statistics no longer see this operator
SELECT reg_rows FROM est($$SELECT 1 FROM _accumrg10 WHERE _recordertref = '\x00000001' AND _recorderrref = '\x00000000000000000000000000000000'$$);	-- actual: 5000

-- equivalence class: r._recorderrref = k.x AND k.x = d._idrref, the document joined last
CREATE TABLE k (x bytea);
INSERT INTO k SELECT ref(i) FROM generate_series(1, 50) i;
ANALYZE k;
CREATE FUNCTION ec_est() RETURNS float8 LANGUAGE plpgsql AS $$
DECLARE r float8;
BEGIN
	SET LOCAL join_collapse_limit = 1;
	SELECT join_rows INTO r FROM est($q$SELECT 1 FROM (_accumrg10 r JOIN k ON k.x = r._recorderrref)
		JOIN _document1 d ON d._idrref = k.x WHERE r._recordertref = '\x00000001' AND d._number < 10$q$);
	RETURN r;
END $$;
SELECT count(*) AS actual FROM (_accumrg10 r JOIN k ON k.x = r._recorderrref)
	JOIN _document1 d ON d._idrref = k.x WHERE r._recordertref = '\x00000001' AND d._number < 10;
SET pg_refsel.enabled = off;
SELECT ec_est() AS ec_off;
SET pg_refsel.enabled = on;
SELECT ec_est() AS ec_on;

-- targets in a separated configuration and after restructuring
CREATE TABLE _document4 (_fld1 numeric, _idrref bytea);		-- UNIQUE (separator, id)
INSERT INTO _document4 SELECT 0, ref(200000 + i) FROM generate_series(1, 20) i;
CREATE UNIQUE INDEX ON _document4 (_fld1, _idrref);
CREATE TABLE _document5x1 (_idrref bytea PRIMARY KEY);		-- restructured: kind 5
INSERT INTO _document5x1 SELECT ref(300000 + i) FROM generate_series(1, 20) i;
CREATE TABLE _document6 (_fld1 numeric, _idrref bytea);		-- two separator values: not a target
INSERT INTO _document6 SELECT i % 2, ref(400000 + i) FROM generate_series(1, 20) i;
CREATE UNIQUE INDEX ON _document6 (_fld1, _idrref);
CREATE TABLE _accumrg20 (_recordertref bytea, _recorderrref bytea);
INSERT INTO _accumrg20 SELECT code(4), ref(200001 + i % 20) FROM generate_series(1, 2000) i;
INSERT INTO _accumrg20 SELECT code(4), ref(0) FROM generate_series(1, 2000) i;
INSERT INTO _accumrg20 SELECT code(5), ref(300001 + i % 20) FROM generate_series(1, 2000) i;
INSERT INTO _accumrg20 SELECT code(6), ref(400001 + i % 20) FROM generate_series(1, 2000) i;
CREATE STATISTICS _accumrg20_rec (mcv) ON _recordertref, _recorderrref FROM _accumrg20;
ANALYZE _document4, _document5x1, _document6, _accumrg20;
INSERT INTO q VALUES
 (15, 'separated target: UNIQUE (_fld1, _idrref)',
	$$SELECT 1 FROM _document4 d JOIN _accumrg20 r ON r._recordertref = '\x00000004' AND r._recorderrref = d._idrref$$),
 (16, 'NOT EXISTS against the separated target',
	$$SELECT 1 FROM _accumrg20 r WHERE r._recordertref = '\x00000004' AND NOT EXISTS (SELECT 1 FROM _document4 d WHERE d._idrref = r._recorderrref)$$),
 (17, 'restructured target _document5x1',
	$$SELECT 1 FROM _document5x1 d JOIN _accumrg20 r ON r._recordertref = '\x00000005' AND r._recorderrref = d._idrref$$),
 (18, 'separator with two values (must not change)',
	$$SELECT 1 FROM _document6 d JOIN _accumrg20 r ON r._recordertref = '\x00000006' AND r._recorderrref = d._idrref$$);
SELECT * FROM report() WHERE id >= 15;

-- what the planner decided
SET pg_refsel.trace = on;
EXPLAIN (COSTS OFF) SELECT 1 FROM _document1 d JOIN _accumrg10 r ON r._recorderrref = d._idrref;
RESET pg_refsel.trace;

-- errors
SELECT refsel_attach('=(bytea,bytea)');
SELECT refsel_detach('=(int4,int4)');

-- detach restores the original estimators
SELECT refsel_detach_all();
SELECT oprrest, oprjoin FROM pg_operator WHERE oid = '=(bytea,bytea)'::regoperator;
SELECT * FROM est((SELECT sql FROM q WHERE id = 1));
DROP EXTENSION pg_refsel;
