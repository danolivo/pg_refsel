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

-- implied kind clauses: a reference and its kind travel together
CREATE TABLE _inforg30 (_fld31_type bytea, _fld31_rtref bytea, _fld31_rrref bytea,
	_recordertref bytea, _recorderrref bytea, _n int);
INSERT INTO _inforg30 SELECT '\x08', code(1 + i % 3),
	ref(CASE i % 3 WHEN 0 THEN 1 + i % 200 WHEN 1 THEN 1001 + i % 200 ELSE 2001 + i % 5 END),
	code(10 + i % 500 % 3), ref(50000 + i % 500), i
	FROM generate_series(1, 6000) i;			-- three kinds, the third one heavy
INSERT INTO _inforg30 SELECT '\x01', code(0), ref(0), code(10 + i % 500 % 3), ref(50000 + i % 500), i
	FROM generate_series(1, 2000) i;			-- undefined
INSERT INTO _inforg30 SELECT '\x08', code(2), ref(0), code(10 + i % 500 % 3), ref(50000 + i % 500), i
	FROM generate_series(1, 1000) i;			-- empty references of kind 2
CREATE TABLE _inforg32 (_fld33_type bytea, _fld33_rtref bytea, _fld33_rrref bytea,
	_recordertref bytea, _recorderrref bytea);
INSERT INTO _inforg32 SELECT '\x08', code(1 + i % 3),
	ref(CASE i % 3 WHEN 0 THEN 1 + i % 200 WHEN 1 THEN 1001 + i % 200 ELSE 2001 + i % 5 END),
	code(10 + i % 500 % 3), ref(50000 + i % 500)
	FROM generate_series(1, 3000) i;
INSERT INTO _inforg32 SELECT '\x01', code(0), ref(0), code(10 + i % 500 % 3), ref(50000 + i % 500)
	FROM generate_series(1, 500) i;
INSERT INTO _inforg32 SELECT '\x08', code(2), ref(0), code(10 + i % 500 % 3), ref(50000 + i % 500)
	FROM generate_series(1, 300) i;
ANALYZE _inforg30, _inforg32;

CREATE FUNCTION top_rows(q text) RETURNS float8 LANGUAGE plpgsql AS $$
DECLARE p jsonb;
BEGIN
	EXECUTE 'EXPLAIN (FORMAT JSON) ' || q INTO p;
	RETURN (p->0->'Plan'->>'Plan Rows')::float8;
END $$;
CREATE TABLE q2 (id int, descr text, sql text);
INSERT INTO q2 VALUES
 (21, 'composite = composite: _TYPE, _RTRef, _RRRef',
	$$SELECT 1 FROM _inforg30 a JOIN _inforg32 b ON a._fld31_type = b._fld33_type AND a._fld31_rtref = b._fld33_rtref AND a._fld31_rrref = b._fld33_rrref$$),
 (22, 'composite = composite, non-empty only (the core''s estimate of the reference clause ignores the restriction)',
	$$SELECT 1 FROM _inforg30 a JOIN _inforg32 b ON a._fld31_type = b._fld33_type AND a._fld31_rtref = b._fld33_rtref AND a._fld31_rrref = b._fld33_rrref WHERE a._fld31_rrref <> '\x00000000000000000000000000000000'$$),
 (23, 'recorder = recorder',
	$$SELECT 1 FROM _inforg30 a JOIN _inforg32 b ON a._recordertref = b._recordertref AND a._recorderrref = b._recorderrref$$),
 (24, 'LEFT JOIN on the composite',
	$$SELECT 1 FROM _inforg30 a LEFT JOIN _inforg32 b ON a._fld31_rtref = b._fld33_rtref AND a._fld31_rrref = b._fld33_rrref WHERE b._fld33_type IS NULL$$),
 (25, 'EXISTS on the composite',
	$$SELECT 1 FROM _inforg30 a WHERE EXISTS (SELECT 1 FROM _inforg32 b WHERE a._fld31_type = b._fld33_type AND a._fld31_rtref = b._fld33_rtref AND a._fld31_rrref = b._fld33_rrref) AND a._fld31_rrref <> '\x00000000000000000000000000000000'$$),
 (26, 'kinds without the reference (must not change)',
	$$SELECT 1 FROM _inforg30 a JOIN _inforg32 b ON a._fld31_rtref = b._fld33_rtref WHERE a._n < 300$$),
 (27, 'kind and reference against constants',
	$$SELECT 1 FROM _inforg30 WHERE _fld31_type = '\x08' AND _fld31_rtref = '\x00000003' AND _fld31_rrref = '\x000000000000000000000000000007d1'$$),
 (28, 'kind and empty reference (must not change)',
	$$SELECT 1 FROM _inforg30 WHERE _fld31_rtref = '\x00000002' AND _fld31_rrref = '\x00000000000000000000000000000000'$$);
CREATE FUNCTION report2() RETURNS TABLE (id int, descr text, actual bigint, est_off float8, est_on float8)
LANGUAGE plpgsql AS $$
DECLARE r record; n bigint;
BEGIN
	FOR r IN SELECT * FROM q2 ORDER BY q2.id LOOP
		EXECUTE 'SELECT count(*) FROM (' || r.sql || ') s' INTO n;
		SET LOCAL pg_refsel.enabled = off;
		est_off := top_rows(r.sql);
		SET LOCAL pg_refsel.enabled = on;
		est_on := top_rows(r.sql);
		id := r.id; descr := r.descr; actual := n;
		RETURN NEXT;
	END LOOP;
END $$;
SELECT * FROM report2();
-- the same with extended MCVs on (kind, reference): the kinds of two empty references
CREATE STATISTICS _inforg30_f31 (mcv) ON _fld31_type, _fld31_rrref FROM _inforg30;
CREATE STATISTICS _inforg32_f33 (mcv) ON _fld33_type, _fld33_rrref FROM _inforg32;
CREATE STATISTICS _inforg30_f31k (mcv) ON _fld31_rtref, _fld31_rrref FROM _inforg30;
CREATE STATISTICS _inforg32_f33k (mcv) ON _fld33_rtref, _fld33_rrref FROM _inforg32;
ANALYZE _inforg30, _inforg32;
SELECT * FROM report2() WHERE id IN (21, 23, 24);

-- parameterized scan: rows per probe of an index scan on the composite
CREATE INDEX ON _inforg32 (_fld33_rtref, _fld33_rrref);
ANALYZE _inforg32;
CREATE FUNCTION probe2() RETURNS float8 LANGUAGE plpgsql AS $$
DECLARE p jsonb; r float8;
BEGIN
	SET LOCAL enable_hashjoin = off;
	SET LOCAL enable_mergejoin = off;
	SET LOCAL enable_seqscan = off;
	SET LOCAL enable_bitmapscan = off;
	EXECUTE $q$EXPLAIN (FORMAT JSON) SELECT 1 FROM _inforg30 a JOIN _inforg32 b ON a._fld31_rtref = b._fld33_rtref AND a._fld31_rrref = b._fld33_rrref WHERE a._fld31_rrref <> '\x00000000000000000000000000000000'$q$ INTO p;
	SELECT (n->>'Plan Rows')::float8 INTO r FROM jsonb_path_query(p, 'lax $.**') n
	 WHERE n ? 'Node Type' AND n->>'Relation Name' = '_inforg32' LIMIT 1;
	RETURN r;
END $$;
SET pg_refsel.enabled = off;
SELECT round(count(*)::numeric / (SELECT count(*) FROM _inforg30 WHERE _fld31_rrref <> '\x00000000000000000000000000000000'), 1) AS actual_per_probe
  FROM _inforg30 a JOIN _inforg32 b ON a._fld31_rtref = b._fld33_rtref AND a._fld31_rrref = b._fld33_rrref
 WHERE a._fld31_rrref <> '\x00000000000000000000000000000000';
SELECT probe2() AS probe_off;
SET pg_refsel.enabled = on;
SELECT probe2() AS probe_on;
DROP INDEX _inforg32__fld33_rtref__fld33_rrref_idx;
-- a kind restricted by a constant: S is the match probability among the rows
-- that pass the restriction (the core multiplies the restriction in itself)
CREATE TABLE _accumrg60 (_recordertref bytea, _recorderrref bytea);
INSERT INTO _accumrg60 SELECT code(1), ref(600000 + i % 200) FROM generate_series(1, 2000) i;
INSERT INTO _accumrg60 SELECT code(2), ref(0) FROM generate_series(1, 3000) i;	-- empty, kind 2
CREATE TABLE _accumrg61 (_recordertref bytea, _recorderrref bytea);
INSERT INTO _accumrg61 SELECT code(1), ref(600000 + i % 200) FROM generate_series(1, 1000) i;
INSERT INTO _accumrg61 SELECT code(2), ref(0) FROM generate_series(1, 2000) i;
INSERT INTO _accumrg61 SELECT code(1), ref(0) FROM generate_series(1, 500) i;	-- empty, kind 1
ANALYZE _accumrg60, _accumrg61;
INSERT INTO q2 VALUES
 (29, 'recorder = recorder, kind 1 only',
	$$SELECT 1 FROM _accumrg60 a JOIN _accumrg61 b ON a._recordertref = b._recordertref AND a._recorderrref = b._recorderrref WHERE a._recordertref = '\x00000001'$$),
 (30, 'recorder = recorder, kind 2 only (empty values)',
	$$SELECT 1 FROM _accumrg60 a JOIN _accumrg61 b ON a._recordertref = b._recordertref AND a._recorderrref = b._recorderrref WHERE a._recordertref = '\x00000002'$$),
 (31, 'recorder = recorder, a filled',
	$$SELECT 1 FROM _accumrg60 a JOIN _accumrg61 b ON a._recordertref = b._recordertref AND a._recorderrref = b._recorderrref WHERE a._recorderrref <> '\x00000000000000000000000000000000'$$);
SELECT * FROM report2() WHERE id >= 29;
-- without joint statistics the empty values are spread over the kinds; an
-- extended MCV on (kind, reference) says which kinds they belong to
CREATE STATISTICS _accumrg60_rec (mcv) ON _recordertref, _recorderrref FROM _accumrg60;
CREATE STATISTICS _accumrg61_rec (mcv) ON _recordertref, _recorderrref FROM _accumrg61;
ANALYZE _accumrg60, _accumrg61;
SELECT * FROM report2() WHERE id >= 29;

-- the inner side of a nested loop on reference = reference: an outer row with
-- an undefined value finds every undefined row inside, one with a non-empty
-- value finds a few.  The core takes 1/n_distinct for both.
CREATE TABLE _accumrg50 (_recordertref bytea, _recorderrref bytea,
	_fld51_type bytea, _fld51_rtref bytea, _fld51_rrref bytea, _n int);
INSERT INTO _accumrg50 SELECT code(7), ref(500000 + i), '\x01', code(0), ref(0), i
	FROM generate_series(1, 1980) i;			-- 99%: _fld51 undefined
INSERT INTO _accumrg50 SELECT code(7), ref(500000 + i), '\x08', code(9), ref(900000 + i % 20), i
	FROM generate_series(1981, 2000) i;
CREATE TABLE _inforg52 (_fld53_type bytea, _fld53_rtref bytea, _fld53_rrref bytea, _flag bool);
INSERT INTO _inforg52 SELECT '\x01', code(0), ref(0), i % 1000 = 0
	FROM generate_series(1, 14800) i;			-- 74% undefined
INSERT INTO _inforg52 SELECT '\x08', code(9), ref(0), false
	FROM generate_series(1, 5000) i;			-- 25% empty of kind 9
INSERT INTO _inforg52 SELECT '\x08', code(9), ref(900000 + i % 50), false
	FROM generate_series(1, 200) i;				-- 1% non-empty: 50 objects
CREATE INDEX ON _inforg52 (_fld53_type, _fld53_rtref, _fld53_rrref);
ANALYZE _accumrg50, _inforg52;
CREATE FUNCTION probe3(cond text) RETURNS float8 LANGUAGE plpgsql AS $$
DECLARE p jsonb; r float8;
BEGIN
	SET LOCAL enable_hashjoin = off;
	SET LOCAL enable_mergejoin = off;
	SET LOCAL enable_seqscan = off;
	SET LOCAL enable_bitmapscan = off;
	SET LOCAL enable_material = off;
	EXECUTE 'EXPLAIN (FORMAT JSON) SELECT 1 FROM _accumrg50 a JOIN _inforg52 b ON ' || cond INTO p;
	SELECT (n->>'Plan Rows')::float8 INTO r FROM jsonb_path_query(p, 'lax $.**') n
	 WHERE n ? 'Node Type' AND n->>'Relation Name' = '_inforg52' LIMIT 1;
	RETURN r;
END $$;
CREATE FUNCTION probe3_report() RETURNS TABLE (probe text, actual_per_probe numeric, est_off float8, est_on float8)
LANGUAGE plpgsql AS $$
DECLARE c text;
BEGIN
	FOREACH c IN ARRAY ARRAY[
		'b._fld53_type = a._fld51_type AND b._fld53_rtref = a._fld51_rtref AND b._fld53_rrref = a._fld51_rrref',
		'b._fld53_type = ''\x08'' AND b._fld53_rtref = a._recordertref AND b._fld53_rrref = a._recorderrref'] LOOP
		EXECUTE 'SELECT round(count(*)::numeric / 2000, 1) FROM _accumrg50 a JOIN _inforg52 b ON ' || c INTO actual_per_probe;
		probe := CASE WHEN c LIKE '%_fld51_type%' THEN 'composite, outer mostly undefined' ELSE 'recorder, never empty' END;
		SET LOCAL pg_refsel.enabled = off;
		est_off := probe3(c);
		SET LOCAL pg_refsel.enabled = on;
		est_on := probe3(c);
		RETURN NEXT;
	END LOOP;
END $$;
SELECT * FROM probe3_report();

-- filled references of a kind that the inner side does not have: the kinds
-- are equated, so a non-empty value only meets values of its own kind
CREATE TABLE _accumrg70 (_recordertref bytea, _recorderrref bytea, _n int);
INSERT INTO _accumrg70 SELECT code(1), ref(700000 + i % 1000), i FROM generate_series(1, 18000) i;	-- kind 1: 1000 documents, 18 rows each
INSERT INTO _accumrg70 SELECT code(2), ref(710000 + i % 200), i FROM generate_series(1, 2000) i;	-- kind 2: 200 documents, 10 rows each
CREATE INDEX ON _accumrg70 (_recordertref, _recorderrref);
CREATE TABLE _keys71 (_q_000_f_000tref bytea, _q_000_f_000rref bytea);
INSERT INTO _keys71 SELECT code(3), ref(720000 + i) FROM generate_series(1, 300) i;		-- kind 3: not in _accumrg70
INSERT INTO _keys71 SELECT code(2), ref(710000 + i) FROM generate_series(1, 100) i;		-- kind 2
ANALYZE _accumrg70, _keys71;
CREATE FUNCTION probe4(cond text) RETURNS float8 LANGUAGE plpgsql AS $$
DECLARE p jsonb; r float8;
BEGIN
	SET LOCAL enable_hashjoin = off;
	SET LOCAL enable_mergejoin = off;
	SET LOCAL enable_seqscan = off;
	SET LOCAL enable_bitmapscan = off;
	SET LOCAL enable_material = off;
	EXECUTE 'EXPLAIN (FORMAT JSON) SELECT 1 FROM _keys71 k JOIN _accumrg70 r ON r._recordertref = k._q_000_f_000tref AND r._recorderrref = k._q_000_f_000rref WHERE ' || cond INTO p;
	SELECT (n->>'Plan Rows')::float8 INTO r FROM jsonb_path_query(p, 'lax $.**') n
	 WHERE n ? 'Node Type' AND n->>'Relation Name' = '_accumrg70' LIMIT 1;
	RETURN r;
END $$;
CREATE FUNCTION probe4_report() RETURNS TABLE (keys text, actual_per_probe numeric, est_off float8, est_on float8)
LANGUAGE plpgsql AS $$
DECLARE c text;
BEGIN
	FOREACH c IN ARRAY ARRAY['k._q_000_f_000tref = ''\x00000003''', 'k._q_000_f_000tref = ''\x00000002''', 'true'] LOOP
		EXECUTE 'SELECT round(count(r.*)::numeric / (SELECT count(*) FROM _keys71 k WHERE ' || c || '), 1) FROM _keys71 k JOIN _accumrg70 r ON r._recordertref = k._q_000_f_000tref AND r._recorderrref = k._q_000_f_000rref WHERE ' || c INTO actual_per_probe;
		keys := c;
		SET LOCAL pg_refsel.enabled = off;
		est_off := probe4(c);
		SET LOCAL pg_refsel.enabled = on;
		est_on := probe4(c);
		RETURN NEXT;
	END LOOP;
END $$;
SELECT * FROM probe4_report();

SET pg_refsel.trace = on;
EXPLAIN (COSTS OFF) SELECT 1 FROM _inforg30 a JOIN _inforg32 b ON a._fld31_type = b._fld33_type AND a._fld31_rtref = b._fld33_rtref AND a._fld31_rrref = b._fld33_rrref;
RESET pg_refsel.trace;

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
