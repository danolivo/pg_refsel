/* pg_refsel--0.1.sql */

\echo Use "CREATE EXTENSION pg_refsel" to load this file. \quit

-- Operators whose estimators were replaced, with the originals.
-- Not dumped: ALTER OPERATOR on a built-in operator does not survive
-- pg_dump either, so re-attach after a restore.
CREATE TABLE refsel_operator (
	opr			regoperator PRIMARY KEY,
	oldrest		regproc NOT NULL,
	oldjoin		regproc NOT NULL,
	restrict_too boolean NOT NULL
);

CREATE FUNCTION refsel_restrict(internal, oid, internal, integer)
RETURNS float8 AS 'MODULE_PATHNAME' LANGUAGE C STABLE;

CREATE FUNCTION refsel_join(internal, oid, internal, smallint, internal)
RETURNS float8 AS 'MODULE_PATHNAME' LANGUAGE C STABLE;

CREATE FUNCTION refsel_invalidate() RETURNS trigger
AS 'MODULE_PATHNAME' LANGUAGE C;

CREATE TRIGGER refsel_operator_inval AFTER INSERT OR UPDATE OR DELETE OR TRUNCATE
	ON refsel_operator FOR EACH STATEMENT EXECUTE FUNCTION refsel_invalidate();

-- Route an operator's estimation through pg_refsel.  Clauses that are not
-- "reference = _idrref" go to the operator's original estimators.
--
-- By default only the join estimator is replaced.  with_restrict => true
-- replaces the restriction estimator too, which is what fixes the row
-- estimate of a parameterized scan ("R.ref = T.id" with T on the outer side
-- of a nested loop).  The price: the core recognises equality clauses for
-- extended statistics (MCV, functional dependencies) by oprrest = eqsel, so
-- such statistics stop applying to clauses with this operator.
CREATE FUNCTION refsel_attach(op regoperator, with_restrict boolean DEFAULT false)
RETURNS void LANGUAGE plpgsql AS $$
DECLARE
	r pg_operator%ROWTYPE;
BEGIN
	SELECT * INTO r FROM pg_operator WHERE oid = op;
	IF r.oprkind <> 'b' THEN
		RAISE EXCEPTION 'operator % is not binary', op;
	END IF;
	IF EXISTS (SELECT 1 FROM @extschema@.refsel_operator WHERE opr = op) THEN
		RAISE EXCEPTION 'operator % is already attached', op;
	END IF;
	INSERT INTO @extschema@.refsel_operator VALUES (op, r.oprrest, r.oprjoin, with_restrict);
	IF with_restrict THEN
		EXECUTE format('ALTER OPERATOR %s SET (RESTRICT = @extschema@.refsel_restrict, JOIN = @extschema@.refsel_join)', op);
	ELSE
		EXECUTE format('ALTER OPERATOR %s SET (JOIN = @extschema@.refsel_join)', op);
	END IF;
END $$;

CREATE FUNCTION refsel_detach(op regoperator) RETURNS void
LANGUAGE plpgsql AS $$
DECLARE
	e @extschema@.refsel_operator%ROWTYPE;
BEGIN
	SELECT * INTO e FROM @extschema@.refsel_operator WHERE opr = op;
	IF NOT FOUND THEN
		RAISE EXCEPTION 'operator % is not attached', op;
	END IF;
	EXECUTE format('ALTER OPERATOR %s SET (RESTRICT = %s, JOIN = %s)', op,
		CASE WHEN e.oldrest = 0 THEN 'NONE' ELSE e.oldrest::text END,
		CASE WHEN e.oldjoin = 0 THEN 'NONE' ELSE e.oldjoin::text END);
	DELETE FROM @extschema@.refsel_operator WHERE opr = op;
END $$;

-- Run before DROP EXTENSION.
CREATE FUNCTION refsel_detach_all() RETURNS integer
LANGUAGE plpgsql AS $$
DECLARE
	o regoperator; n integer := 0;
BEGIN
	FOR o IN SELECT opr FROM @extschema@.refsel_operator LOOP
		PERFORM @extschema@.refsel_detach(o);
		n := n + 1;
	END LOOP;
	RETURN n;
END $$;
