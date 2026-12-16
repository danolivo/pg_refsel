# pg_refsel

Join selectivity for references that are not declared as foreign keys, the
way 1C:Enterprise stores them in PostgreSQL.

A 1C reference is a 16-byte `bytea` that holds the `_IDRRef` of a row in
another table, or 16 zero bytes meaning "no object". A reference that can
point into several tables (a register's recorder, a composite field) comes
with a 4-byte *kind* column that says which table. None of this is declared
to PostgreSQL, so the planner sees `register._RecorderRRef = document._IDRRef`
as an equality between two unrelated columns, and gets it wrong in
predictable ways:

- the number of distinct values of the reference column is counted over all
  kinds, so a join to one table with a few heavy documents is underestimated
  by orders of magnitude;
- empty references are ordinary values to it, so `NOT EXISTS (... _IDRRef = ref)`
  looks as if nothing ever matches, or, with a foreign key, as if everything does;
- the parameterized inner scan of a nested loop (`ref = outer._IDRRef`) gets
  the same wrong per-probe estimate, and the nested loop is costed with it.

pg_refsel recognises references by name and type, and estimates these clauses
with what a foreign key would say plus what the empty reference says.

## What is recognised

PostgreSQL folds 1C identifiers to lower case, so all names below are lower
case.

| | rule |
|---|---|
| reference | `bytea` column whose name ends in `rref`, except `_idrref`: `_fld123rref`, `_recorderrref`, `_fld45_rrref`, `_document7_idrref` |
| target id | `bytea` column named `_idrref` with a unique index on it, alone or together with columns that hold a single value according to their statistics (data-area separators: `UNIQUE (_fld123, _idrref)`) |
| kind column | for `<x>_rrref` the column `<x>_rtref`; for `<x>rref` the column `<x>tref` (`_recordertref`), if it exists |
| type column | for `<x>_rrref` the `bytea` column `<x>_type`, if it exists (the type byte of a composite field) |
| kind value of a target | `N` of the target's table name `_<word><N>`, or `_<word><N>x<M>` after a restructuring, as a 4-byte big-endian integer: `_document1208` → `\x000004b8` |
| empty reference | 16 zero bytes |

The target of a reference is not looked up anywhere: it is the table on the
other side of the clause. A clause is handled when one side is a recognised
reference of relation R and the other is the target id of another relation T,
or when it compares kind or type columns whose references are equated (see
"Implied kind clauses" below). Everything else goes to the operator's original
estimators.

The kind-value rule is an assumption about 1C's naming. Check it on your
database before relying on it: the kinds a register's recorder actually holds
should be the numbers of existing document tables.

```sql
SELECT DISTINCT _recordertref, ('x' || encode(_recordertref, 'hex'))::bit(32)::int AS n
  FROM _accumrgNNN;
```

## Estimates

Let `P_nz` be the share of R's rows, after R's own restrictions, that hold a
non-empty reference into T:

- no kind column: `1 - nullfrac(ref) - f(ref = empty)`;
- kind column, R restricted by `kind = c` or `kind IN (...)` that includes T's
  kind: `(f(kind = T) - f(kind = T, ref = empty)) / sel(kind restriction)`;
  a restriction that excludes T's kind gives 0;
- kind column, no restriction on it: `f(kind = T) - f(kind = T, ref = empty)`.

`f(...)` of one column comes from its own statistics. `f(kind = T, ref = empty)`
comes from an extended MCV on (kind, reference) when there is one, otherwise
from independence capped by the least frequent MCV item. Create the statistics
where typed empty references occur:

```sql
CREATE STATISTICS ON _fld45_rtref, _fld45_rrref FROM _accumrgNNN;  -- MCV is enough
```

Then

| clause | selectivity |
|---|---|
| inner or outer join, parameterized scan of R | `P_nz / T.tuples` |
| semi or anti join, R outside, exactly T inside | `P_nz * T.rows / T.tuples` (the core takes `1 - sel` for anti) |

If the clause reaches `T._idrref` through an equivalence class rather than from
R's column itself, R's rows have already been equated to another member below
this join, and `P_nz` is taken as 1, as the core does for an FK.

`P_nz` is computed once per (R, column, T) per query.

## Implied kind clauses

1C compares a reference with its kind and type columns together: a join of
two registers on their recorders is `A._recordertref = B._recordertref AND
A._recorderrref = B._recorderrref`, a join on a composite field adds
`A.<x>_type = B.<y>_type`, and a lookup of one object is `<x>_rtref = c1 AND
<x>_rrref = c2`. A non-empty reference identifies its object and so its kind,
but the planner multiplies in the selectivity of the kind clause as if it were
independent.

| clause | condition | selectivity |
|---|---|---|
| `A.kind = B.kind` | `A.ref = B.ref` in an equivalence class or an outer join clause | `(1 - w) + w * s` |
| `A.type = B.type` | in addition, `A.kind = B.kind` is equated | 1 |
| `A.kind = c`, `A.type = c` | a restriction `A.ref = c2` with a non-empty `c2` | 1 |

Here `w = f(A.ref = empty) * f(B.ref = empty) / sel(A.ref = B.ref)` is the
share of reference matches that are two empty references (`f` from the MCV
list of each column; an empty reference outside it counts as absent), whose
kinds need not agree: an empty reference of a given kind keeps that kind, while an
undefined or primitive value of a composite field has a zero reference and a
zero kind. `s` is the probability that two empty values have the same kind:
from extended MCVs on (kind, reference) of both sides when they exist, the
original estimate of the kind clause otherwise. With equal kinds two empty
values are taken to have the same type, which is not true for a primitive
value against an undefined one.

The rule is an assumption about the data: a reference value belongs to one
kind. It holds for 1C object identifiers.

## Example

From the regression test (synthetic register, 25 000 rows: 50 documents of
kind 1 with 100 rows each, 5 000 empty recorders of kind 1, 10 000 documents
of kind 2):

| query | actual | PostgreSQL | pg_refsel |
|---|--:|--:|--:|
| recorder joined to 9 documents of kind 1 | 900 | 8 | 800 |
| recorder joined to all documents of kind 1 | 5 000 | 50 | 5 000 |
| `EXISTS` | 5 000 | 50 | 5 000 |
| `NOT EXISTS` | 5 000 | 9 950 | 5 000 |
| no restriction on the recorder's kind | 5 000 | 124 | 5 000 |
| kind 2 restricted, joined to kind 1 | 0 | 75 | 1 |
| single-kind field, 20 % empty | 20 000 | 25 000 | 20 000 |
| `NOT EXISTS` on that field | 5 000 | 1 | 5 000 |
| composite field, 10 % kind 2, the rest undefined | 2 500 | 25 000 | 2 496 |
| rows per probe of the inner index scan (`with_restrict`) | 100 | 1 | 100 |
| recorder = recorder, kind and reference | 68 400 | 22 800 | 68 400 |
| composite = composite (type, kind, reference), MCVs on (kind, reference) | 1 720 000 | 517 135 | 1 720 000 |
| the same without those MCVs | 1 720 000 | 517 135 | 1 044 561 |
| kind and reference against constants | 400 | 69 | 400 |
| rows per probe of an index scan on (kind, reference) | 5 | 2 | 5 |

Clauses with a constant (`ref = <empty>`), reference = reference, and targets
without a unique index keep their usual estimates. A target whose unique index
also contains a separator column with more than one value is not treated as a
target either.

## Installation

PostgreSQL 18.

```sh
make
make install
```

The planner hooks are installed when the library is loaded, so load it before
planning starts, otherwise the first query of each session is planned without
it:

```
shared_preload_libraries = 'pg_refsel'      # or session_preload_libraries
```

Then, as a superuser, in each database:

```sql
CREATE EXTENSION pg_refsel;
SELECT refsel_attach('=(bytea,bytea)');                        -- join estimator only
-- or
SELECT refsel_attach('=(bytea,bytea)', with_restrict => true); -- and restriction estimator
```

`refsel_attach` saves the operator's estimators in `refsel_operator` and
replaces them with pg_refsel's (`ALTER OPERATOR ... SET (JOIN = ...)`).
`refsel_detach(op)` restores them; `refsel_detach_all()` restores every
attached operator and must be run before `DROP EXTENSION`. Operator changes
are not part of a dump: re-attach after a restore.

### `with_restrict`: the trade-off

The per-probe estimate of a parameterized scan (`R.ref = T._idrref` on the
inner side of a nested loop) is computed by the operator's *restriction*
estimator, so the join estimator alone does not fix it. Replacing the
restriction estimator has a price: the core recognises equality clauses for
extended statistics (MCV, functional dependencies) by `oprrest = eqsel`, so
after `with_restrict => true` extended statistics no longer apply to `bytea`
equalities. In the regression test, `kind = 1 AND ref = <empty>` (actual
5 000) is estimated 5 000 before and 2 000 after.

Decide by your workload; `pg_refsel.enabled = off` switches the whole thing
off per session, and you can re-attach in the other mode at any time.

## Settings

| GUC | default | |
|---|---|---|
| `pg_refsel.enabled` | `on` | use the reference semantics; off passes everything to the original estimators |
| `pg_refsel.trace` | `off` | a NOTICE for every classified relation, recognised reference and estimate |

## Limitations

- Skew inside a kind is not modelled: the estimate is the average per target
  row. A few heavy documents among many light ones still need statistics on
  values (MCV matching), which this extension does not do.
- The core estimates `A.ref = B.ref` from the columns' statistics, without
  the relations' restrictions. When a restriction removes the empty
  references, that estimate still counts the matches between them, and the
  implied kind clause does not correct it.
- A kind restricted by a constant that the planner propagates through an
  equivalence class (`A.kind = c AND A.kind = B.kind AND A.ref = B.ref`)
  becomes a restriction `B.kind = c` and is not treated as implied.
- Dangling references (to deleted objects) are counted as having a partner.
- Inheritance and partitioning are ignored.

## License

PostgreSQL License, see [LICENSE](LICENSE).
