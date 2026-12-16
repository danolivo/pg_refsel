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

## Reference = reference

`A.ref = B.ref` between two reference columns (a register joined to another
register, to a temporary table of keys, the inner side of a nested loop) is
estimated by pg_refsel as well. The core takes the reference column alone:
for a join it matches MCV lists, for the inner side of a parameterized scan it
takes 1/n_distinct. 1C references are dominated by empty values, and every
empty value equals every other empty value of the same kind: an outer row with
an undefined value finds every undefined row inside (millions), one with a
filled reference finds a handful. 1/n_distinct averages both into a few dozen.

The selectivity, the same for a join and for a parameterized scan (expected
matches per outer row divided by the inner rows):

```
S = sum over empty groups g of fA(g) * fB(g)
  + non-empty values: MCV matching, the rest spread over n_distinct
```

An empty group is (kind, type) of an empty value when the kind and type
columns of both sides are equated next to the reference, a single group
"empty" otherwise. With the kinds equated the non-empty part is split by kind
as well: a filled reference only meets references of its own kind, so outside
the MCV matches it is `sum over kinds N of fA(N, filled) * fB(N, filled) /
max(ndA(N), ndB(N))`, with the distinct values of a kind taken in proportion to
its share of the filled values. Outer keys of a kind the inner side does not
have get no matches. The kind and type clauses then get selectivity 1: a filled
reference determines its kind, and the kinds of empty values are matched
inside S.

| frequency | source |
|---|---|
| empty values | MCV of the reference column |
| empty values by kind | extended MCV on (kind, reference). Without it only what is certain: a zero kind is always empty (undefined and primitive values of a composite field), so that group is exact; the empty values of non-zero kinds form one group matched by the kind columns' distribution, which is the core's own independence assumption applied to this part only |
| kind zero by type | MCV of the type column (undefined, number, string, ...) |

Each side is conditioned on its own restrictions `ref = empty`, `ref <> empty`,
`kind IN (...)` and `type IN (...)`: the core multiplies those in itself, so S
is the match probability among the rows that pass them. For a semi or anti
join S becomes the share of outer rows with a partner.

Without extended statistics the kinds of non-zero-kind empty values are assumed independent of the reference, as the core assumes.
For references of a register, where empty values of one kind are common,
create an MCV on the pair:

```sql
CREATE STATISTICS ON _recordertref, _recorderrref FROM _accumrgNNN;
```

`kind = c1 AND ref = c2` with a filled `c2` also gets 1 for the kind clause.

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
| the same without those MCVs | 1 720 000 | 517 135 | 1 522 597 |
| composite = composite, filled values only | 420 000 | 344 757 | 420 000 |
| kind and reference against constants | 400 | 69 | 400 |
| recorder = recorder, one kind of empty values, MCVs on (kind, reference) | 6 000 000 | 2 574 857 | 6 000 000 |
| rows per probe, outer mostly undefined (inner: 74% undefined) | 14 652 | 98 | 14 652 |
| rows per probe, outer recorder never empty | 0 | 51 | 1 |
| rows per probe, outer keys of kinds 3 (absent inside) and 2 | 2.5 | 8 | 4 |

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
- Restrictions other than on the reference, its kind and its type are not
  taken into account: frequencies come from the whole table, as in the core's
  `eqjoinsel`. After another join the outer rows may have a different share
  of empty values.
- The number of distinct filled references of one kind is not stored; it is
  approximated from the column's n_distinct and the kind's share.
- Dangling references (to deleted objects) are counted as having a partner.
- Inheritance and partitioning are ignored.

## License

PostgreSQL License, see [LICENSE](LICENSE).
