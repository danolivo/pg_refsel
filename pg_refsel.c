/*-------------------------------------------------------------------------
 *
 * pg_refsel.c
 *	  Selectivity of "reference = id" clauses for 1C:Enterprise-style schemas,
 *	  where references are bytea columns that are not declared as foreign keys.
 *
 * Columns are recognised by name and type, following the 1C naming scheme
 * (identifiers are folded to lower case by PostgreSQL):
 *
 *	 reference	 a bytea column whose name ends in "rref" and is not "_idrref"
 *				 (_fld123rref, _recorderrref, _fld45_rrref, _document7_idrref);
 *	 target id	 a bytea column named "_idrref" with a unique index on it,
 *				 alone or with columns that hold a single value (data-area
 *				 separators);
 *	 kind		 for a reference "<x>_rrref" the column "<x>_rtref", for
 *				 "<x>rref" the column "<x>tref" (_recordertref), if it exists;
 *				 the kind value that means table "_<word><N>" (or a
 *				 restructured "_<word><N>x<M>") is N as a 4-byte big-endian
 *				 integer;
 *	 empty		 16 zero bytes: "no object".
 *
 * The target of a reference is not looked up anywhere: it is the table on
 * the other side of the clause.  Nothing is enforced and nothing in a plan
 * is rewritten; the knowledge is used only to estimate selectivity.
 *
 * Division of work:
 *
 * - get_relation_info_hook classifies the columns of every base relation
 *   of the query being planned (references, kind columns, target id) and
 *   stores that in the extension's own per-query state.  Not in
 *   root->fkey_list: the core would consume such entries with its own FK
 *   formula, which knows nothing about empty references.
 *
 * - The selectivity functions of the operator attached with refsel_attach()
 *   (normally =(bytea,bytea)) look a clause up in that state.  On a hit they
 *   apply reference semantics; otherwise they call the operator's original
 *   estimator, saved at attach time.
 *
 * Let P_nz be the share of R's rows (after R's own restrictions) holding a
 * non-empty reference into T.  Then
 *	   inner/outer join, parameterized scan:  sel = P_nz / T.tuples
 *	   semi/anti join, R outside, T inside:   sel = P_nz * T.rows / T.tuples
 * (for anti joins the core takes 1 - sel).  When the clause reaches T.id
 * through an equivalence class rather than from R.ref itself, R's rows have
 * already been equated to another member below, and P_nz is taken as 1.
 *
 * Copyright (c) 2026, Andrei Lepikhov
 *
 *-------------------------------------------------------------------------
 */
#include "postgres.h"

#include "access/genam.h"
#include "access/htup_details.h"
#include "access/table.h"
#include "catalog/namespace.h"
#include "catalog/pg_type_d.h"
#include "catalog/pg_statistic.h"
#include "catalog/pg_statistic_ext.h"
#include "commands/extension.h"
#include "commands/trigger.h"
#include "fmgr.h"
#include "miscadmin.h"
#include "nodes/makefuncs.h"
#include "nodes/pathnodes.h"
#include "optimizer/optimizer.h"
#include "optimizer/pathnode.h"
#include "optimizer/plancat.h"
#include "optimizer/planner.h"
#include "parser/parsetree.h"
#include "statistics/statistics.h"
#include "utils/array.h"
#include "utils/builtins.h"
#include "utils/guc.h"
#include "utils/inval.h"
#include "utils/lsyscache.h"
#include "utils/memutils.h"
#include "utils/rel.h"
#include "utils/selfuncs.h"
#include "utils/syscache.h"
#include "utils/typcache.h"

PG_MODULE_MAGIC_EXT(.name = "pg_refsel", .version = "0.1");

/* GUCs */
static bool refsel_enabled = true;
static bool refsel_trace = false;

/* Saved hooks */
static planner_hook_type prev_planner_hook = NULL;
static get_relation_info_hook_type prev_get_relation_info_hook = NULL;

/* 1C naming scheme, lower case as stored in the catalog */
#define REF_SUFFIX		"rref"
#define KIND_SUFFIX		"tref"
#define CREF_SUFFIX		"_rrref"
#define CKIND_SUFFIX	"_rtref"
#define TYPE_SUFFIX		"_type"
#define ID_COLUMN		"_idrref"
#define REF_LEN			16

/* ------------------------------------------------------------------------
 * Attached operators and their original estimators (table refsel_operator)
 * ------------------------------------------------------------------------
 */
typedef struct OprEntry
{
	Oid			opr;
	Oid			oldrest;
	Oid			oldjoin;
} OprEntry;

static MemoryContext cache_ctx = NULL;
static bool cache_valid = false;
static Oid	opr_table_oid = InvalidOid;
static List *oprs = NIL;		/* of OprEntry */

static void
invalidate_cache(Datum arg, Oid relid)
{
	if (relid == InvalidOid || relid == opr_table_oid)
		cache_valid = false;
}

static void
ensure_cache(void)
{
	Oid			extoid;
	MemoryContext old;
	Relation	rel;
	SysScanDesc scan;
	HeapTuple	tup;

	if (cache_valid)
		return;

	if (cache_ctx == NULL)
		cache_ctx = AllocSetContextCreate(TopMemoryContext, "pg_refsel cache",
										  ALLOCSET_SMALL_SIZES);
	MemoryContextReset(cache_ctx);
	oprs = NIL;
	opr_table_oid = InvalidOid;

	if (!IsTransactionState())
		return;
	extoid = get_extension_oid("pg_refsel", true);
	if (!OidIsValid(extoid))
		return;					/* not cached: re-check next time */
	opr_table_oid = get_relname_relid("refsel_operator", get_extension_schema(extoid));
	if (!OidIsValid(opr_table_oid))
		return;

	old = MemoryContextSwitchTo(cache_ctx);
	rel = table_open(opr_table_oid, AccessShareLock);
	scan = systable_beginscan(rel, InvalidOid, false, NULL, 0, NULL);
	while (HeapTupleIsValid(tup = systable_getnext(scan)))
	{
		bool		isnull[4];
		Datum		v[4];
		OprEntry   *e = palloc0(sizeof(OprEntry));

		heap_deform_tuple(tup, RelationGetDescr(rel), v, isnull);
		e->opr = DatumGetObjectId(v[0]);
		e->oldrest = isnull[1] ? InvalidOid : DatumGetObjectId(v[1]);
		e->oldjoin = isnull[2] ? InvalidOid : DatumGetObjectId(v[2]);
		oprs = lappend(oprs, e);
	}
	systable_endscan(scan);
	table_close(rel, AccessShareLock);
	MemoryContextSwitchTo(old);
	cache_valid = true;
}

static OprEntry *
find_opr(Oid opr)
{
	ListCell   *lc;

	foreach(lc, oprs)
	{
		OprEntry   *e = lfirst(lc);

		if (e->opr == opr)
			return e;
	}
	return NULL;
}

/* ------------------------------------------------------------------------
 * Per-query state
 * ------------------------------------------------------------------------
 */

/* what one reference means for the estimate */
typedef struct RefDecl
{
	Oid			conrelid;
	AttrNumber	conatt;
	Oid			reftype;
	Oid			refcoll;
	Oid			refrelid;
	AttrNumber	refatt;
	bool		has_disc;
	AttrNumber	discatt;
	Oid			disctype;
	Oid			disccoll;
	Datum		discval;		/* kind value meaning refrelid */
	bool		has_empty;
	Datum		emptyval;
} RefDecl;

typedef struct RefColInfo
{
	AttrNumber	att;
	AttrNumber	discatt;		/* 0 if the reference has a single kind */
	AttrNumber	typeatt;		/* "<x>_type" of a composite "<x>_rrref", or 0 */
} RefColInfo;

/* classification of one base relation */
typedef struct RelRefs
{
	Index		rti;
	Oid			relid;
	List	   *refcols;		/* of RefColInfo */
	AttrNumber	idatt;			/* unique "_idrref", or 0 */
	bool		has_code;
	int32		code;			/* N of "_<word><N>" */
} RelRefs;

/* a reference column of R pointing into T, with its cached P_nz */
typedef struct RefCol
{
	Index		rti;
	Index		trti;
	RefDecl    *decl;
	bool		pnz_done;
	double		pnz;			/* < 0: unknown */
} RefCol;

typedef struct QState
{
	PlannerInfo *root;
	int			depth;
	List	   *rels;			/* of RelRefs */
	List	   *cols;			/* of RefCol, created on demand */
	List	   *pairs;			/* of PairEst, created on demand */
} QState;

static MemoryContext qctx = NULL;
static List *qstates = NIL;
static int	planner_depth = 0;

static QState *
get_qstate(PlannerInfo *root, bool create)
{
	ListCell   *lc;
	QState	   *qs;

	foreach(lc, qstates)
	{
		qs = lfirst(lc);
		if (qs->root == root)
			return qs;
	}
	if (!create)
		return NULL;
	qs = MemoryContextAllocZero(qctx, sizeof(QState));
	qs->root = root;
	qs->depth = planner_depth;
	qstates = lappend(qstates, qs);
	return qs;
}

/* forget states created at this planner nesting depth or deeper */
static void
drop_qstates(int depth)
{
	List	   *keep = NIL;
	ListCell   *lc;

	if (depth <= 1)
	{
		qstates = NIL;
		if (qctx)
			MemoryContextReset(qctx);
		return;
	}
	foreach(lc, qstates)
	{
		QState	   *qs = lfirst(lc);

		if (qs->depth < depth)
			keep = lappend(keep, qs);
	}
	qstates = keep;
}

static PlannedStmt *
refsel_planner(Query *parse, const char *query_string, int cursorOptions,
			   ParamListInfo boundParams)
{
	PlannedStmt *result;
	MemoryContext old;

	if (qctx == NULL)
		qctx = AllocSetContextCreate(TopMemoryContext, "pg_refsel query state",
									 ALLOCSET_SMALL_SIZES);
	planner_depth++;
	PG_TRY();
	{
		if (refsel_enabled)
			ensure_cache();
		if (prev_planner_hook)
			result = prev_planner_hook(parse, query_string, cursorOptions, boundParams);
		else
			result = standard_planner(parse, query_string, cursorOptions, boundParams);
	}
	PG_FINALLY();
	{
		old = MemoryContextSwitchTo(qctx);
		drop_qstates(planner_depth);
		MemoryContextSwitchTo(old);
		planner_depth--;
	}
	PG_END_TRY();

	return result;
}

static bool
ends_with(const char *s, const char *suffix)
{
	size_t		ls = strlen(s),
				lx = strlen(suffix);

	return ls > lx && pg_strcasecmp(s + ls - lx, suffix) == 0;
}

/* the kind column paired with reference column 'name', or 0 */
static AttrNumber
kind_column(Relation rel, const char *name)
{
	char		buf[NAMEDATALEN];
	size_t		len = strlen(name);
	AttrNumber	att;

	if (ends_with(name, CREF_SUFFIX))
		snprintf(buf, sizeof(buf), "%.*s%s", (int) (len - strlen(CREF_SUFFIX)), name, CKIND_SUFFIX);
	else
		snprintf(buf, sizeof(buf), "%.*s%s", (int) (len - strlen(REF_SUFFIX)), name, KIND_SUFFIX);

	att = get_attnum(RelationGetRelid(rel), buf);
	if (att == InvalidAttrNumber ||
		TupleDescAttr(RelationGetDescr(rel), att - 1)->atttypid != BYTEAOID)
		return 0;
	return att;
}

/* the "<x>_type" column of a composite reference "<x>_rrref", or 0 */
static AttrNumber
type_column(Relation rel, const char *name)
{
	char		buf[NAMEDATALEN];
	size_t		len = strlen(name);
	AttrNumber	att;

	if (!ends_with(name, CREF_SUFFIX))
		return 0;
	snprintf(buf, sizeof(buf), "%.*s%s", (int) (len - strlen(CREF_SUFFIX)), name, TYPE_SUFFIX);
	att = get_attnum(RelationGetRelid(rel), buf);
	if (att == InvalidAttrNumber ||
		TupleDescAttr(RelationGetDescr(rel), att - 1)->atttypid != BYTEAOID)
		return 0;
	return att;
}

/* N from a table name "_<letters><N>"; false if the name has another shape */
static bool
table_code(const char *relname, int32 *code)
{
	const char *p = relname;
	long		n;
	char	   *end;

	if (*p++ != '_' || !isalpha((unsigned char) *p))
		return false;
	while (isalpha((unsigned char) *p))
		p++;
	if (!isdigit((unsigned char) *p))
		return false;
	errno = 0;
	n = strtol(p, &end, 10);
	if (errno != 0 || n < 0 || n > PG_INT32_MAX)
		return false;
	/* a restructured table keeps its number and gets a suffix: _document12x1 */
	if (*end == 'x' && isdigit((unsigned char) end[1]))
	{
		end++;
		while (isdigit((unsigned char) *end))
			end++;
	}
	if (*end != '\0')
		return false;
	*code = (int32) n;
	return true;
}

/* does the column hold a single value, according to its statistics? */
static bool
constant_column(Oid relid, AttrNumber att)
{
	HeapTuple	tup;
	bool		result = false;

	tup = SearchSysCache3(STATRELATTINH, ObjectIdGetDatum(relid),
						  Int16GetDatum(att), BoolGetDatum(false));
	if (HeapTupleIsValid(tup))
	{
		Form_pg_statistic st = (Form_pg_statistic) GETSTRUCT(tup);

		result = (st->stadistinct == 1.0 && st->stanullfrac == 0.0);
		ReleaseSysCache(tup);
	}
	return result;
}

/*
 * Is att unique?  A unique, unconditional, immediate index must consist of
 * att and, possibly, columns that hold a single value according to their
 * statistics.  The second form is what 1C builds when the configuration
 * separates data areas: UNIQUE (_fld<N>, _idrref) with one separator value.
 */
static bool
unique_on(RelOptInfo *rel, Oid relid, AttrNumber att)
{
	ListCell   *lc;

	foreach(lc, rel->indexlist)
	{
		IndexOptInfo *ix = lfirst(lc);
		bool		has = false,
					ok = true;

		if (!ix->unique || !ix->immediate || ix->indpred != NIL)
			continue;
		for (int k = 0; k < ix->nkeycolumns && ok; k++)
		{
			AttrNumber	key = ix->indexkeys[k];

			if (key == att)
				has = true;
			else if (key <= 0 || !constant_column(relid, key))
				ok = false;
		}
		if (has && ok)
			return true;
	}
	return false;
}

/* The decision: classify the columns of this base relation. */
static void
refsel_get_relation_info(PlannerInfo *root, Oid relationObjectId,
						 bool inhparent, RelOptInfo *rel)
{
	Relation	r;
	TupleDesc	desc;
	RelRefs    *rr;
	MemoryContext old;

	if (prev_get_relation_info_hook)
		prev_get_relation_info_hook(root, relationObjectId, inhparent, rel);

	if (!refsel_enabled || planner_depth == 0 ||
		rel->reloptkind != RELOPT_BASEREL || inhparent)
		return;

	old = MemoryContextSwitchTo(qctx);
	rr = palloc0(sizeof(RelRefs));
	rr->rti = rel->relid;
	rr->relid = relationObjectId;

	r = table_open(relationObjectId, NoLock);	/* locked by the planner */
	desc = RelationGetDescr(r);
	for (int i = 0; i < desc->natts; i++)
	{
		Form_pg_attribute a = TupleDescAttr(desc, i);
		const char *name = NameStr(a->attname);

		if (a->attisdropped || a->atttypid != BYTEAOID)
			continue;
		if (pg_strcasecmp(name, ID_COLUMN) == 0)
		{
			if (unique_on(rel, relationObjectId, a->attnum))
				rr->idatt = a->attnum;
		}
		else if (ends_with(name, REF_SUFFIX))
		{
			RefColInfo *ci = palloc0(sizeof(RefColInfo));

			ci->att = a->attnum;
			ci->discatt = kind_column(r, name);
			ci->typeatt = type_column(r, name);
			rr->refcols = lappend(rr->refcols, ci);
		}
	}
	rr->has_code = table_code(RelationGetRelationName(r), &rr->code);
	table_close(r, NoLock);

	if (rr->refcols != NIL || rr->idatt != 0)
	{
		QState	   *qs = get_qstate(root, true);

		qs->rels = lappend(qs->rels, rr);
		if (refsel_trace)
			elog(NOTICE, "pg_refsel: rti %u %s: %d reference column(s)%s",
				 rr->rti, get_rel_name(relationObjectId), list_length(rr->refcols),
				 rr->idatt ? ", target id" : "");
	}
	MemoryContextSwitchTo(old);
}

static RelRefs *
find_rel(QState *qs, Index rti)
{
	ListCell   *lc;

	foreach(lc, qs->rels)
	{
		RelRefs    *rr = lfirst(lc);

		if (rr->rti == rti)
			return rr;
	}
	return NULL;
}

static RefColInfo *
find_refcol(RelRefs *rr, AttrNumber att)
{
	ListCell   *lc;

	if (rr == NULL)
		return NULL;
	foreach(lc, rr->refcols)
	{
		RefColInfo *ci = lfirst(lc);

		if (ci->att == att)
			return ci;
	}
	return NULL;
}

static Datum
make_bytea(const char *data, int len)
{
	bytea	   *b = palloc(VARHDRSZ + len);

	SET_VARSIZE(b, VARHDRSZ + len);
	memcpy(VARDATA(b), data, len);
	return PointerGetDatum(b);
}

/* the RefCol for (R.att -> T), created on first use; NULL if unusable */
static RefCol *
get_refcol(QState *qs, RelRefs *r, RefColInfo *ci, RelRefs *t)
{
	ListCell   *lc;
	RefCol	   *rc;
	RefDecl    *d;
	MemoryContext old;
	char		zero[REF_LEN] = {0};

	foreach(lc, qs->cols)
	{
		rc = lfirst(lc);
		if (rc->rti == r->rti && rc->trti == t->rti && rc->decl->conatt == ci->att)
			return rc;
	}

	/* a reference with a kind column needs the kind code of T */
	if (ci->discatt != 0 && !t->has_code)
		return NULL;

	old = MemoryContextSwitchTo(qctx);
	d = palloc0(sizeof(RefDecl));
	d->conrelid = r->relid;
	d->conatt = ci->att;
	d->reftype = BYTEAOID;
	d->refcoll = InvalidOid;
	d->refrelid = t->relid;
	d->refatt = t->idatt;
	if (ci->discatt != 0)
	{
		char		code[4];

		code[0] = (t->code >> 24) & 0xFF;
		code[1] = (t->code >> 16) & 0xFF;
		code[2] = (t->code >> 8) & 0xFF;
		code[3] = t->code & 0xFF;
		d->has_disc = true;
		d->discatt = ci->discatt;
		d->disctype = BYTEAOID;
		d->disccoll = InvalidOid;
		d->discval = make_bytea(code, 4);
	}
	d->has_empty = true;
	d->emptyval = make_bytea(zero, REF_LEN);

	rc = palloc0(sizeof(RefCol));
	rc->rti = r->rti;
	rc->trti = t->rti;
	rc->decl = d;
	qs->cols = lappend(qs->cols, rc);
	MemoryContextSwitchTo(old);

	if (refsel_trace)
		elog(NOTICE, "pg_refsel: %s.%s -> %s (rti %u -> %u)%s",
			 get_rel_name(r->relid), get_attname(r->relid, ci->att, false),
			 get_rel_name(t->relid), r->rti, t->rti,
			 d->has_disc ? psprintf(", kind %s = %d", get_attname(r->relid, ci->discatt, false), t->code) : "");
	return rc;
}

static Var *
strip_var(Node *n)
{
	while (n && IsA(n, RelabelType))
		n = (Node *) ((RelabelType *) n)->arg;
	if (n && IsA(n, Var) && ((Var *) n)->varlevelsup == 0)
		return (Var *) n;
	return NULL;
}

static bool
datum_eq(Oid typid, Oid coll, Datum a, Datum b)
{
	TypeCacheEntry *tc = lookup_type_cache(typid, TYPECACHE_EQ_OPR_FINFO);

	if (!OidIsValid(tc->eq_opr_finfo.fn_oid))
		return false;
	return DatumGetBool(FunctionCall2Coll(&tc->eq_opr_finfo, coll, a, b));
}

/* estimated frequency of "rel.att = value" using the column's own stats */
static double
value_freq(PlannerInfo *root, RelOptInfo *rel, AttrNumber att, Oid typid,
		   Oid coll, Datum value)
{
	TypeCacheEntry *tc = lookup_type_cache(typid, TYPECACHE_EQ_OPR);
	VariableStatData vardata;
	Var		   *var;
	double		sel;

	if (!OidIsValid(tc->eq_opr))
		return -1;
	var = makeVar(rel->relid, att, typid, -1, coll, 0);
	examine_variable(root, (Node *) var, 0, &vardata);
	sel = var_eq_const(&vardata, tc->eq_opr, coll, value, false, true, false);
	ReleaseVariableStats(vardata);
	return sel;
}

static double
null_frac(PlannerInfo *root, RelOptInfo *rel, AttrNumber att, Oid typid, Oid coll)
{
	VariableStatData vardata;
	Var		   *var = makeVar(rel->relid, att, typid, -1, coll, 0);
	double		nf = 0;

	examine_variable(root, (Node *) var, 0, &vardata);
	if (HeapTupleIsValid(vardata.statsTuple))
		nf = ((Form_pg_statistic) GETSTRUCT(vardata.statsTuple))->stanullfrac;
	ReleaseVariableStats(vardata);
	return nf;
}

/*
 * Frequency of (disc = discval AND ref = emptyval).  Taken from an
 * extended MCV covering both columns when one exists; otherwise, and for
 * a combination missing from that MCV, assumed independent (capped by the
 * least frequent MCV item, when there is an MCV).
 */
static double
pair_empty_freq(PlannerInfo *root, RelOptInfo *rel, RefDecl *d, double fdisc)
{
	ListCell   *lc;
	double		fempty;
	double		indep;

	fempty = value_freq(root, rel, d->conatt, d->reftype, d->refcoll, d->emptyval);
	if (fempty <= 0 || fdisc <= 0)
		return 0;
	indep = fdisc * fempty;

	foreach(lc, rel->statlist)
	{
		StatisticExtInfo *st = lfirst(lc);
		MCVList    *mcv;
		int			idisc,
					iref;
		double		f = 0,
					minf = 1.0;
		bool		found = false;

		if (st->kind != STATS_EXT_MCV || st->inherit ||
			!bms_is_member(d->discatt, st->keys) || !bms_is_member(d->conatt, st->keys))
			continue;

		idisc = bms_member_index(st->keys, d->discatt);
		iref = bms_member_index(st->keys, d->conatt);
		mcv = statext_mcv_load(st->statOid, false);
		for (uint32 i = 0; i < mcv->nitems; i++)
		{
			MCVItem    *it = &mcv->items[i];

			minf = Min(minf, it->frequency);
			if (it->isnull[idisc] || it->isnull[iref])
				continue;
			if (datum_eq(d->disctype, d->disccoll, it->values[idisc], d->discval) &&
				datum_eq(d->reftype, d->refcoll, it->values[iref], d->emptyval))
			{
				f += it->frequency;
				found = true;
			}
		}
		return found ? f : Min(indep, minf);
	}
	return indep;
}

/*
 * Values of the discriminator restricted by "disc = const" or
 * "disc = ANY(const array)" among rel's restriction clauses.  Returns false
 * if there is no such restriction.
 */
static bool
disc_restriction(RelOptInfo *rel, RefDecl *d, List **values, RestrictInfo **rinfo)
{
	TypeCacheEntry *tc = lookup_type_cache(d->disctype, TYPECACHE_EQ_OPR);
	RegProcedure eqproc;
	ListCell   *lc;

	if (!OidIsValid(tc->eq_opr))
		return false;
	eqproc = get_opcode(tc->eq_opr);

	foreach(lc, rel->baserestrictinfo)
	{
		RestrictInfo *ri = lfirst(lc);
		Node	   *clause = (Node *) ri->clause;

		if (IsA(clause, OpExpr))
		{
			OpExpr	   *op = (OpExpr *) clause;
			Var		   *v;
			Node	   *c;

			if (list_length(op->args) != 2 || get_opcode(op->opno) != eqproc)
				continue;
			v = strip_var(linitial(op->args));
			c = lsecond(op->args);
			if (v == NULL)
			{
				v = strip_var(lsecond(op->args));
				c = linitial(op->args);
			}
			if (v == NULL || v->varno != rel->relid || v->varattno != d->discatt ||
				!IsA(c, Const) || ((Const *) c)->constisnull)
				continue;
			*values = list_make1(DatumGetPointer(((Const *) c)->constvalue));
			*rinfo = ri;
			return true;
		}
		else if (IsA(clause, ScalarArrayOpExpr))
		{
			ScalarArrayOpExpr *sa = (ScalarArrayOpExpr *) clause;
			Var		   *v = strip_var(linitial(sa->args));
			Node	   *c = lsecond(sa->args);
			ArrayType  *arr;
			Datum	   *elems;
			bool	   *nulls;
			int			n;
			int16		typlen;
			bool		typbyval;
			char		typalign;

			if (!sa->useOr || get_opcode(sa->opno) != eqproc || v == NULL ||
				v->varno != rel->relid || v->varattno != d->discatt ||
				!IsA(c, Const) || ((Const *) c)->constisnull)
				continue;
			arr = DatumGetArrayTypeP(((Const *) c)->constvalue);
			get_typlenbyvalalign(ARR_ELEMTYPE(arr), &typlen, &typbyval, &typalign);
			deconstruct_array(arr, ARR_ELEMTYPE(arr), typlen, typbyval, typalign,
							  &elems, &nulls, &n);
			*values = NIL;
			for (int i = 0; i < n; i++)
				if (!nulls[i])
					*values = lappend(*values, DatumGetPointer(elems[i]));
			*rinfo = ri;
			return true;
		}
	}
	return false;
}

/* share of rel's rows (after its restrictions) holding a non-empty ref into T */
static double
compute_pnz(PlannerInfo *root, RefCol *rc)
{
	RelOptInfo *rel = find_base_rel(root, rc->rti);
	RefDecl    *d = rc->decl;
	List	   *vals;
	ListCell   *lc;
	RestrictInfo *ri = NULL;
	double		fdisc,
				fde,
				num,
				fset;
	bool		member = false;

	if (!d->has_disc)
	{
		double		fe = 0;

		if (d->has_empty)
			fe = value_freq(root, rel, d->conatt, d->reftype, d->refcoll, d->emptyval);
		if (fe < 0)
			return -1;
		return Max(0.0, 1.0 - null_frac(root, rel, d->conatt, d->reftype, d->refcoll) - fe);
	}

	fdisc = value_freq(root, rel, d->discatt, d->disctype, d->disccoll, d->discval);
	if (fdisc < 0)
		return -1;
	fde = d->has_empty ? pair_empty_freq(root, rel, d, fdisc) : 0;
	num = Max(0.0, fdisc - fde);

	if (!disc_restriction(rel, d, &vals, &ri))
		return num;

	foreach(lc, vals)
	{
		if (datum_eq(d->disctype, d->disccoll, PointerGetDatum(lfirst(lc)), d->discval))
			member = true;
	}
	if (!member)
		return 0;				/* rows of other kinds cannot point into T */

	/*
	 * Divide by the selectivity the core itself gave the discriminator
	 * clause, so that R.rows * P_nz is the number of R rows pointing into T
	 * whatever that estimate was.
	 */
	fset = clause_selectivity(root, (Node *) ri, 0, JOIN_INNER, NULL);
	if (fset <= 0)
		return -1;
	return Min(1.0, num / fset);
}

static double
get_pnz(PlannerInfo *root, RefCol *rc)
{
	if (!rc->pnz_done)
	{
		rc->pnz = compute_pnz(root, rc);
		rc->pnz_done = true;
	}
	return rc->pnz;
}

/* ------------------------------------------------------------------------
 * Clause matching
 * ------------------------------------------------------------------------
 */
static bool
same_expr(Node *a, Node *b)
{
	Var		   *va = strip_var(a),
			   *vb = strip_var(b);

	if (va && vb)
		return va->varno == vb->varno && va->varattno == vb->varattno;
	return equal(a, b);
}

/*
 * A reference column known to equal expression 'e' through an equivalence
 * class, on a rel other than 'trti'.
 */
static bool
ec_reference(PlannerInfo *root, QState *qs, Node *e, Index trti,
			 RelRefs **r, RefColInfo **ci)
{
	ListCell   *lc;

	foreach(lc, root->eq_classes)
	{
		EquivalenceClass *ec = lfirst(lc);
		ListCell   *lc2;
		bool		has_e = false;
		RelRefs    *cr = NULL;
		RefColInfo *cc = NULL;

		if (ec->ec_has_volatile || ec->ec_broken)
			continue;
		foreach(lc2, ec->ec_members)
		{
			EquivalenceMember *em = lfirst(lc2);
			Var		   *mv = strip_var((Node *) em->em_expr);

			if (same_expr((Node *) em->em_expr, e))
				has_e = true;
			if (mv && mv->varno != trti && cc == NULL)
			{
				RelRefs    *rr = find_rel(qs, mv->varno);
				RefColInfo *c = find_refcol(rr, mv->varattno);

				if (c)
				{
					cr = rr;
					cc = c;
				}
			}
		}
		if (has_e && cc)
		{
			*r = cr;
			*ci = cc;
			return true;
		}
	}
	return false;
}

/*
 * Find the reference behind "a = b": one side is T._idrref, the other is a
 * reference column of R (or known equal to one).  For a join, R must be on
 * the other side of the join from T; for a parameterized scan, the scanned
 * rel must be R and the other side R.ref itself.
 */
static RefCol *
match_clause(PlannerInfo *root, List *args, int varRelid, SpecialJoinInfo *sjinfo,
			 bool *direct)
{
	QState	   *qs;

	if (list_length(args) != 2 || (qs = get_qstate(root, false)) == NULL)
		return NULL;

	for (int i = 0; i < 2; i++)
	{
		Var		   *idvar = strip_var(list_nth(args, i));
		Node	   *other = list_nth(args, 1 - i);
		Var		   *ov = strip_var(other);
		RelRefs    *t,
				   *r = NULL;
		RefColInfo *ci = NULL;
		Relids		orelids;

		if (idvar == NULL || (t = find_rel(qs, idvar->varno)) == NULL ||
			t->idatt == 0 || t->idatt != idvar->varattno)
			continue;

		if (ov && ov->varno != idvar->varno)
		{
			r = find_rel(qs, ov->varno);
			ci = find_refcol(r, ov->varattno);
		}
		*direct = (ci != NULL);

		if (varRelid > 0)
		{
			if (ci && r->rti == (Index) varRelid)
				return get_refcol(qs, r, ci, t);
			continue;
		}
		if (sjinfo == NULL)
			continue;
		if (ci == NULL && !ec_reference(root, qs, other, t->rti, &r, &ci))
			continue;

		orelids = pull_varnos(root, other);
		if (bms_is_member(t->rti, orelids))
			continue;
		if (bms_is_subset(orelids, sjinfo->syn_lefthand))
		{
			if (bms_is_member(r->rti, sjinfo->syn_lefthand) &&
				!bms_is_member(t->rti, sjinfo->syn_lefthand))
				return get_refcol(qs, r, ci, t);
		}
		else if (bms_is_subset(orelids, sjinfo->syn_righthand))
		{
			if (bms_is_member(r->rti, sjinfo->syn_righthand) &&
				!bms_is_member(t->rti, sjinfo->syn_righthand))
				return get_refcol(qs, r, ci, t);
		}
	}
	return NULL;
}

/* ------------------------------------------------------------------------
 * Kind clauses implied by reference equality
 *
 * A reference and its kind travel together: "<x>tref"/"<x>rref" (the
 * recorder), "<x>_type"/"<x>_rtref"/"<x>_rrref" (a composite field).  1C
 * compares such fields column by column, so a join on two references comes
 * with "A.kind = B.kind" (and "A._type = B._type") next to "A.ref = B.ref",
 * and a lookup of one object with "kind = c1 AND ref = c2".  A non-empty
 * reference identifies its object, and so its kind; the core multiplies the
 * selectivities anyway and underestimates by the selectivity of the kind
 * clause.
 *
 * For "A.k = B.k" whose references A.x and B.x are equated by an
 * equivalence class or by an outer join clause, the selectivity of the kind clause
 * given that equality is
 *	   (1 - w) + w * s_k,	  w = f_empty(A.x) * f_empty(B.x) / sel(A.x = B.x),
 * where w is the share of matches between two empty references (whose
 * kinds do not have to agree: an empty reference of a given type keeps its
 * kind, an undefined or primitive composite value has a zero reference) and
 * s_k is the probability that the kinds of two empty references agree: from
 * extended MCVs on (kind, reference) of both sides when they exist, the
 * original estimate of the kind clause otherwise.  For "A.k = c" with a
 * restriction "A.x = c2" on a non-empty c2 the kind clause is implied: 1.
 * ------------------------------------------------------------------------
 */

/* the reference whose kind or type column is 'att', or NULL */
static RefColInfo *
find_kindcol(RelRefs *rr, AttrNumber att, bool *is_type)
{
	ListCell   *lc;

	if (rr == NULL || att <= 0)
		return NULL;
	foreach(lc, rr->refcols)
	{
		RefColInfo *ci = lfirst(lc);

		if (ci->discatt == att || ci->typeatt == att)
		{
			*is_type = (ci->typeatt == att);
			return ci;
		}
	}
	return NULL;
}

/* is there an equivalence class holding both rel1.att1 and rel2.att2? */
static bool
ec_has_pair(PlannerInfo *root, Index rel1, AttrNumber att1, Index rel2, AttrNumber att2)
{
	ListCell   *lc;

	foreach(lc, root->eq_classes)
	{
		EquivalenceClass *ec = lfirst(lc);
		ListCell   *lc2;
		bool		has1 = false,
					has2 = false;

		if (ec->ec_has_volatile || ec->ec_broken)
			continue;
		foreach(lc2, ec->ec_members)
		{
			EquivalenceMember *em = lfirst(lc2);
			Var		   *v = strip_var((Node *) em->em_expr);

			if (v == NULL)
				continue;
			if (v->varno == rel1 && v->varattno == att1)
				has1 = true;
			if (v->varno == rel2 && v->varattno == att2)
				has2 = true;
		}
		if (has1 && has2)
			return true;
	}
	return false;
}

/*
 * Is "rel1.att1 = rel2.att2" among the join clauses of rel1?  Outer join
 * clauses do not form equivalence classes and are found here.
 */
static bool
joininfo_has_pair(RelOptInfo *rel1, AttrNumber att1, Index rel2, AttrNumber att2, Oid opr)
{
	RegProcedure eqproc = get_opcode(opr);
	ListCell   *lc;

	foreach(lc, rel1->joininfo)
	{
		RestrictInfo *ri = lfirst(lc);
		OpExpr	   *op = (OpExpr *) ri->clause;
		Var		   *l,
				   *r;

		if (!IsA(op, OpExpr) || list_length(op->args) != 2 ||
			get_opcode(op->opno) != eqproc)
			continue;
		l = strip_var(linitial(op->args));
		r = strip_var(lsecond(op->args));
		if (l == NULL || r == NULL)
			continue;
		if ((l->varno == rel1->relid && l->varattno == att1 && r->varno == rel2 && r->varattno == att2) ||
			(r->varno == rel1->relid && r->varattno == att1 && l->varno == rel2 && l->varattno == att2))
			return true;
	}
	return false;
}

/*
 * The constant of a restriction "rel.att = const" on rel, if any.  Returns
 * false when there is none.
 */
static bool
const_restriction(RelOptInfo *rel, AttrNumber att, Oid opr, Datum *value)
{
	RegProcedure eqproc = get_opcode(opr);
	ListCell   *lc;

	foreach(lc, rel->baserestrictinfo)
	{
		RestrictInfo *ri = lfirst(lc);
		OpExpr	   *op = (OpExpr *) ri->clause;
		Var		   *v;
		Node	   *c;

		if (!IsA(op, OpExpr) || list_length(op->args) != 2 ||
			get_opcode(op->opno) != eqproc)
			continue;
		v = strip_var(linitial(op->args));
		c = lsecond(op->args);
		if (v == NULL)
		{
			v = strip_var(lsecond(op->args));
			c = linitial(op->args);
		}
		if (v == NULL || v->varno != rel->relid || v->varattno != att ||
			!IsA(c, Const) || ((Const *) c)->constisnull)
			continue;
		*value = ((Const *) c)->constvalue;
		return true;
	}
	return false;
}

static bool
is_empty_ref(Datum value)
{
	bytea	   *b = DatumGetByteaPP(value);
	const char *p = VARDATA_ANY(b);
	int			len = VARSIZE_ANY_EXHDR(b);

	if (len != REF_LEN)
		return false;
	for (int i = 0; i < len; i++)
		if (p[i] != 0)
			return false;
	return true;
}

/*
 * Frequencies of (kind = v AND ref = empty) for each v, from an extended MCV
 * on (kindatt, refatt).  Returns false when there is no such MCV.
 */
static bool
bytea_eq(Datum a, Datum b)
{
	bytea	   *x = DatumGetByteaPP(a),
			   *y = DatumGetByteaPP(b);

	return VARSIZE_ANY_EXHDR(x) == VARSIZE_ANY_EXHDR(y) &&
		memcmp(VARDATA_ANY(x), VARDATA_ANY(y), VARSIZE_ANY_EXHDR(x)) == 0;
}

typedef struct KindFreq
{
	Datum		value;
	double		freq;
} KindFreq;

static bool
empty_kind_dist(RelOptInfo *rel, AttrNumber kindatt, AttrNumber refatt,
				List **items, double *covered)
{
	ListCell   *lc;

	foreach(lc, rel->statlist)
	{
		StatisticExtInfo *st = lfirst(lc);
		MCVList    *mcv;
		int			ik,
					ir;

		if (st->kind != STATS_EXT_MCV || st->inherit ||
			!bms_is_member(kindatt, st->keys) || !bms_is_member(refatt, st->keys))
			continue;
		ik = bms_member_index(st->keys, kindatt);
		ir = bms_member_index(st->keys, refatt);
		mcv = statext_mcv_load(st->statOid, false);
		*items = NIL;
		*covered = 0;
		for (uint32 i = 0; i < mcv->nitems; i++)
		{
			MCVItem    *it = &mcv->items[i];
			KindFreq   *kf;
			ListCell   *lc2;
			bool		merged = false;

			if (it->isnull[ik] || it->isnull[ir] || !is_empty_ref(it->values[ir]))
				continue;
			/* MCVs on more than two columns list a kind several times */
			foreach(lc2, *items)
			{
				kf = lfirst(lc2);
				if (bytea_eq(kf->value, it->values[ik]))
				{
					kf->freq += it->frequency;
					merged = true;
					break;
				}
			}
			if (!merged)
			{
				kf = palloc(sizeof(KindFreq));
				kf->value = it->values[ik];
				kf->freq = it->frequency;
				*items = lappend(*items, kf);
			}
			*covered += it->frequency;
		}
		return true;
	}
	return false;
}

/* ------------------------------------------------------------------------
 * Reference = reference
 *
 * "A.x = B.x" between two reference columns, with or without their kind and
 * type columns equated next to it.  The core estimates the clause from the
 * reference column alone: for a join with MCV matching, for the inner side
 * of a parameterized scan with 1/n_distinct.  1C references are dominated by
 * empty values (16 zero bytes): every empty value equals every other empty
 * value of the same kind (and type), so an outer row with an empty reference
 * finds all inner rows with an empty reference, typically millions, and an
 * outer row with a non-empty one finds a handful.  1/n_distinct averages the
 * two into a few dozen.
 *
 * The estimate, the same for a join and for the inner side of a nested loop
 * (selectivity = expected matches per outer row / inner rows):
 *
 *	 S = sum over empty groups g of fA(g) * fB(g)
 *	   + non-empty values: MCV matching, the rest spread over n_distinct
 *
 * An empty group is (kind, type) of an empty value when the kind (type)
 * columns of both sides are equated as well, one group "empty" otherwise.
 * The kind and type clauses themselves then get selectivity 1: a non-empty
 * reference determines its kind, and the kinds of empty values are already
 * matched inside S.
 *
 * Group frequencies: from an extended MCV on (kind, reference) when there is
 * one.  Otherwise only what is certain is used: a zero kind is always empty
 * (undefined and primitive values of a composite field), so its frequency is
 * the zero kind's frequency.  Which non-zero kinds the remaining empty values
 * have is unknown: they form one group, matched with probability that two
 * non-zero kinds agree, from the kind columns' MCVs -- what the core assumes
 * for the whole clause, applied to this part only.
 * Empty values of kind zero are split by the type column's MCV (undefined,
 * number, string, ...) when the type columns are equated.
 * ------------------------------------------------------------------------
 */

#define KIND_ANY	(-1)		/* any kind: kinds are not compared */
#define KIND_NZ		(-2)		/* some non-zero kind, which one is unknown */

static bool pair_equated(PlannerInfo *root, Index ra, AttrNumber atta, Index rb,
						 AttrNumber attb, Oid opr);

typedef struct GroupFreq
{
	int64		kind;			/* 4-byte kind as unsigned, KIND_ANY or KIND_NZ */
	int			type;			/* type byte, or -1 */
	double		freq;
} GroupFreq;

typedef struct SideStats
{
	double		nullfrac;
	double		f_empty;
	double		f_nonempty;
	double		nd_nonempty;	/* distinct non-empty values */
	List	   *groups;			/* of GroupFreq: empty values */
	List	   *nzkinds;		/* of GroupFreq: distribution of the non-zero
								 * kinds (sums to 1), for KIND_NZ */
	List	   *nekinds;		/* of GroupFreq: frequency of the non-empty
								 * values of each kind; KIND_ANY for kinds
								 * outside the kind column's MCV list */
	int			nmcv;			/* non-empty MCV values, sorted */
	bytea	  **mcv_vals;
	double	   *mcv_freqs;
} SideStats;

typedef struct PairEst
{
	Index		rti_a;
	AttrNumber	att_a;
	Index		rti_b;
	AttrNumber	att_b;
	bool		use_kind;
	bool		use_type;
	bool		ok;
	double		s_empty;		/* empty-group part of S */
	double		s_nonempty;		/* non-empty part of S */
	SideStats	sa;
	SideStats	sb;
} PairEst;

static int64
kind_key(Datum d)
{
	bytea	   *b = DatumGetByteaPP(d);
	const unsigned char *p = (const unsigned char *) VARDATA_ANY(b);
	int			len = VARSIZE_ANY_EXHDR(b);
	uint64		v = 0;

	if (len > 8)
		return KIND_ANY;
	for (int i = 0; i < len; i++)
		v = (v << 8) | p[i];
	return (int64) v;
}

static int
type_key(Datum d)
{
	bytea	   *b = DatumGetByteaPP(d);

	if (VARSIZE_ANY_EXHDR(b) != 1)
		return -1;
	return ((const unsigned char *) VARDATA_ANY(b))[0];
}

static int
cmp_bytea_ptr(const void *a, const void *b)
{
	const bytea *x = *(const bytea *const *) a;
	const bytea *y = *(const bytea *const *) b;
	int			lx = VARSIZE_ANY_EXHDR(x),
				ly = VARSIZE_ANY_EXHDR(y);
	int			c = memcmp(VARDATA_ANY(x), VARDATA_ANY(y), Min(lx, ly));

	return c != 0 ? c : (lx > ly) - (lx < ly);
}

typedef struct McvItem
{
	bytea	   *val;
	double		freq;
} McvItem;

static int
cmp_mcv_item(const void *a, const void *b)
{
	return cmp_bytea_ptr(&((const McvItem *) a)->val, &((const McvItem *) b)->val);
}

/* MCV values and frequencies of rel.att; false without statistics */
static bool
column_mcv(PlannerInfo *root, RelOptInfo *rel, AttrNumber att, double *nullfrac,
		   double *nd, int *n, Datum **vals, double **freqs)
{
	VariableStatData vardata;
	AttStatsSlot sslot;
	Var		   *var = makeVar(rel->relid, att, BYTEAOID, -1, InvalidOid, 0);
	bool		isdefault;

	*n = 0;
	*vals = NULL;
	*freqs = NULL;
	examine_variable(root, (Node *) var, 0, &vardata);
	if (!HeapTupleIsValid(vardata.statsTuple))
	{
		ReleaseVariableStats(vardata);
		return false;
	}
	*nullfrac = ((Form_pg_statistic) GETSTRUCT(vardata.statsTuple))->stanullfrac;
	if (nd)
		*nd = get_variable_numdistinct(&vardata, &isdefault);
	if (get_attstatsslot(&sslot, vardata.statsTuple, STATISTIC_KIND_MCV,
						 InvalidOid, ATTSTATSSLOT_VALUES | ATTSTATSSLOT_NUMBERS))
	{
		*n = sslot.nvalues;
		*vals = palloc(sizeof(Datum) * Max(sslot.nvalues, 1));
		*freqs = palloc(sizeof(double) * Max(sslot.nvalues, 1));
		for (int i = 0; i < sslot.nvalues; i++)
		{
			(*vals)[i] = PointerGetDatum(PG_DETOAST_DATUM_COPY(sslot.values[i]));
			(*freqs)[i] = sslot.numbers[i];
		}
		free_attstatsslot(&sslot);
	}
	ReleaseVariableStats(vardata);
	return true;
}

static void
add_group(List **groups, int64 kind, int type, double freq)
{
	ListCell   *lc;
	GroupFreq  *g;

	if (freq <= 0)
		return;
	foreach(lc, *groups)
	{
		g = lfirst(lc);
		if (g->kind == kind && g->type == type)
		{
			g->freq += freq;
			return;
		}
	}
	g = palloc(sizeof(GroupFreq));
	g->kind = kind;
	g->type = type;
	g->freq = freq;
	*groups = lappend(*groups, g);
}

static bool side_stats_raw(PlannerInfo *root, RelOptInfo *rel, RefColInfo *ci,
						   bool use_kind, bool use_type, SideStats *ss);
static double nz_share(List *nzkinds, int64 k);

/*
 * Restriction of rel on its reference column against the empty value:
 * 1 for "x = empty", -1 for "x <> empty", 0 for none.  1C writes "field is
 * (not) filled" this way.
 */
static int
empty_restriction(RelOptInfo *rel, AttrNumber att, Oid eqopr)
{
	Oid			neopr = get_negator(eqopr);
	ListCell   *lc;

	foreach(lc, rel->baserestrictinfo)
	{
		RestrictInfo *ri = lfirst(lc);
		OpExpr	   *op = (OpExpr *) ri->clause;
		Var		   *v;
		Node	   *c;

		if (!IsA(op, OpExpr) || list_length(op->args) != 2 ||
			(op->opno != eqopr && op->opno != neopr))
			continue;
		v = strip_var(linitial(op->args));
		c = lsecond(op->args);
		if (v == NULL)
		{
			v = strip_var(lsecond(op->args));
			c = linitial(op->args);
		}
		if (v == NULL || v->varno != rel->relid || v->varattno != att ||
			!IsA(c, Const) || ((Const *) c)->constisnull ||
			!is_empty_ref(((Const *) c)->constvalue))
			continue;
		return op->opno == eqopr ? 1 : -1;
	}
	return 0;
}

/*
 * Condition the side on a restriction "kind IN (...)" (is_type false) or
 * "type IN (...)" (is_type true) of its own relation.  The core multiplies
 * the restriction's selectivity in separately, so S has to be the match
 * probability among the rows that pass it: drop the empty groups the
 * restriction excludes, keep the non-empty mass that remains, divide by the
 * restriction's frequency.  Non-empty values carry kind and type 0x08.
 */
static void
condition_side(PlannerInfo *root, RelOptInfo *rel, AttrNumber att, bool is_type,
			   SideStats *ss)
{
	RefDecl		d;
	RestrictInfo *ri;
	List	   *values;
	ListCell   *lc;
	double		knull,
				pr = 0,
				kept = 0,
				nonempty;
	int			kn;
	Datum	   *kv;
	double	   *kf;
	bool		nonempty_ok = false;
	List	   *groups = NIL;

	if (att == 0)
		return;
	memset(&d, 0, sizeof(d));
	d.discatt = att;
	d.disctype = BYTEAOID;
	if (!disc_restriction(rel, &d, &values, &ri) || values == NIL)
		return;
	if (!column_mcv(root, rel, att, &knull, NULL, &kn, &kv, &kf) || kn == 0)
		return;

	foreach(lc, values)
	{
		Datum		v = PointerGetDatum(lfirst(lc));

		for (int i = 0; i < kn; i++)
			if (bytea_eq(kv[i], v))
				pr += kf[i];
		if (is_type ? type_key(v) == 0x08 : kind_key(v) != 0)
			nonempty_ok = true;
	}
	if (pr <= 0)
		return;					/* values outside the MCV list: leave as is */

	foreach(lc, ss->groups)
	{
		GroupFreq  *g = lfirst(lc);
		bool		keep = false;
		ListCell   *lc2;

		if (g->kind == KIND_NZ)
		{
			/* the share of the restricted kinds among the non-zero ones */
			double		share = 0;

			if (is_type)
			{
				foreach(lc2, values)
					if (type_key(PointerGetDatum(lfirst(lc2))) == 0x08)
						share = 1;
			}
			else
			{
				List	   *nz = NIL;

				foreach(lc2, ss->nzkinds)
				{
					GroupFreq  *k = lfirst(lc2);
					ListCell   *lc3;

					foreach(lc3, values)
						if (kind_key(PointerGetDatum(lfirst(lc3))) == k->kind)
						{
							share += k->freq;
							nz = lappend(nz, k);
							break;
						}
				}
				foreach(lc2, nz)
					((GroupFreq *) lfirst(lc2))->freq /= Max(share, 1e-10);
				ss->nzkinds = nz;
			}
			if (share > 0)
			{
				g->freq *= share;
				kept += g->freq;
				groups = lappend(groups, g);
			}
			continue;
		}

		foreach(lc2, values)
		{
			Datum		v = PointerGetDatum(lfirst(lc2));

			if (is_type)
			{
				if (type_key(v) == 0x08 ? g->kind != 0 :
					(g->kind == 0 || g->kind == KIND_ANY) && (g->type < 0 || g->type == type_key(v)))
					keep = true;
			}
			else if (g->kind == KIND_ANY || g->kind == kind_key(v))
				keep = true;
		}
		if (keep)
		{
			kept += g->freq;
			groups = lappend(groups, g);
		}
	}
	kept = Min(kept, pr);
	nonempty = nonempty_ok ? Max(0.0, Min(ss->f_nonempty, pr - kept)) : 0;

	/* non-empty values by kind: keep the restricted kinds */
	{
		List	   *ne = NIL;
		double		nesum = 0;

		foreach(lc, ss->nekinds)
		{
			GroupFreq  *k = lfirst(lc);
			bool		keepk = false;
			ListCell   *lc2;

			foreach(lc2, values)
			{
				Datum		v = PointerGetDatum(lfirst(lc2));

				if (is_type ? type_key(v) == 0x08 : (k->kind == kind_key(v)))
					keepk = true;
			}
			if (keepk)
			{
				ne = lappend(ne, k);
				nesum += k->freq;
			}
		}
		/* the restricted kinds' non-empty mass is the better number */
		if (ss->nekinds != NIL && !is_type)
			nonempty = Min(nonempty, nesum);
		foreach(lc, ne)
			((GroupFreq *) lfirst(lc))->freq /= pr;
		ss->nekinds = ne;
	}
	/* fewer kinds, fewer distinct non-empty values */
	if (ss->f_nonempty > 0)
		ss->nd_nonempty = Max(1.0, ss->nd_nonempty * nonempty / ss->f_nonempty);
	for (int i = 0; i < ss->nmcv; i++)
		ss->mcv_freqs[i] *= (ss->f_nonempty > 0 ? nonempty / ss->f_nonempty : 0) / pr;
	if (!nonempty_ok)
		ss->nmcv = 0;
	foreach(lc, groups)
		((GroupFreq *) lfirst(lc))->freq /= pr;
	ss->groups = groups;
	ss->f_empty = kept / pr;
	ss->f_nonempty = nonempty / pr;
	ss->nullfrac = 0;
}

/*
 * Statistics of one side of "A.x = B.x", conditional on the side's own
 * restrictions against the empty value, on its kind and on its type; false
 * when the column has none.
 */
static bool
side_stats(PlannerInfo *root, RelOptInfo *rel, RefColInfo *ci, bool use_kind,
		   bool use_type, Oid eqopr, SideStats *ss)
{
	bool		ok = side_stats_raw(root, rel, ci, use_kind, use_type, ss);
	int			er;
	ListCell   *lc;

	if (!ok)
		return false;
	er = empty_restriction(rel, ci->att, eqopr);
	if (er < 0 && ss->f_nonempty > 0)
	{
		/* only non-empty rows: renormalize the non-empty distribution */
		double		scale = 1.0 / ss->f_nonempty;

		for (int i = 0; i < ss->nmcv; i++)
			ss->mcv_freqs[i] *= scale;
		foreach(lc, ss->nekinds)
			((GroupFreq *) lfirst(lc))->freq *= scale;
		ss->f_nonempty = 1.0;
		ss->f_empty = 0;
		ss->nullfrac = 0;
		ss->groups = NIL;
	}
	else if (er > 0 && ss->f_empty > 0)
	{
		double		scale = 1.0 / ss->f_empty;

		foreach(lc, ss->groups)
			((GroupFreq *) lfirst(lc))->freq *= scale;
		ss->f_empty = 1.0;
		ss->f_nonempty = 0;
		ss->nullfrac = 0;
		ss->nmcv = 0;
		ss->nekinds = NIL;
	}
	if (use_kind)
		condition_side(root, rel, ci->discatt, false, ss);
	if (use_type)
		condition_side(root, rel, ci->typeatt, true, ss);
	return true;
}

/*
 * Frequency of the non-empty values of each kind: the kind's frequency minus
 * its empty values (known exactly for kind zero and from an extended MCV,
 * by the kind distribution for the KIND_NZ group).
 */
static void
fill_nekinds(PlannerInfo *root, RelOptInfo *rel, RefColInfo *ci, SideStats *ss)
{
	double		knull,
				sum = 0;
	int			kn;
	Datum	   *kv;
	double	   *kf;
	ListCell   *lc;

	if (ci->discatt == 0 ||
		!column_mcv(root, rel, ci->discatt, &knull, NULL, &kn, &kv, &kf) || kn == 0)
		return;
	for (int i = 0; i < kn; i++)
	{
		int64		k = kind_key(kv[i]);
		double		fe = 0,
					f;

		foreach(lc, ss->groups)
		{
			GroupFreq  *g = lfirst(lc);

			if (g->kind == k)
				fe += g->freq;
			else if (g->kind == KIND_NZ && k != 0)
				fe += g->freq * nz_share(ss->nzkinds, k);
		}
		f = Max(0.0, kf[i] - fe);
		if (f > 0)
			add_group(&ss->nekinds, k, -1, f);
		sum += f;
	}
	if (ss->f_nonempty - sum > 1e-9)
		add_group(&ss->nekinds, KIND_ANY, -1, ss->f_nonempty - sum);
}

/* statistics of one side of "A.x = B.x" from the column's statistics */
static bool
side_stats_raw(PlannerInfo *root, RelOptInfo *rel, RefColInfo *ci, bool use_kind,
			   bool use_type, SideStats *ss)
{
	int			n;
	Datum	   *vals;
	double	   *freqs;
	double		nd;
	List	   *kgroups = NIL;	/* empty values by kind */
	ListCell   *lc;

	memset(ss, 0, sizeof(SideStats));
	if (!column_mcv(root, rel, ci->att, &ss->nullfrac, &nd, &n, &vals, &freqs))
		return false;

	{
		McvItem    *items = palloc(sizeof(McvItem) * Max(n, 1));

		for (int i = 0; i < n; i++)
		{
			if (is_empty_ref(vals[i]))
				ss->f_empty += freqs[i];
			else
			{
				items[ss->nmcv].val = (bytea *) DatumGetPointer(vals[i]);
				items[ss->nmcv].freq = freqs[i];
				ss->nmcv++;
			}
		}
		qsort(items, ss->nmcv, sizeof(McvItem), cmp_mcv_item);
		ss->mcv_vals = palloc(sizeof(bytea *) * Max(ss->nmcv, 1));
		ss->mcv_freqs = palloc(sizeof(double) * Max(ss->nmcv, 1));
		for (int i = 0; i < ss->nmcv; i++)
		{
			ss->mcv_vals[i] = items[i].val;
			ss->mcv_freqs[i] = items[i].freq;
		}
	}
	ss->f_nonempty = Max(0.0, 1.0 - ss->nullfrac - ss->f_empty);
	ss->nd_nonempty = Max(1.0, nd - (ss->f_empty > 0 ? 1 : 0));

	if (!use_kind || ci->discatt == 0)
	{
		if (ss->f_empty > 0)
			add_group(&ss->groups, KIND_ANY, -1, ss->f_empty);
		return true;
	}
	if (ss->f_empty <= 0)
	{
		fill_nekinds(root, rel, ci, ss);
		return true;
	}

	/* empty values by kind: an extended MCV on (kind, ref) first */
	{
		List	   *items;
		double		covered;

		if (empty_kind_dist(rel, ci->discatt, ci->att, &items, &covered) && covered > 0)
		{
			double		scale = ss->f_empty / covered;

			foreach(lc, items)
			{
				KindFreq   *kf = lfirst(lc);

				add_group(&kgroups, kind_key(kf->value), -1, kf->freq * scale);
			}
		}
	}
	if (kgroups == NIL)
	{
		/* a zero kind is always empty; spread the rest by kind frequency */
		double		knull;
		int			kn;
		Datum	   *kv;
		double	   *kf;
		double		fzero = 0,
					fother = 0,
					rest;

		if (!column_mcv(root, rel, ci->discatt, &knull, NULL, &kn, &kv, &kf) || kn == 0)
			add_group(&kgroups, KIND_ANY, -1, ss->f_empty);
		else
		{
			for (int i = 0; i < kn; i++)
			{
				if (kind_key(kv[i]) == 0)
					fzero += kf[i];
				else
					fother += kf[i];
			}
			fzero = Min(fzero, ss->f_empty);
			add_group(&kgroups, 0, -1, fzero);
			rest = ss->f_empty - fzero;

			/*
			 * Which non-zero kinds the remaining empty values have is not
			 * known without an extended MCV: keep them as one group and match
			 * it the way the core would, by the distribution of the kinds.
			 */
			if (rest > 0 && fother > 0)
			{
				add_group(&kgroups, KIND_NZ, -1, rest);
				for (int i = 0; i < kn; i++)
					if (kind_key(kv[i]) != 0)
						add_group(&ss->nzkinds, kind_key(kv[i]), -1, kf[i] / fother);
			}
			else if (rest > 0)
				add_group(&kgroups, KIND_ANY, -1, rest);
		}
	}

	/* split empty values of kind zero by type: undefined, number, string, ... */
	foreach(lc, kgroups)
	{
		GroupFreq  *g = lfirst(lc);
		double		tnull;
		int			tn = 0;
		Datum	   *tv;
		double	   *tf;
		double		fnonref = 0;

		if (g->kind == 0 && use_type && ci->typeatt != 0 &&
			column_mcv(root, rel, ci->typeatt, &tnull, NULL, &tn, &tv, &tf) && tn > 0)
		{
			for (int i = 0; i < tn; i++)
				if (type_key(tv[i]) != 0x08)
					fnonref += tf[i];
			if (fnonref > 0)
			{
				for (int i = 0; i < tn; i++)
					if (type_key(tv[i]) != 0x08)
						add_group(&ss->groups, 0, type_key(tv[i]), g->freq * tf[i] / fnonref);
				continue;
			}
		}
		add_group(&ss->groups, g->kind, -1, g->freq);
	}
	fill_nekinds(root, rel, ci, ss);
	return true;
}

/* probability that the non-zero kinds of two empty values agree */
static double
nz_match(List *ka, List *kb)
{
	ListCell   *la,
			   *lb;
	double		p = 0;

	foreach(la, ka)
	{
		GroupFreq  *x = lfirst(la);

		foreach(lb, kb)
		{
			GroupFreq  *y = lfirst(lb);

			if (x->kind == y->kind)
				p += x->freq * y->freq;
		}
	}
	return p;
}

/* share of the KIND_NZ group of side ss that has kind k */
static double
nz_share(List *nzkinds, int64 k)
{
	ListCell   *lc;

	foreach(lc, nzkinds)
	{
		GroupFreq  *g = lfirst(lc);

		if (g->kind == k)
			return g->freq;
	}
	return 0;
}

/*
 * Probability that an empty value of group ga (side A) equals one of group
 * gb (side B).
 */
static double
group_match(GroupFreq *ga, SideStats *sa, GroupFreq *gb, SideStats *sb)
{
	if (ga->type >= 0 && gb->type >= 0 && ga->type != gb->type)
		return 0;
	if (ga->kind == KIND_ANY || gb->kind == KIND_ANY)
		return 1;
	if (ga->kind == KIND_NZ && gb->kind == KIND_NZ)
		return nz_match(sa->nzkinds, sb->nzkinds);
	if (ga->kind == KIND_NZ)
		return gb->kind == 0 ? 0 : nz_share(sa->nzkinds, gb->kind);
	if (gb->kind == KIND_NZ)
		return ga->kind == 0 ? 0 : nz_share(sb->nzkinds, ga->kind);
	return ga->kind == gb->kind ? 1 : 0;
}

/*
 * The S of "A.x = B.x", computed once per query and pair of columns.  Which
 * companion clauses are equated (kind, type) is fixed once the equivalence
 * classes are, so it is decided here too: the scans over the equivalence
 * classes and the statistics lookups happen once per pair, not once per
 * clause estimate (parameterized paths are not cached by the core).
 */
static PairEst *
pair_est(PlannerInfo *root, QState *qs, Var *a, RefColInfo *ca, Var *b,
		 RefColInfo *cb, Oid opr)
{
	ListCell   *lc;
	PairEst    *pe;
	MemoryContext old;
	bool		use_kind,
				use_type;

	foreach(lc, qs->pairs)
	{
		pe = lfirst(lc);
		if ((pe->rti_a == a->varno && pe->att_a == a->varattno &&
			 pe->rti_b == b->varno && pe->att_b == b->varattno) ||
			(pe->rti_a == b->varno && pe->att_a == b->varattno &&
			 pe->rti_b == a->varno && pe->att_b == a->varattno))
			return pe;
	}

	use_kind = pair_equated(root, a->varno, ca->discatt, b->varno, cb->discatt, opr);
	use_type = use_kind && pair_equated(root, a->varno, ca->typeatt, b->varno, cb->typeatt, opr);

	old = MemoryContextSwitchTo(qctx);
	pe = palloc0(sizeof(PairEst));
	pe->rti_a = a->varno;
	pe->att_a = a->varattno;
	pe->rti_b = b->varno;
	pe->att_b = b->varattno;
	pe->use_kind = use_kind;
	pe->use_type = use_type;
	pe->ok = side_stats(root, find_base_rel(root, a->varno), ca, use_kind, use_type, opr, &pe->sa) &&
		side_stats(root, find_base_rel(root, b->varno), cb, use_kind, use_type, opr, &pe->sb);
	if (pe->ok)
	{
		SideStats  *sa = &pe->sa,
				   *sb = &pe->sb;
		double		m = 0,
					ma = 0,
					mb = 0;
		int			nm = 0,
					i = 0,
					j = 0;

		/* empty groups: equal kind and type, or "any" on either side */
		foreach(lc, sa->groups)
		{
			GroupFreq  *ga = lfirst(lc);
			ListCell   *lc2;

			foreach(lc2, sb->groups)
			{
				GroupFreq  *gb = lfirst(lc2);

				pe->s_empty += ga->freq * gb->freq * group_match(ga, sa, gb, sb);
			}
		}
		pe->s_empty = Min(pe->s_empty, sa->f_empty * sb->f_empty);

		/* non-empty values: merge of sorted MCVs, then the rest uniformly */
		while (i < sa->nmcv && j < sb->nmcv)
		{
			int			c = cmp_bytea_ptr(&sa->mcv_vals[i], &sb->mcv_vals[j]);

			if (c == 0)
			{
				m += sa->mcv_freqs[i] * sb->mcv_freqs[j];
				ma += sa->mcv_freqs[i];
				mb += sb->mcv_freqs[j];
				nm++;
				i++;
				j++;
			}
			else if (c < 0)
				i++;
			else
				j++;
		}
		if (sa->nekinds != NIL && sb->nekinds != NIL && sa->f_nonempty > 0 && sb->f_nonempty > 0)
		{
			/*
			 * Kinds equated: a non-empty value can only equal one of its own
			 * kind.  The rest outside the MCV matches is spread uniformly
			 * inside each kind, over that kind's share of the distinct
			 * values.
			 */
			double		ra = Max(0.0, 1.0 - ma / sa->f_nonempty),
						rb = Max(0.0, 1.0 - mb / sb->f_nonempty),
						u = 0;

			foreach(lc, sa->nekinds)
			{
				GroupFreq  *ka = lfirst(lc);
				ListCell   *lc2;

				foreach(lc2, sb->nekinds)
				{
					GroupFreq  *kb = lfirst(lc2);
					double		nda,
								ndb;

					if (ka->kind != kb->kind)
						continue;
					nda = Max(1.0, (sa->nd_nonempty - nm) * ka->freq / sa->f_nonempty);
					ndb = Max(1.0, (sb->nd_nonempty - nm) * kb->freq / sb->f_nonempty);
					u += ka->freq * ra * kb->freq * rb / Max(nda, ndb);
				}
			}
			pe->s_nonempty = m + u;
		}
		else
			pe->s_nonempty = m +
				Max(0.0, sa->f_nonempty - ma) * Max(0.0, sb->f_nonempty - mb) /
				Max(1.0, Max(sa->nd_nonempty - nm, sb->nd_nonempty - nm));
	}
	qs->pairs = lappend(qs->pairs, pe);
	MemoryContextSwitchTo(old);

	if (refsel_trace && pe->ok)
		elog(NOTICE, "pg_refsel ref=ref: %s.%s = %s.%s%s%s: empty %.4f/%.4f -> %.4g, non-empty nd %.0f/%.0f -> %.4g, S=%g",
			 get_rel_name(planner_rt_fetch(a->varno, root)->relid),
			 get_attname(planner_rt_fetch(a->varno, root)->relid, a->varattno, false),
			 get_rel_name(planner_rt_fetch(b->varno, root)->relid),
			 get_attname(planner_rt_fetch(b->varno, root)->relid, b->varattno, false),
			 use_kind ? " +kind" : "", use_type ? " +type" : "",
			 pe->sa.f_empty, pe->sb.f_empty, pe->s_empty,
			 pe->sa.nd_nonempty, pe->sb.nd_nonempty, pe->s_nonempty,
			 pe->s_empty + pe->s_nonempty);
	return pe;
}

/* are A.att_a and B.att_b equated (equivalence class or outer join clause)? */
static bool
pair_equated(PlannerInfo *root, Index ra, AttrNumber atta, Index rb, AttrNumber attb, Oid opr)
{
	if (atta == 0 || attb == 0)
		return false;
	return ec_has_pair(root, ra, atta, rb, attb) ||
		joininfo_has_pair(find_base_rel(root, ra), atta, rb, attb, opr) ||
		joininfo_has_pair(find_base_rel(root, rb), attb, ra, atta, opr);
}

/* the PairEst of "A.x = B.x" when both are reference columns, else NULL */
static PairEst *
lookup_pair(PlannerInfo *root, QState *qs, Var *a, Var *b, Oid opr)
{
	RefColInfo *ca,
			   *cb;

	if (a == NULL || b == NULL || a->varno == b->varno)
		return NULL;
	if ((ca = find_refcol(find_rel(qs, a->varno), a->varattno)) == NULL ||
		(cb = find_refcol(find_rel(qs, b->varno), b->varattno)) == NULL)
		return NULL;
	return pair_est(root, qs, a, ca, b, cb, opr);
}

/*
 * "A.x = B.x" between two reference columns: S, or -1.  'semi' gives the
 * semi-join selectivity with A outside instead (share of A rows that have a
 * partner).
 */
static double
ref_ref_sel(PlannerInfo *root, Oid opr, List *args, int semi_outer)
{
	QState	   *qs;
	PairEst    *pe;

	if (list_length(args) != 2 || (qs = get_qstate(root, false)) == NULL)
		return -1;
	pe = lookup_pair(root, qs, strip_var(linitial(args)), strip_var(lsecond(args)), opr);
	if (pe == NULL || !pe->ok)
		return -1;

	if (semi_outer > 0)
	{
		SideStats  *so,
				   *si;
		ListCell   *lc;
		double		sel = 0;

		/* the outer side must be one of the two relations */
		if (semi_outer == (int) pe->rti_a)
		{
			so = &pe->sa;
			si = &pe->sb;
		}
		else if (semi_outer == (int) pe->rti_b)
		{
			so = &pe->sb;
			si = &pe->sa;
		}
		else
			return -1;

		/* an empty group of the outer side finds a partner if inner has it */
		foreach(lc, so->groups)
		{
			GroupFreq  *go = lfirst(lc);
			ListCell   *lc2;

			foreach(lc2, si->groups)
			{
				GroupFreq  *gi = lfirst(lc2);

				double		p = group_match(go, so, gi, si);

				if (p > 0)
				{
					/* the outer group finds a partner with probability p */
					sel += go->freq * Min(1.0, p);
					break;
				}
			}
		}
		if (so->nekinds != NIL && si->nekinds != NIL && so->f_nonempty > 0 && si->f_nonempty > 0)
		{
			/* per kind: the share of the outer values that exist inside */
			foreach(lc, so->nekinds)
			{
				GroupFreq  *ko = lfirst(lc);
				ListCell   *lc2;

				foreach(lc2, si->nekinds)
				{
					GroupFreq  *ki = lfirst(lc2);

					if (ko->kind == ki->kind)
					{
						double		ndo = Max(1.0, so->nd_nonempty * ko->freq / so->f_nonempty),
									ndi = Max(1.0, si->nd_nonempty * ki->freq / si->f_nonempty);

						sel += ko->freq * Min(1.0, ndi / ndo);
					}
				}
			}
		}
		else
			sel += so->f_nonempty * Min(1.0, si->nd_nonempty / Max(so->nd_nonempty, 1.0));
		CLAMP_PROBABILITY(sel);
		return sel;
	}
	{
		double		sel = pe->s_empty + pe->s_nonempty;

		CLAMP_PROBABILITY(sel);
		return sel;
	}
}

/*
 * Selectivity of a kind clause implied by reference equality, or -1 if the
 * clause is not one.  'join' says which original estimator applies.
 */
static double
implied_kind_sel(PlannerInfo *root, Oid opr, List *args)
{
	QState	   *qs;
	Var		   *a,
			   *b;
	RelRefs    *ra,
			   *rb;
	RefColInfo *ca,
			   *cb;
	bool		ta,
				tb;

	if (list_length(args) != 2 || (qs = get_qstate(root, false)) == NULL)
		return -1;

	a = strip_var(linitial(args));
	b = strip_var(lsecond(args));

	/* "A.k = const" with "A.x = non-empty const" */
	if ((a == NULL) != (b == NULL))
	{
		Var		   *v = a ? a : b;
		Node	   *c = a ? lsecond(args) : linitial(args);
		Datum		xval;

		if (!IsA(c, Const) || ((Const *) c)->constisnull)
			return -1;
		ra = find_rel(qs, v->varno);
		if ((ca = find_kindcol(ra, v->varattno, &ta)) == NULL)
			return -1;
		if (!const_restriction(find_base_rel(root, v->varno), ca->att, opr, &xval) ||
			is_empty_ref(xval))
			return -1;
		if (refsel_trace)
			elog(NOTICE, "pg_refsel implied: %s.%s = const by %s = const, sel=1",
				 get_rel_name(ra->relid), get_attname(ra->relid, v->varattno, false),
				 get_attname(ra->relid, ca->att, false));
		return 1.0;
	}

	/*
	 * "A.k = B.k" (or "A.t = B.t") with A.x = B.x equated as well: the
	 * reference clause carries the whole estimate (ref_ref_sel matches the
	 * kinds and types of empty values), the kind clause is implied.  Only
	 * when both reference columns have statistics, so that the reference
	 * clause is really estimated by ref_ref_sel.
	 */
	if (a == NULL || b == NULL || a->varno == b->varno)
		return -1;
	ra = find_rel(qs, a->varno);
	rb = find_rel(qs, b->varno);
	if ((ca = find_kindcol(ra, a->varattno, &ta)) == NULL ||
		(cb = find_kindcol(rb, b->varattno, &tb)) == NULL || ta != tb)
		return -1;
	if (!pair_equated(root, a->varno, ca->att, b->varno, cb->att, opr))
		return -1;
	{
		Var		   *xa = makeVar(a->varno, ca->att, BYTEAOID, -1, InvalidOid, 0),
				   *xb = makeVar(b->varno, cb->att, BYTEAOID, -1, InvalidOid, 0);
		PairEst    *pe = lookup_pair(root, qs, xa, xb, opr);

		/* implied only when the reference clause carries this column */
		if (pe == NULL || !pe->ok || (ta ? !pe->use_type : !pe->use_kind))
			return -1;
	}
	if (refsel_trace)
		elog(NOTICE, "pg_refsel implied: %s.%s = %s.%s by %s = %s, sel=1",
			 get_rel_name(ra->relid), get_attname(ra->relid, a->varattno, false),
			 get_rel_name(rb->relid), get_attname(rb->relid, b->varattno, false),
			 get_attname(ra->relid, ca->att, false), get_attname(rb->relid, cb->att, false));
	return 1.0;
}

/* ------------------------------------------------------------------------
 * Estimators
 * ------------------------------------------------------------------------
 */
PG_FUNCTION_INFO_V1(refsel_restrict);
Datum
refsel_restrict(PG_FUNCTION_ARGS)
{
	PlannerInfo *root = (PlannerInfo *) PG_GETARG_POINTER(0);
	Oid			opr = PG_GETARG_OID(1);
	List	   *args = (List *) PG_GETARG_POINTER(2);
	int			varRelid = PG_GETARG_INT32(3);
	OprEntry   *oe;

	if (refsel_enabled && planner_depth > 0)
	{
		double		ks = implied_kind_sel(root, opr, args);

		if (ks >= 0)
			PG_RETURN_FLOAT8(ks);
	}

	if (refsel_enabled && varRelid > 0 && planner_depth > 0)
	{
		bool		direct;
		RefCol	   *rc = match_clause(root, args, varRelid, NULL, &direct);

		if (rc)
		{
			double		pnz = get_pnz(root, rc);
			RelOptInfo *trel = find_base_rel(root, rc->trti);

			if (pnz >= 0)
			{
				double		sel = pnz / Max(trel->tuples, 1.0);

				CLAMP_PROBABILITY(sel);
				if (refsel_trace)
					elog(NOTICE, "pg_refsel restrict: rti %u -> %u, P_nz=%.4f, T.tuples=%.0f, sel=%g",
						 rc->rti, rc->trti, pnz, trel->tuples, sel);
				PG_RETURN_FLOAT8(sel);
			}
		}
	}

	if (refsel_enabled && planner_depth > 0)
	{
		double		sel = ref_ref_sel(root, opr, args, 0);

		if (sel >= 0)
		{
			if (refsel_trace)
				elog(NOTICE, "pg_refsel restrict ref=ref (varRelid %d): sel=%g", varRelid, sel);
			PG_RETURN_FLOAT8(sel);
		}
	}

	ensure_cache();
	oe = find_opr(opr);
	if (oe == NULL)
		return DirectFunctionCall4Coll(eqsel, PG_GET_COLLATION(), PG_GETARG_DATUM(0),
									   PG_GETARG_DATUM(1), PG_GETARG_DATUM(2), PG_GETARG_DATUM(3));
	if (!OidIsValid(oe->oldrest))
		PG_RETURN_FLOAT8(0.5);
	return OidFunctionCall4Coll(oe->oldrest, PG_GET_COLLATION(), PG_GETARG_DATUM(0),
								PG_GETARG_DATUM(1), PG_GETARG_DATUM(2), PG_GETARG_DATUM(3));
}

PG_FUNCTION_INFO_V1(refsel_join);
Datum
refsel_join(PG_FUNCTION_ARGS)
{
	PlannerInfo *root = (PlannerInfo *) PG_GETARG_POINTER(0);
	Oid			opr = PG_GETARG_OID(1);
	List	   *args = (List *) PG_GETARG_POINTER(2);
	JoinType	jointype = (JoinType) PG_GETARG_INT16(3);
	SpecialJoinInfo *sjinfo = (SpecialJoinInfo *) PG_GETARG_POINTER(4);
	OprEntry   *oe;

	if (refsel_enabled && planner_depth > 0 && sjinfo != NULL)
	{
		double		ks = implied_kind_sel(root, opr, args);

		if (ks >= 0)
			PG_RETURN_FLOAT8(ks);
	}

	if (refsel_enabled && planner_depth > 0 && sjinfo != NULL)
	{
		bool		direct = false;
		RefCol	   *rc = match_clause(root, args, 0, sjinfo, &direct);

		if (rc)
		{
			/*
			 * Matched through an equivalence class: the clause compares T.id
			 * with another member that R.ref has already been equated to
			 * below this join, so the R rows reaching here have passed that
			 * equality and their emptiness is no longer known.  Fall back to
			 * plain FK semantics, as the core does for EC-matched keys.
			 */
			double		pnz = direct ? get_pnz(root, rc) : 1.0;
			RelOptInfo *trel = find_base_rel(root, rc->trti);
			double		sel = -1;

			if (pnz >= 0)
			{
				switch (jointype)
				{
					case JOIN_INNER:
					case JOIN_LEFT:
					case JOIN_FULL:
						sel = pnz / Max(trel->tuples, 1.0);
						break;
					case JOIN_SEMI:
					case JOIN_ANTI:
						/* R outside, exactly T inside: FK semantics */
						if (bms_is_member(rc->rti, sjinfo->syn_lefthand) &&
							bms_membership(sjinfo->syn_righthand) == BMS_SINGLETON &&
							bms_is_member(rc->trti, sjinfo->syn_righthand))
							sel = pnz * trel->rows / Max(trel->tuples, 1.0);
						break;
					default:
						break;
				}
			}
			if (sel >= 0)
			{
				CLAMP_PROBABILITY(sel);
				if (refsel_trace)
					elog(NOTICE, "pg_refsel join(%d): rti %u -> %u, P_nz=%.4f, T.rows=%.0f, T.tuples=%.0f, sel=%g",
						 (int) jointype, rc->rti, rc->trti, pnz, trel->rows, trel->tuples, sel);
				PG_RETURN_FLOAT8(sel);
			}
		}
	}

	if (refsel_enabled && planner_depth > 0 && sjinfo != NULL)
	{
		double		sel = -1;

		if (jointype == JOIN_SEMI || jointype == JOIN_ANTI)
		{
			/* the outer side is the Var whose relation is in the LHS */
			Var		   *a = list_length(args) == 2 ? strip_var(linitial(args)) : NULL,
					   *b = list_length(args) == 2 ? strip_var(lsecond(args)) : NULL;

			if (a && b && bms_is_member(a->varno, sjinfo->syn_lefthand) &&
				!bms_is_member(b->varno, sjinfo->syn_lefthand))
				sel = ref_ref_sel(root, opr, args, a->varno);
			else if (a && b && bms_is_member(b->varno, sjinfo->syn_lefthand) &&
					 !bms_is_member(a->varno, sjinfo->syn_lefthand))
				sel = ref_ref_sel(root, opr, args, b->varno);
		}
		else
			sel = ref_ref_sel(root, opr, args, 0);
		if (sel >= 0)
		{
			if (refsel_trace)
				elog(NOTICE, "pg_refsel join ref=ref (%d): sel=%g", (int) jointype, sel);
			PG_RETURN_FLOAT8(sel);
		}
	}

	ensure_cache();
	oe = find_opr(opr);
	if (oe == NULL)
		return DirectFunctionCall5Coll(eqjoinsel, PG_GET_COLLATION(), PG_GETARG_DATUM(0),
									   PG_GETARG_DATUM(1), PG_GETARG_DATUM(2),
									   PG_GETARG_DATUM(3), PG_GETARG_DATUM(4));
	if (!OidIsValid(oe->oldjoin))
		PG_RETURN_FLOAT8(0.5);
	return OidFunctionCall5Coll(oe->oldjoin, PG_GET_COLLATION(), PG_GETARG_DATUM(0),
								PG_GETARG_DATUM(1), PG_GETARG_DATUM(2),
								PG_GETARG_DATUM(3), PG_GETARG_DATUM(4));
}

/* statement trigger on the configuration tables: tell every backend */
PG_FUNCTION_INFO_V1(refsel_invalidate);
Datum
refsel_invalidate(PG_FUNCTION_ARGS)
{
	TriggerData *trigdata = (TriggerData *) fcinfo->context;

	if (!CALLED_AS_TRIGGER(fcinfo))
		elog(ERROR, "refsel_invalidate: not called by trigger manager");
	CacheInvalidateRelcacheByRelid(RelationGetRelid(trigdata->tg_relation));
	return PointerGetDatum(NULL);
}

void
_PG_init(void)
{
	DefineCustomBoolVariable("pg_refsel.enabled",
							 "Use declared references in selectivity estimation.",
							 NULL, &refsel_enabled, true, PGC_USERSET, 0,
							 NULL, NULL, NULL);
	DefineCustomBoolVariable("pg_refsel.trace",
							 "Report every decision and estimate as a NOTICE.",
							 NULL, &refsel_trace, false, PGC_USERSET, 0,
							 NULL, NULL, NULL);
	MarkGUCPrefixReserved("pg_refsel");

	CacheRegisterRelcacheCallback(invalidate_cache, (Datum) 0);

	prev_planner_hook = planner_hook;
	planner_hook = refsel_planner;
	prev_get_relation_info_hook = get_relation_info_hook;
	get_relation_info_hook = refsel_get_relation_info;
}
