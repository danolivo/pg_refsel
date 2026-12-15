MODULE_big = pg_refsel
OBJS = pg_refsel.o
EXTENSION = pg_refsel
DATA = pg_refsel--0.1.sql
PGFILEDESC = "pg_refsel - selectivity of undeclared references"

REGRESS = pg_refsel

PG_CONFIG ?= pg_config
PGXS := $(shell $(PG_CONFIG) --pgxs)
include $(PGXS)
