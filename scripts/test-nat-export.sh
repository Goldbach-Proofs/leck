#!/bin/sh
set -eu
# Run after Lake has built the worker with the same LECK_GMP_INCLUDE.
lean --root=tests -c .lake/build/NatExport.c tests/NatExport.lean
leanc -O2 .lake/build/NatExport.c lean/native/.lake/build/nat_bytes.o -o .lake/build/NatExport
.lake/build/NatExport
