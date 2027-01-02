#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/audit/round.sh ROW [BUILD-FLAGS...] — what one round of a loop row executes, exactly:
# the row built with 2 and with 3 rounds, each single-stepped under gdb (trace-gdb.py), the
# histograms subtracted. Prints the instructions per round by class (call/ret, sp-adjust,
# mov-stack, ...) and by function, then the split decomp.py makes of it: inside the dup/drop/
# no-op helpers (a lincore function with no arithmetic that calls only helpers), inside the
# out-of-line arith blocks, inside the allocator, and the rest. Default flags: --vcode.
#   bench/audit/round.sh iter                # the --vcode round
#   bench/audit/round.sh call --vcode --inline
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin exe:once 2>/dev/null)}
row=$1; shift
[ $# -eq 0 ] && set -- --vcode
W=$(mktemp -d)
for k in 2 3; do
  if head -1 "$HERE/rows/$row.once" | grep -q '^-- whole:'; then
    sed "s/BENCH_N/$k/" "$HERE/rows/$row.once" > "$W/p$k.once"
  else
    cat "$HERE/loop.head.once" "$HERE/rows/$row.once" "$HERE/loop.tail.once" | sed "s/BENCH_N/$k/" > "$W/p$k.once"
  fi
  (cd "$ROOT" && "$ONCE" build --save-temps --target x86_64 "$@" "$W/p$k.once" -o "$W/p$k" >/dev/null 2>&1) \
    || { echo "round.sh: build failed ($W/p$k.once)" >&2; exit 1; }
  TRACE_OUT="$W/t$k.json" gdb -batch -x "$HERE/trace-gdb.py" --args "$W/p$k" >/dev/null 2>&1
done
python3 "$HERE/decomp.py" "$W/t2.json" "$W/t3.json" "$W/p3.s"
rm -rf "$W"
