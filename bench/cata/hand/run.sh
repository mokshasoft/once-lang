#!/bin/bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/run.sh [ROW...] — the hand-written ideal rows against C (README.md).
# Each row × owned/borrowed: the hand .s (null-nil layout, linked with Once's runtime objects),
# c-best (C's best shape in Once's layout today) and c-null (the same in the null-nil layout, the
# layout a C programmer writes); all must exit alike (else FAIL). Prints instructions:u and
# best-of-5 cycles:u of the whole program, and the row alone: the least of 15 TSC readings around
# `run` (TIMING builds, which write the ticks to fd 3), with hand / c-null for both.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
LIST_N=${LIST_N:-20000}
V=${V:-}        # a hand variant: <row>$V.s (e.g. V=.chunk ASX="--defsym K=8", V=.fused)
ASX=${ASX:-}    # extra assembler flags for the hand code (shown in the row column)
TREE_D=${TREE_D:-14}
BOOL_AT=${BOOL_AT:-}  # bool-* rows: the 1-based position of the row's zero (unset: none), to hand and C alike
BA=; BC=; [ -n "$BOOL_AT" ] && { BA="--defsym BOOL_AT=$BOOL_AT"; BC="-DBOOL_AT=$BOOL_AT"; }
OUT=${OUT:-$(mktemp -d)}
mkdir -p "$OUT"
ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin exe:once 2>/dev/null)}
C="$HERE/../c"

# Once's runtime objects (_start, once_exhausted, the exit stub), from any program
if [ ! -f "$OUT/rt.Host.Linux.o" ]; then
  printf 'main : Act Unit Void\nmain = exit@S . (\\_ -> 0)\n' | cat <(echo 'import I.Linux.Syscalls as S') - > "$OUT/rt.once"
  (cd "$ROOT" && "$ONCE" build --save-temps --target x86_64 "$OUT/rt.once" -o "$OUT/rt" >/dev/null 2>&1) \
    || { echo "run.sh: cannot build the runtime objects" >&2; exit 2; }
fi
RT="$OUT/rt.Host.Linux.o $OUT/rt.Interpretations.Linux.Syscalls.o"

measure() {
  local st ins best= c
  "$1" </dev/null >/dev/null 2>&1; st=$?
  ins=$(perf stat -x, -e instructions:u "$1" 2>&1 >/dev/null | awk -F, '/instructions/{print $1}')
  for _ in 1 2 3 4 5; do
    c=$(perf stat -x, -e cycles:u "$1" 2>&1 >/dev/null | awk -F, '/cycles/{print $1}')
    if [ -z "$best" ] || [ "$c" -lt "$best" ]; then best=$c; fi
  done
  echo "$st $ins $best"
}

tsc() {
  local m= t
  for _ in $(seq 15); do
    "$1" 3>"$OUT/tsc" >/dev/null 2>&1; t=$(od -An -t u8 "$OUT/tsc" | tr -d ' ')
    if [ -z "$m" ] || [ "$t" -lt "$m" ]; then m=$t; fi
  done
  echo "$m"
}

rows=("$@")
[ ${#rows[@]} -eq 0 ] && rows=(list-drop list-sum list-foldl list-map list-filter list-expand list-rev list-general list-scan list-count bool-and bool-or tree-drop tree-sum tree-height tree-general tree-map tree-mirror tree-prune tree-flatten)
printf '%-34s %-8s %5s %9s %9s %9s %9s %9s %9s %8s %8s  %s\n' row mode exit hand-ins c-null-ins c-best-ins hand-cyc c-null-cyc c-best-cyc hand-row c-null-row 'hand/c-null (ins, cyc, row)'
for row in "${rows[@]}"; do
  for mode in owned borrowed; do
    b="$OUT/$row-$mode"; M=$(echo "$mode" | tr a-z A-Z); D=""; [ "$mode" = owned ] && D="--defsym OWNED=1"
    as -I "$HERE" --defsym LIST_N="$LIST_N" --defsym TREE_D="$TREE_D" $BA $ASX $D "$HERE/$row$V.s" -o "$b.o" && ld -o "$b.hand" "$b.o" $RT || { echo "$row $mode: hand BUILD FAILED"; continue; }
    gcc -O2 -fwrapv -DLIST_N="$LIST_N" -DTREE_D="$TREE_D" $BC -D"$M" -I"$C" "$C/$row.c" -o "$b.best"
    gcc -O2 -fwrapv -DLIST_N="$LIST_N" -DTREE_D="$TREE_D" $BC -D"$M" -DNULLNIL -I"$C" "$C/$row.c" -o "$b.null"
    as -I "$HERE" --defsym LIST_N="$LIST_N" --defsym TREE_D="$TREE_D" $BA --defsym TIMING=1 $ASX $D "$HERE/$row$V.s" -o "$b.t.o" && ld -o "$b.t.hand" "$b.t.o" $RT
    gcc -O2 -fwrapv -DLIST_N="$LIST_N" -DTREE_D="$TREE_D" $BC -D"$M" -DNULLNIL -DTIMING -I"$C" "$C/$row.c" -o "$b.t.null"
    th=$(tsc "$b.t.hand"); tn=$(tsc "$b.t.null")
    read -r sh ih ch < <(measure "$b.hand"); read -r sb ib cb < <(measure "$b.best"); read -r sr ir cr < <(measure "$b.null")
    v=$sh; { [ "$sh" = "$sb" ] && [ "$sh" = "$sr" ]; } || v="FAIL:$sh/$sb/$sr"
    printf '%-34s %-8s %5s %9s %9s %9s %9s %9s %9s %8s %8s  %.2f %.2f %.2f\n' "$row$V${ASX:+:${ASX// /}}" "$mode" "$v" "$ih" "$ir" "$ib" "$ch" "$cr" "$cb" "$th" "$tn" \
      "$(echo "$ih/$ir" | bc -l)" "$(echo "$ch/$cr" | bc -l)" "$(echo "$th/$tn" | bc -l)"
  done
done
