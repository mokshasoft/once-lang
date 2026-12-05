#!/bin/bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/sort/run.sh [ROW...] — the sort suite (README.md): each sort x owned/borrowed, in Once
# (the rows with a sort-<row>.once; merge and heap have none, README) and in C (c/: the best shape
# in Once's layout today, c-best, and in the null-nil layout, c-null). All must exit alike (else
# FAIL). Prints instructions:u and best-of-3 cycles:u. Env: LIST_N (default 2000), ONCE, OUT.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
LIST_N=${LIST_N:-2000}
OUT=${OUT:-$(mktemp -d)}
mkdir -p "$OUT"
ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin exe:once 2>/dev/null)}

measure() {
  local st ins best= c
  "$1" </dev/null >/dev/null 2>&1; st=$?
  ins=$(perf stat -x, -e instructions:u "$1" 2>&1 >/dev/null | awk -F, '/instructions/{print $1}')
  for _ in 1 2 3; do
    c=$(perf stat -x, -e cycles:u "$1" 2>&1 >/dev/null | awk -F, '/cycles/{print $1}')
    if [ -z "$best" ] || [ "$c" -lt "$best" ]; then best=$c; fi
  done
  echo "$st $ins $best"
}

rows=("$@")
[ ${#rows[@]} -eq 0 ] && rows=(insertion bubble merge heap)
printf '%-10s %-8s %5s %12s %10s %10s %12s %10s %10s\n' row mode exit once-ins c-best-ins c-null-ins once-cyc c-best-cyc c-null-cyc
for row in "${rows[@]}"; do
  for mode in owned borrowed; do
    b="$OUT/$row-$mode"; M=$(echo "$mode" | tr a-z A-Z)
    gcc -O2 -fwrapv -DLIST_N="$LIST_N" -D"$M" -I"$HERE/c" "$HERE/c/sort-$row.c" -o "$b.best"
    gcc -O2 -fwrapv -DLIST_N="$LIST_N" -D"$M" -DNULLNIL -I"$HERE/c" "$HERE/c/sort-$row.c" -o "$b.null"
    read -r sb ib cb < <(measure "$b.best"); read -r sn in cn < <(measure "$b.null")
    so=$sb; io=-; co=-
    if [ -f "$HERE/sort-$row.once" ]; then
      { cat "$ROOT/bench/cata/list.prelude.once" "$HERE/sort-$row.once"
        printf '\nrun : Mu (K Unit + K Int * Id) -> Int\nrun xs = %s xs\n' "$mode"
        cat "$HERE/sort.main.once"; } | sed "s/BENCH_N/$LIST_N/" > "$b.once"
      (cd "$ROOT" && "$ONCE" build --target x86_64 "$b.once" -o "$b.once.bin" >/dev/null 2>&1) \
        && read -r so io co < <(measure "$b.once.bin") || so=BUILD
    fi
    v=$sb; { [ "$so" = "$sb" ] && [ "$sn" = "$sb" ]; } || v="FAIL:$so/$sb/$sn"
    printf '%-10s %-8s %5s %12s %10s %10s %12s %10s %10s\n' "$row" "$mode" "$v" "$io" "$ib" "$in" "$co" "$cb" "$cn"
  done
done
