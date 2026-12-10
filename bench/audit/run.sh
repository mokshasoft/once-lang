#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/audit/run.sh — the T4d codegen audit (plan 0.159 T4d; README.md): one small program per
# CCC IR construct, measured on Once's two x86_64 paths against C and a hand target.
#
#   bench/audit/run.sh                  # the loop rows, then the cata rows
#   bench/audit/run.sh loop [ROW...]    # loop rows only (rows/<row>.once)
#   bench/audit/run.sh cata [ROW...]    # cata rows only (bench/cata/<row>.once, read only)
#
# LOOP ROWS. A row is joined as loop.head.once + rows/<row>.once + loop.tail.once (a row whose
# first line says `-- whole:` is a whole program). The driver is an Iter of N rounds; the row's
# construct sits in the round. Columns:
#   d     once build                    (the default, slot path)
#   v     once build --vcode            (the register path)
#   vi    once build --vcode --inline   (every definition inlined)
#   c     gcc -O2 -fwrapv c/loop.c -DR_<row>
#   h     hand/loop.s --defsym R_<row>=1 (and a variant column hx where the row has one)
# Every column must exit alike (else FAIL). Per column: instructions:u, best-of-3 cycles:u,
# .text bytes, max RSS (KB: heap + stack pages touched). The cost of a construct per use is
# (row - iter) / N instructions, in the same column.
#
# CATA ROWS. bench/cata's rows (its prelude/row/main, joined as bench/cata/run.sh joins them),
# owned and borrowed: d, v, c-null (bench/cata/c, the null-nil layout) and the hand row
# (bench/cata/hand). Per element: (row - the drop row of the same mode) / LIST_N.
#
# Env: N (loop rounds, default 1000000), LIST_N (default 20000: the lent folds abort past
# 50000 on both paths, D754), TREE_D (default 14), ONCE, OUT (work dir).

set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
CATA="$ROOT/bench/cata"
N=${N:-1000000}
LIST_N=${LIST_N:-20000}
TREE_D=${TREE_D:-14}
ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin exe:once 2>/dev/null)}
OUT=${OUT:-$(mktemp -d)}
mkdir -p "$OUT"
command -v perf >/dev/null || { echo "run.sh: needs perf" >&2; exit 2; }
[ -x "$ONCE" ] || { echo "run.sh: no once compiler ($ONCE)" >&2; exit 2; }

# Once's runtime objects (_start, once_exhausted, the exit stub), for the hand code
if [ ! -f "$OUT/rt.Host.Linux.o" ]; then
  printf 'import I.Linux.Syscalls as S\nmain : Act Unit Void\nmain = exit@S . (\\_ -> 0)\n' > "$OUT/rt.once"
  (cd "$ROOT" && "$ONCE" build --save-temps --target x86_64 "$OUT/rt.once" -o "$OUT/rt" >/dev/null 2>&1) \
    || { echo "run.sh: cannot build the runtime objects" >&2; exit 2; }
fi
RT="$OUT/rt.Host.Linux.o $OUT/rt.Interpretations.Linux.Syscalls.o"

# measure BIN — "status instructions cycles text maxrss"
measure() {
  local st ins cyc best= txt rss
  [ -x "$1" ] || { echo "NA NA NA NA NA"; return; }
  "$1" </dev/null >/dev/null 2>&1; st=$?
  ins=$(perf stat -x, -e instructions:u "$1" </dev/null 2>&1 >/dev/null | awk -F, '/instructions/{print $1}')
  for _ in 1 2 3; do
    cyc=$(perf stat -x, -e cycles:u "$1" </dev/null 2>&1 >/dev/null | awk -F, '/cycles/{print $1}')
    if [ -z "$best" ] || [ "$cyc" -lt "$best" ] 2>/dev/null; then best=$cyc; fi
  done
  txt=$(size -A "$1" | awk '$1==".text"{print $2}')
  rss=$(/usr/bin/time -f %M "$1" </dev/null 2>&1 >/dev/null | tail -1)
  echo "$st ${ins:-NA} ${best:-NA} ${txt:-NA} ${rss:-NA}"
}

# once BIN-BASE SRC FLAGS... — build with the given flags (log in BIN-BASE.log)
once_build() {
  local b=$1 src=$2; shift 2
  (cd "$ROOT" && "$ONCE" build --save-temps --target x86_64 "$@" "$src" -o "$b") >"$b.log" 2>&1 || rm -f "$b"
}

per() { awk -v a="$1" -v b="$2" -v n="$3" 'BEGIN{ if (a ~ /^[0-9]+$/ && b ~ /^[0-9]+$/) printf "%.1f", (a-b)/n; else print "NA" }'; }

loop_rows() {
  local rows=("$@") row b src R cols st verdict hx
  if [ ${#rows[@]} -eq 0 ]; then
    # iter first: every other row is measured against it
    rows=(iter); for f in "$HERE"/rows/*.once; do r=$(basename "$f" .once); [ "$r" = iter ] || rows+=("$r"); done
  fi
  echo "# loop rows: N=$N rounds; per use = (row - iter) / N instructions, per column"
  printf '%-13s %-3s %5s %12s %12s %7s %7s  %8s\n' row col exit instructions cycles text rss-KB per-use
  declare -A base=()
  for row in "${rows[@]}"; do
    b="$OUT/loop-$row"; src="$b.once"
    if head -1 "$HERE/rows/$row.once" | grep -q '^-- whole:'; then
      sed "s/BENCH_N/$N/" "$HERE/rows/$row.once" > "$src"
    else
      cat "$HERE/loop.head.once" "$HERE/rows/$row.once" "$HERE/loop.tail.once" | sed "s/BENCH_N/$N/" > "$src"
    fi
    R=R_$(echo "$row" | tr - _)
    once_build "$b.d" "$src"
    once_build "$b.v" "$src" --vcode
    once_build "$b.vi" "$src" --vcode --inline
    gcc -O2 -fwrapv -DN="$N" -D"$R" "$HERE/c/loop.c" -o "$b.c" 2>"$b.c.log" || rm -f "$b.c"
    as --defsym "$R"=1 --defsym N="$N" "$HERE/hand/loop.s" -o "$b.h.o" && ld -o "$b.h" "$b.h.o" $RT || rm -f "$b.h"
    cols=(d v vi c h)
    hx=
    case $row in nu) hx="KNOWN" ;; in-cata-*) hx="FUSED" ;; esac
    if [ -n "$hx" ]; then
      as --defsym "$R"=1 --defsym N="$N" --defsym "$hx"=1 "$HERE/hand/loop.s" -o "$b.hx.o" && ld -o "$b.hx" "$b.hx.o" $RT || rm -f "$b.hx"
      cols+=(hx)
    fi
    declare -A res=()
    for c in "${cols[@]}"; do res[$c]=$(measure "$b.$c"); done
    verdict=ok; st=
    for c in "${cols[@]}"; do
      s=${res[$c]%% *}
      [ -z "$st" ] && st=$s
      [ "$s" = "$st" ] || verdict=FAIL
    done
    for c in "${cols[@]}"; do
      read -r s ins cyc txt rss <<<"${res[$c]}"
      [ "$row" = iter ] && base[$c]=$ins
      bc=$c; [ "$c" = hx ] && bc=h
      printf '%-13s %-3s %5s %12s %12s %7s %7s  %8s\n' "$row" "$c" "$s${verdict/ok/}" "$ins" "$cyc" "$txt" "$rss" \
        "$(per "$ins" "${base[$bc]:-NA}" "$N")"
    done
  done
}

# assemble ROW MODE FILE — bench/cata's joining (bench/cata/run.sh `assemble`)
cata_assemble() {
  local row=$1 mode=$2 kind=${1%%-*} n ty
  if [ "$kind" = tree ]; then n=$TREE_D; ty='Mu (K Unit + Id * (K Int * Id))'; else n=$LIST_N; ty='Mu (K Unit + K Int * Id)'; fi
  {
    cat "$CATA/$kind.prelude.once" "$CATA/$row.once"
    printf '\nrun : %s -> Int\nrun xs = %s xs\n' "$ty" "$mode"
    cat "$CATA/$kind.main.once"
  } | sed "s/BENCH_N/$n/; s/BENCH_AT/0/" > "$3"
}

cata_rows() {
  local rows=("$@") row mode b M D kind
  [ ${#rows[@]} -eq 0 ] && rows=(list-drop list-sum list-count list-general list-foldl list-map list-rev tree-drop tree-sum tree-general tree-map)
  echo "# cata rows: LIST_N=$LIST_N, TREE_D=$TREE_D; per element = (row - drop row, same mode) / LIST_N (lists only)"
  printf '%-13s %-8s %-3s %5s %12s %12s %7s %7s  %8s\n' row mode col exit instructions cycles text rss-KB per-elem
  declare -A drop=()
  for row in "${rows[@]}"; do
    kind=${row%%-*}
    for mode in owned borrowed; do
      b="$OUT/cata-$row-$mode"; M=$(echo "$mode" | tr a-z A-Z); D=; [ "$mode" = owned ] && D="--defsym OWNED=1"
      cata_assemble "$row" "$mode" "$b.once"
      once_build "$b.d" "$b.once"
      once_build "$b.v" "$b.once" --vcode
      gcc -O2 -fwrapv -DLIST_N="$LIST_N" -DTREE_D="$TREE_D" -D"$M" -DNULLNIL -I"$CATA/c" "$CATA/c/$row.c" -o "$b.c" 2>"$b.c.log" || rm -f "$b.c"
      as -I "$CATA/hand" --defsym LIST_N="$LIST_N" --defsym TREE_D="$TREE_D" $D "$CATA/hand/$row.s" -o "$b.h.o" 2>"$b.h.log" && ld -o "$b.h" "$b.h.o" $RT 2>>"$b.h.log" || rm -f "$b.h"
      declare -A res=()
      verdict=ok; st=
      for c in d v c h; do
        res[$c]=$(measure "$b.$c"); s=${res[$c]%% *}
        [ -z "$st" ] && st=$s
        [ "$s" = "$st" ] || verdict=FAIL
      done
      for c in d v c h; do
        read -r s ins cyc txt rss <<<"${res[$c]}"
        [ "$row" = "$kind-drop" ] && drop[$kind-$mode-$c]=$ins
        pe=NA; [ "$kind" = list ] && pe=$(per "$ins" "${drop[$kind-$mode-$c]:-NA}" "$LIST_N")
        printf '%-13s %-8s %-3s %5s %12s %12s %7s %7s  %8s\n' "$row" "$mode" "$c" "$s${verdict/ok/}" "$ins" "$cyc" "$txt" "$rss" "$pe"
      done
    done
  done
}

case "${1:-all}" in
  loop) shift; loop_rows "$@" ;;
  cata) shift; cata_rows "$@" ;;
  all)  loop_rows; echo; cata_rows ;;
  *)    echo "usage: run.sh [loop|cata] [ROW...]" >&2; exit 2 ;;
esac
