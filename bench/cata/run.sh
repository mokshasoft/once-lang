#!/usr/bin/env bash
#
# bench/cata/run.sh — the cata suite: every cata flavour (a row, list-*.once and
# tree-*.once) x linearity (owned: the input is consumed; borrowed: the input is
# used again afterwards), in Once and in C. See README.md for the table.
#
#   bench/cata/run.sh [ROW...]        # all rows when none given (e.g. list-map tree-sum)
#
# For each row and mode it builds and runs, x86_64 native:
#   once      once build (room checks on)
#   once-u    once build --unchecked (no room checks: the checks' cost is once - once-u)
#   c-rec     the C a functional programmer writes: a recursive function per cata,
#             a fresh cell per output node, each owned input cell freed (Once's
#             semantics compiled by gcc -O2; the "general cata" codegen in C)
#   c-best    the specialised shape a codegen could emit per flavour: loops,
#             destination passing, in place over owned data, an explicit stack
#   c-null    (list and bool rows) c-best with -DNULLNIL: nil the null pointer, a cons cell 2 words (payload, link),
#             the layout Once's lowering uses — the fair C baseline for those rows (c-best keeps the old 3-word tagged cell)
# and checks that all of them exit with the same code (a wrong answer prints FAIL).
# Prints user-mode instructions retired (perf) and cycles, per program.
# Env: LIST_N (default 50000 elements), TREE_D (default 14 levels), BOOL_AT (bool-* rows: the
#      1-based position of the row's zero, default 0 = none), ONCE (compiler),
#      CC (default gcc), OUT (work dir, default a temp dir), ONCE_FLAGS (extra flags for both Once builds, e.g.
#      --inline-alloc: the allocator in line, as c-best's pool).

set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
LIST_N=${LIST_N:-50000}
TREE_D=${TREE_D:-14}
BOOL_AT=${BOOL_AT:-0}
ONCE_FLAGS=${ONCE_FLAGS:-}
CC=${CC:-gcc}
ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin once 2>/dev/null)}
OUT=${OUT:-$(mktemp -d)}
mkdir -p "$OUT"
command -v perf >/dev/null || { echo "run.sh: needs perf" >&2; exit 2; }
[ -x "$ONCE" ] || { echo "run.sh: no once compiler ($ONCE)" >&2; exit 2; }

# assemble ROW MODE FILE — the Once program of ROW in MODE
assemble() {
  local row=$1 mode=$2 kind=${1%%-*} n
  if [ "$kind" = tree ]; then n=$TREE_D; else n=$LIST_N; fi
  {
    cat "$HERE/$kind.prelude.once" "$HERE/$row.once"
    printf '\nrun : %s -> Int\nrun xs = %s xs\n' "$(ty "$kind")" "$mode"
    cat "$HERE/$kind.main.once"
  } | sed "s/BENCH_N/$n/; s/BENCH_AT/$BOOL_AT/" > "$3"
}
ty() { case $1 in
  list) echo 'Mu (K Unit + K Int * Id)' ;;
  bool) echo 'Mu (K Unit + K (Unit + Unit) * Id)' ;;
  *)    echo 'Mu (K Unit + Id * (K Int * Id))' ;;
esac; }

# measure BIN — "status instructions cycles" (best cycles of 3)
measure() {
  local st ins cyc best=
  "$1" </dev/null >/dev/null 2>&1; st=$?
  ins=$(perf stat -x, -e instructions:u "$1" </dev/null 2>&1 >/dev/null | awk -F, '/instructions/{print $1}')
  for _ in 1 2 3; do
    cyc=$(perf stat -x, -e cycles:u "$1" </dev/null 2>&1 >/dev/null | awk -F, '/cycles/{print $1}')
    if [ -z "$best" ] || [ "$cyc" -lt "$best" ] 2>/dev/null; then best=$cyc; fi
  done
  echo "$st ${ins:-NA} ${best:-NA}"
}

rows=("$@")
if [ ${#rows[@]} -eq 0 ]; then
  for f in "$HERE"/list-*.once "$HERE"/bool-*.once "$HERE"/tree-*.once; do rows+=("$(basename "$f" .once)"); done
fi

printf '%-13s %-8s %4s %12s %12s %12s %12s %12s  %8s %8s %8s  %s\n' row mode exit \
  once once-u c-rec c-best c-null once/rec once/best once/null "(instructions; cycles below)"
for row in "${rows[@]}"; do
  kind=${row%%-*}
  case $kind in
    list) cdef="-DLIST_N=$LIST_N" ;;
    bool) cdef="-DLIST_N=$LIST_N -DBOOL_AT=$BOOL_AT" ;;
    *)    cdef="-DTREE_D=$TREE_D" ;;
  esac
  for mode in owned borrowed; do
    b="$OUT/$row-$mode"
    assemble "$row" "$mode" "$b.once"
    declare -A st=() ins=() cyc=()
    ok=1
    (cd "$ROOT" && "$ONCE" build $ONCE_FLAGS --target x86_64 "$b.once" -o "$b.once.bin" >"$b.log" 2>&1) || ok=0
    (cd "$ROOT" && "$ONCE" build $ONCE_FLAGS --unchecked --target x86_64 "$b.once" -o "$b.once-u.bin" >>"$b.log" 2>&1) || ok=0
    m=$(echo "$mode" | tr a-z A-Z)
    $CC -O2 -fwrapv $cdef -D"$m" -DREC -I"$HERE/c" "$HERE/c/$row.c" -o "$b.c-rec.bin" 2>>"$b.log" || ok=0
    $CC -O2 -fwrapv $cdef -D"$m" -I"$HERE/c" "$HERE/c/$row.c" -o "$b.c-best.bin" 2>>"$b.log" || ok=0
    vs="once once-u c-rec c-best"
    if [ "$kind" != tree ]; then
      $CC -O2 -fwrapv $cdef -D"$m" -DNULLNIL -I"$HERE/c" "$HERE/c/$row.c" -o "$b.c-null.bin" 2>>"$b.log" || ok=0
      vs="$vs c-null"
    fi
    if [ $ok = 0 ]; then printf '%-13s %-8s BUILD FAILED (%s)\n' "$row" "$mode" "$b.log"; continue; fi
    st[c-null]=NA; ins[c-null]=NA; cyc[c-null]=NA
    for v in $vs; do
      read -r st[$v] ins[$v] cyc[$v] < <(measure "$b.$v.bin")
    done
    verdict=${st[once]}
    for v in $vs; do [ "${st[$v]}" = "${st[once]}" ] || verdict="FAIL:${st[once]}/${st[once-u]}/${st[c-rec]}/${st[c-best]}/${st[c-null]}"; done
    ratio() { awk -v a="$1" -v b="$2" 'BEGIN{ if (b+0>0) printf "%.1fx", a/b; else print "NA" }'; }
    printf '%-13s %-8s %4s %12s %12s %12s %12s %12s  %8s %8s %8s\n' "$row" "$mode" "$verdict" \
      "${ins[once]}" "${ins[once-u]}" "${ins[c-rec]}" "${ins[c-best]}" "${ins[c-null]}" \
      "$(ratio "${ins[once]}" "${ins[c-rec]}")" "$(ratio "${ins[once]}" "${ins[c-best]}")" "$(ratio "${ins[once]}" "${ins[c-null]}")"
    printf '%-13s %-8s %4s %12s %12s %12s %12s %12s  %8s %8s %8s\n' "" "cycles" "" \
      "${cyc[once]}" "${cyc[once-u]}" "${cyc[c-rec]}" "${cyc[c-best]}" "${cyc[c-null]}" \
      "$(ratio "${cyc[once]}" "${cyc[c-rec]}")" "$(ratio "${cyc[once]}" "${cyc[c-best]}")" "$(ratio "${cyc[once]}" "${cyc[c-null]}")"
  done
done
