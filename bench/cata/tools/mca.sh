#!/usr/bin/env bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/tools/mca.sh [ROW...] — each row's HOT LOOPS, one round as it runs, and llvm-mca's cycles a round
# (a model of the core: no run is timed, so a loaded machine does not skew it; real timings stay the final measure).
#
# For each row (default: every list and bool row) and mode (owned, borrowed) it builds four programs:
#   once     once build --inline-alloc (the allocator in line, as C's pool)
#   hand     hand/<row>.s, linked with Once's runtime objects
#   c-best   c/<row>.c, the old 3-word tagged cell
#   c-null   c/<row>.c -DNULLNIL, the 2-word null-nil cell Once uses
# (C built -no-pie, so gdb's breakpoints are objdump's addresses.) A loop is a backward conditional branch; it is HOT
# when its target is reached MIN_ROUNDS times (default 1000). gdb stops there, then single-steps one round, back to
# the target: the instructions executed, in order (taken jumps followed, a call's callee included), go to llvm-mca.
# Prints per loop: the program, the loop's start, instructions a round, taken branches a round (the model does not
# charge them: a Skylake core takes at most one a cycle, so cycles >= taken), llvm-mca's uops and cycles a round.
#
# Env: MCPU (default skylake), MIN_ROUNDS (1000), LIST_N (50000), TREE_D (14), BOOL_AT (0), ONCE, OUT (work dir).
set -u
HERE="$(cd "$(dirname "$0")/.." && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
MCPU=${MCPU:-skylake}
MIN_ROUNDS=${MIN_ROUNDS:-1000}
LIST_N=${LIST_N:-50000}
TREE_D=${TREE_D:-14}
BOOL_AT=${BOOL_AT:-0}
ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin exe:once 2>/dev/null)}
OUT=${OUT:-$(mktemp -d)}
MCA=${MCA:-llvm-mca}
mkdir -p "$OUT"
for t in gdb objdump "$MCA"; do command -v "$t" >/dev/null || { echo "mca.sh: needs $t" >&2; exit 2; }; done

ty() { case $1 in
  list) echo 'Mu (K Unit + K Int * Id)' ;;
  bool) echo 'Mu (K Unit + K (Unit + Unit) * Id)' ;;
  *)    echo 'Mu (K Unit + Id * (K Int * Id))' ;;
esac; }
assemble() {
  local row=$1 mode=$2 kind=${1%%-*} n
  if [ "$kind" = tree ]; then n=$TREE_D; else n=$LIST_N; fi
  { cat "$HERE/$kind.prelude.once" "$HERE/$row.once"
    printf '\nrun : %s -> Int\nrun xs = %s xs\n' "$(ty "$kind")" "$mode"
    cat "$HERE/$kind.main.once"; } | sed "s/BENCH_N/$n/; s/BENCH_AT/$BOOL_AT/" > "$3"
}

# Once's runtime objects for the hand rows
if [ ! -f "$OUT/rt.Host.Linux.o" ]; then
  printf 'import I.Linux.Syscalls as S\nmain : Act Unit Void\nmain = exit@S . (\\_ -> 0)\n' > "$OUT/rt.once"
  (cd "$ROOT" && "$ONCE" build --save-temps --target x86_64 "$OUT/rt.once" -o "$OUT/rt" >/dev/null 2>&1) \
    || { echo "mca.sh: cannot build the runtime objects" >&2; exit 2; }
fi
RT="$OUT/rt.Host.Linux.o $OUT/rt.Interpretations.Linux.Syscalls.o"

# the gdb script: stop at the loop's start after MIN_ROUNDS arrivals, step one round, print the pcs
cat > "$OUT/round.py" <<'EOF'
import gdb, os
T = int(os.environ["MCA_T"], 16); N = int(os.environ["MCA_N"])
gdb.execute("set pagination off"); gdb.execute("set confirm off")
gdb.execute("break *%d" % T); gdb.execute("ignore 1 %d" % N)
try:
    gdb.execute("run </dev/null >/dev/null 2>&1", to_string=True)
    pcs = []
    for _ in range(2000):
        gdb.execute("stepi", to_string=True)
        pc = int(gdb.parse_and_eval("$pc")) & 0xffffffffffffffff
        if pc == T: break
        pcs.append(pc)
    else:
        pcs = []
    print("ROUND " + " ".join("%x" % p for p in ([T] + pcs if pcs else [])))
except gdb.error:
    print("ROUND")
EOF

# loops BIN — the back edges' targets (a conditional jump to an earlier address)
loops() {
  objdump -d --no-show-raw-insn "$1" | awk '
    /^ *[0-9a-f]+:\t/ { a = strtonum("0x" $1); split($0, f, "\t"); split(f[2], g, " ");
      if (g[1] ~ /^j/ && g[1] != "jmp" && g[2] ~ /^[0-9a-f]+$/ && strtonum("0x" g[2]) < a) print g[2] }' | sort -u
}

# round BIN T — llvm-mca on one round from T: "start ins taken uops cycles" (nothing when the loop is not hot)
round() {
  local bin=$1 t=$2 pcs
  pcs=$(MCA_T=$t MCA_N=$MIN_ROUNDS timeout 120 gdb -batch -nx -x "$OUT/round.py" "$bin" 2>/dev/null | awk '/^ROUND/{ $1=""; print }')
  [ -z "${pcs// /}" ] && return
  objdump -d --no-show-raw-insn "$bin" > "$OUT/dis.txt"
  # the round's instructions in order (targets and comments dropped: llvm-mca streams them), its taken transfers
  awk -v pcs="$pcs" -v out="$OUT/round.s" '
    BEGIN { n = split(pcs, p, " ") }
    /^[0-9a-f]+ <.*>:$/ { sym = $2 }
    /^ *[0-9a-f]+:\t/ { a = $1; sub(/:$/, "", a); split($0, f, "\t"); ins[a] = f[2]; nxt[prev] = a; prev = a; at[a] = sym }
    END {
      taken = 0
      for (i = 1; i <= n; i++) {
        s = ins[p[i]]; sub(/[ \t]*#.*/, "", s); sub(/<.*>/, "", s)
        if (s ~ /^(j|call)/) { split(s, w, " "); s = w[1] " .Lout" }
        print s > out
        j = (i < n) ? p[i+1] : p[1]
        if (nxt[p[i]] != j) taken++
      }
      print ".Lout:" > out
      printf "%s %d %d", at[p[1]], n, taken
    }' "$OUT/dis.txt" > "$OUT/meta.txt"
  local meta mca
  meta=$(cat "$OUT/meta.txt")
  mca=$("$MCA" -mcpu="$MCPU" -iterations=100 "$OUT/round.s" 2>/dev/null | awk '/^Total Cycles:/{c=$3} /^Total uOps:/{u=$3} END{ printf "%.1f %.2f", u/100, c/100 }')
  echo "$meta $mca"
}

rows=("$@")
if [ ${#rows[@]} -eq 0 ]; then
  for f in "$HERE"/list-*.once "$HERE"/bool-*.once; do rows+=("$(basename "$f" .once)"); done
fi
printf '%-13s %-8s %-7s %-40s %5s %6s %6s %7s\n' row mode prog 'loop (start)' ins taken uops cyc/rnd
for row in "${rows[@]}"; do
  kind=${row%%-*}
  case $kind in
    list) cdef="-DLIST_N=$LIST_N" ;;
    bool) cdef="-DLIST_N=$LIST_N -DBOOL_AT=$BOOL_AT" ;;
    *)    cdef="-DTREE_D=$TREE_D" ;;
  esac
  for mode in owned borrowed; do
    b="$OUT/$row-$mode"; M=$(echo "$mode" | tr a-z A-Z); D=""; [ "$mode" = owned ] && D="--defsym OWNED=1"
    assemble "$row" "$mode" "$b.once"
    (cd "$ROOT" && "$ONCE" build --inline-alloc --target x86_64 "$b.once" -o "$b.once.bin" >/dev/null 2>&1)
    as -I "$HERE/hand" --defsym LIST_N="$LIST_N" --defsym TREE_D="$TREE_D" --defsym BOOL_AT="$BOOL_AT" $D "$HERE/hand/$row.s" -o "$b.hand.o" 2>/dev/null \
      && ld -o "$b.hand.bin" "$b.hand.o" $RT 2>/dev/null
    gcc -O2 -fwrapv -no-pie $cdef -D"$M" -I"$HERE/c" "$HERE/c/$row.c" -o "$b.c-best.bin" 2>/dev/null
    gcc -O2 -fwrapv -no-pie $cdef -D"$M" -DNULLNIL -I"$HERE/c" "$HERE/c/$row.c" -o "$b.c-null.bin" 2>/dev/null
    for v in once hand c-best c-null; do
      [ -x "$b.$v.bin" ] || { printf '%-13s %-8s %-7s %s\n' "$row" "$mode" "$v" 'BUILD FAILED'; continue; }
      for t in $(loops "$b.$v.bin"); do
        r=$(round "$b.$v.bin" "$t")
        [ -n "$r" ] && { read -r s n tk u c <<<"$r"; printf '%-13s %-8s %-7s %-40s %5s %6s %6s %7s\n' "$row" "$mode" "$v" "$s 0x$t" "$n" "$tk" "$u" "$c"; }
      done
    done
  done
done
