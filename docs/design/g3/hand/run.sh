#!/usr/bin/env bash
# docs/design/g3/hand/run.sh — builds and measures the G3 hand targets (x86-64, perf instructions:u, best-of-5
# cycles:u). Needs Once's runtime objects: RT_DIR with rt.Host.Linux.o and
# rt.Interpretations.Linux.Syscalls.o (from `once build --save-temps` of any program), and OUT.
# Per round/element = the difference of two sizes (N and 2N), so start-up cost cancels.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
RT_DIR=${RT_DIR:?RT_DIR}; OUT=${OUT:?OUT}; mkdir -p "$OUT"
RT="$RT_DIR/rt.Host.Linux.o $RT_DIR/rt.Interpretations.Linux.Syscalls.o"
ins() { perf stat -x, -e instructions:u "$1" 2>&1 >/dev/null | awk -F, '/instr/{print $1}'; }
cyc() { for _ in 1 2 3 4 5; do perf stat -x, -e cycles:u "$1" 2>&1 >/dev/null | awk -F, '/cycles/{print $1}'; done | sort -n | head -1; }
one() { # FILE VARIANT N1 N2
  local f=$1 v=$2 n1=$3 n2=$4 b="$OUT/${1%.s}-$2"
  for n in $n1 $n2; do as -I "$HERE" --defsym "$v"=1 --defsym N=$n "$HERE/$f" -o "$b-$n.o" && ld -o "$b-$n" "$b-$n.o" $RT; done
  "$b-$n1"; local st=$? a b2 c; a=$(ins "$b-$n1"); b2=$(ins "$b-$n2"); c=$(cyc "$b-$n1")
  printf '%-22s %-6s exit %3s  %8.2f instr  %8.2f cycles (per unit, cycles at N=%s over the run)\n' "$f" "$v" "$st" \
    "$(echo "($b2-$a)/($n2-$n1)" | bc -l)" "$(echo "$c/$n1" | bc -l)" "$n1"
}
for v in IDEAL NOG3 G3 G3X; do one iter.s $v 1000000 2000000; done
for v in G5 G5G3 G5G3F1 SYSV; do one call.s $v 1000000 2000000; done
for v in BUILD DROP G3 G3X; do one list-general-walk.s $v 20000 40000; done
