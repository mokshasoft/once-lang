#!/bin/bash
# SPDX-License-Identifier: AGPL-3.0-or-later
# Copyright (C) 2025-2026 Jonas Claesson
#
# bench/cata/hand/run-arch.sh ARCH [ROW...] — run.sh for the other two arches (ARCH x86_32 or riscv64):
# the hand row <ARCH>/<row>.s (null-nil layout, linked with Once's Host object for that arch), C's
# best shape in the null-nil layout (c-null) and in Once's layout (c-best), built without a C
# library (../c/freestanding/), and Once itself (`once build --vcode`, ONCE_VCODE=0 to skip). All
# but Once must exit alike (else FAIL); Once's exit is shown apart (riscv64 --vcode exits are wrong
# today: plan 0.111, the exit argument in t0).
#   x86_32:  native; instructions:u and best-of-5 cycles:u (perf).
#   riscv64: qemu-riscv64; the exact count of executed instructions (one instruction per
#            translation block, every block logged); no cycles (an emulator has none to give).
# Rows: list-map, build (the `ana` loop, build.s). Env: LIST_N (20000), V/ASX as run.sh, OUT.
set -u
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../../.." && pwd)"
ARCH=${1:?usage: run-arch.sh x86_32|riscv64 [ROW...]}; shift
LIST_N=${LIST_N:-20000}
V=${V:-}; ASX=${ASX:-}
ONCE_VCODE=${ONCE_VCODE:-1}
OUT=${OUT:-$(mktemp -d)}
mkdir -p "$OUT"
ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin exe:once 2>/dev/null)}
C="$HERE/../c"; FS="$C/freestanding"
case $ARCH in
  x86_32)
    AS_H() { as --32 "$@"; }; LD_H() { ld -m elf_i386 "$@"; }
    CC_H() { gcc -m32 -fno-pic -fno-stack-protector -fno-asynchronous-unwind-tables "$@"; }
    ONCE_ENV=(); IARGS=() ;;
  riscv64)
    X=riscv64-unknown-linux-gnu
    AS_H() { $X-as "$@"; }; LD_H() { $X-ld --no-relax "$@"; }
    CC_H() { $X-gcc -fno-pic -mno-relax -fno-asynchronous-unwind-tables "$@"; }
    ONCE_ENV=(AS=$X-as LD=$X-ld OBJCOPY=$X-objcopy); IARGS=(-I:riscv64 I.Linux.Syscalls --strata "$ROOT/Strata") ;;
  *) echo "run-arch.sh: ARCH is x86_32 or riscv64" >&2; exit 2 ;;
esac

if [ ! -f "$OUT/rt.Host.Linux.o" ]; then
  printf 'import I.Linux.Syscalls as S\nmain : Act Unit Void\nmain = exit@S . (\\_ -> 0)\n' > "$OUT/rt.once"
  (cd "$ROOT" && env "${ONCE_ENV[@]}" "$ONCE" build --save-temps --target "$ARCH" "${IARGS[@]}" "$OUT/rt.once" -o "$OUT/rt" >/dev/null 2>&1) \
    || { echo "run-arch.sh: cannot build the runtime objects" >&2; exit 2; }
fi
RT="$OUT/rt.Host.Linux.o"

run_() { if [ "$ARCH" = riscv64 ]; then qemu-riscv64 "$1"; else "$1"; fi </dev/null >/dev/null 2>&1; echo $?; }
# "instructions cycles" (riscv64: cycles NA)
measure() {
  local c best= ins
  if [ "$ARCH" = riscv64 ]; then
    ins=$(qemu-riscv64 -one-insn-per-tb -d exec,nochain -D /dev/fd/3 "$1" 3>&1 >/dev/null 2>/dev/null </dev/null | grep -c '^Trace')
    echo "$ins NA"; return
  fi
  ins=$(perf stat -x, -e instructions:u "$1" </dev/null 2>&1 >/dev/null | awk -F, '/instructions/{print $1}')
  for _ in 1 2 3 4 5; do
    c=$(perf stat -x, -e cycles:u "$1" </dev/null 2>&1 >/dev/null | awk -F, '/cycles/{print $1}')
    if [ -z "$best" ] || [ "$c" -lt "$best" ]; then best=$c; fi
  done
  echo "$ins $best"
}
cbuild() {  # cbuild ROW MODE EXTRA OUTBIN
  CC_H -O2 -fwrapv -ffreestanding -DLIST_N="$LIST_N" -D"$2" $3 -I"$FS" -I"$C" -c "$C/$1.c" -o "$4.o" \
    && AS_H "$FS/start-$ARCH.s" -o "$4.start.o" && LD_H -static -o "$4" "$4.start.o" "$4.o"
}
oncebuild() {  # oncebuild ROW MODE OUTBIN: the bench/cata/run.sh program, --vcode
  local src="$OUT/$1-$2.once"
  if [ "$1" = build ]; then
    { cat "$HERE/../list.prelude.once" "$HERE/../list-sum.once"; printf '\nrun : Mu (K Unit + K Int * Id) -> Int\nrun xs = owned xs\n'; cat "$HERE/../list.main.once"; } \
      | sed "s/BENCH_N/$LIST_N/" > "$src"
  else
    { cat "$HERE/../list.prelude.once" "$HERE/../$1.once"; printf '\nrun : Mu (K Unit + K Int * Id) -> Int\nrun xs = %s xs\n' "$2"; cat "$HERE/../list.main.once"; } \
      | sed "s/BENCH_N/$LIST_N/" > "$src"
  fi
  (cd "$ROOT" && env "${ONCE_ENV[@]}" "$ONCE" build --vcode --target "$ARCH" "${IARGS[@]}" "$src" -o "$3" >"$3.log" 2>&1)
}

rows=("$@"); [ ${#rows[@]} -eq 0 ] && rows=(list-map build)
printf '%-22s %-8s %-6s %5s %10s %10s %10s %11s %9s %9s %9s %10s  %s\n' row mode arch exit hand-ins c-null-ins c-best-ins once-ins hand-cyc c-null-cyc c-best-cyc once-cyc 'hand/c-null (ins, cyc); once exit'
for row in "${rows[@]}"; do
  for mode in owned borrowed; do
    [ "$row" = build ] && [ "$mode" = borrowed ] && continue      # build: one program (its run consumes)
    b="$OUT/$row-$mode-$ARCH"; M=$(echo "$mode" | tr a-z A-Z); D=""; [ "$mode" = owned ] && D="--defsym OWNED=1"
    AS_H -I "$HERE/$ARCH" --defsym LIST_N="$LIST_N" $ASX $D "$HERE/$ARCH/$row$V.s" -o "$b.o" && LD_H -o "$b.hand" "$b.o" $RT \
      || { echo "$row $mode: hand BUILD FAILED"; continue; }
    cbuild "$row" "$M" "" "$b.best" || { echo "$row $mode: c-best BUILD FAILED"; continue; }
    cbuild "$row" "$M" "-DNULLNIL" "$b.null" || { echo "$row $mode: c-null BUILD FAILED"; continue; }
    sh=$(run_ "$b.hand"); sb=$(run_ "$b.best"); sr=$(run_ "$b.null")
    v=$sh; { [ "$sh" = "$sb" ] && [ "$sh" = "$sr" ]; } || v="FAIL:$sh/$sb/$sr"
    read -r ih ch < <(measure "$b.hand"); read -r ib cb < <(measure "$b.best"); read -r ir cr < <(measure "$b.null")
    io=NA; co=NA; so=NA
    if [ "$ONCE_VCODE" = 1 ] && oncebuild "$row" "$mode" "$b.once"; then so=$(run_ "$b.once"); read -r io co < <(measure "$b.once"); fi
    rc=NA; [ "$ch" != NA ] && rc=$(echo "$ch/$cr" | bc -l | xargs printf '%.2f')
    printf '%-22s %-8s %-6s %5s %10s %10s %10s %11s %9s %9s %9s %10s  %.2f %s; %s\n' "$row$V${ASX:+:${ASX// /}}" "$mode" "$ARCH" "$v" \
      "$ih" "$ir" "$ib" "$io" "$ch" "$cr" "$cb" "$co" "$(echo "$ih/$ir" | bc -l)" "$rc" "$so"
  done
done
