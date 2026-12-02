#!/usr/bin/env bash
# check-seq.sh LOG MOD... — type-check modules ONE PER PROCESS, in the order
# given (dependency order), each under tools/mem-guard.sh, stopping at the
# first failure.  MOD is a path under DirectedHoTT/ without `.agda`
# (`Lib/Syn`, `Examples/Knot/Sig`).  `-` as the only MOD reads them from stdin.
#
# Why one module per process: one agda rechecking a chain accumulates memory
# and is OOM-killed at check.sh's cgroup cap (one-module-per-process).
# Why mem-guard: the box is shared; it yields to other sessions' agda.
#
# LOG gets, per module:   === MODULE m HH:MM:SS
#                          (agda + mem-guard output)
#                          === RESULT m rc=N  wall=Ws
# Watch it with a Monitor on  '^=== RESULT .* rc=[1-9]|^mem-guard: .*(stop|starved)|\.agda:[0-9.-]+: error'.
# rc=42 is a type error, rc=143 a kill (OOM/contention) — rerun from there.
# Exit: 0 all green, else the failing module's rc.
set -u
[ "$#" -ge 2 ] || { echo "usage: $0 LOG MOD... | $0 LOG -" >&2; exit 2; }
LOG="$1"; shift
case "$LOG" in /*) ;; *) LOG="$PWD/$LOG" ;; esac
cd "$(dirname "$0")/../.."   # POC/
if [ "$*" = "-" ]; then set -- $(cat); fi
for m in "$@"; do
  m="${m%.agda}"; m="${m#DirectedHoTT/}"
  echo "=== MODULE $m $(date +%T)" >> "$LOG"
  t0=$(date +%s)
  AGDA_RTS="${AGDA_RTS:--A64m -c}" DirectedHoTT/tools/mem-guard.sh "$LOG" -- ./check.sh "DirectedHoTT/$m.agda" > /dev/null 2>&1
  rc=$?
  echo "=== RESULT $m rc=$rc  wall=$(( $(date +%s) - t0 ))s" >> "$LOG"
  [ "$rc" = 0 ] || { echo "$m FAILED rc=$rc (see $LOG)"; exit "$rc"; }
done
echo "all ${#} green"
