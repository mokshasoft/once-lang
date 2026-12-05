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
# rc=42 is a type error, rc=143 a kill (OOM/contention) — rerun from there,
# rc=124 a TIMEOUT: one module ran longer than MAX_RUN seconds (default 600,
#   ~2× the slowest green module, Knot/RedCompDecode 265 s on 2026-12-05;
#   waiting for memory not counted).  MAX_RUN=0 disables it.
# Exit: 0 all green, else the failing module's rc.
# KEEP_GOING=1: do not stop — check every module, list the failures at the
#   end (exit 1 if any).  For sweeps of mostly independent leaves: one pass
#   collects every breakage.  A module that imports a failed one fails too
#   (cheaply, at the import); fix the first of each chain.
set -u
[ "$#" -ge 2 ] || { echo "usage: $0 LOG MOD... | $0 LOG -" >&2; exit 2; }
LOG="$1"; shift
case "$LOG" in /*) ;; *) LOG="$PWD/$LOG" ;; esac
cd "$(dirname "$0")/../.."   # POC/
if [ "$*" = "-" ]; then set -- $(cat); fi
failed=()
for m in "$@"; do
  m="${m%.agda}"; m="${m#DirectedHoTT/}"
  echo "=== MODULE $m $(date +%T)" >> "$LOG"
  t0=$(date +%s)
  MAX_RUN="${MAX_RUN:-600}" AGDA_RTS="${AGDA_RTS:--A64m -c}" DirectedHoTT/tools/mem-guard.sh "$LOG" -- ./check.sh "DirectedHoTT/$m.agda" > /dev/null 2>&1
  rc=$?
  echo "=== RESULT $m rc=$rc  wall=$(( $(date +%s) - t0 ))s" >> "$LOG"
  if [ "$rc" != 0 ]; then
    echo "$m FAILED rc=$rc (see $LOG)"
    [ "${KEEP_GOING:-0}" = 1 ] || exit "$rc"
    failed+=("$m")
  fi
done
if [ "${#failed[@]}" -gt 0 ]; then
  echo "${#failed[@]} of ${#} FAILED: ${failed[*]}"; exit 1
fi
echo "all ${#} green"
