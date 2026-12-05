#!/usr/bin/env bash
# Run a long agda job (a sweep, a check) so that it yields the machine to
# other sessions automatically.
#
# Usage (from POC/):
#   DirectedHoTT/tools/mem-guard.sh LOG -- CMD [ARGS...]
#
# The box is shared (7.5 GiB, other Claude sessions run agda too) and two
# agda checks at once OOM-kill each other.  The guard:
#
#   * STARTS (or restarts) CMD when MemAvailable ≥ START_MB has held for
#     SETTLE seconds — also while a foreign agda runs, against the lower
#     SHARE_START_MB (the kernel, not the guard, protects the other check —
#     see below — so the start bar only has to promise some useful work):
#     idle memory is used, not waited out;
#   * STOPS CMD (its whole process group, TERM then KILL) when
#       - SHARING (a foreign agda is running): MemAvailable < RESERVE_MB,
#         DEFAULT 0 = NEVER.  We are still the guest, but the KERNEL already
#         makes us yield: check.sh runs ours at oom_score_adj 1000 in a
#         5.5 GB cgroup, the neighbour's agda runs at 200 (measured
#         2026-12-02), and the box has 7.6 GB swap — a real OOM kills ours.
#         A positive reserve only killed ours EARLY: 1500 MB stopped every
#         run at MemAvailable 1.40–1.47 GB with 6 GB swap free (2026-12-01:
#         15 starts, none finished), 1000 MB likewise at 0.88–0.97 GB;
#       - ALONE: the memory the rest of the machine leaves us (MemAvailable
#         + our own RSS) drops below STOP_MB, i.e. some other process has
#         started taking memory (our own growth is check.sh's cgroup's job);
#   * exits with CMD's exit code once CMD finishes without being stopped.
#
# The SETTLE wait guards RESTARTS (after a stop memory may be free only for a
# moment) and starts beside a foreign agda (its gaps).  The FIRST start with
# no foreign agda starts at once: a module-by-module sweep paid 60 s per
# module for nothing (2026-12-02: ~65 s wall per 5 s check, a 173-module
# sweep 3 h instead of ~1).
#
# After a stop while sharing, a restart beside a foreign agda waits twice
# as long as the last one (SETTLE, 2·SETTLE, … up to 600 s): the other
# check is evidently big, and re-running into it again costs both of us.
# Alone, the wait is SETTLE again.
#
# SHARE=0 restores the old policy: never run beside a foreign agda.
#
# STARVATION: after MAX_STOPS stops IN A ROW, each of a run shorter than
# MIN_RUN seconds, the guard logs "starved" and from then on (re)starts
# only on an IDLE machine — no foreign agda, START_MB free for SETTLE s.
# While running it still shares (see RESERVE_MB).  It never
# gives up: waiting is free, only doomed restarts cost.  Watch LOG (e.g.
# a Monitor on "^mem-guard: .*(stop|starved|done)") to see events live.
# A run of MIN_RUN or longer resets the count.  MAX_STOPS=0 never switches.
# 2026-12-01: a neighbour's module-by-module check passed the share bar in
# its gaps and killed ours within 40–120 s of every start (12 starts in
# 2 h).  The first fix EXITED (rc=75) after 3 stops — and then the box
# was idle all night with nothing running.  Hence idle-wait, not exit.
#
# Restarting from scratch is cheap for the sweep: finished interfaces are
# reused, only the module in flight is lost.  CMD's output and the guard's
# events ("mem-guard: …") are both appended to LOG.
#
# "Foreign" = an agda process outside CMD's process group.  Kills go to
# that process group only, never machine-wide.
#
# Tunables (env): START_MB (1500), SHARE_START_MB (3000), STOP_MB (1500 — never above START_MB, or a start stops at once),
# RESERVE_MB (0 = never stop while sharing),
# SETTLE (60), POLL (3), SHARE (1), MAX_STOPS (3), MIN_RUN (300),
# MAX_RUN (0 = none): seconds ONE run of CMD may take (waiting not counted);
#   past it the run is stopped and the guard exits 124.  A module far past its
#   budget is not going to finish usefully (2026-12-05: GcdRoute2Kernel ran
#   4 h to an OOM kill; the user: "after a few minutes its obviously not good").
set -u
set -m   # job control: each run of CMD gets its own process group, pgid = its pid
[ "$#" -ge 3 ] && [ "$2" = "--" ] || { echo "usage: $0 LOG -- CMD [ARGS...]" >&2; exit 2; }
LOG="$1"; shift 2
START_MB="${START_MB:-1500}"
STOP_MB="${STOP_MB:-1500}"
RESERVE_MB="${RESERVE_MB:-0}"
SHARE_START_MB="${SHARE_START_MB:-3000}"
SHARE="${SHARE:-1}"
SETTLE="${SETTLE:-60}"
POLL="${POLL:-3}"
MAX_STOPS="${MAX_STOPS:-3}"
MIN_RUN="${MIN_RUN:-300}"
MAX_RUN="${MAX_RUN:-0}"
AGDA_RE="${AGDA_RE:-^/nix/store/[^ ]*-Agda-[^ ]*/bin/agda }"   # overridable for testing

say() { echo "mem-guard: $(date '+%F %T') $*" >> "$LOG"; }
avail_mb() { awk '/^MemAvailable:/ { print int($2 / 1024) }' /proc/meminfo; }

# agda PIDs not in process group $1 (empty $1: all of them)
foreign_agda() {
  local p g
  for p in $(pgrep -f "$AGDA_RE"); do
    g=$(ps -o pgid= -p "$p" 2>/dev/null | tr -d ' ') || continue
    [ -n "$g" ] && [ "$g" != "${1:-}" ] && echo "$p"
  done
}

# agda PIDs IN process group $1
own_agda() {
  local p g
  for p in $(pgrep -f "$AGDA_RE"); do
    g=$(ps -o pgid= -p "$p" 2>/dev/null | tr -d ' ') || continue
    [ "$g" = "$1" ] && echo "$p"
  done
}

# resident memory of process group $1, in MB
group_rss_mb() {
  ps -eo pgid=,rss= | awk -v g="$1" '$1 == g { s += $2 } END { print int(s / 1024) }'
}

child=
stop_child() {
  [ -n "$child" ] || return 0
  kill -TERM -- "-$child" 2>/dev/null
  for _ in $(seq 20); do kill -0 -- "-$child" 2>/dev/null || break; sleep 1; done
  kill -KILL -- "-$child" 2>/dev/null
  wait "$child" 2>/dev/null
  child=
}
trap 'say "guard terminated"; stop_child; exit 130' INT TERM

run=0
backoff="$SETTLE"   # settle time beside a foreign agda
short_stops=0       # consecutive stops of runs shorter than MIN_RUN
idle_only=0         # 1 after starvation: start only with no foreign agda
while :; do
  # wait for enough free memory (and, with SHARE=0, no foreign agda),
  # held for SETTLE seconds
  clear_since=
  while :; do
    f=$(foreign_agda ""); a=$(avail_mb)
    if [ -z "$f" ]; then backoff="$SETTLE"; bar="$START_MB"
      # the FIRST start on an idle machine settles nothing: memory free now
      # is free, and a later squeeze is the running phase's STOP_MB stop
      if [ "$run" = 0 ]; then need=0; else need="$SETTLE"; fi
    else need="$backoff"; bar="$SHARE_START_MB"; fi
    if { { [ "$SHARE" = 1 ] && [ "$idle_only" = 0 ]; } || [ -z "$f" ]; } && [ "$a" -ge "$bar" ]; then
      now=$(date +%s); clear_since=${clear_since:-$now}
      [ $((now - clear_since)) -ge "$need" ] && break
    else
      clear_since=
    fi
    sleep "$POLL"
  done

  run=$((run + 1))
  f=$(foreign_agda "")
  say "start #$run (MemAvailable ${a} MB${f:+, sharing with agda $(echo $f | tr '\n' ' ')}): $*"
  started=$(date +%s)
  "$@" >> "$LOG" 2>&1 &
  child=$!

  reason=
  while kill -0 "$child" 2>/dev/null; do
    sleep "$POLL"
    kill -0 "$child" 2>/dev/null || break
    if [ "$MAX_RUN" -gt 0 ] && [ $(( $(date +%s) - started )) -ge "$MAX_RUN" ]; then
      say "timeout #$run: running ${MAX_RUN} s (MAX_RUN) — stopped, not retried"
      stop_child; exit 124
    fi
    f=$(foreign_agda "$child"); a=$(avail_mb)
    if [ -n "$f" ]; then
      if [ "$SHARE" != 1 ]; then reason="foreign agda (pid $(echo $f | tr '\n' ' '))"; break; fi
      if [ "$a" -lt "$RESERVE_MB" ]; then
        reason="sharing with agda $(echo $f | tr '\n' ' ')and MemAvailable ${a} MB < ${RESERVE_MB} MB"
        backoff=$((backoff * 2)); [ "$backoff" -le 600 ] || backoff=600; break
      fi
      continue
    fi
    r=$(group_rss_mb "$child")
    # ⚠ no agda of ours alive ⇒ never "others need memory": that window is
    #   our OWN cgroup OOM (agda swapped at the cap, then killed; check.sh is
    #   still reporting it).  Stopping there misread 4 OOMs as contention and
    #   restarted them (2026-11-29, Gcd/DvdLs: 1 h 47 min to one rc=143).
    [ -n "$(own_agda "$child")" ] || continue
    if [ $((a + r)) -lt "$STOP_MB" ]; then
      reason="others need memory (MemAvailable ${a} MB + ours ${r} MB < ${STOP_MB} MB)"; break
    fi
  done

  if [ -n "$reason" ]; then
    say "stop #$run: $reason"
    stop_child
    if [ $(( $(date +%s) - started )) -lt "$MIN_RUN" ]; then
      short_stops=$((short_stops + 1))
    else
      short_stops=0
    fi
    if [ "$MAX_STOPS" -gt 0 ] && [ "$short_stops" -ge "$MAX_STOPS" ] && [ "$idle_only" = 0 ]; then
      idle_only=1
      say "starved: $short_stops stops in a row, each run < ${MIN_RUN} s; from now on starting only on an idle machine (no foreign agda)"
    fi
    continue
  fi
  wait "$child"; rc=$?; child=
  say "done #$run: rc=$rc"
  exit "$rc"
done
