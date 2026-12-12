#!/usr/bin/env bash
# rows.sh ONCE STRATA BENCHDIR OUTDIR — every bench/cata row, owned and borrowed, x86_64 --vcode,
# counted exactly (stepcount) and classified (classify.py); one summary line per row/mode.
# Build the counter first: cc -O2 -o bench/cata/tools/stepcount bench/cata/tools/stepcount.c (ptrace single-step; perf sampling is clamped on some machines).
set -u
ONCE=$1; STRATA=$2; B=$3; OUT=$4; T=$(dirname "$0")
mkdir -p "$OUT"
ty() { case $1 in
  list) echo 'Mu (K Unit + K Int * Id)' ;;
  bool) echo 'Mu (K Unit + K (Unit + Unit) * Id)' ;;
  *)    echo 'Mu (K Unit + Id * (K Int * Id))' ;;
esac; }
for f in "$B"/list-*.once "$B"/tree-*.once; do
  row=$(basename "$f" .once); kind=${row%%-*}
  case $kind in list) n=2000; per=2000 ;; *) n=10; per=1023 ;; esac
  for mode in owned borrowed; do
    p="$OUT/$row-$mode"
    { cat "$B/$kind.prelude.once" "$f"; printf '\nrun : %s -> Int\nrun xs = %s xs\n' "$(ty "$kind")" "$mode"; cat "$B/$kind.main.once"; } \
      | sed "s/BENCH_N/$n/; s/BENCH_AT/0/" > "$p.once"
    if ! timeout 60 "$ONCE" build --exe --target x86_64 --vcode -I:x86_64 I.Linux.Syscalls --strata "$STRATA" "$p.once" -o "$p" > "$p.log" 2>&1; then
      echo "$row $mode BUILD-FAIL"; continue
    fi
    "$T/stepcount" "$p" > "$p.counts" 2> "$p.step"
    python3 -I "$T/classify.py" "$p" "$p.counts" "$per" > "$p.cls"
    tot=$(awk 'NR==1{print $5}' "$p.cls")
    slot=$(awk '/slot load\/store/{print $1}' "$p.cls")
    mov=$(awk '/register move/{print $1}' "$p.cls")
    call=$(awk '/call\/ret/{print $1}' "$p.cls")
    echo "$row $mode per-elem=$tot slots=${slot:-0} moves=${mov:-0} calls=${call:-0}"
  done
done
