#!/usr/bin/env bash
# codegen-freeze.sh — the emitted code changes only with the user's approval (plan 0.164).
#
# The Spec is frozen by the hashes of its text (spec-freeze.sh). The codegen is frozen
# by the hashes of what it EMITS: every corpus program, built for every target under
# every combination of the flags that change the `.s` (plan 0.164 D1), with
# `--save-temps`; one line per program x target x setting in `scripts/codegen.sha256`:
#
#   PROGRAM TARGET SETTING SHA256|NOBUILD ASM-INSTRS TEXT-BYTES RC
#
#   SHA256      of the build's `.s` files (name and content, sorted by name); NOBUILD when
#               the compiler wrote no `.s` (a rejection or a compiler failure: frozen too)
#   ASM-INSTRS  instruction lines of the `.s` (no labels, directives or comments)
#   TEXT-BYTES  `.text` of the object files assembled from those `.s` (prog.o; prog.pN.o for
#               an image), `-` when one did not assemble
#   RC          the compiler's exit status (a build that newly fails to assemble or link
#               shows here; 124 is the 60 s cap)
#
# The settings (plan 0.159 T5 inventory; plan 0.164 D1: the full product):
#   path      vcode                             (`--vcode`; the slot path is gone, plan 0.159 T5;
#             master's `slot.*` rows compare with the branch's `vcode.*` at the master merge)
#   alloc     slab | pool                       (`--alloc=`)
#   ia        the allocator inlined             (`--inline-alloc`)
#   u         no room checks                    (`--unchecked`)
#   inl       every definition inlined          (`--inline`)
# so 16 settings per target, 48 per program. `--target` is the
# second column. `--no-optimize`, `--lib`/`--exe`, `--dump-core`, `--report` (T3b, D768), `--require-linear`
# change no emitted byte (T5 inventory; `--no-optimize` re-checked 2026-12-10: 0 of 344
# x86_64 builds differ, slot and vcode) and are not enumerated. `--unchecked` under `--vcode`
# drops the room checks (D780; until then it did nothing there and its 8 settings repeated the
# checked hashes).
#
# The corpus (plan 0.164 §2): compiler/test/*.once, tests/*.once, examples/**.once (the
# seL4 programs as the images examples/seL4/flake.nix builds, `--host SeL4`), bench/
# (bench/cata and bench/sort rows assembled owned and borrowed as their run.sh does,
# BENCH_N fixed: LIST_N=50000, TREE_D=14; bench/*.once with BENCH_N=1000).
#
#   --gate     rebuild and compare with the record; on a difference print every changed
#              line and the measurement of the changed programs (before -> after), and fail
#   --approve  rebuild and rewrite the record and the totals (`scripts/codegen-totals.txt`).
#              Run it ONLY after the user approved the change (ideally the user runs
#              `! make codegen-approve` themselves). A plan or design text is not approval.
#   --list [SRCDIR]  print the corpus (KEY, extra flags or -, files); the assembled bench
#              sources are kept in SRCDIR when given (codegen-coverage.py reads them)
#   --build    build (CODEGEN_ONLY honoured) and print the lines, compare nothing (diagnosis)
# Env: ONCE (compiler; default the cabal-built one), JOBS (parallel builds, default 8: each
#      build peaks near 100 MB; GHCRTS defaults to `-N1 -qg`, one core per build),
#      CODEGEN_ONLY (a regex on "PROGRAM TARGET SETTING": build and compare only those;
#      --approve refuses it), KEEP=1 (keep the work dir and print it).
# Time (2026-12-10, 8 cores shared): 12528 builds in about 14 min; the merge gate runs it last.
#
# Usage (from formal/):  scripts/codegen-freeze.sh --gate | --approve | --build | --list [SRCDIR]
set -uo pipefail
HERE="$(cd "$(dirname "$0")" && pwd)"
ROOT="$(cd "$HERE/../.." && pwd)"
STRATA="$ROOT/Strata"
LIST="$HERE/codegen.sha256"
TOTALS="$HERE/codegen-totals.txt"
ARCHES=(x86_64 x86_32 riscv64)
RV=riscv64-unknown-linux-gnu
JOBS=${JOBS:-8}
LIST_N=50000; TREE_D=14; BENCH_N=1000; BOOL_AT=0   # (the bool rows: the element that stops the fold)

die() { echo "codegen-freeze: $*" >&2; exit 2; }

settings() {
  local p a ia u inl
  for p in vcode; do for a in slab pool; do for ia in 0 1; do for u in 0 1; do
    for inl in 0 1; do
      local s="$p.$a"; [ $ia = 1 ] && s+=.ia; [ $u = 1 ] && s+=.u; [ $inl = 1 ] && s+=.inl
      echo "$s"
    done; done; done; done; done
}

# flags SETTING — the command-line flags of a setting
flags() {
  local f=() x
  IFS=. read -ra parts <<< "$1"
  for x in "${parts[@]}"; do
    case $x in
      vcode) f+=(--vcode);;
      slab|pool) f+=("--alloc=$x");;
      ia) f+=(--inline-alloc);; u) f+=(--unchecked);; inl) f+=(--inline);;
    esac
  done
  echo "${f[*]}"
}

key() { local r=${1#"$ROOT"/}; r=${r%.once}; printf '%s' "${r//\//_}"; }

# corpus SRCDIR — "KEY<TAB>EXTRA-ARGS<TAB>FILE..." per program; assembled sources go to SRCDIR
corpus() {
  local src=$1 f row mode kind n
  mkdir -p "$src"
  for f in "$ROOT"/compiler/test/*.once "$ROOT"/tests/*.once; do
    printf '%s\t-\t%s\n' "$(key "$f")" "$f"
  done
  while read -r f; do printf '%s\t-\t%s\n' "$(key "$f")" "$f"; done \
    < <(find "$ROOT/examples" -name '*.once' -not -path '*/seL4/*' -not -path '*/effects/*' | LC_ALL=C sort)
  local S="$ROOT/examples/seL4"
  printf 'examples_seL4_echo\t--host SeL4\t%s %s %s\n' "$S/Echo/Root.once" "$S/Echo/Server.once" "$S/Echo/Client.once"
  printf 'examples_seL4_exhausted\t--host SeL4\t%s\n' "$S/Exhausted/Hungry.once"
  printf 'examples_seL4_monitored\t--host SeL4\t%s %s\n' "$S/Exhausted/Monitor.once" "$S/Exhausted/Hungry.once"
  printf 'examples_seL4_words\t--host SeL4\t%s\n' "$S/Words/Root.once"
  printf 'examples_seL4_caps\t--host SeL4\t%s\n' "$S/Caps/Root.once"
  for f in "$ROOT"/bench/*.once; do
    sed "s/BENCH_N/$BENCH_N/" "$f" > "$src/$(basename "$f")"
    printf '%s\t-\t%s\n' "$(key "$f")" "$src/$(basename "$f")"
  done
  for f in "$ROOT"/bench/cata/list-*.once "$ROOT"/bench/cata/tree-*.once "$ROOT"/bench/cata/bool-*.once; do
    row=$(basename "$f" .once); kind=${row%%-*}
    case $kind in
      list) n=$LIST_N; ty='Mu (K Unit + K Int * Id)';;
      bool) n=$LIST_N; ty='Mu (K Unit + K (Unit + Unit) * Id)';;
      *)    n=$TREE_D; ty='Mu (K Unit + Id * (K Int * Id))';;
    esac
    for mode in owned borrowed; do
      { cat "$ROOT/bench/cata/$kind.prelude.once" "$f"
        printf '\nrun : %s -> Int\nrun xs = %s xs\n' "$ty" "$mode"
        cat "$ROOT/bench/cata/$kind.main.once"; } | sed "s/BENCH_N/$n/; s/BENCH_AT/$BOOL_AT/" > "$src/cata-$row-$mode.once"
      printf 'bench_cata_%s.%s\t-\t%s\n' "$row" "$mode" "$src/cata-$row-$mode.once"
    done
  done
  for f in "$ROOT"/bench/sort/sort-*.once; do
    row=$(basename "$f" .once)
    for mode in owned borrowed; do
      { cat "$ROOT/bench/cata/list.prelude.once" "$f"
        printf '\nrun : Mu (K Unit + K Int * Id) -> Int\nrun xs = %s xs\n' "$mode"
        cat "$ROOT/bench/sort/sort.main.once"; } | sed "s/BENCH_N/$LIST_N/" > "$src/$row-$mode.once"
      printf 'bench_sort_%s.%s\t-\t%s\n' "$row" "$mode" "$src/$row-$mode.once"
    done
  done
}

# job KEY ARCH SETTING EXTRA FILES — one build in WORK/b/KEY/ARCH/SETTING (run by xargs)
job() {
  local k=$1 arch=$2 s=$3 extra=$4 files=$5 d="$WORK/b/$1/$2/$3" mod rel
  [ "$extra" = - ] && extra=
  mkdir -p "$d"
  local I=() host=Linux
  case "$extra" in *SeL4*) host=SeL4;; esac
  for f in $files; do
    while read -r mod; do
      rel="${mod#I.}"; rel="${rel//.//}"
      [ -f "$STRATA/Interpretations/$rel.$arch" ] && I+=(-I:"$arch" "$mod")
    done < <(grep -oE '^import +[A-Za-z0-9_.]+' "$f" | awk '{print $2}' | sort -u)
  done
  [ "$host" = SeL4 ] && I=()   # the images link their interpretations themselves (flake.nix)
  (
    cd "$d" || exit 2
    if [ "$arch" = riscv64 ]; then export AS="$RV-as" LD="$RV-ld" OBJCOPY="$RV-objcopy"; fi
    # shellcheck disable=SC2086
    GHCRTS="${GHCRTS:--N1 -qg}" timeout 60 "$ONCE" build --save-temps --target "$arch" $(flags "$s") $extra "${I[@]}" \
      --strata "$STRATA" $files -o prog > log 2>&1
    echo $? > rc
  )
}
export -f job flags

# build — every job, then RESULT (the record's lines, sorted) and WORK/stats.tsv
build() {
  WORK=$(mktemp -d "${TMPDIR:-/tmp}/codegen-freeze.XXXXXX")
  export WORK ONCE STRATA RV
  corpus "$WORK/src" > "$WORK/corpus.tsv"
  command -v "$RV-as" > /dev/null || die "no $RV-as (the riscv64 cross binutils; nix-shell)"
  local t0=$SECONDS
  while IFS=$'\t' read -r k extra files; do
    for a in "${ARCHES[@]}"; do while read -r s; do
      if [ -n "${CODEGEN_ONLY:-}" ] && ! [[ "$k $a $s" =~ $CODEGEN_ONLY ]]; then continue; fi
      printf '%s\0%s\0%s\0%s\0%s\0' "$k" "$a" "$s" "$extra" "$files"
    done < <(settings); done
  done < "$WORK/corpus.tsv" | xargs -0 -n5 -P "$JOBS" bash -c 'job "$@"' _
  echo "codegen-freeze: built in $((SECONDS - t0)) s ($JOBS jobs)" >&2
  python3 -I "$HERE/codegen-freeze-scan.py" "$WORK/b" | LC_ALL=C sort > "$WORK/record"
  # the static costs per program (once stats, IR tokens; codegen-measure.sh's columns)
  while IFS=$'\t' read -r k extra files; do
    [ "$extra" = - ] || continue
    set -- $files
    if [ -n "${CODEGEN_ONLY:-}" ] && ! [[ "$k" =~ ${CODEGEN_ONLY%% *} ]]; then continue; fi
    local ir st row
    ir=$( (cd "$ROOT" && "$ONCE" optimize "$1") 2>/dev/null | grep '^  = ' \
          | grep -oE "[A-Za-z_][A-Za-z0-9_.'-]*|<|\[|-?[0-9]+" | wc -l)
    st=$( (cd "$ROOT" && "$ONCE" stats "$1") 2>/dev/null )
    row="$k ir=$ir"
    for c in instrs heap-sites heap-cells frames frame-max frame-sum; do
      row+=" $c=$(printf '%s\n' "$st" | awk -v c="$c" '$1==c{print $2}')"
    done
    echo "$row"
  done < "$WORK/corpus.tsv" | sed 's/=\( \|$\)/=NA\1/g' | LC_ALL=C sort > "$WORK/stats"
}

cleanup() { if [ "${KEEP:-}" = 1 ]; then echo "codegen-freeze: work dir $WORK" >&2; else rm -rf "$WORK"; fi; }

# totals RECORD STATS — the corpus totals per target and path, and the static costs
totals() {
  echo "# codegen-freeze totals (plan 0.164): written by --approve; per target x setting:"
  echo "# programs built (a .s), NOBUILD, sum of .s instructions, sum of .text bytes"
  awk '{ k = $2 " " $3; n[k]++; if ($4 == "NOBUILD") nb[k]++; else { b[k]++; i[k] += $5; if ($6 != "-") t[k] += $6 } }
       END { for (k in n) printf "%-32s built=%d nobuild=%d instrs=%d text=%d\n", k, b[k], nb[k], i[k], t[k] }' "$1" | LC_ALL=C sort
  echo "# static costs over the corpus (once stats, slot image; IR tokens after once optimize)"
  tr ' ' '\n' < "$2" | grep = | awk -F= '$2 != "NA" { s[$1] += $2; c[$1]++ } END { for (k in s) printf "%s=%d (%d programs)\n", k, s[k], c[k] }' | LC_ALL=C sort
}

case "${1:-}" in
  --list) if [ -n "${2:-}" ]; then corpus "$(realpath -m "$2")"; else WORK=$(mktemp -d); corpus "$WORK/src"; rm -rf "$WORK"; fi;;
  --build)
    ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin once 2>/dev/null)}; [ -x "$ONCE" ] || die "no once binary"
    build; trap cleanup EXIT; cat "$WORK/record";;
  --approve)
    [ -z "${CODEGEN_ONLY:-}" ] || die "--approve builds the whole corpus (unset CODEGEN_ONLY)"
    ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin once 2>/dev/null)}; [ -x "$ONCE" ] || die "no once binary"
    build; trap cleanup EXIT
    { echo "# codegen-freeze record (plan 0.164): PROGRAM TARGET SETTING SHA256|NOBUILD ASM-INSTRS TEXT-BYTES RC"; cat "$WORK/record"; } > "$LIST"
    { totals "$WORK/record" "$WORK/stats"; echo "# per program (static costs)"; cat "$WORK/stats"; } > "$TOTALS"
    echo "codegen-freeze: approved $(wc -l < "$WORK/record") builds ($(grep -c NOBUILD "$WORK/record") NOBUILD)";;
  --gate|--check)
    ONCE=${ONCE:-$(cd "$ROOT/compiler" && cabal list-bin once 2>/dev/null)}; [ -x "$ONCE" ] || die "no once binary"
    [ -f "$LIST" ] || die "no record $LIST (make codegen-approve)"
    build; trap cleanup EXIT
    old="$WORK/old"; grep -v '^#' "$LIST" > "$old"
    if [ -n "${CODEGEN_ONLY:-}" ]; then
      awk -v re="$CODEGEN_ONLY" '($1 " " $2 " " $3) ~ re' "$old" > "$old.f"; mv "$old.f" "$old"
    fi
    if diff -q "$old" "$WORK/record" > /dev/null; then
      echo "codegen-freeze: the emitted code equals the record ($(wc -l < "$old") builds)"; exit 0
    fi
    echo "codegen-freeze: the emitted code differs from the approved record ($LIST):"
    echo "  PROGRAM TARGET SETTING: before -> after (sha/NOBUILD, .s instructions, .text bytes, rc)"
    LC_ALL=C join -a1 -a2 -e MISSING -o 0,1.2,1.3,1.4,1.5,2.2,2.3,2.4,2.5 \
      <(awk '{print $1"|"$2"|"$3, $4, $5, $6, $7}' "$old" | LC_ALL=C sort) \
      <(awk '{print $1"|"$2"|"$3, $4, $5, $6, $7}' "$WORK/record" | LC_ALL=C sort) \
      | awk '$2 != $6 || $5 != $9 { split($1, k, "|"); printf "  %s %s %s: %s %s %s %s -> %s %s %s %s\n", k[1], k[2], k[3], substr($2,1,12), $3, $4, $5, substr($6,1,12), $7, $8, $9 }' \
      > "$WORK/changed"
    head -200 "$WORK/changed"
    n=$(wc -l < "$WORK/changed"); [ "$n" -gt 200 ] && echo "  ... $n lines in all"
    echo "== per target x setting totals of the changed builds (instrs, text): before -> after"
    awk '{ k = $2 " " $3; if ($5 ~ /^[0-9]+$/) bi[k] += $5; if ($6 ~ /^[0-9]+$/) bt[k] += $6;
                          if ($10 ~ /^[0-9]+$/) ai[k] += $10; if ($11 ~ /^[0-9]+$/) at[k] += $11; seen[k] = 1 }
         END { for (k in seen) printf "  %-30s instrs %d -> %d  text %d -> %d\n", k, bi[k], ai[k], bt[k], at[k] }' \
      "$WORK/changed" | LC_ALL=C sort
    echo "== static costs of the changed programs (codegen-measure.sh columns): before -> after"
    awk '{print $1}' "$WORK/changed" | sort -u | while read -r p; do
      b=$(grep "^$p " "$TOTALS" 2>/dev/null | cut -d' ' -f2-); a=$(grep "^$p " "$WORK/stats" | cut -d' ' -f2-)
      [ "$b" = "$a" ] || echo "  $p: ${b:-none} -> ${a:-none}"
    done
    echo "codegen-freeze: a codegen change needs the user's approval, then \`make codegen-approve\`."
    exit 1;;
  *) echo "usage: $0 --gate | --approve | --build | --list" >&2; exit 2;;
esac
