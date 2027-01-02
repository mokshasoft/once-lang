# PERFORMANCE.md — what to do when a check, a build or the emitted code is slow

This file is the procedure. Follow it in order. Most of it was learned the hard way: each rule below cost hours or
days when it was skipped.

## Part 1. A slow or memory-hungry Agda module

### 1.0 The cap

- One module: **at most 60 s and 3 GB** to check (`make agda MODULE=…`, run from `formal/`). The watchdog
  (`AGDA_UNIT_SECS`, default 60) kills a module that prints nothing new for that long.
- Over the cap → **stop and fix it now**. Don't note it for later, and don't wait it out.
- "Heap exhausted" or exit 137 means the memory cap was hit. It is not a proof error.
- Exception: a module the change did **not** touch that times out in a sweep. That is memory pressure from other
  work. Rerun it with a higher limit, and don't investigate.
- A run passes only at exit status 0. Grepping the output for "error" misses warnings turned into errors.

### 1.1 Step one: the pattern check, by reading the code (no profiling)

Grep the module for the known bad patterns and **fix every hit** before measuring anything:

```
grep -n '\bwith\b\|\brewrite\b' M.agda          # with / rewrite
grep -n 'where$\|^\s*where\b'  M.agda          # where blocks
grep -n '^\s*module [^ ]* = '  M.agda          # module applications
grep -n '\bpublic\b\|renaming\|hiding' M.agda  # re-exports / renaming
grep -n '^import\|^open import' M.agda         # imports: which are used?
```

The patterns and their fixes:

1. **`with` and `rewrite`.** Never use them. Destructure with a local function of explicit type
   (`fin : Σ … → Goal`) or `case e of λ where (a , b) → …`.
   - A proof that appears in types (membership, evidence) must not become inline `[_,_]′` lambdas. Use a named
     helper, or make the proof `opaque`.
2. **Big `where` blocks.** A `where` block is abstracted over the whole clause context and checked inside it.
   Lift its lemmas to top-level `private` definitions with their own explicit arguments.
   - When a clause has many arguments, pack them into one record and make the body a module over that record.
     The cost of every meta grows with the size of the context.
   - Give every definition in a `where` block a type signature. An untyped definition is inferred through
     whatever path it is spelled with.
3. **Module applications.** `module X = M args`, and applying a big parameterised module inside a `where`,
   copy every definition of `M` into the interface, nested module applications included. Saving that interface
   can exhaust the heap.
   - Use `open M args using (f; module Small)`, or call the definition fully qualified with its arguments
     (`Full.Path.M.f args`).
   - Don't pass a lambda as a module argument. Pass a named function instead.
   - `module X = M args` copies ALL of `M`, and a module that applies `X` copies it again. Limit it where it is made:
     `module X = M args using (f; module Small)`. A name read once is better read from its source, all arguments given
     (`open Full.Path.M.Sub args using (f)`), than through a whole submodule opened for it. (`PruneRoot`: 205 s → 105 s;
     `CopyMeaning`'s `LP`: 95 s → 67 s.)
   - Before a name leaves a `using` list, look for uses the list does not show: an instance (used without its name),
     `open X` in another file, a second copy made from the first.
4. **Two spellings of one concrete term.** When the two sides of an equation are not *syntactically* equal,
   Agda normalises both. On the compiled program, the machine state or the image, that means running the
   compiler or the machine inside the type checker.
   - Name the program once and prove facts about that name.
   - Meet at a **variable**: `∀ σ → σ ≡ inline → …`, with `refl` at the call site.
   - Keep one spelling of a state everywhere it sits under `stepS`.
   - State a fact at a variable universe equation (`∀ V (eV : univ ds f ≡ V) → …`), matched to `refl` where
     the fact is used.
   At a use near the apex, state the lemma at VARIABLES with an equation for each program, start and size
   (`Passes.SinkSim.sink-at`: every equation matched by `refl`, once) and give the variables explicitly at the
   use, instead of applying it at the concrete terms and transporting (`Passes.Owed`: 365 s to 140 s, of which
   135 s is loading interfaces: `--profile=internal`, `Deserialization`; no edit of the module reduces that).
   **Make one spelling the only one possible.** Agda cannot demand equal text, but it can be kept from unfolding:
   - A large TYPE two modules meet at: a `record`, not a definition. It is compared by its name and arguments.
     (`CopyMeaning.MNodeC`, a page of hypotheses seen through two module copies: three modules 20–25 % faster each.)
   - A large VALUE (code, a setup, a state): `opaque`. A real mismatch is then an error at its place, not minutes.
   - A proof two instances share: a module over VARIABLES, each instance applying it once (`CallAnswer`: `CopyRunAt`
     133 s → 57 s, `PruneRunAt` 145 s → 90 s).
   - A type signature is itself a spelling. On a result another module gives, leave it out, or copy that module's own
     words exactly (`Monoid.Body`: a signature with `endBody` for the block spelled out, 87 s → 175 s).
   `--profile=conversion` counts the comparisons: "compare by reduction" are those settled only by unfolding.
5. **Literal step counts.** `stepsS P 3 σ` reduces on the numeral, so a mismatch runs the machine.
   - State each round's run at a **variable** count (`∀ n → stepsS P n σ ≡ …`).
   - Make a lemma's literal count a record field and make the record `opaque` at each use.
   - Destructure a run result with `case R of λ where (N , m′ , RUN , …) → …`, so that `N` stays a variable.
   - **A run from another module never meets at a literal count.** Each module's `open Machine … using
     (stepsS)` is its own copy, so one module's `stepsS P 8 σ` is never syntactically another's: Agda reduces both
     sides, running the block symbolically, even when the two terms are spelled identically. Make a block lemma's count
     `opaque` (`C8 : ℕ`, with `C8≡ : C8 ≡ 8` proved by `refl` under `unfolding`). The lemma's own run moves to `C8`
     with `subst` on the count. Users spell the count `C8`, which stays stuck, so the two copies compare argument by
     argument (`Walk.TreeTake`: the take block's 8 steps, 600 s+ and over 4.4 GB → 48 s / 1.7 GB).
   - **Blocks that share a prefix: one lemma at a variable continuation.** State the common steps once over `k`
     (`TreeTake.TT.Blocks.pre-run`: `stepsS P C6 (vstate … (preC k) …) ≡ vstate … k …`), and compose each block from it
     (`steps-∘`, `tr-∘`). A run spelled over a concrete tail is compared against other spellings of that tail, and
     each mismatch runs the steps (the owned take written out whole: over 300 s, heap exhausted).
   - **Join two runs where the block has one spelling**, and give the user the count `n + 2` with `n` its own run's
     count: it is stuck at `n`, so it is never unfolded (`Monoid.Loop.End.end-then`: one lemma 68 s → 5 s).
6. **`_` solved through a defined function.** An explicit argument given as `_`, or a continuation typed
   `→ _`, makes Agda infer the term by unfolding. Write the term. Name the goal type (`Goal = …`) and use
   `→ Goal`.
   - Exception: block evidence given as `ev` may stay `_`, because unification assigns it from the other side.
   - Also a step chain's counts and states: `step+ _ _ _ A1 (step+ _ _ _ L2 …)` took 240 s+, the same chain with each
     count and state written out 110 s (`TreeTake.TT.Blocks.pre-run`, under load).
7. **Splitting a big inductive** (`StepI`, `Run`) at a known index, or inside a big parameterised module.
   Split once, in a small module, as an eliminator or a view (`VPRun.prun`), with cases bundled in one record.
   Give explicit absurd clauses.
8. **Implicit patterns split first.** Put `∀ {es os}` *after* the argument that determines them, or give a
   one-constructor view.
9. **Aliases of a deep result's projections** (`h = heapMem (loc (Out.m′ O))`) met against their spelled form
   make Agda unfold, and replay, the whole run. Spell the projection at each use.
10. **Big mutual recursion with `where` blocks.** Every `where` definition joins the termination call graph.
    Make each case a non-recursive function that takes the recursive results as arguments, and keep only
    one-line clauses inside the mutual block. Use `let (a , b) = e` instead of pattern lambdas on records.
11. **Generic lemmas inside big parameterised modules.** List and arithmetic lemmas cost seconds each there.
    Move them to top level.
12. **Imports.** Load only what is used. Interface loading alone can take 45–60 s; slimming the imports
    helps, and splitting the module does not. No renaming, hiding or `public` (`scripts/public-gate.sh`).
13. **A record of proofs built by a transparent definition.** A setup such as `SC st = record { bp = … ;
    b2 = trans … }` is eta-expanded field by field wherever two spellings of it meet (the callee's and the
    caller's), and the proof terms are compared. Make the builder `opaque`: the users read only the fields'
    types. (PruneBCode.SC, CopyFn.SC: PruneRunAt 137 s → 81 s.)
14. **An implicit left unsolved in a module application.** `open M (f-pair f-id (f-pair f-b f-id))` with `f-b`'s
    base implicit leaves one meta, and every later comparison through `M`'s definitions (`tids v` against
    `map θ (tids v)`) blocks on it. Agda does not report it until the end, and the check looks like a hang,
    even with the dependent parts stubbed out. Give such implicits explicitly (`f-b {int}`). If a module hangs
    after a new `open … (args)`, read those arguments' implicits first. Typing the `where` bindings
    (`O : COut …`) turns the hang into an `UnsolvedMetaVariables` error that names the line. (FnRunFlat: hang
    over 300 s, then 118 s under load.)
    The same in a TERM whose parts do not say their type: `popE q en ∥ₙ (na ∷ on)`, names under a top of type `A`,
    where a name (`Nm`) says nothing of `A`. One meta for `A` in a lemma's statement and in a `let`, and the landing
    built on it ran out of 2.7 GB; with `A` said by a small typed function (`Step.ArmPops.popT A q en na on`) 51 s and
    2.1 GB. How it was found: `head -N` of the module as a probe, cut before the slow definition, ends in
    `UnsolvedMetaVariables`. (A probe needs a clean cut: an empty `private` block stops at scope checking, so its time
    says nothing. Read the probe's log, not its time.)

Write new code in these forms from the start. A new module of a known kind (a call, a loop, a land) starts from
the shape of an existing fast one (`CallFresh`, `FnMap`, `CopyRunAt`, …), not from a blank page.

### 1.2 Step two: re-measure

Delete the module's `.agdai` first. Rechecking an unchanged module only loads it, so that is no baseline.

```
rm -f $(find _build -name 'M.agdai')
/usr/bin/time -f '%e s %M KB' make -s agda MODULE=Once/…/M.agda
```

Under the cap → done.

Measure a module ALONE: the time between two `Checking` lines of a long run is not the module's (`OpResidue`: 209 s there,
52 s alone). On a loaded machine compare processor time (`%U`), not wall time. Two measurements side by side must not
depend on each other, or one rebuilds the other.

### 1.3 Step three: only now, profile and bisect

Do this only when every known pattern is fixed and the module is still over the cap.

- `make agda MODULE="--profile=definitions Once/…/M.agda"` (after deleting the `.agdai`). If "Miscellaneous"
  is large, use `--profile=internal` (a separate run: the two can't be combined). Most of that time is usually
  module copies, serialization or the termination graph.
- Interface serialization problems: `MODULE="-v import.iface:10 Once/…/M.agda"`.
- Bisect with probe modules:
  - import the built module and restate one clause there;
  - or take `head -N` of the module under a new name;
  - hole the parts with `?` or a postulated `ANY : ∀ {A : Set} → A`;
  - run with `AGDA_UNIT_SECS=60`, so that a slow probe fails within a minute.
- `-v tc.conv.term:20` on a *probe* counts "not syntactically equal" comparisons. It is too slow to run on a
  whole module.
- Record what was found in `agda-perf` notes and in this file, if it is a new pattern.

### 1.4 Step four: split, last

Split only if the module is still near the cap after steps 1–3. Splitting can't help interface loading. Name
the parts hierarchically and descriptively (`LinCore/VCode/Sim/Case`, not `VBaseC`). Don't create modules just
to give parallel agents separate files; merge those back afterwards.

### 1.5 Running checks on this machine (7 GB, shared)

- Every Agda run goes through `scripts/agda-safe.sh` (the Makefile's `AGDA_CMD`, capped by cgroup). Use
  `AGDA_SAFE_MEM_MAX=5000M` for big modules; the x86-64 root needs 6300M (`rootloop.sh`).
- **At most two builds at once, of every kind** (Agda, `make malonzo`, `cabal build`, test runs), across all
  worktrees and agents. Never run two `make` processes in the same `formal/`.
- Start checks directly. If one dies for memory, rerun it, because each module that checked keeps its
  interface. Wait (`scripts/wait-for-memory.sh`) only after a memory failure. Never write a `pgrep` loop.
- Rechecking a long chain in one process can exhaust the heap at a big module that checks alone. When the same
  module fails twice, check it alone, then rerun the top (`rootloop.sh` does this).
- Per commit, run only `make agda` on the edited modules. Extraction, full builds, tests and the root run once
  per finished piece.
- Never put logs worth keeping under `/tmp` (tmpfs, wiped on reboot). Use `~/.cache/claude-tmp/`.

## Part 2. Slow emitted code (the compiler's output)

1. **Judge by the hand assembly, line by line.** Compare the generated loop with `bench/cata/hand/*.s`
   (`bench/cata/tools/loopdiff.py`). Instruction counts and run times hide where the difference is, and they
   prove nothing about "unchanged" either.
2. **"Emitted code unchanged" only after `cmp` of the `.s`** from the old and the new compiler, over every
   program in `compiler/test` (plain and `--inline`, `asmdiff.sh`).
3. **Fix the shape where it is made**, in the lowering or the emitter, so that each loop is the hand's form. No
   clean-up passes that each shave a few instructions.
4. **Prototype to the hand first, then prove.** Stack all the changes for a loop, unproved, until it matches
   the hand; then prove it. Once a loop's proofs start, its emitted code is frozen: changing it is the user's
   decision, followed by a refreeze.
5. **No regression of a frozen loop.** A better form may change a frozen loop (then refreeze, approved at the
   merge); a worse one may not. Every codegen change lists which programs' `.s` changed and why.
6. **Weigh run time, code size and memory together.** Small microcontrollers are a target. Trading memory for
   speed ends as an option the author sets, not as a fixed choice.
7. **A runtime or link failure means some assumption hid it.** Name the postulate or unproved path that let it
   through, and record an item to tighten it.
8. **Gaps to the hand in closed arms** are collected and fixed in one sweep, at the layer that causes them (plan
   0.159, decision of 2026-12-29). Don't reopen closed proofs for them one at a time.
