# Decision state — internal

How the compiler, the IR, the machine models, the proofs and the process are
built, **as it stands today**. The language itself (what the Spec states,
what a programmer sees) is in `language.md`; `GOAL.md` is the anchor for
both. Rules cite the decision-log entries behind them, newest first
(`D262 ← D167` means D262 replaced D167). **Keep this page current:** a new
decision-log entry updates the rule it changes here, in the same commit.

---

## 1. Pipeline and IR

- **Two stages**: binding and naming live in the surface; the core IR is pure
  categorical (`let` becomes `e₂ ∘ ⟨id, e₁⟩`). (D035)
- **The compiler compiles the realization of its typing derivation**: one
  elaboration on the apex path — a derivation of the Spec's one elaboration
  relation. (D316, D254)
- **The IR has 20 constructors**: the 12 CCC generators, `μ`/`ν` symmetric
  (`In`, `out-μ`, `Cata` | `in-ν`, `Out`, `Ana`), `const`, `SigOp`, and the
  call node. `Para`/`Hylo`/`Fuse`/`NatTr` are removed; fusion returns only as
  a proven refinement. There is no pure IR evaluator: `evalᴰ` (trace) is the
  one IR meaning. (D224)
- **The IR is a program**: a compiled function table plus `main`; an internal
  call means its callee's compiled IR (well founded: no recursion). A
  definition reference is the `Call` node, lowered to `call once_<name>`; a
  SigOp node means its contract. (D245 ← D244 ← D071)
- **The IR is grade-erased**; its objects are ungraded. (D046)
- **Ana is parameterized by its environment**: the coalgebra is read at a
  fixed environment per layer. (D273)
- **The front end follows the Spec's**: the resolver keeps an import in
  place; a resolved body names neither `main` nor an own polymorphic
  definition canonically; a signature-less definition is compiled from its
  synthesis; an imported operation's key is its canonical name rendered;
  an own reference, polymorphic or not, is its canonical name. (D330, D328)
- **The server loop needs no new IR construct**: an effectful IR arrow means
  `T∞`, and the existing `Ana` against the effect type is the loop; what is
  new is its compilation (a back-edge) and its machine proof. (D313)

## 2. SigOps inside the compiler

- **Contracts are split by reason**: internal compiler SigOps (arith blocks)
  are theorems; only "the foreign callee performs its effect, respects the ABI
  and returns" is trusted, per (SigOp × target). The dispatch is split by
  owner (`Internal`/`External`). (D080)
- **Arithmetic primitives are identified by meaning, not name**: an enumerated
  type with fixed semantics, so a pure FFI contract is never mistaken for
  arithmetic. (D255, D264)
- **Orthogonal arithmetic compiler**: closed arithmetic subtrees become
  compiler-minted pure SigOps (`arith.block.<digest>`) compiled by `MArithIR`
  with register allocation. The recogniser works up to the CCC laws but may
  only absorb, skip or duplicate environment plumbing, never a part that could
  emit. (D040, D287 ← D163)
- **A comparison** is lowered to its arith block, a tag move, then the sum
  build. (D264)
- **An arith block reads its input flat**: one load per leaf at its word
  offset; an empty path is the input register itself, and a scalar argument is
  its register in the machine too. (D391, D396, D398) A block's name carries
  its input shape, so one symbol is one block. (D395) Its dispatch enters the
  block's frame as the emitted call does. (D394) A Pure SigOp whose argument
  does not decode faults (D392), and a SigOp's stack use is room-checked: what
  its call pushes plus its block's scratch. (D393)
- **The symbol encoding is total and injective** (z-encoding). (D275)

## 3. Code generation

- **The build is the register lowering (`--vcode`)**, the one path the apex covers: the driver's checked settings
  are `--vcode`'s, and it is the only lowering: the slot lowering, its `--slot` flag and its proofs are deleted.
  (D801 ← D775 ← D770, D524)
- **Arguments and results in registers**: a call whose arguments fit in the arch's allocatable registers passes
  them in `Gp 0…`, a return whose results fit returns them there, each by its own count; the moves are the checked
  parallel move, the caller's buffer the fallback. The buffer's address is passed only when the arguments or the
  results do not fit, and a function keeps it only when its largest return does not fit. (D779 ← D778, D777)
- **`--unchecked`** drops the room checks from the default build's file: outside the proof, for comparison and
  trusted inputs; the CLI warns. (D780 ← D489)
- **Named definitions compile to direct calls** (`once_f(a)`); a closure is
  built only where a function is used as data. (D064)
- **Closure convention**: a closure is `[env, code-addr]`; a call loads it into
  `%r12`, passes an `(env, arg)` pair and calls through the code cell. A
  closure's environment may be a pointer or an inline value. (D053, D181)
- **Relocatable code**: the emitter produces a compilation unit (entry block
  plus named blocks for closure bodies and algebras), and `link` is the only
  place positions appear. Label scoping is proved over the linked program via
  `NoCross`. (D159 ← D158, D101, D088; D160)
- **Labels are structured identities** (`LabelId {owner; path; idx}`) with
  distinct provenance for jump labels and closure bodies (`thunk`), so a call
  target can never match a jump label. Emitted labels are unique and every
  reference resolves (`EmittedWF`, proved). (D089, D082, D100)
- **A ν is a two-cell heap suspension** (seed, coalgebra code), the same
  machine object as a closure; `Out` forces it; `Ana` re-suspends by
  allocating fresh nodes, `in-ν` does not. Its witness says what forcing it
  does (`NuV`, coinductive: the force's run yields a layer of `NuV`s); the
  seed stays opaque. (D364 ← D356, D189, D199)
- **One cata codegen**: no recursive position → one algebra call (at a
  boxed μ, `Mu (K Int)`/`Mu (K Float)`, the call's first row reads the layer
  out of the box, `strat-box`, D366); any
  recursion → the generic post-order walk (flatten, then fold with a value
  stack). No shape-specialised fold codegens; speed returns as optimisations
  proved against the walk. Every algebra call gets a FRESH `(env , layer)`
  pair; reusing one pair per fold waits for the linearity / in-place work.
  (D363 ← D131)
- **Float constants are emitted as IEEE bit patterns** (x86-32 still `ud2`).
  (D079)
- **Every prologue is `c-entry`'s own lowering**, never a hand-written frame.
  (D261)
- **Targets**: x86-64, x86-32, riscv64; each Interpretation provides
  `<M>.<arch>` code. (D034)

## 4. Memory

- **Allocation is mechanical**: nothing in the language or the IR chooses
  where a value lives; placement follows role; every IR is net heap-neutral,
  enforced by the `bump` type. (D142 ← D012, D013, D014)
- **Destination passing at definition boundaries**: the caller supplies a
  returned value's destination; no let-sinking — results land in a
  caller-designated output, so callee interiors are dead at return.
  (D147, D146)
- **Representations**: no pointer tagging, heap base 0; register-fitting sum
  payloads and compound components are stored inline; both stack and heap
  sums write their tag; a `Unit` input has no residence. (D073, D077, D149,
  D187, D078, D074)
- **Values are heap-only, today**: every location inside a value is a heap
  location, so no frame move (`enter-call`, `leave-frame`) can kill it; no
  `lea-slot` is emitted. (D364) *Decided to change, not done:* a value whose
  type fixes its size lives in a frame slot (its caller's, for a result), and
  frames come before any `free` (no interim free list). (D379, D380 ← D364)
  The memory work that does it moved to the linear core (plan 0.146).
- **Ownership is static; no run-time ownership information** (no counts,
  tags or shared flags): a heap value is owned, borrowed or copied, as the
  compiler decides; a result never shares structure with a borrowed input
  (choice A); a linear value is always owned, so in-place update needs no
  check. **Two heaps**: the stack for statically sized values, a cell heap for
  μ/ν structures and escaping closures, growing toward each other. (D402)
- **Flat values**: a base value, and a μ/ν node's layer, is laid out as
  `Spec.ABI` lays out a struct; a recursive position, a closure or a ν inside
  it is one pointer word; blocks are sized per type. (D384, D381) An offset
  store writes a cell of its block or faults (D385); a 0-word component is read
  by copying the pointer (D387); a sum's padding is written when it is built
  (D388); a scalar has no memory residence, and a copy's source is any location
  (D389).
- **Live means in scope**: a value's cells are its footprint, read off its
  validity witness; the live cells at a point are the footprints of the values
  in scope; nothing keeps a separate live set. The three invariants of memory
  use: every allocation is freed, no read of an unwritten cell, no dead store
  of the compiler's own beyond the IR's discards. (D400) Escapes copy first
  (β1, β2: done), then values move into frames (β3–β6: not done). (D399) β3's
  design with a footprint frame (D401) is shelved for the linear core.
- **A μ value is a heap pointer at every functor** (`MuRep`): a layer that is
  already a pointer (sum, product, μ) is the node itself; `In` boxes an
  `Int`/`Float` layer into a fresh pair block whose first cell holds the
  layer's word (inline, or a pointer to it), which `out-μ` (`load-indirect`)
  and the cata's call (`strat-box`) read back; a `Unit` layer gets a fresh
  block. (D366)
- **Closures are heap-moded**: a stack-resident closure would halt `do-call`.
  (D184) A closure node is `[env-word, code]`; a call passes the call pair
  `[env-word, arg]`, and a flat environment is rebuilt by the body; a
  non-pointer environment is the word its cell holds. (D386, D390)
- **The layout model**: heap up from 0, stack down from an opaque top, a ghost
  floor `lo` the allocation raises to the stack pointer; memory exhaustion is a
  per-allocation room premise against the stack pointer (a hypothesis until
  the room checks land), never undefined. (D090, D208; GOAL.md "unlimited
  memory")
- **The room checks are a late pass over the abstract image**: `IRToTrace`
  and its proofs do not see them; one compare (`frontier + k ≤ stack
  pointer`, else the Host's `once_exhausted`) covers heap and stack, and the
  budget "room ≥ spend until the next check" replaces the per-arch room
  parameters. Placement (C.2, then toward C.1) is the pass's alone. (D377)
- **`--alloc` selects the allocator** behind dynamic calls (bump, malloc,
  mempool, arena), not a placement mode; it is parsed but unwired until the
  allocator subsystem (plan 0.146) is. (D142 ← D014)

## 5. The machine models and the correspondence

- **The flat machine owns control transfer**: the call is modelled
  (`do-call`), the return address lives in memory (the ghost stack is real),
  and a code address is an address (resolved through `find-label`). (D092,
  D093, D096 ← D081)
- **The stack correspondence covers every live frame down to the concrete
  stack's floor** (the abstract stack has none, below); the window is
  one-directional and entering a frame clears it; the call owns the
  return-address slot. (D085, D090, D086)
- **A frame is an address tagged with its depth, and the abstract stack has
  no floor**: a callee's frame is new for every caller, the lowest included
  (`shift-≺`: a shift of at least one slot is strictly below; `shift-below`:
  shifting a frame already below another keeps it below). Running out of stack
  is the concrete machine's outcome, observed by its room checks (plan 0.123,
  D377/D378; the budget `FlatCore.Budget` replaced `StackRoom`/`CallRoom`).
  (D362)
- **The stack pointer is represented once, on the frame.** (D084)
- **The call window's head row is per-arch**; RISC-V spills its link onto the
  reserved cell. (D105, D106)
- **Every way into a closure body is refuted** except the call. (D094)
- **The closure register is tracked** (`r12-eq`). (D097)
- **A role nothing produces is state the machine does not have** (`Input2`
  retired; injective role → register maps). (D108)
- **A closure value carries its behaviour**: its witness names the code's
  label, which resolves in the program, and the block's run on every valid
  argument (`ArrowV`/`CallRuns`). (D364 ← D170)
- **`next-slot` is a construction-time frontier only.** (D150)
- **Which leaf a load reads is a program fact** (`LoadsWF`). (D129)

## 6. The correctness obligation

- **Per-IR obligation** (`IRObsCorrectF`): indexed by the emission site
  (frontier, label base) and by observation depth; it takes its
  sub-IRs' correctness as arguments (star-shaped); it owes memory
  preservation below its own frontier (split into stack and heap), frontier
  monotonicity and frame preservation; it takes the block channel
  (`BlocksAt`). Its frontier premise is the run-time invariant
  `next-slot alloc ≡ 0` (D359). It is stated over every entry return stack `rs`, owing
  `fret ≡ rs`, the frame and the frame stack beneath it only when the run
  returned. (D357, D358, D152, D155, D180, D202, D204, D206, D208, D210, D215)
- **Calls are proved, not assumed**: `apply` reads the callee's run off the
  closure and `Out` off the ν; `curry`, `Ana` and `in-ν` prove it through the
  block-call lemma; the program's functions run as the table says (`FnRuns`,
  by induction along the table). `BlockRuns` is a premise of the obligation
  holding only facts about the image, proved for every linked program
  (`FlatFromObs.block-runs`); `once-certified` has no block-table hypothesis.
  `cata-correct` is a theorem. (D364 ← D360, D356, D188, D198, D218)
- **The value relation is a function on types, not a datatype**: `ValidAtWF`
  dispatches on the IR type to non-recursive cases parameterised by their
  components' validities (no pragma); the arrow and ν cases state what the
  block does, the computation half stays `MachineRefinesObsF`/`CalleeRun`;
  μ is a separate first-order relation. A `data` index cannot pin the
  function a closure denotes (D217). (D364 ← D283, D213, D216, D217)
- **The trust base on `freyd-spec`**: the step-budget and fuel postulates
  are gone (the claim is weak bisimilarity of traces), a callee's run (`CalleeRun`) says a
  stopped callee has not left the program, `opt-trace` is restated over
  traces. (D326) `opt-trace` is now a theorem: the optimizer keeps a
  program's trace, and the codegen chain is stated at either build. (D347)
- **The optimizer associates composition to the right** and a rule checks only
  the term it drops for an effect; eta holds up to `Unit`/`Void`. The arith
  recogniser reads compositions however they nest. (D349)
- **A closure applied where it is built is inlined** (closure beta); a rule
  through a chain leaves the chain right-nested. (D350)
- **A compiler-owned SigOp names a block of the file, proved**: the arith pass
  leaves no bare primitive, a block's contract carries its body (`blockV`), and
  the lookup half of `arith-sigop-contract` is a theorem on all three arches;
  `arith-sigop-run` (the block's code simulates the SigOp) stays assumed. (D351)
- **Two tool hypotheses about `String`** (`Once.Postulates` T1, T2:
  `toList-++`, `toList∘fromList`, the standard library's own): facts about the
  primitives Agda does not export (before, `Data.String.Unsafe`'s `trustMe`,
  uncounted). With them a word name renders apart from every other, and a
  generator — carrying `WordName` in its typing rule — is found by its
  rendered key. (D329)
- **A third tool hypothesis, about `isDigit`** (`Once.Postulates` T3,
  `isDigit-value`): the primitive accepts the decimal digits only. With it
  `once fmt` prints a float literal back as itself. (D343)
- **There is no global program bound**: a closure carries its own body bound.
  (D214)
- **Dataflow disciplines are discharged by type-indexed shape correctness**,
  stated over values, residence-generically. (D076, D077, D075)
- **Observation at codata is bisimilarity**, never `≡`; no
  bisimulation-to-equality axiom. (D201)
- **The Spec's effectful meaning is a tree of its grade's monad; the IR's is
  still a finite `T` tree** (until plan 0.117 G). At `act` both are finite and
  related by `RelT′`; at `eff` the Spec's is a `T∞` tree, related by
  `RelT∞′` (the same nodes, read off the finite side), which respects
  bisimilarity on the `T∞` side (`RelT∞′-≈`) and gives the same events at
  every depth (`RelT∞′-events`). (D313, D312)
- **Checking a definition against its signature is equality with the
  synthesized principal type**; subsumption only at a use. Mode agreement is
  plain "inferred ⊑ checked". (D314; F3a's `_≼_` and guard rules withdrawn)
- **The checker decides the compiler's bidirectional judgment**: proved SOUND
  and COMPLETE against it; the judgment's elaboration is its own (each rule
  produces its core term), so the checker's output is a derivation of it.
  (D316 amended, D305, D256)
- **The checker is plain code; its soundness is a theorem about it**
  (`TypeCheck.ElaborateSound`), never extracted; completeness is proved on
  results and its strong form derived. (D340 ← D337, D334)
- **The theorem is the Spec's**: `once-compiler` is stated over the Spec's
  source, typing and behaviour; the compiler's own proof is carried there by
  two proved bridges (`SpecApex.bridges`: what the compiler types is a Spec
  program meaning the same; every Spec program the compiler types). (D332)
- **The compiler has no internal language beside the Spec**: every module
  that restated the Spec uses the Spec's definition; the rest is compiler
  code in the compiler's namespaces. The IR's semantics (`Once.IR.Semantics`:
  machine values, the evaluator's computations, events) are the
  implementation's, related to the Spec's meaning by proved bridges, not a
  copy of it. (D336, D337 ← D333)
- **The environment ending a run is the platform's, not the Spec's**: that the
  environment does not end or block a run at an operation whose answer type is
  inhabited is a named clause of the trusted platform contract. An external
  callee's stack window is that operation's own: its stub declares its words
  (`#once stack <name> <words>`), the CLI reads them, the room checks run at
  `call-words + words`, and the apex is at every declaration of them, over
  the implementations whose callees keep within them (`Spec.ABI` change at
  merge; `Spec.Correct` unchanged). (D797 ← D776, D767)
- **The two-cell heap build is one shared proof** (`curry`, `Ana`). (D190)

## 7. Proof engineering

- **Agda, `--exact-split`, warnings are errors**; a deliberate fallback clause
  carries `CATCHALL`. (D278 ← D049)
- **Model step functions reduce**: no `with` in `exec`; definitions that
  proofs rewrite through expose their scrutinees. (D110)
- **No `with`, no `rewrite`**: a classifier's result is dispatched by a
  top-level helper taking the result as a parameter, proved about for a
  variable result; shapes are views. (D421 ← D110, D373)
- **A non-injective index belongs in a record.** (D145)
- **Every assumption is a named postulate** (no anonymous hatch), so the
  ledger counts it — and, by `language.md` §12, a debt. (D175)
- **Islands are judged by reachability from the apex**, not by imports; dead
  code is deleted. Progress is measured against the live interface, not green
  islands. (D176 ← D141, D212, D151)
- **When deleting a realm, find which premises it silently discharged.** (D133)
- **The Haskell bridge mirrors no Agda shapes**; predicates it needs are total
  Agda; `make check-extraction-sync` reports drift. (D162)
- **No `public`**: a shared instance is a named module application that copies
  only the names used through it (`module N = X args using (…)`); importers
  open it by name; the Spec re-exports nothing. (D418 ← D306, D277)
- **The back end does not depend on the front end**; the types as written
  (`Spec.Surface.Type`) are shared; `make layer-gate` ratchets it. (D419)
- **Checking cost is engineered**: what Agda must unify or normalise is kept
  small — pinned implicits, `opaque` states, lemmas over variables instead of
  `with` over big contexts, `using` on module applications; the measured
  catalogue is D373. (D373)

## 8. Process and tooling

- **Every module fits on its own**: at most 3 GB peak RSS and 50 s checked
  alone with its imports built (the apex modules exempt from time), measured
  one module per process by `scripts/agda-profile.py`; the backstop checks
  one module per process, leaves first. Open: `CoherenceS`, `UseAgree`. (D373)
- **Every Agda run fits 3.3 GB** (agda-safe's default cap; the heap 600M
  below it, `-c`), so two sessions share the machine: a whole cone is checked
  one module per process, leaves first (`scripts/check-cone.py`), then its
  root on fresh interfaces — `make certified-per-module`, `run-ast-dumps.sh`,
  the backstop. `make certified` is the one-process fast build (5.5 GB). (D417)

- **Merge gate checks reachability from the apex**: the trust base must not
  grow without a decision. (D279)
- **Stale imports are gated** (`make lint-imports`). (D139)
- **Effect tests assert the bytes** an effect writes, against the
  byte-writing Interpretation; an exit code is not an effect observation; a
  recursion scheme is tested at a functor with two recursive positions.
  (D220, D221, D199)
- **A rejecting test names its reason**: `Rejection.assertRejects` with a
  fragment of the error that names the rule; a bare "rejected" check passes
  for any error. (D368)
- **A rejection names the rule the program breaks**: a polymorphic name at a
  known type it has no instance at is `NoInstance` (its type and the known
  one), a check-only construct with no target says it needs check mode,
  `compose` reports the route that determined its middle type; every
  `TypeError` variant is produced by the elaborator. (D407)
- **Measuring Agda**: `touch` does not force a recheck; confirm a `Checking`
  line. (D200)
- **Both builds are tested**: the exit suites and `traceCases` build each
  program with and without the optimizer and require the same output; each
  optimizer rule has a test (`Optimize.Examples`, `opt-rules.once`), read
  through `once elaborate` / `once optimize`. (D348)
- **The Spec imports no implementation module**: it imports only itself
  (`make spec-gate`). (D306, D316 ← D300)
- **The extraction is what the CLI runs** (`Once.Extract.Root`); the
  correctness proofs are type-checked, not extracted. (D334)
- **One layout, no options**: `once fmt` writes the canonical layout, its
  style constants in code (width 100, indent 2); `--check` enforces it.
  A comment stands on the declaration after it; before the first one a
  blank line of the text ends the file's comments. (D342, D346)
- **`once fmt` is proved, outside the compile path**: formatting keeps the
  module (`roundtrip`) and hence the apex's meaning (`format-denotes`); a
  text without comments is formatted by its module alone; formatting is
  idempotent whatever the comments and keeps the comments' words in order;
  the apex carries these
  (`CertifiedBuild.formatter`).
  The layout lexes as its tokens by construction (`apart`, line comments,
  own digits). (D343)
- **A CLI command is a function beside the compiler, never a mode of it**:
  `Once.Compile` exposes functions (`compileFileFromModule`,
  `assemblyFromModule`), not stages; each tool is one pure function in its own
  tree (`Once.Inspect`: parse, check, elaborate, optimize; `Once.Measure`:
  stats; `Once.Format`: fmt) with its own bridge module, and no compiler module
  imports one. What `elaborate`/`optimize` print is what a built file is
  emitted from, proved (`CertifiedBuild.inspector`); `stats` is a measurement
  and carries no theorem. One allocation mode on the command line, `Heap`, the
  one the apex covers: there is no `--alloc`. (D352, D142)
- **What runs is one record, and its unproved part is counted**: the CLI calls
  only fields of `Once.Extract.Root.runs`; `run-ast-dumps.sh` dumps PROVED (from
  `once-certified`) and RUNS (from `runs`), and `ast-compare.py` reports RUNS ∖
  PROVED, each declaration declared by `runs-unproved.allow` or a gap. The apex's
  `compile` assembles `assemblyFromModule`'s text, the function `build` calls.
  (D353)
- **Nothing the CLI runs is an unproved gap**: `check` decides the compiler's
  typing (`check-decides`), `build` links an executable exactly when
  the compiler's `moduleToIR` finds a `main` (the apex's case split), and the
  imports the CLI loads are the declared ones (`loader`). (D354)
- **`check` decides the Spec's typing of a module** (`checker`): it accepts a
  source exactly when `src ⊢ᴹ tm` (`Spec.Source`), a library over its signature
  with every `main` an entry; `check-decides` (the compiler's typing) is a lemma
  under it. A program's denotation is a library's (`DenoteModule`) and its entry.
  (D355)
- **Merging renumbers the branch, not master**: a long branch may be squashed
  before the rebase; its decisions and plans whose numbers master took are
  renumbered past master's, changing only the branch's own lines; the rebased
  branch is pushed under a new name, not force-pushed. (D365)
- **The site facts are read off the run, not checked**: the abstract machine
  FAULTS where a target cannot follow (non-pointer load/store, unwritten
  cell or slot, a tag branch on anything but a tag or a heap pointer,
  `out-nz` on anything but an `Int` word); the program's run never faults
  (`FlatFromObs.start-sound`, from `ir-obs-correct`), and each site fact the
  correspondence consumes is that one step, computed. The heap starts one
  word up, so no heap address is 0. (D367)
- **Wide refactors run the keep-going driver** (`scripts/agda-keepgoing.py`):
  one Agda process, every independent error per pass. (D333)
- **Build modes**: executable iff the module defines `main`; `--lib`/`--exe`
  override. (D008)
- **The installed compiler**: Strata is only read (objects go beside the
  output) and is found by `--strata`, walking up from the input, then the
  CWD, then `<bindir>/../share/once/Strata`; the default target is the
  host's; there is no C backend. Package `once-lang`, binary `once`. (D341)
- **seL4's numbers are checked**: every one sits in a `seL4 numbers` block of
  its file and is compiled against the pinned kernel's headers. (D406)
- **Nix flakes** configure projects; **fourmolu defaults** format Haskell;
  the three layers are the **Strata** (`Generators`, `Derived`,
  `Interpretations`). (D028, D006, D016)
- **Source positions ride on literal tokens only.** (D122)
- **Decision numbers are per branch until the master merge**, which renumbers
  the branch's entries from master's latest. (D776)

---

## Open — for the user

1. **D076**: whether the shape layer is complete is not recorded.
2. (Closed by D364: `BlockRunsHyp-<arch>` are deleted and the block table is
   proved; the apex's remaining parameters are the 19 resource bounds.)
