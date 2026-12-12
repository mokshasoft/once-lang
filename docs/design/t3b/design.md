# T3b — the forward monoid arm, its recogniser, and `--report` (plan 0.159 T3b, T3c; D764, D768)

Design written before any code (keep-going, 2026-12-10), checked against eff1d8814. Revision 2 (§9) answers
the review of revision 1 (5a8d2c60e): each point was checked in the code, and the points about what the core
looks like were checked by `--dump-core` probes with the dev compiler (`once-lang4` build of 13:01, the
parent of eff1d8814 minus G4's known-tag rewrite, which does not touch folds or arith). It settles the
questions T3b leaves open after D764, each by GOAL.md, the Spec (untouched), and the recorded entries D625,
D676, D685, D689, D522 (c), D763, D764 and its amendment. Its decisions are recorded as D768, including where
they amend D764 (§9, points 9 and 10).

Sources read: plan 0.159 T3b/T3c, `bench/cata/hand/monoid-target.md` and `{bool-and,bool-or,list-count}.s`,
`CoreOpt.Rewrite` (`sev`, `known?`, `sumFold?`, `isAddSem`), `CoreOpt.SymbolicRun` (`Out`, `sound`),
`CoreOpt.KnownTag{,Laws}` (`kt-sound`), `VCode.Compile.Lower` (`sumFoldFun`, `blockFun`; parameters `fmt`,
`bw`), `CoreOpt.Lifted` (parameter `fmt`), `VCode.Arm.Monoid.ForwardFold`, `VCode.Arm.ListSum.*` (D632's
shape), `Bridge.Expr.Translate` (`Lq (cata …)`, `foldRd`, `FC`/`FDC`/`Rd`), `Surface.Syntax` (the checked
tree), `TypeCheck.Elaborate` (where `cata` is built), `Inline.Defs` (`inl`, `pass`), `Image.Machine`
(`kfold`, `kbfold`, `blockᴵ`), `Image.Universe` (`tmGot`, `allK`), `Compile.Driver` (`srcsAtᵛ`,
`coreTextMain`), `Compile.ImageAndFile` (`imageT`, `imageV`, `InlineOp = RegOps`), `CCC.Machine.SMCore`
(`RegOps`), `Arith.SigOp.{Block,Builders}`, `Arith.Machine.Recognise`.

## 0. What is there today

- A fold's block is chosen per KEY: `blockFun j (kfold ds F alg) = sumFoldOr … (sumFold? F alg)`; every other
  key, `kbfold` (the lent fold) included, takes the generic `lowBlock`.
- `sumFold?` reads the algebra by `sev`, a symbolic run that follows plumbing, tags and the compiler's own
  SigOps (D676), and nothing else: no label call, no closure.
- The owned fold's algebra reaches `sev` already substituted: the bridge builds
  `llamω (lcata F owns (cast bev)) ∘l Lq alg`, and `CoreOpt.Lifted` replaces `bev` by the known closure's body
  (D625 (1)). What it then sees (`Core.Show` prints `sev`'s reading as `[nil: … cons: …]`):

  ```
  bool-and (bench/cata): cata (+ 1 (* (+ 1 1) Id)) →(+ 1 1) [nil: ? cons: ?]
       (case (bfst (blift (app L1 …)))        -- nil:  trueB, a label call
             (bsnd (blift (app L4 …))))       -- cons: andCons, a label call
  L4 = … case (evω (lamωᶜ … (app L0 …)) …)    -- andCons: `case falseB (\_ -> snd p) (fst p)`
  probe (Int, nil `zeroI`, a label):
    oneCons p = 1 + snd p          [nil: ? cons: (arith.block.<add>{+} <1,v1>)]
    fst p + fst p                  [nil: ? cons: (arith.block.<add>{+} <v0,v0>)]
    fst p + (snd p + snd p)        [nil: ? cons: (arith.block.<add>{+} <v0,(arith.block.<add>{+} <v1,v1>)>)]
    fst p - snd p                  [nil: ? cons: (arith.block.<sub>{not +} <v0,v1>)]
    Float: fst p +. snd p          [nil: ? cons: (arith.block.<fadd>{not +} <v0,v1>)]
  ```

  On `--vcode` each surface arith op is its own block over a pair (`as-block`); a literal is an `lconst`
  operand, not fused into the block (the fusing recogniser `Arith.Machine.Recognise` belongs to the slot
  path's IR optimiser). Float `+.` is a float arith block too (not `primV p-fadd`, which is the SigOp's
  table entry). Every nil above is a label call, so `sev` reads none of them.
- The lent fold (`foldRd`, D522 (c)) is
  `lul ∘l (drop ⊗l lid) ∘l lend (lcata F (borrows refl) (bsnd (cast … bev))) ∘l ρl⁻ ∘l blift (… Lq alg)`
  (`_∘l_` is `infixr 9`: right-nested, as the dump prints it):
  the algebra is a call of a closure that sits in the fold's environment, so the key `kbfold ds F p alg` holds
  only `bsnd bev`. The closure itself is `lamω (case (bfst bev) (bsnd bev))` over an environment that holds
  the two arm closures (`trueB`, `andCons` as `lamωᶜ`): two levels of known closures.
- A lent fold exists where the bridge reads a fold in place (`Rd`'s `rd-fold`: a closed fold applied to a
  path). The probe `both xs = (andL xs, andL xs)` gives one lent `lcata` (the first component) and one owned,
  at the default setting and at `--inline` alike. The bench rows `toI (andL xs) + 2 * toI (andL xs)` give two
  owned folds over a copy (the plan's side finding): not a lent fold.
- Keys are collected per occurrence (`Image.Universe.tmGot`: types are deduplicated, keys are not). One
  `lcata` node can give more than one key: under `llamω b γ` the body is collected under `?!` and again via
  `kbody1 ds (ownω b)`/`tmGotO`. Nothing compares core terms for equality.

## 1. Provenance: one source path, as a field on each reported former

### 1.1 The decision

A **source path** is the definition's name plus the path from that definition's root to the node, over the
CHECKED and INLINED source tree (`Once.Surface.Syntax.Expr` after `Inline.Defs`: the tree the bridge reads).
This amends D764 (1), which said "the node in the surface AST, computed at the surface" (§9, point 9): the
checked tree is the first tree every later pass shares, and the inliner is the one walk that visits every
definition on `--vcode`. The path names the checked tree's formers, which follow the surface's closely but
not exactly (`fst p` is `morph-app mp-fst p`, an operator section is `comp'`/`fork'`, …). It lives in a new
leaf module `Once.SourcePath` (top level, not under `Surface`: the back end imports it through `Core.Syntax`, and the layer gate keeps the back end off the front end; it imports only the standard library):

```agda
data Former : Set where      -- the checked tree's formers that have children (Surface.Syntax.Expr);
  f-lam f-app f-effApp f-pair f-fst f-snd f-inl f-inr f-case f-absurd f-let f-num  -- `f-` because
    f-liftMorphism f-morphApp f-comp f-copair f-fork f-curry f-cata f-ana f-loop : Former  -- `let`, `case` are keywords
record Step : Set where constructor step ; field former : Former ; child : ℕ
record SrcPath : Set where constructor at ; field def : String ; rsteps : List Step  -- steps reversed
unplaced : SrcPath           -- the checker's and the slot path's: no path known
```

Printed without the `f-`. `let` is `let'` (child 0 the bound expression, 1 the body); `case` is `case'` (0 the scrutinee, 1 left,
2 right); `fst`/`snd`/`inl`/`inr` are the primed formers; `morphApp` is `morph-app` (the checker's `fst p`).
The path is carried as a FIELD of each former `--report` names, the same field on the checked tree and on
the core: `{at : SrcPath}`, implicit. In this unit that is one former on each side:

- `Surface.Syntax.cata` gains `{at : SrcPath}`;
- `Core.Syntax.lcata` gains `{at : SrcPath}` (`lcata : ∀ F {at : SrcPath} {A E E′ I} (w : Hold …) → …`);
- the image's fold keys carry it too, for the report (§2.2): `kfold ds F {at} alg`, `kbfold ds F {at} p alg`.

Later report kinds (T3c) add the same field, with the same rules, to their formers: arith/sigop sites
(`num`, `sigOp` ↦ `lop`), calls (`app` of a label ↦ `lapp`/`bapp`/`levω`), allocations (`In` ↦ `lIn`),
copies (`dup`/`bcopy`). No second "where" mechanism is made; what is shared is the type, who writes it, and
the rule that every pass keeps it.

### 1.2 Who writes it, who keeps it

- **The checker writes `unplaced`** at its three `cata` constructions (`TypeCheck.Elaborate`, lines 262,
  1045 and 1498 at eff1d8814). The checker and its proofs are not threaded with a path.
- **The inlining walk writes the path.** `Inline.Defs.inl` already visits every node of every definition on
  `--vcode` (the pass runs at every decider, D753: a definition not chosen is still walked). It gains the
  current path: `inl bs p e`; `inlCs bs c` starts it at `at (csName c) []`; each recursive call extends it by
  the child's `step`; at `cata` it sets `at = p`. `coerce` and `closed` add no step (the checker and the
  inliner insert them).
- **Copies keep the origin's label.** A spliced body (`closure f ↦ closed e_f`) is not walked again: `e_f` was
  located when `f` was walked, so every copy says `f/…`. `CoreOpt`'s substitutions (`sub`, `known?`), `ownω`,
  `KnownTag`'s case-of-case and every other pass copy subterms verbatim; where a pass REBUILDS an `lcata`
  (`opt (lcata F w alg) = lcata F w (opt alg)` and its kin) it binds and passes `at`. A pass that synthesises
  a fold that has no source (none today; `Bridge.IR`'s slot bridge) writes `unplaced`.
  (As built, S2: a body `TypeCheck.Link` splices — every reference to a definition with a `PolyType`, as
  `closed e`, BEFORE `Inline.Defs` runs — is walked at its use, `closed` adding no step, so its folds say the
  use's path: `monoid-sum`'s `sumL` fold is `main/effApp.1/app.0`. Naming the definition there needs `closed`
  to carry its origin, a front-end change left to T3c; D768.)
- **The bridge copies it.** `Lq (cata {at = a} …) = llamω (lcata … {at = a} …) ∘l Lq alg`; `FC`'s `fc` binds
  `a` and `foldRd` copies it to the lent `lcata`. `tmGot` copies it to the key.
- **No proof reads it.** Meanings, images and lowerings match `lcata F w alg` / `kfold ds F alg` with the field
  omitted. Only the report reads it; the emitted code cannot depend on it.

### 1.3 Why a field, not a located node

D764 left the choice open ("both touch about the same files"). They do not, on reading the code:

- A located node `lsrc : SrcPath → Tm → Tm` (and its twin in the checked tree) is a new former: every
  exhaustive function and proof over `Tm` gains a clause (`kt-sound` alone has 40; `Events.Semantics`,
  `Image.Universe.tmGot`, `Lower`, `OpsKept`, `Linearity`, `Bridge.Expr.MeaningProof`, … about 50 modules
  on the Certified cone).
- Worse, it hides structure from the existing rewrites: `CoreOpt` matches `llamω t γ ∘l q`, `known?`,
  `KnownTag.compV` heads, `FDC`'s `closed e`. A wrapper between a fold and those patterns makes each rewrite
  silently miss (slower code, no proof fails). Every pattern would have to look through it.
- The field is omitted in every PATTERN (implicit), so it costs the sites that BUILD the former and the
  lemma TYPES that name it (each needs `{at}` bound, or Agda leaves an unsolved meta). At eff1d8814: `lcata`
  has 125 occurrences in 46 files; the checked `cata` appears in about 30 files outside Spec (the word
  `cata` 724 times in 160 files, most of them Spec's, the slot IR's or comments). Beyond the obvious modules
  the checked-tree side includes `TypeCheck/{ElaborateSound,SpecWitness,Link}`,
  `Metatheory/EffectSoundness/Fundamental`, `Denotation/{SourceDenote,RealizeS}`,
  `Adequacy/{MeaningBridgeS,FaithfulLemmas,SourceRefl,ResolveFaithful,CoherenceLaws*}`,
  `Surface/Elaborate` and `Bridge/Expr/MeaningProof` (24 uses). Each edit is mechanical.
- Neither has a runtime cost; only the field keeps every rewrite as it is.

### 1.4 Place and content stay apart

The source path names WHERE a node came from; it is a report key and nothing else. WHAT a block computes keeps
its content name: an arith block stays `arith.block.<digest>` (`Arith.SigOp.Block.block-digest`, identical
expressions share one block), and a fold's block symbol is plan 0.163's structured `Sym`. Two `+` sites share
one block and keep two paths. Source positions (line:column) join `SrcPath` as a field when the parser keeps
them (plan 0.159 T3c); the key stays the path.

### 1.5 Printing

`def` printed as given (`andL`; a qualified one dot-joined), then `/former.child` per step, e.g. `andL` (the
fold is the definition's root), `sumBoth/app.0`, `main/let.1/pair.0`. `unplaced` prints `?`.

## 2. `--report`: one line per decided fold block

### 2.1 The decision function

`foldVerdict : Defs Γ → (F : LF) → Hold F E E′ I → Tm Γ (algE w) (LF∙ (algF w) A) A → Verdict` (new,
`CoreOpt.Recognise.Monoid`, §4; named so as not to clash with `Core.Syntax.foldPick : LF → Maybe (LoopL F)`,
which `Image.Machine`, `Universe`, `CopyCode` and `Events.Total` use) is THE choice. It takes no arch
argument (§4.2): `Lower` (parameters `fmt`, `bw`) and `Lifted` (`fmt`) keep their parameters.

```agda
blockFun j (kfold ds F alg)    ev = armOr ds j F owns        alg ev (foldVerdict ds F owns alg)
blockFun j (kbfold ds F p alg) ev = armOr ds j F (borrows p) alg ev (foldVerdict ds F (borrows p) alg)
```

`armOr … (forward-monoid m) = monoidFoldFun j wE wC own m`, `armOr … (general r) = lowBlock j κ ev`. The lemma
tying a verdict to the code: `pick-arm : foldVerdict ds F w alg ≡ forward-monoid m → blockFun j κ ev ≡
monoidFoldFun j … m`, by rewriting `blockFun`'s definition with the hypothesis (a `subst`, not `refl`).

### 2.2 The report reads the image's own keys

The report is not a second walk of the core. It is a function of the image's universe, the value the code is
lowered from:

- `Image.Universe` keys already list every fold block (`allK U`); with `at` on `kfold`/`kbfold` (§1.1) a key
  says where it came from. `Compile.Report.foldLines : Univ → List Line` maps each fold key `κ` of `allK U`
  to `line (atOf κ) (ownOf κ) (verdictOf κ)`, where `verdictOf (kfold ds F alg) = foldVerdict ds F owns alg`
  is the very expression `blockFun` cases on (`blockFun`'s clauses are rewritten to call `verdictOf κ`, so
  the two are one function, not two equal ones). Other keys give no line.
- So each line is the verdict of a block the image has, and each fold block gives a line: `line-of-key :
  κ ∈ allK U → foldLine κ ∈ foldLines U` and its converse, by `map`'s membership lemmas. A key collected twice
  (the `llamω` body under `?!` and again via `ownω`, §0) gives the same `(at, own, verdict)` twice, which the
  printer deduplicates.
- The universe for both: `Compile.ImageAndFile.univT et pm` is `univ` at the very argument terms `imageT`
  passes to `imageV` (which computes `univ ds f` of them), and the report reads `univT`. (As built, S2:
  `imageT` is NOT re-spelled through shared names `coreT`: a second spelling of the concrete program made
  `VCode.Apex.ImageEquation`'s and `VCode.Image.Facts`' `refl`s over `imageAtV` evaluate the passes, over
  420 s each, D700.) At the driver, `srcsAtᵛ` and the new `reportAtᵛ` share
  their prefix by one function `vcodeSrcs all srcs = inlineDefs all srcs` (with `mainOf srcs`), so the report
  is of the sources the file is built from at the same `all`.

### 2.3 The format

```
# once --report 1
fold andL owned forward-monoid(and, zero=false)
fold andL borrowed forward-monoid(and, zero=false)
fold countL owned forward-monoid(+, g=const 1)
fold sumL owned forward-monoid(+)
fold subL owned general(op not a monoid: Int -)
```

- One line per distinct `(path, ownership, verdict)`, sorted bytewise, duplicates removed. Copies of a fold
  (inlined at several uses, substituted by CoreOpt) agree and collapse to one line; if copies were ever
  decided differently, each verdict gets its own line, so nothing is hidden. Counts are not printed: they
  depend on the inlining setting.
- Fields are space-separated: kind (`fold`; later kinds: `arith`, `call`, `alloc`, `copy`, `layout`), path,
  ownership (`owned` | `borrowed`), verdict last (the only field with spaces, inside its parentheses).
- `forward-monoid(OP[, g=const K][, nil=C][, zero=Z])`: `OP` the monoid's name (`+`; for the case form on a
  `Unit + Unit` head `and`/`or`, and `zero=false`/`true`, the names of the two tags as Once's `Bool` prelude
  calls them: `inl` is false, `inr` true; the names are printed for any `Unit + Unit`, which is the type
  `Bool` is); `g` only when the cons layer reads a constant instead of the head (count); `nil` only when the
  nil constant is not the unit; `zero` when the monoid has a left zero (the borrowed loop exits there, the
  owned loop drains).
- `general(REASON)`: the first check that failed, in the recogniser's order (§4.3), one fixed string each.
- Nothing in a line is an internal index, label number or digest; it is stable across builds of the same
  source at the same setting, and the same on all three arches (§4.2: the verdict takes no arch argument).
- The CLI: `once build --vcode --report …` writes `OUTPUT.report` next to the output (as `--dump-core` writes
  `OUTPUT.core`). Without `--vcode` it is an error ("--report: the slot path has no schemas; use --vcode"); T5
  makes `--vcode` the default. `--report` changes no emitted byte (`codegen-freeze.sh` lists it with
  `--dump-core` as not enumerated).

T3c's policy file (expected lines with named exceptions, read by CI) is built on this format; T3b's tests
(§6) assert lines one by one.

## 3. The normaliser: recognition reads normal forms

### 3.1 What it is

`CoreOpt.Normalise` replaces `sev` (D625, D676) with one normaliser to symbolic values, over the program's
table, with its fuel threaded:

```agda
Fuelled X = ℕ → Maybe (ℕ × X)                       -- the steps left ↦ the steps left after, and the result
nf : ℕ → Defs Γ → Tm Γ E A B → SV → SV → Fuelled SV  -- recursion depth, table, term, env, input
normal ds t e x = map proj₂ (nf cap ds t e x cap)
data SV : Set where                                  -- (as built in S3: not indexed by Γ)
  sv-unit ; sv-pair ; sv-inl ; sv-inr ; sv-var ℕ ; sv-lit (Lit b) ; sv-op Sig SV   -- `sv-int` ↦ `sv-lit`
  sv-lamω  : Defs Γ → Tm Γ X A B → SV → SV           -- `llamω b` with its table, its environment
  sv-lamωᶜ : Defs Γ → LTm Γ (X ⊗t A) B → SV → SV     -- `llamωᶜ b₀` (D480: owned body)
  sv-lam1  : Defs Γ → LTm Γ (X ⊗t A) B → SV → SV     -- `llam b`
  sv-ct    : SV → SV                                 -- `lclo Idf p`: a label's tagged environment
```

(As built, S3.) A closure's symbolic value holds its own table and body, as the machine's closure
(`cω ds b γ`) does. `Mt`'s closure clauses are then indexed by the symbolic value itself, so no Σ-equality on
`(Γ , ds , b)` is needed, and a label's body, which lies over its own prefix of the table (`Look ds p ds′ b`),
needs no weakening. `sv-ct` names no label: the call (`lapp p`, `bapp p`) does.

- Everything `sev` follows, clause for clause (plumbing, `ldist`, `lcase`/`bcaseE` on a known tag, `lend`,
  `blift`, `bfst`/`bsnd`, `bcopy`, literals of any base, the compiler's own SigOps, D676).
- **Known closures, β:** `levω`/`lev` on a pair whose closure part is `sv-lam*`, and `bev` whose environment
  is one, run the closure's body on its environment and the argument (an owned body on the environment
  itself: D480's copy is the same symbolic value).
- **Definitions, β:** `lapp p` on `(sv-ct p env , a)` and `bapp p` on the lent `sv-ct`, run the body `ds`
  holds for `p` (`b1`/`bω`).
- **Case of a known constructor:** `lcase`, `bcaseE`, `ldist` on `sv-inl`/`sv-inr`, as `sev`. A case on a
  `sv-var` is stuck (`nothing`): a finite head is enumerated by the RECOGNISER (§4.2, D764 (3)), so the
  normaliser needs no case trees.
- Not followed (`nothing`): `liter`, `lcata`, `lIn`, `lOutμ`, `lunf`, `lout`, `lzero`, an effectful
  application (`eff` grade), an FFI or effect SigOp (D676).
- **Fuel, and what it bounds.** Every clause costs one step and the steps left are returned, so a call does
  at most `cap` steps in total (siblings share them). Agda's recursion is on a separate depth, also `cap`: a
  step count threaded through two sibling calls is not structurally smaller for the second. A β step leaves
  the term structure, so neither the term nor the table's order is the measure.
- **Grades are not tested.** A closure applied at any grade is followed; what keeps the run pure is that no
  effect SigOp, loop, or fold is followed inside it (`nf` is `nothing` there), so `Out`'s `ios ≡ []` and
  `r0` hold (`NormaliseSound.sound`).
- **Symbolic values are trees, the walks over them are fuelled too.** `dup` makes `sv-pair x x` (shared in
  the extracted Haskell, but a tree to every function over it). The recogniser's walks over a normal form
  (the read counts of §4.3) take the same kind of fuel and give `nothing` past it. So the compile-time work
  per fold is bounded by the caps, whatever the algebra.
- `cap = 4096` steps for `nf` and for each walk (the `and` algebra takes about 60 steps, est.; measured in S3
  and recorded). Over a cap the fold is `general(algebra not readable)`: never wrong, only slower code.
- **Calls per fold.** `foldVerdict` is called by `blockFun` (once per key), by the report (the same
  expression, §2.2; the extracted code may share or recompute it) and by `LentArm`'s gate (once per lent fold
  site). Within one verdict, `nf` runs once on nil and once per cons input (one for a word head, two for a
  `Unit + Unit` head). So about 3–4 bounded runs per fold: no behaviour beyond D764 is added.

### 3.2 Soundness

`CoreOpt.NormaliseSound` replaces `CoreOpt.SymbolicRun`, with today's statement kept and extended to
closures and labels:

```agda
nf-sound : nf n ds t se sx ≡ just (n′ , sy) → Mt σ se E e → Mt σ sx A x → Out σ ds t e x k sy
-- Out (as SymbolicRun.Out, every field kept): the core run of `t` over `ds` on (e , x) at `k` gives w with
--   Mt σ sy B w; ios ≡ [] (the world sees nothing); Plain (no reuse, cut or unanswered op);
--   r0 : rounds run ≡ 0 (it enters no loop, D704)
```

`SV`'s consumers (`Rewrite`'s recognisers, `Arm/ListSum/{ImageRun,ImageValue,AddInUniverse}`, `Core.Show`)
gain the table `ds` (`sumFold? ds F alg`). `Mt` gains a clause per closure form (§3.1: no Σ-equality).
The proof that a recognised op is in the universe (`AddInUniverse.nf-ops`) now follows closure and label
bodies: it needs that a block of the universe has its code inside it (`kin`, `Image.Universe.ProgramW.blocks-in`)
and a typed invariant on symbolic values (`OkV`). A β step is the run's
own application rule (the run applies the closure's `Lam` with its `ds`), so the proof is the induction on
the fuel that `SymbolicRun.sound` is on the term, with one clause per new case. For a term the normaliser
follows, the run is pure (`ios ≡ []`, `Plain`, `r0`): the event-free case of the bisimilarity `kt-sound`
states (`Lᶜ ρ t e x ≈ Lᶜ ρ t′ e x`), whose other side is `ret` of the normal form's value.

### 3.3 Recognition only, and the lent fold

The normal form is what recognisers READ, never what is emitted: `foldVerdict` returns a verdict, and the arm
it picks is emitted from the verdict's fields. The emitted code changes only where an arm fires (D764 (2)).
Emitting reduced forms elsewhere (a lent fold without its closure call) stays bench/audit A2 and G6.

The lent fold's algebra (`bsnd (cast … bev)`, §0) cannot be read at its key. D764 (2) said the normaliser
sees through it; this design instead rewrites the core, gated, at the one place the closure is visible, the
composite around the fold. That is the plan's option (a), gated on the verdict; it amends D764 (2) (§9,
point 10). `CoreOpt.LentArm`, in `Lifted`:

- at `lend (lcata F {at} (borrows p) alg) ∘l (ρl⁻ ∘l blift q)` (the association `foldRd` builds and `opt`'s
  bottom-up rebuild keeps: `_∘l_` is `infixr 9`, and the dump prints exactly this nesting) with
  `known? q ≡ just (X , k , p′)`, the CANDIDATE is the same fold with `alg′ = sub (k⊗ kid k) alg` (the
  algebra's lent call replaced by the known closure's body, `CoreOpt.Rewrite.sub`, proved) and the producer
  `blift p′` (the closure's environment in place of the closure). The step repeats on the candidate while
  `known?` succeeds on its producer: the lent algebra's closure (`case trueB andCons`) holds the two arm
  closures in its environment (§0), so two steps reach the arms. The repetition is bounded by the producer's
  size (each step replaces a closure by its environment);
- the rewrite fires only when `foldVerdict ds F (borrows p) alg″ ≡ forward-monoid m` for the final candidate,
  i.e. the very call `blockFun` makes on the candidate's key. Otherwise the term is left as it was (no
  codegen change);
- soundness, in `kt-sound`'s form: `lentArm-sound : Lᶜ ρ t e x ≈ Lᶜ ρ (lentArm t) e x`, from `sub`'s law and
  one new lemma: a substitution of the lent environment commutes with the lent fold (`bcata` lends the same
  environment to every layer, D520). If the `∘l` nesting ever differs (a later pass reassociating), the
  pattern misses and the fold stays general: slower, never wrong, and the report shows it.

`LentArm` is the third `CoreOpt` rewrite after `Lifted`'s closure substitution and `KnownTag`; it needs no
arch argument (§4.2). So the report and the codegen agree on lent folds by construction (one function, one
term), and the recogniser itself never follows an environment (D764's option (b) is not taken).

## 4. The monoid recogniser: patterns over normal forms

### 4.1 The class

```agda
record MonoidFold : Set where   -- the verdict's payload (monoid-target.md §1)
  field
    head  : HeadKind            -- word (Int, any one-word base) | finite (Unit + Unit)
    nilC  : Const               -- the nil layer's constant: a literal or a tag
    g     : Gen                 -- what the cons layer reads: the head, or a constant (count: lit 1)
    op    : OpForm              -- opIns e hFirst (a table entry e: an op every arch runs in registers)
                                -- | opCase z    (a case on the head: z the zero tag, the other tag the unit)
    zero  : Maybe Const         -- opCase z: just z; opIns: the entry's left zero (none for +)
data Verdict : Set where
  forward-monoid : MonoidFold → Verdict
  general        : Reason → Verdict
```

D689: one arm parametric in the op, not one function per op. `sumFold?` is removed; the sum is
`forward-monoid` with `opIns add`.

### 4.2 The patterns

Inputs to `nf` (variables: 0 the head, 1 the folded tail; the environment's opaque leaves are `sv-var 1000`,
as `envOf` has them today, so a nil that reads the environment is not a constant):

- nil: `sv-inl sv-unit`; cons: `sv-inr (sv-pair H (sv-var 1))` with `H = sv-var 0` for a word head, and for a
  finite head each constructor in turn, `H = sv-inl sv-unit` and `H = sv-inr sv-unit` (D764 (3): the
  recogniser checks each arm);
- environment: `envOf E` (the lent fold's `layer ⊗ E` likewise).

**Reads.** A read of the head or the tail is an occurrence of `sv-var 0`/`sv-var 1` in the normal form, or an
`ainput` path of an arith block's `MArithIR` that selects it from the block's operand: for `sv-op s x` with
`s` an arith block, the block's reads are counted through its IR (each `ainput π` counts the component of
`x` at `π`), not by scanning `x`. Today's `--vcode` blocks are one op over a pair (§0), so the two counts
agree; if a later pass fuses blocks (a literal or a nested op inside one `MArithIR`), the counts stay right.

Accepted shapes:

- **As built in S5 (D768):** `Gen` is `g-head | g-lit k`; `MonoidFold` is `mfold nilC gen op hFirst` (the table
  entry is not a field: `isOp` decides it from `op`); the head is any one-word base `Kb b`, read as the operand
  only when it is `Int` (`MonoidInversion.GenAt`). The finite head, the zero and their fields come with S6.
- **op form** (word head): the cons normal form is one table op applied to the head-side `G` and the tail.
  Read on the block's IR: `aadd a b` (the entry for `+`), where `{a , b}` is, in some order, a read of the tail
  and either a read of the head or a literal (`alit k`, or an `ainput` whose operand component is `sv-lit k`:
  `g = const k`). `hFirst` records the order (D685: the accumulator-first order is the opposite monoid).
- **The table** (`Recognise.Monoid.table`): an entry is the op's meaning as an arith IR shape (`+`: `aadd`
  over `Int`), its unit, its optional left zero, and its stdlib `IsMonoid` over the target's words (`+`:
  `+-0-isMonoid` mod 2^w). An entry is admitted only if EVERY arch runs it in registers: each arch's
  `MonoidArch` record (generalising `SumArch`) supplies `rx` for each entry, as a field, so adding an entry
  that one arch cannot run in registers does not check. This replaces revision 1's per-arch
  `RegOps.inline` test (§9, point 6): the verdict takes no arch argument, so `Lower` and `Lifted` keep their
  parameters and a report line is the same on every arch. Today the table has the one entry `+` (`Int`),
  which all three arches run in registers. An op that only some arches run in registers would bring the arch
  into the verdict (`Lower` and `Lifted` gaining `io`); not needed now.
- **case form** (finite head): the two arms' normal forms `r₀` (head `inl`) and `r₁` (head `inr`) are, in some
  order, the tail `sv-var 1` and the constant equal to THAT ARM'S OWN head. The constant arm's tag is the zero
  `z`, the other tag the unit: `z = inl` (false) is `and`, `z = inr` (true) is `or`. The carrier is the two
  tags, `x ∙ y = if x ≡ z then z else y`: stdlib `∧-isMonoid`/`∨-isMonoid`, `∧-zeroˡ`/`∨-zeroˡ`
  (`Data.Bool.Properties`) carried to tag words by `inl ↦ 0`, `inr ↦ 1` (the `vtag` lemma; no arch fact).
- **nil**: a literal or a tag (`nilC`); the answer is `lfold ε xs ∙ nilC` (`ForwardFold.reassoc`).

### 4.3 The order of the checks and the rejection reasons

1. `F` is `Kone ⊕f (K ⊗f Idf)` with `K` a one-word base `Kb b` or `Kone ⊕f Kone` — else `not a list of words`;
2. the result type is the head's type, or the cons reads no head (count) — else `result not the head's type`
   (decided once the cons layer reads as a normal form; an unreadable one is check 3's reason);
3. `nf` succeeds on nil and on each cons input, and the read counts finish within the cap — else
   `algebra not readable` (a generator it does not follow, or a cap);
4. nil is a literal or a tag — else `nil not a constant`;
5. the tail reads (§4.2), per form:
   - word head (one cons normal form): zero reads — `tail unused`; more than one — `tail used twice`;
   - finite head (two cons normal forms, one per constructor): at most one read in each, and exactly one
     arm with a read — else `tail used twice` (two reads in one arm) or `tail unused` (no arm reads it).
     The zero arm of `and`/`or` reads no tail and passes;
6. the shape is the op form or the case form — else `not an op of the head and the tail` (word head) or
   `case arm not the tail or its own head` (finite head);
7. the op is a table entry — else `op not a monoid: T OP`, the op named by its block's IR as the surface
   writes it (`Int -`, `Int *`, `Float +.`; the block's type and the operator of its IR root), or by its
   canonical name when it is not an arith block (`arith.add.float` for a `primV` op, an FFI op's name).

Revision 1's eighth check (`op not in registers`) is gone with the arch argument (§4.2). The reason strings
are fixed in `Recognise.Monoid.showReason`; the tests assert them.

### 4.4 What the arm proofs get from it

`MonoidInversion.verdict-inv : foldVerdict ds F w alg ≡ forward-monoid m → AlgIs m ds alg`, through
`nf-sound` at each input: on nil the algebra returns `nilC`; on cons `(h , acc)` it returns `op (g h) acc`
(op form; `acc op g h` with `hFirst = false`), or `if h ≡ z then z else acc` (case form). The loop proofs
are then over the stdlib `Monoid` the record names, never over the algebra term (D700: the block facts are
stated over the op as a variable, never by comparing two spellings of `monoidFoldFun`'s code).

## 5. The arm, and the early exit at a left zero

`VLower.monoidFoldFun j wE wC own m` replaces `sumFoldFun`. Its cons block is built from the op form:
`opIns e hFirst` ↦ `vld h cl consHead ⨾ vop s …` (with `g = const k`: the literal made once at the entry
(`genEntry`), in a name of its own, live through the loop and not a block parameter: no copy a round; a load only
where the allocator spills it); `opCase z` ↦ `vld h cl consHead ⨾ brt h …` on the tag (no new VIns, no emission change,
monoid-target §2). Four shapes, from `own × op form`:

| | op form (Int: sum, count) | case form (Bool: and, or) |
|---|---|---|
| owned (`kfold`) | today's sum loop, generic; `vfreec` at the end | the drain loop (monoid-target 2b): to the zero, then only walk to the last cell; `vfreec` |
| borrowed (`kbfold`) | the read-only loop: no frees, no `first` | exits at the zero (monoid-target 2a): no accumulator |

**Byte identity.** `list-sum` owned must emit the same `.s` as `sumFoldFun` today, on all three arches
(`cmp` of the `.s` from the old and the new compiler, not counts).

**The early exit (borrowed only; the user, 2026-12-09).** The class is a monoid with a left zero (stdlib
`Algebra.Definitions.LeftZero z _∙_`). The loop invariant at the cons block is D632's over `LSeg`: the list
is `pre ++ ys`, the cursor at `ys`, and the accumulator `lfold ε pre` (op form) or `All (_≈ ε) pre` (case
form: the prefix walked holds only units, so no accumulator register). The extra case, one lemma in
`VCode.Arm.Monoid.Zero`:

```agda
zero-exit : LeftZero z _∙_ → lfold ε pre ≈ z → rfold k (pre ++ rest) ≈ z
-- rfold k (pre ++ rest) ≈ lfold ε pre ∙ rfold k rest   (ForwardFold.lfold-rfold, reassoc)
--                        ≈ z ∙ rfold k rest ≈ z           (LeftZero)
```

(case form: `lfold ε pre ≈ ε` by `identityˡ`, so the head `z` gives `ε ∙ z ≈ z`). Owned folds keep the
plain loop past the zero: the rest must be freed anyway, and an O(1) free of the rest (one splice of the
remaining chain) was rejected by the user. `--report` prints the zero on both lines; the ownership field
says which loop it is.

The lent arm makes the lent fold a loop: constant stack, which removes D754's lent-fold aborts for every
recognised fold (`fold-long-list`). `fold-long-nat` is not a list and stays.

**Resource cases (T4e).** Each arm lands with its cases: `BoundedStack` (proved at every setting, D758) gets
the arm's frame as `sumFoldFun`'s; the owed `NoLeak`/`NoCopy` gain the arm's obligations next to the sum's.

## 6. The tests

New exit tests in `compiler/test/`, each with `-- Expected: exit N`, on the three arches, default and
`--vcode` (the answers must hold on every path; the report lines only on `--vcode`):

| test | folds | report lines asserted |
|---|---|---|
| `monoid-and.once` | `andL` owned and borrowed | `fold andL owned forward-monoid(and, zero=false)`, `fold andL borrowed forward-monoid(and, zero=false)` |
| `monoid-or.once` | `orL` likewise | `… forward-monoid(or, zero=true)` |
| `monoid-sum.once` | `sumL` owned and borrowed | `… forward-monoid(+)` |
| `monoid-count.once` | `countL` owned and borrowed | `… forward-monoid(+, g=const 1)` |
| `monoid-not-sub.once` | `cons = fst p - snd p` | `general(op not a monoid: Int -)` |
| `monoid-not-head-twice.once` | `cons = fst p + fst p` | `general(tail unused)` |
| `monoid-not-tail-twice.once` | `cons = fst p + (snd p + snd p)` | `general(tail used twice)` |
| `monoid-not-nil-captured.once` | nil returns a captured `k` | `general(nil not a constant)` |
| `monoid-not-float.once` | `Float` `+.` | `general(op not a monoid: Float +.)` |

The expected lines follow the probe's normal forms (§0): `fst p + fst p` is `+ <v0,v0>` (no tail read),
`fst p + (snd p + snd p)` is `+ <v0, + <v1,v1>>` (two tail reads), `-` and `+.` are blocks whose IR roots are
`asub` over `Int` and the float add over `Float`.

- **Answers.** Each Bool test folds four lists — empty, all true, one false first, one false last (and for
  `or` the duals: all false, one true first, one true last) — and returns the four answers as bits of the
  exit code (`a₀ + 2a₁ + 4a₂ + 8a₃`); `and`: empty true, all true true, the other two false. The Int tests
  return a small sum mod 256. Each negative test returns the general fold's right answer.
- **Borrowed means lent.** A borrowed fold is written where the bridge reads it in place, the probe's form
  `(andL xs, andL xs)` (D522 (c): the first component of a pair, `Rd`'s `rd-fold`), which gives a lent `lcata`
  at the default setting and at `--inline` (§0). The report's `borrowed` field is asserted, so a front-end
  change that copies instead (the bench rows' side finding) fails the test instead of passing silently.
  Before S6 lands its tests, the source of each borrowed test is re-dumped with the then-current compiler at
  both settings; a form that stops giving a lent fold is a finding recorded in D768, not a reason to drop the
  line.
- **How the report is asserted.** A test lists `--  report: <line>` directives (two blanks after `--`, so
  `once fmt` keeps a long one whole: a comment line indented past `-- ` is kept as written). A shared helper
  (`tests/check-report.sh`), called by `run-exit-tests.sh`, `run-exit-tests-x86_32.sh` and
  `run-exit-tests-riscv64.sh`, adds `--report` when the params hold `--vcode` and fails the test if a listed
  line is not in `OUTPUT.report` verbatim; a `?` path in a test's report fails it too (every fold placed).
  The runners' `--vcode` runs are at the default inlining (no `--inline`); a test that needs a line at
  `--inline` says so with `-- report-params: --inline`. The lines are arch-independent (§2.3), so one
  directive list serves three arches. Tests never read assembly.
- riscv64 `--vcode`: the known failure set (plan 0.111's false `external-sigop-contract`, 84/100 at D763)
  must not grow; a new test that falls in it is listed with that reason, its report lines still checked.

## 7. The staging

Every commit: the touched modules, then the top (`make agda MODULE=Once/Adequacy/VCodeCorrect.agda`, and the
per-arch roots `Once/Adequacy/VCodeCorrect/{X86-64,X86-32,RiscV64}.agda` when the arch layer changes), each
slot-wrapped, exit 0; the gates (with/public/layer/implementation/pragma); push. MAlonzo, `cabal build`, the
exit tests on three arches and the freeze tables at the end of the unit (and at any stage whose codegen
change must be seen to stay put). Certified and the merge gates at merge only.

| | commit | modules | codegen | expected cost |
|---|---|---|---|---|
| S1 | **Provenance.** `SourcePath`; `{at}` on checked `cata` and core `lcata` (the fold keys gain it in S2, where the report reads them; the run relation's fold rules and `RunMap`'s `m-id`/`b-id` quantify it, a child fold's run at any path); checker writes `unplaced` (3 sites); `Inline.Defs.inl` locates; bridge copies; every rebuild passes it; `Core.Show` prints `cata@path` | new `SourcePath`; `Surface/Syntax`, `TypeCheck/{Elaborate,ElaborateSound,SpecWitness,Link}`, `Surface/Elaborate`, `Metatheory/EffectSoundness/Fundamental`, `Denotation/{SourceDenote,RealizeS}`, `Adequacy/{MeaningBridgeS,FaithfulLemmas,SourceRefl,ResolveFaithful,CoherenceLaws*,Coherence*}`, `Inline/{Defs,Step,Pass,Bridged,Table,Sim}`, `Core/Syntax`, `Core/Show`, `Image/{Machine,Universe}`, `Bridge/Expr/{Translate,MeaningProof}`, `CoreOpt/*`, the rest of the 46 `lcata` files | none: freeze 0 diff (`.s` cmp) | `Core.Syntax` is the cone's root: everything rechecks; ~125 core and ~300 checked-tree edits, mechanical; each lemma type naming a fold binds `{at}` |
| S2 | **`--report` with today's choice.** `Verdict`/`Reason`; `foldVerdict` wrapping `sumFold?`; `blockFun` through `verdictOf` (`pick-arm`); `Compile.Report.foldLines` over `allK` (`line-of-key`); `ImageAndFile.univT` at `imageT`'s argument terms; `Driver.vcodeSrcs` shared by `srcsAtᵛ` and `reportAtᵛ`; CLI flag; `tests/check-report.sh`; `monoid-sum.once` (owned line) | new `Compile/Report`, `CoreOpt/Recognise/Verdict`; `VCode/Compile/Lower`, `Sim/Base/WhichCall`, `Sim/Owed/Function`, `Lowering/FindFunction`, `Apex/{Instance,OwedInstance}`, `Compile/{ImageAndFile,Driver}`, extraction root, `compiler/app/Main.hs`, tests | none: freeze 0 diff | small; the `sumFold?` consumers re-spelled once |
| S3 | **The normaliser.** `CoreOpt.Normalise` (`sev` removed; fuel threaded), `CoreOpt.NormaliseSound` (replaces `SymbolicRun`, `Out` kept whole); `sumFold?` over `nf` | new `CoreOpt/{Normalise,NormaliseSound}`; `CoreOpt/{Rewrite,IsAdd}`, `Image/Refers`, `Arm/ListSum/{ImageRun,ImageValue}` (`SV Γ`) | possible: a sum whose nil or algebra calls a definition is now recognised (every probe nil above is a label call): recorded from the freeze diff, approved at merge | `NormaliseSound` ~500–700 lines (the closure `Mt` clauses with their Σ-equalities); split by former group only if over 60 s |
| S4 | **ListSum's proofs generic in the op.** `Arm/ListSum/*` → `Arm/Monoid/{Loop,Blocks,Segment,Step,Trace,Answer,…}` over the table entry; `SumArch` → `MonoidArch` (an `rx` per entry); the sum still the only instance; `Sim/Step/FoldCall`, `WhichCall` over the generic arm | `VCode/Arm/*`, `Sim/Step/FoldCall`, `Sim/Base/WhichCall`, per-arch instances | none (asm cmp) | the largest proof move (~3000 lines migrated); D632's invariant, op a variable |
| S5 | **The monoid recogniser, op form.** `Recognise.Monoid` (`monoidFold?`, the order of §4.3, the reads of §4.2, `showReason`), `MonoidInversion`; sum and count as `opIns +`, owned folds only; the arm switch in `Lower` to `monoidFoldFun`, now covered by S4's generic proofs | new `CoreOpt/Recognise/{Monoid,MonoidInversion}`, `Arm/Monoid/{Op,Function}`; `Lower` | `list-count` owned changes (+91 → about 0 per element over the drop, est.); `list-sum` byte-identical | `Arm/Monoid/Function` from `ListSum/Function` |
| S6a | **Case form, owned.** `opCase z`, the drain loop, its proof; `monoid-and`/`monoid-or` owned lines; negatives | `Arm/Monoid/{CaseForm,Drain}` | Bool owned rows (+330 → about 0, est.) | one invariant (`All (_≈ ε) pre`) plus the drain segment |
| S6b | **Lent arms and the early exit.** `CoreOpt.LentArm` + laws (repeated substitution, the final candidate gated); `blockFun`'s `kbfold` case; read-only op loop; case form with exit; `Arm/Monoid/Zero`; resource cases; borrowed lines (sources re-dumped first, §6) | new `CoreOpt/{LentArm,LentArmLaws}`, `Arm/Monoid/{Zero,Lent*}`; `CoreOpt/Lifted`, `Lower`, `Resources` cases | borrowed monoid folds become loops (622 → about 5 per element, est.); the closure build around them goes | the new simulation is the lent fold's loop over the borrowed `LSeg` (no frees), the only new kind of arm proof |
| S7 | **Records.** D768 completed with measurements (bench/cata rows vs hand, the freeze tables), plan 0.159 T3b closed, module headers | docs | — | — |

No stage emits an arm its proofs do not cover: S4 makes the arm proofs generic before S5 switches `count`
to the arm, and S6a/S6b each land a form's code with its proof (§9, point 7).

x86_32 and riscv64 come with each stage: the op is `vop` of an add every arch already runs in registers, and
the case form is `brt` on a tag, so no arch gains an instruction; each arch's `rx` for add exists.

## 8. Not done here, and risks

- T3c's other kinds (arith sites, calls, allocations, layouts, linearity) and its policy file: the format
  and `SrcPath` are ready for them; each adds the `{at}` field to its formers when it lands.
- Further monoid ops (`*` with zero 0, bitwise and/or/xor, min/max): one table entry, one stdlib
  `IsMonoid`, one `rx` per arch each; and the op-form early exit (`brt` on `acc == z`), with no test now.
- Risk, S1: proofs that relate two checked trees (`Adequacy.CoherenceHet`, `CoherenceS`) name `cata w a`
  on both sides; each generalises over two labels. If a coherence proof needs the two `cata` nodes EQUAL,
  the checker's `unplaced` on both sides gives it (`refl`).
- Risk, S6b: the lent loop's simulation is new (the sum arm is owned). It follows D632's shape without frees.
  `LentArm`'s pattern depends on the `∘l` nesting (§3.3); a miss is a slower fold, shown by the report.
- No principled blocker was met: nothing here changes the Spec (no `Once.Spec` module imports
  `Surface.Syntax` or `LinCore.Core.Syntax`), and every codegen change is where an arm fires, approved at
  merge through the freeze (plan 0.164 D5).

## 9. Revision 2: the review of revision 1, point by point

Each point was checked in the code at eff1d8814; "probe" is a `--dump-core` of a small program (§0).

1. **Arith fusion.** Checked by probe: on `--vcode` each surface arith op is its own block over a pair and a
   literal is an `lconst` operand (`1 + snd p` is `+ <1,v1>`; `fst p + fst p` is `+ <v0,v0>`;
   `fst p + (snd p + snd p)` is `+ <v0, + <v1,v1>>`). The fusing `lit-at` is the slot path's IR recogniser.
   So revision 1's expected lines were right, but the design should not depend on the absence of fusion:
   reads are now counted, and the op classified, through the block's `MArithIR` (§4.2), which gives the
   same answers today and stays right if blocks fuse.
2. **`and`/`or` rejected by step 5.** Confirmed: the zero arm reads no tail. Step 5 is now per form (§4.3).
3. **Float's reason.** On `--vcode`, Float `+.` (`+` is not defined at Float) is a float arith block (probe),
   so it is named by its IR as `Float +.`; a `primV` op (`arith.add.float`'s table entry) is named by its
   canonical name. Test and §4.3 restated.
4. **The cap.** Confirmed: with fuel not returned, `n` bounded β depth and siblings each had all of it. Fuel is
   now threaded and charged per step, and the walks over symbolic values are fuelled too (§3.1); the calls per
   fold are stated.
5. **`--report` as a second traversal.** Confirmed (`tmGot (llamω b γ)` collects the body twice). The report
   now maps the image's own `allK U` (keys carry `at`), uses `blockFun`'s own `verdictOf`, and shares the
   universe with `imageT` and the sources with `srcsAtᵛ` (§2.2).
6. **`RegOps` where the verdict is computed.** Confirmed: `Lower` has `(fmt)(bw)`, `Lifted` has `fmt`. The
   arch test is dropped from the verdict; the table admits only ops every arch's `MonoidArch` runs in
   registers (§4.2), so no parameter is added and the lines are arch-independent.
7. **Staging.** Confirmed. The generic arm proofs (S4) now come before the recogniser's switch (S5).
8. **Borrowed lines reachable.** Checked by probe: `(andL xs, andL xs)` gives a lent fold at the default
   setting and at `--inline`; the bench rows' form gives none (owned folds over a copy). The tests use the
   pair form, the runners' `--vcode` setting is pinned (§6), and S6b re-dumps the sources before it lands.
   The probe also showed the lent algebra's closure holds the arm closures: `LentArm` repeats its step (§3.3).
9. **The path is over the checked, inlined tree** (amends D764 (1)); the `Former` list is now the checked
   tree's (no `morph`; `let` is `let'`; `liftMorphism`, `morphApp` added) (§1.1).
10. **`LentArm` is the plan's option (a), gated** (amends D764 (2)); its pattern's association is the one the
    dump shows (§3.3).
11. **S1's size.** Restated with the counts and the omitted modules; the checker builds `cata` at three sites
    (§1.2, §1.3, §7).
12. **S3's consumers.** `SV Γ` retypes every consumer; closure `Mt` needs a Σ-equality on `(Γ, ds, b)`; `Out`
    is kept whole (`σ`, the run's `n`, `r0`) (§3.2).
- Nits: `foldPick` renamed `foldVerdict`; `pick-arm` is by substitution; `and`/`or` names are said to be
  printed for any `Unit + Unit`; `envOf`'s opaque leaf is `sv-var 1000`.
