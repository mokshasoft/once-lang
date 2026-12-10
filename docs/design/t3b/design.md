# T3b — the forward monoid arm, its recogniser, and `--report` (plan 0.159 T3b, T3c; D764, D768)

Design written before any code (keep-going, 2026-12-10), checked against eff1d8814 (read-only: no Agda, no
build; one `--dump-core` of `bench/cata/bool-and.once`, borrowed, with the dev compiler). It settles the
seven questions T3b leaves open after D764, each by GOAL.md, the Spec (untouched), and the recorded entries
D625, D676, D685, D689, D522 (c), D763, D764 and its amendment. Its decisions are recorded as D768.

Sources read: plan 0.159 T3b/T3c, `bench/cata/hand/monoid-target.md` and `{bool-and,bool-or,list-count}.s`,
`CoreOpt.Rewrite` (`sev`, `sumFold?`), `CoreOpt.SymbolicRun`, `CoreOpt.KnownTag{,Laws}` (`kt-sound`),
`VCode.Compile.Lower` (`sumFoldFun`, `blockFun`), `VCode.Arm.Monoid.ForwardFold`, `VCode.Arm.ListSum.*` (D632's
shape), `Bridge.Expr.Translate` (`Lq (cata …)`, `foldRd`, `FC`/`FDC`), `Surface.Syntax` (the checked tree),
`Spec.Surface.Syntax` (the surface tree), `TypeCheck.Elaborate` (where `cata` is built), `Inline.Defs`
(`inl`, `pass`), `Image.Machine` (`kfold`, `kbfold`), `Image.Universe` (keys are not deduplicated),
`Compile.Driver`, `Compile.ImageAndFile` (`imageT`), `Arith.SigOp.Block` (content digest).

## 0. What is there today

- A fold's block is chosen per KEY: `blockFun j (kfold ds F alg) = sumFoldOr … (sumFold? F alg)`; every other
  key, `kbfold` (the lent fold) included, takes the generic `lowBlock`.
- `sumFold?` reads the algebra by `sev`, a symbolic run that follows plumbing, tags and the compiler's own
  SigOps (D676), and nothing else: no label call, no closure.
- The owned fold's algebra reaches `sev` already substituted: the bridge builds
  `llamω (lcata F owns (cast bev)) ∘l Lq alg`, and `CoreOpt.Lifted` replaces `bev` by the known closure's body
  (D625 (1)). What it then sees for `bench/cata/bool-and.once` (dump, after CoreOpt):

  ```
  cata (+ 1 (* (+ 1 1) Id)) →(+ 1 1)
       (case (bfst (blift (app L1 …)))        -- nil:  trueB, a label call
             (bsnd (blift (app L4 …))))       -- cons: andCons, a label call
  L4 = … case (evω (lamωᶜ … (app L0 …)) …)    -- andCons: `case falseB (\_ -> snd p) (fst p)`
  ```

  Both arms are label calls, and `andCons` applies a closure built in place: `sev` stops at the first `app`.
- The lent fold (`foldRd`, D522 (c)) is
  `lul ∘l (drop ⊗l lid) ∘l lend (lcata F (borrows refl) (bsnd (cast … bev))) ∘l ρl⁻ ∘l blift (… Lq alg)`:
  the algebra is a call of a closure that sits in the fold's environment, so the key `kbfold ds F alg` holds
  only `bsnd bev`. Nothing at the block can read it.
- Keys are collected per occurrence (`Image.Universe`: types are deduplicated, keys are not), so one `lcata`
  node is one key and one block. Nothing compares core terms for equality.

## 1. Provenance: one source path, as a field on each reported former

### 1.1 The decision

A **source path** is the definition's name plus the path from that definition's root to the node, over the
CHECKED source tree (`Once.Surface.Syntax.Expr`, the tree the type checker returns and every later pass
starts from). It lives in a new leaf module `Once.Surface.SourcePath`:

```agda
data Former : Set where      -- the checked tree's formers that have children
  app effApp lam let pair fst snd inl inr case absurd num comp copair fork curry morph cata ana loop : Former
record Step : Set where constructor step ; field former : Former ; child : ℕ
record SrcPath : Set where constructor at ; field def : CanonicalName ; rsteps : List Step  -- steps reversed
unplaced : SrcPath           -- the checker's and the slot path's: no path known
```

The path is carried as a FIELD of each former `--report` names, the same field on the checked tree and on
the core: `{at : SrcPath}`, implicit. In this unit that is one former on each side:

- `Surface.Syntax.cata` gains `{at : SrcPath}`;
- `Core.Syntax.lcata` gains `{at : SrcPath}` (`lcata : ∀ F {at : SrcPath} {A E E′ I} (w : Hold …) → …`).

Later report kinds (T3c) add the same field, with the same rules, to their formers: arith/sigop sites
(`num`, `sigOp` ↦ `lop`), calls (`app` of a label ↦ `lapp`/`bapp`/`levω`), allocations (`In` ↦ `lIn`),
copies (`dup`/`bcopy`). No second "where" mechanism is made; what is shared is the type, who writes it, and
the rule that every pass keeps it.

### 1.2 Who writes it, who keeps it

- **The checker writes `unplaced`** at its two `cata` constructions (`TypeCheck.Elaborate.given-cata-dec`,
  `givenCata-alg`). The checker and its proofs are not threaded with a path.
- **The inlining walk writes the path.** `Inline.Defs.inl` already visits every node of every definition on
  `--vcode` (the pass runs at every decider, D753: a definition not chosen is still walked). It gains the
  current path: `inl bs p e`; `inlCs bs c` starts it at `at (csName c) []`; each recursive call extends it by
  the child's `step`; at `cata` it sets `at = p`. `coerce` and `closed` add no step (the checker and the
  inliner insert them; the surface has no such node), so the path reads as the surface's.
- **Copies keep the origin's label.** A spliced body (`closure f ↦ closed e_f`) is not walked again: `e_f` was
  located when `f` was walked, so every copy says `f/…`. `CoreOpt`'s substitutions (`sub`, `known?`), `ownω`,
  `KnownTag`'s case-of-case and every other pass copy subterms verbatim; where a pass REBUILDS an `lcata`
  (`opt (lcata F w alg) = lcata F w (opt alg)` and its kin) it binds and passes `at`. A pass that synthesises
  a fold that has no source (none today; `Bridge.IR`'s slot bridge) writes `unplaced`.
- **The bridge copies it.** `Lq (cata {at = a} …) = llamω (lcata … {at = a} …) ∘l Lq alg`; `FC`'s `fc` binds
  `a` and `foldRd` copies it to the lent `lcata`.
- **No proof reads it.** Meanings, images, keys and lowerings match `lcata F w alg` with the field omitted;
  `kfold ds F alg`, `kbfold ds F p alg` do not hold it. The emitted code cannot depend on it.

### 1.3 Why a field, not a located node

D764 left the choice open ("both touch about the same files"). They do not, on reading the code:

- A located node `lsrc : SrcPath → Tm → Tm` (and its twin in the checked tree) is a new former: every
  exhaustive function and proof over `Tm` gains a clause (`kt-sound` alone has 40; `Events.Semantics`,
  `Image.Universe.tmGot`, `Lower`, `OpsKept`, `Linearity`, `Bridge.Expr.MeaningProof`, … about 50 modules
  on the Certified cone).
- Worse, it hides structure from the existing rewrites: `CoreOpt` matches `llamω t γ ∘l q`, `known?`,
  `KnownTag.compV` heads, `FDC`'s `closed e`. A wrapper between a fold and those patterns makes each rewrite
  silently miss (slower code, no proof fails). Every pattern would have to look through it.
- The field is omitted in every PATTERN (implicit), so it costs only the sites that BUILD the former or name
  it in a TYPE: about 100 sites in about 40 files (grep at eff1d8814), each a mechanical `{at = a}`.
- Neither has a runtime cost; only the field keeps every rewrite as it is.

### 1.4 Place and content stay apart

The source path names WHERE a node came from; it is a report key and nothing else. WHAT a block computes keeps
its content name: an arith block stays `arith.block.<digest>` (`Arith.SigOp.Block.block-digest`, identical
expressions share one block), and a fold's block symbol is plan 0.163's structured `Sym`. Two `+` sites share
one block and keep two paths. Source positions (line:column) join `SrcPath` as a field when the parser keeps
them (plan 0.159 T3c); the key stays the path.

### 1.5 Printing

`def` printed as its canonical name (`andL`; a qualified one dot-joined), then `/former.child` per step, e.g.
`andL` (the fold is the definition's root), `sumBoth/app.0`, `main/let.1/pair.0`. `unplaced` prints `?`.

## 2. `--report`: one line per fold, from the function the codegen decides with

### 2.1 The decision function

`foldPick : RegOps → Defs Γ → (F : LF) → Hold F E E′ I → Tm Γ (algE w) (LF∙ (algF w) A) A → Verdict`
(new, `CoreOpt.Recognise.Monoid`, §4) is THE choice: `blockFun` calls it for `kfold ds F alg` (owned) and
`kbfold ds F p alg` (lent), and the report calls it for each `lcata` of the same core.

```agda
blockFun j (kfold ds F alg)    ev = armOr ds j F owns    alg ev (foldPick io ds F owns alg)
blockFun j (kbfold ds F p alg) ev = armOr ds j F (borrows p) alg ev (foldPick io ds F (borrows p) alg)
```

`armOr … (forward-monoid m) = monoidFoldFun j wE wC own m`, `armOr … (general r) = lowBlock j κ ev`. A lemma
ties a report line to the code, by `refl`: `pick-arm : foldPick io ds F w alg ≡ forward-monoid m →
blockFun j κ ev ≡ monoidFoldFun j … m` (the plan's "the report says `forward-monoid` ⇒ the function emitted
is the arm's").

### 2.2 The report's input is the image's input

`Compile.Report.reportᵛ` takes the sources the `--vcode` file is built from (`inlineDefs all srcs`, the
driver's `srcsAtᵛ`), the same `Bridge.Program.Build.exprTable`, and the same `CoreOpt.Lifted.optDefs`/`opt`
that `Compile.ImageAndFile.imageT` hands to `imageV`. A `refl` lemma `report-core` states that `imageT io k et
pm ≡ imageV io k (coreDefs et) (coreMain et pm)` for the two functions the report reads, so a later change to
`imageT` that the report does not follow fails to check. It walks every definition and main, into closure
bodies and algebras, and for each `lcata {at} F w alg` emits `(at, own w, foldPick io ds F w alg)`. Each
`lcata` is one key (§0), so each line is one decided block.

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
- `forward-monoid(OP[, g=const K][, nil=C][, zero=Z])`: `OP` the monoid's name (`+`, `and`, `or`); `g` only when
  the cons layer reads a constant instead of the head (count); `nil` only when the nil constant is not the
  unit; `zero` when the monoid has a left zero (the borrowed loop exits there, the owned loop drains).
- `general(REASON)`: the first check that failed, in the recogniser's order (§4.3), one fixed string each.
- Nothing in a line is an internal index, label number or digest; it is stable across builds of the same
  source at the same setting.
- The CLI: `once build --vcode --report …` writes `OUTPUT.report` next to the output (as `--dump-core` writes
  `OUTPUT.core`). Without `--vcode` it is an error ("--report: the slot path has no schemas; use --vcode"); T5
  makes `--vcode` the default. `--report` changes no emitted byte (`codegen-freeze.sh` lists it with
  `--dump-core` as not enumerated).

T3c's policy file (expected lines with named exceptions, read by CI) is built on this format; T3b's tests
(§6) assert lines one by one.

## 3. The normaliser: recognition reads normal forms

### 3.1 What it is

`CoreOpt.Normalise` replaces `sev` (D625, D676) with one normaliser to symbolic values, over the program's
table:

```agda
nf : ℕ → Defs Γ → Tm Γ E A B → SV Γ → SV Γ → Maybe (SV Γ)      -- cap, table, term, env, input
data SV (Γ : Cx) : Set where
  sv-unit ; sv-pair ; sv-inl ; sv-inr ; sv-var ℕ ; sv-lit (Lit b) ; sv-op Sig SV       -- as today (`sv-int` ↦ `sv-lit`)
  sv-lamω  : Tm Γ X A B → SV Γ → SV Γ           -- `llamω b`, its lent environment
  sv-lamωᶜ : LTm Γ (X ⊗t A) B → SV Γ → SV Γ     -- `llamωᶜ b₀` (D480: owned body)
  sv-lam1  : LTm Γ (X ⊗t A) B → SV Γ → SV Γ     -- `llam b`
  sv-ct    : Γ ∋[ l ] σ → SV Γ → SV Γ           -- `lclo Idf p`: a label's tagged environment
```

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
- **Termination.** Structural on the term, except each β step, which costs one unit of the cap `n` (the
  first argument; Agda's lexicographic order on `(n , term)`). D764 recorded "terminates without fuel, a
  definition refers only to earlier ones; a size cap still kept": in the core every body is typed at the same
  `Γ`, so the definition order is not visible to Agda, and closures are values; the cap is therefore both the
  size cap D764 asked for and the measure. `cap = 256` β steps (the `and` algebra takes about 6, est.); over it the fold
  is `general(algebra not readable)`, never wrong, only slower. No behaviour beyond D764 is added.

### 3.2 Soundness

`CoreOpt.NormaliseSound` replaces `CoreOpt.SymbolicRun`, with the same statement extended to closures and
labels:

```agda
nf-sound : nf n ds t se sx ≡ just sy → Mt σ se E e → Mt σ sx A x → Out ds t e x sy
-- Out: the core run of `t` over the table `ds` on (e , x) gives w with Mt σ sy B w,
--      ios ≡ [] (the world sees nothing) and Plain (no reuse, cut or unanswered op)
```

`Mt` gains a clause per closure form: `Mt σ (sv-lamω b se) (Fn many g A B) v` holds when `v` is the run's
closure value `cω ds b γ` over an environment value `Mt σ se`, likewise `cωᶜ`, `c1`, and `sv-ct` for a tagged
environment of label `p`. A β step is the run's own application rule (the run applies the closure's `Lam`
with the same `ds`), so the proof is the induction over `(n , t)` that `SymbolicRun.sound` is, with one clause
per new case. For a term the normaliser follows, the run is pure (`ios ≡ []`, `Plain`): this is the
bisimilarity `kt-sound` states (`Lᶜ ρ t e x ≈ Lᶜ ρ t′ e x`) specialised to a term with no events, whose
other side is `ret` of the normal form's value. Consumers (`VCode.Arm.ListSum.ImageRun`'s `sumFold-inv`,
`ImageValue`) move from `sound` to `nf-sound` unchanged in shape.

### 3.3 Recognition only, and the lent fold

The normal form is what recognisers READ, never what is emitted: `foldPick` returns a verdict, and the arm
it picks is emitted from the verdict's fields. The emitted code changes only where an arm fires (D764 (2)).
Emitting reduced forms elsewhere (a lent fold without its closure call) stays bench/audit A2 and G6.

The lent fold's algebra (`bsnd (cast … bev)`, §0) is seen through at the one place its closure is visible,
the composite around the fold, by a CoreOpt rule gated on the verdict (`CoreOpt.LentArm`, in `Lifted`):

- at `lend (lcata F {at} (borrows p) alg) ∘l ρl⁻ ∘l blift q` with `known? q ≡ just (X , k , p′)`, the
  CANDIDATE is the same fold with `alg′ = sub (k⊗ kid k) alg` (the algebra's lent call replaced by the known
  closure's body, `CoreOpt.Rewrite.sub`, proved) and the producer `blift p′` (the closure's environment in
  place of the closure);
- the rule fires only when `foldPick io ds F (borrows p) alg′ ≡ forward-monoid m`, i.e. the very call
  `blockFun` will make on the candidate's key. Otherwise the term is left as it was (no codegen change);
- soundness, in `kt-sound`'s form: `lentArm-sound : Lᶜ ρ t e x ≈ Lᶜ ρ (lentArm t) e x`, from `sub`'s law and
  one new lemma: a substitution of the lent environment commutes with the lent fold (`bcata` lends the same
  environment to every layer, D520).

So the report and the codegen agree on lent folds by construction (one function, one term), and the
recogniser itself never follows an environment (D764's option (b) is not taken).

## 4. The monoid recogniser: patterns over normal forms

### 4.1 The class

```agda
record MonoidFold : Set where   -- the verdict's payload (monoid-target.md §1)
  field
    head  : HeadKind            -- word (Int, any one-word base) | finite (Unit + Unit)
    nilC  : Const               -- the nil layer's constant: a literal or a tag
    g     : Gen                 -- what the cons layer reads: the head, or a constant (count: lit 1)
    op    : OpForm              -- opIns s hFirst  (a SigOp the arch runs in registers)
                                -- | opCase z      (a case on the head: z the zero tag, the other tag the unit)
    zero  : Maybe Const         -- opCase z: just z; opIns: the op's table entry (none for +)
data Verdict : Set where
  forward-monoid : MonoidFold → Verdict
  general        : Reason → Verdict
```

D689: one arm parametric in the op, not one function per op. `sumFold?` is removed; the sum is
`forward-monoid` with `opIns add`.

### 4.2 The patterns

Inputs to `nf` (variables: 0 the head, 1 the folded tail, 2 the fold's environment):

- nil: `sv-inl sv-unit`; cons: `sv-inr (sv-pair H (sv-var 1))` with `H = sv-var 0` for a word head, and for a
  finite head each constructor in turn, `H = sv-inl sv-unit` and `H = sv-inr sv-unit` (Bool = `Unit + Unit`,
  D764 (3): the recogniser checks each arm);
- environment: `envOf E` with its opaque leaves `sv-var 2` (the lent fold's `layer ⊗ E` likewise), so a nil that
  reads the environment is not a constant.

Accepted shapes:

- **op form** (word head): cons normal form `sv-op s (sv-pair a b)` with `{a , b} = {G , sv-var 1}`, `G` the
  head `sv-var 0` or a literal (`g = const`); `hFirst` records the order (D685: the accumulator-first order is
  the opposite monoid). `s` must be a MONOID OP: `monoidOp s` (its meaning, arch-independent: today the
  integer add block, `isAdd`, unit `0`, no zero; the table grows one entry per op, each with its stdlib
  `IsMonoid` over the target's words and optional `LeftZero`) AND supplied by the arch:
  `RegOps.inline io (Sig.info s) ≡ true` (the arch runs it in registers, D626/D739; its register proof is
  the arch record's `rx`, `SumArch` generalised to `MonoidArch.rx` per table entry).
- **case form** (finite head): the two arms' normal forms `r₀` (head `inl`) and `r₁` (head `inr`) are, in some
  order, the tail `sv-var 1` and the constant equal to THAT ARM'S OWN head. The constant arm's tag is the zero
  `z`, the other tag the unit: `z = inl` (false) is `and`, `z = inr` (true) is `or`. The carrier is the two
  tags, `x ∙ y = if x ≡ z then z else y`: stdlib `∧-isMonoid`/`∨-isMonoid`, `∧-zeroˡ`/`∨-zeroˡ`
  (`Data.Bool.Properties`) carried to tag words by `inl ↦ 0`, `inr ↦ 1` (the `vtag` lemma; no arch fact).
- **nil**: a literal or a tag (`nilC`); the answer is `lfold ε xs ∙ nilC` (`ForwardFold.reassoc`).

### 4.3 The order of the checks and the rejection reasons

1. `F` is `Kone ⊕f (K ⊗f Idf)` with `K` a one-word base `Kb b` or `Kone ⊕f Kone` — else `not a list of words`;
2. the result type is the head's type, or the cons reads no head (count) — else `result not the head's type`;
3. `nf` succeeds on nil and on each cons input — else `algebra not readable` (a generator it does not follow,
   or the cap);
4. nil is a literal or a tag — else `nil not a constant`;
5. the tail `sv-var 1` occurs in the cons normal form (each, for a finite head): zero times — `tail unused`;
   more than once — `tail used twice`;
6. the shape is the op form or the case form — else `not an op of the head and the tail` (word head) or
   `case arm not the tail or its own head` (finite head);
7. the op is a monoid op — else `op not a monoid: T OP` (the op named by its meaning when it is an arith
   block: `Int -`, `Float +`; by its canonical name otherwise);
8. the arch runs it in registers — else `op not in registers: T OP`.

The reason strings are fixed in `Recognise.Monoid.showReason`; the tests assert them.

### 4.4 What the arm proofs get from it

`MonoidInversion.foldPick-inv : foldPick io ds F w alg ≡ forward-monoid m → AlgIs m ds alg`, through
`nf-sound` at each input: on nil the algebra returns `nilC`; on cons `(h , acc)` it returns `op (g h) acc`
(op form; `acc op g h` with `hFirst = false`), or `if h ≡ z then z else acc` (case form). The loop proofs
are then over the stdlib `Monoid` the record names, never over the algebra term (D700: the block facts are
stated over the op as a variable, never by comparing two spellings of `monoidFoldFun`'s code).

## 5. The arm, and the early exit at a left zero

`VLower.monoidFoldFun j wE wC own m` replaces `sumFoldFun`. Its cons block is built from the op form:
`opIns s hFirst` ↦ `vld h cl consHead ⨾ vop s …` (with `g = const k`: the literal hoisted to the entry,
no load); `opCase z` ↦ `vld h cl consHead ⨾ brt h …` on the tag (no new VIns, no emission change,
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
| `monoid-not-float.once` | `Float` `+` | `general(op not a monoid: Float +)` |

- **Answers.** Each Bool test folds four lists — empty, all true, one false first, one false last (and for
  `or` the duals: all false, one true first, one true last) — and returns the four answers as bits of the
  exit code (`a₀ + 2a₁ + 4a₂ + 8a₃`); `and`: empty true, all true true, the other two false. The Int tests
  return a small sum mod 256. Each negative test returns the general fold's right answer.
- **Borrowed means lent.** A borrowed fold is written where the bridge reads it in place (D522 (c): the first
  component of a pair, `(andL xs, andL xs)`), and the report's `borrowed` field is asserted, so a front-end
  change that copies instead (the bench rows' side finding) fails the test instead of passing silently.
- **How the report is asserted.** A test lists `-- report: <line>` directives. A shared helper
  (`tests/check-report.sh`), called by `run-exit-tests.sh`, `run-exit-tests-x86_32.sh` and
  `run-exit-tests-riscv64.sh`, adds `--report` when the params hold `--vcode` and fails the test if a listed
  line is not in `OUTPUT.report` verbatim; a `?` path in a test's report fails it too (every fold placed).
  The lines are arch-independent, so one directive list serves three arches. Tests never read assembly.
- riscv64 `--vcode`: the known failure set (plan 0.111's false `external-sigop-contract`, 84/100 at D763)
  must not grow; a new test that falls in it is listed with that reason, its report lines still checked.

## 7. The staging

Every commit: the topmost changed module by `make agda MODULE=…` (slot-wrapped, exit 0), MAlonzo
regenerated and `cabal build` (slot-wrapped), the exit tests on all three arches (default and `--vcode`),
the freeze gate (`codegen-freeze.sh --gate`) with its diff recorded, push. Certified and the merge gates at
merge only.

| | commit | modules | codegen | expected cost |
|---|---|---|---|---|
| S1 | **Provenance.** `Surface.SourcePath`; `{at}` on checked `cata` and core `lcata`; checker writes `unplaced`; `Inline.Defs.inl` locates; bridge copies; every rebuild passes it; `Core.Show` prints `cata@path` | new `Surface/SourcePath`; `Surface/Syntax`, `TypeCheck/Elaborate`, `Inline/{Defs,Step,Pass,Bridged,Table,Sim}`, `Core/Syntax`, `Core/Show`, `Bridge/Expr/Translate`, `CoreOpt/*`, `Adequacy/Coherence*`, ~40 files with `lcata`/`cata` in a type | none: freeze 0 diff (`.s` cmp) | `Core.Syntax` is the cone's root: everything rechecks (Certified ~300 s at 5500M, run at merge; per commit the per-arch roots and `Adequacy/VCodeCorrect`); ~100 mechanical edits |
| S2 | **`--report` with today's choice.** `Verdict`/`Reason`; `foldPick` wrapping `sumFold?`; `blockFun` through it (`pick-arm`); `Compile.Report` (`report-core`); `Driver.reportᵛ`; CLI flag; `tests/check-report.sh`; `monoid-sum.once` (owned line) | new `Compile/Report`, `CoreOpt/Recognise/Verdict`; `VCode/Compile/Lower`, `Sim/Base/WhichCall`, `Sim/Owed/Function`, `Lowering/FindFunction`, `Apex/{Instance,OwedInstance}`, `Compile/Driver`, extraction root, `compiler/app/Main.hs`, tests | none: freeze 0 diff | small; the `sumFold?` consumers re-spelled once |
| S3 | **The normaliser.** `CoreOpt.Normalise` (`sev` removed), `CoreOpt.NormaliseSound` (replaces `SymbolicRun`); `sumFold?` over `nf` | new `CoreOpt/{Normalise,NormaliseSound}`; `CoreOpt/Rewrite`, `Arm/ListSum/{ImageRun,ImageValue}` | possible: a sum whose algebra calls a definition is now recognised (recorded from the freeze diff, approved at merge) | `NormaliseSound` ~400–600 lines; split by former group only if over 60 s |
| S4 | **The monoid recogniser, op form.** `Recognise.Monoid` (`monoidFold?`, the order of §4.3, `showReason`), `MonoidInversion`; sum and count as `opIns add`, owned folds only (the lent arm is S6) | new `CoreOpt/Recognise/{Monoid,MonoidInversion}`, `Arm/Monoid/{Op,Function}`; `Lower` | `list-count` owned changes (+91 → about 0 per element over the drop, est.); `list-sum` byte-identical | `Arm/Monoid/Function` from `ListSum/Function` |
| S5a | **ListSum's proofs generic in the op.** `Arm/ListSum/*` → `Arm/Monoid/{Loop,Blocks,Segment,Step,Trace,Answer,…}` over the op record; `SumArch` → `MonoidArch` | `VCode/Arm/*`, `Sim/Step/FoldCall`, per-arch instances | none (asm cmp) | the largest proof move (~3000 lines migrated); D632's invariant, op a variable |
| S5b | **Case form, owned.** `opCase z`, the drain loop, its proof; `monoid-and`/`monoid-or` owned lines; negatives | `Arm/Monoid/{CaseForm,Drain}` | Bool owned rows (+330 → about 0, est.) | one invariant (`All (_≈ ε) pre`) plus the drain segment |
| S6 | **Lent arms and the early exit.** `CoreOpt.LentArm` + laws; `blockFun`'s `kbfold` case; read-only op loop; case form with exit; `Arm/Monoid/Zero`; resource cases; borrowed lines | new `CoreOpt/{LentArm,LentArmLaws}`, `Arm/Monoid/{Zero,Lent*}`; `CoreOpt/Lifted`, `Lower`, `Resources` cases | borrowed monoid folds become loops (622 → about 5 per element, est.); the closure build around them goes | the new simulation is the lent fold's loop over the borrowed `LSeg` (no frees), the only new kind of arm proof |
| S7 | **Records.** D768 completed with measurements (bench/cata rows vs hand, the freeze tables), plan 0.159 T3b closed, module headers | docs | — | — |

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
- Risk, S6: the lent loop's simulation is new (the sum arm is owned). It follows D632's shape without frees.
- No principled blocker was met: nothing here changes the Spec, and every codegen change is where an arm
  fires, approved at merge through the freeze (plan 0.164 D5).
