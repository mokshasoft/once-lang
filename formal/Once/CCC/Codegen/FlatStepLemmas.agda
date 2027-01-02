-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.FlatStepLemmas — opaque-state step API for the flat
-- abstract machine `exec-flat` (Plan 0.36, task #8 foundation).
--
-- This is the `exec-flat` analogue of the X86-64 `StepLemmas` API that
-- the deleted `CataIsEvenInduction` POC used to prove the cata loop↔fold
-- ∀-n. The technique (per the prior POCs + `feedback_fuel_cpu_induction
-- _technique`): reason over OPAQUE states, peel a FIXED number of steps
-- off SYMBOLIC fuel via a chain combinator, then μ-induct on the input.
--
-- The peel primitive already exists: `FlatMachine.exec-flat-step` (the
-- `exec-1` analogue). Here we add `FlatSteps`/`exec-flat-steps` — the
-- chain combinator (mirrors `StepLemmas.Steps`/`exec-steps`) — over
-- which the descend/base/ascend phases of the cata loop are reasoned
-- once each (not unrolled per input). `flat-exec-instr` is itself the
-- abstract per-instruction semantics, so each step's "next state" is
-- forced (no free `s'`, unlike the real-CPU `step-not-halted ≡ just s'`).
------------------------------------------------------------------------

module Once.CCC.Codegen.FlatStepLemmas where

open import Once.CCC.Label using (LabelId; ≢⇒≡ᵇᴵfalse; _≡ᵇᴵ_)

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_)
open import Data.Nat.Properties using (+-suc; +-identityʳ)
open import Data.Bool.Base using (Bool; false; true)
open import Data.Maybe.Base using (just; nothing; map)
open import Data.Maybe.Properties using (just-injective)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)

open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; instr-ctrl; c-label; c-jmp; c-branch-tag-zero; CompUnit; link; link-pre; link-post; link-block-split; module CompUnit; module LocState)
open LocState using (halted)
open CompUnit using (blocks)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module FlatStepsAPI {FS : FrameSemantics} where
  open FlatMachine {FS}
  open FlatState using (floc; fpc; falloc)

  -- A chain of `k` non-halted `exec-flat` steps from `fs` to `fs'`. Each
  -- link carries its halted+fetch evidence; the next state is forced by
  -- `flat-exec-instr i prog fs` (opaque — never destructured).
  data FlatSteps (prog : AbstractTrace) : ℕ → FlatState → FlatState → Set where
    []  : ∀ {fs} → FlatSteps prog 0 fs fs
    _∷_ : ∀ {fs k fs'} {i : AbstractInstr}
        → (halted (floc fs) ≡ false × fetch prog (fpc fs) ≡ just i)
        → FlatSteps prog k (flat-exec-instr i prog fs) fs'
        → FlatSteps prog (suc k) fs fs'

  infixr 5 _∷_

  -- D367: THE MACHINE IS DETERMINISTIC, so two chains from one state are one
  -- run: the shorter ends where the longer passes. `inj₂` carries the length,
  -- for the arithmetic a run's budget argues with.
  chains-meet : ∀ {prog n m a b c} → FlatSteps prog n a b → FlatSteps prog m a c
              → Σ ℕ (λ k → FlatSteps prog k b c)
                ⊎ Σ ℕ (λ k → FlatSteps prog (suc k) c b × n ≡ m + suc k)
  chains-meet []      q  = inj₁ (_ , q)
  chains-meet (s ∷ p) [] = inj₂ (_ , s ∷ p , refl)
  chains-meet (_∷_ {i = i} (_ , f) p) (_∷_ {i = i′} (_ , f′) q) with just-injective (trans (sym f) f′)
  ... | refl with chains-meet p q
  ...   | inj₁ r              = inj₁ r
  ...   | inj₂ (k , r , e)    = inj₂ (k , r , cong suc e)

  -- D367: A RUN THAT NEVER FAULTS: every state a run from `fs` reaches is
  -- unfaulted (`LocState.faulted`). What `ir-obs-correct` gives the
  -- correspondence about the program's own run (`FlatFromObs.start-sound`),
  -- and what turns a site's shape into a theorem (`RunWF`).
  Sound : AbstractTrace → FlatState → Set
  Sound prog fs = ∀ {n fs'} → FlatSteps prog n fs fs' → LocState.faulted (floc fs') ≡ false

  sound-step : ∀ {prog fs} {i : AbstractInstr} → Sound prog fs
             → halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just i
             → Sound prog (flat-exec-instr i prog fs)
  sound-step snd h f c = snd ((h , f) ∷ c)

  -- A link whose successor state is NAMED. `_∷_` indexes the rest of the chain
  -- by `flat-exec-instr i prog fs`, so in a literal chain every state is
  -- inferred as a nest of k steps, and every premise stated at a named state
  -- (a setup's `aₖ`) forces conversion to evaluate both k-step chains and
  -- compare them: quadratic, and it was 80% of `Apply.agda`'s checking
  -- (profile 2026-09-29). Here the step is ONE equation between named states,
  -- proved once, and the rest of the chain is typed at the name.
  step-at : ∀ {prog fs k fs''} {i : AbstractInstr} (fs' : FlatState)
          → (halted (floc fs) ≡ false × fetch prog (fpc fs) ≡ just i)
          → flat-exec-instr i prog fs ≡ fs'
          → FlatSteps prog k fs' fs''
          → FlatSteps prog (suc k) fs fs''
  step-at {i = i} fs' h eq rest = h ∷ subst (λ z → FlatSteps _ _ z _) (sym eq) rest

  -- Peel a whole chain off the fuel (mirrors `StepLemmas.exec-steps`):
  -- a `k`-step chain reduces `exec-flat (k + b)` from `fs` to
  -- `exec-flat b` from `fs'`.
  exec-flat-steps : ∀ {prog k fs fs'} → FlatSteps prog k fs fs'
                  → ∀ b → exec-flat (k + b) prog fs ≡ exec-flat b prog fs'
  exec-flat-steps []                           b = refl
  exec-flat-steps (_∷_ {k = k} {i = i} (h , f) rest) b =
    trans (exec-flat-step (k + b) _ _ i h f) (exec-flat-steps rest b)

  -- A single step whose RESULT state is named via a step-lemma equation,
  -- rather than left as the (possibly stuck) `flat-exec-instr i prog fs`.
  -- This is the abstraction that makes a BRANCH step first-class: its
  -- result `flat-exec-instr (c-branch…) prog fs` reduces to a stuck
  -- `do-branch …`, but the control-flow lemmas (`flat-scratch-branch-not`
  -- etc.) prove it equals the clean `record fs { fpc = … }`. `flat-step1`
  -- lets that proof name the chain link's result, so branches compose with
  -- straight steps via `FlatSteps-++` without per-site `rewrite`/`subst`.
  flat-step1 : ∀ {prog fs fs'} {i : AbstractInstr}
             → halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just i
             → flat-exec-instr i prog fs ≡ fs'
             → FlatSteps prog 1 fs fs'
  flat-step1 {prog} {fs} {fs'} h f eq =
    subst (FlatSteps prog 1 fs) eq ((h , f) ∷ [])

  ----------------------------------------------------------------------
  -- Control-flow step-lemmas: name `flat-exec-instr`'s reductions for the
  -- jumps/branches the cata loop uses. The descend/ascend `FlatSteps`
  -- chains compose these (the straight instrs reduce definitionally via
  -- `flat-step-straight`, so they need no lemma). All over OPAQUE `fs`;
  -- the branch condition is read off the (opaque) register/tag.
  ----------------------------------------------------------------------

  -- label: pc passes through.
  flat-label : ∀ (prog : AbstractTrace) (fs : FlatState) (n : LabelId)
             → flat-exec-instr (instr-ctrl (c-label n)) prog fs
                 ≡ record fs { fpc = suc (fpc fs) }
  flat-label prog fs n = refl

  -- unconditional jump: pc ← find-label target.
  flat-jmp : ∀ (prog : AbstractTrace) (fs : FlatState) (n : LabelId)
           → flat-exec-instr (instr-ctrl (c-jmp n)) prog fs
               ≡ do-jump (find-label prog n) fs
  flat-jmp prog fs n = refl

  -- tag-branch NOT taken (tag ≠ 0, the inr/cons path): fall through.
  flat-tag-branch-not : ∀ (prog : AbstractTrace) (fs : FlatState) (n : LabelId)
    → tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ just false
    → flat-exec-instr (instr-ctrl (c-branch-tag-zero n)) prog fs
        ≡ record fs { fpc = suc (fpc fs) }
  flat-tag-branch-not prog fs n cond rewrite cond = refl

  -- tag-branch taken (tag = 0, the inl/base path): pc ← find-label target.
  flat-tag-branch-yes : ∀ (prog : AbstractTrace) (fs : FlatState) (n : LabelId)
    → tag-test (flat-read-tag (falloc fs) (floc fs)) ≡ just true
    → flat-exec-instr (instr-ctrl (c-branch-tag-zero n)) prog fs
        ≡ do-jump (find-label prog n) fs
  flat-tag-branch-yes prog fs n cond rewrite cond = refl

  ----------------------------------------------------------------------
  -- `fetch` distributes over `++` (the clean half of label/position
  -- reasoning over a concatenated trace — `fetch` indexes the list, it
  -- does NOT inspect instructions, so no AbstractInstr catchall). This
  -- lets the ASCEND phase fetch its instructions relative to the
  -- abstract base offset `length prefix` (prefix = descend+base+`at`,
  -- `at` abstract): `fetch (prefix ++ ascend) (length prefix + j)`
  -- reduces to `fetch ascend j` (concrete). Reusable; mirrors the
  -- intent of the X86 `StepLemmas` fetch reasoning.
  --
  -- (The `find-label` distribution — its dual — DOES hit the catchall,
  -- since `fl-go` inspects `c-label`; that's the ascend-only decision
  -- deferred to the ascend build. The descend phase needs neither: its
  -- labels sit in the concrete prefix, so `find-label`/`fetch` reduce
  -- directly there.)
  ----------------------------------------------------------------------
  fetch-++ : ∀ (xs ys : AbstractTrace) (j : ℕ)
           → fetch (xs ++ ys) (length xs + j) ≡ fetch ys j
  fetch-++ []        ys j = refl
  fetch-++ (i ∷ xs') ys j = fetch-++ xs' ys j

  ----------------------------------------------------------------------
  -- `find-label`-skip: `fl-go` scans PAST a prefix `xs` containing no
  -- matching label, continuing into `ys` with the accumulator advanced
  -- by `length xs`. The refactor pays off here — we case on `label-of?
  -- x`'s 2-valued result, NOT AbstractInstr's ~30 constructors, so the
  -- abstract algebra trace `at` (in the ascend prefix) is handled
  -- uniformly. (Hypothesis: every element's label, if any, differs from
  -- the target — `All`.)
  ----------------------------------------------------------------------
  fl-go-skip : ∀ (xs ys : AbstractTrace) (target : LabelId) (i : ℕ)
             → All (λ x → ¬ (label-of? x ≡ just target)) xs
             → fl-go (xs ++ ys) target i ≡ fl-go ys target (i + length xs)
  fl-go-skip []        ys target i []          =
          cong (fl-go ys target) (sym (+-identityʳ i))
  fl-go-skip (x ∷ xs') ys target i (px ∷ pxs) with label-of? x
  ... | just m  rewrite ≢⇒≡ᵇᴵfalse m target (λ m≡t → px (cong just m≡t)) =
          trans (fl-go-skip xs' ys target (suc i) pxs)
                (cong (fl-go ys target) (sym (+-suc i (length xs'))))
  ... | nothing =
          trans (fl-go-skip xs' ys target (suc i) pxs)
                (cong (fl-go ys target) (sym (+-suc i (length xs'))))

  ----------------------------------------------------------------------
  -- `find-label` RELOCATION foundation (toward embedding `at = ir-to-trace
  -- alg` at an offset inside the cata program). Dual of `fl-go-skip`: where
  -- skip handles labels SCANNED PAST, shift handles a label FOUND within a
  -- segment whose scan started at a shifted index.
  --
  -- `fl-go`'s accumulator is a pure offset: starting the scan at `b + a`
  -- instead of `b` shifts the found position by `a`. No arithmetic lemmas
  -- needed — the recursion uses `suc (b + a) = suc b + a` definitionally
  -- and the match case is `refl` (`b + a` on both sides).
  ----------------------------------------------------------------------
  fl-go-shift : ∀ (xs : AbstractTrace) (target : LabelId) (a b : ℕ)
              → fl-go xs target (b + a) ≡ map (_+ a) (fl-go xs target b)
  flm-shift   : ∀ (cmp : Bool) (xs : AbstractTrace) (target : LabelId) (a b : ℕ)
              → fl-label-match cmp xs target (b + a) ≡ map (_+ a) (fl-label-match cmp xs target b)
  fl-go-shift []       target a b = refl
  fl-go-shift (x ∷ xs) target a b with label-of? x
  ... | just m  = flm-shift (m ≡ᵇᴵ target) xs target a b
  ... | nothing = fl-go-shift xs target a (suc b)
  flm-shift true  xs target a b = refl
  flm-shift false xs target a b = fl-go-shift xs target a (suc b)

  -- A label found in a prefix segment is found at the same index in the
  -- segment extended by any suffix (the scan stops before reaching it).
  -- The dual fact the relocation needs alongside `fl-go-shift`/`fl-go-skip`.
  fl-go-prefix : ∀ (seg post : AbstractTrace) (target : LabelId) (i p : ℕ)
               → fl-go seg target i ≡ just p → fl-go (seg ++ post) target i ≡ just p
  flm-prefix   : ∀ (cmp : Bool) (seg post : AbstractTrace) (target : LabelId) (i p : ℕ)
               → fl-label-match cmp seg target i ≡ just p → fl-label-match cmp (seg ++ post) target i ≡ just p
  fl-go-prefix []        post target i p ()
  fl-go-prefix (x ∷ seg) post target i p h with label-of? x
  ... | just m  = flm-prefix (m ≡ᵇᴵ target) seg post target i p h
  ... | nothing = fl-go-prefix seg post target (suc i) p h
  flm-prefix true  seg post target i p h = h
  flm-prefix false seg post target i p h = fl-go-prefix seg post target (suc i) p h

  -- `find-label` distribution: a label found at relative index `p` in a
  -- segment `seg` embedded after a label-free prefix `pre` (and before any
  -- suffix `post`) resolves to absolute index `p + length pre` in the full
  -- program. This is what relocates `at = ir-to-trace alg`'s internal jump
  -- targets when `at` is embedded in the cata program: skip past `pre`
  -- (`fl-go-skip`), the accumulator becomes the offset (`fl-go-shift`), and
  -- the suffix is unreached (`fl-go-prefix`).
  find-label-distrib : ∀ (pre seg post : AbstractTrace) (target : LabelId) (p : ℕ)
                     → All (λ x → ¬ (label-of? x ≡ just target)) pre
                     → fl-go seg target 0 ≡ just p
                     → find-label (pre ++ seg ++ post) target ≡ just (p + length pre)
  find-label-distrib pre seg post target p pre-no h =
    trans (fl-go-skip pre (seg ++ post) target 0 pre-no)
          (trans (fl-go-shift (seg ++ post) target (length pre) 0)
                 (cong (map (_+ length pre)) (fl-go-prefix seg post target 0 p h)))

  ----------------------------------------------------------------------
  -- Compose two step-chains (so a phase = pre ++ body ++ post reuses
  -- sub-chains like `descend-body-flat`). Induction on the first chain.
  ----------------------------------------------------------------------
  ----------------------------------------------------------------------
  -- REIFY a halting `exec-flat` run as a `FlatSteps` chain (the bridge
  -- from `IRObsCorrectF`'s `exec-flat`/`flat-events` level to the
  -- relocation machinery, which consumes `FlatSteps`). A run that halts
  -- within fuel `n` decomposes into its instruction-steps (a `FlatSteps`
  -- chain to a SETTLED state — halted, or nothing left to fetch) plus the
  -- leftover fuel. `n ≡ steps-len + rest-fuel` lets downstream rewrite the
  -- original fuel as `steps-len + b` to peel the chain off `flat-events`/
  -- `exec-flat`. Settling by fetch-nothing is `at`'s case (a morphism
  -- trace runs off its end); settling by `halted` covers explicit halts.
  ----------------------------------------------------------------------
  record RunReified (prog : AbstractTrace) (fs : FlatState) (n : ℕ) : Set where
    constructor reified
    field
      steps-len  : ℕ
      rest-fuel  : ℕ
      settle     : FlatState
      chain      : FlatSteps prog steps-len fs settle
      settled    : (halted (floc settle) ≡ true) ⊎ (fetch prog (fpc settle) ≡ nothing)
      fuel-split : n ≡ steps-len + rest-fuel

  reify-run : ∀ (n : ℕ) (prog : AbstractTrace) (fs : FlatState)
            → halted (floc (exec-flat n prog fs)) ≡ true
            → RunReified prog fs n
  reify-run zero    prog fs h = reified 0 0 fs [] (inj₁ h) refl
  reify-run (suc n) prog fs h with halted (floc fs) in heq
  ... | true  = reified 0 (suc n) fs [] (inj₁ heq) refl
  ... | false with fetch prog (fpc fs) in feq
  ...   | nothing = reified 0 (suc n) fs [] (inj₂ feq) refl
  ...   | just i  with reify-run n prog (flat-exec-instr i prog fs) h
  ...     | reified N r fs' ch st fsp =
              reified (suc N) r fs' ((heq , feq) ∷ ch) st (cong suc fsp)

  ----------------------------------------------------------------------
  -- D155: RELOCATING A CHAIN. `comp-value-realized` splices `f`'s trace and
  -- `g`'s trace into one program, and what it has of each is a `FlatSteps`
  -- chain — so relocation is needed AT CHAIN LEVEL, not only at `exec-flat`
  -- level. Both halves are one induction over the chain.
  --
  -- THE SIDE CONDITION IS PER-INSTRUCTION, and that is not a stylistic choice.
  -- `exec-flat-reloc` takes it as `∀ tg → find-label (t₁ ++ t₂) tg ≡ mmap
  -- (length t₁ +_) (find-label t₂ tg)`, and that universal is UNSATISFIABLE as
  -- soon as `t₁` defines a label of its own: at such a `tg` the left side finds
  -- it in `t₁` while the right side is `nothing`. Restricting to the labels the
  -- relocated fragment actually TARGETS is what makes the hypothesis meetable,
  -- and the weakest form of that is agreement of the STEP EFFECT at each
  -- instruction the chain fetches — which is also exactly what the induction
  -- consumes. `Flat.flat-exec-instr-prefix` and `shifted-eq ∘ shifted-instr`
  -- discharge it, per instruction, where the caller knows the target.
  --
  -- PREFIX: the fragment sits at the front and keeps its pc coordinates.
  ----------------------------------------------------------------------
  FlatSteps-prefix : ∀ (t₁ t₂ : AbstractTrace) {k : ℕ} {fs fs' : FlatState}
    → (∀ (i : AbstractInstr) (pc : ℕ) → fetch t₁ pc ≡ just i
        → ∀ (st : FlatState) → flat-exec-instr i (t₁ ++ t₂) st ≡ flat-exec-instr i t₁ st)
    → FlatSteps t₁ k fs fs' → FlatSteps (t₁ ++ t₂) k fs fs'
  FlatSteps-prefix t₁ t₂ ag []       = []
  FlatSteps-prefix t₁ t₂ ag (_∷_ {fs = fs} {i = i} (h , f) rest) =
    (h , fetch-++-left t₁ t₂ (fpc fs) i f) ∷
      subst (λ st → FlatSteps (t₁ ++ t₂) _ st _)
            (sym (ag i (fpc fs) f fs))
            (FlatSteps-prefix t₁ t₂ ag rest)

  ----------------------------------------------------------------------
  -- SUFFIX: the fragment sits after `t₁`, so every state it passes through is
  -- the `shift (length t₁)` of the state it would be in alone. `shift` is a
  -- FUNCTION rather than `Shifted` because a chain link names its result state
  -- syntactically, so only an equation can be threaded through one.
  ----------------------------------------------------------------------
  FlatSteps-reloc : ∀ (t₁ t₂ : AbstractTrace) {k : ℕ} {fs fs' : FlatState}
    → (∀ (i : AbstractInstr) (pc : ℕ) → fetch t₂ pc ≡ just i
        → ∀ (st : FlatState)
        → flat-exec-instr i (t₁ ++ t₂) (shift (length t₁) st)
          ≡ shift (length t₁) (flat-exec-instr i t₂ st))
    → FlatSteps t₂ k fs fs'
    → FlatSteps (t₁ ++ t₂) k (shift (length t₁) fs) (shift (length t₁) fs')
  FlatSteps-reloc t₁ t₂ ag []       = []
  FlatSteps-reloc t₁ t₂ ag (_∷_ {fs = fs} {i = i} (h , f) rest) =
    (h , trans (fetch-++-right t₁ t₂ (fpc fs)) f) ∷
      subst (λ st → FlatSteps (t₁ ++ t₂) _ st _)
            (sym (ag i (fpc fs) f fs))
            (FlatSteps-reloc t₁ t₂ ag rest)

  ----------------------------------------------------------------------
  -- D168 / plan 0.89 Phase D1 — A FRAGMENT IN THE MIDDLE.
  --
  -- `link u = entry ++ c-ret ∷ blocks-layout bs`, so a closure body is neither
  -- at the front nor at the back: it has the entry (and the earlier blocks)
  -- before it and the later blocks after it. `FlatSteps-prefix` covers the
  -- front case and `FlatSteps-reloc` the back case; a BLOCK needs both, and
  -- composing them is the whole content — run the fragment, extend it
  -- rightwards by `post` (coordinates unchanged), then shift it rightwards
  -- past `pre`.
  --
  -- This is what Phase D1 asks for: ONE global lemma, rather than a
  -- per-composition side condition rediscovered at each splice. The side
  -- conditions stay PER-INSTRUCTION for D155's reason — the `∀ tg` form
  -- `exec-flat-reloc` wants is unsatisfiable once `pre` defines a label of its
  -- own, which the entry block always does.
  ----------------------------------------------------------------------
  FlatSteps-middle : ∀ (pre mid post : AbstractTrace) {k : ℕ} {fs fs' : FlatState}
    → (∀ (i : AbstractInstr) (pc : ℕ) → fetch mid pc ≡ just i
        → ∀ (st : FlatState) → flat-exec-instr i (mid ++ post) st ≡ flat-exec-instr i mid st)
    → (∀ (i : AbstractInstr) (pc : ℕ) → fetch (mid ++ post) pc ≡ just i
        → ∀ (st : FlatState)
        → flat-exec-instr i (pre ++ (mid ++ post)) (shift (length pre) st)
          ≡ shift (length pre) (flat-exec-instr i (mid ++ post) st))
    → FlatSteps mid k fs fs'
    → FlatSteps (pre ++ (mid ++ post)) k (shift (length pre) fs) (shift (length pre) fs')
  FlatSteps-middle pre mid post agp agr ch =
    FlatSteps-reloc pre (mid ++ post) agr (FlatSteps-prefix mid post agp ch)

  ----------------------------------------------------------------------
  -- D168 / plan 0.89 Phase D1 — `link-correct`: A BLOCK RUNS IN THE LINKED
  -- IMAGE EXACTLY AS IT RUNS ALONE.
  --
  -- This is what the plan asked for — "ONE global lemma instead of a
  -- per-composition side condition". `link-block-split` (SMCore) says where
  -- the body sits; `FlatSteps-middle` relocates it there; `link-pre` IS the
  -- offset, so the shift is read off the presentation rather than computed by
  -- hand at each splice.
  --
  -- WHAT THIS BUYS. A closure body is emitted once, in the image, and called
  -- from wherever the closure escaped to. Before D159 the body was INLINED and
  -- jumped over, so "the body's behaviour" was only ever stated in place; with
  -- blocks it has to be stated for the body AT ITS OFFSET, which is exactly
  -- this. `apply ∘ curry body` closes on it (Phase E3).
  --
  -- The two side conditions stay per-instruction (D155): the `∀ tg` form is
  -- unsatisfiable here because the entry block defines labels of its own.
  ----------------------------------------------------------------------
  link-block-steps :
    ∀ (u : CompUnit) (before after : List (LabelId × ℕ × AbstractTrace))
      (lbl : LabelId) (b : ℕ) (t : AbstractTrace) {k : ℕ} {fs fs' : FlatState}
    → blocks u ≡ before ++ (lbl , b , t) ∷ after
    → (∀ (i : AbstractInstr) (pc : ℕ) → fetch t pc ≡ just i
        → ∀ (st : FlatState)
        → flat-exec-instr i (t ++ link-post after b) st ≡ flat-exec-instr i t st)
    → (∀ (i : AbstractInstr) (pc : ℕ) → fetch (t ++ link-post after b) pc ≡ just i
        → ∀ (st : FlatState)
        → flat-exec-instr i (link-pre u before lbl b ++ (t ++ link-post after b))
                            (shift (length (link-pre u before lbl b)) st)
          ≡ shift (length (link-pre u before lbl b))
                  (flat-exec-instr i (t ++ link-post after b) st))
    → FlatSteps t k fs fs'
    → FlatSteps (link u) k
        (shift (length (link-pre u before lbl b)) fs)
        (shift (length (link-pre u before lbl b)) fs')
  link-block-steps u before after lbl b t eq agp agr ch =
    subst (λ prog → FlatSteps prog _ _ _)
          (sym (link-block-split u before after lbl b t eq))
          (FlatSteps-middle (link-pre u before lbl b) t (link-post after b) agp agr ch)

  FlatSteps-++ : ∀ {prog k₁ k₂ fs₁ fs₂ fs₃}
               → FlatSteps prog k₁ fs₁ fs₂ → FlatSteps prog k₂ fs₂ fs₃
               → FlatSteps prog (k₁ + k₂) fs₁ fs₃
  FlatSteps-++ []       ys = ys
  FlatSteps-++ (x ∷ xs) ys = x ∷ FlatSteps-++ xs ys

  ----------------------------------------------------------------------
  -- Chain a UNIFORM FAMILY of `k`-step blocks indexed by depth: given a
  -- block from state `st d` to `st (suc d)` at every `d`, compose `n` of
  -- them into one `k*n`-step chain from `st 0` to `st n`. Induction on `n`.
  -- This is the inductive backbone of the cata descend/ascend loops: the
  -- per-depth block is `descend-iter-flat` (resp. an ascend iteration)
  -- applied with depth `d`'s heap facts, and `st` is the loop-head state at
  -- each depth. The heap model supplies `st`/the family; `chain-steps` is
  -- where the combinators compose over the recursion.
  ----------------------------------------------------------------------
  chain-steps : ∀ {prog : AbstractTrace} (k n : ℕ) (st : ℕ → FlatState)
              → (∀ d → FlatSteps prog k (st d) (st (suc d)))
              → FlatSteps prog (n * k) (st 0) (st n)
  chain-steps k zero    st f = []
  chain-steps k (suc m) st f =
    FlatSteps-++ (f 0) (chain-steps k m (λ d → st (suc d)) (λ d → f (suc d)))

  -- `chain-steps` at depth 0 is the empty chain. `refl` HERE (inside
  -- `FlatStepsAPI`, where `chain-steps` reduces); exported so downstream
  -- callers under `open FlatStepsAPI` can rewrite the depth-0 chain to `[]`.
  chain-steps-nil : ∀ {prog : AbstractTrace} (k : ℕ) (st : ℕ → FlatState)
                      (f : ∀ d → FlatSteps prog k (st d) (st (suc d)))
                  → chain-steps k zero st f ≡ []
  chain-steps-nil k st f = refl
