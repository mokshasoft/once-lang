-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.ZfJoinLaws — plan 0.159, decision B: `ZfJoin.zfJoin` RUNS AS THE IMAGE IT
-- REWRITES.
--
-- The rewrite is pointwise (`Same`: each instruction itself, or a compare-and-branch of a register with
-- the literal 0 turned into the compare with 0 at the same polarity), so it keeps every label and entry
-- (`find-label`, `find-entry`), and at the memop flag the target's (`fs-memop FS`) each step is the
-- original's (`exec-same`: the compare's operand passes the gate there, so its answer is `zfTest`'s).
-- Hence the flat run is state for state the original's: its chains (`steps-back`, `steps-fwd`), its
-- soundness (`sound-fwd`), its events and control steps (`events-same`, `ctrls-same`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics; fs-numerics)

module Once.LinCore.VCode.Compile.ZfJoinLaws {FS : FrameSemantics} where

open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Once.Arith.CmpOp using (CmpOp; c-eq; c-ne)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
import Once.SigOp.Info
import Once.IR.Semantics.Out
import Once.Spec.Numerics
import Once.CCC.Label
import Data.Nat.Properties
import Data.Unit.Base
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.VCode.Compile.ZfJoin
  using (zfJoin; zfFrom; zfAt; zfAtV; zfFire; zfIf; zfMk; zfPol; NotCmpI; NotZfI; CmpZero; cz; cmpZero)
open import Once.CCC.Machine.ZeroFlag using (after; zfBranch; Knows; Guard; ZfGuard)

open FlatMachine {FS}
open FlatState using (floc; fpc; falloc)
open FlatStepsAPI {FS} using (FlatSteps; []; _∷_; Sound)
open FlatEventTrace {FS} using (flat-events; flat-events-step; flat-events-fetch; flat-ctrls; flat-ctrls-step; flat-ctrls-fetch; event-of; ctrl-of)

private
  M = FrameSemantics.fs-memop FS
  I = FrameSemantics.fs-immop FS

------------------------------------------------------------------------
-- THE POINTWISE RELATION
------------------------------------------------------------------------

data Same (m : Bool) : AbstractInstr → AbstractInstr → Set where
  same-≡  : ∀ {i} → Same m i i
  same-zf : ∀ {o g z z′ ℓ} → zfPol o z ≡ just z′ → ropnds-fit m m (ro-lit zero ∷ []) ≡ true
          → Same m (instr-ctrl (c-branch-reg (cd-cmp o (Gp g) (ro-lit zero)) z ℓ))
                   (instr-ctrl (c-branch-reg (cd-zf (Gp g)) z′ ℓ))

private
  ∧-r : ∀ a b → (a ∧ b) ≡ true → b ≡ true
  ∧-r true  b e = e
  ∧-r false b ()

  zfMk-same : ∀ m g o z ℓ (p : Maybe Bool) → zfPol o z ≡ p → ropnds-fit m m (ro-lit zero ∷ []) ≡ true
            → Same m (instr-ctrl (c-branch-reg (cd-cmp o (Gp g) (ro-lit zero)) z ℓ))
                     (zfMk g p ℓ (instr-ctrl (c-branch-reg (cd-cmp o (Gp g) (ro-lit zero)) z ℓ)))
  zfMk-same m g o z ℓ (just z′) e f = same-zf e f
  zfMk-same m g o z ℓ nothing   e f = same-≡

  zfIf-same : ∀ m b g o z ℓ → (b ≡ true → ropnds-fit m m (ro-lit zero ∷ []) ≡ true)
            → Same m (instr-ctrl (c-branch-reg (cd-cmp o (Gp g) (ro-lit zero)) z ℓ))
                     (zfIf b g (zfPol o z) ℓ (instr-ctrl (c-branch-reg (cd-cmp o (Gp g) (ro-lit zero)) z ℓ)))
  zfIf-same m true  g o z ℓ f = zfMk-same m g o z ℓ (zfPol o z) refl (f refl)
  zfIf-same m false g o z ℓ f = same-≡

  zfFire-same : ∀ m g {j} (c : CmpZero j) → Same m j (zfFire m g c)
  zfFire-same m g (cz o g′ z ℓ) =
    zfIf-same m (Data.Nat.Base._≡ᵇ_ g g′ ∧ ropnds-fit m m (ro-lit zero ∷ [])) g′ o z ℓ (∧-r (Data.Nat.Base._≡ᵇ_ g g′) _)

  zfAtV-same : ∀ m k j (c : Maybe (CmpZero j)) → Same m j (zfAtV m k j c)
  zfAtV-same m (just g) j (just c) = zfFire-same m g c
  zfAtV-same m (just g) j nothing  = same-≡
  zfAtV-same m nothing  j c        = same-≡

zfAt-same : ∀ m k j → Same m j (zfAt m k j)
zfAt-same m k j = zfAtV-same m k j (cmpZero j)

zfFrom-pw : ∀ m k t → Pointwise (Same m) t (zfFrom m k t)
zfFrom-pw m k []      = []
zfFrom-pw m k (j ∷ t) = zfAt-same m k j ∷ zfFrom-pw m (after k j) t

zfJoin-pw : ∀ m t → Pointwise (Same m) t (zfJoin m t)
zfJoin-pw m t = zfFrom-pw m nothing t

------------------------------------------------------------------------
-- WHAT IT KEEPS: labels, entries, the instruction at each position up to `Same`
------------------------------------------------------------------------

private
  label-same : ∀ {m i i′} → Same m i i′ → label-of? i ≡ label-of? i′
  label-same same-≡       = refl
  label-same (same-zf _ _) = refl

  entry-same : ∀ {m i i′} → Same m i i′ → entry-of? i ≡ entry-of? i′
  entry-same same-≡       = refl
  entry-same (same-zf _ _) = refl

  fl-match-pw : ∀ b {t t′} tg acc → (∀ a → fl-go t tg a ≡ fl-go t′ tg a)
              → fl-label-match b t tg acc ≡ fl-label-match b t′ tg acc
  fl-match-pw true  tg acc ih = refl
  fl-match-pw false tg acc ih = ih (suc acc)

  fl-at-pw : ∀ (ml : Maybe LabelId) {t t′} tg acc → (∀ a → fl-go t tg a ≡ fl-go t′ tg a)
           → fl-at ml t tg acc ≡ fl-at ml t′ tg acc
  fl-at-pw (just l) tg acc ih = fl-match-pw (Once.CCC.Label._≡ᵇᴵ_ l tg) tg acc ih
  fl-at-pw nothing  tg acc ih = ih (suc acc)

  ft-match-pw : ∀ b {t t′} tg acc → (∀ a → ft-go t tg a ≡ ft-go t′ tg a)
              → ft-match b t tg acc ≡ ft-match b t′ tg acc
  ft-match-pw true  tg acc ih = refl
  ft-match-pw false tg acc ih = ih (suc acc)

  ft-at-pw : ∀ (me : Maybe Once.CCC.Label.EntryId) {t t′} tg acc → (∀ a → ft-go t tg a ≡ ft-go t′ tg a)
           → ft-at me t tg acc ≡ ft-at me t′ tg acc
  ft-at-pw (just e) tg acc ih = ft-match-pw (Once.CCC.Label._≡ᵇᴱ_ e tg) tg acc ih
  ft-at-pw nothing  tg acc ih = ih (suc acc)

fl-go-pw : ∀ {m t t′} → Pointwise (Same m) t t′ → ∀ tg acc → fl-go t tg acc ≡ fl-go t′ tg acc
fl-go-pw []                       tg acc = refl
fl-go-pw (_∷_ {x} {y} {xs} {ys} s p) tg acc =
  trans (cong (λ ml → fl-at ml xs tg acc) (label-same s)) (fl-at-pw (label-of? y) tg acc (fl-go-pw p tg))

ft-go-pw : ∀ {m t t′} → Pointwise (Same m) t t′ → ∀ tg acc → ft-go t tg acc ≡ ft-go t′ tg acc
ft-go-pw []                       tg acc = refl
ft-go-pw (_∷_ {x} {y} {xs} {ys} s p) tg acc =
  trans (cong (λ me → ft-at me xs tg acc) (entry-same s)) (ft-at-pw (entry-of? y) tg acc (ft-go-pw p tg))

-- the instruction at a position, up to `Same`
data FetchSame (m : Bool) : Maybe AbstractInstr → Maybe AbstractInstr → Set where
  fs-none : FetchSame m nothing nothing
  fs-just : ∀ {i i′} → Same m i i′ → FetchSame m (just i) (just i′)

fetch-pw : ∀ {m t t′} → Pointwise (Same m) t t′ → ∀ k → FetchSame m (fetch t k) (fetch t′ k)
fetch-pw []        k       = fs-none
fetch-pw (s ∷ p)   zero    = fs-just s
fetch-pw (s ∷ p)   (suc k) = fetch-pw p k

------------------------------------------------------------------------
-- READ BACK AND FORTH: an instruction of the result that is no compare with 0 is the original's; an
-- instruction of the original that is no compare is the result's
------------------------------------------------------------------------

same-back : ∀ {m i i′} → Same m i i′ → NotZfI i′ → i ≡ i′
same-back same-≡        _ = refl
same-back (same-zf _ _) ()

same-fwd : ∀ {m i i′} → Same m i i′ → NotCmpI i → i′ ≡ i
same-fwd same-≡        _ = refl
same-fwd (same-zf _ _) ()

private
  fb : ∀ {m} {a b : Maybe AbstractInstr} {i′} → FetchSame m a b → b ≡ just i′ → NotZfI i′ → a ≡ just i′
  fb fs-none     () nz
  fb (fs-just s) refl nz = cong just (same-back s nz)

  ff : ∀ {m} {a b : Maybe AbstractInstr} {i} → FetchSame m a b → a ≡ just i → NotCmpI i → b ≡ just i
  ff fs-none     () nc
  ff (fs-just s) refl nc = cong just (same-fwd s nc)

  fpair : ∀ {m} {a b : Maybe AbstractInstr} {i′} → FetchSame m a b → b ≡ just i′ → Σ AbstractInstr (λ i → (a ≡ just i) × Same m i i′)
  fpair fs-none     ()
  fpair (fs-just s) refl = _ , refl , s

fetch-back : ∀ {m t t′} → Pointwise (Same m) t t′ → ∀ p {i′} → fetch t′ p ≡ just i′ → NotZfI i′ → fetch t p ≡ just i′
fetch-back pw p e nz = fb (fetch-pw pw p) e nz

fetch-fwd : ∀ {m t t′} → Pointwise (Same m) t t′ → ∀ p {i} → fetch t p ≡ just i → NotCmpI i → fetch t′ p ≡ just i
fetch-fwd pw p e nc = ff (fetch-pw pw p) e nc

-- the instruction of the original at a position of the result
fetch-pair : ∀ {m t t′} → Pointwise (Same m) t t′ → ∀ p {i′} → fetch t′ p ≡ just i′ → Σ AbstractInstr (λ i → (fetch t p ≡ just i) × Same m i i′)
fetch-pair pw p e = fpair (fetch-pw pw p) e

-- a property of every instruction that a compare with 0 as a condition has
all-pw : ∀ {m} {P : AbstractInstr → Set} → (∀ r z ℓ → P (instr-ctrl (c-branch-reg (cd-zf r) z ℓ)))
       → ∀ {t t′} → Pointwise (Same m) t t′ → All P t → All P t′
all-pw pz []              []       = []
all-pw pz (same-≡ ∷ pw)   (p ∷ ps) = p ∷ all-pw pz pw ps
all-pw pz (same-zf _ _ ∷ pw) (p ∷ ps) = pz _ _ _ ∷ all-pw pz pw ps

-- an op call of the result is the original's
sig-back : ∀ {m t t′} → Pointwise (Same m) t t′ → ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) → instr-sigop si ∈ t′ → instr-sigop si ∈ t
sig-back (same-≡ ∷ pw)      si (here e)  = here e
sig-back (same-zf _ _ ∷ pw) si (here ())
sig-back (same-≡ ∷ pw)      si (there m) = there (sig-back pw si m)
sig-back (same-zf _ _ ∷ pw) si (there m) = there (sig-back pw si m)

------------------------------------------------------------------------
-- EACH STEP THE ORIGINAL'S, at the target's memop flag
------------------------------------------------------------------------

private
  -- the compare's test on `≠` is the one on `=`, negated (`cmp-word`'s `c-ne` the `c-eq` one's `not`)
  ne-eq : ∀ (ma mb : Maybe ℕ)
        → maybe′ (λ x → maybe′ (λ y → just (not (Once.Arith.CmpOp.cmp-word (Once.Spec.Numerics.TargetNum.int-bits (fs-numerics FS)) c-ne x y))) nothing mb) nothing ma
          ≡ Data.Maybe.Base.map not (maybe′ (λ x → maybe′ (λ y → just (not (Once.Arith.CmpOp.cmp-word (Once.Spec.Numerics.TargetNum.int-bits (fs-numerics FS)) c-eq x y))) nothing mb) nothing ma)
  ne-eq (just x) (just y) = refl
  ne-eq (just x) nothing  = refl
  ne-eq nothing  mb       = refl

  polar-not : ∀ z (mb : Maybe Bool) → polar z (Data.Maybe.Base.map not mb) ≡ polar (not z) mb
  polar-not true  (just b)     = refl
  polar-not true  nothing      = refl
  polar-not false (just true)  = refl
  polar-not false (just false) = refl
  polar-not false nothing      = refl

  -- the compare with the literal 0 at the polarity `zfPol` names is the compare with 0's answer
  pol-same : ∀ o z z′ (a b : Maybe (StoredValue FS)) → zfPol o z ≡ just z′
           → polar z (cmpTest o a b) ≡ polar z′ (cmpTest c-eq a b)
  pol-same c-eq z .z      a b refl = refl
  pol-same c-ne z .(not z) a b refl =
    trans (cong (polar z) (ne-eq (maybe′ intOf nothing a) (maybe′ intOf nothing b)))
          (polar-not z (cmpTest c-eq a b))

  ifRd-true : ∀ {X : Set} b (x : Maybe X) → b ≡ true → ifRd b x ≡ x
  ifRd-true true x refl = refl

exec-same : ∀ {i i′} → Same M i i′ → ∀ t t′ fs
          → (∀ tg → find-label t tg ≡ find-label t′ tg) → (∀ tg → find-entry t tg ≡ find-entry t′ tg)
          → flat-exec-instr i′ t′ fs ≡ flat-exec-instr i t fs
exec-same {i} same-≡ t t′ fs fl fe = sym (flat-exec-instr-agree i t t′ fs fl fe)
exec-same (same-zf {o} {g} {z} {z′} {ℓ} e f) t t′ fs fl fe =
  sym (trans (cong (λ q → do-branch-test (polar z q) ℓ t fs)
                   (ifRd-true (opnds-gated (falloc fs) (floc fs) (ro-lit zero ∷ []) ∧ opnds-fit M I (ro-lit zero ∷ [])) _ (ropnds-fit-mm M I (ro-lit zero ∷ []) f)))
             (trans (cong (λ q → do-branch-test q ℓ t fs) (pol-same o z z′ (opndWord (floc fs) (ro-reg (Gp g))) (opndWord (floc fs) (ro-lit zero)) e))
                    (test-agree (polar z′ (zfTest (floc fs) (Gp g))) ℓ t t′ fs (fl ℓ))))

------------------------------------------------------------------------
-- THE RUN, state for state
------------------------------------------------------------------------

module Run {t t′ : AbstractTrace} (pw : Pointwise (Same M) t t′) where

  fl : ∀ tg → find-label t tg ≡ find-label t′ tg
  fl tg = fl-go-pw pw tg 0

  fe : ∀ tg → find-entry t tg ≡ find-entry t′ tg
  fe tg = ft-go-pw pw tg 0

  private
    just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
    just-inj refl = refl

    steps-back′ : ∀ {n fs fs′} → FlatSteps t′ n fs fs′ → FlatSteps t n fs fs′

    back-at : ∀ {fs k fs′ i′} (mi mi′ : Maybe AbstractInstr) → fetch t (fpc fs) ≡ mi → mi′ ≡ just i′ → FetchSame M mi mi′
            → LocState.halted (floc fs) ≡ false → FlatSteps t′ k (flat-exec-instr i′ t′ fs) fs′ → FlatSteps t (suc k) fs fs′
    back-at {fs} .(just i) .(just i″) ft e (fs-just {i} {i″} s) h rest =
      (h , ft) ∷ steps-back′ (subst (λ g → FlatSteps t′ _ g _) (exec-same (subst (Same M i) (just-inj e) s) t t′ fs fl fe) rest)

    steps-back′ []              = []
    steps-back′ {fs = fs} ((h , ft) ∷ rest) = back-at (fetch t (fpc fs)) (fetch t′ (fpc fs)) refl ft (fetch-pw pw (fpc fs)) h rest

  -- a chain of the rewrite is one of the original
  steps-back : ∀ {n fs fs′} → FlatSteps t′ n fs fs′ → FlatSteps t n fs fs′
  steps-back = steps-back′

  -- …so the rewrite's run is sound where the original's is
  sound-fwd : ∀ {fs} → Sound t fs → Sound t′ fs
  sound-fwd snd c = snd (steps-back c)

  private
    ev-same : ∀ {i i′} → Same M i i′ → ∀ fs → event-of i′ fs ≡ event-of i fs
    ev-same same-≡        fs = refl
    ev-same (same-zf _ _) fs = refl

    ct-same : ∀ {i i′} → Same M i i′ → ctrl-of i′ ≡ ctrl-of i
    ct-same same-≡        = refl
    ct-same (same-zf _ _) = refl

    events-fetch : ∀ n fs (mi mi′ : Maybe AbstractInstr) → FetchSame M mi mi′
                 → (∀ fs′ → flat-events n t′ fs′ ≡ flat-events n t fs′)
                 → flat-events-fetch mi′ n t′ fs ≡ flat-events-fetch mi n t fs
    events-fetch n fs .nothing .nothing fs-none ih = refl
    events-fetch n fs .(just _) .(just _) (fs-just {i} {i′} s) ih =
      cong₂ Once.IR.Semantics.Out._▹_ (ev-same s fs)
            (trans (ih (flat-exec-instr i′ t′ fs)) (cong (flat-events n t) (exec-same s t t′ fs fl fe)))

    ctrls-fetch : ∀ n fs (mi mi′ : Maybe AbstractInstr) → FetchSame M mi mi′
                → (∀ fs′ → flat-ctrls n t′ fs′ ≡ flat-ctrls n t fs′)
                → flat-ctrls-fetch mi′ n t′ fs ≡ flat-ctrls-fetch mi n t fs
    ctrls-fetch n fs .nothing .nothing fs-none ih = refl
    ctrls-fetch n fs .(just _) .(just _) (fs-just {i} {i′} s) ih =
      cong₂ Data.Nat.Base._+_ (ct-same s)
            (trans (ih (flat-exec-instr i′ t′ fs)) (cong (flat-ctrls n t) (exec-same s t t′ fs fl fe)))

    events-step : ∀ (b : Bool) n fs → (∀ fs′ → flat-events n t′ fs′ ≡ flat-events n t fs′)
                → flat-events-step b n t′ fs ≡ flat-events-step b n t fs
    events-step true  n fs ih = refl
    events-step false n fs ih = events-fetch n fs (fetch t (fpc fs)) (fetch t′ (fpc fs)) (fetch-pw pw (fpc fs)) ih

    ctrls-step : ∀ (b : Bool) n fs → (∀ fs′ → flat-ctrls n t′ fs′ ≡ flat-ctrls n t fs′)
               → flat-ctrls-step b n t′ fs ≡ flat-ctrls-step b n t fs
    ctrls-step true  n fs ih = refl
    ctrls-step false n fs ih = ctrls-fetch n fs (fetch t (fpc fs)) (fetch t′ (fpc fs)) (fetch-pw pw (fpc fs)) ih

  -- the rewrite's events and control steps are the original's
  events-same : ∀ n fs → flat-events n t′ fs ≡ flat-events n t fs
  events-same zero    fs = refl
  events-same (suc n) fs = events-step (LocState.halted (floc fs)) n fs (events-same n)

  ctrls-same : ∀ n fs → flat-ctrls n t′ fs ≡ flat-ctrls n t fs
  ctrls-same zero    fs = refl
  ctrls-same (suc n) fs = ctrls-step (LocState.halted (floc fs)) n fs (ctrls-same n)

------------------------------------------------------------------------
-- THE PLACEMENT, by construction: each compare with 0 as a condition is of the register whose zero test the flags hold
-- (`ZeroFlag.ZfGuard`) in the rewrite of an image where it is so (the emitter's has none)
------------------------------------------------------------------------

private
  -- nothing is known past a branch, so the walk over the rewrite is the original's
  after-same : ∀ {m i i′} → Same m i i′ → ∀ k → after k i′ ≡ after k i
  after-same same-≡        k        = refl
  after-same (same-zf _ _) (just g) = refl
  after-same (same-zf _ _) nothing  = refl

  mk-knows : ∀ g g′ p ℓ J → g ≡ g′ → Knows (just g) (zfBranch J) → Knows (just g) (zfBranch (zfMk g′ p ℓ J))
  mk-knows g .g (just z) ℓ J refl k = refl
  mk-knows g g′ nothing  ℓ J e    k = k

  if-knows : ∀ g g′ p ℓ J (b : Bool) → (b ≡ true → g ≡ g′) → Knows (just g) (zfBranch J) → Knows (just g) (zfBranch (zfIf b g′ p ℓ J))
  if-knows g g′ p ℓ J true  e k = mk-knows g g′ p ℓ J (e refl) k
  if-knows g g′ p ℓ J false e k = k

  ∧-l : ∀ a b → (a ∧ b) ≡ true → a ≡ true
  ∧-l true  b e = refl
  ∧-l false b ()

  fire-knows : ∀ m g {j} (c : CmpZero j) → Knows (just g) (zfBranch j) → Knows (just g) (zfBranch (zfFire m g c))
  fire-knows m g (cz o g′ z ℓ) k =
    if-knows g g′ (zfPol o z) ℓ (instr-ctrl (c-branch-reg (cd-cmp o (Gp g′) (ro-lit zero)) z ℓ)) (Data.Nat.Base._≡ᵇ_ g g′ ∧ ropnds-fit m m (ro-lit zero ∷ []))
      (λ e → Data.Nat.Properties.≡ᵇ⇒≡ g g′ (subst Data.Bool.Base.T (sym (∧-l (Data.Nat.Base._≡ᵇ_ g g′) _ e)) Data.Unit.Base.tt)) k

  atV-knows : ∀ m k j (c : Maybe (CmpZero j)) → Knows k (zfBranch j) → Knows k (zfBranch (zfAtV m k j c))
  atV-knows m (just g) j (just c) q = fire-knows m g c q
  atV-knows m (just g) j nothing  q = q
  atV-knows m nothing  j c        q = q

zfFrom-guard : ∀ m k t → Guard k t → Guard k (zfFrom m k t)
zfFrom-guard m k []      g       = Data.Unit.Base.tt
zfFrom-guard m k (j ∷ t) (q , g) =
  atV-knows m k j (cmpZero j) q , subst (λ k′ → Guard k′ (zfFrom m (after k j) t)) (sym (after-same (zfAt-same m k j) k)) (zfFrom-guard m (after k j) t g)

zfJoin-guard : ∀ m t → ZfGuard t → ZfGuard (zfJoin m t)
zfJoin-guard m t g = zfFrom-guard m nothing t g
