-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.TopOperandOwned (was `VOff`, T4b) — plan 0.159 R2b (D693, O4): ★ THE TOP OPERAND'S CELLS
-- ARE NO ONE ELSE'S. From the image's invariant (`Image.HoldsImage.InvH`: each id held
-- at most once, the live cells exactly the held ones, a slot seeing only
-- what is owned below it) and the placement injective on held ids, every
-- other value of the configuration and of every saved frame is off the top
-- operand's blocks (`VCode.Sim.FreeKeepsWords.Off`): what the frees of a call consuming the
-- top operand (the sum arm's list) leave alone (`VCode.Sim.FreeKeepsWords.vv-frame`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; m≤m+n; m≤n+m; +-mono-≤; +-monoˡ-≤)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.TopOperandOwned
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Core.Values fmt bw using (Id; MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; Heap)
open import Once.LinCore.Image.Configurations fmt bw using (Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; _∥_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ; frm; _∷ⁱ_)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Within)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (OwnR; Sees′; SeesR; envR≤; InvH; module InvH)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.VCode.Syntax fmt using (VFun)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack

-- the placement injective on the held ids placed off 0 (D727: the cells; the null nils are all at 0)
Inj : (Id → ℕ) → Heap → Set
Inj θ h = ∀ i j → 1 ≤ h i → 1 ≤ h j → 1 ≤ θ i → θ i ≡ θ j → i ≡ j

module O {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (T₀)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Off)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; AllE; AllS; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; AllR; allR-map)

  private
    either : ∀ a b {x} → (1 ≤ a → 1 ≤ x) → (1 ≤ b → 1 ≤ x) → 1 ≤ a + b → 1 ≤ x
    either zero    b f g p = g p
    either (suc a) b f g p = f (s≤s z≤n)

  -- the other holders (`Oth`) and the top operand's counts (`cv`) apart, both held
  module _ (θ : Id → ℕ) (h Oth cv : Heap) (inj : Inj θ h)
           (sep : ∀ i → 1 ≤ Oth i → cv i ≡ 0) (oh : ∀ i → Oth i ≤ h i) (vh : ∀ i → cv i ≤ h i)
           (js : List Id) (jv : All (λ j → 1 ≤ cv j) js) where

    private
      one≢ : ∀ i → 1 ≤ Oth i → 1 ≤ θ i → All (λ b → ¬ θ i ≡ b) (map θ js)
      one≢ i p pos = go js jv
        where
          go : ∀ ks → All (λ j → 1 ≤ cv j) ks → All (λ b → ¬ θ i ≡ b) (map θ ks)
          go []       []        = []
          go (k ∷ ks) (q ∷ qs)  = no ∷ go ks qs
            where
              no : ¬ θ i ≡ θ k
              no e = zero≢ (sep i p) (subst (λ z → 1 ≤ cv z) (sym (inj i k (≤-trans p (oh i)) (≤-trans q (vh k)) pos e)) q)
                where
                  zero≢ : ∀ {n} → n ≡ 0 → 1 ≤ n → ⊥
                  zero≢ refl ()

    -- a value held by the others is off the top operand's blocks
    off-of : ∀ {A} (w : MV A) → Within (cnt w) Oth → Off θ w (map θ js)
    off-of w wi i p pos = one≢ i (wi i p) pos

  -- ★ (D730) the walk: every value of the slots, the stack, the saved frames, within the heap `Oth` its owners give
  module Wi (Oth : Heap) where
    WithinV : ∀ {A} → MV A → Set
    WithinV w = Within (cnt w) Oth

    withinE : ∀ {Es} (es : Slots Es) {O : Heap} → Sees′ O es → (∀ i → own es i + O i ≤ Oth i) → AllE WithinV es
    withinE []ᵉ          _       _ = tt
    withinE (vw e es)    (w , s) b = (λ i p → ≤-trans (w i p) (b i)) , withinE es s b
    withinE (ln e x es) {O} (w , s) b =
      (λ i → either (cnt e i) (cnt x i)
               (λ p → ≤-trans (w i p) (≤-trans (+-monoˡ-≤ (O i) (m≤n+m (own es i) (cnt x i))) (b i)))
               (λ p → ≤-trans p (≤-trans (m≤m+n (cnt x i) (own es i)) (≤-trans (m≤m+n (cnt x i + own es i) (O i)) (b i)))))
      , withinE es s (λ i → ≤-trans (+-monoˡ-≤ (O i) (m≤n+m (own es i) (cnt x i))) (b i))

    withinS : ∀ {S} (os : Stk S) → (∀ i → held os i ≤ Oth i) → AllS WithinV os
    withinS []ˢ        _ = tt
    withinS (w ∷ˢ os)  b = (λ i p → ≤-trans p (≤-trans (m≤m+n (cnt w i) (held os i)) (b i)))
                         , withinS os (λ i → ≤-trans (m≤n+m (held os i) (cnt w i)) (b i))

    withinR : ∀ {U′} (r : Ret U′ T₀) → SeesR r → (∀ i → OwnR r i ≤ Oth i) → AllR WithinV r
    withinR []ʳ              _         _ = tt
    withinR (k ∷ⁱ r)         s         b = withinR r s b
    withinR (frm k es os r)  (s₁ , s₂) b =
        withinE es s₁ (λ i → ≤-trans (+-mono-≤ (m≤m+n (own es i) (held os i)) (envR≤ r i)) (b i))
      , withinS os (λ i → ≤-trans (m≤n+m (held os i) (own es i)) (≤-trans (m≤m+n (own es i + held os i) (OwnR r i)) (b i)))
      , withinR r s₂ (λ i → ≤-trans (m≤n+m (OwnR r i) (own es i + held os i)) (b i))

  -- ★★ every value of a configuration and of its frames is held (within the image's heap)
  all-held : ∀ {Es S U′} (es : Slots Es) (os : Stk S) (r : Ret U′ T₀) {n h}
           → InvH (es ∥ os) r n h → AllE (Wi.WithinV h) es × AllS (Wi.WithinV h) os × AllR (Wi.WithinV h) r
  all-held es os r {h = h} inv =
      Wi.withinE h es (InvH.i-sees inv) (λ i → subst (_ ≤_) (sym (InvH.i-exact inv i)) (+-mono-≤ (m≤m+n (own es i) (held os i)) (envR≤ r i)))
    , Wi.withinS h os (λ i → subst (_ ≤_) (sym (InvH.i-exact inv i)) (≤-trans (m≤n+m (held os i) (own es i)) (m≤m+n (own es i + held os i) (OwnR r i))))
    , Wi.withinR h r (InvH.i-seesR inv) (λ i → subst (_ ≤_) (sym (InvH.i-exact inv i)) (m≤n+m (OwnR r i) (own es i + held os i)))

  private
    rearr : ∀ o c d R → (o + (c + d)) + R ≡ c + ((o + d) + R)
    rearr = solve-∀

    sep′ : ∀ {c x} → c + x ≤ 1 → 1 ≤ x → c ≡ 0
    sep′ {zero}  _ _ = refl
    sep′ {suc c} (s≤s le) p = ⊥-elim (lt0 (≤-trans p (≤-trans (m≤n+m _ c) le)))
      where
        lt0 : 1 ≤ 0 → ⊥
        lt0 ()

  -- ★★ the configuration `es ∥ v ∷ os` and its frames `r`, held as the image's invariant says: every
  -- value but `v` off `v`'s blocks (`js`: ids `v` holds)
  off-top : ∀ {Es S U′} (θ : Id → ℕ) (es : Slots Es) {A} (v : MV A) (os : Stk S) (r : Ret U′ T₀) {n h}
          → InvH (es ∥ (v ∷ˢ os)) r n h → Inj θ h → (js : List Id) → All (λ j → 1 ≤ cnt v j) js
          → OffE θ (map θ js) es × OffS θ (map θ js) os × OffR θ (map θ js) r
  off-top θ es v os r {h = h} inv inj js jv =
      allE-map (λ w → off-of θ h Oth (cnt v) inj sep oh vh js jv w) es
        (Wi.withinE Oth es (InvH.i-sees inv) (λ i → ≤-trans (+-mono-≤ (m≤m+n (own es i) (held os i)) (envR≤ r i)) ≤-refl′))
    , allS-map (λ w → off-of θ h Oth (cnt v) inj sep oh vh js jv w) os
        (Wi.withinS Oth os (λ i → ≤-trans (m≤n+m (held os i) (own es i)) (m≤m+n (own es i + held os i) (OwnR r i))))
    , allR-map (λ w → off-of θ h Oth (cnt v) inj sep oh vh js jv w) r
        (Wi.withinR Oth r (InvH.i-seesR inv) (λ i → m≤n+m (OwnR r i) (own es i + held os i)))
    where
      Oth : Heap
      Oth i = (own es i + held os i) + OwnR r i
      ≤-refl′ : ∀ {x} → x ≤ x
      ≤-refl′ = Data.Nat.Properties.≤-refl
      hx : ∀ i → h i ≡ cnt v i + Oth i
      hx i = trans (InvH.i-exact inv i) (rearr (own es i) (cnt v i) (held os i) (OwnR r i))
      sep : ∀ i → 1 ≤ Oth i → cnt v i ≡ 0
      sep i p = sep′ (subst (_≤ 1) (hx i) (InvH.i-le1 inv i)) p
      oh : ∀ i → Oth i ≤ h i
      oh i = subst (Oth i ≤_) (sym (hx i)) (m≤n+m (Oth i) (cnt v i))
      vh : ∀ i → cnt v i ≤ h i
      vh i = subst (cnt v i ≤_) (sym (hx i)) (m≤m+n (cnt v i) (Oth i))

  -- (D700) the top operand's counts are under the heap's: what `VCode.Arm.ListSum.Segment.cells-of` takes
  top-le : ∀ {Es S U′} (es : Slots Es) {A} (v : MV A) (os : Stk S) (r : Ret U′ T₀) {n h}
         → InvH (es ∥ (v ∷ˢ os)) r n h → ∀ i → cnt v i ≤ h i
  top-le es v os r {h = h} inv i =
    subst (cnt v i ≤_) (sym (trans (InvH.i-exact inv i) (rearr (own es i) (cnt v i) (held os i) (OwnR r i))))
          (m≤m+n (cnt v i) _)
