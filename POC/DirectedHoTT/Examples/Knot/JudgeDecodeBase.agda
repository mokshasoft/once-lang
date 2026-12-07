-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — the typing judgements' decoders, the shared part
-- (PLAN-FAITHFUL F6).
--
-- A typing premise's subject is often NOT a subterm of the conclusion's
-- (⊢lam's `⊢ty A`, the endpoint premises of ⊢tr/⊢ap/⊢jsub, ⊢conv), so the
-- decoders recurse on the INHABITANT's size: a premise is a strict
-- subterm of the inhabitant.  A row decoder is not recursive itself — it
-- takes the induction hypotheses `IHTy N`/`IHTm N` for every inhabitant
-- below the bound `N`; `JudgeDecode` ties the knot with `Acc` (`Lib/Size`).
--
-- Here: the hypotheses' types, the index conversions a premise needs
-- (the Knot index reduces to the quoted Spec index by the F3 agreements),
-- and the `⊢conv` row — ONE row, the same at every term head (`TCVat`).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
module DirectedHoTT.Examples.Knot.JudgeDecodeBase (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) (𝓃 : ℕ) where



open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst; Σ; _,_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax hiding ( Fin )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
-- ★ the ENCODED judgement is the one at the bound 𝓃 (PLAN-REF K4); the
--   ambient typing of Knot terms stays at the signature's size
import DirectedHoTT.Spec.Typing 𝒮 𝓃 as ᴺ
open ᴺ using () renaming ( _⊢_∷_ to _⊢ᴺ_∷_; _⊢ty_ to _⊢tyᴺ_ )
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( red→≅ᵀ; ⟶ᵀ*-El; ⟶*-dpayᶜ; ⟶ᵀ*-IMu; ⟶*-pairˡ; ⟶*-pairʳ; ⟶*-trans )
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢-cast; wk-cancel-tm )
open import DirectedHoTT.Metatheory.LogicalRelation 𝒮 using ( IsNormal )
open import DirectedHoTT.Metatheory.Canonicity 𝒮 wf using ( sz )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Cons; []; _∷_; conₗ; v₀; v₁; v₂; v₃; v₄; _,ₚ_ )
open import DirectedHoTT.Lib.NatNum 𝒮 (Defs.size 𝒮) using ( num )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
open import DirectedHoTT.Lib.SynRed 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( mono-by; σₗ; _∷ʳ_; []ʳ )
open import DirectedHoTT.Lib.Decode 𝒮 wf
open import DirectedHoTT.Lib.Size 𝒮 wf using ( _<_; <ˡ; <ʳ )
open import DirectedHoTT.Examples.Knot.Terms 𝒮 wf
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( quoteCtx; El-⌜Ty⌝ )
open import DirectedHoTT.Examples.Knot.Unquote 𝒮 wf using ( hdTm; pfTm; quote-hdTm; unqTy )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( JT; tyIx; tmIx )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( w1 )
open import DirectedHoTT.Examples.Knot.Judge 𝒮 wf core using ( D⊢ )
open import DirectedHoTT.Examples.Knot.JudgeConv 𝒮 wf core using ( TCV; TCV-sub; TCVat )
open import DirectedHoTT.Examples.Knot.Conv 𝒮 wf core using ( ⌜≅ᵀ⌝; ⌜≅ᵀ⌝-sub; El-⌜≅ᵀ⌝; K≅ᵀ; module ≅ᵀF )
open import DirectedHoTT.Examples.Knot.QSig 𝒮 wf using ( sigT )
open import DirectedHoTT.Examples.Knot.QuoteSig 𝒮 wf using ( q𝒮; tN )
open import DirectedHoTT.Examples.Knot.ConvDecode 𝒮 wf core using ( decConvT )

------------------------------------------------------------------------
-- 1. The induction hypotheses: every inhabitant below `N` decodes.
------------------------------------------------------------------------

IHTy : ℕ → Set
IHTy N = (Γ : Ctx) (A : RTy ⌊ Γ ⌋) {r : RTm ε} → sz r < N →
         ◇ ⊢ r ∷ IMu JT (D⊢ (tN 𝓃)) (tyIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteTy A)) → IsNormal r → Γ ⊢tyᴺ A

IHTm : ℕ → Set
IHTm N = (Γ : Ctx) (t : RTm ⌊ Γ ⌋) (A : RTy ⌊ Γ ⌋) {r : RTm ε} → sz r < N →
         ◇ ⊢ r ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteTm t) (quoteTy A)) → IsNormal r → Γ ⊢ᴺ t ∷ A

------------------------------------------------------------------------
-- 2. A premise's Knot index reduces to the quoted Spec index (F3).
------------------------------------------------------------------------

-- tmIx j g t A = pair (pair (tag 1) j) (pair t (pair g A))
tmIx≅ : {j g g' t t' A A' : RTm ε} → g ⟶* g' → t ⟶* t' → A ⟶* A' →
        IMu JT (D⊢ (tN 𝓃)) (tmIx j g t A) ≅ᵀ IMu JT (D⊢ (tN 𝓃)) (tmIx j g' t' A')
tmIx≅ rg rt rA = red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-trans (⟶*-pairˡ rt) (⟶*-pairʳ (⟶*-trans (⟶*-pairˡ rg) (⟶*-pairʳ rA))))))

-- tyIx j g A = pair (pair (tag 0) j) (pair A (pair g unit))
tyIx≅ : {j g g' A A' : RTm ε} → g ⟶* g' → A ⟶* A' →
        IMu JT (D⊢ (tN 𝓃)) (tyIx j g A) ≅ᵀ IMu JT (D⊢ (tN 𝓃)) (tyIx j g' A')
tyIx≅ rg rA = red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-trans (⟶*-pairˡ rA) (⟶*-pairʳ (⟶*-pairˡ rg)))))

-- a numeral is a quoted number
num-quoteℕ : (m : ℕ) → num {ε} m ≡ quoteℕ m
num-quoteℕ zero    = refl
num-quoteℕ (suc m) = cong nsuc (num-quoteℕ m)

------------------------------------------------------------------------
-- 3. ★ The `⊢conv` row, at every term head: `(A₀ , r , e)` — a type, a
--    typing at it, a conversion to the target.
------------------------------------------------------------------------

private
  cv2-cong : (J J' G G' T T' A : RTm ε) (C C' : RTm ε) → J ≡ J' → G ≡ G' → T ≡ T' → C ≡ C' →
             dρ (tmIx J G T A) (dσ C (lam dι)) ≡ dρ (tmIx J' G' T' A) (dσ C' (lam dι))
  cv2-cong J J' G G' T T' A C C' refl refl refl refl = refl

-- at a head given by its tag and payload (`quoteTm t ≡ conₗ k pf`), so a
-- generic dispatcher at an abstract former can use it
dconvAt : {N : ℕ} → IHTm N → (Γ : Ctx) (t : RTm ⌊ Γ ⌋) (A : RTy ⌊ Γ ⌋) (k : ℕ) (pf : RTm ε) → quoteTm t ≡ conₗ k pf →
          {q : RTm ε} → sz q < N →
          ◇ ⊢ q ∷ El (dpay JT (D⊢ (tN 𝓃)) ⌜ TCVat k (tN 𝓃) (dep ⌊ Γ ⌋) pf (pair (quoteCtx Γ) (quoteTy A)) ⌝ᵗ) → IsNormal q →
          Γ ⊢ᴺ t ∷ A
dconvAt {N} ih Γ t A k pf eT {q} hq dq nq =
  pay-σ (⊢conv dq (red→≅ᵀ (⟶ᵀ*-El (⟶*-dpayᶜ R)))) done nq
  ▷ λ { (a , (b , (eq , ((da , db) , (na , nb))))) →
  unqTy {Γ = ⌊ Γ ⌋} (⊢conv da (credᵀ El-⌜Ty⌝)) na
  ▷ λ { (A₀ , eqA) →
  pay-ρ (⊢-cast (cong (λ Z → El (dpay JT (D⊢ (tN 𝓃)) Z)) (EQ a)) (⊢conv db (red→≅ᵀ (⟶ᵀ*-El (⟶*-dpayᶜ (step (β _ a) done)))))) done nb
  ▷ λ { (r , (b' , (eq' , ((dr , db') , (nr , nb'))))) →
  pay-σ db' done nb'
  ▷ λ { (e , (_ , (_ , ((de , _) , (ne , _))))) →
  ᴺ.⊢conv (ih Γ t A₀ (<ˡ eq' (<ʳ eq hq))
           (subst (λ z → ◇ ⊢ r ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx j g z (quoteTy A₀))) (sym eT)
             (subst (λ z → ◇ ⊢ r ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx j g T z)) eqA dr)) nr)
        (decConvT A₀ A (subst (λ z → ◇ ⊢ e ∷ K≅ᵀ q𝒮 j z X) eqA
                         (⊢conv (⊢conv de El-⌜≅ᵀ⌝) (red→≅ᵀ (≅ᵀF.KF-⟶ᵀ* (step (βfst q𝒮 (num 𝓃)) done))))) ne) } } } }
  where
    j g T X c : RTm ε
    j = dep ⌊ Γ ⌋
    g = quoteCtx Γ
    T = conₗ k pf
    X = quoteTy A
    c = pair g X
    R : ⌜ TCV (tN 𝓃) j (fst c) T (snd c) ⌝ᵗ ⟶* ⌜ TCV (tN 𝓃) j g T X ⌝ᵗ
    R = mono-by {Δ = ε} {n = 5} {as = (tN 𝓃) ∷ j ∷ fst c ∷ T ∷ snd c ∷ []} {as' = (tN 𝓃) ∷ j ∷ g ∷ T ∷ X ∷ []}
          ⌜ TCV v₀ v₁ v₂ v₃ v₄ ⌝ᵗ
          (TCV-sub (σₗ ((tN 𝓃) ∷ j ∷ fst c ∷ T ∷ snd c ∷ [])) v₀ v₁ v₂ v₃ v₄)
          (TCV-sub (σₗ ((tN 𝓃) ∷ j ∷ g ∷ T ∷ X ∷ [])) v₀ v₁ v₂ v₃ v₄)
          (done ∷ʳ done ∷ʳ step (βfst g X) done ∷ʳ done ∷ʳ step (βsnd g X) done ∷ʳ []ʳ)
    EQ : (a : RTm ε) → subTm (single a) ⌜ tρ (tmIx (w1 j) (w1 g) (w1 T) v₀) (tσ (⌜≅ᵀ⌝ (sigT (w1 (tN 𝓃))) (w1 j) v₀ (w1 X)) tι) ⌝ᵗ
                       ≡ ⌜ tρ (tmIx j g T a) (tσ (⌜≅ᵀ⌝ (sigT (tN 𝓃)) j a X) tι) ⌝ᵗ
    EQ a = cv2-cong _ _ _ _ _ _ a _ _ (wk-cancel-tm a j) (wk-cancel-tm a g) (wk-cancel-tm a T)
             (trans (⌜≅ᵀ⌝-sub (single a) (sigT (w1 (tN 𝓃))) (w1 j) v₀ (w1 X))
                    (cong₃ (λ q x y → ⌜≅ᵀ⌝ (sigT q) x a y) (wk-cancel-tm a (tN 𝓃)) (wk-cancel-tm a j) (wk-cancel-tm a X)))


dconv : {N : ℕ} → IHTm N → (Γ : Ctx) (t : RTm ⌊ Γ ⌋) (A : RTy ⌊ Γ ⌋) {q : RTm ε} → sz q < N →
        ◇ ⊢ q ∷ El (dpay JT (D⊢ (tN 𝓃)) ⌜ TCVat (hdTm t) (tN 𝓃) (dep ⌊ Γ ⌋) (pfTm t) (pair (quoteCtx Γ) (quoteTy A)) ⌝ᵗ) → IsNormal q →
        Γ ⊢ᴺ t ∷ A
dconv ih Γ t A = dconvAt ih Γ t A (hdTm t) (pfTm t) (quote-hdTm t)