-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★ THE REDUCTION JUDGEMENT IS FAITHFUL (PLAN-FAITHFUL
-- F5; stage E1, SPIKE-GENERIC-SYNTAX §7.5): every Spec reduction, at either
-- sort, maps to a Knot inhabitant AT THE QUOTED JUDGEMENT.
--
-- The Spec's relation has two rules: a contraction (`⟶head`, encoded by
-- the generated `RedCompAgree.enHead`, one clause per contraction) and a
-- congruence (`⟶cong`, encoded HERE, once): the step's position
-- (`BindPos.At`, carrying the encoded field step) is the ξ row's field, and
-- `Red.conXi` is its constructor.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.RedAgree (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; cong; Σ; _,_; inj₁; inj₂ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open G using ( _,ᶠ_ )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( red→≅ᵀ; ⟶ᵀ*-IMu; ⟶ᵀ*-Idʳ; ⟶*-pairʳ; ⟶*-pairˡ; ⟶*-con )
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢-cast )
open import DirectedHoTT.Metatheory.BindPos using ( At; at; shift; fhere; getF; setF )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( K )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK )
open import DirectedHoTT.Examples.Knot.Terms 𝒮 wf using ( quoteTm; quoteTy )
open import DirectedHoTT.Examples.Knot.Quote 𝒮 wf using ( dep; dep-⋯; ⊢dep'; quoteᴷ; quoteᴷᶠ; ⊢quoteᴷ; ⊢quoteᴷᶠ )
open import DirectedHoTT.Examples.Knot.QuoteSig 𝒮 wf using ( q𝒮; ⊢q𝒮 )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( ⊢⌜S⌝; toS )
open import DirectedHoTT.Examples.Knot.Red 𝒮 wf core using ( KR; K⟶; K⟶ᵀ; conXi )
open import DirectedHoTT.Examples.Knot.XiDecode 𝒮 wf core using ( fldAt-q; setAt-q )
open import DirectedHoTT.Examples.Knot.RedCompAgree 𝒮 wf core using ( enHead )

-- a reduction, encoded: the Knot inhabitant at the quoted judgement
Enc : ∀ {s Γ} → G.Tm KBSig s Γ → G.Tm KBSig s Γ → Set
Enc {s} {Γ} t u = {Θ : Ctx} → Σ (RTm ⌊ Θ ⌋) (λ k → Θ ⊢ k ∷ KR s q𝒮 (dep Γ) (quoteᴷ t) (quoteᴷ u))

-- ★ a step at one position IS its ξ row: the field's step, the reduct, refl
enAt : ∀ {s} (c : KCon s) {Γ : Cx} (xs ys : G.⟦_⟧ KBSig (kfields c) Γ) → At Enc (kfields c) xs ys →
       Enc (G.node c xs) (G.node c ys)
enAt {s} c {Γ} xs _ (at {s = s'} {b = b} i {y = y} en refl) {Θ} =
  _ , conXi c i ⊢q𝒮 (⊢dep' Γ) (⊢quoteᴷᶠ (kfields c) xs) dX de dr dw
  where
    X = quoteᴷ (G.node c (setF i xs y)) {⌊ Θ ⌋}
    dX : Θ ⊢ X ∷ K (srtK s) (dep Γ)
    dX = ⊢quoteᴷ (G.node c (setF i xs y))
    de = ⊢-cast (cong (K (srtK s')) (dep-⋯ Γ b)) (⊢quoteᴷ y)
    dr = ⊢conv (⊢-cast (cong (λ d → KR s' q𝒮 d (quoteᴷ (getF i xs)) (quoteᴷ y)) (dep-⋯ Γ b)) (Σ.snd en))
               (csymᵀ (red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-pairˡ (fldAt-q i xs done))))))
    dw = ⊢conv (⊢conv (⊢idrefl (⊢⌜S⌝ s (⊢dep' Γ)) (toS s dX))
                      (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idʳ (⟶*-con (⟶*-pairʳ (setAt-q i xs y done done)))))))
               (csymᵀ (credᵀ (El-⌜Id⌝ _ _ _)))

-- ★ THE ENCODER, both rules, both sorts
enR : ∀ {s Γ} {t u : G.Tm KBSig s Γ} → t ⟶ᴳ u → Enc t u
enS : ∀ fs {Γ} {xs ys : G.⟦_⟧ KBSig fs Γ} → RedK.Step fs xs ys → At Enc fs xs ys

enR (RedK.⟶head r)                              = enHead r
enR (RedK.⟶cong {c = c} {xs = xs} {ys = ys} st) = enAt c xs ys (enS (kfields c) st)

enS (G.fld _ zero ∷ fs)                {xs = _ ,ᶠ _} (inj₁ (r , refl)) = at fhere (enR r) refl
enS (G.fld _ (suc zero) ∷ fs)          {xs = _ ,ᶠ _} (inj₁ (r , refl)) = at fhere (enR r) refl
enS (G.fld _ (suc (suc zero)) ∷ fs)    {xs = _ ,ᶠ _} (inj₁ (r , refl)) = at fhere (enR r) refl
enS (G.fld _ (suc (suc (suc _))) ∷ fs) {xs = _ ,ᶠ _} (inj₁ (r , refl)) = at fhere (enR r) refl
enS (G.fld _ zero ∷ fs)                {xs = _ ,ᶠ _} {_ ,ᶠ _} (inj₂ (refl , st)) = shift refl (enS fs st)
enS (G.fld _ (suc zero) ∷ fs)          {xs = _ ,ᶠ _} {_ ,ᶠ _} (inj₂ (refl , st)) = shift refl (enS fs st)
enS (G.fld _ (suc (suc zero)) ∷ fs)    {xs = _ ,ᶠ _} {_ ,ᶠ _} (inj₂ (refl , st)) = shift refl (enS fs st)
enS (G.fld _ (suc (suc (suc _))) ∷ fs) {xs = _ ,ᶠ _} {_ ,ᶠ _} (inj₂ (refl , st)) = shift refl (enS fs st)
enS (G.fnat ∷ fs)                      {xs = _ ,ᶠ _} {_ ,ᶠ _} (refl , st)        = shift refl (enS fs st)

-- the two sorts, by their old names
enRed : {Γ : Cx} {t u : RTm Γ} → t ⟶ u → {Θ : Ctx} → Σ (RTm ⌊ Θ ⌋) (λ c → Θ ⊢ c ∷ K⟶ q𝒮 (dep Γ) (quoteTm t) (quoteTm u))
enRed r = enR r

enRedT : {Γ : Cx} {A B : RTy Γ} → A ⟶ᵀ B → {Θ : Ctx} → Σ (RTm ⌊ Θ ⌋) (λ c → Θ ⊢ c ∷ K⟶ᵀ q𝒮 (dep Γ) (quoteTy A) (quoteTy B))
enRedT r = enR r
