-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepIn — plan 0.159 R2b (D730): ★ A NODE BUILT IN A TAGGED
-- CELL (`lIn`, `lay-cell`) on the machine and in the base relation. The
-- lowering allocates the counter's block (`valloc`) and stores the layer's
-- words into it (`stN`). The image's node takes the fresh id `j = (szμ F, n)`,
-- held by nothing yet (`InvH.i-above`); the placement grows by `j ↦ next`
-- (`ext`). Every held value keeps its place (`VOff.all-held`) and lies below
-- the counter (`VFresh.fresh-held`), so it keeps its words across the grown
-- allocator (`VGrow`) and the store into the new block (`VFrame`), and the
-- grown placement stays one-to-one on what is held after.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁)
open import Data.Bool using (false)
open import Data.Empty using (⊥; ⊥-elim)
open import Function using (case_of_)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VStepIn
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; LTy; μt; LF∙; lIn)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI)
open import Once.LinCore.ImageSim fmt ans bw using (done)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; mmu; wsz; Id; _≟ᵢ_; szμ)
open import Once.LinCore.Events fmt ans bw using (cnt; δ; δ-same; δ-≢)
open import Once.LinCore.HeldI fmt ans bw using (InvH; module InvH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.VCode fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowAt fmt bw
open import Once.LinCore.VOff fmt ans bw using (Inj)
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VLoad
import Once.LinCore.VFrame
import Once.LinCore.VFrameKR
import Once.LinCore.VOff
import Once.LinCore.VGrow
import Once.LinCore.VFresh

-- the placement grown at `j`
private
  extD : (Id → ℕ) → ℕ → (i : Id) → ∀ {j} → Dec (i ≡ j) → ℕ
  extD θ x i (yes _) = x
  extD θ x i (no _)  = θ i

ext : (Id → ℕ) → Id → ℕ → Id → ℕ
ext θ j x i = extD θ x i (i ≟ᵢ j)

private
  ext-yesD : ∀ θ x j (d : Dec (j ≡ j)) → extD θ x j d ≡ x
  ext-yesD θ x j (yes _) = refl
  ext-yesD θ x j (no ne) = ⊥-elim (ne refl)

  ext-noD : ∀ θ x i {j} → ¬ i ≡ j → (d : Dec (i ≡ j)) → extD θ x i d ≡ θ i
  ext-noD θ x i ne (yes e) = ⊥-elim (ne e)
  ext-noD θ x i ne (no _)  = refl

ext-yes : ∀ θ j x → ext θ j x j ≡ x
ext-yes θ j x = ext-yesD θ x j (j ≟ᵢ j)

ext-no : ∀ θ j x i → ¬ i ≡ j → ext θ j x i ≡ θ i
ext-no θ j x i ne = ext-noD θ x i ne (i ≟ᵢ j)

-- ★ the grown placement one-to-one on the held ids and `j`, when the held ids lie below `x`
ext-inj : ∀ {θ : Id → ℕ} {h} j x → Inj θ h → (∀ i → 1 ≤ h i → 1 ≤ θ i → θ i < x)
        → Inj (ext θ j x) (λ i → h i + δ j i)
ext-inj {θ} {h} j x inj fr a b ha hb pa e = go (a ≟ᵢ j) (b ≟ᵢ j)
  where
    held : ∀ c → ¬ c ≡ j → 1 ≤ h c + δ j c → 1 ≤ h c
    held c ne p = subst (1 ≤_) (trans (cong (h c +_) (δ-≢ (λ q → ne (sym q)))) (Data.Nat.Properties.+-identityʳ (h c))) p
    below : ∀ c → ¬ c ≡ j → 1 ≤ h c + δ j c → ext θ j x c ≡ x → 1 ≤ x → ⊥
    below c ne p q px =
      let θc = trans (sym (ext-no θ j x c ne)) q
      in Data.Nat.Properties.<-irrefl θc (fr c (held c ne p) (subst (1 ≤_) (sym θc) px))
    atj : ∀ c → c ≡ j → ext θ j x c ≡ x
    atj c q = subst (λ y → ext θ j x y ≡ x) (sym q) (ext-yes θ j x)
    go : Dec (a ≡ j) → Dec (b ≡ j) → a ≡ b
    go (yes p) (yes q) = trans p (sym q)
    go (yes p) (no q)  = ⊥-elim (below b q hb (trans (sym e) (atj a p)) (subst (1 ≤_) (atj a p) pa))
    go (no p)  (yes q) = ⊥-elim (below a p ha (trans e (atj b q)) (subst (1 ≤_) (trans e (atj b q)) pa))
    go (no p)  (no q)  = inj a b (held a p ha) (held b q hb) (subst (1 ≤_) (ext-no θ j x a p) pa)
                             (trans (sym (ext-no θ j x a p)) (trans e (ext-no θ j x b q)))
