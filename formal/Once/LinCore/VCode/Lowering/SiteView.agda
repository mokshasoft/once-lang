-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Lowering.SiteView — plan 0.159 arm 3 (foldl) B: ★ AN ACCUMULATOR SITE THAT IS ON, SEEN WHOLE.
-- Where `Lowering.siteOn?` holds after an `unpair` (the views `CaV`, `SgV`, `PoV` each at their site's case), the code
-- is `call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c`: κ a fold's key whose block returns a closure `Fn many g B R` over the
-- environment `E`, B the accumulator below the list, `c` what follows the closure's answer; κ has an entry
-- (`accFn₀`). What the site's landing (`Sim.Base.AccSite`) reads.
------------------------------------------------------------------------

open import Data.Nat using (ℕ)
open import Data.List using (List; _∷_)
open import Data.Maybe.Base using (just; is-just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Bool.Base using (Bool; true; false)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Lowering.SiteView
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (LTy; Fn; many)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; call; pair; oncify; icall; Key; bsig; BSig; _⊳_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; module In; allK; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.Lower fmt bw using (idx)

module SV (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (accFn₀; CaV; ca-k; ca-o; caV; SgV; sg-j; sg-o; sgV; PoV; po-k; po-o; poV; siteOnA; siteOnB; siteOnC; siteOn?)
  open In U using (CIn)

  -- ★ the site, whole
  data SiteK : ∀ {Es A B S T} (k : Codeᴵ (Es ∣ A ∷ B ∷ S) T) → CIn k → Set where
    sk : ∀ {Es E X g B R S T} (κ : Key (bsig (just E) X (Fn many g B R))) (c : Codeᴵ (E ∷ Es ∣ R ∷ S) T)
           (ev : CIn (call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c))
       → is-just (accFn₀ κ) ≡ true → SiteK (call κ ⨾ pair ⨾ oncify ⨾ icall ⨾ c) ev

  siteC : ∀ {Es E X C B S T} (κ : Key (bsig (just E) X C)) (c : Codeᴵ (E ∷ Es ∣ C ∷ B ∷ S) T) (ev : CIn (call κ ⨾ c))
          (v : PoV c) → siteOnC (idx (proj₁ ev)) κ c v ≡ true → SiteK (call κ ⨾ c) ev
  siteC κ _ ev (po-k c) e = sk κ c ev e
  siteC κ c ev po-o     ()

  siteB : ∀ {Es B S T σ} (κ : Key σ) (c : Codeᴵ (BSig.top σ ⊳ Es ∣ BSig.cod σ ∷ B ∷ S) T) (ev : CIn (call κ ⨾ c))
          (v : SgV σ) → siteOnB κ (proj₁ ev) c v ≡ true → SiteK (call κ ⨾ c) ev
  siteB κ c ev (sg-j E X C) e = siteC κ c ev (poV c) e
  siteB κ c ev sg-o         ()

  siteA : ∀ {Es A B S T} (k : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (ev : CIn k) (v : CaV k) → siteOnA k ev v ≡ true → SiteK k ev
  siteA _ ev (ca-k {σ = s} κ c) e = siteB κ c ev (sgV s) e
  siteA k ev ca-o               ()

  -- ★ a site on is the site, whole
  site-inv : ∀ {Es A B S T} (k : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (ev : CIn k) → siteOn? k ev ≡ true → SiteK k ev
  site-inv k ev e = siteA k ev (caV k) e
