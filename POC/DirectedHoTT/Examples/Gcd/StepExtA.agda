-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — gcd's `StepExt`, DISCHARGED: a CUSTOMER of
-- `Gcd/Splits`.
--
-- ★ 2026-12-02: the three-`natrec` assembly (split motives, splits 3/2/1,
--   the two boundary conversions) moved to `Gcd/Splits`, shared with
--   `Gcd/IndG`.  What is left here is what is specific to `StepExt`: the
--   split-motive former `eqM` (= `eqG`, ignoring the arguments), its laws,
--   split 3's motive, and the four leaves (`StepExt`, `StepExtL`,
--   `StepExtLs`).  The history of this module (seven modules merged
--   2026-08-21; split for the copying collector 2026-08-17) is in git.
--
-- ⚠⚠ THIS MODULE NEEDS THE COMPACTING COLLECTOR.  Check it with
--
--       ./check.sh DirectedHoTT/Examples/Gcd/StepExtA.agda +RTS -c -RTS
--
--   (`sweep.sh` greps that phrase from these first 40 lines and uses
--    `-A64m -c` on the FIRST attempt.)
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _∋_∷_; _▹_; here; nrs; single; there; wk-single; ⌊_⌋; ◇ )
module DirectedHoTT.Examples.Gcd.StepExtA where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Spec.Syntax using ( ∅ᴷ )
open import DirectedHoTT.Examples.Gcd.StepExt public
open import DirectedHoTT.Examples.Gcd.StepExtE public
open import DirectedHoTT.Prelude using ( _≡_; refl; trans; cong; cong₂; sym )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; El; Hom; Nat; Π; Id; RTm; var; nzero; nsuc; natrec; lam; app; pair; fst; snd; ⌜Nat⌝; Ren; renTm; renTy; Sub; subTm; subTy; extR; extS; Id-cong₃; subTy-renTy; renTy-subTy; subTy-cong )
open Lib0.Spec-Typing
  using ( _⊢_∷_; _⊢ty_; ⊢var; ⊢lam; ⊢app; ⊢nsuc; ⊢natrec; ⊢fst; ⊢snd; ⊢nzero
        ; ⊢idrefl; natrec-zero; natrec-suc; ⊢conv; _≅ᵀ_; csymᵀ; ty-Nat; ty-Hom
        ; ty-El; ty-Π; ty-Id; ⊢⌜Nat⌝; _⟶_; _⟶*_; done; step; β; ξ-appˡ )
open Lib0.Metatheory-TySub
  using ( ⊢wk; ⊢-cast; ∋-cast; Ren⊢; Ren⊢-ext; ren-ty; ren-lemma; ⊢[] )
open Lib0.Lib-Amrec
  using ( Prv; prv; prvTm; prvOk; StepExt; StepPW; wR; renren; renTy-idR
        ; subrenTy; aIHTat-ren; aIHTat-sub; idOfRed )
open Lib0.Lib-Wk using ( w; sub-w; sub-w²; sub-w³; ren-w )
open Lib0.Lib-Pair using ( PairT; ⊢PairT; asP )
open Lib0.Metatheory-RedCong using ( ⟶*-trans; ⟶*-appˡ; ⟶*-ren )
open Lib0.Metatheory-RedCong using ( _⟶ᵀ*_; stepᵀ; doneᵀ; red→≅ᵀ; ⟶ᵀ*-trans; ⟶ᵀ*-Πʳ; ⟶ᵀ*-Idˡ; ⟶ᵀ*-Idʳ )
open import DirectedHoTT.Examples.Gcd.Step
  using ( gcdStp; gcdBody; msr; ⊢msr; gcdIH; ⊢gcdIH; gcdG; ⊢gcdG
        ; G1; ⊢G1; G1z; ⊢G1z; gcdInn1; ⊢gcdInn1; ⊢gcdBody
        ; G2; ⊢G2; G2z; ⊢G2z; gcdInn2; ⊢gcdInn2
        ; G3; ⊢G3; G3z; ⊢G3z; G3s; ⊢G3s; PAIRᶻ; ⊢PAIRᶻ; CERTᶻ; ⊢CERTᶻ
        ; PAIRˢ; ⊢PAIRˢ; CERTˢ; ⊢CERTˢ )
open Lib0.Lib-Nat using ( plusTm; ⊢plus )
open Lib0.Lib-Monus using ( monusTm; ⊢monus )
open Lib0.Lib-Amrec using ( prv-cast )
open import DirectedHoTT.Examples.Gcd.Splits using ( module Shape )

-- the split-motive former: `StepExt`'s property does not look at the
-- arguments `u₁`/`u₂` (it compares two IHs, not a predicate on the result)
eqM : {Γ : Cx} (μx f u₁ u₂ : RTm Γ) → RTy Γ
eqM μx f _ _ = eqG μx f

open Shape eqM using ( Customer; module Assemble; Θ₃ˢ; μAB )

-- ⚠ EVERY implicit of `⊢eqG` and `⊢natrec-var` PINNED: they occur only
--   under `w`/`renTm`/`subTy`, FUNCTIONS on the generic syntax.
⊢M₃ : {Γ : Ctx} → (Θ₃ˢ Γ ▹ Nat) ⊢ty M₃
⊢M₃ = ⊢eqG {μx = μ₃} {f = f₃} (⊢plus (⊢nsuc (⊢var (there (there here))))
                  (⊢nsuc (⊢var (there (there (there (there here)))))))
           (⊢natrec-var {M = G3} {z = G3z} {s = G3s} ⊢G3 ⊢G3z ⊢G3s)

customer : Customer
customer = record
  { ⊢Mot    = λ {_} {μx} {f} dμ df _ _ → ⊢eqG {μx = μx} {f = f} dμ df
  ; Mot-sub = λ {_} {_} {σ} μ f _ _ → eqG-sub {σ = σ} μ f
  ; Mot-red = λ {_} {μ} r → eqG-red {μ = μ} r
  ; M₃      = M₃
  ; ⊢M₃     = ⊢M₃
    -- split 3's motive IS `eqM`'s: back to the `Mot` form by one cast
  ; close₃  = prv-cast (eqG-sub {σ = single μAB} μ₃ f₃)
  ; leaf₁z  = leaf₁z
  ; leaf₂z  = leaf₂z
  ; leaf₃z  = leaf₃z
  ; leaf₃s  = leaf₃s
  }

gcdExt : {Γ : Ctx} → Prv (Γ ▹ PairT) (eqG msr gcdBody)
gcdExt = Assemble.ind customer

gcdStepExt : {Δ : Ctx} → StepExt Δ PairT ⌜Nat⌝ msr gcdStp
gcdStepExt hρ a ih₁ ih₂ da d₁ d₂ pw =
  idOfRed (red-β a ih₁) (red-β a ih₂)
          (prv _ (eqGElim (⊢-cast (eqG-sub {σ = single a} msr gcdBody)
                                  (⊢[] (prvOk gcdExt) da)) d₁ d₂
                          (prvOk (pwIntro (⊢plus (⊢fst da) (⊢snd da)) pw))))
