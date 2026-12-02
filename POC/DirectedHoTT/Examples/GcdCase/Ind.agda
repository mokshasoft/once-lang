-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — `IndStep` for gcd's `caseNat` step, GENERIC IN THE
-- MOTIVE (PLAN-CASE port; `Gcd/IndG`'s `Motive` record, both instances).
--
-- ★ THE PROOF FOLLOWS THE PROGRAM: three nested `caseNat-ind`s whose four
--   leaves are the customer's four leaves (`leaf-b0`, `leaf-a0`, `leaf-le`,
--   `leaf-gt`), each moved from the split carrier (`suc a'`, `suc b'`) to the
--   IH's frame (`fst x`, `snd x`) along the branch's EVIDENCE.  Against
--   `Gcd/IndG`'s plumbing + `Gcd/Splits`: no split motives, no `Π (IdN …)`
--   premise on split 3, no deep-leaf adaptation at depth 10.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; single; wk-single; ⌊_⌋ )
module DirectedHoTT.Examples.GcdCase.Ind where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; El; Nat; U; var; lam; app; fst; snd; nzero; nsuc; jsub; ⌜Nat⌝
        ; renTm; subTm; extR; extS; Ren; renTm-renTm; subTm-renTm )
open Lib0.Spec-Typing
  using ( _⊢_∷_; ⊢var; ⊢lam; ⊢fst; ⊢snd; ⊢nsuc; ⊢nzero; ⊢conv; csymᵀ; ty-El; ⊢⌜Nat⌝; ⊢jsub
        ; _⟶*_; step; done; β; βfst; βsnd; ξ-appˡ )
open Lib0.Metatheory-TySub using ( ⊢wk; ⊢-cast; ⊢[]; ren-lemma; Ren⊢-ext )
open Lib0.Lib-Wk using ( w; wᶠ; cong₃ )
open Lib0.Lib-Pair using ( PairT; asN )
open Lib0.Lib-Strong using ( natAsEl )
open Lib0.Lib-Nat using ( plusTm; ⊢plus )
open Lib0.Lib-Monus using ( monusTm; ⊢monus )
open Lib0.Lib-ArithComm using ( IdN; symN; ⊢symN )
open Lib0.Lib-Amrec using ( Prv; prv; prvOk; prv-cast )
open Lib0.Lib-AmrecInd using ( IndStep )
open Lib0.Lib-Case using ( caseNat; ⊢caseNat; caseNat-sub )
open Lib0.Lib-CaseInd using ( module Ind )
open import DirectedHoTT.Examples.Gcd.Step using ( msr; ⊢msr; gcdIH; ⊢gcdIH )
open import DirectedHoTT.Examples.Gcd.StepExt using ( gcdIH-w )
open import DirectedHoTT.Examples.Gcd.IndG using ( Motive; module Plumb )
open import DirectedHoTT.Examples.GcdCase.Step
  using ( gcdStpC; gcdBodyC; Z1; S1; Z2; S2; Z3; S3
        ; leY; ⊢leY; certLe; ⊢certLe; leCall; ⊢leCall
        ; gtY; ⊢gtY; certGt; ⊢certGt; gtCall; ⊢gtCall )
open import DirectedHoTT.Examples.GcdCase.Ext using ( gcdStpC-ren )

module PlumbC (M : Motive) where

  open Motive M
  open Plumb M using ( indPWT; ⊢indPWT; indPWIntro; indPWElim; indG; indG-sub; indGElim
                     ; PC-conv; PC-convU; gP; PAtR-P; indPWT-w )

  ----------------------------------------------------------------------
  -- ★ MOVING A `PC` SLOT ALONG AN `IdN` — one transport each.
  ----------------------------------------------------------------------

  trPC₁ : {Δ : Ctx} {u₁ u₁' u₂ v p t : RTm ⌊ Δ ⌋} →
          Δ ⊢ u₁ ∷ Nat → Δ ⊢ u₁' ∷ Nat → Δ ⊢ u₂ ∷ Nat → Δ ⊢ v ∷ Nat →
          Δ ⊢ p ∷ IdN u₁ u₁' → Δ ⊢ t ∷ El (PC u₁ u₂ v) →
          Δ ⊢ jsub (PC (var vz) (w u₂) (w v)) p t ∷ El (PC u₁' u₂ v)
  trPC₁ {Δ} {u₂ = u₂} {v = v} du₁ du₁' du₂ dv dp dt =
    ⊢-cast (cong El (at _))
      (⊢jsub (⊢PC (asN (⊢var here)) (⊢wk du₂) (⊢wk dv)) (natAsEl du₁) (natAsEl du₁') dp
             (⊢-cast (cong El (sym (at _))) dt))
    where
      at : (u : RTm ⌊ Δ ⌋) → subTm (single u) (PC (var vz) (w u₂) (w v)) ≡ PC u u₂ v
      at u = trans (PC-sub (var vz) (w u₂) (w v)) (cong₃ PC refl (wk-single {v = u} u₂) (wk-single {v = u} v))

  trPC₂ : {Δ : Ctx} {u₁ u₂ u₂' v p t : RTm ⌊ Δ ⌋} →
          Δ ⊢ u₁ ∷ Nat → Δ ⊢ u₂ ∷ Nat → Δ ⊢ u₂' ∷ Nat → Δ ⊢ v ∷ Nat →
          Δ ⊢ p ∷ IdN u₂ u₂' → Δ ⊢ t ∷ El (PC u₁ u₂ v) →
          Δ ⊢ jsub (PC (w u₁) (var vz) (w v)) p t ∷ El (PC u₁ u₂' v)
  trPC₂ {Δ} {u₁ = u₁} {v = v} du₁ du₂ du₂' dv dp dt =
    ⊢-cast (cong El (at _))
      (⊢jsub (⊢PC (⊢wk du₁) (asN (⊢var here)) (⊢wk dv)) (natAsEl du₂) (natAsEl du₂') dp
             (⊢-cast (cong El (sym (at _))) dt))
    where
      at : (u : RTm ⌊ Δ ⌋) → subTm (single u) (PC (w u₁) (var vz) (w v)) ≡ PC u₁ u v
      at u = trans (PC-sub (w u₁) (var vz) (w v)) (cong₃ PC (wk-single {v = u} u₁) refl (wk-single {v = u} v))

  ----------------------------------------------------------------------
  -- ★ THE FOUR LEAVES, over variables: the customer's leaf at the split
  --   carrier, moved to `PC (fst x) (snd x) _` along the evidence.
  ----------------------------------------------------------------------

  L-b0 : {Δ : Ctx} {x e : RTm ⌊ Δ ⌋} →
         Δ ⊢ x ∷ PairT → Δ ⊢ e ∷ IdN (snd x) nzero →
         Prv Δ (El (PC (fst x) (snd x) (fst x)))
  L-b0 dx de =
    prv _ (trPC₂ (⊢fst dx) ⊢nzero (⊢snd dx) (⊢fst dx) (⊢symN (⊢snd dx) ⊢nzero de)
                 (prvOk (leaf-b0 (⊢fst dx))))

  L-a0 : {Δ : Ctx} {x b e₁ e₂ : RTm ⌊ Δ ⌋} →
         Δ ⊢ x ∷ PairT → Δ ⊢ b ∷ Nat →
         Δ ⊢ e₁ ∷ IdN (snd x) (nsuc b) → Δ ⊢ e₂ ∷ IdN (fst x) nzero →
         Prv Δ (El (PC (fst x) (snd x) (nsuc b)))
  L-a0 dx db de₁ de₂ =
    prv _ (trPC₂ (⊢fst dx) (⊢nsuc db) (⊢snd dx) (⊢nsuc db) (⊢symN (⊢snd dx) (⊢nsuc db) de₁)
            (trPC₁ ⊢nzero (⊢fst dx) (⊢nsuc db) (⊢nsuc db) (⊢symN (⊢fst dx) ⊢nzero de₂)
                   (prvOk (leaf-a0 db))))

  L-le : {Δ : Ctx} {x a b ih h e₁ e₂ e₃ : RTm ⌊ Δ ⌋} →
         Δ ⊢ x ∷ PairT → Δ ⊢ a ∷ Nat → Δ ⊢ b ∷ Nat →
         Δ ⊢ ih ∷ gcdIH (plusTm (fst x) (snd x)) →
         Δ ⊢ h ∷ indPWT (plusTm (fst x) (snd x)) ih →
         Δ ⊢ e₁ ∷ IdN (snd x) (nsuc b) → Δ ⊢ e₂ ∷ IdN (fst x) (nsuc a) →
         Δ ⊢ e₃ ∷ IdN (monusTm (nsuc a) (nsuc b)) nzero →
         Prv Δ (El (PC (fst x) (snd x) (leCall x a b ih e₁ e₂)))
  L-le {x = x} {a} {b} {ih} {h} {e₁} {e₂} {e₃} dx da db dih dh de₁ de₂ de₃ =
    prv _ (trPC₂ (⊢fst dx) (⊢nsuc db) (⊢snd dx) dv (⊢symN (⊢snd dx) (⊢nsuc db) de₁)
            (trPC₁ (⊢nsuc da) (⊢fst dx) (⊢nsuc db) dv (⊢symN (⊢fst dx) (⊢nsuc da) de₂)
                   (prvOk (leaf-le {a = nsuc a} {b = nsuc b} {v = leCall x a b ih e₁ e₂} {e = e₃}
                                   (⊢nsuc da) (⊢nsuc db) dv de₃ dIH))))
    where
      dv = asN (⊢leCall dx da db dih de₁ de₂)
      dIH = ⊢conv (indPWElim {μ = plusTm (fst x) (snd x)} {i = ih} {h = h}
                             {y = leY a b} {q = certLe x a b e₁ e₂}
                             dh (⊢leY da db) (⊢certLe dx da db de₁ de₂))
                  (PC-convU _ (step (βfst _ _) done) (step (βsnd _ _) done))

  L-gt : {Δ : Ctx} {x a b ih h e₁ e₂ p e₃ : RTm ⌊ Δ ⌋} →
         Δ ⊢ x ∷ PairT → Δ ⊢ a ∷ Nat → Δ ⊢ b ∷ Nat →
         Δ ⊢ ih ∷ gcdIH (plusTm (fst x) (snd x)) →
         Δ ⊢ h ∷ indPWT (plusTm (fst x) (snd x)) ih →
         Δ ⊢ e₁ ∷ IdN (snd x) (nsuc b) → Δ ⊢ e₂ ∷ IdN (fst x) (nsuc a) →
         Δ ⊢ p ∷ Nat → Δ ⊢ e₃ ∷ IdN (monusTm (nsuc a) (nsuc b)) (nsuc p) →
         Prv Δ (El (PC (fst x) (snd x) (gtCall x a b ih e₁ e₂)))
  L-gt {x = x} {a} {b} {ih} {h} {e₁} {e₂} {p} {e₃} dx da db dih dh de₁ de₂ dp de₃ =
    prv _ (trPC₂ (⊢fst dx) (⊢nsuc db) (⊢snd dx) dv (⊢symN (⊢snd dx) (⊢nsuc db) de₁)
            (trPC₁ (⊢nsuc da) (⊢fst dx) (⊢nsuc db) dv (⊢symN (⊢fst dx) (⊢nsuc da) de₂)
                   (prvOk (leaf-gt {a = nsuc a} {b = nsuc b} {v = gtCall x a b ih e₁ e₂} {p = p} {e = e₃}
                                   (⊢nsuc da) (⊢nsuc db) dv dp de₃ dIH))))
    where
      dv = asN (⊢gtCall dx da db dih de₁ de₂)
      dIH = ⊢conv (indPWElim {μ = plusTm (fst x) (snd x)} {i = ih} {h = h}
                             {y = gtY a b} {q = certGt x a b e₁ e₂}
                             dh (⊢gtY da db) (⊢certGt dx da db de₁ de₂))
                  (PC-convU _ (step (βfst _ _) done) (step (βsnd _ _) done))

  ----------------------------------------------------------------------
  -- ★ THE INTERNAL CONTEXT: [0]=h (IndPW) [1]=i (IH) [2]=x.
  ----------------------------------------------------------------------

  Ξ₀ : Ctx → Ctx
  Ξ₀ Γ = ((Γ ▹ PairT) ▹ gcdIH msr) ▹ indPWT (w msr) (var vz)

  f : {Γ : Cx} → RTm (Γ ∙)
  f = lam gcdBodyC

  -- weakening the IndPW hypothesis (`PC` is a parameter: renaming does not
  -- compute through it, `indPWT-w` peels it)
  wkPW : {Δ : Ctx} {B : RTy ⌊ Δ ⌋} {μ i h : RTm ⌊ Δ ⌋} →
         Δ ⊢ h ∷ indPWT μ i → (Δ ▹ B) ⊢ w h ∷ indPWT (w μ) (w i)
  wkPW {μ = μ} {i = i} dh = ⊢-cast (indPWT-w μ i) (⊢wk dh)

  -- a `PC` code over the result, renamed under the result binder
  pcw : {Δ : Cx} (a b : RTm (Δ ∙)) → wᶠ (PC a b (var vz)) ≡ PC (wᶠ a) (wᶠ b) (var vz)
  pcw a b = PC-ren {ρ = extR vs} a b (var vz)

  pcw² : {Δ : Cx} (a b : RTm (Δ ∙)) →
         wᶠ (wᶠ (PC a b (var vz))) ≡ PC (wᶠ (wᶠ a)) (wᶠ (wᶠ b)) (var vz)
  pcw² a b = trans (cong wᶠ (pcw a b)) (pcw (wᶠ a) (wᶠ b))

  -- … and instantiated at a result `t`
  pcAt : {Δ : Cx} (a b : RTm (Δ ∙)) (t : RTm Δ) →
         subTm (single t) (PC a b (var vz)) ≡ PC (subTm (single t) a) (subTm (single t) b) t
  pcAt a b t = PC-sub a b (var vz)

  module _ {Γ : Ctx} where

    w⁵ : RTm ⌊ Ξ₀ Γ ⌋ → RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙)
    w⁵ i = w (w (w (w (w i))))

    w⁶ : RTm ⌊ Ξ₀ Γ ⌋ → RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙ ∙)
    w⁶ i = w (w⁵ i)

    ih₀ h₀ : RTm ⌊ Ξ₀ Γ ⌋
    ih₀ = var (vs vz)
    h₀  = var vz

    -- the pushed body (x at [2], the IH at [1])
    Z3' : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙)
    Z3' = leCall (var (vs (vs (vs (vs (vs (vs (vs vz)))))))) (var (vs (vs vz)))
                 (var (vs (vs (vs (vs vz))))) (w⁵ ih₀) (var (vs (vs (vs vz)))) (var (vs vz))

    S3' : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙ ∙)
    S3' = gtCall (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var (vs (vs (vs vz))))
                 (var (vs (vs (vs (vs (vs vz)))))) (w⁶ ih₀) (var (vs (vs (vs (vs vz))))) (var (vs (vs vz)))

    m₃ : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙ ∙)
    m₃ = monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))

    S2' : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙ ∙)
    S2' = caseNat m₃ Z3' S3'

    Z2' : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙)
    Z2' = nsuc (var (vs (vs vz)))

    m₂ : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙)
    m₂ = fst (var (vs (vs (vs (vs vz)))))

    S1' : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙)
    S1' = caseNat m₂ Z2' S2'

    Z1' : RTm (⌊ Ξ₀ Γ ⌋ ∙)
    Z1' = fst (var (vs (vs (vs vz))))

    NB' : RTm ⌊ Ξ₀ Γ ⌋
    NB' = caseNat (snd (var (vs (vs vz)))) Z1' S1'

    reach' : app (w (w f)) ih₀ ⟶* NB'
    reach' =
      subst (λ t → app (w (w f)) ih₀ ⟶* t) eq (step (β _ ih₀) done)
      where
        eq = trans (cong (subTm (single ih₀)) (renTm-renTm gcdBodyC))
             (trans (subTm-renTm gcdBodyC)
             (trans (caseNat-sub (snd (var (vs vz))) Z1 S1)
             (cong (caseNat (snd (var (vs (vs vz)))) Z1')
               (trans (caseNat-sub (fst (var (vs (vs (vs vz))))) Z2 S2)
                 (cong (caseNat m₂ Z2')
                       (caseNat-sub (monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))) Z3 S3))))))

    -- the levels' contexts and codes
    Ξ₂ : Ctx
    Ξ₂ = (Ξ₀ Γ ▹ Nat) ▹ IdN (w (snd (var (vs (vs vz))))) (nsuc (var vz))

    Ξ₄ : Ctx
    Ξ₄ = (Ξ₂ ▹ Nat) ▹ IdN (w m₂) (nsuc (var vz))

    C₁ : RTm (⌊ Ξ₀ Γ ⌋ ∙)
    C₁ = PC (fst (var (vs (vs (vs vz))))) (snd (var (vs (vs (vs vz))))) (var vz)

    C₂ : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙)
    C₂ = PC (fst (var (vs (vs (vs (vs (vs vz))))))) (snd (var (vs (vs (vs (vs (vs vz))))))) (var vz)

    C₃ : RTm (⌊ Ξ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙)
    C₃ = PC (fst (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (snd (var (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var vz)

    -- the typings Ind needs
    dIH : Ξ₀ Γ ⊢ ih₀ ∷ gcdIH (plusTm (fst (var (vs (vs vz)))) (snd (var (vs (vs vz)))))
    dIH = ⊢var (there here)

    dPW : Ξ₀ Γ ⊢ h₀ ∷ indPWT (plusTm (fst (var (vs (vs vz)))) (snd (var (vs (vs vz))))) ih₀
    dPW = ⊢-cast (indPWT-w (w msr) (var vz)) (⊢var here)

    dC : {Δ : Ctx} {x : RTm ⌊ Δ ⌋} → Δ ⊢ x ∷ PairT →
         (Δ ▹ El ⌜Nat⌝) ⊢ PC (fst (w x)) (snd (w x)) (var vz) ∷ U
    dC dx = ⊢PC (⊢fst (⊢wk dx)) (⊢snd (⊢wk dx)) (asN (⊢var here))

    dm₃ : Ξ₄ ⊢ m₃ ∷ Nat
    dm₃ = ⊢monus (⊢nsuc (⊢var (there here))) (⊢nsuc (⊢var (there (there (there here)))))

    dZ3 : (Ξ₄ ▹ IdN m₃ nzero) ⊢ Z3' ∷ El ⌜Nat⌝
    dZ3 = ⊢leCall {x = var (vs (vs (vs (vs (vs (vs (vs vz)))))))} {a = var (vs (vs vz))}
                  {b = var (vs (vs (vs (vs vz))))} {ih = w⁵ ih₀}
                  {e₁ = var (vs (vs (vs vz)))} {e₂ = var (vs vz)}
                  (⊢var (there (there (there (there (there (there (there here))))))))
                  (⊢var (there (there here))) (⊢var (there (there (there (there here)))))
                  (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk dIH)))))
                  (⊢var (there (there (there here)))) (⊢var (there here))

    dS3 : ((Ξ₄ ▹ Nat) ▹ IdN (w m₃) (nsuc (var vz))) ⊢ S3' ∷ El ⌜Nat⌝
    dS3 = ⊢gtCall {x = var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))} {a = var (vs (vs (vs vz)))}
                  {b = var (vs (vs (vs (vs (vs vz)))))} {ih = w⁶ ih₀}
                  {e₁ = var (vs (vs (vs (vs vz))))} {e₂ = var (vs (vs vz))}
                  (⊢var (there (there (there (there (there (there (there (there here)))))))))
                  (⊢var (there (there (there here)))) (⊢var (there (there (there (there (there here))))))
                  (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk dIH))))))
                  (⊢var (there (there (there (there here))))) (⊢var (there (there here)))

    ----------------------------------------------------------------------
    -- ★ level 3 (at Ξ₄): the two calls, by the customer's `le`/`gt` leaves.
    ----------------------------------------------------------------------

    hZ3 : Prv (Ξ₄ ▹ IdN m₃ nzero) (El (subTm (single Z3') (wᶠ C₃)))
    hZ3 = prv-cast (cong El (sym (trans (cong (subTm (single Z3')) (pcw _ _)) (pcAt _ _ Z3'))))
            (L-le {x = var (vs (vs (vs (vs (vs (vs (vs vz)))))))} {a = var (vs (vs vz))}
                  {b = var (vs (vs (vs (vs vz))))} {ih = w⁵ ih₀} {h = w⁵ h₀}
                  {e₁ = var (vs (vs (vs vz)))} {e₂ = var (vs vz)} {e₃ = var vz}
                  (⊢var (there (there (there (there (there (there (there here))))))))
                  (⊢var (there (there here))) (⊢var (there (there (there (there here)))))
                  (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk dIH)))))
                  (wkPW (wkPW (wkPW (wkPW (wkPW dPW)))))
                  (⊢var (there (there (there here)))) (⊢var (there here)) (⊢var here))

    hS3 : Prv ((Ξ₄ ▹ Nat) ▹ IdN (w m₃) (nsuc (var vz))) (El (subTm (single S3') (wᶠ (wᶠ C₃))))
    hS3 = prv-cast (cong El (sym (trans (cong (subTm (single S3')) (pcw² _ _)) (pcAt _ _ S3'))))
            (L-gt {x = var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))} {a = var (vs (vs (vs vz)))}
                  {b = var (vs (vs (vs (vs (vs vz)))))} {ih = w⁶ ih₀} {h = w⁶ h₀}
                  {e₁ = var (vs (vs (vs (vs vz))))} {e₂ = var (vs (vs vz))}
                  {p = var (vs vz)} {e₃ = var vz}
                  (⊢var (there (there (there (there (there (there (there (there here)))))))))
                  (⊢var (there (there (there here)))) (⊢var (there (there (there (there (there here))))))
                  (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk dIH))))))
                  (wkPW (wkPW (wkPW (wkPW (wkPW (wkPW dPW))))))
                  (⊢var (there (there (there (there here))))) (⊢var (there (there here)))
                  (⊢var (there here)) (⊢var here))

    module I3 = Ind {Γ = Ξ₄} {a = ⌜Nat⌝} {m = m₃} {z = Z3'} {s = S3'} {C = C₃}
                    ⊢⌜Nat⌝ dm₃ dZ3 dS3
                    (dC (⊢var (there (there (there (there (there (there here))))))))
                    (prvOk hZ3) (prvOk hS3)

    ----------------------------------------------------------------------
    -- ★ level 2 (at Ξ₂) and level 1 (at Ξ₀).
    ----------------------------------------------------------------------

    dS2 : Ξ₄ ⊢ S2' ∷ El ⌜Nat⌝
    dS2 = ⊢caseNat (ty-El ⊢⌜Nat⌝) dm₃ dZ3 dS3

    dZ2 : (Ξ₂ ▹ IdN m₂ nzero) ⊢ Z2' ∷ El ⌜Nat⌝
    dZ2 = natAsEl (⊢nsuc (⊢var (there (there here))))

    dm₂ : Ξ₂ ⊢ m₂ ∷ Nat
    dm₂ = ⊢fst (⊢var (there (there (there (there here)))))

    hZ2 : Prv (Ξ₂ ▹ IdN m₂ nzero) (El (subTm (single Z2') (wᶠ C₂)))
    hZ2 = prv-cast (cong El (sym (trans (cong (subTm (single Z2')) (pcw _ _)) (pcAt _ _ Z2'))))
            (L-a0 {x = var (vs (vs (vs (vs (vs vz)))))} {b = var (vs (vs vz))}
                  {e₁ = var (vs vz)} {e₂ = var vz}
                  (⊢var (there (there (there (there (there here))))))
                  (⊢var (there (there here))) (⊢var (there here)) (⊢var here))

    -- the boundary: level 2's successor obligation is level 3's result
    hS2 : Prv Ξ₄ (El (subTm (single S2') (wᶠ (wᶠ C₂))))
    hS2 = prv-cast (cong (λ c → El (subTm (single S2') c)) (sym (pcw² _ _))) I3.ind-rule

    module I2 = Ind {Γ = Ξ₂} {a = ⌜Nat⌝} {m = m₂} {z = Z2'} {s = S2'} {C = C₂}
                    ⊢⌜Nat⌝ dm₂ dZ2 dS2
                    (dC (⊢var (there (there (there (there here))))))
                    (prvOk hZ2) (prvOk hS2)

    dS1 : Ξ₂ ⊢ S1' ∷ El ⌜Nat⌝
    dS1 = ⊢caseNat (ty-El ⊢⌜Nat⌝) dm₂ dZ2 dS2

    dZ1 : (Ξ₀ Γ ▹ IdN (snd (var (vs (vs vz)))) nzero) ⊢ Z1' ∷ El ⌜Nat⌝
    dZ1 = natAsEl (⊢fst (⊢var (there (there (there here)))))

    hZ1 : Prv (Ξ₀ Γ ▹ IdN (snd (var (vs (vs vz)))) nzero) (El (subTm (single Z1') (wᶠ C₁)))
    hZ1 = prv-cast (cong El (sym (trans (cong (subTm (single Z1')) (pcw _ _)) (pcAt _ _ Z1'))))
            (L-b0 {x = var (vs (vs (vs vz)))} {e = var vz} (⊢var (there (there (there here)))) (⊢var here))

    hS1 : Prv Ξ₂ (El (subTm (single S1') (wᶠ (wᶠ C₁))))
    hS1 = prv-cast (cong (λ c → El (subTm (single S1') c)) (sym (pcw² _ _))) I2.ind-rule

    module I1 = Ind {Γ = Ξ₀ Γ} {a = ⌜Nat⌝} {m = snd (var (vs (vs vz)))} {z = Z1'} {s = S1'} {C = C₁}
                    ⊢⌜Nat⌝ (⊢snd (⊢var (there (there here)))) dZ1 dS1
                    (dC (⊢var (there (there here))))
                    (prvOk hZ1) (prvOk hS1)

    -- ★ the property of the result, at variables
    bodyI : Prv (Ξ₀ Γ) (El (PC (fst (var (vs (vs vz)))) (snd (var (vs (vs vz)))) (app (w (w f)) ih₀)))
    bodyI = prv _ (⊢conv (prvOk (prv-cast (cong El (pcAt _ _ NB')) I1.ind-rule))
                         (csymᵀ (PC-conv _ _ reach')))

  ----------------------------------------------------------------------
  -- ★★ THE INDUCTION STEP, internal (at `x`), then at the caller's `a`.
  ----------------------------------------------------------------------

  indC : {Γ : Ctx} → Prv (Γ ▹ PairT) (indG msr f (fst (var vz)) (snd (var vz)))
  indC = prv _ (⊢lam (⊢gcdIH ⊢msr)
                 (⊢lam (⊢indPWT (⊢wk ⊢msr) (⊢-cast (gcdIH-w msr) (⊢var here)))
                       (prvOk bodyI)))

  redβ : {Γ : Cx} (a ih : RTm Γ) → app (app gcdStpC a) ih ⟶* app (subTm (single a) f) ih
  redβ a ih = step (ξ-appˡ (β f a)) done

  indStepC : {Δ : Ctx} → IndStep Δ PairT ⌜Nat⌝ msr gcdStpC gP
  indStepC {Δ} {Θ} {ρ} hρ a ih da dih pw =
    subst (λ t → Prv Θ (El (Lib0.Lib-AmrecInd.PAtR ρ gP a (app (app t a) ih)))) (sym (gcdStpC-ren ρ))
      (prv-cast (cong El (sym (PAtR-P ρ a (app (app gcdStpC a) ih))))
        (prv _ (⊢conv (indGElim (⊢-cast (indG-sub {σ = single a} msr f (fst (var vz)) (snd (var vz)))
                                         (⊢[] (prvOk indC) da))
                                dih
                                (prvOk (indPWIntro (⊢plus (⊢fst da) (⊢snd da)) pw)))
                      (csymᵀ (PC-conv (fst a) (snd a) (redβ a ih))))))
