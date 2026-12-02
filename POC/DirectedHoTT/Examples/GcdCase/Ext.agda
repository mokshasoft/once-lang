-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — `StepExt` for gcd's `caseNat` step (PLAN-CASE port).
--
--   two IHs that agree pointwise give gcd the same result
--
-- ★ THE PROOF FOLLOWS THE PROGRAM: three nested `caseNat-cong`s (one per
--   `caseNat` in the step), whose leaves are exactly the pointwise
--   hypothesis at the recursive call (`pwElim`).  Against `Gcd/StepExt*` +
--   `Gcd/Splits`: no split motives, no hand-written reduction chains, no
--   typings of intermediate states.
--
-- ★ STATED INTERNALLY AT VARIABLES (`gcdExtC`, at `Γ ▹ x ▹ i₁ ▹ i₂ ▹ h`, the
--   pointwise hypothesis internalised as `pwT`), then instantiated at the
--   caller's `a` once (`eqGElim`/`pwIntro`) — the structure the old
--   `gcdStepExt` already had, and for the same reason: at variables every
--   substitution COMPUTES.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; single; ⌊_⌋ )
module DirectedHoTT.Examples.GcdCase.Ext where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; El; Nat; Id; var; lam; app; fst; snd; nzero; nsuc; ⌜Nat⌝
        ; renTm; subTm; extR; extS; Ren; Sub; renTm-renTm; subTm-renTm )
open Lib0.Spec-Typing
  using ( _⊢_∷_; ⊢var; ⊢lam; ⊢fst; ⊢snd; ⊢nsuc; ty-El; ⊢⌜Nat⌝; ⊢idrefl
        ; _⟶*_; step; done; β; ξ-appˡ )
open Lib0.Metatheory-TySub using ( ⊢wk; ⊢-cast; ⊢[] )
open Lib0.Lib-Wk using ( w )
open Lib0.Lib-Pair using ( PairT )
open Lib0.Lib-Strong using ( natAsEl )
open Lib0.Lib-Nat using ( plusTm; ⊢plus )
open Lib0.Lib-Monus using ( monusTm; ⊢monus )
open Lib0.Lib-ArithComm using ( IdN )
open Lib0.Lib-Amrec using ( Prv; prv; prvOk; idOfRed; StepExt )
open Lib0.Lib-Case using ( caseNat; ⊢caseNat; caseNat-sub )
open Lib0.Lib-CaseInd using ( caseNat-ren; module Cong )
open import DirectedHoTT.Examples.Gcd.Step using ( msr; ⊢msr; gcdIH; ⊢gcdIH )
open import DirectedHoTT.Examples.Gcd.StepExt
  using ( eqG; pwT; ⊢pwT; pwElim; pwIntro; gcdIH-w; gcdIH-w² )
open import DirectedHoTT.Examples.Gcd.StepExtE using ( eqGElim; eqG-sub )
open import DirectedHoTT.Examples.GcdCase.Step
  using ( gcdStpC; gcdBodyC; Z1; S1; Z2; S2; Z3; S3
        ; leY; ⊢leY; certLe; ⊢certLe; leCall; ⊢leCall
        ; gtY; ⊢gtY; certGt; ⊢certGt; gtCall; ⊢gtCall )

------------------------------------------------------------------------
-- ★ THE INTERNAL CONTEXT: [0]=h (pointwise) [1]=i₂ [2]=i₁ [3]=x.
------------------------------------------------------------------------

Θ₀ : Ctx → Ctx
Θ₀ Γ = (((Γ ▹ PairT) ▹ gcdIH msr) ▹ gcdIH (w msr))
         ▹ pwT (w (w msr)) (var (vs vz)) (var vz)

f : {Γ : Cx} → RTm (Γ ∙)
f = lam gcdBodyC

w³ : {Γ : Cx} → RTm Γ → RTm (Γ ∙ ∙ ∙)
w³ t = w (w (w t))

module _ {Γ : Ctx} where

  x₀ i₁ i₂ h : RTm ⌊ Θ₀ Γ ⌋
  x₀ = var (vs (vs (vs vz)))
  i₁ = var (vs (vs vz))
  i₂ = var (vs vz)
  h  = var vz

  ----------------------------------------------------------------------
  -- ★ gcd's body with `x` and the IH instantiated, every `caseNat` pushed:
  --   a concrete tree over variables.  `i` is the IH (at Θ₀).
  ----------------------------------------------------------------------

  w⁵ : RTm ⌊ Θ₀ Γ ⌋ → RTm (⌊ Θ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙)
  w⁵ i = w (w (w (w (w i))))

  w⁶ : RTm ⌊ Θ₀ Γ ⌋ → RTm (⌊ Θ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙ ∙)
  w⁶ i = w (w⁵ i)

  -- level 3, at [0]=e₃ [1]=e₂ [2]=a' [3]=e₁ [4]=b' [5..8]=h,i₂,i₁,x
  Z3at : RTm ⌊ Θ₀ Γ ⌋ → RTm (⌊ Θ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙)
  Z3at i = leCall (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var (vs (vs vz)))
                  (var (vs (vs (vs (vs vz))))) (w⁵ i) (var (vs (vs (vs vz)))) (var (vs vz))

  -- level 3, at [0]=e₃ [1]=p [2]=e₂ [3]=a' [4]=e₁ [5]=b' [6..9]=h,i₂,i₁,x
  S3at : RTm ⌊ Θ₀ Γ ⌋ → RTm (⌊ Θ₀ Γ ⌋ ∙ ∙ ∙ ∙ ∙ ∙)
  S3at i = gtCall (var (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (var (vs (vs (vs vz))))
                  (var (vs (vs (vs (vs (vs vz)))))) (w⁶ i) (var (vs (vs (vs (vs vz))))) (var (vs (vs vz)))

  -- level 2, at [0]=e₂ [1]=a' [2]=e₁ [3]=b' …
  S2at : RTm ⌊ Θ₀ Γ ⌋ → RTm (⌊ Θ₀ Γ ⌋ ∙ ∙ ∙ ∙)
  S2at i = caseNat (monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))) (Z3at i) (S3at i)

  Z2at : RTm (⌊ Θ₀ Γ ⌋ ∙ ∙ ∙)
  Z2at = nsuc (var (vs (vs vz)))

  -- level 1, at [0]=e₁ [1]=b' [2..5]=h,i₂,i₁,x
  S1at : RTm ⌊ Θ₀ Γ ⌋ → RTm (⌊ Θ₀ Γ ⌋ ∙ ∙)
  S1at i = caseNat (fst (var (vs (vs (vs (vs (vs vz))))))) Z2at (S2at i)

  Z1at : RTm (⌊ Θ₀ Γ ⌋ ∙)
  Z1at = fst (var (vs (vs (vs (vs vz)))))

  NB : RTm ⌊ Θ₀ Γ ⌋ → RTm ⌊ Θ₀ Γ ⌋
  NB i = caseNat (snd x₀) Z1at (S1at i)

  -- the step applied to the IH variable reaches the pushed tree
  reach : (i : RTm ⌊ Θ₀ Γ ⌋) → app (w³ f) i ⟶* NB i
  reach i =
    subst (λ t → app (w³ f) i ⟶* t) eq (step (β _ i) done)
    where
      eq = trans (cong (subTm (single i)) (trans (renTm-renTm (renTm (extR vs) gcdBodyC))
                                                 (renTm-renTm gcdBodyC)))
           (trans (subTm-renTm gcdBodyC)
           (trans (caseNat-sub (snd (var (vs vz))) Z1 S1)
           (cong (caseNat (snd x₀) Z1at)
             (trans (caseNat-sub (fst (var (vs (vs (vs vz))))) Z2 S2)
               (cong (caseNat (fst (var (vs (vs (vs (vs (vs vz))))))) Z2at)
                     (caseNat-sub (monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))) Z3 S3))))))

  ----------------------------------------------------------------------
  -- ★ THE THREE NESTED CASE SPLITS.
  ----------------------------------------------------------------------

  -- the three levels' contexts
  m₂ : RTm (⌊ Θ₀ Γ ⌋ ∙ ∙)
  m₂ = fst (var (vs (vs (vs (vs (vs vz))))))

  Θ₂ : Ctx
  Θ₂ = (Θ₀ Γ ▹ Nat) ▹ IdN (w (snd x₀)) (nsuc (var vz))

  m₃ : RTm (⌊ Θ₀ Γ ⌋ ∙ ∙ ∙ ∙)
  m₃ = monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))

  Θ₄ : Ctx
  Θ₄ = (Θ₂ ▹ Nat) ▹ IdN (w m₂) (nsuc (var vz))

  -- the IH variables, typed at Θ₀
  IHT : RTy ⌊ Θ₀ Γ ⌋
  IHT = gcdIH (plusTm (fst x₀) (snd x₀))

  di₁ : Θ₀ Γ ⊢ i₁ ∷ IHT
  di₁ = ⊢var (there (there here))

  di₂ : Θ₀ Γ ⊢ i₂ ∷ IHT
  di₂ = ⊢var (there here)

  dh : Θ₀ Γ ⊢ h ∷ pwT (plusTm (fst x₀) (snd x₀)) i₁ i₂
  dh = ⊢var here

  ----------------------------------------------------------------------
  -- level 3 (at Θ₄): the two calls; the branches agree by the pointwise
  -- hypothesis AT THE CALL.
  ----------------------------------------------------------------------

  dZ3 : {i : RTm ⌊ Θ₀ Γ ⌋} → Θ₀ Γ ⊢ i ∷ IHT → (Θ₄ ▹ IdN m₃ nzero) ⊢ Z3at i ∷ El ⌜Nat⌝
  dZ3 {i} di =
    ⊢leCall {x = var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))} {a = var (vs (vs vz))}
            {b = var (vs (vs (vs (vs vz))))} {ih = w⁵ i}
            {e₁ = var (vs (vs (vs vz)))} {e₂ = var (vs vz)}
            (⊢var (there (there (there (there (there (there (there (there here)))))))))
            (⊢var (there (there here))) (⊢var (there (there (there (there here)))))
            (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk di)))))
            (⊢var (there (there (there here)))) (⊢var (there here))

  dS3 : {i : RTm ⌊ Θ₀ Γ ⌋} → Θ₀ Γ ⊢ i ∷ IHT →
        ((Θ₄ ▹ Nat) ▹ IdN (w m₃) (nsuc (var vz))) ⊢ S3at i ∷ El ⌜Nat⌝
  dS3 {i} di =
    ⊢gtCall {x = var (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))} {a = var (vs (vs (vs vz)))}
            {b = var (vs (vs (vs (vs (vs vz)))))} {ih = w⁶ i}
            {e₁ = var (vs (vs (vs (vs vz))))} {e₂ = var (vs (vs vz))}
            (⊢var (there (there (there (there (there (there (there (there (there here))))))))))
            (⊢var (there (there (there here)))) (⊢var (there (there (there (there (there here))))))
            (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk di))))))
            (⊢var (there (there (there (there here))))) (⊢var (there (there here)))

  hZ3 : (Θ₄ ▹ IdN m₃ nzero) ⊢ _ ∷ Id (El ⌜Nat⌝) (Z3at i₁) (Z3at i₂)
  hZ3 = pwElim {μ = plusTm (fst (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))))
                           (snd (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))))}
               {i₁ = w⁵ i₁} {i₂ = w⁵ i₂} {h = w⁵ h}
               {y = leY (var (vs (vs vz))) (var (vs (vs (vs (vs vz)))))}
               {q = certLe (var (vs (vs (vs (vs (vs (vs (vs (vs vz))))))))) (var (vs (vs vz)))
                           (var (vs (vs (vs (vs vz))))) (var (vs (vs (vs vz)))) (var (vs vz))}
               (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk dh)))))
               (⊢leY (⊢var (there (there here))) (⊢var (there (there (there (there here))))))
               (⊢certLe (⊢var (there (there (there (there (there (there (there (there here)))))))))
                        (⊢var (there (there here))) (⊢var (there (there (there (there here)))))
                        (⊢var (there (there (there here)))) (⊢var (there here)))

  hS3 : ((Θ₄ ▹ Nat) ▹ IdN (w m₃) (nsuc (var vz))) ⊢ _ ∷ Id (El ⌜Nat⌝) (S3at i₁) (S3at i₂)
  hS3 = pwElim {μ = plusTm (fst (var (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))))
                           (snd (var (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))))}
               {i₁ = w⁶ i₁} {i₂ = w⁶ i₂} {h = w⁶ h}
               {y = gtY (var (vs (vs (vs vz)))) (var (vs (vs (vs (vs (vs vz))))))}
               {q = certGt (var (vs (vs (vs (vs (vs (vs (vs (vs (vs vz)))))))))) (var (vs (vs (vs vz))))
                           (var (vs (vs (vs (vs (vs vz)))))) (var (vs (vs (vs (vs vz))))) (var (vs (vs vz)))}
               (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk (⊢wk dh))))))
               (⊢gtY (⊢var (there (there (there here)))) (⊢var (there (there (there (there (there here)))))))
               (⊢certGt (⊢var (there (there (there (there (there (there (there (there (there here))))))))))
                        (⊢var (there (there (there here)))) (⊢var (there (there (there (there (there here))))))
                        (⊢var (there (there (there (there here))))) (⊢var (there (there here))))

  dm₃ : Θ₄ ⊢ m₃ ∷ Nat
  dm₃ = ⊢monus (⊢nsuc (⊢var (there here))) (⊢nsuc (⊢var (there (there (there here)))))

  module C3 = Cong {Γ = Θ₄} {a = ⌜Nat⌝} {m = m₃}
                   {z₁ = Z3at i₁} {z₂ = Z3at i₂} {s₁ = S3at i₁} {s₂ = S3at i₂}
                   ⊢⌜Nat⌝ dm₃ (dZ3 di₁) (dZ3 di₂) (dS3 di₁) (dS3 di₂) hZ3 hS3

  ----------------------------------------------------------------------
  -- level 2 (at Θ₂) and level 1 (at Θ₀): the zero branches are the same
  -- term on both sides; the successor branches agree by the level below.
  ----------------------------------------------------------------------

  dS2 : {i : RTm ⌊ Θ₀ Γ ⌋} → Θ₀ Γ ⊢ i ∷ IHT → Θ₄ ⊢ S2at i ∷ El ⌜Nat⌝
  dS2 di = ⊢caseNat (ty-El ⊢⌜Nat⌝) dm₃ (dZ3 di) (dS3 di)

  dZ2 : (Θ₂ ▹ IdN m₂ nzero) ⊢ Z2at ∷ El ⌜Nat⌝
  dZ2 = natAsEl (⊢nsuc (⊢var (there (there here))))

  dm₂ : Θ₂ ⊢ m₂ ∷ Nat
  dm₂ = ⊢fst (⊢var (there (there (there (there (there here))))))

  module C2 = Cong {Γ = Θ₂} {a = ⌜Nat⌝} {m = m₂}
                   {z₁ = Z2at} {z₂ = Z2at} {s₁ = S2at i₁} {s₂ = S2at i₂}
                   ⊢⌜Nat⌝ dm₂ dZ2 dZ2 (dS2 di₁) (dS2 di₂) (⊢idrefl ⊢⌜Nat⌝ dZ2) (prvOk C3.cong-rule)

  dS1 : {i : RTm ⌊ Θ₀ Γ ⌋} → Θ₀ Γ ⊢ i ∷ IHT → Θ₂ ⊢ S1at i ∷ El ⌜Nat⌝
  dS1 di = ⊢caseNat (ty-El ⊢⌜Nat⌝) dm₂ dZ2 (dS2 di)

  dZ1 : (Θ₀ Γ ▹ IdN (snd x₀) nzero) ⊢ Z1at ∷ El ⌜Nat⌝
  dZ1 = natAsEl (⊢fst (⊢var (there (there (there (there here))))))

  module C1 = Cong {Γ = Θ₀ Γ} {a = ⌜Nat⌝} {m = snd x₀}
                   {z₁ = Z1at} {z₂ = Z1at} {s₁ = S1at i₁} {s₂ = S1at i₂}
                   ⊢⌜Nat⌝ (⊢snd (⊢var (there (there (there here))))) dZ1 dZ1 (dS1 di₁) (dS1 di₂)
                   (⊢idrefl ⊢⌜Nat⌝ dZ1) (prvOk C2.cong-rule)

  -- ★ the two applications agree
  body : Prv (Θ₀ Γ) (Id (El ⌜Nat⌝) (app (w³ f) i₁) (app (w³ f) i₂))
  body = idOfRed (reach i₁) (reach i₂) C1.cong-rule

------------------------------------------------------------------------
-- ★★ EXTENSIONALITY, internal (at `x`), then at the caller's `a`.
------------------------------------------------------------------------

gcdExtC : {Γ : Ctx} → Prv (Γ ▹ PairT) (eqG msr f)
gcdExtC =
  prv _ (⊢lam (⊢gcdIH ⊢msr)
          (⊢lam (⊢gcdIH (⊢wk ⊢msr))
            (⊢lam (⊢pwT (⊢wk (⊢wk ⊢msr))
                        (⊢-cast (gcdIH-w² msr) (⊢var (there here)))
                        (⊢-cast (gcdIH-w (w msr)) (⊢var here)))
                  (prvOk body))))

-- the step is closed: renaming leaves it (each sealed `caseNat` by its law)
gcdStpC-ren : {Γ Δ : Cx} (ρ : Ren Γ Δ) → renTm ρ (gcdStpC {Γ}) ≡ gcdStpC {Δ}
gcdStpC-ren ρ =
  cong (λ t → lam (lam t))
    (trans (caseNat-ren (extR (extR ρ)) (snd (var (vs vz))) Z1 S1)
      (cong (caseNat (snd (var (vs vz))) Z1)
        (trans (caseNat-ren (extR (extR (extR (extR ρ)))) (fst (var (vs (vs (vs vz))))) Z2 S2)
          (cong (caseNat (fst (var (vs (vs (vs vz))))) Z2)
                (caseNat-ren (extR (extR (extR (extR (extR (extR ρ))))))
                             (monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))) Z3 S3)))))

-- … and substitution leaves it too (the twin, by `caseNat-sub`)
gcdStpC-sub : {Γ Δ : Cx} (σ : Sub Γ Δ) → subTm σ (gcdStpC {Γ}) ≡ gcdStpC {Δ}
gcdStpC-sub σ =
  cong (λ t → lam (lam t))
    (trans (caseNat-sub {σ = extS (extS σ)} (snd (var (vs vz))) Z1 S1)
      (cong (caseNat (snd (var (vs vz))) Z1)
        (trans (caseNat-sub {σ = extS (extS (extS (extS σ)))} (fst (var (vs (vs (vs vz))))) Z2 S2)
          (cong (caseNat (fst (var (vs (vs (vs vz))))) Z2)
                (caseNat-sub {σ = extS (extS (extS (extS (extS (extS σ)))))}
                             (monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))) Z3 S3)))))

redβ : {Γ : Cx} (a ih : RTm Γ) → app (app gcdStpC a) ih ⟶* app (subTm (single a) f) ih
redβ a ih = step (ξ-appˡ (β f a)) done

gcdStepExtC : {Δ : Ctx} → StepExt Δ PairT ⌜Nat⌝ msr gcdStpC
gcdStepExtC {Δ} {Θ} {ρ} hρ a ih₁ ih₂ da d₁ d₂ pw =
  subst (λ t → Prv Θ (Id (El ⌜Nat⌝) (app (app t a) ih₁) (app (app t a) ih₂)))
        (sym (gcdStpC-ren ρ))
        (idOfRed (redβ a ih₁) (redβ a ih₂)
                 (prv _ (eqGElim (⊢-cast (eqG-sub {σ = single a} msr f) (⊢[] (prvOk gcdExtC) da))
                                 d₁ d₂
                                 (prvOk (pwIntro (⊢plus (⊢fst da) (⊢snd da)) pw)))))
