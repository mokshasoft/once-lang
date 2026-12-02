-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — gcd's `le` DEFINING EQUATION AT VARIABLES, through
-- `caseNat` (PLAN-CASE C5).
--
--     a' ∸ b' = 0   ⟹   gcd (suc a', suc b') ih  =  ih (suc a', suc b' ∸ suc a') cert
--
-- at ANY variables `a'`, `b'` given the order evidence — the statement
-- `Gcd/LeMid` + `Gcd/LeEq` reach only on the DIAGONAL `a' = b' = d`, through
-- a hand-written reduction chain and typings of intermediate states (85 s).
--
-- ★ THE PROOF: the two outer `caseNat`s COMPUTE (their scrutinees are
--   `snd (pair …)`/`fst (pair …)`), by the sealed combinator's laws —
--   `caseNat-sub` (substitution moves in), `caseNat-redM` (βsnd/βfst in the
--   scrutinee), `caseNat-suc'` (β at `suc`).  The third is STUCK at
--   `suc a' ∸ suc b'`, and `ZeroRule.rule` closes it with the evidence.
--   The branch never mentions its own evidence, so the irrelevance the rule
--   asks for is `idrefl` — no IH hypothesis (PLAN-CASE C3) is needed here.
--
-- ★ STATED OVER CONTEXT VARIABLES (`a`, `b`, `ih`, `e` are bound), so every
--   substitution in the chain COMPUTES on variables — no stuck `w (w a)`
--   residues to peel (`variable-is-the-cheapest-position`).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; single; ⌊_⌋ )
module DirectedHoTT.Examples.GcdCase.Eq where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Prelude using ( _≡_; refl; trans; cong; subst )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; RTm; El; Nat; Id; var; lam; app; pair; fst; snd; nzero; nsuc; ⌜Nat⌝; subTm; extS )
open Lib0.Spec-Typing
  using ( _⊢_∷_; ⊢var; ⊢pair; ⊢fst; ⊢snd; ⊢nsuc; ⊢conv; csymᵀ; ty-Nat; ⊢⌜Nat⌝; ⊢idrefl
        ; _⟶*_; step; done; β; βfst; βsnd; ξ-appˡ )
open Lib0.Metatheory-RedCong using ( red→≅ᵀ; ⟶ᵀ*-Idˡ; ⟶*-trans )
open Lib0.Lib-Pair using ( PairT )
open Lib0.Lib-Nat using ( plusTm )
open Lib0.Lib-Monus using ( monusTm; ⊢monus )
open Lib0.Lib-ArithComm using ( IdN; reflN; ⊢reflN )
open Lib0.Lib-Amrec using ( Prv; prv; prvOk )
open Lib0.Lib-Case using ( caseNat; caseNat-sub; caseNat-redM; caseNat-suc' )
open Lib0.Lib-CaseRules using ( module ZeroRule )
open import DirectedHoTT.Examples.Gcd.Step using ( gcdIH )
open import DirectedHoTT.Examples.GcdCase.Step
  using ( gcdStpC; gcdBodyC; Z1; S1; Z2; S2; Z3; S3; leCall; ⊢leCall; gtCall; ⊢gtCall )

------------------------------------------------------------------------
-- ★ THE CONTEXT: [0]=e : suc a ∸ suc b = 0, [1]=ih, [2]=b, [3]=a.
------------------------------------------------------------------------

X₂ : {Γ : Cx} → RTm (Γ ∙ ∙)
X₂ = pair (nsuc (var (vs vz))) (nsuc (var vz))

Γ₅ : Ctx → Ctx
Γ₅ Γ = (((Γ ▹ Nat) ▹ Nat) ▹ gcdIH (plusTm (fst X₂) (snd X₂)))
         ▹ IdN (monusTm (nsuc (var (vs (vs vz)))) (nsuc (var (vs vz)))) nzero

module _ {Γ : Ctx} where

  a b ih e : RTm ⌊ Γ₅ Γ ⌋
  a  = var (vs (vs (vs vz)))
  b  = var (vs (vs vz))
  ih = var (vs vz)
  e  = var vz

  X : RTm ⌊ Γ₅ Γ ⌋
  X = pair (nsuc a) (nsuc b)

  r₁ r₂ : RTm ⌊ Γ₅ Γ ⌋
  r₁ = reflN (nsuc b)
  r₂ = reflN (nsuc a)

  -- the third level's branches at their computed (variable) forms
  X⁺ a⁺ b⁺ ih⁺ : RTm (⌊ Γ₅ Γ ⌋ ∙)
  a⁺ = var (vs (vs (vs (vs vz))))
  b⁺ = var (vs (vs (vs vz)))
  ih⁺ = var (vs (vs vz))
  X⁺ = pair (nsuc a⁺) (nsuc b⁺)

  X⁺⁺ a⁺⁺ b⁺⁺ ih⁺⁺ : RTm (⌊ Γ₅ Γ ⌋ ∙ ∙)
  a⁺⁺ = var (vs (vs (vs (vs (vs vz)))))
  b⁺⁺ = var (vs (vs (vs (vs vz))))
  ih⁺⁺ = var (vs (vs (vs vz)))
  X⁺⁺ = pair (nsuc a⁺⁺) (nsuc b⁺⁺)

  Zc : RTm (⌊ Γ₅ Γ ⌋ ∙)
  Zc = leCall X⁺ a⁺ b⁺ ih⁺ (reflN (nsuc b⁺)) (reflN (nsuc a⁺))

  Sc : RTm (⌊ Γ₅ Γ ⌋ ∙ ∙)
  Sc = gtCall X⁺⁺ a⁺⁺ b⁺⁺ ih⁺⁺ (reflN (nsuc b⁺⁺)) (reflN (nsuc a⁺⁺))

  ----------------------------------------------------------------------
  -- ★ P1: the two outer cases compute; the third is reached, stuck.
  ----------------------------------------------------------------------

  P1 : app (app gcdStpC X) ih ⟶* caseNat (monusTm (nsuc a) (nsuc b)) Zc Sc
  P1 = subst (λ t → app (app gcdStpC X) ih ⟶* t) eq2 c2
    where
      -- the step's two β-steps
      c0 : app (app gcdStpC X) ih ⟶* subTm (single ih) (subTm (extS (single X)) gcdBodyC)
      c0 = step (ξ-appˡ (β _ X)) (step (β _ ih) done)

      -- level 1: substitution moves in, `snd X ⟶ suc b`, β at `suc`
      eq0 = trans (cong (subTm (single ih)) (caseNat-sub {σ = extS (single X)} (snd (var (vs vz))) Z1 S1))
                  (caseNat-sub {σ = single ih} _ _ _)
      c1 = ⟶*-trans (subst (λ t → app (app gcdStpC X) ih ⟶* t) eq0 c0)
                    (⟶*-trans (caseNat-redM _ _ (step (βsnd _ _) done))
                              (caseNat-suc' b _ _))

      -- level 2: four substitutions move in, `fst X ⟶ suc a`, β at `suc`
      eq1 = trans (cong (λ t → subTm (single r₁) (subTm (extS (single b))
                                 (subTm (extS (extS (single ih))) t)))
                        (caseNat-sub {σ = extS (extS (extS (single X)))} (fst (var (vs (vs (vs vz))))) Z2 S2))
            (trans (cong (λ t → subTm (single r₁) (subTm (extS (single b)) t))
                         (caseNat-sub {σ = extS (extS (single ih))} _ _ _))
            (trans (cong (subTm (single r₁)) (caseNat-sub {σ = extS (single b)} _ _ _))
                   (caseNat-sub {σ = single r₁} _ _ _)))
      c2 = ⟶*-trans (subst (λ t → app (app gcdStpC X) ih ⟶* t) eq1 c1)
                    (⟶*-trans (caseNat-redM _ _ (step (βfst _ _) done))
                              (caseNat-suc' a _ _))

      -- level 3: six substitutions move in; the scrutinee is STUCK
      eq2 = trans (cong (λ t → subTm (single r₂) (subTm (extS (single a))
                                 (subTm (extS (extS (single r₁))) (subTm (extS (extS (extS (single b))))
                                   (subTm (extS (extS (extS (extS (single ih))))) t)))))
                        (caseNat-sub {σ = extS (extS (extS (extS (extS (single X)))))}
                                     (monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))) Z3 S3))
            (trans (cong (λ t → subTm (single r₂) (subTm (extS (single a))
                                 (subTm (extS (extS (single r₁))) (subTm (extS (extS (extS (single b)))) t))))
                         (caseNat-sub {σ = extS (extS (extS (extS (single ih))))} _ _ _))
            (trans (cong (λ t → subTm (single r₂) (subTm (extS (single a)) (subTm (extS (extS (single r₁))) t)))
                         (caseNat-sub {σ = extS (extS (extS (single b)))} _ _ _))
            (trans (cong (λ t → subTm (single r₂) (subTm (extS (single a)) t))
                         (caseNat-sub {σ = extS (extS (single r₁))} _ _ _))
            (trans (cong (subTm (single r₂)) (caseNat-sub {σ = extS (single a)} _ _ _))
                   (caseNat-sub {σ = single r₂} _ _ _)))))

  ----------------------------------------------------------------------
  -- ★ P2: the stuck case, closed by the evidence.
  ----------------------------------------------------------------------

  -- `reflN q` is evidence for `snd (p , q) = q` (after `βsnd`), and dually
  evSnd : {Δ : Ctx} {p q : RTm ⌊ Δ ⌋} → Δ ⊢ q ∷ Nat → Δ ⊢ reflN q ∷ IdN (snd (pair p q)) q
  evSnd dq = ⊢conv (⊢reflN dq) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ (step (βsnd _ _) done))))

  evFst : {Δ : Ctx} {p q : RTm ⌊ Δ ⌋} → Δ ⊢ p ∷ Nat → Δ ⊢ reflN p ∷ IdN (fst (pair p q)) p
  evFst dp = ⊢conv (⊢reflN dp) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ (step (βfst _ _) done))))

  M : RTm ⌊ Γ₅ Γ ⌋
  M = monusTm (nsuc a) (nsuc b)

  dM : Γ₅ Γ ⊢ M ∷ Nat
  dM = ⊢monus (⊢nsuc (⊢var (there (there (there here))))) (⊢nsuc (⊢var (there (there here))))

  dZ : (Γ₅ Γ ▹ IdN M nzero) ⊢ Zc ∷ El ⌜Nat⌝
  dZ = ⊢leCall {x = X⁺} {a = a⁺} {b = b⁺} {ih = ih⁺}
               {e₁ = reflN (nsuc b⁺)} {e₂ = reflN (nsuc a⁺)}
               (⊢pair ty-Nat (⊢nsuc (⊢var (there (there (there (there here))))))
                             (⊢nsuc (⊢var (there (there (there here))))))
               (⊢var (there (there (there (there here)))))
               (⊢var (there (there (there here))))
               (⊢var (there (there here)))
               (evSnd (⊢nsuc (⊢var (there (there (there here))))))
               (evFst (⊢nsuc (⊢var (there (there (there (there here)))))))

  dS : ((Γ₅ Γ ▹ Nat) ▹ IdN (Lib0.Lib-Wk.w M) (nsuc (var vz))) ⊢ Sc ∷ El ⌜Nat⌝
  dS = ⊢gtCall {x = X⁺⁺} {a = a⁺⁺} {b = b⁺⁺} {ih = ih⁺⁺}
               {e₁ = reflN (nsuc b⁺⁺)} {e₂ = reflN (nsuc a⁺⁺)}
               (⊢pair ty-Nat (⊢nsuc (⊢var (there (there (there (there (there here)))))))
                             (⊢nsuc (⊢var (there (there (there (there here)))))))
               (⊢var (there (there (there (there (there here))))))
               (⊢var (there (there (there (there here)))))
               (⊢var (there (there (there here))))
               (evSnd (⊢nsuc (⊢var (there (there (there (there here)))))))
               (evFst (⊢nsuc (⊢var (there (there (there (there (there here))))))))

  open ZeroRule {Γ = Γ₅ Γ} {a = ⌜Nat⌝} {m = M} {e = e} {z = Zc} {s = Sc}
                ⊢⌜Nat⌝ dM (⊢var here) dZ dS (⊢idrefl ⊢⌜Nat⌝ dZ)
    using ( rule )

  ----------------------------------------------------------------------
  -- ★★ THE EQUATION.
  ----------------------------------------------------------------------

  gcd-le : Prv (Γ₅ Γ) (Id (El ⌜Nat⌝) (app (app gcdStpC X) ih) (leCall X a b ih r₁ r₂))
  gcd-le = prv _ (⊢conv (prvOk rule) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ P1))))
