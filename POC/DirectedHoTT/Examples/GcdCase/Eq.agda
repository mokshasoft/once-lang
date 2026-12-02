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
-- ★ STATED OVER CONTEXT VARIABLES (`a`, `b`, `ih` are bound), so every
--   substitution in the chain COMPUTES on variables — no stuck `w (w a)`
--   residues to peel (`variable-is-the-cheapest-position`).  The evidence
--   is a hypothesis TERM: the reduction chain never touches it, so one
--   chain (P1) serves both equations — `le` (`ZeroRule`) and `gt` (`SucRule`).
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
open Lib0.Lib-CaseRules using ( module ZeroRule; module SucRule )
open import DirectedHoTT.Examples.Gcd.Step using ( gcdIH )
open import DirectedHoTT.Examples.GcdCase.Step
  using ( gcdStpC; gcdBodyC; Z1; S1; Z2; S2; Z3; S3; leCall; ⊢leCall; gtCall; ⊢gtCall )

------------------------------------------------------------------------
-- ★ THE CONTEXT: [0]=ih [1]=b [2]=a.
------------------------------------------------------------------------

X₂ : {Γ : Cx} → RTm (Γ ∙ ∙)
X₂ = pair (nsuc (var (vs vz))) (nsuc (var vz))

Γ₄ : Ctx → Ctx
Γ₄ Γ = ((Γ ▹ Nat) ▹ Nat) ▹ gcdIH (plusTm (fst X₂) (snd X₂))

module _ {Γ : Ctx} where

  a b ih : RTm ⌊ Γ₄ Γ ⌋
  a  = var (vs (vs vz))
  b  = var (vs vz)
  ih = var vz

  X : RTm ⌊ Γ₄ Γ ⌋
  X = pair (nsuc a) (nsuc b)

  r₁ r₂ : RTm ⌊ Γ₄ Γ ⌋
  r₁ = reflN (nsuc b)
  r₂ = reflN (nsuc a)

  M : RTm ⌊ Γ₄ Γ ⌋
  M = monusTm (nsuc a) (nsuc b)

  dM : Γ₄ Γ ⊢ M ∷ Nat
  dM = ⊢monus (⊢nsuc (⊢var (there (there here)))) (⊢nsuc (⊢var (there here)))

  -- the third level's branches at their computed (variable) forms
  X⁺ a⁺ b⁺ ih⁺ : RTm (⌊ Γ₄ Γ ⌋ ∙)
  a⁺ = var (vs (vs (vs vz)))
  b⁺ = var (vs (vs vz))
  ih⁺ = var (vs vz)
  X⁺ = pair (nsuc a⁺) (nsuc b⁺)

  X⁺⁺ a⁺⁺ b⁺⁺ ih⁺⁺ : RTm (⌊ Γ₄ Γ ⌋ ∙ ∙)
  a⁺⁺ = var (vs (vs (vs (vs vz))))
  b⁺⁺ = var (vs (vs (vs vz)))
  ih⁺⁺ = var (vs (vs vz))
  X⁺⁺ = pair (nsuc a⁺⁺) (nsuc b⁺⁺)

  Zc : RTm (⌊ Γ₄ Γ ⌋ ∙)
  Zc = leCall X⁺ a⁺ b⁺ ih⁺ (reflN (nsuc b⁺)) (reflN (nsuc a⁺))

  Sc : RTm (⌊ Γ₄ Γ ⌋ ∙ ∙)
  Sc = gtCall X⁺⁺ a⁺⁺ b⁺⁺ ih⁺⁺ (reflN (nsuc b⁺⁺)) (reflN (nsuc a⁺⁺))

  ----------------------------------------------------------------------
  -- ★ P1: the two outer cases compute; the third is reached, stuck.
  ----------------------------------------------------------------------

  P1 : app (app gcdStpC X) ih ⟶* caseNat M Zc Sc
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
  -- ★ THE BRANCHES' TYPINGS (once each, pinned at their variables).
  ----------------------------------------------------------------------

  -- `reflN q` is evidence for `snd (p , q) = q` (after `βsnd`), and dually
  evSnd : {Δ : Ctx} {p q : RTm ⌊ Δ ⌋} → Δ ⊢ q ∷ Nat → Δ ⊢ reflN q ∷ IdN (snd (pair p q)) q
  evSnd dq = ⊢conv (⊢reflN dq) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ (step (βsnd _ _) done))))

  evFst : {Δ : Ctx} {p q : RTm ⌊ Δ ⌋} → Δ ⊢ p ∷ Nat → Δ ⊢ reflN p ∷ IdN (fst (pair p q)) p
  evFst dp = ⊢conv (⊢reflN dp) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ (step (βfst _ _) done))))

  -- the `le` branch, at ANY one-binder extension (`IdN M 0` for the case,
  -- `IdN M (suc p)` for the `gt` branch's own premise below)
  dZat : {C : RTy ⌊ Γ₄ Γ ⌋} → (Γ₄ Γ ▹ C) ⊢ Zc ∷ El ⌜Nat⌝
  dZat = ⊢leCall {x = X⁺} {a = a⁺} {b = b⁺} {ih = ih⁺}
                 {e₁ = reflN (nsuc b⁺)} {e₂ = reflN (nsuc a⁺)}
                 (⊢pair ty-Nat (⊢nsuc (⊢var (there (there (there here)))))
                               (⊢nsuc (⊢var (there (there here)))))
                 (⊢var (there (there (there here))))
                 (⊢var (there (there here)))
                 (⊢var (there here))
                 (evSnd (⊢nsuc (⊢var (there (there here)))))
                 (evFst (⊢nsuc (⊢var (there (there (there here))))))

  -- the `gt` branch at ANY one-binder extension, as a term of `Γ₄ ▹ C`
  Sc¹ : RTm (⌊ Γ₄ Γ ⌋ ∙)
  Sc¹ = gtCall X⁺ a⁺ b⁺ ih⁺ (reflN (nsuc b⁺)) (reflN (nsuc a⁺))

  dSat : {C : RTy ⌊ Γ₄ Γ ⌋} → (Γ₄ Γ ▹ C) ⊢ Sc¹ ∷ El ⌜Nat⌝
  dSat = ⊢gtCall {x = X⁺} {a = a⁺} {b = b⁺} {ih = ih⁺}
                 {e₁ = reflN (nsuc b⁺)} {e₂ = reflN (nsuc a⁺)}
                 (⊢pair ty-Nat (⊢nsuc (⊢var (there (there (there here)))))
                               (⊢nsuc (⊢var (there (there here)))))
                 (⊢var (there (there (there here))))
                 (⊢var (there (there here)))
                 (⊢var (there here))
                 (evSnd (⊢nsuc (⊢var (there (there here)))))
                 (evFst (⊢nsuc (⊢var (there (there (there here))))))

  dS : ((Γ₄ Γ ▹ Nat) ▹ IdN (Lib0.Lib-Wk.w M) (nsuc (var vz))) ⊢ Sc ∷ El ⌜Nat⌝
  dS = ⊢gtCall {x = X⁺⁺} {a = a⁺⁺} {b = b⁺⁺} {ih = ih⁺⁺}
               {e₁ = reflN (nsuc b⁺⁺)} {e₂ = reflN (nsuc a⁺⁺)}
               (⊢pair ty-Nat (⊢nsuc (⊢var (there (there (there (there here))))))
                             (⊢nsuc (⊢var (there (there (there here))))))
               (⊢var (there (there (there (there here)))))
               (⊢var (there (there (there here))))
               (⊢var (there (there here)))
               (evSnd (⊢nsuc (⊢var (there (there (there here))))))
               (evFst (⊢nsuc (⊢var (there (there (there (there here)))))))

  ----------------------------------------------------------------------
  -- ★★ THE TWO RECURSIVE EQUATIONS, at any `a`, `b`, given the order evidence.
  ----------------------------------------------------------------------

  gcd-le : {e : RTm ⌊ Γ₄ Γ ⌋} → Γ₄ Γ ⊢ e ∷ IdN M nzero →
           Prv (Γ₄ Γ) (Id (El ⌜Nat⌝) (app (app gcdStpC X) ih) (leCall X a b ih r₁ r₂))
  gcd-le {e} de = prv _ (⊢conv (prvOk rule) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ P1))))
    where open ZeroRule {Γ = Γ₄ Γ} {a = ⌜Nat⌝} {m = M} {e = e} {z = Zc} {s = Sc}
                        ⊢⌜Nat⌝ dM de dZat dS (⊢idrefl ⊢⌜Nat⌝ dZat)

  gcd-gt : {p e : RTm ⌊ Γ₄ Γ ⌋} → Γ₄ Γ ⊢ p ∷ Nat → Γ₄ Γ ⊢ e ∷ IdN M (nsuc p) →
           Prv (Γ₄ Γ) (Id (El ⌜Nat⌝) (app (app gcdStpC X) ih) (gtCall X a b ih r₁ r₂))
  gcd-gt {p} {e} dp de = prv _ (⊢conv (prvOk rule) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ P1))))
    where open SucRule {Γ = Γ₄ Γ} {a = ⌜Nat⌝} {m = M} {p = p} {e = e} {z = Zc} {s = Sc}
                       ⊢⌜Nat⌝ dM dp de dZat dS (⊢idrefl ⊢⌜Nat⌝ dSat)
