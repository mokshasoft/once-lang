-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — GAP A on the `caseNat` gcd: its RECURSIVE defining
-- equations, on the recursive function itself (`amrecTm`), at VARIABLES.
--
--     a' ≤ b'  ⟹  gcd (suc a', suc b') = gcd (suc a', suc b' ∸ suc a')
--     a' > b'  ⟹  gcd (suc a', suc b') = gcd (suc a' ∸ suc b', suc b')
--
-- for ANY `a'`, `b'` given the order EVIDENCE.  `Gcd/Rec` (the old step)
-- needed a REDUCTION premise `monus (suc a') (suc b') ⟶* suc d`, so it was
-- instantiated only where `monus` computes (`GtEqAt1`, `b' = 0`), and the
-- `le` equation was reached only on the diagonal (`Gcd/LeEq`).
--
-- ★ THE PROOF: `s1` — unfold the recursion once (`amrec-unfold-Id-red`,
--   which takes `StepExt`), then the STEP's equation (`GcdCase/Eq`,
--   instantiated at the auxiliary IH by ONE substitution of a variable:
--   the IH term is placed, not traversed), then the IH call (`ih-app`);
--   `s2` — the auxiliary IH at the smaller pair IS the function there, by
--   certificate irrelevance (`irrElim`), exactly as in `Gcd/Rec`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; single; wk-single; ⌊_⌋ )
module DirectedHoTT.Examples.GcdCase.Rec where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂ )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTm; El; Nat; Hom; Id; Π; var; app; pair; fst; snd; nzero; nsuc; natrec; ⌜Nat⌝; subTm )
open Lib0.Spec-Typing
  using ( _⊢_∷_; ⊢var; ⊢app; ⊢pair; ⊢fst; ⊢snd; ⊢nsuc; ⊢conv; csymᵀ; ty-Nat; ⊢⌜Nat⌝
        ; _⟶*_; step; done; βfst; βsnd; natrec-suc; ξ-natrecⁿ; ξ-natrecᶻ )
open Lib0.Metatheory-RedCong using ( red→≅ᵀ; ⟶ᵀ*-Homʳ; ⟶ᵀ*-Idˡ; ⟶*-trans )
open Lib0.Metatheory-TySub using ( ⊢wk; ⊢-cast; ⊢[] )
open Lib0.Lib-Wk using ( w )
open Lib0.Lib-Pair using ( PairT; ⊢PairT; asN )
open Lib0.Lib-Strong using ( ⊢le-refl; reflTm )
open Lib0.Lib-Nat using ( plusTm; ⊢plus )
open Lib0.Lib-Monus using ( monusTm; ⊢monus )
open Lib0.Lib-ArithComm using ( IdN; reflN; ⊢reflN; transN; ⊢transN )
open Lib0.Lib-Amrec using ( Prv; prv; prvTm; prvOk; idToRed; idOfRed )
open Lib0.Lib-AmrecInd using ( module Handle )
open import DirectedHoTT.Examples.Gcd.Step using ( msr; ⊢msr; gcdIH )
open import DirectedHoTT.Examples.GcdCase.Step
  using ( gcdStpC; ⊢gcdStpC; leY; ⊢leY; certLe; ⊢certLe; leCall; ⊢leCall
        ; gtY; ⊢gtY; certGt; ⊢certGt; gtCall; ⊢gtCall )
open import DirectedHoTT.Examples.GcdCase.Ext using ( gcdStepExtC; gcdStpC-sub )
open import DirectedHoTT.Examples.GcdCase.Eq using ( gcd-le; gcd-gt )

module GapA (Δ : Ctx) where

  -- [0]=b' [1]=a'
  Δ₂ : Ctx
  Δ₂ = (Δ ▹ Nat) ▹ Nat

  open Handle Δ₂ PairT ⌜Nat⌝ msr gcdStpC ⊢PairT ⊢⌜Nat⌝ ⊢msr ⊢gcdStpC
    using ( amrecTm; ⊢amrecPt; auxIH; ⊢auxIH; auxAt-id; ihS-atP; ⊢ihS-atP; descS-at; ⊢descS-at; ih-app
          ; amrec-unfold-Id-red; amrec-β; idR; irrT; irrElim; irr-at )

  a b : RTm ⌊ Δ₂ ⌋
  a = var (vs vz)
  b = var vz

  da : Δ₂ ⊢ a ∷ Nat
  da = ⊢var (there here)

  db : Δ₂ ⊢ b ∷ Nat
  db = ⊢var here

  X : RTm ⌊ Δ₂ ⌋
  X = pair (nsuc a) (nsuc b)

  K : RTm ⌊ Δ₂ ⌋
  K = plusTm a (nsuc b)

  dX : Δ₂ ⊢ X ∷ PairT
  dX = ⊢pair ty-Nat (⊢nsuc da) (⊢nsuc db)

  dK : Δ₂ ⊢ K ∷ Nat
  dK = ⊢plus da (⊢nsuc db)

  -- the measure of `X` reduces to `suc K`
  μ-ss : subTm (single X) msr ⟶* nsuc K
  μ-ss = step (ξ-natrecⁿ (βfst _ _)) (step (ξ-natrecᶻ (βsnd _ _)) (step (natrec-suc _ _ _) done))

  dμX : Δ₂ ⊢ subTm (single X) msr ∷ Nat
  dμX = ⊢[] ⊢msr dX

  P₀ : RTm ⌊ Δ₂ ⌋
  P₀ = reflTm (subTm (single X) msr)

  dP₀ : Δ₂ ⊢ P₀ ∷ Hom Nat (subTm (single X) msr) (nsuc K)
  dP₀ = ⊢conv (⊢le-refl dμX) (red→≅ᵀ (⟶ᵀ*-Homʳ μ-ss))

  -- the auxiliary IH the unfolded step receives
  gIH : RTm ⌊ Δ₂ ⌋
  gIH = ihS-atP X X K P₀

  dgIH : Δ₂ ⊢ gIH ∷ gcdIH (plusTm (fst X) (snd X))
  dgIH = ⊢ihS-atP dX dK dX dP₀

  r₁ r₂ : RTm ⌊ Δ₂ ⌋
  r₁ = reflN (nsuc b)
  r₂ = reflN (nsuc a)

  -- ★ the recursion unfolded once
  unfold : Prv Δ₂ (Id (El ⌜Nat⌝) (app amrecTm X) (app (app gcdStpC X) gIH))
  unfold = amrec-unfold-Id-red gcdStepExtC dX dK μ-ss

  -- `reflN` is evidence for the pair's projections (after `βsnd`/`βfst`)
  ev₁ : Δ₂ ⊢ r₁ ∷ IdN (snd X) (nsuc b)
  ev₁ = ⊢conv (⊢reflN (⊢nsuc db)) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ (step (βsnd _ _) done))))

  ev₂ : Δ₂ ⊢ r₂ ∷ IdN (fst X) (nsuc a)
  ev₂ = ⊢conv (⊢reflN (⊢nsuc da)) (csymᵀ (red→≅ᵀ (⟶ᵀ*-Idˡ (step (βfst _ _) done))))

  -- transitivity of `Id` at `Nat`
  idTrans : {s t u : RTm ⌊ Δ₂ ⌋} → Δ₂ ⊢ s ∷ Nat → Δ₂ ⊢ t ∷ Nat → Δ₂ ⊢ u ∷ Nat →
            Prv Δ₂ (Id (El ⌜Nat⌝) s t) → Prv Δ₂ (Id (El ⌜Nat⌝) t u) → Prv Δ₂ (Id (El ⌜Nat⌝) s u)
  idTrans {s} ds dt du p q = prv (transN s (prvTm p) (prvTm q)) (⊢transN ds dt du (prvOk p) (prvOk q))

  -- the auxiliary IH applied (as `Gcd/Eqs`' `appAux`)
  appAux : {y c : RTm ⌊ Δ₂ ⌋} → Δ₂ ⊢ y ∷ PairT →
           Δ₂ ⊢ c ∷ Hom Nat (subTm (single y) msr) K →
           Δ₂ ⊢ app (app (auxIH X K) y) c ∷ El ⌜Nat⌝
  appAux {y = y} dy dc =
    ⊢app (⊢-cast (cong (λ u → Π (Hom Nat (subTm (single y) msr) u) (El ⌜Nat⌝))
                       (wk-single {v = y} K))
                 (⊢app (⊢auxIH dX dK) dy))
         dc

  ----------------------------------------------------------------------
  -- ★ ONE BRANCH: the step's equation at `X` lands on a CALL of the
  --   auxiliary IH at `Y` with certificate `CRT`; that call is the
  --   function at `Y`.
  ----------------------------------------------------------------------

  module Branch {Y CRT : RTm ⌊ Δ₂ ⌋}
                (dY : Δ₂ ⊢ Y ∷ PairT)
                (dCRT : Δ₂ ⊢ CRT ∷ Hom Nat (nsuc (subTm (single Y) msr)) (subTm (single X) msr))
                (dCall : Δ₂ ⊢ app (app gIH Y) CRT ∷ Nat)
                (inst : Prv Δ₂ (Id (El ⌜Nat⌝) (app (app gcdStpC X) gIH) (app (app gIH Y) CRT)))
                where

    dμY : Δ₂ ⊢ subTm (single Y) msr ∷ Nat
    dμY = ⊢[] ⊢msr dY

    C₁ : RTm ⌊ Δ₂ ⌋
    C₁ = descS-at X X K P₀ Y CRT

    dC₁ : Δ₂ ⊢ C₁ ∷ Hom Nat (subTm (single Y) msr) K
    dC₁ = ⊢descS-at {x = X} {a = X} {k = K} {p = P₀} {y = Y} {q = CRT} dμY dμX dK dCRT dP₀

    MID : RTm ⌊ Δ₂ ⌋
    MID = app (app (auxIH X K) Y) C₁

    dStep : Δ₂ ⊢ app (app gcdStpC X) gIH ∷ Nat
    dStep = asN (⊢app (⊢app ⊢gcdStpC dX) dgIH)

    s1 : Prv Δ₂ (Id (El ⌜Nat⌝) (app amrecTm X) MID)
    s1 = idToRed done (ih-app X X K P₀ Y CRT)
                 (idTrans (asN (⊢amrecPt dX)) dStep dCall unfold inst)

    s2 : Prv Δ₂ (Id (El ⌜Nat⌝) MID (app amrecTm Y))
    s2 = idOfRed done (amrec-β Y)
           (prv _ (⊢-cast eqAux
             (prvOk (irrElim {θ = idR} {x = X} {y = Y} (prvOk (irr-at gcdStepExtC dX dY dK dμY))
                             Y C₁ (reflTm (subTm (single Y) msr)) dY dC₁ (⊢le-refl dμY)))))
      where
        eqAux = cong₂ (λ f g → Id (El ⌜Nat⌝) (app (app f Y) C₁) (app (app g Y) (reflTm (subTm (single Y) msr))))
                      (auxAt-id X K) (auxAt-id Y (subTm (single Y) msr))

    eq : Prv Δ₂ (Id (El ⌜Nat⌝) (app amrecTm X) (app amrecTm Y))
    eq = idTrans (asN (⊢amrecPt dX)) (asN (appAux dY dC₁)) (asN (⊢amrecPt dY)) s1 s2

  ----------------------------------------------------------------------
  -- ★★ THE TWO RECURSIVE EQUATIONS, at any `a'`, `b'`, given the evidence.
  ----------------------------------------------------------------------

  M : RTm ⌊ Δ₂ ⌋
  M = monusTm (nsuc a) (nsuc b)

  -- `a' ≤ b'`
  gcd-le-eq : {e : RTm ⌊ Δ₂ ⌋} → Δ₂ ⊢ e ∷ IdN M nzero →
              Prv Δ₂ (Id (El ⌜Nat⌝) (app amrecTm X) (app amrecTm (leY a b)))
  gcd-le-eq {e} de =
    Branch.eq (⊢leY da db) (⊢certLe dX da db ev₁ ev₂) (asN (⊢leCall dX da db dgIH ev₁ ev₂)) inst
    where
      inst : Prv Δ₂ (Id (El ⌜Nat⌝) (app (app gcdStpC X) gIH) (leCall X a b gIH r₁ r₂))
      inst = prv _ (⊢-cast (cong (λ t → Id (El ⌜Nat⌝) (app (app t X) gIH) (leCall X a b gIH r₁ r₂))
                                 (gcdStpC-sub (single gIH)))
                           (⊢[] (prvOk (gcd-le {Γ = Δ} {e = w e} (⊢wk de))) dgIH))

  -- `a' > b'`
  gcd-gt-eq : {p e : RTm ⌊ Δ₂ ⌋} → Δ₂ ⊢ p ∷ Nat → Δ₂ ⊢ e ∷ IdN M (nsuc p) →
              Prv Δ₂ (Id (El ⌜Nat⌝) (app amrecTm X) (app amrecTm (gtY a b)))
  gcd-gt-eq {p} {e} dp de =
    Branch.eq (⊢gtY da db) (⊢certGt dX da db ev₁ ev₂) (asN (⊢gtCall dX da db dgIH ev₁ ev₂)) inst
    where
      inst : Prv Δ₂ (Id (El ⌜Nat⌝) (app (app gcdStpC X) gIH) (gtCall X a b gIH r₁ r₂))
      inst = prv _ (⊢-cast (cong (λ t → Id (El ⌜Nat⌝) (app (app t X) gIH) (gtCall X a b gIH r₁ r₂))
                                 (gcdStpC-sub (single gIH)))
                           (⊢[] (prvOk (gcd-gt {Γ = Δ} {p = w p} {e = w e} (⊢wk dp) (⊢wk de))) dgIH))
