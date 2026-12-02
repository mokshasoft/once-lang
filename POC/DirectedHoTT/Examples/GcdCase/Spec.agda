-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — ★★★★★★★ GAP B, CLOSED:  gcd MEETS ITS SPEC.
--
--       gcd (a , b) ∣ a     and     gcd (a , b) ∣ b
--
--   at an ARBITRARY pair, through `amrec-ind`.
--
-- ★ THIS IS `amrec-ind`'s FIRST REAL CLIENT.  Everything it owes is
--   discharged here and nowhere else:
--     `StepExt`  — `gcdStepExtC` (gap A, 2026-08-17)
--     `IndStep`  — `gcdIndStep` (`…GcdDvdA`)
--     the motive — `gcdP`, a `⌜Σ⌝` CODE
--   and the combinator supplies the induction.
--
-- ⚠ THE TWO CONJUNCTS COME FROM **ONE** PASS.  They are projections of a
--   single `⌜Σ⌝`, not two independent proofs — neither is provable alone
--   by this recursion (GAP-B-LAYER2-PLAN §1).  ⇒ for the three-customer
--   criterion these count as ONE customer, and that is a fact about the
--   mathematics, not about the encoding.
------------------------------------------------------------------------

-- ★ PORTED 2026-12-02 (PLAN-CASE) from `Gcd/Spec`: the same theorem about
--   gcd written with `caseNat` (`GcdCase/Step`), its `StepExt` from
--   `GcdCase/Ext` and its `IndStep` from `GcdCase/Ind` (`PlumbC`).
{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; single; wk-single; ⌊_⌋ )
module DirectedHoTT.Examples.GcdCase.Spec where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Spec.Syntax using ( ∅ᴷ )
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong )
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTm; El; var; fst; snd; app; ⌜Nat⌝; subTm )
open Lib0.Spec-Typing
  using ( _⊢_∷_; ⊢⌜Nat⌝ )
open Lib0.Lib-Pair using ( PairT; ⊢PairT )
open Lib0.Lib-Dvd using ( dvdT )
open Lib0.Lib-DvdArith using ( QCode; QCode-sub; ⊢Q-fst; ⊢Q-snd )
open Lib0.Lib-Amrec using ( Prv; prvTm; prvOk; prv-cast )
open Lib0.Lib-AmrecInd using ( module Concl )
open import DirectedHoTT.Examples.Gcd.Step using ( msr; ⊢msr )
open import DirectedHoTT.Examples.GcdCase.Step using ( gcdStpC; ⊢gcdStpC )
open import DirectedHoTT.Examples.GcdCase.Ext using ( gcdStepExtC )
open import DirectedHoTT.Examples.GcdCase.Ind using ( module PlumbC )
-- ⚠⚠ `IndStep` NOW COMES FROM THE SHARED PLUMBING, not from a bespoke
--   280-line assembly.  `DvdPlumb = Plumb dvdMotive` supplies the three
--   nested `natrec`s, the four leaves and both split-boundary conversions;
--   the customer supplied six facts about `QCode` and four leaf
--   derivations, and nothing else.  `…Gcd/DvdA`'s concrete `gcdIndStep` is
--   now redundant.
open import DirectedHoTT.Examples.Gcd.Dvd using ( gcdP; ⊢gcdP )
open import DirectedHoTT.Examples.Gcd.Motives using ( dvdMotive )
module DvdPlumbC = PlumbC dvdMotive

-- ⚠⚠ ONE INSTANTIATION, NOT THREE.  This file used to instantiate `Stmt`,
--   `Concl` AND `AmTΠ` at identical parameters.  `Concl` opens `Stmt` which
--   opens `AmTΠ`, and Agda's module application COPIES definitions with the
--   arguments substituted — so the recursor machinery was elaborated three
--   times over in a 79-line file.  `Concl` now re-exports what is needed.
module GcdC (Δ : Ctx) = Concl Δ PairT ⌜Nat⌝ msr gcdStpC ⊢PairT ⊢⌜Nat⌝ ⊢msr ⊢gcdStpC

-- ★ gcd itself — the recursor at gcd's step.
gcdTm : (Δ : Ctx) → RTm ⌊ Δ ⌋
gcdTm Δ = GcdC.amrecTm Δ

-- ⚠ the last peel: `amrec-ind` states its conclusion through `IndAt`,
--   which fills the RESULT slot with `valAt = app (w amrec) (var vz)`.
--   Two `QCode-sub`s and one `wk-single` turn it into the readable form.
IndAt-gcd : {Δ : Ctx} (x : RTm ⌊ Δ ⌋) →
            GcdC.IndAt Δ gcdP x
          ≡ El (QCode (fst x) (snd x) (app (gcdTm Δ) x))
IndAt-gcd {Δ} x =
  cong El
    (trans (cong (subTm (single x))
                 (QCode-sub {σ = single (GcdC.valAt Δ)}
                    (fst (var (vs vz))) (snd (var (vs vz))) (var vz)))
           (trans (QCode-sub {σ = single x}
                     (fst (var vz)) (snd (var vz)) (GcdC.valAt Δ))
                  (cong (λ t → QCode (fst x) (snd x) (app t x))
                        (wk-single {v = x} (gcdTm Δ)))))

------------------------------------------------------------------------
-- ★★★★★★★ THE THEOREM.
------------------------------------------------------------------------

gcdSpec : {Δ : Ctx} {x : RTm ⌊ Δ ⌋} → Δ ⊢ x ∷ PairT →
          Prv Δ (El (QCode (fst x) (snd x) (app (gcdTm Δ) x)))
gcdSpec {Δ} {x} dx =
  prv-cast (IndAt-gcd x)
           (GcdC.amrecInd Δ gcdStepExtC ⊢gcdP DvdPlumbC.indStepC dx)

-- ★★ …and its two projections.
-- ⚠ the projected term NAMED (`prvTm`, not `_`) and `⊢Q-fst`/`⊢Q-snd`'s
--   implicits PINNED (generic syntax, 2026-12-02): `QCode`/`dvdT` are
--   FUNCTIONS, so solving them from the types does not invert.
gcd∣fst : {Δ : Ctx} {x : RTm ⌊ Δ ⌋} → (dx : Δ ⊢ x ∷ PairT) →
          Δ ⊢ fst (prvTm (gcdSpec dx)) ∷ dvdT (app (gcdTm Δ) x) (fst x)
gcd∣fst {Δ} {x} dx =
  ⊢Q-fst {u₁ = fst x} {u₂ = snd x} {v = app (gcdTm Δ) x} {h = prvTm (gcdSpec dx)}
         (prvOk (gcdSpec dx))

gcd∣snd : {Δ : Ctx} {x : RTm ⌊ Δ ⌋} → (dx : Δ ⊢ x ∷ PairT) →
          Δ ⊢ snd (prvTm (gcdSpec dx)) ∷ dvdT (app (gcdTm Δ) x) (snd x)
gcd∣snd {Δ} {x} dx =
  ⊢Q-snd {u₁ = fst x} {u₂ = snd x} {v = app (gcdTm Δ) x} {h = prvTm (gcdSpec dx)}
         (prvOk (gcdSpec dx))
