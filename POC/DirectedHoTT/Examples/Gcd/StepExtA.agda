-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — gcd's `StepExt`, parts 3b…3g, ONE MODULE.
--
-- ⚠⚠ THIS MODULE NEEDS THE COMPACTING COLLECTOR.  Check it with
--
--       ./check.sh POC/OCP0009/NbEPDirDBExamplesGcdStepExtA.agda +RTS -c -RTS
--
--   (`sweep.sh` greps that phrase from these first 40 lines and uses
--    `-A64m -c` on the FIRST attempt; its exit-143 retry is the safety
--    net for machine variation, not the mechanism.)
--
-- ★ WAS SEVEN MODULES, MERGED 2026-08-21 — and they were ONE CHAIN, not
--   a fan: A1 → A2 → A3 → C → A4 → A5 → A.  `…GcdStepExtC` sat in the
--   MIDDLE of it (A4 imported C, C imported A3), so the numbering was
--   never the dependency order and `C` was internal to the chain all
--   along — its only importer was A4.  Merging therefore needed no
--   external repointing at all.
--
--   The order below IS the derivation's order:
--     3b  split-1 and split-2 MOTIVES
--     3c  the split-3 MOTIVE (the heavy one)
--     3d  SPLIT 3
--     3d2 the two SPLIT-BOUNDARY CONVERSIONS
--     3e  SPLIT 2
--     3f  SPLIT 1
--     3g  StepExt, DISCHARGED
--
-- ⚠ MEASURED (`PERF-2026-08-21.md` §3): splitting is COST-NEUTRAL in wall
--   time — the sibling `…GcdDvdA*` family cost 147s as six modules and
--   147s merged.  The 2026-08-17 split was forced by the default COPYING
--   collector wanting ~2x the live heap, not by the derivation.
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


-- ══════════════════════════════════════════════════════════════════
-- PART: …ExamplesGcdStepExtA1
-- ══════════════════════════════════════════════════════════════════
-- OCP-0009 — gcd's `StepExt`, part 3b: the split-1 and split-2 MOTIVES.
-- ⚠ SPLIT OUT OF `NbEPDirDBExamplesGcdStepExt` FOR COST, 2026-08-17.
--   Measured on a 7 GB box: the infrastructure alone checks in 4.3s, and
--   `leaf₃z` ALONE takes it to 43s — a 10x jump for ONE leaf, because the
--   two recursive leaves sit at context depth 10 and cost is ~1.7x per
--   slot.  All of it in one module OOM-killed at the cgroup cap.
--   ⭐ Splitting into Defs was NOT enough; the file had to split.

-- ⚠⚠ EVERY PIECE BELOW IS ITS OWN TOP-LEVEL Def, and that is a MEMORY
--   decision, not style.  Assembled as one term with the motives and the
--   two inner splits in a `where` block, this module OOM-KILLED at the
--   cgroup cap after 2m18s (measured 2026-08-17).  Split 3's leaves sit at
--   context depth 10 and cost is ~1.7x per slot, so the whole assembly
--   elaborated at once does not fit.  Behind names, each `natrec` is
--   elaborated and discarded separately.
--   ⭐ Read `agda-cost-is-elaborated-term-size` before re-inlining any of it.

-- ⚠ EVERY implicit of `⊢eqG` and `⊢natrec-var` PINNED: they occur only
--   under `w`/`renTm`/`subTy`, FUNCTIONS on the generic syntax (`IndG`'s
--   motive typings: pinning took a cut from OOM to 0.9 GB).
⊢M₁ : {Γ : Ctx} → ((Γ ▹ PairT) ▹ Nat) ⊢ty M₁
⊢M₁ = ⊢eqG {μx = μ₁} {f = f₁} (⊢plus (⊢fst (⊢var (there here))) (⊢var here))
           (⊢natrec-var {M = G1} {z = G1z} {s = gcdInn1} ⊢G1 ⊢G1z ⊢gcdInn1)

⊢M₂ : {Γ : Ctx} → (Θ₂ Γ ▹ Nat) ⊢ty M₂
⊢M₂ = ⊢eqG {μx = μ₂} {f = f₂} (⊢plus (⊢var here) (⊢nsuc (⊢var (there (there here)))))
           (⊢natrec-var {M = G2} {z = G2z} {s = gcdInn2} ⊢G2 ⊢G2z ⊢gcdInn2)

-- ══════════════════════════════════════════════════════════════════
-- PART: …ExamplesGcdStepExtA2
-- ══════════════════════════════════════════════════════════════════
-- OCP-0009 — gcd's `StepExt`, part 3c: the split-3 MOTIVE (the heavy one).
-- ⚠ SPLIT OUT OF `NbEPDirDBExamplesGcdStepExt` FOR COST, 2026-08-17.
--   Measured on a 7 GB box: the infrastructure alone checks in 4.3s, and
--   `leaf₃z` ALONE takes it to 43s — a 10x jump for ONE leaf, because the
--   two recursive leaves sit at context depth 10 and cost is ~1.7x per
--   slot.  All of it in one module OOM-killed at the cgroup cap.
--   ⭐ Splitting into Defs was NOT enough; the file had to split.

-- ⚠⚠ EVERY PIECE BELOW IS ITS OWN TOP-LEVEL Def, and that is a MEMORY
--   decision, not style.  Assembled as one term with the motives and the
--   two inner splits in a `where` block, this module OOM-KILLED at the
--   cgroup cap after 2m18s (measured 2026-08-17).  Split 3's leaves sit at
--   context depth 10 and cost is ~1.7x per slot, so the whole assembly
--   elaborated at once does not fit.  Behind names, each `natrec` is
--   elaborated and discarded separately.
--   ⭐ Read `agda-cost-is-elaborated-term-size` before re-inlining any of it.

⊢M₃ : {Γ : Ctx} → (Θ₃ Γ ▹ Nat) ⊢ty M₃
-- ⚠ pinned as `⊢M₁`.
⊢M₃ = ⊢eqG {μx = μ₃} {f = f₃} (⊢plus (⊢nsuc (⊢var (there (there here))))
                  (⊢nsuc (⊢var (there (there (there (there here)))))))
           (⊢natrec-var {M = G3} {z = G3z} {s = G3s} ⊢G3 ⊢G3z ⊢G3s)

-- ══════════════════════════════════════════════════════════════════
-- PART: …ExamplesGcdStepExtA3
-- ══════════════════════════════════════════════════════════════════
-- OCP-0009 — gcd's `StepExt`, part 3d: SPLIT 3.
-- ⚠ SPLIT OUT OF `NbEPDirDBExamplesGcdStepExt` FOR COST, 2026-08-17.
--   Measured on a 7 GB box: the infrastructure alone checks in 4.3s, and
--   `leaf₃z` ALONE takes it to 43s — a 10x jump for ONE leaf, because the
--   two recursive leaves sit at context depth 10 and cost is ~1.7x per
--   slot.  All of it in one module OOM-killed at the cgroup cap.
--   ⭐ Splitting into Defs was NOT enough; the file had to split.

-- ⚠⚠ EVERY PIECE BELOW IS ITS OWN TOP-LEVEL Def, and that is a MEMORY
--   decision, not style.  Assembled as one term with the motives and the
--   two inner splits in a `where` block, this module OOM-KILLED at the
--   cgroup cap after 2m18s (measured 2026-08-17).  Split 3's leaves sit at
--   context depth 10 and cost is ~1.7x per slot, so the whole assembly
--   elaborated at once does not fit.  Behind names, each `natrec` is
--   elaborated and discarded separately.
--   ⭐ Read `agda-cost-is-elaborated-term-size` before re-inlining any of it.

split3 : {Γ : Ctx} →
         Prv (Θ₃ Γ)
             (subTy (single (monusTm (nsuc (var (vs vz)))
                                     (nsuc (var (vs (vs (vs vz))))))) M₃)
split3 = prv _ (⊢natrec ⊢M₃ (prvOk leaf₃z) (prvOk leaf₃s)
                        (⊢monus (⊢nsuc (⊢var (there here)))
                                (⊢nsuc (⊢var (there (there (there here)))))))

-- ══════════════════════════════════════════════════════════════════
-- PART: …ExamplesGcdStepExtC
-- ══════════════════════════════════════════════════════════════════
-- OCP-0009 — gcd's `StepExt`, part 3d2: the two SPLIT-BOUNDARY CONVERSIONS.
-- ⚠ SPLIT OUT OF `NbEPDirDBExamplesGcdStepExt` FOR COST, 2026-08-17.
--   Measured on a 7 GB box: the infrastructure alone checks in 4.3s, and
--   `leaf₃z` ALONE takes it to 43s — a 10x jump for ONE leaf, because the
--   two recursive leaves sit at context depth 10 and cost is ~1.7x per
--   slot.  All of it in one module OOM-killed at the cgroup cap.
--   ⭐ Splitting into Defs was NOT enough; the file had to split.

-- ⚠⚠ EVERY PIECE BELOW IS ITS OWN TOP-LEVEL Def, and that is a MEMORY
--   decision, not style.  Assembled as one term with the motives and the
--   two inner splits in a `where` block, this module OOM-KILLED at the
--   cgroup cap after 2m18s (measured 2026-08-17).  Split 3's leaves sit at
--   context depth 10 and cost is ~1.7x per slot, so the whole assembly
--   elaborated at once does not fit.  Behind names, each `natrec` is
--   elaborated and discarded separately.
--   ⭐ Read `agda-cost-is-elaborated-term-size` before re-inlining any of it.

-- ⚠ THE TWO CONVERSIONS ARE WRITTEN INLINE, AT THE `⊢conv` ARGUMENT, WITH
--   NO CONTEXT PINNED (generic syntax, 2026-12-02; as `Gcd/IndG`).  As
--   lemmas over `{Γ : Cx}` their endpoints were elaborated at
--   `Γ ∙ ∙ ∙ ∙ ∙` while the splits carry `⌊ Θ₃ Γ ⌋`: convertible, not
--   syntactically equal, so Agda unfolded the gcd terms on both sides
--   (`context-form-mismatch-opaque`); the module OOM-killed at 5.1 GB +
--   2 GB swap.  NOT in a `where`: it is checked before the body and
--   lifted over `Γ`, so its forms cannot flow from the goal.
--   (The 2026-08-17 "inline OOM-killed" note was the CONCRETE syntax.)
--   `eqG-red`'s `μ` PINNED: unpinned it solves under `subTy`.

-- ══════════════════════════════════════════════════════════════════
-- PART: …ExamplesGcdStepExtA4
-- ══════════════════════════════════════════════════════════════════
-- OCP-0009 — gcd's `StepExt`, part 3e: SPLIT 2.
-- ⚠ SPLIT OUT OF `NbEPDirDBExamplesGcdStepExt` FOR COST, 2026-08-17.
--   Measured on a 7 GB box: the infrastructure alone checks in 4.3s, and
--   `leaf₃z` ALONE takes it to 43s — a 10x jump for ONE leaf, because the
--   two recursive leaves sit at context depth 10 and cost is ~1.7x per
--   slot.  All of it in one module OOM-killed at the cgroup cap.
--   ⭐ Splitting into Defs was NOT enough; the file had to split.

-- ⚠⚠ EVERY PIECE BELOW IS ITS OWN TOP-LEVEL Def, and that is a MEMORY
--   decision, not style.  Assembled as one term with the motives and the
--   two inner splits in a `where` block, this module OOM-KILLED at the
--   cgroup cap after 2m18s (measured 2026-08-17).  Split 3's leaves sit at
--   context depth 10 and cost is ~1.7x per slot, so the whole assembly
--   elaborated at once does not fit.  Behind names, each `natrec` is
--   elaborated and discarded separately.
--   ⭐ Read `agda-cost-is-elaborated-term-size` before re-inlining any of it.

split2 : {Γ : Ctx} →
         Prv (Θ₂ Γ) (subTy (single (fst (var (vs (vs vz))))) M₂)
split2 = prv _ (⊢natrec ⊢M₂ (prvOk leaf₂z)
                        (⊢conv (prvOk split3) (csymᵀ (eqG-red {μ = subTm nrs μ₂} probe₂-s)))
                        (⊢fst (⊢var (there (there here)))))

-- ══════════════════════════════════════════════════════════════════
-- PART: …ExamplesGcdStepExtA5
-- ══════════════════════════════════════════════════════════════════
-- OCP-0009 — gcd's `StepExt`, part 3f: SPLIT 1.
-- ⚠ SPLIT OUT OF `NbEPDirDBExamplesGcdStepExt` FOR COST, 2026-08-17.
--   Measured on a 7 GB box: the infrastructure alone checks in 4.3s, and
--   `leaf₃z` ALONE takes it to 43s — a 10x jump for ONE leaf, because the
--   two recursive leaves sit at context depth 10 and cost is ~1.7x per
--   slot.  All of it in one module OOM-killed at the cgroup cap.
--   ⭐ Splitting into Defs was NOT enough; the file had to split.

-- ⚠⚠ EVERY PIECE BELOW IS ITS OWN TOP-LEVEL Def, and that is a MEMORY
--   decision, not style.  Assembled as one term with the motives and the
--   two inner splits in a `where` block, this module OOM-KILLED at the
--   cgroup cap after 2m18s (measured 2026-08-17).  Split 3's leaves sit at
--   context depth 10 and cost is ~1.7x per slot, so the whole assembly
--   elaborated at once does not fit.  Behind names, each `natrec` is
--   elaborated and discarded separately.
--   ⭐ Read `agda-cost-is-elaborated-term-size` before re-inlining any of it.

gcdExt : {Γ : Ctx} → Prv (Γ ▹ PairT) (eqG msr gcdBody)
gcdExt = prv _ (⊢natrec ⊢M₁ (prvOk leaf₁z)
                        (⊢conv (prvOk split2) (csymᵀ (eqG-red {μ = subTm nrs μ₁} probe₁-s)))
                        (⊢snd (⊢var here)))

-- ══════════════════════════════════════════════════════════════════
-- PART: …ExamplesGcdStepExtA
-- ══════════════════════════════════════════════════════════════════
-- OCP-0009 — gcd's `StepExt`, part 3g: StepExt, DISCHARGED.
-- ⚠ SPLIT OUT OF `NbEPDirDBExamplesGcdStepExt` FOR COST, 2026-08-17.
--   Measured on a 7 GB box: the infrastructure alone checks in 4.3s, and
--   `leaf₃z` ALONE takes it to 43s — a 10x jump for ONE leaf, because the
--   two recursive leaves sit at context depth 10 and cost is ~1.7x per
--   slot.  All of it in one module OOM-killed at the cgroup cap.
--   ⭐ Splitting into Defs was NOT enough; the file had to split.

-- ⚠⚠ EVERY PIECE BELOW IS ITS OWN TOP-LEVEL Def, and that is a MEMORY
--   decision, not style.  Assembled as one term with the motives and the
--   two inner splits in a `where` block, this module OOM-KILLED at the
--   cgroup cap after 2m18s (measured 2026-08-17).  Split 3's leaves sit at
--   context depth 10 and cost is ~1.7x per slot, so the whole assembly
--   elaborated at once does not fit.  Behind names, each `natrec` is
--   elaborated and discarded separately.
--   ⭐ Read `agda-cost-is-elaborated-term-size` before re-inlining any of it.

gcdStepExt : {Δ : Ctx} → StepExt Δ PairT ⌜Nat⌝ msr gcdStp
gcdStepExt hρ a ih₁ ih₂ da d₁ d₂ pw =
  idOfRed (red-β a ih₁) (red-β a ih₂)
          (prv _ (eqGElim (⊢-cast (eqG-sub {σ = single a} msr gcdBody)
                                  (⊢[] (prvOk gcdExt) da)) d₁ d₂
                          (prvOk (pwIntro (⊢plus (⊢fst da) (⊢snd da)) pw))))
