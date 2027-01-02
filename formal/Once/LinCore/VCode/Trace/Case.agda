-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.Case (was `VTrCase`, T4b) — plan 0.159 R4 (D745): ★ A CASE'S ONE STEP OWES
-- NOTHING (landing group g-struct). At a lowered case point the code is
-- the branch (`CaseAt.at`, `ECaseAt.at`): a control instruction, so its
-- trace is `tr-1` with the trivial residue.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (refl; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Trace.Case
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; _⊕t_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; case; ecase)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Sim.Step.Case

module TC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (module CaseAt; caseAt; module ECaseAt; ecaseAt)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (LowPt; low)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-1; res-code)

  -- ★ a lowered case: the branch
  case-tr : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {m n σ}
          → (V : VRelated (case c₁ c₂) r m n σ) → LowPt (VRelated.v-pt V) → Tr 1 σ
  case-tr {σ = σ} record { v-pt = vp-low {F} ρ L ; v-here = (hc , _) } (low k) =
    tr-1 (λ _ → res-code σ (trans hc (CaseAt.at (caseAt F L k))) tt)

  -- ★ an environment case: the branch
  ecase-tr : ∀ {E₁ E₂ Es S U′} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′}
               {r : Ret U′ T₀} {m n σ}
           → (V : VRelated (ecase c₁ c₂) r m n σ) → Tr 1 σ
  ecase-tr {σ = σ} record { v-pt = vp-low {F} ρ L ; v-here = (hc , _) } =
    tr-1 (λ _ → res-code σ (trans hc (ECaseAt.at (ecaseAt F L))) tt)
