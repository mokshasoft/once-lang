-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.PlainRuns (was `Plain`, T4b) — THE RUNS THE IMAGE'S LOWERING FOLLOWS (D508: out of
-- A16's retired model machine, where it was stated).
--
-- Every fold is the one the lowering chose for its layer: the plain fold
-- (`r-cata now`) where the image's block is the old one, the late free
-- (`r-cata late`, D507) where it is the loop. A fold that rebuilds in place (A8,
-- `r-cata-reuse`) is the compiler's other choice, which this lowering does not
-- make. Stated of the run, not the term: a closure's body comes from the data
-- (D428 part 3), and its run is part of the run.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Sigma using (Σ)
open import Data.Product.Base using (_×_)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥)
open import Data.Maybe.Base using (nothing; just)
open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Image.PlainRuns
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; LF; LF∙; LoopL; Tm; foldPick; _⊗t_; μt; shapeF)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; RunMap; RunMapB; When; now; late)
open import Once.LinCore.Events.RunEliminator fmt ans bw using (RunAlg; foldRun; foldMap; foldMapB)
open import Once.LinCore.Core.Values fmt bw using (MV)

-- the fold the image's block chose for a layer
CataOK : LF → Set
CataOK F = foldPick F ≡ nothing

LateOK : LF → Set
LateOK F = Σ (LoopL F) λ l → foldPick F ≡ just l

-- D508: the fold's schedule the lowering chose for the layer
FoldOK : When → LF → Set
FoldOK now  = CataOK
FoldOK late = LateOK


-- ★ D508: a fact that gathers its sub-runs' (`Events.RunEliminator`): every fold the
-- lowering's schedule for its layer; no in-place rebuild (the compiler's other
-- choice); a cut is the budget's, at a loop (`r-exh`), never inside a run
-- (`r-cut`, D449); no call the world left unanswered (D448: not the lowering's
-- run, a linked program's)
plainAlg : RunAlg Set
plainAlg = record { unit = ⊤ ; _⊕_ = _×_ ; cataC = λ w F P → FoldOK w F × P ; reuseC = ⊥
                  ; iterC = λ P → P ; cutC = λ _ → ⊥ ; opendC = λ _ → ⊥ }

Plain : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} → Run ds f e v n o t → Set
Plain = foldRun plainAlg

PlainM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
       → RunMap ds F alg e G x n o t → Set
PlainM = foldMap plainAlg

PlainMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
        → RunMapB ds F p alg e G x n o t → Set
PlainMB = foldMapB plainAlg
