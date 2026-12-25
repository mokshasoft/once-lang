-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapSem — plan 0.159, the other tree walks, map B7: ★ WHAT THE MAP'S NODE BLOCK
-- READS OF ITS RUN (`TreeWalk.SumSem.SM.LayerSem`): a node's children, each with the counter the map's run reaches it
-- at (`MapRun.map-run`'s), and the layer's own words as symbols. The children and their fields are the walks' lemmas
-- (`Recursion.NodeVal.NVG.kidsN`, `TreeWalk.Fields.FK`, `TreeWalk.LoopSum.KS`), which read the run's counters alone: at
-- them the answers' place is any (`noAns`), a written tree's children's answers being trees, not words.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.Integer using (+_)
open import Data.Product.Base using (_,_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.TreeWrite.MapSem (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy; LF; Bt; μt; Kone; _⊕f_; lit)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (module NVG)
open import Once.LinCore.VCode.Arm.TreeWalk.CoreRun fmt ans bw using (layInSyms)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL; module FK)
open import Once.LinCore.VCode.Arm.TreeWalk.LoopSum fmt ans bw using (module KS)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)

-- the answers' place at the counters' lemmas: unread
noAns : ∀ {E G} → MV E → MV (μt (Kone ⊕f G)) → ℕ → MV (Bt int)
noAns e v n = mbase {int} (lit {int} (+ 0))

-- ★ a run's layer meaning at its counters `cntF`
layerSem : ∀ {E G} (fG : Flat G) (cntF : MV E → MV (μt (Kone ⊕f G)) → ℕ → ℕ) (e : MV E) → SM.LayerSem fG
layerSem fG cntF e = record
  { kidsN     = NVG.kidsN fG noAns cntF e fG
  ; syms      = λ pv nv → layInSyms fG 0 (NVG.mapY fG noAns cntF e fG pv nv)
  ; sym-field = λ pv nv m hk → FL.sym-own fG 0 (FK.mapped fG noAns cntF e fG pv nv) m hk
  ; kid-slot  = λ pv nv → FK.kid-slot fG noAns cntF e fG 0 pv nv
  ; kids-len  = λ pv nv → FK.kids-len fG noAns cntF e fG 0 pv nv
  ; sz-kids   = λ pv nv → KS.szL-kids fG noAns cntF e fG pv nv }
