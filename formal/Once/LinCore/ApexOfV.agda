-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ApexOfV — plan 0.159 (D743 item 7, D745): ★ THE APEX'S
-- RECORD FROM THE REGISTER LOWERING (`--vcode`).
--
-- `ApexOfO.ObligationsO` with its image equation to the compiler's
-- `--vcode` image (`ApexImageV.ImgFactsV`, at `cim = ApexImageV.imageV k`:
-- `ExprImage.imageAtV (Backend.reg-ops B) k tl pm`, `Emit.fileOfᵛ`) in
-- place of the slot lowering's `imageAt (fs-gp)`. The flat fields come as
-- `ApexOfO`'s (`ExprApexO.flat-sound`/`flat-ir` of ANY `Lowered` of the
-- optimised core, moved along `low-image`/`low-start`): they do not read
-- the image equation, so the route is unchanged. The file is the compiler's
-- by `ApexImageV.file-route` (`VApexOfV.file-eqᵛ`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows)
open import Once.Target.Backend using (Backend)
open import Data.Nat using (ℕ)
open import Data.List using (List; [])
open import Relation.Binary.PropositionalEquality using (_≡_; subst₂)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.LinCore.Loader using (bw)
open import Once.LinCore.ApexImage using (shaped)
open import Once.LinCore.ApexImageV using (ImgFactsV; ApexImageV)
import Once.LinCore.ExprBuild
import Once.LinCore.MachineLit
import Once.LinCore.FlatTop
import Once.LinCore.ExprApexO
import Once.LinCore.Lowered
import Once.IR
import Once.IRTy

module Once.LinCore.ApexOfV where

-- (`cim`: the compiler's image, `ApexImageV.imageV A tbl ir bf (arch-gp)`)
module _ {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
         (cim : AbstractTrace) where
  private
    FS = ArchSim.FS A
    module ML = Once.LinCore.MachineLit FS bw
    module XO = Once.LinCore.ExprApexO.ExprApexO FS bw tbl ir bf ML.wordOf ML.w-int ML.w-float
    module LO = Once.LinCore.Lowered (fs-numerics FS) (fs-ffi FS) bw

  -- ★ what the register lowering of the optimised core owes the apex
  record ObligationsV : Set₁ where
    field
      budget : ℕ
      tail   : AbstractTrace

      -- ★ the lowering of the optimised core: its runs are its image's, from its start
      lowered   : LO.Lowered {FS} XO.dsO XO.fO (Once.LinCore.FlatTop.Wι FS bw) []
      low-image : LO.Lowered.image lowered ≡ shaped budget tail
      low-start : LO.Lowered.start-fs lowered ≡ ArchSim.start A

      -- ★ the image's facts: the compiler's image, its shape, its table, its symbols
      facts : ImgFactsV A tbl ir bf cim budget tail

  -- ★★ the apex's `--vcode` record of them: the flat fields by `ApexOfO`'s route, unchanged
  apexOfV : ObligationsV → ApexImageV A tbl ir bf cim
  apexOfV ob = record
    { budget = budget ; tail = tail ; facts = facts
    ; flat-sound = subst₂ (FlatStepsAPI.Sound {FS}) low-image low-start (XO.flat-sound lowered)
    ; flat-ir    = subst₂ (λ im s → FlatShows FS im s (irProgram tbl ir)) low-image low-start (XO.flat-ir lowered) }
    where open ObligationsV ob
