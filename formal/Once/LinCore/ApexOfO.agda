-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ApexOfO — plan 0.159, D745: ★ THE APEX'S RECORD FROM A
-- LOWERING OF THE OPTIMISED CORE.
--
-- `ApexOf.Obligations` with its `lowered` over the core the lowering
-- receives (`CoreOptL.optDefs ds`/`CoreOptL.opt f₀`, `ExprApexO.dsO`/`fO`)
-- instead of the bridge's core; the flat fields by `ExprApexO` (the pass's
-- meaning and the bridge's composed), the rest as given.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows)
open import Once.Target.Backend using (Backend)
open import Data.Nat using (ℕ)
open import Data.List using (List; [])
open import Data.Maybe using (just)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; subst₂)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; instr-load; instr-store; s-word; p-rec; instr-sigop)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Adequacy.RewriteOwned using (Named)
open import Once.LinCore.Loader using (bw)
open import Once.LinCore.ApexImage using (ApexImage; shaped)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.LinCore.ExprBuild
import Once.LinCore.ExprImage
import Once.LinCore.ImageSyms
import Once.LinCore.MachineLit
import Once.LinCore.FlatTop
import Once.LinCore.ExprApexO
import Once.LinCore.Lowered
import Once.IR
import Once.IRTy

module Once.LinCore.ApexOfO where

module _ {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir) where
  private
    FS = ArchSim.FS A
    module BF = Once.LinCore.ExprBuild.Bridged bf
    module ML = Once.LinCore.MachineLit FS bw
    module XO = Once.LinCore.ExprApexO.ExprApexO FS bw tbl ir bf ML.wordOf ML.w-int ML.w-float
    module LO = Once.LinCore.Lowered (fs-numerics FS) (fs-ffi FS) bw
  open FlatMachine {FS} using (fetch)
  open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS (ArchSim.slot-size A) (ArchSim.word-eq A) using (Emitted)

  -- ★ the flat fields at any image and start a lowering of the optimised core runs from
  flat-sound-at : (Lw : LO.Lowered {FS} XO.dsO XO.fO (Once.LinCore.FlatTop.Wι FS bw) [])
                → ∀ {im s} → LO.Lowered.image Lw ≡ im → LO.Lowered.start-fs Lw ≡ s → FlatStepsAPI.Sound {FS} im s
  flat-sound-at Lw li ls = subst₂ (FlatStepsAPI.Sound {FS}) li ls (XO.flat-sound Lw)

  flat-ir-at : (Lw : LO.Lowered {FS} XO.dsO XO.fO (Once.LinCore.FlatTop.Wι FS bw) [])
             → ∀ {im s} → LO.Lowered.image Lw ≡ im → LO.Lowered.start-fs Lw ≡ s → FlatShows FS im s (irProgram tbl ir)
  flat-ir-at Lw li ls = subst₂ (λ im s → FlatShows FS im s (irProgram tbl ir)) li ls (XO.flat-ir Lw)

  -- ★ what a lowering of the optimised core owes the apex
  record ObligationsO : Set₁ where
    field
      budget : ℕ
      tail   : AbstractTrace

      -- ★ the lowering of the optimised core: its runs are its image's, from its start
      lowered   : LO.Lowered {FS} XO.dsO XO.fO (Once.LinCore.FlatTop.Wι FS bw) []
      low-image : LO.Lowered.image lowered ≡ shaped budget tail
      low-start : LO.Lowered.start-fs lowered ≡ ArchSim.start A

      -- ★ the image's facts (as `ApexImage`'s)
      image-eq : shaped budget tail ≡ Once.LinCore.ExprImage.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) BF.tl BF.mpm
      emitted  : Emitted (shaped budget tail)
      named-op : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ room-checks (shaped budget tail)
               → Named (Once.LinCore.ExprImage.blocksAt (fs-numerics FS) BF.tl BF.mpm) si
      no-lrec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
      no-srec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-store r (p-rec w)) → ⊥
      sym-inv  : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics FS) (fs-ffi FS) bw {FS}
                   (Once.LinCore.ExprImage.blocksAt (fs-numerics FS) BF.tl BF.mpm) budget tail

  -- ★★ the apex's record of them
  apexOfO : ObligationsO → ApexImage A tbl ir bf
  apexOfO ob = record
    { budget = budget ; tail = tail ; image-eq = image-eq
    ; flat-sound = flat-sound-at lowered low-image low-start
    ; flat-ir    = flat-ir-at lowered low-image low-start
    ; emitted = emitted ; named-op = named-op ; no-lrec = no-lrec ; no-srec = no-srec ; sym-inv = sym-inv }
    where open ObligationsO ob
