-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ApexOf — plan 0.159 RT (D538): ★ THE APEX'S RECORD FROM A
-- LOWERING'S OBLIGATIONS.
--
-- What any lowering of a bridged program owes the apex (`Obligations`): a
-- `Lowered` of the program's core (its runs as the flat machine's), whose
-- image is a shaped one (`c-start b ∷ t`) from the arch's start state, the
-- compiler's (`Compile.ImageAndFile.imageAt`), with the image's shape facts (D534,
-- D535: `Emitted`, `named-op`, no record word, `SymInv`). `apexOf` turns them
-- into `Apex.ImageInterface`: the flat fields by `FlatTop.ExprApexL` (any lowering),
-- the rest as given. The slot lowering discharges them (`ApexSlot.slot` is
-- `apexOf` of its own); the register lowering's are `VCode.Layers.lowered-of`
-- (its two layers) and its image's facts (R5).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows)
open import Once.Target.Backend using (Backend)
open import Data.Nat using (ℕ)
open import Data.List using (List; [])
open import Data.Maybe using (just)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (_≡_; subst; subst₂)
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
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.Apex.ImageInterface using (ApexImage; shaped)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.CCC.Machine.LeafPoints
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.ImageSyms
import Once.LinCore.Machine.Literals
import Once.LinCore.FlatTop
import Once.LinCore.Apex.Lowered
import Once.IR
import Once.IRTy

module Once.LinCore.ApexOf where

module _ {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir) where
  private
    FS = ArchSim.FS A
    module BF = Once.LinCore.Bridge.Program.Build.Bridged bf
    module ML = Once.LinCore.Machine.Literals FS bw
    module XL = Once.LinCore.FlatTop.ExprApexL FS bw tbl ir bf ML.wordOf ML.w-int ML.w-float
    module LO = Once.LinCore.Apex.Lowered (fs-numerics FS) (fs-ffi FS) bw
  open FlatMachine {FS} using (fetch)
  open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS (ArchSim.slot-size A) (ArchSim.word-eq A) using (Emitted)

  -- ★ what a lowering owes the apex
  record Obligations : Set₁ where
    field
      budget : ℕ
      tail   : AbstractTrace

      -- ★ the lowering: the core's runs are its image's, from its start
      lowered   : LO.Lowered {FS} XL.ds XL.f₀ (Once.LinCore.FlatTop.Wι FS bw) []
      low-image : LO.Lowered.image lowered ≡ shaped budget tail
      low-start : LO.Lowered.start-fs lowered ≡ ArchSim.start A

      -- ★ the image's facts (as `Apex.ImageInterface`'s)
      image-eq : shaped budget tail ≡ Once.LinCore.Compile.ImageAndFile.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) BF.tl BF.mpm
      emitted  : Emitted (shaped budget tail)
      rounded  : Once.CCC.Machine.LeafPoints.Rounded {FS} (FrameSemantics.frame-align FS) (shaped budget tail)
      named-op : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ room-checks (shaped budget tail)
               → Named (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) si
      no-lrec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
      no-srec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-store r (p-rec w)) → ⊥
      sym-inv  : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics FS) (fs-ffi FS) bw {FS}
                   (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) budget tail

  -- ★★ the apex's record of them
  apexOf : Obligations → ApexImage A tbl ir bf
  apexOf ob = record
    { budget = budget ; tail = tail ; image-eq = image-eq
    ; flat-sound = subst₂ (FlatStepsAPI.Sound {FS}) low-image low-start (XL.flat-sound lowered)
    ; flat-ir    = subst₂ (λ im s → FlatShows FS im s (irProgram tbl ir)) low-image low-start (XL.flat-ir lowered)
    ; emitted = emitted ; rounded = rounded ; named-op = named-op ; no-lrec = no-lrec ; no-srec = no-srec ; sym-inv = sym-inv }
    where open Obligations ob
