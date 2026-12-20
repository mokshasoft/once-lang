-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Top.PushOwed — plan 0.159 arm 2 (tree-general) B: ★ WHAT A PROGRAM IN THE PUSH MODE OWES, at the
-- file's route (`VCode.Top.File`). A program the check accepts with functions in the push mode
-- (`VCode.Passes.Compiled.PushCovered`: a free bare function that keeps, pops, asks room) takes the covered
-- programs' route (`VCode.Top.Route`, the arch layer: its push cases owed in `FlatCore.EventDispatch.PushOwed`), given
--   * the flat theorem at its image (`flat-sound`, `flat-ir`): the emission's simulation in the push mode (the relation
--     with pushed frames, `Spikes/SepFlat/PushFrames`) and the VCode run's meaning;
-- (the image's facts are proved: `Image.Facts.factsV`, `Image.ExternalMiss.ext-missV` at `PushCovered`, D824).
-- Each is discharged by its proof over `PushCovered`; the module goes then. A program the widened check refuses is
-- still owed whole (`VCode.Top.Uncovered`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List)
open import Data.Product.Base using (proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)
open import Once.CCC.Machine.SMCore using (AbstractTrace; module RegOps)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.VCode.Apex.Image using (ImgFactsV)
import Once.LinCore.Compile.Loader
import Once.LinCore.Image.Universe
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Bridge.Program.OpsDeclared
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.CoreOpt.LentOpsKept
import Once.LinCore.ImageSyms
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.Compile.ImageAndFile
import Once.IR
import Once.IRTy
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.OfProgram
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Passes.Compiled
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Data.Bool.Base using (Bool)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; instr-sigop)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c; flt-c)
open import Once.LinCore.Bridge.Program.ExternalNames using (ExtOK)
import Once.LinCore.Core.Syntax
import Once.LinCore.Lower
import Once.LinCore.Bridge.Program.ExternalOps
import Once.LinCore.VCode.Apex.Image
open import Once.LinCore.Apex.ExternalMiss using (BlockEnvSound)
import Once.LinCore.VCode.Top.FlatFacts

module Once.LinCore.VCode.Top.PushOwed {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) where

module _ (ok : Once.LinCore.VCode.Top.FlatFacts.PushCovered A tbl ir bf k inl al) where
  postulate
    flat-sound : Once.LinCore.VCode.Top.FlatFacts.FlatSoundAt A tbl ir bf k inl al
    flat-ir    : Once.LinCore.VCode.Top.FlatFacts.FlatIrAt A tbl ir bf k inl al
