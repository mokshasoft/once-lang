-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VTopFlat — plan 0.159 (D743 item 7, D745, D750): ★ THE
-- FIRST CATA'S FLAT THEOREM AT ANY `ArchSim`, IN THE APEX ROUTE'S
-- SPELLING.
--
-- `Target/<arch>/VFlat`'s composition (`VFlatI.F` → `VFlatT.T`) at the
-- simulation's own flat machine (`ArchSim.FS A`), the backend's register
-- SigOps (`Backend.reg-ops B`) and the simulation's entry frame/registers:
-- so the image is the compiler's `--vcode` image exactly as
-- `ApexImageV.imageV A tbl ir bf k` unfolds (`ExprImage.imageAtV
-- (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl mpm`) and the start
-- is `ArchSim.start A` (`= start-at FS entry-frame entry-regs`, by its
-- definition). No arch is named (no Sim cone); the arch supplies only its
-- register facts (`rsig`, `I`, `kg`; per arch `VRSig`/`VInst`, at the sim's
-- `FS` by unfolding). The optimised core is written out as the compiler's
-- image spells it, never named (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using (List)
open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows; start-at)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.Denotation.Program using (IRFun; irProgram)
import Once.IR
import Once.IRTy
import Once.LinCore.Core
import Once.LinCore.CoreOpt
import Once.LinCore.CoreOptL
import Once.LinCore.EmitRegEx
import Once.LinCore.ExprBuild
import Once.LinCore.ExprImage
import Once.LinCore.VFlatI
import Once.LinCore.VFlatT

module Once.LinCore.VTopFlat {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun)
       (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
       (k : ℕ)
       -- the arch's register facts, at the simulation's machine and the backend's register SigOps
       (rsig : ∀ (s : Once.LinCore.Core.Sig (fs-numerics (ArchSim.FS A))) → Once.LinCore.CoreOpt.isAdd (fs-numerics (ArchSim.FS A)) s ≡ true
             → FrameSemantics.fs-rsig (ArchSim.FS A) (Once.LinCore.Core.Sig.info s) ≡ true)
       (I : Once.LinCore.EmitRegEx.Inst (fs-numerics (ArchSim.FS A)) {ArchSim.FS A} (Backend.reg-ops B))
       (kg : k ≤ FrameSemantics.fs-gp (ArchSim.FS A)) where

-- ★★ the machine never faults on the compiler's `--vcode` image, from the simulation's start…
flat-sound : FlatStepsAPI.Sound {ArchSim.FS A} (Once.LinCore.ExprImage.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)) (start-at (ArchSim.FS A) (ArchSim.entry-frame A) (ArchSim.entry-regs A))
flat-sound = Once.LinCore.VFlatT.T.flat-sound (ArchSim.FS A) tbl ir bf k (Backend.reg-ops B) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
               (Once.LinCore.VFlatI.F.Lw (ArchSim.FS A) (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) k (Backend.reg-ops B) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
                 (Once.LinCore.VFlatT.T.declT (ArchSim.FS A) tbl ir bf) rsig I kg)
               (Once.LinCore.VFlatI.F.low-image (ArchSim.FS A) (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) k (Backend.reg-ops B) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
                 (Once.LinCore.VFlatT.T.declT (ArchSim.FS A) tbl ir bf) rsig I kg)
               (Once.LinCore.VFlatI.F.low-start (ArchSim.FS A) (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) k (Backend.reg-ops B) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
                 (Once.LinCore.VFlatT.T.declT (ArchSim.FS A) tbl ir bf) rsig I kg)

-- ★★ …and its flat events are master's meaning of the program (CoreOpt composed, D745)
flat-ir : FlatShows (ArchSim.FS A) (Once.LinCore.ExprImage.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)) (start-at (ArchSim.FS A) (ArchSim.entry-frame A) (ArchSim.entry-regs A)) (irProgram tbl ir)
flat-ir = Once.LinCore.VFlatT.T.flat-ir (ArchSim.FS A) tbl ir bf k (Backend.reg-ops B) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
            (Once.LinCore.VFlatI.F.Lw (ArchSim.FS A) (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) k (Backend.reg-ops B) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
              (Once.LinCore.VFlatT.T.declT (ArchSim.FS A) tbl ir bf) rsig I kg)
            (Once.LinCore.VFlatI.F.low-image (ArchSim.FS A) (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) k (Backend.reg-ops B) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
              (Once.LinCore.VFlatT.T.declT (ArchSim.FS A) tbl ir bf) rsig I kg)
            (Once.LinCore.VFlatI.F.low-start (ArchSim.FS A) (Once.LinCore.CoreOptL.optDefs (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (ArchSim.FS A)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) k (Backend.reg-ops B) (ArchSim.entry-frame A) (ArchSim.entry-regs A)
              (Once.LinCore.VFlatT.T.declT (ArchSim.FS A) tbl ir bf) rsig I kg)
