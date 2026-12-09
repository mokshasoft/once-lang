-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.VFlat — plan 0.159 (D743 item 7, D745, D749):
-- ★★ THE FIRST CATA'S FLAT THEOREM AT RiscV64, AT THE COMPILER'S
-- `--vcode` IMAGE.
--
-- For any world `ι` and bridged program (`bf`: master's IR `tbl`/`ir`, its
-- sources `tl`/`mpm`), at the arch's frame semantics, register count
-- (`arch-gp`), register SigOps (`RegSigop.reg-ops`, the backend's:
-- `VArchFacts.reg-ops-eq`) and any entry frame/registers: the compiler's
-- `--vcode` image `ExprImage.imageAtV … reg-ops (arch-gp) tl mpm` runs
-- soundly from `Interface.start-at` (the arch's `ArchSim.start` at its
-- entry) and its flat events are master's meaning of `irProgram tbl ir`.
--
-- The register lowering of the optimised core (`VFlatI.F.Lw`, O1–O4
-- discharged; its ops declared by `VFlatT.T.declT`) at the arch's `rsig`,
-- `I`, `kg`, its image and start equations (`VFlatI`), fed to `VFlatT`'s
-- flat theorem (`ExprApexO`, CoreOpt composed). The program is spelled as
-- the compiler's image spells it (`ExprImage.imageT`), written out: D700.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.List using (List)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Target.RiscV64.FrameInstantiation using (rv64-frame-semantics)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.ArchCorrectness.Interface using (FlatShows; start-at)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.Target.Arch using (riscv64; arch-gp)
import Once.CCC.Machine.SMCore
import Once.IR
import Once.IRTy
import Once.LinCore.CoreOptL
import Once.LinCore.ExprBuild
import Once.LinCore.ExprImage
import Once.CCC.Target.RiscV64.RegSigop
import Once.CCC.Target.RiscV64.VRSig
import Once.CCC.Target.RiscV64.VInst
import Once.LinCore.VFlatI
import Once.LinCore.VFlatT

module Once.CCC.Target.RiscV64.VFlat where

module At (ι : Interp) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
          (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (rv64-frame-semantics ι)) (Interp.sig (FrameSemantics.fs-interp (rv64-frame-semantics ι))) tbl ir)
          (entry-frame : FrameSemantics.Frame (rv64-frame-semantics ι)) (entry-regs : Once.CCC.Machine.SMCore.Registers (rv64-frame-semantics ι)) where

  -- ★★ the machine never faults on the compiler's `--vcode` image, from the entry…
  flat-sound : FlatStepsAPI.Sound {rv64-frame-semantics ι} (Once.LinCore.ExprImage.imageAtV (fs-numerics (rv64-frame-semantics ι)) Once.CCC.Target.RiscV64.RegSigop.reg-ops (arch-gp riscv64) (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)) (start-at (rv64-frame-semantics ι) entry-frame entry-regs)
  flat-sound = Once.LinCore.VFlatT.T.flat-sound (rv64-frame-semantics ι) tbl ir bf (arch-gp riscv64) Once.CCC.Target.RiscV64.RegSigop.reg-ops entry-frame entry-regs
                 (Once.LinCore.VFlatI.F.Lw (rv64-frame-semantics ι) (Once.LinCore.CoreOptL.optDefs (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) (arch-gp riscv64) Once.CCC.Target.RiscV64.RegSigop.reg-ops entry-frame entry-regs
                   (Once.LinCore.VFlatT.T.declT (rv64-frame-semantics ι) tbl ir bf) (Once.CCC.Target.RiscV64.VRSig.rsig-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.inst-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.kg-riscv64 ι))
                 (Once.LinCore.VFlatI.F.low-image (rv64-frame-semantics ι) (Once.LinCore.CoreOptL.optDefs (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) (arch-gp riscv64) Once.CCC.Target.RiscV64.RegSigop.reg-ops entry-frame entry-regs
                   (Once.LinCore.VFlatT.T.declT (rv64-frame-semantics ι) tbl ir bf) (Once.CCC.Target.RiscV64.VRSig.rsig-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.inst-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.kg-riscv64 ι))
                 (Once.LinCore.VFlatI.F.low-start (rv64-frame-semantics ι) (Once.LinCore.CoreOptL.optDefs (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) (arch-gp riscv64) Once.CCC.Target.RiscV64.RegSigop.reg-ops entry-frame entry-regs
                   (Once.LinCore.VFlatT.T.declT (rv64-frame-semantics ι) tbl ir bf) (Once.CCC.Target.RiscV64.VRSig.rsig-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.inst-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.kg-riscv64 ι))

  -- ★★ …and its flat events are master's meaning of the program (CoreOpt composed, D745)
  flat-ir : FlatShows (rv64-frame-semantics ι) (Once.LinCore.ExprImage.imageAtV (fs-numerics (rv64-frame-semantics ι)) Once.CCC.Target.RiscV64.RegSigop.reg-ops (arch-gp riscv64) (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)) (start-at (rv64-frame-semantics ι) entry-frame entry-regs) (irProgram tbl ir)
  flat-ir = Once.LinCore.VFlatT.T.flat-ir (rv64-frame-semantics ι) tbl ir bf (arch-gp riscv64) Once.CCC.Target.RiscV64.RegSigop.reg-ops entry-frame entry-regs
              (Once.LinCore.VFlatI.F.Lw (rv64-frame-semantics ι) (Once.LinCore.CoreOptL.optDefs (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) (arch-gp riscv64) Once.CCC.Target.RiscV64.RegSigop.reg-ops entry-frame entry-regs
                   (Once.LinCore.VFlatT.T.declT (rv64-frame-semantics ι) tbl ir bf) (Once.CCC.Target.RiscV64.VRSig.rsig-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.inst-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.kg-riscv64 ι))
              (Once.LinCore.VFlatI.F.low-image (rv64-frame-semantics ι) (Once.LinCore.CoreOptL.optDefs (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) (arch-gp riscv64) Once.CCC.Target.RiscV64.RegSigop.reg-ops entry-frame entry-regs
                   (Once.LinCore.VFlatT.T.declT (rv64-frame-semantics ι) tbl ir bf) (Once.CCC.Target.RiscV64.VRSig.rsig-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.inst-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.kg-riscv64 ι))
              (Once.LinCore.VFlatI.F.low-start (rv64-frame-semantics ι) (Once.LinCore.CoreOptL.optDefs (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf)))) (Once.LinCore.CoreOptL.opt (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.mainCore (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics (rv64-frame-semantics ι)) (Once.LinCore.ExprBuild.Bridged.tl bf))) (Once.LinCore.ExprBuild.Bridged.mpm bf))) (arch-gp riscv64) Once.CCC.Target.RiscV64.RegSigop.reg-ops entry-frame entry-regs
                   (Once.LinCore.VFlatT.T.declT (rv64-frame-semantics ι) tbl ir bf) (Once.CCC.Target.RiscV64.VRSig.rsig-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.inst-riscv64 ι) (Once.CCC.Target.RiscV64.VInst.kg-riscv64 ι))
