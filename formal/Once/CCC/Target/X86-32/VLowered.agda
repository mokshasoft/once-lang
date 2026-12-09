-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.VLowered — plan 0.159 (D743 item 7): ★★ the register
-- path's `Lowered` at X86-32: `VApexLO.O.lowered` at the arch's frame semantics
-- (any world `ι`), its register count (`arch-gp`) and register SigOps
-- (`RegSigop.reg-ops`), with the arch's facts: `rsig` (`VRSig`), the
-- instantiation and register bound (`VInst`). The block width `bw` is the
-- loader's (`Loader.bw`, the compiler's).
--
-- Open: `decl` (the program's ops declared by `ι`; at the compiled program
-- `ExprApexO.declO`) and the image code's shape obligations `LS`, `LR`,
-- `SM`, `RM` (`VApexLO.O`; D743 item 4).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool using (true)
open import Data.List using ([])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Denotation.Program using (Declared-at)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Target.X86-32.FrameInstantiation using (x86-32-frame-semantics)
open import Once.Target.Arch using (x86-32; arch-gp)
open import Once.LinCore.Loader using (bw)
import Once.CCC.Machine.SMCore
import Once.CCC.Target.X86-32.RegSigop
import Once.CCC.Target.X86-32.VRSig
import Once.CCC.Target.X86-32.VInst
import Once.LinCore.Core
import Once.LinCore.Keys
import Once.LinCore.VLower
import Once.LinCore.VCheckSound
import Once.LinCore.Lowered
import Once.LinCore.BudgetSound
import Once.LinCore.VApexLO

module Once.CCC.Target.X86-32.VLowered where

module Lw (ι : Interp) {Γ} (ds : Once.LinCore.Core.Defs (fs-numerics (x86-32-frame-semantics ι)) Γ)
          (f : Once.LinCore.Core.LTm (fs-numerics (x86-32-frame-semantics ι)) Γ Once.LinCore.Core.One Once.LinCore.Core.One)
          (entry-frame : FrameSemantics.Frame (x86-32-frame-semantics ι)) (entry-regs : Once.CCC.Machine.SMCore.Registers (x86-32-frame-semantics ι))
          -- this program's ops declared by the world (`ExprApexO.declO` at the compiled program)
          (decl : ∀ {s} → s ∈ Once.LinCore.Keys.Univ.ops (Once.LinCore.Keys.Program.U (fs-numerics (x86-32-frame-semantics ι)) bw ds f)
                → Declared-at (Once.IR.Semantics.Trace.Interp.sig ι) (Once.LinCore.Core.Sig.info s) (SigOpInfo.sem (Once.LinCore.Core.Sig.info s))) where

  -- the image code's obligations (`VApexLO.O`) at X86-32
  LowSh LowRet MainSh : Set
  LowSh  = Once.LinCore.VApexLO.O.LowSh (x86-32-frame-semantics ι) bw ds f (arch-gp x86-32) Once.CCC.Target.X86-32.RegSigop.reg-ops entry-frame entry-regs decl
             (Once.CCC.Target.X86-32.VRSig.rsig-x86-32 ι) (Once.CCC.Target.X86-32.VInst.inst-x86-32 ι) (Once.CCC.Target.X86-32.VInst.kg-x86-32 ι)
  LowRet = Once.LinCore.VApexLO.O.LowRet (x86-32-frame-semantics ι) bw ds f (arch-gp x86-32) Once.CCC.Target.X86-32.RegSigop.reg-ops entry-frame entry-regs decl
             (Once.CCC.Target.X86-32.VRSig.rsig-x86-32 ι) (Once.CCC.Target.X86-32.VInst.inst-x86-32 ι) (Once.CCC.Target.X86-32.VInst.kg-x86-32 ι)
  MainSh = Once.LinCore.VApexLO.O.MainSh (x86-32-frame-semantics ι) bw ds f (arch-gp x86-32) Once.CCC.Target.X86-32.RegSigop.reg-ops entry-frame entry-regs decl
             (Once.CCC.Target.X86-32.VRSig.rsig-x86-32 ι) (Once.CCC.Target.X86-32.VInst.inst-x86-32 ι) (Once.CCC.Target.X86-32.VInst.kg-x86-32 ι)

  -- ★★ the register path's `Lowered` at X86-32
  lowered : LowSh → LowRet → MainSh
          → Once.LinCore.VCheckSound.retF (fs-numerics (x86-32-frame-semantics ι)) nothing
              (Once.LinCore.VLower.ProgramV.mainV (fs-numerics (x86-32-frame-semantics ι)) bw ds f (Once.LinCore.Keys.univ (fs-numerics (x86-32-frame-semantics ι)) bw ds f) refl) ≡ true
          → Once.LinCore.Lowered.Lowered (fs-numerics (x86-32-frame-semantics ι)) (fs-ffi (x86-32-frame-semantics ι)) bw {x86-32-frame-semantics ι} ds f
              (Once.LinCore.BudgetSound.W.Wι (fs-numerics (x86-32-frame-semantics ι)) (fs-ffi (x86-32-frame-semantics ι)) bw ι) []
  lowered LS LR SM RM =
    Once.LinCore.VApexLO.O.lowered (x86-32-frame-semantics ι) bw ds f (arch-gp x86-32) Once.CCC.Target.X86-32.RegSigop.reg-ops entry-frame entry-regs decl
      (Once.CCC.Target.X86-32.VRSig.rsig-x86-32 ι) (Once.CCC.Target.X86-32.VInst.inst-x86-32 ι) (Once.CCC.Target.X86-32.VInst.kg-x86-32 ι) LS LR SM RM
