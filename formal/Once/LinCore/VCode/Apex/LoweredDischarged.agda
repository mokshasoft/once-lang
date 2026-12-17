-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.LoweredDischarged (was `VApexLS`, T4b) — plan 0.159 (D743 items 4, 7): ★★ THE REGISTER
-- PATH'S `Lowered` WITH THE IMAGE CODE'S OBLIGATIONS DISCHARGED.
-- `VCode.Apex.LoweredFromObligations.O.lowered` at the shape unit's O1–O4 (`VCode.Shape.LoweredProgram`): `LS`, `SM`
-- over any block evidence (`W.lowShW`, `W.mainShW`), `LR` at the
-- instance's own evidence (`proj₁ VCode.Apex.LoweredFromObligations.O.ev`, never compared with
-- another spelling, D700), `RM` over none (`R.mainRetW`).
--
-- Open: `decl` (this program's ops declared), the entry frame/registers,
-- and what the arch supplies (`I`, `kg`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using ([])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps; Registers)
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace

module Once.LinCore.VCode.Apex.LoweredDischarged (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (module Univ; module Program)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst)
open import Once.LinCore.Apex.Lowered (fs-numerics Mach) (fs-ffi Mach) bw using (Lowered)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Shape.LoweredProgram
import Once.LinCore.VCode.Apex.LoweredFromObligations
import Once.LinCore.VCode.Apex.MainShape

module S {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s)))
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- (O1) every key's image code shaped, at the instance's own evidence, the program's instructions covered
  LS : Once.LinCore.VCode.Apex.LoweredFromObligations.O.NoPush Mach bw ds f k ro entry-frame entry-regs decl I kg
     → Once.LinCore.VCode.Apex.LoweredFromObligations.O.LowSh Mach bw ds f k ro entry-frame entry-regs decl I kg
  LS = Once.LinCore.VCode.Shape.LoweredProgram.W.lowShW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro
         (proj₁ (Once.LinCore.VCode.Apex.LoweredFromObligations.O.ev Mach bw ds f k ro entry-frame entry-regs decl I kg))

  -- (O2) its returns of the key's widths, at the instance's own evidence
  LR : Once.LinCore.VCode.Apex.LoweredFromObligations.O.LowRet Mach bw ds f k ro entry-frame entry-regs decl I kg
  LR = Once.LinCore.VCode.Shape.LoweredProgram.W.lowRetW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro
         (proj₁ (Once.LinCore.VCode.Apex.LoweredFromObligations.O.ev Mach bw ds f k ro entry-frame entry-regs decl I kg))

  -- (O3) main's shape, over any evidence
  SM : Once.LinCore.VCode.Apex.LoweredFromObligations.O.MainSh Mach bw ds f k ro entry-frame entry-regs decl I kg
  SM = Once.LinCore.VCode.Apex.MainShape.M.SM Mach bw ds f k ro

  -- ★★ THE REGISTER PATH'S `Lowered`, O1–O4 discharged
  lowered : Once.LinCore.VCode.Apex.LoweredFromObligations.O.NoPush Mach bw ds f k ro entry-frame entry-regs decl I kg
          → Lowered {Mach} ds f (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  lowered np = Once.LinCore.VCode.Apex.LoweredFromObligations.O.lowered Mach bw ds f k ro entry-frame entry-regs decl I kg (LS np) LR SM
              (Once.LinCore.VCode.Shape.LoweredProgram.R.mainRetW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro)
