-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexLS — plan 0.159 (D743 items 4, 7): ★★ THE REGISTER
-- PATH'S `Lowered` WITH THE IMAGE CODE'S OBLIGATIONS DISCHARGED.
-- `VApexLO.O.lowered` at the shape unit's O1–O4 (`VShLProg`): `LS`, `SM`
-- over any block evidence (`W.lowShW`, `W.mainShW`), `LR` at the
-- instance's own evidence (`proj₁ VApexLO.O.ev`, never compared with
-- another spelling, D700), `RM` over none (`R.mainRetW`).
--
-- Open: `decl` (this program's ops declared), the entry frame/registers,
-- and what the arch supplies (`rsig`, `I`, `kg`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using ([])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps; Registers)
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace

module Once.LinCore.VApexLS (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt (fs-numerics Mach) using (isAdd)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (module Univ; module Program)
open import Once.LinCore.MachineLit Mach bw using (ldConst)
open import Once.LinCore.Lowered (fs-numerics Mach) (fs-ffi Mach) bw using (Lowered)
import Once.LinCore.BudgetSound
import Once.LinCore.EmitRegEx
import Once.LinCore.VShLProg
import Once.LinCore.VApexLO
import Once.LinCore.VApexLSM

module S {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s)))
         (rsig : ∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig Mach (Sig.info s) ≡ true)
         (I : Once.LinCore.EmitRegEx.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- (O1) every key's image code shaped, over any evidence
  LS : Once.LinCore.VApexLO.O.LowSh Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
  LS es = Once.LinCore.VShLProg.W.lowShW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es

  -- (O2) its returns of the key's widths, at the instance's own evidence
  LR : Once.LinCore.VApexLO.O.LowRet Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
  LR = Once.LinCore.VShLProg.W.lowRetW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro
         (proj₁ (Once.LinCore.VApexLO.O.ev Mach bw ds f k ro entry-frame entry-regs decl rsig I kg))

  -- (O3) main's shape, over any evidence
  SM : Once.LinCore.VApexLO.O.MainSh Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
  SM = Once.LinCore.VApexLSM.M.SM Mach bw ds f k ro

  -- ★★ THE REGISTER PATH'S `Lowered`, O1–O4 discharged
  lowered : Lowered {Mach} ds f (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
  lowered = Once.LinCore.VApexLO.O.lowered Mach bw ds f k ro entry-frame entry-regs decl rsig I kg LS LR SM
              (Once.LinCore.VShLProg.R.mainRetW (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro)
