-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.LoweredProgram — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★★★ WAVE 4'S (O1)–(O4) AT THE PROGRAM, in `VCode.Shape.Program.G`'s own terms (was `Shape.Lowering` § Program:
-- apart, so the lowering's invariant reads no block function):
-- `LowShE`, `LowRetE`, main's `ShapeE` and its `retF nothing`, as
-- `VCode.Apex.LoweredFromObligations`'s `LS`, `LR`, `SM`, `RM` read them. The direct calls' check
-- (`CallH`) is `VCode.Shape.Program.G.callH-of` at (O2), which needs no `CallH` (no circularity). Over the block
-- evidence as a variable `es` (D700: never two spellings of the evidence compared; `W`); main's
-- code as `ProgramV.mainV` spells it; main's return over no evidence (`R`).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.VCode.Shape.LoweredProgram (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool.Base using (true)
open import Data.Maybe.Base using (nothing)
open import Data.List.Base using ([]; _∷_; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Data.Product.Base using (_,_)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Core.Syntax fmt using (Defs; LTm; One)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module ProgramV)
open import Once.LinCore.VCode.Check.Soundness fmt using (retF)
open import Once.LinCore.Image.NoCellPart fmt ans bw using (comp-nc)
import Once.LinCore.VCode.Shape.Program
open import Once.LinCore.VCode.Shape.OwedArms fmt ans bw {FSm} using (arm-ret; arm-sh)
open import Once.LinCore.VCode.Shape.Lowering fmt ans bw {FSm} using (module L; module Ob)

module W {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
         (es : All (In.BIn (univ ds f)) (allK (univ ds f))) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; start-in)
  open ProgramV ds f (univ ds f) refl using (funsOf; mainV)
  open Once.LinCore.VCode.Shape.Program.G fmt ans bw {FSm} ds f ldConst k ro es using (callH-of; LowShE; LowRetE; ShapeE; NoPush)
  open Ob U ncty ldConst k ro (funsOf (allK U) es 0) using (lowSh; lowRet; mainSh; mainRet)
  open L U ncty ldConst (funsOf (allK U) es 0) nothing using (CallH)

  -- (O2)
  lowRetW : LowRetE
  lowRetW = lowRet , arm-ret U ncty

  -- ★ every direct call of a block passes the check, by its callee's widths (from (O2) alone)
  callH : CallH
  callH {σ} {κ} = callH-of lowRetW {σ} {κ}

  -- (O1)
  lowShW : NoPush (funsOf (allK U) es 0) → LowShE
  lowShW np = lowSh callH , arm-sh U ncty ldConst k ro (funsOf (allK U) es 0) , np

  -- (O3): main's shape
  mainShW : ShapeE mainV
  mainShW = mainSh callH (e-fn (nameOf (length (allK U)))) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt) (comp-nc ds f tt)

-- (O4): main returns nothing (no evidence read: `retF` reads no program)
module R {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; start-in)
  open ProgramV ds f (univ ds f) refl using (mainV)
  open Ob U ncty ldConst k ro [] using (mainRet)

  mainRetW : retF nothing mainV ≡ true
  mainRetW = mainRet (e-fn (nameOf (length (allK U)))) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt) (comp-nc ds f tt)
