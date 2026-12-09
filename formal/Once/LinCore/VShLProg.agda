-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLProg — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★★★ WAVE 4'S (O1)–(O4) AT THE PROGRAM, in `VShProgE.G`'s own terms:
-- `LowShE`, `LowRetE`, main's `ShapeE` and its `retF nothing`, as
-- `VApexLO`'s `LS`, `LR`, `SM`, `RM` read them. The direct calls' check
-- (`CallH`) is `VShProgE.G.callOK-at` at `VShBF.callee-all` of (O2), which
-- needs no `CallH` (no circularity). Over the block evidence as a variable
-- `es` (D700: never two spellings of the evidence compared; `W`); main's
-- code as `ProgramV.mainV` spells it; main's return over no evidence (`R`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLProg (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (true)
open import Data.List using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (One; Defs; LTm)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode fmt using (VFun)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VCheckSound fmt using (retF)
open import Once.LinCore.NoCell fmt ans bw using (comp-nc)
open import Once.LinCore.VShBF fmt ans bw {FSm} using (argW)
open import Once.LinCore.VShLBase fmt bw {FSm} using (argWs; module L)
import Once.LinCore.VShBF
import Once.LinCore.VShProgE
import Once.LinCore.VShLTop

-- the two spellings of a key's argument words agree
argW≡ : ∀ σ → argWs σ ≡ argW σ
argW≡ (bsig nothing  A B) = refl
argW≡ (bsig (just E) A B) = refl

module W {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
         (es : All (In.BIn (univ ds f)) (allK (univ ds f))) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; start-in)
  open ProgramV ds f (univ ds f) refl using (funsOf; mainV)
  open In U using (lookupA)
  open Once.LinCore.VShBF.BFv fmt ans bw {FSm} U ncty using (callee-all)
  open Once.LinCore.VShProgE.G fmt ans bw {FSm} ds f ldConst k ro es using (callOK-at; LowShE; LowRetE; ShapeE)
  open Once.LinCore.VShLTop.Ob fmt ans bw {FSm} U ncty ldConst k ro (funsOf (allK U) es 0) using (lowSh; lowRet; mainSh; mainRet)
  open L U ncty ldConst (funsOf (allK U) es 0) nothing using (CallH)

  -- (O2)
  lowRetW : LowRetE
  lowRetW = lowRet

  -- ★ every direct call of a block passes the check, by its callee's widths (from (O2) alone)
  callH : CallH
  callH {σ} {κ} p as rs la lr = callOK-at {σ} {κ} p (callee-all lowRet {σ} (idx p) κ (lookupA es p)) as rs (trans la (argW≡ σ)) lr

  -- (O1)
  lowShW : LowShE
  lowShW = lowSh callH

  -- (O3): main's shape
  mainShW : ShapeE mainV
  mainShW = mainSh callH (e-fn (nameOf (length (allK U)))) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt) (comp-nc ds f tt)

-- (O4): main returns nothing (no evidence read: `retF` reads no program)
module R {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; start-in)
  open ProgramV ds f (univ ds f) refl using (mainV)
  open Once.LinCore.VShLTop.Ob fmt ans bw {FSm} U ncty ldConst k ro [] using (mainRet)

  mainRetW : retF nothing mainV ≡ true
  mainRetW = mainRet (e-fn (nameOf (length (allK U)))) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt) (comp-nc ds f tt)
