-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexLO — plan 0.159 (D743 items 4, 7): ★★ THE REGISTER
-- PATH'S `Lowered` FROM THE IMAGE CODE'S OBLIGATIONS. `VApexL.L.lowered`
-- with its `pv` and main's facts from the lowering's shape (`VShProgE`):
-- the instance's program `VApexI.I.Pv` is `funsOf (allK U) es 0` at ITS OWN
-- evidence `es` (`ev`: the evidence a metavariable, solved by unification,
-- never compared with another spelling, D700), so `VShProgE.G` at that `es`
-- gives `pv` and main's.
--
-- Open (the shape unit's, D743 item 4's O1–O4, over ANY block evidence):
--   * `LS`: every key's image code shaped (`VShBF.BFv.Sh.LowSh`) at the
--     program `funsOf (allK U) es 0`;
--   * `LR`: its returns of the key's widths (`VShBF.BFv.LowRet`);
--   * `SM`, `RM`: main's `Shape` (at the same program; `VApexMS`'s one
--     spelling, shared with its proof `VApexLSM`, D700) and `retF nothing`;
-- (discharged at the instance in `VApexLS`)
-- and `decl` (this program's ops declared: `ExprApexO.declO` at the
-- optimised program), the arch's `rsig`, `I`, `kg`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
open import Data.List using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Bool using (true)
open import Data.Maybe using (nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace

module Once.LinCore.VApexLO (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt (fs-numerics Mach) using (isAdd)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (univ; allK; module In; module Univ; module Program)
open import Once.LinCore.VLower (fs-numerics Mach) bw using (module ProgramV)
open import Once.LinCore.VCode (fs-numerics Mach) using (VFun)
open import Once.LinCore.MachineLit Mach bw using (ldConst)
open import Once.LinCore.Lowered (fs-numerics Mach) (fs-ffi Mach) bw using (Lowered; module Lowered)
import Once.LinCore.BudgetSound
import Once.LinCore.VCheckSound
import Once.LinCore.EmitRegEx
import Once.LinCore.VPvAll
import Once.LinCore.VPvFix
import Once.LinCore.VShProgE
import Once.LinCore.VApexI
import Once.LinCore.VApexFacts
import Once.LinCore.VApexL
import Once.LinCore.VApexMS

module O {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s)))
         (rsig : ∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig Mach (Sig.info s) ≡ true)
         (I : Once.LinCore.EmitRegEx.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- the instance's program (`VApexL.L.Pv`: `VApexI.I.Pv` at the compiler's image parameter)
  Pv : List (VFun ℕ)
  Pv = Once.LinCore.VApexL.L.Pv Mach bw ds f k ro entry-frame entry-regs decl rsig I kg

  -- the block evidence, as a variable
  Ev : Set
  Ev = All (In.BIn (univ ds f)) (allK (univ ds f))

  -- the program over evidence `es` (`VShProgE.G.VP`)
  VPE : Ev → List (VFun ℕ)
  VPE es = Once.LinCore.VShProgE.G.VP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es

  opaque
    unfolding Once.LinCore.VApexI.I.Pv

    -- ★ the instance's program is the program over its own evidence (solved, not compared: D700)
    ev : Σ Ev λ es → Pv ≡ VPE es
    ev = _ , refl

  private
    es = proj₁ ev
    eq = proj₂ ev

  -- ★ the shape unit's obligations (D743 item 4: O1–O4), over any evidence
  LowSh : Set
  LowSh = ∀ es → Once.LinCore.VShProgE.G.LowShE (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es

  LowRet : Set
  LowRet = Once.LinCore.VShProgE.G.LowRetE (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es

  -- (main's code and its `Shape` in `VApexMS`'s one spelling, shared with the proof: D700)
  MainSh : Set
  MainSh = ∀ es → Once.LinCore.VApexMS.M.ShapeT Mach bw ds f k ro es (Once.LinCore.VApexMS.M.mainV Mach bw ds f k ro)

  module _ (LS : LowSh) (LR : LowRet) (SM : MainSh)
           (RM : Once.LinCore.VCheckSound.retF (fs-numerics Mach) nothing (ProgramV.mainV ds f (univ ds f) refl) ≡ true) where

    -- (`VApexL`'s own spellings throughout: a concrete function's facts are compared only syntactically, D700)

    -- ★ `pv` over the instance's program
    pv : All (Once.LinCore.VApexL.L.PvAt Mach bw ds f k ro entry-frame entry-regs decl rsig I kg) (Once.LinCore.VApexL.L.Pv Mach bw ds f k ro entry-frame entry-regs decl rsig I kg)
    pv = subst (λ X → All (λ g → Once.LinCore.VPvAll.P.Pv (fs-numerics Mach) {Mach} ldConst k ro X (Once.LinCore.VPvFix.fix-ok (fs-numerics Mach)) g) X) (sym eq)
               (Once.LinCore.VShProgE.G.pv-all (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es (LS es) LR)

    -- ★ main's, over main as a variable (its code never evaluated)
    mfG : ∀ g → Once.LinCore.VApexMS.M.ShapeT Mach bw ds f k ro es g
        → Once.LinCore.VCheckSound.retF (fs-numerics Mach) nothing g ≡ true
        → Once.LinCore.VApexL.L.PvAt Mach bw ds f k ro entry-frame entry-regs decl rsig I kg g × Once.LinCore.VCheckSound.retF (fs-numerics Mach) nothing g ≡ true
    mfG g sh rt = subst (λ X → Once.LinCore.VPvAll.P.Pv (fs-numerics Mach) {Mach} ldConst k ro X (Once.LinCore.VPvFix.fix-ok (fs-numerics Mach)) g
                             × Once.LinCore.VCheckSound.retF (fs-numerics Mach) nothing g ≡ true) (sym eq)
                        (Once.LinCore.VShProgE.G.main-at (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es g sh rt)

    -- at main, moved to `VApexL`'s name for it (one step: never compared but syntactically)
    eqM : Once.LinCore.VApexMS.M.mainV Mach bw ds f k ro ≡ Once.LinCore.VApexL.L.mainV Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    eqM = refl

    mf : Once.LinCore.VApexL.L.MainAt Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    mf = subst (λ g → Once.LinCore.VApexL.L.PvAt Mach bw ds f k ro entry-frame entry-regs decl rsig I kg g × Once.LinCore.VCheckSound.retF (fs-numerics Mach) nothing g ≡ true)
               {Once.LinCore.VApexMS.M.mainV Mach bw ds f k ro} {Once.LinCore.VApexL.L.mainV Mach bw ds f k ro entry-frame entry-regs decl rsig I kg} eqM
               (mfG (Once.LinCore.VApexMS.M.mainV Mach bw ds f k ro) (SM es) RM)

    -- ★★ THE REGISTER PATH'S `Lowered`, at the instance, from the image code's obligations
    lowered : Lowered {Mach} ds f (Once.LinCore.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
    lowered = Once.LinCore.VApexL.L.lowered Mach bw ds f k ro entry-frame entry-regs decl rsig I kg pv mf

    -- its image and start, by definition (`VApexL`'s)
    lowered-image : Lowered.image lowered ≡ Once.LinCore.VApexL.L.image Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    lowered-image = Once.LinCore.VApexL.L.lowered-image Mach bw ds f k ro entry-frame entry-regs decl rsig I kg pv mf

    lowered-start : Lowered.start-fs lowered ≡ Once.LinCore.VApexL.L.fs₀ Mach bw ds f k ro entry-frame entry-regs decl rsig I kg pv mf
    lowered-start = Once.LinCore.VApexL.L.lowered-start Mach bw ds f k ro entry-frame entry-regs decl rsig I kg pv mf
