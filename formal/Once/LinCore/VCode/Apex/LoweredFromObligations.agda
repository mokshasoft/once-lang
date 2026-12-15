-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.LoweredFromObligations (was `VApexLO`, T4b) — plan 0.159 (D743 items 4, 7): ★★ THE REGISTER
-- PATH'S `Lowered` FROM THE IMAGE CODE'S OBLIGATIONS. `VCode.Apex.Lowered.L.lowered`
-- with its `pv` and main's facts from the lowering's shape (`VCode.Shape.Program`):
-- the instance's program `VCode.Apex.Instance.I.Pv` is `funsOf (allK U) es 0` at ITS OWN
-- evidence `es` (`ev`: the evidence a metavariable, solved by unification,
-- never compared with another spelling, D700), so `VCode.Shape.Program.G` at that `es`
-- gives `pv` and main's.
--
-- Open (the shape unit's, D743 item 4's O1–O4, over ANY block evidence):
--   * `LS`: every key's image code shaped (`VCode.Shape.BlockFunction.BFv.Sh.LowSh`) at the
--     program `funsOf (allK U) es 0`;
--   * `LR`: its returns of the key's widths (`VCode.Shape.BlockFunction.BFv.LowRet`);
--   * `SM`, `RM`: main's `Shape` (at the same program; `VCode.Apex.MainSpelling`'s one
--     spelling, shared with its proof `VCode.Apex.MainShape`, D700) and `retF nothing`;
-- (discharged at the instance in `VCode.Apex.LoweredDischarged`)
-- and `decl` (this program's ops declared: `VCode.Apex.OptimisedFlat.declO` at the
-- optimised program), the arch's `rsig`, `I`, `kg`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.List.Base using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Bool.Base using (true; false)
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.Denotation.Program using (Declared-at)
import Once.IR.Semantics.Trace

module Once.LinCore.VCode.Apex.LoweredFromObligations (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig)
open import Once.LinCore.CoreOpt.Recognise.Table (fs-numerics Mach) using (isOp)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (univ; allK; module In; module Univ; module Program)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (module ProgramV)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst)
open import Once.LinCore.Apex.Lowered (fs-numerics Mach) (fs-ffi Mach) bw using (Lowered; module Lowered)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Check.FromShape
import Once.LinCore.VCode.Check.LivenessConverges
import Once.LinCore.VCode.Shape.Program
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Apex.Lowered
import Once.LinCore.VCode.Apex.MainSpelling

module O {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach)
         (decl : ∀ {s} → s ∈ Univ.ops (Program.U ds f)
               → Declared-at (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp Mach)) (Sig.info s) (SigOpInfo.sem (Sig.info s)))
         (rsig : ∀ e (s : Sig) → isOp e s ≡ true → ∀ ls → FrameSemantics.fs-rsig Mach (Sig.info s) ls ≡ true)
         (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst (fs-numerics Mach) {Mach} ro)
         (kg : k ≤ FrameSemantics.fs-gp Mach) where

  -- the instance's program (`VCode.Apex.Lowered.L.Pv`: `VCode.Apex.Instance.I.Pv` at the compiler's image parameter)
  Pv : List (VFun ℕ)
  Pv = Once.LinCore.VCode.Apex.Lowered.L.Pv Mach bw ds f k ro entry-frame entry-regs decl rsig I kg

  -- the block evidence, as a variable
  Ev : Set
  Ev = All (In.BIn (univ ds f)) (allK (univ ds f))

  -- the program over evidence `es` (`VCode.Shape.Program.G.VP`)
  VPE : Ev → List (VFun ℕ)
  VPE es = Once.LinCore.VCode.Shape.Program.G.VP (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es

  opaque
    unfolding Once.LinCore.VCode.Apex.Instance.I.Pv

    -- ★ the instance's program is the program over its own evidence (solved, not compared: D700)
    ev : Σ Ev λ es → Pv ≡ VPE es
    ev = _ , refl

  private
    es = proj₁ ev
    eq = proj₂ ev

  -- ★ the shape unit's obligations (D743 item 4: O1–O4), over any evidence
  LowSh : Set
  LowSh = ∀ es → Once.LinCore.VCode.Shape.Program.G.LowShE (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es

  LowRet : Set
  LowRet = Once.LinCore.VCode.Shape.Program.G.LowRetE (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es

  -- (main's code and its `Shape` in `VCode.Apex.MainSpelling`'s one spelling, shared with the proof: D700)
  MainSh : Set
  MainSh = ∀ es → Once.LinCore.VCode.Apex.MainSpelling.M.ShapeT Mach bw ds f k ro es (Once.LinCore.VCode.Apex.MainSpelling.M.mainV Mach bw ds f k ro)

  module _ (LS : LowSh) (LR : LowRet) (SM : MainSh)
           (RM : Once.LinCore.VCode.Check.Soundness.retF (fs-numerics Mach) nothing (ProgramV.mainV ds f (univ ds f) refl) ≡ true) where

    -- (`VCode.Apex.Lowered`'s own spellings throughout: a concrete function's facts are compared only syntactically, D700)

    -- ★ `pv` over the instance's program
    pv : All (Once.LinCore.VCode.Apex.Lowered.L.PvAt Mach bw ds f k ro entry-frame entry-regs decl rsig I kg) (Once.LinCore.VCode.Apex.Lowered.L.Pv Mach bw ds f k ro entry-frame entry-regs decl rsig I kg)
    pv = subst (λ X → All (λ g → Once.LinCore.VCode.Check.FromShape.P.V.Pv (fs-numerics Mach) {Mach} ldConst k ro X (Once.LinCore.VCode.Check.LivenessConverges.fix-ok (fs-numerics Mach)) (ProgramV.freeFns ds f (univ ds f) refl) g) X) (sym eq)
               (Once.LinCore.VCode.Shape.Program.G.pv-all (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es (ProgramV.freeFns ds f (univ ds f) refl) (LS es) LR)

    -- ★ main's, over main as a variable (its code never evaluated)
    mfG : ∀ g → Once.LinCore.VCode.Apex.MainSpelling.M.ShapeT Mach bw ds f k ro es g
        → Once.LinCore.VCode.Check.Soundness.retF (fs-numerics Mach) nothing g ≡ true
        → Once.LinCore.VCode.Apex.Lowered.L.PvAt Mach bw ds f k ro entry-frame entry-regs decl rsig I kg g × Once.LinCore.VCode.Check.Soundness.retF (fs-numerics Mach) nothing g ≡ true
    mfG g sh rt = subst (λ X → Once.LinCore.VCode.Check.FromShape.P.V.Pv (fs-numerics Mach) {Mach} ldConst k ro X (Once.LinCore.VCode.Check.LivenessConverges.fix-ok (fs-numerics Mach)) (ProgramV.freeFns ds f (univ ds f) refl) g
                             × Once.LinCore.VCode.Check.Soundness.retF (fs-numerics Mach) nothing g ≡ true) (sym eq)
                        (Once.LinCore.VCode.Shape.Program.G.main-at (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es (ProgramV.freeFns ds f (univ ds f) refl) g sh rt)

    -- at main, moved to `VCode.Apex.Lowered`'s name for it (one step: never compared but syntactically)
    eqM : Once.LinCore.VCode.Apex.MainSpelling.M.mainV Mach bw ds f k ro ≡ Once.LinCore.VCode.Apex.Lowered.L.mainV Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    eqM = refl

    mf : Once.LinCore.VCode.Apex.Lowered.L.MainAt Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    mf = subst (λ g → Once.LinCore.VCode.Apex.Lowered.L.PvAt Mach bw ds f k ro entry-frame entry-regs decl rsig I kg g × Once.LinCore.VCode.Check.Soundness.retF (fs-numerics Mach) nothing g ≡ true)
               {Once.LinCore.VCode.Apex.MainSpelling.M.mainV Mach bw ds f k ro} {Once.LinCore.VCode.Apex.Lowered.L.mainV Mach bw ds f k ro entry-frame entry-regs decl rsig I kg} eqM
               (mfG (Once.LinCore.VCode.Apex.MainSpelling.M.mainV Mach bw ds f k ro) (SM es) RM)

    -- ★★ THE REGISTER PATH'S `Lowered`, at the instance, from the image code's obligations
    lowered : Lowered {Mach} ds f (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw (FrameSemantics.fs-interp Mach)) []
    lowered = Once.LinCore.VCode.Apex.Lowered.L.lowered Mach bw ds f k ro entry-frame entry-regs decl rsig I kg pv mf

    -- its image and start, by definition (`VCode.Apex.Lowered`'s)
    lowered-image : Lowered.image lowered ≡ Once.LinCore.VCode.Apex.Lowered.L.image Mach bw ds f k ro entry-frame entry-regs decl rsig I kg
    lowered-image = Once.LinCore.VCode.Apex.Lowered.L.lowered-image Mach bw ds f k ro entry-frame entry-regs decl rsig I kg pv mf

    lowered-start : Lowered.start-fs lowered ≡ Once.LinCore.VCode.Apex.Lowered.L.fs₀ Mach bw ds f k ro entry-frame entry-regs decl rsig I kg pv mf
    lowered-start = Once.LinCore.VCode.Apex.Lowered.L.lowered-start Mach bw ds f k ro entry-frame entry-regs decl rsig I kg pv mf
