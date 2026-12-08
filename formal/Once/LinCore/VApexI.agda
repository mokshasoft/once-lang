-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexI — plan 0.159 R2b: ★ THE APEX INSTANCE AND ITS PROVED
-- FACTS, named once, away from `VBase`'s cone (loading it leaves `VApex`
-- no heap to spare). The instance: a machine `Mach` (the core's format and
-- answers its own), its literal load and words (`MachineLit`), the
-- emission's sizing (`VEmit.Emit.frOf`), the lowering's program
-- (`VFnOwed.F.Prog`, the recognised folds found by `find-fold`) and main's
-- start memory after `c-start` (`VOwedApex.Start.m₀`). Each fact below is
-- `VBase.BB.Owed`'s field of its name, at this instance:
--
--   * `arch` (`VStepSum.SumArch`): the add on registers in a frame of two
--     (`Rx.rx2`, from the arch's `rsig`: `VApexArch`), every `frOf` frame
--     has two (`Fr.frOf-2`), the literals and an `Int`'s word (`VSumLit`),
--     the widths (`VOwedApexM.bits`);
--   * `o-lit`, `o-run₀`, `o-fs₀`, `o-start-log`, `o-fr`, `o-made`, `o-fn`
--     (D739).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
import Data.Nat
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; _∷_)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (e-fn; e-thunk)

module Once.LinCore.VApexI (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm; Tm; Sig; LF∙; μt)
open import Once.LinCore.CoreOpt (fs-numerics Mach) using (isAdd; sumFold?)
open import Once.LinCore.Image (fs-numerics Mach) bw using (Key; BSig; bsig; kfold)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (univ; allK; module ProgramW)
open import Once.LinCore.Values (fs-numerics Mach) bw using (wsz)
open import Once.LinCore.VCode (fs-numerics Mach) using (VFun; module VFun; module Step; module Machine)
open import Once.LinCore.VLower (fs-numerics Mach) bw using (module Lowering; cellW; muLay)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (nameOf; idx; tl)
open import Once.LinCore.VBaseCall (fs-numerics Mach) (fs-ffi Mach) bw using (NotSum)
open import Once.LinCore.LayerSim (fs-numerics Mach) (fs-ffi Mach) bw using (locOf)
open import Once.LinCore.MachineLit Mach bw using (ldConst; wordOf)
import Once.LinCore.VEmit
import Once.LinCore.VFit
import Once.LinCore.VRel
import Once.LinCore.VBaseE
import Once.LinCore.VLoad
import Once.LinCore.VFnOwed
import Once.LinCore.VTFnOwed
import Once.LinCore.VOwedApex
import Once.LinCore.VOwedApexM
import Once.LinCore.VSumLit
import Once.LinCore.VStepSum

module I {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         -- the emission's register count and the arch's register SigOps (`VEmit.Emit`)
         (k : ℕ) (ro : RegOps)
         -- master's start state's frame and registers, and the image the flat machine runs
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  ----------------------------------------------------------------------
  -- ★ the instance (no module of the cone is applied: an application copies its whole signature)
  ----------------------------------------------------------------------

  -- ★ (opaque: a user of the instance never unfolds the program, its sizing or its start memory.
  -- `VBase.BB`'s statements (`Case`: `Land … Pv`, `KIn`) at the concrete names would otherwise reduce
  -- through the lowering when a record field's type is elaborated: past 3.5 GB in `VApex`)
  opaque
    fr : VFun ℕ → ℕ
    fr = Once.LinCore.VEmit.Emit.frOf (fs-numerics Mach) ldConst k ro

    Pv : List (VFun ℕ)
    Pv = Once.LinCore.VFnOwed.F.Prog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf

    m₀ : Step.Mem {Mach} {ℕ} Data.Nat._≟_ ldConst
    m₀ = Once.LinCore.VOwedApex.Start.m₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A)
           (p : (bsig (just E) (μt F) A , kfold ds′ F alg) ∈ allK (univ ds f)) {r}
       → sumFold? F alg ≡ just r
       → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
         ≡ just (Lowering.sumFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                   (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)
    fP = Once.LinCore.VFnOwed.F.find-fold (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf

  -- the fold arm's target facts' record, at the instance
  SumArch : Set₁
  SumArch = Once.LinCore.VStepSum.SS.SumArch (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv fP

  -- ★ the facts, proved over the instance's definitions
  opaque
    unfolding fr Pv m₀ fP

    -- (`rsig`: the arch computes a recognised add on registers, `VApexArch.rsig-x86-64` / `-x86-32` / `-riscv64`)
    arch : (∀ (s : Sig) → isAdd s ≡ true → FrameSemantics.fs-rsig Mach (Sig.info s) ≡ true) → SumArch
    arch rsig = record
      { rx       = Once.LinCore.VOwedApex.Rx.rx2 (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) (ProgramW.ncty ds f (univ ds f) refl)
                     wordOf ldConst fr Pv k ro rsig
      ; fr2      = Once.LinCore.VOwedApex.Fr.frOf-2 (fs-numerics Mach) (fs-ffi Mach) bw ldConst k ro
      ; litW     = Once.LinCore.VSumLit.LL.litW Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; lit-out  = Once.LinCore.VSumLit.LL.lit-out Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; lit-kept = Once.LinCore.VSumLit.LL.lit-kept Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; lit-int  = Once.LinCore.VSumLit.LL.lit-int Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; w-int    = Once.LinCore.VSumLit.LL.w-int Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv
      ; bits     = Once.LinCore.VOwedApexM.M.bits Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv }

    ----------------------------------------------------------------------
    -- ★ the apex facts (D739), at the instance
    ----------------------------------------------------------------------

    o-lit : Once.LinCore.VLoad.L.LitOK (fs-numerics Mach) (fs-ffi Mach) bw {Mach} (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) wordOf ldConst fr Pv
    o-lit = Once.LinCore.VOwedApexM.M.lit-ok Mach bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) fr Pv

    o-run₀ : LocState.halted (locOf {Mach} ldConst fr (Once.LinCore.VBaseE.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv m₀)) ≡ false
    o-run₀ = Once.LinCore.VOwedApex.Start.o-run₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    o-fs₀ : Once.LinCore.VRel.R.FrameOK (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf (Once.LinCore.VBaseE.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv m₀)
    o-fs₀ = Once.LinCore.VOwedApex.Start.o-fs₀ (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    o-start-log : LocState.ev-log (locOf {Mach} ldConst fr (Once.LinCore.VBaseE.EB.vstart (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv m₀)) ≡ []
    o-start-log = Once.LinCore.VOwedApex.Start.o-start-log (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv entry-frame entry-regs image

    o-fr : ∀ g → Once.LinCore.VFit.F.Made (fs-numerics Mach) bw {Mach} ldConst fr g → VFun.frame g ≤ fr g
    o-fr = Once.LinCore.VOwedApex.Fr.made-frOf (fs-numerics Mach) (fs-ffi Mach) bw ldConst k ro

    o-made : All (Once.LinCore.VFit.F.Made (fs-numerics Mach) bw {Mach} ldConst fr) Pv
    -- (D700: `made-prog`'s list is spelled over `VOwedApex.Made`'s module copies, `Pv` over `VFnOwed.F`'s;
    -- comparing the two spellings evaluates the universe's evidence, 148 s. `made-funs` at metas unifies
    -- with `Pv`'s own `funsOf` term instead: 77 ms)
    o-made = refl ∷ Once.LinCore.VOwedApex.Made.made-funs (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr _ _ _

    o-fn : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) → NotSum κ
         → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
           ≡ just (Once.LinCore.VRel.R.rootFun (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf
                     (Once.LinCore.VRel.R.r-blk p))
    o-fn = Once.LinCore.VFnOwed.F.o-fn-proof (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf

    -- (D740) a key's trampoline is found under its index's thunk name (`VTFnOwed`: the program matched as a list)
    o-tfn : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) {g}
          → Lowering.tramp (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) κ ≡ g ∷ []
          → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-thunk (tl (idx p))) ≡ just g
    o-tfn = Once.LinCore.VTFnOwed.T.o-tfn-via (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv _ _ refl refl
