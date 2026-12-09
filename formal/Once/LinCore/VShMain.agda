-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShMain — plan 0.159, D743 item 4: ★ MAIN'S OWN FACTS for
-- `VEmitStart.Init` (`okM`, `rtM`, `pmM`) and the start's `pv` conjuncts
-- (`callsF`, `allIF`, `allSF`), from main's `Shape` and its having no
-- return (`retF nothing`). No parameters by definition (`params-main`);
-- the fused-load check of every function (`VPvFuse`); `validF` from
-- `Shape` (`VPvAll`).
-- What main owes is the image code's, as every block's (`VShBF.LowSh`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShMain (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool using (true)
open import Data.List using (List; [])
open import Data.Maybe using (nothing)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (One; Defs; LTm)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.VCode fmt using (VFun; module VFun)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VCheckSound fmt using (retF; callsF; allIF; allSF; module Valid)
import Once.LinCore.VPvAll
import Once.LinCore.VPvFix
import Once.LinCore.EmitVop

module M {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open ProgramW ds f (univ ds f) refl using (U; blocks-all)
  open ProgramV ds f (univ ds f) refl using (funsOf)
  open Once.LinCore.VPvAll.P fmt {FS} ldConst k ro (funsOf (allK U) blocks-all 0) (Once.LinCore.VPvFix.fix-ok fmt)
    using (Shape; Pv; pv-one; FzD)
  open Valid ldConst k ro using (validF)

  -- ★ main's facts, as `VEmitStart.Init` and the start read them
  -- (over main as a variable `g`: a user substitutes `mainV`, its code never compared, D700). `Pv g` is
  -- `validF g ≡ true × callsF VP g ≡ true × allIF vopI g ≡ true × allSF (FzD g) g ≡ true`
  MainFacts : VFun ℕ → Set
  MainFacts g = Pv g × retF nothing g ≡ true × VFun.params g ≡ []

  -- ★★ from main's shape, its having no return, and no parameters
  main-facts : ∀ g → Shape g → retF nothing g ≡ true → VFun.params g ≡ [] → MainFacts g
  main-facts g sh rt pm = pv-one g sh , rt , pm

  -- main has no parameters
  params-main : VFun.params (ProgramV.mainV ds f (univ ds f) refl) ≡ []
  params-main = refl
