-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VTFnOwedI — plan 0.159 (D740): `o-tfn` at the apex
-- instance's spelling (`VApexI.I`: `fr` the emission's sizing, `Pv` a
-- definition naming `VFnOwed.F.Prog`), stated as `VBase.BB.Owed`'s field.
-- Given as `VTFnOwed.T.o-tfn-via Pv _ _ refl refl`: the program and its
-- evidence list are matched as lists, so `findFn` over the concrete
-- program is never compared (D700; `o-tfn-proof` against `Pv` would
-- evaluate the walk past main).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (just)
open import Data.Product using (_,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.CCC.Label using (e-thunk)

module Once.LinCore.VTFnOwedI (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Image (fs-numerics Mach) bw using (Key; BSig)
open import Once.LinCore.Keys (fs-numerics Mach) bw using (univ; allK; module ProgramW)
open import Once.LinCore.VCode (fs-numerics Mach) using (VFun; module Machine)
open import Once.LinCore.VLower (fs-numerics Mach) bw using (module Lowering)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (idx; tl)
open import Once.LinCore.MachineLit Mach bw using (ldConst; wordOf)
import Once.LinCore.VEmit
import Once.LinCore.VFnOwed
import Once.LinCore.VTFnOwed

module I {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) where

  fr : VFun ℕ → ℕ
  fr = Once.LinCore.VEmit.Emit.frOf (fs-numerics Mach) ldConst k ro

  Pv : List (VFun ℕ)
  Pv = Once.LinCore.VFnOwed.F.Prog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf

  o-tfn : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) {g}
        → Lowering.tramp (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) κ ≡ g ∷ []
        → Machine.findFn {Mach} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-thunk (tl (idx p))) ≡ just g
  o-tfn = Once.LinCore.VTFnOwed.T.o-tfn-via (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst fr wordOf Pv _ _ refl refl
