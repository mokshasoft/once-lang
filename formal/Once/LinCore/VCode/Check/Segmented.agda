-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.Segmented — plan 0.159 (D931): ★ WHAT THE STACK'S SEGMENTS READ OF A PROGRAM, and that it is
-- decided: its functions' names apart, their jumps' targets their own, and a function with a frame register emitted
-- one instruction for one. Three of `Check.Program.P.ProgOK`'s facts, so a program the simulation's cover refuses for
-- another reason (an instruction with no proof yet) has segments all the same.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Check.Segmented (FS : FrameSemantics) where

open import Data.Bool using (true)
import Data.Bool.Properties
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Nat using (ℕ)
open import Data.Product using (_×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (Dec; yes; ¬?)
open import Relation.Nullary.Decidable using (map′; _×-dec_; _→-dec_)
open import Once.CCC.Label using (_≟ᴱ_)
open import Once.CCC.Machine.SMCore using (RegOps; AbstractTrace)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun; module VFun)
open import Once.LinCore.VCode.Check.Soundness (fs-numerics FS) using (targetsF)
open import Once.LinCore.VCode.Emit.ImageFacts (fs-numerics FS) {FS} using (NamesU)
open import Once.LinCore.VCode.Passes.Compiled FS using (Compiled; module Compiled; PushCovered)
import Once.LinCore.VCode.Check.Program
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.FramedProgram

module _ {k : ℕ} {ro : RegOps} {im : AbstractTrace} (c : Compiled k ro im) where
  open Compiled c
  open Once.LinCore.VCode.Image.FramedProgram.FramedProgram (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst
         (Once.LinCore.VCode.Image.EveryInstruction.ld-loader (fs-numerics FS) {FS}) k ro H free using (Checked)
  private
    module CP = Once.LinCore.VCode.Check.Program.P (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP
                  using (checkedF; module ProgOK; module FunIs)

  record Segmented : Set where
    constructor segmented
    field
      apart        : NamesU (mainF ∷ VP)
      main-targets : targetsF mainF ≡ true
      targets      : All (λ g → targetsF g ≡ true) VP
      checked      : All Checked VP

  private
    apart? : ∀ fs → Dec (NamesU fs)
    apart? []       = yes tt
    apart? (f ∷ fs) = Data.List.Relation.Unary.All.all? (λ g → ¬? (VFun.name f ≟ᴱ VFun.name g)) fs ×-dec apart? fs

  segmented? : Dec Segmented
  segmented? =
    map′ (λ { (a , m , t , h) → segmented a m t h }) (λ { (segmented a m t h) → a , m , t , h })
         (apart? (mainF ∷ VP) ×-dec (targetsF mainF Data.Bool.Properties.≟ true)
          ×-dec Data.List.Relation.Unary.All.all? (λ g → targetsF g Data.Bool.Properties.≟ true) VP
          ×-dec Data.List.Relation.Unary.All.all? (λ g → (_ Data.Bool.Properties.≟ true) →-dec (_ Data.Bool.Properties.≟ true)) VP)

  -- ★ a program the simulation covers is one
  of-covered : PushCovered c → Segmented
  of-covered ok =
    segmented (CP.ProgOK.apart ok) (CP.FunIs.targets (CP.ProgOK.main-is ok))
              (Data.List.Relation.Unary.All.map CP.FunIs.targets (CP.ProgOK.funs-are ok))
              (Data.List.Relation.Unary.All.map CP.checkedF (CP.ProgOK.funs-are ok))
