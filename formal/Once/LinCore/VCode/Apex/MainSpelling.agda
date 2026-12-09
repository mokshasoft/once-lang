-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.MainSpelling (was `VApexMS`, T4b) — plan 0.159 (D743 item 4, O3): ONE SPELLING of
-- main's code (`mainV`) and of a function's `Shape` over block evidence
-- `es` (`ShapeT`), shared by the obligation's statement (`VCode.Apex.LoweredFromObligations.O.MainSh`)
-- and its proof (`VCode.Apex.MainShape`).
--
-- Why (D700, measured): `Shape g` reduces by evaluating `g`'s code. Two
-- module copies' spellings of `ShapeE es mainV` differ syntactically
-- (`ProgramV`, `ldConst`, `univ` copied per importing module), so Agda
-- compares them by reducing both to weak head normal form: 4.7 s per
-- comparison. Spelled once, here, the statement and its proof meet
-- syntactically.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps)

module Once.LinCore.VCode.Apex.MainSpelling (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (univ; allK; module In)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (module ProgramV)
open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst)
import Once.LinCore.VCode.Shape.Program

module M {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) where

  -- main's code
  mainV : VFun ℕ
  mainV = ProgramV.mainV ds f (univ ds f) refl

  -- a function's shape at the program over evidence `es`
  ShapeT : All (In.BIn (univ ds f)) (allK (univ ds f)) → VFun ℕ → Set
  ShapeT es g = Once.LinCore.VCode.Shape.Program.G.ShapeE (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst k ro es g
