-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.ImageEquation — ★ a table's program's image, `imageAtV`, is `imageV` at its core passes'
-- output (`CoreOpt.Pipeline`, D746; spelled as `Compile.ImageAndFile.imageT` spells it). The program that image is
-- emitted from is `VCode.Passes.Compiled`'s.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.Spec.Sub using (_<:_)
open import Once.Spec.Type using (Type)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.CoreOpt.Pipeline

module Once.LinCore.VCode.Apex.ImageEquation (Mach : FrameSemantics) where

module T (k : ℕ) (ro : RegOps) (tl : List CompiledSrc) {Ty : Type} (pm : Ty <: EffUU) where

  imageAtV≡ : Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics Mach) ro k tl pm
            ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k
                (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) tl)))
                (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) tl)) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) tl)) pm))
  imageAtV≡ = refl
