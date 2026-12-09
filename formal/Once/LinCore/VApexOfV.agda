-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VApexOfV — plan 0.159 (D743 item 7): ★ THE `--vcode`
-- FILE'S WRAPPER IS THE DEFAULT PATH'S. The compiler's `--vcode` file of an
-- image (`ExprImage.fileAtᵛ`: its cells by `expandV`, then the room checks)
-- is `ExprImage.fileOfImage` of it (D533: cells by `ofImageₘ`, then the
-- room checks): the file theorems over `fileOfImage` (`ApexX.file-atˣ`,
-- `ApexC`'s) take the VCode image unchanged once an `ApexImage`-like record
-- holds of it.
--
-- (The rest of the VCode `ApexOf` from `VApexLO.O.lowered`: its image is
-- shaped, `VApexL.L.image-shaped`; its start is master's,
-- `VApexLO.O.lowered-start`, `ArchSim.start` by definition at the arch's
-- `entry-frame`/`entry-regs`.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.Target.Backend using (Backend)
open import Once.CCC.Machine.SMCore using (AbstractTrace)
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.ExprImage

module Once.LinCore.VApexOfV where

-- ★ the `--vcode` file of an image is the default path's file of it
file-eqᵛ : ∀ (fmt : TargetNum) (B : Backend) (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (inl : Bool) (tl : List CompiledSrc)
             {T : Type} (pm : T <: EffUU) (im : AbstractTrace) (ex : List String)
         → Once.LinCore.ExprImage.fileAtᵛ fmt B a inl tl pm im ex
           ≡ Once.LinCore.ExprImage.fileOfImage fmt B a inl im (Once.LinCore.ExprImage.blocksAt fmt tl pm) ex
file-eqᵛ fmt B a true  tl pm im ex = refl
file-eqᵛ fmt B a false tl pm im ex = refl
