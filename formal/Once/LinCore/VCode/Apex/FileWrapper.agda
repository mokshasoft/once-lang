-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.FileWrapper (was `VApexOfV`, T4b) — plan 0.159 (D743 item 7): ★ THE `--vcode`
-- FILE'S WRAPPER IS THE DEFAULT PATH'S. The compiler's `--vcode` file of an
-- image (`Compile.ImageAndFile.fileAtᵛ`: its cells by `expandV`, then the room checks)
-- is `Compile.ImageAndFile.fileOfImage` of it (D533: cells by `ofImageₘ`, then the
-- room checks): the file theorems over `fileOfImage` (`Apex.Arch.Expansion.file-atˣ`,
-- `Apex.Arch.CallMode`'s) take the VCode image unchanged once an `Apex.ImageInterface`-like record
-- holds of it.
--
-- (The rest of the VCode `ApexOf` from `VCode.Apex.LoweredFromObligations.O.lowered`: its image is
-- shaped, `VCode.Apex.Lowered.L.image-shaped`; its start is master's,
-- `VCode.Apex.LoweredFromObligations.O.lowered-start`, `ArchSim.start` by definition at the arch's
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
import Once.LinCore.Compile.ImageAndFile
open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.VCode.Apex.FileWrapper where

-- ★ the `--vcode` file of an image is the default path's file of its rewrite (`joinV`, decision B)
file-eqᵛ : ∀ (fmt : TargetNum) (rooms : CanonicalName → ℕ) (B : Backend) (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (inl : Bool) (tl : List CompiledSrc)
             {T : Type} (pm : T <: EffUU) (im : AbstractTrace) (ex : List String)
         → Once.LinCore.Compile.ImageAndFile.fileAtᵛ fmt rooms B a inl tl pm im ex
           ≡ Once.LinCore.Compile.ImageAndFile.fileOfImage fmt rooms B a inl (Once.LinCore.Compile.ImageAndFile.joinV fmt B im) (Once.LinCore.Compile.ImageAndFile.blocksAt fmt tl pm) ex
file-eqᵛ fmt rooms B a true  tl pm im ex = refl
file-eqᵛ fmt rooms B a false tl pm im ex = refl
