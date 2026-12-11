-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Chosen — plan 0.159 R0′ (D533): ★ THE LOWERING THE APEX IS
-- ABOUT, chosen in one place.
--
-- The apex (`Top`, `StackApex`) is stated over what it reads of a lowering
-- (`Apex.ImageInterface`, `StackFacts`); this module says which lowering discharges it:
-- today's slot lowering (`ApexSlot`). Its image must be the compiler's
-- (`Compile.ImageAndFile.imageAt`, the records' `image-eq`), so switching the compiler's
-- image and this choice is one step (plan 0.159 R5: the register lowering).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend)
open import Data.List using (List)
open import Data.Product using (proj₁; proj₂)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.LinCore.Apex.ImageInterface using (ApexImage; StackFacts)
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.ApexSlot

module Once.LinCore.Chosen where

apex : ∀ (o : CanonicalName) {B : Backend} (A : ArchSim o B) (rd : Once.LinCore.ApexSlot.SlotRounded o A) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
       (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir)
     → ApexImage A tbl ir bf
apex o A rd tbl ir bf = Once.LinCore.ApexSlot.At.slot o A tbl ir bf (proj₁ (rd tbl ir bf)) (proj₂ (rd tbl ir bf))

stack : ∀ (FS : FrameSemantics) (srcs : List CompiledSrc) {T : Type} (pm : T <: EffUU) → StackFacts FS srcs pm
stack = Once.LinCore.ApexSlot.stack
