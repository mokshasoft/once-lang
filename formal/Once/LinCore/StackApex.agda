-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.StackApex — plan 0.157 S2 step 8 (D514): `BoundedStack`'s
-- content at the image the compiler emits (`Implementation.EmittedImage`: the
-- room-checked image of the bridge's sources at their `main`), as plain facts;
-- `Once.Certified` (the one module that imports `Once.Implementation`) packs them
-- into the claim's record.
------------------------------------------------------------------------

open import Data.List using (List; [])
open import Data.Nat using (ℕ)
open import Data.Bool using (false)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Spec.Name using (canonical)
open import Once.Compile using (EffUU)
open import Once.CompileSrc using (CompiledSrc)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
open import Once.LinCore.Flat using (Base; int; float; Lit)
open import Once.LinCore.Loader using (bw; ldConst)
import Once.LinCore.ExprBuild
import Once.LinCore.ExprImage
import Once.LinCore.ImageAll
import Once.LinCore.StackImage
import Once.LinCore.StackBound

module Once.LinCore.StackApex where

-- the loader's constants are `instr-load-const`s
ld-is : ∀ {FS : FrameSemantics} → Once.LinCore.ImageAll.LoadConst (fs-numerics FS) (fs-ffi FS) bw ldConst
ld-is {FS} {int}   v = _ , _ , v , refl
ld-is {FS} {float} v = _ , _ , v , refl

module At (FS : FrameSemantics) (srcs : List CompiledSrc) {T : Type} (pm : T <: EffUU) where
  open FlatMachine {FS} using (FlatState; exec-flat)
  open FlatState using (floc; falloc; fpc; fret)
  open AllocState using (frame-slots; saved-frames)
  open Once.LinCore.StackBound {FS} using (F; Inv)

  tl = Once.LinCore.ExprBuild.srcOrder (fs-numerics FS) srcs []
  ET = Once.LinCore.ExprBuild.exprTable (fs-numerics FS) tl

  module SI = Once.LinCore.StackImage.Img (fs-numerics FS) (fs-ffi FS) bw (canonical [])
                (Once.LinCore.ExprBuild.ETProg.defs ET)
                (Once.LinCore.ExprBuild.mainCore (fs-numerics FS) (Once.LinCore.ExprBuild.ETProg.rs ET) pm)
                ldConst (ld-is {FS}) {FS}

  -- the program the claim is about
  P : AbstractTrace
  P = room-checks (Once.LinCore.ExprImage.imageAt (fs-numerics FS) tl pm)

  -- ★ at every step a run from a start state has not halted at, the frames in use
  -- are `F` of where it is
  bounded : ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
          → ∀ k → LocState.halted (floc (exec-flat k P fs₀)) ≡ false → Inv P (exec-flat k P fs₀)
  bounded = SI.bounded-image
