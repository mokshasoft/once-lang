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
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Spec.Name using (canonical)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
open import Once.LinCore.Core.FlatTypes using (Base; int; float; Lit)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Resources.StackBound
open import Once.LinCore.Apex.ImageInterface using (StackOK; module StackFacts)
import Once.LinCore.Chosen

module Once.LinCore.StackApex where

module At (FS : FrameSemantics) (srcs : List CompiledSrc) {T : Type} (pm : T <: EffUU) where
  open FlatMachine {FS} using (FlatState; exec-flat)
  open FlatState using (floc; falloc; fpc; fret)
  open AllocState using (frame-slots; saved-frames)
  open Once.LinCore.Resources.StackBound {FS} using (F; Inv)

  tl = Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics FS) srcs []

  -- the chosen lowering's facts (`Chosen.stack`, D533)
  S = Once.LinCore.Chosen.stack FS srcs pm

  -- the program the claim is about
  P : AbstractTrace
  P = room-checks (Once.LinCore.Compile.ImageAndFile.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) tl pm)

  -- ★ at every step a run from a start state has not halted at, the frames in use
  -- are `F` of where it is
  bounded : ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
          → ∀ k → LocState.halted (floc (exec-flat k P fs₀)) ≡ false → Inv P (exec-flat k P fs₀)
  bounded = subst (λ im → StackOK FS (room-checks im)) (StackFacts.image-eq S) (StackFacts.bounded S)
