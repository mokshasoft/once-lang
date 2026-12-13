-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.StackCompiled — plan 0.159 T4e (D514's route on the register path):
-- ★ THE STACK OF THE `--vcode` IMAGE THE COMPILER EMITS NEVER SLOWLY GROWS, as plain facts;
-- `Once.Certified` packs them into `Implementation.BoundedStackAt` (as `StackApex` for the slot path).
--
--   * `G`: at a variable program `ds`/`f` (D700), the image at the compiler's block evidence
--     (`VCode.Image.Equation`'s copy: `IP.mainV`, `IP.VP`) has segments
--     (`VCode.Image.StackSegments.F.At.seg`), from the functions' names apart
--     (`VCode.Image.Symbols.P.nu`) and their targets checked (O1–O3, `VCode.Top.Obligations.G`); moved
--     to the compiler's `Compile.ImageAndFile.imageV` along `Equation.G.image≡`.
--   * `At`: at a `--vcode` setting, the image `Driver.settingImage` names (the optimised core of the
--     inlined sources, `imageAtV`), spelled as `Implementation.EmittedImage` spells it, so the claim
--     meets it with no unfolding of the image.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)

module Once.LinCore.VCode.Image.StackCompiled (FS : FrameSemantics) where

open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; false)
open import Data.List using (List; [])
import Data.List.Relation.Unary.All
open import Data.Product using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Once.Spec.Name using (canonical)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.CCC.Machine.SMCore using (AbstractTrace; RegOps; LocState; AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.CCC.Codegen.AllocExpandClasses using (Alloc)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
open import Once.LinCore.Compile.Driver using (setting; vcode; settingImage)
open import Once.LinCore.Resources.StackBound {FS} using (Seg; Inv; module Steps)
import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.Inline.Defs
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Image.EmittedFields
import Once.LinCore.VCode.Image.Equation
import Once.LinCore.VCode.Image.Symbols
import Once.LinCore.VCode.Top.Obligations
import Once.LinCore.VCode.Image.StackSegments

open FlatMachine {FS} using (FlatState; exec-flat)
open FlatState using (floc; falloc; fpc; fret)
open AllocState using (frame-slots; saved-frames)

------------------------------------------------------------------------
-- ★ at a variable program: the compiler's image has segments
------------------------------------------------------------------------

module G {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps) where

  -- (the image module's copies: `Equation`'s, whose image is the compiler's, and `Symbols`', whose
  -- names are apart; O1–O3 in `Equation`'s, as `VCode.Image.SymbolsSpelling` passes them)
  module EQ = Once.LinCore.VCode.Image.Equation.G (canonical []) FS (FrameSemantics.frame-word FS) refl ds f k ro
  module SP = Once.LinCore.VCode.Image.Symbols.P (canonical []) FS (FrameSemantics.frame-word FS) refl bw ds f
                ldConst (Once.LinCore.VCode.Image.EmittedFields.ld-loader (fs-numerics FS) {FS}) k ro
                (Once.LinCore.Image.Universe.ProgramW.blocks-all (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
  module OB = Once.LinCore.VCode.Top.Obligations.G (canonical []) FS (FrameSemantics.frame-word FS) refl ds f k ro
  module SS = Once.LinCore.VCode.Image.StackSegments.F (fs-numerics FS) (fs-ffi FS) bw {FS}
                ldConst (Once.LinCore.VCode.Image.EmittedFields.ld-loader (fs-numerics FS) {FS}) k ro EQ.IP.free

  -- ★ the room-checked image of `imageV` has segments
  seg : Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) (Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f))
  seg = subst (λ im → Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) im)) EQ.image≡ segE
    where
      segE : Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) EQ.IP.image)
      segE = SS.At.seg EQ.IP.mainV EQ.IP.VP SP.nu (proj₁ (proj₂ (proj₂ OB.sm)))
               (Data.List.Relation.Unary.All.map (λ sh → proj₁ (proj₂ (proj₂ sh))) (SP.SG.all-shape-of OB.ls OB.lr))

------------------------------------------------------------------------
-- ★★ at a `--vcode` setting: the image the claim is about
------------------------------------------------------------------------

module At (io : RegOps) (all : Bool) (a : Alloc) (inl : Bool) (srcs : List CompiledSrc) {T : Type} (pm : T <: EffUU) where

  -- the program the claim is about (`Implementation.EmittedImage` at the setting)
  P : AbstractTrace
  P = Rooms.room-checks (FrameSemantics.fs-rooms FS) (settingImage (setting (vcode all) a inl) (fs-numerics FS) io (FrameSemantics.fs-gp FS) srcs pm)

  -- (the optimised core of the sources inlined, in order, spelled in place as `imageAtV` unfolds to it:
  -- a named alias is compared by unfolding into the lowering, D700)
  seg : Seg P
  seg = G.seg (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics FS) (Once.LinCore.Inline.Defs.inlineDefs all srcs) []))))
              (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics FS) (Once.LinCore.Inline.Defs.inlineDefs all srcs) []))) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics FS) (Once.LinCore.Inline.Defs.inlineDefs all srcs) []))) pm))
              (FrameSemantics.fs-gp FS) io

  -- ★ at every step a run from a start state has not halted at, the frames in use are `F` of where it is
  bounded : ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
          → ∀ n → LocState.halted (floc (exec-flat n P fs₀)) ≡ false → Inv P (exec-flat n P fs₀)
  bounded = Steps.bounded P seg
