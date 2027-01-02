-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.StackCompiled — plan 0.159 T4e (D514's route on the register path):
-- ★ THE STACK OF THE `--vcode` IMAGE THE COMPILER EMITS NEVER SLOWLY GROWS, as plain facts;
-- `Once.Certified` packs them into `Implementation.BoundedStackAt` (as `StackApex` for the slot path).
--
--   * `G`: at a variable program `ds`/`f` (D700), the image `Compile.ImageAndFile.imageV` is the emission of the program
--     `Passes.Compiled.compiled` gives (D806: no VCode pass); where that program is `Check.Segmented.Segmented`
--     (decided; every push-covered one is, `of-covered`) its image is `progR` of its functions (`Compiled.imageR`) and has segments (`VCode.Image.StackSegments.F.At.seg`)
--     from its functions' names apart and their targets checked; elsewhere they are owed
--     (`unsegmented-seg`, D915, narrowed D930).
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
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.Inline.Defs
import Once.LinCore.Compile.RegisterOpsAt
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.VCode.Image.EveryInstruction
open import Once.LinCore.VCode.Passes.Compiled FS using (Compiled; module Compiled; compiled)
open import Once.LinCore.VCode.Check.Segmented FS using (Segmented; module Segmented; segmented?)
open import Relation.Nullary using (Dec; yes; no; ¬_)
import Once.LinCore.VCode.Image.StackSegments
import Once.LinCore.VCode.Image.ProgramVia

open FlatMachine {FS} using (FlatState; exec-flat)
open FlatState using (floc; falloc; fpc; fret)
open AllocState using (frame-slots; saved-frames)

------------------------------------------------------------------------
-- ★ OWED (D915, narrowed D930): the segments of a program with two functions of one name, a jump out of its function, or a
-- function whose frame register does not go one instruction for one (`Check.Segmented.segmented?` decided no). No covered
-- program is one (`Check.Segmented.of-covered`), nor one refused for an instruction with no proof yet
------------------------------------------------------------------------

postulate
  unsegmented-seg : ∀ {k ro im} (c : Compiled k ro im) → ¬ Segmented c → Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) im)

------------------------------------------------------------------------
-- ★ at a variable program: the compiler's image has segments
------------------------------------------------------------------------

module G {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps) where

  -- (D915: the program the compiler's image is emitted from, `Passes.Compiled.compiled`, and its decided cover)
  C : Compiled k ro (Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f)
  C = compiled ds f k ro

  module SS = Once.LinCore.VCode.Image.StackSegments.F (fs-numerics FS) (fs-ffi FS) bw {FS}
                ldConst (Once.LinCore.VCode.Image.EveryInstruction.ld-loader (fs-numerics FS) {FS}) k ro (Compiled.H C) (Compiled.free C) using (module At)

  module PV = Once.LinCore.VCode.Image.ProgramVia.Image (fs-numerics FS) (fs-ffi FS) bw {FS}
                ldConst (Once.LinCore.VCode.Image.EveryInstruction.ld-loader (fs-numerics FS) {FS}) k ro (Compiled.H C) (Compiled.free C) using (via)

  -- ★ a segmented program's image (`imageR`: `progR` of its functions) has segments
  segOK : Segmented C → Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) (Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f))
  segOK ok =
    subst (λ im → Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) im)) (Compiled.imageR C)
      (SS.At.seg (Compiled.mainF C) (Compiled.VP C) (Segmented.apart ok) (Segmented.main-targets ok) (Segmented.targets ok)
         (PV.via (Compiled.mainF C) (Compiled.VP C) (Segmented.apart ok) (Segmented.main-targets ok) (Segmented.targets ok) (Segmented.checked ok)))

  -- ★ the room-checked image of `imageV` has segments: proved where the program is segmented, owed elsewhere
  seg : Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) (Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f))
  seg = pick (segmented? C)
    where
      pick : Dec (Segmented C) → Seg (Rooms.room-checks (FrameSemantics.fs-rooms FS) (Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f))
      pick (yes ok) = segOK ok
      pick (no nok) = unsegmented-seg C nok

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
              (FrameSemantics.fs-gp FS) (Once.LinCore.Compile.RegisterOpsAt.opsAt inl a io)

  -- ★ at every step a run from a start state has not halted at, the frames in use are `F` of where it is
  bounded : ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
          → ∀ n → LocState.halted (floc (exec-flat n P fs₀)) ≡ false → Inv P (exec-flat n P fs₀)
  bounded = Steps.bounded P seg
