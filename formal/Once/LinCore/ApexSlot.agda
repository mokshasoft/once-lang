-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ApexSlot — plan 0.159 R0′ (D533): ★ TODAY'S LOWERING
-- DISCHARGES THE APEX'S RECORD.
--
-- The slot lowering (`Lower.Program′.image`, the compiler's `Compile.ImageAndFile.imageAt`)
-- discharges what a lowering owes the apex (`ApexOf.Obligations`, D538): its
-- `Lowered` (`FlatTop.Top.Lw`), the shape facts (`ImageAll`, `ImageGuard`), the arith
-- table (`ImageOwned`), the symbols (`ImageSyms`), the bounded stack
-- (`StackImage`). Each was proved before R0′; this module only packs them.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName; canonical)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Target.Backend using (Backend)
open import Data.List using (List; [])
open import Relation.Binary.PropositionalEquality using (refl; subst)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.LinCore.Core.FlatTypes using (int; float)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
open import Once.LinCore.Apex.ImageInterface using (ApexImage; StackFacts)
import Once.IR
import Once.IRTy
import Once.LinCore.Machine.Literals
import Once.LinCore.FlatTop
import Once.LinCore.OpStep
open import Data.Product using (_×_)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.ImageAll
import Once.LinCore.ImageGuard
import Once.LinCore.ImageOwned
import Once.LinCore.ImageSyms
import Once.LinCore.StackImage
import Once.LinCore.Image.Universe
import Once.LinCore.ApexOf
import Once.CCC.Machine.LeafPoints

module Once.LinCore.ApexSlot where

-- a constant's loader is an `instr-load-const`
ld-is : ∀ {FS : FrameSemantics} → Once.LinCore.ImageAll.LoadConst (fs-numerics FS) (fs-ffi FS) bw ldConst
ld-is {FS} {int}   v = _ , _ , v , refl
  where open import Data.Product using (_,_)
ld-is {FS} {float} v = _ , _ , v , refl
  where open import Data.Product using (_,_)

------------------------------------------------------------------------
-- ★ the bounded stack, at the sources
------------------------------------------------------------------------

stack : ∀ (FS : FrameSemantics) (srcs : List CompiledSrc) {T : Type} (pm : T <: EffUU) → StackFacts FS srcs pm
stack FS srcs pm = record { image = _ ; image-eq = refl ; bounded = SI.bounded-image }
  where
    tl = Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics FS) srcs []
    ET = Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics FS) tl
    module SI = Once.LinCore.StackImage.Img (fs-numerics FS) (fs-ffi FS) bw (canonical [])
                  (Once.LinCore.Bridge.Program.Build.ETProg.defs ET)
                  (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.rs ET) pm)
                  ldConst (ld-is {FS}) {FS}

------------------------------------------------------------------------
-- ★ the apex's image, for a bridged program on an arch
------------------------------------------------------------------------

module At (o : CanonicalName) {B : Backend} (A : ArchSim o B) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
          (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir) where
  open ArchSim A using (FS; entry-frame; entry-regs)
  module ML = Once.LinCore.Machine.Literals FS bw
  module IT = Once.LinCore.FlatTop.ExprApex FS bw tbl ir bf
                ML.ldConst ML.ld-nl ML.wordOf ML.w-int ML.w-float entry-frame entry-regs
  image = IT.XT.TP.image
  U = Once.LinCore.Image.Universe.Program.U (fs-numerics FS) bw IT.ds IT.f₀
  module IA = Once.LinCore.ImageAll.Img (fs-numerics FS) (fs-ffi FS) bw o IT.ds IT.f₀ ML.ldConst (ld-is {FS})
  module IAF = IA.Fetch {FS}
  module IG = Once.LinCore.ImageGuard.G.Img (fs-numerics FS) (fs-ffi FS) bw {FS} IT.ds IT.f₀ ML.ldConst ML.ld-nl
  module IS = Once.LinCore.ImageSyms.Img (fs-numerics FS) (fs-ffi FS) bw o IT.ds IT.f₀ ML.ldConst (ld-is {FS}) IT.canon {FS}

  -- ★ the flat theorem through the lowering-independent route (`FlatTop.ExprApexL`), at the slot
  -- lowering's `Lowered` (`FlatTop.Top.Lw`)
  module XL = Once.LinCore.FlatTop.ExprApexL FS bw tbl ir bf ML.wordOf ML.w-int ML.w-float
  Lw : Once.LinCore.OpStep.SlotApart (fs-numerics FS) (fs-ffi FS) bw {FS} image → _
  Lw = IT.XT.TP.Lw (λ v → ML.ld v image) XL.decl

  -- ★ its obligations (D538: the route any lowering takes, `ApexOf`)
  obligations : Once.CCC.Machine.LeafPoints.Rounded {FS} (FrameSemantics.frame-align FS) image
              → Once.LinCore.OpStep.SlotApart (fs-numerics FS) (fs-ffi FS) bw {FS} image → Once.LinCore.ApexOf.Obligations A tbl ir bf
  obligations rd ap = record
    { budget = IA.em-budget ; tail = IA.tail ; image-eq = refl
    ; lowered = Lw ap ; low-image = refl ; low-start = refl
    ; emitted = record
        { em-budget = IA.em-budget ; em-zero = IAF.em-zero ; em-start = IAF.em-start
        ; em-image = IA.em-image ; em-alloc = IA.em-alloc ; em-tags = IA.em-tags
        ; em-calls = IAF.em-calls ; em-code = IAF.em-code
        ; em-guard = IG.em-guard ; em-leaves = Once.CCC.Machine.LeafPoints.rounded-leaves {FS} rd }
    ; named-op = λ si m → Once.LinCore.ImageOwned.named-call (fs-numerics FS) bw U IT.canon si (IA.sigops si m)
    ; no-lrec = IAF.no-lrec ; no-srec = IAF.no-srec
    ; sym-inv = IS.sym-inv }

  slot : Once.CCC.Machine.LeafPoints.Rounded {FS} (FrameSemantics.frame-align FS) image
       → Once.LinCore.OpStep.SlotApart (fs-numerics FS) (fs-ffi FS) bw {FS} image → ApexImage A tbl ir bf
  slot rd ap = Once.LinCore.ApexOf.apexOf A tbl ir bf (obligations rd ap)

-- ★ what this lowering does not do (D772, plan 0.111 S4; `OpStep.SlotApart` is the second): it does not round its frames, so on it the stack pointer is not
-- aligned at an external call wherever the target asks for more than a word. A hypothesis of the slot path's
-- theorems, false of most programs there; `--vcode` rounds every frame that can reach an external call
-- (`VCode.Compile.FreeFunctions`, its leaf points `VCode.Image.FreeLeaves`), and is what
-- `Certified` is about (D770).
SlotRounded : ∀ (o : CanonicalName) {B : Backend} (A : ArchSim o B) → Set
SlotRounded o A = ∀ tbl ir bf → Once.CCC.Machine.LeafPoints.Rounded {ArchSim.FS A} (FrameSemantics.frame-align (ArchSim.FS A)) (At.image o A tbl ir bf)
                       × Once.LinCore.OpStep.SlotApart (fs-numerics (ArchSim.FS A)) (fs-ffi (ArchSim.FS A)) bw {ArchSim.FS A} (At.image o A tbl ir bf)
