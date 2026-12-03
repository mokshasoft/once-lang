-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.ApexImage — plan 0.159 R0′ (D532, D533): ★ EVERYTHING THE
-- APEX READS OF A LOWERING.
--
-- R0's `Lowered` is the flat theorem's interface; the apex reads more of the
-- image (D532): the arch layer's `Emitted`, the arith table, the symbols'
-- well-formedness in each allocator mode, the alloc expansion's side facts,
-- the flat theorem in the arch's terms, and that the image is the one the
-- compiler writes (`ExprImage.imageAt`). `ApexImage` is all of it, for one
-- bridged program on one arch; `StackFacts` is the bounded stack's, at the
-- sources alone (`Implementation.BoundedStack` has no bridge). The apex
-- (`Apex`, `ApexX`, `ApexCH`, `ApexC`, `ApexFile`, `StackApex`) is stated
-- over them; today's lowering discharges them (`ApexSlot`), the register
-- lowering will (plan 0.159 RT, R5).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows)
open import Once.Target.Backend using (Backend)
open import Data.Nat using (ℕ)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (just)
open import Data.Bool using (false)
open import Data.Product using (_×_)
open import Data.Sum using (_⊎_)
open import Data.Empty using (⊥)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
  using ( AbstractTrace; instr-ctrl; c-start; c-label; c-jmp; c-branch-tag-zero; c-call-fn; start-stack-words
        ; instr-load; instr-store; s-word; p-rec; instr-sigop; module LocState; module AllocState )
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
open import Once.CCC.Codegen.ImageExterns using (image-externs; ImageWF)
open import Once.CCC.Label using (e-fn)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile using (EffUU)
open import Once.CompileSrc using (CompiledSrc)
import Once.Adequacy.BlockTable as BT
open import Once.Adequacy.RewriteOwned using (Named)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.CCC.Codegen.AllocExpand
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.ExprBuild
import Once.LinCore.ExprImage
import Once.LinCore.StackBound
import Once.IR
import Once.IRTy

module Once.LinCore.ApexImage where

-- ★ a well-shaped image: its start first, at main's budget `b` (the arch's `sim` takes this shape)
shaped : ℕ → AbstractTrace → AbstractTrace
shaped b t = instr-ctrl (c-start b start-stack-words) ∷ t

------------------------------------------------------------------------
-- ★ THE BOUNDED STACK, at the sources (what `Implementation.BoundedStack` reads)
------------------------------------------------------------------------

module _ (FS : FrameSemantics) where
  open FlatMachine {FS} using (FlatState; exec-flat; module FlatState)
  open FlatState using (floc; falloc; fpc; fret)
  open AllocState using (frame-slots; saved-frames)

  -- at every step a run from a start state has not halted at, the frames in use are `F` of where it is
  StackOK : AbstractTrace → Set
  StackOK P = ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
            → ∀ k → LocState.halted (floc (exec-flat k P fs₀)) ≡ false → Once.LinCore.StackBound.Inv {FS} P (exec-flat k P fs₀)

  record StackFacts (srcs : List CompiledSrc) {T : Type} (pm : T <: EffUU) : Set where
    field
      image    : AbstractTrace
      -- the compiler's image (`ExprImage.imageAt`, of the sources in the bridge's order)
      image-eq : image ≡ Once.LinCore.ExprImage.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) (Once.LinCore.ExprBuild.srcOrder (fs-numerics FS) srcs []) pm
      bounded  : StackOK (room-checks image)

------------------------------------------------------------------------
-- ★ THE APEX'S IMAGE, for a bridged program on an arch
------------------------------------------------------------------------

module _ {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir) where
  private
    FS = ArchSim.FS A
    module BF = Once.LinCore.ExprBuild.Bridged bf
  open FlatMachine {FS} using (fetch)
  open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS (ArchSim.slot-size A) (ArchSim.word-eq A) using (Emitted)

  record ApexImage : Set where
    field
      budget : ℕ
      tail   : AbstractTrace

      -- ★ the compiler's image is it (`ExprImage.imageAt`: what `Emit` writes)
      image-eq : shaped budget tail ≡ Once.LinCore.ExprImage.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) BF.tl BF.mpm

      -- ★ the flat theorem, at the arch's start, at master's meaning of the program
      flat-sound : FlatStepsAPI.Sound {FS} (shaped budget tail) (ArchSim.start A)
      flat-ir    : FlatShows FS (shaped budget tail) (ArchSim.start A) (irProgram tbl ir)

      -- ★ what the arch layer reads of it (`Emitted`)
      emitted : Emitted (shaped budget tail)

      -- ★ every op call, room-checked, names one of the program's blocks (the arith table)
      named-op : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ room-checks (shaped budget tail)
               → Named (Once.LinCore.ExprImage.blocksAt (fs-numerics FS) BF.tl BF.mpm) si

      -- ★ what the allocator's expansion reads (`ExpandSim`, `ExpandSimCall`): no record word moves,
      -- its jumps' and labels' owners are the image's, its jumps miss the skip label, its calls the routines
      no-lrec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
      no-srec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-store r (p-rec w)) → ⊥
      img-path : ∀ n m → fetch (shaped budget tail) n ≡ just (instr-ctrl (c-label m)) → Once.CCC.Codegen.AllocExpand.ImgL m
      jmp-path : ∀ n m → fetch (shaped budget tail) n ≡ just (instr-ctrl (c-jmp m)) → Once.CCC.Codegen.AllocExpand.ImgL m
      br-path  : ∀ n m → fetch (shaped budget tail) n ≡ just (instr-ctrl (c-branch-tag-zero m)) → Once.CCC.Codegen.AllocExpand.ImgL m
      skip-apart  : ∀ q i m → fetch tail q ≡ just i → (i ≡ instr-ctrl (c-jmp m)) ⊎ (i ≡ instr-ctrl (c-branch-tag-zero m))
                  → ¬ Once.CCC.Codegen.AllocExpand.skip-label ≡ m
      calls-apart : ∀ q i f → fetch tail q ≡ just i → i ≡ instr-ctrl (c-call-fn f)
                  → ∀ k → (¬ e-fn (Once.CCC.Codegen.AllocExpand.alloc-fn k) ≡ e-fn f) × (¬ e-fn (Once.CCC.Codegen.AllocExpand.free-fn k) ≡ e-fn f)

      -- ★ the file's symbols are well-formed, in each mode (the image; its expansion; the expansion
      -- of its outlining)
      image-wf  : ImageWF (room-checks (shaped budget tail)) (Once.LinCore.ExprImage.blocksAt (fs-numerics FS) BF.tl BF.mpm)
                          (image-externs (shaped budget tail))
      image-wfˣ : ∀ C → ImageWF (room-checks (Once.CCC.Codegen.AllocExpand.expand C (shaped budget tail)))
                                (Once.LinCore.ExprImage.blocksAt (fs-numerics FS) BF.tl BF.mpm) (image-externs (shaped budget tail))
      image-wfᶜ : ∀ C → ImageWF (room-checks (Once.CCC.Codegen.AllocExpand.expand C
                                  (Once.CCC.Codegen.AllocExpand.outline (Once.CCC.Codegen.AllocExpandClasses.dsizes (shaped budget tail)) (shaped budget tail))))
                                (Once.LinCore.ExprImage.blocksAt (fs-numerics FS) BF.tl BF.mpm) (image-externs (shaped budget tail))

    image : AbstractTrace
    image = shaped budget tail
