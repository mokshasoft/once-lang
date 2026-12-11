-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.ImageInterface (was `ApexImage`, T4b) — plan 0.159 R0′ (D532, D533): ★ EVERYTHING THE
-- APEX READS OF A LOWERING.
--
-- R0's `Lowered` is the flat theorem's interface; the apex reads more of the
-- image (D532): the arch layer's `Emitted`, the arith table, the symbols'
-- invariants (from which every file mode's symbols follow), the expansion's record-word facts,
-- the flat theorem in the arch's terms, and that the image is the one the
-- compiler writes (`Compile.ImageAndFile.imageAt`). `Apex.ImageInterface` is all of it, for one
-- bridged program on one arch; `StackFacts` is the bounded stack's, at the
-- sources alone (`Implementation.BoundedStack` has no bridge). The apex
-- (`Apex`, `Apex.Arch.Expansion`, `Apex.Arch.CallModeHelpers`, `Apex.Arch.CallMode`, `Apex.Arch.File`, `StackApex`) is stated
-- over them; today's lowering discharges them (`ApexSlot`), the register
-- lowering will (plan 0.159 RT, R5).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows)
open import Once.Target.Backend using (Backend)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (false)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore
  using ( AbstractTrace; instr-ctrl; c-start; c-label; c-jmp; c-branch-tag-zero; c-call-fn; start-stack-words
        ; instr-load; instr-store; s-word; p-rec; instr-sigop; module LocState; module AllocState )
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.Adequacy.RewriteOwned using (Named)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.CCC.Machine.LeafPoints
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Resources.StackBound
import Once.LinCore.ImageSyms
open import Once.LinCore.Compile.Loader using (bw)
import Once.IR
import Once.IRTy

module Once.LinCore.Apex.ImageInterface where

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
            → ∀ k → LocState.halted (floc (exec-flat k P fs₀)) ≡ false → Once.LinCore.Resources.StackBound.Inv {FS} P (exec-flat k P fs₀)

  record StackFacts (srcs : List CompiledSrc) {T : Type} (pm : T <: EffUU) : Set where
    field
      image    : AbstractTrace
      -- the compiler's image (`Compile.ImageAndFile.imageAt`, of the sources in the bridge's order)
      image-eq : image ≡ Once.LinCore.Compile.ImageAndFile.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) (Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics FS) srcs []) pm
      bounded  : StackOK (room-checks image)

------------------------------------------------------------------------
-- ★ THE APEX'S IMAGE, for a bridged program on an arch
------------------------------------------------------------------------

module _ {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir) where
  private
    FS = ArchSim.FS A
    module BF = Once.LinCore.Bridge.Program.Build.Bridged bf
  open FlatMachine {FS} using (fetch)
  open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS (ArchSim.slot-size A) (ArchSim.word-eq A) using (Emitted)

  -- ★ WHAT THE APEX'S ROUTE READS OF AN IMAGE (plan 0.159): `Apex.ImageInterface`'s fields but its image
  -- equation. The route to the arch's theorem (`Apex.Arch.Image.Core`, `Apex.Arch.Expansion`, `Apex.Arch.CallModeHelpers`, `Apex.Arch.CallMode`,
  -- `Apex.Arch.File.CoreF`) is over it, at the record's own image `shaped budget tail`; the equation to
  -- the compiler's image is the last step, per image: the slot path's `imageAt` (`Apex.ImageInterface.core`,
  -- `Apex.Arch.File.NewImageF`), the register path's `--vcode` `imageAtV` (`VCode.Apex.FileRoute`: `VCode.Apex.Image`).
  record ImageCore : Set where
    field
      budget : ℕ
      tail   : AbstractTrace
      flat-sound : FlatStepsAPI.Sound {FS} (shaped budget tail) (ArchSim.start A)
      flat-ir    : FlatShows FS (shaped budget tail) (ArchSim.start A) (irProgram tbl ir)
      emitted : Emitted (shaped budget tail)
      -- (its frames rounded, D772)
      rounded : Once.CCC.Machine.LeafPoints.Rounded {FS} (FrameSemantics.frame-align FS) (shaped budget tail)
      named-op : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ room-checks (shaped budget tail)
               → Named (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) si
      no-lrec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
      no-srec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-store r (p-rec w)) → ⊥
      sym-inv : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics FS) (fs-ffi FS) bw {FS}
                  (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) budget tail

    image : AbstractTrace
    image = shaped budget tail

  record ApexImage : Set where
    field
      budget : ℕ
      tail   : AbstractTrace

      -- ★ the compiler's image is it (`Compile.ImageAndFile.imageAt`: what `Emit` writes)
      image-eq : shaped budget tail ≡ Once.LinCore.Compile.ImageAndFile.imageAt (fs-numerics FS) (FrameSemantics.fs-gp FS) BF.tl BF.mpm

      -- ★ the flat theorem, at the arch's start, at master's meaning of the program
      flat-sound : FlatStepsAPI.Sound {FS} (shaped budget tail) (ArchSim.start A)
      flat-ir    : FlatShows FS (shaped budget tail) (ArchSim.start A) (irProgram tbl ir)

      -- ★ what the arch layer reads of it (`Emitted`)
      emitted : Emitted (shaped budget tail)
      -- (its frames rounded, D772)
      rounded : Once.CCC.Machine.LeafPoints.Rounded {FS} (FrameSemantics.frame-align FS) (shaped budget tail)

      -- ★ every op call, room-checked, names one of the program's blocks (the arith table)
      named-op : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ room-checks (shaped budget tail)
               → Named (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) si

      -- ★ what the allocator's expansion reads (`ExpandSim`): no record word moves
      no-lrec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
      no-srec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-store r (p-rec w)) → ⊥

      -- ★ the symbol invariants (D535: `ImageSyms.Inv`): labels and entries a block's or a trampoline's,
      -- apart; jumps to its own labels; each instruction's references the image's. From them alone:
      -- the three files' symbols, the expansion's label paths, the outlining's apart facts (`Inv.With`)
      sym-inv : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics FS) (fs-ffi FS) bw {FS}
                  (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) budget tail

    image : AbstractTrace
    image = shaped budget tail

  -- ★ what the route reads of it (opaque, D700: two spellings of the same lowering's record, as
  -- `Top`'s `L` and `Chosen.apex …`, compare by unfolding to it, never field by field into the
  -- lowering's proofs; measured: transparent, `CoreArch` exhausts the heap); its image the record's
  opaque
    apexCore : ApexImage → ImageCore
    apexCore L = record { budget = LI.budget ; tail = LI.tail ; flat-sound = LI.flat-sound ; flat-ir = LI.flat-ir
                        ; emitted = LI.emitted ; rounded = LI.rounded ; named-op = LI.named-op ; no-lrec = LI.no-lrec ; no-srec = LI.no-srec
                        ; sym-inv = LI.sym-inv }
      where module LI = ApexImage L

  opaque
    unfolding apexCore
    apexCore-image : ∀ L → ImageCore.image (apexCore L) ≡ ApexImage.image L
    apexCore-image L = refl
