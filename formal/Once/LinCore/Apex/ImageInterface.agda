-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.ImageInterface (was `ApexImage`, T4b) — plan 0.159 R0′ (D532, D533): ★ EVERYTHING THE
-- APEX READS OF A LOWERING.
--
-- R0's `Lowered` is the flat theorem's interface; the apex reads more of the
-- image (D532): the arch layer's `Emitted`, the arith table, the symbols'
-- invariants (from which every file mode's symbols follow), the expansion's record-word facts,
-- and the flat theorem in the arch's terms (`ImageCore`), for one bridged program on one arch. The
-- apex's route (`Apex.Arch.Expansion`, `Apex.Arch.CallModeHelpers`, `Apex.Arch.CallMode`, `Apex.Arch.File`)
-- is stated over it; the `--vcode` lowering discharges it (`VCode.Apex.Image`, `VCode.Apex.FileRoute`).
-- (The slot lowering's `ApexImage` and `StackFacts` went with it, plan 0.159 T5.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.CCC.Machine.FrameFree
open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows)
open import Once.Target.Backend using (Backend)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore
  using ( AbstractTrace; instr-ctrl; c-start; c-label; c-jmp; c-branch-tag-zero; c-call-fn; start-stack-words
        ; instr-load; instr-store; s-word; p-rec; instr-sigop; instr-list; CmpFit; module LocState; module AllocState )
open import Once.CCC.Machine.AllocTo using (AllocTo)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Adequacy.RewriteOwned using (Named)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.ImageSyms
open import Once.LinCore.Compile.Loader using (bw)
import Once.IR
import Once.IRTy
import Data.List.Relation.Unary.All

module Once.LinCore.Apex.ImageInterface where

-- ★ a well-shaped image: its start first, at main's budget `b` (the arch's `sim` takes this shape)
shaped : ℕ → AbstractTrace → AbstractTrace
shaped b t = instr-ctrl (c-start b start-stack-words) ∷ t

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
  -- the compiler's image is the last step, per image: the register path's `--vcode` `imageAtV` (`VCode.Apex.FileRoute`: `VCode.Apex.Image`).
  -- (`inl`: the allocator mode the image is emitted for, `Compile.RegisterOpsAt.opsAt`)
  record ImageCore (inl : Bool) : Set where
    field
      budget : ℕ
      tail   : AbstractTrace
      flat-sound : FlatStepsAPI.Sound {FS} (shaped budget tail) (ArchSim.start A)
      flat-ir    : FlatShows FS (shaped budget tail) (ArchSim.start A) (irProgram tbl ir)
      emitted : Emitted (shaped budget tail)
      named-op : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) (shaped budget tail)
               → Named (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) si
      no-lrec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
      no-srec  : ∀ k w r → fetch (shaped budget tail) k ≡ just (instr-store r (p-rec w)) → ⊥
      -- (plan 0.159) no loop of it holds a free list itself
      no-list  : ∀ k l → fetch (shaped budget tail) k ≡ just (instr-list l) → Once.CCC.Machine.FrameFree.RoomL l
      sym-inv : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics FS) (fs-ffi FS) bw {FS}
                  (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) budget tail
      -- (decision c) its compares' operands are ones the target reads (`SMCore.CmpFit`): what the file's
      -- symbol walk reads (`Interface.file-wf`; riscv64 lowers any other compare to the trap). Owed by the
      -- emitter, like `Emitted.em-alloc`
      core-fit : Data.List.Relation.Unary.All.All (CmpFit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS)) (shaped budget tail)
      -- (plan 0.159) by call every allocation writes Output, the register the routine answers in (`AllocTo`):
      -- what the call mode's simulation reads (`ArchCorrectness.ExpandSimCall`'s `out`)
      alloc-to : Data.List.Relation.Unary.All.All (AllocTo inl) (shaped budget tail)

    image : AbstractTrace
    image = shaped budget tail
