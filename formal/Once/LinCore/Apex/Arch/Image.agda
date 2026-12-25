-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.Arch.Image (was `Apex`, T4b) — plan 0.146 B1.7c (D465): ★ THE NEW IMAGE ON ANY ARCH.
--
-- An arch is an `ArchSim` (`Adequacy.ArchCorrectness.Interface`). Over it,
-- the compiled program's new image (the bridge's facts `bf`, D460–D462) has
-- the program's trace: the flat theorem (`FlatTop.ExprApex`) at the arch's
-- start, the image's shape facts (`ImageAll`, `ImageGuard`, and what it
-- still owes, `Owed`: B1.7b), its arith table (D464: `ImageOwned`), into
-- the arch's theorem (`ArchSim.sim`). Nothing here names an arch.
--
-- Build time: `LinCore.Apex` (102 s) was split along its parts (this
-- module, `Apex.Arch.Expansion`, `Apex.Arch.CallModeHelpers`,
-- `Apex.Arch.CallMode`, `Apex.Arch.File`), no proof changed. Before that, the owned-entry
-- evidence was sealed per docs/performance-patterns.md item 8 (D493):
-- 117 s → 43 s.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Data.Nat using (ℕ)

module Once.LinCore.Apex.Arch.Image (o : CanonicalName) {B : Backend} (A : ArchSim o B) where

open import Data.List using (List; _∷_)
open import Once.LinCore.Compile.Loader using (bw)
open import Data.String.Base using (String)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _,_)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; AbstractInstr; instr-ctrl; c-ret; c-start; start-stack-words; instr-call-closure; instr-sigop; instr-alloc-heap; instr-free-heap; SV-Ptr; SV-Code; CmpFit; module LocState; module AllocState)
import Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Arith.Machine.IR using (ArithBlock)
import Once.Adequacy.BlockTable as BT
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.IR
import Once.IRTy
import Once.LinCore.Machine.Literals
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.ImageSyms
import Data.Nat
import Data.List.Relation.Unary.Any
open import Once.CCC.Codegen.ImageExterns using (image-externs; ImageWF)
open import Data.Bool.Base using (Bool)
open import Once.LinCore.Apex.ImageInterface using (ImageCore)

open ArchSim A
open FlatMachine {FS} using (fetch; find-thunk; module FlatState)
open FlatState using (fpc; floc; fclosure; fret; falloc)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted)


-- (`file-wf` at a room-checked image: the pass keeps its start first)
wf-room : ∀ b rsv (t : AbstractTrace) (bs : List ArithBlock) (ex : List String)
        → ImageWF (Rooms.room-checks (FrameSemantics.fs-rooms FS) (instr-ctrl (c-start b rsv) ∷ t)) bs ex
        → Data.List.Relation.Unary.All.All (CmpFit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS)) (Rooms.room-checks (FrameSemantics.fs-rooms FS) (instr-ctrl (c-start b rsv) ∷ t))
        → Backend.AsmWF B (Backend.file B (Rooms.room-checks (FrameSemantics.fs-rooms FS) (instr-ctrl (c-start b rsv) ∷ t)) (file-table (Backend.payload B) bs) ex)
wf-room b rsv t bs ex w f =
  subst (λ p → Backend.AsmWF B (Backend.file B p (file-table (Backend.payload B) bs) ex)) (sym (Rooms.room-checks-∷ (FrameSemantics.fs-rooms FS) _ t))
        (file-wf b (Rooms.rsv-of (FrameSemantics.fs-rooms FS) (instr-ctrl (c-start b rsv) ∷ t)) (Rooms.room-rest (FrameSemantics.fs-rooms FS) _ t) bs ex (subst (λ p → ImageWF p bs ex) (Rooms.room-checks-∷ (FrameSemantics.fs-rooms FS) _ t) w)
          (subst (Data.List.Relation.Unary.All.All (CmpFit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS))) (Rooms.room-checks-∷ (FrameSemantics.fs-rooms FS) _ t) f))

-- a fetched instruction is a member, a member is fetched somewhere (both modes' tables: `Apex.Arch.Expansion`, `Apex.Arch.CallMode`)
fetch-∈ : ∀ (xs : AbstractTrace) k {i} → fetch xs k ≡ just i → i ∈ xs
fetch-∈ (x ∷ xs) Data.Nat.zero    refl = Data.List.Relation.Unary.Any.here refl
fetch-∈ (x ∷ xs) (Data.Nat.suc k) e    = Data.List.Relation.Unary.Any.there (fetch-∈ xs k e)

∈-fetch : ∀ (xs : AbstractTrace) {i} → i ∈ xs → Σ ℕ λ k → fetch xs k ≡ just i
∈-fetch (x ∷ xs) (Data.List.Relation.Unary.Any.here refl) = 0 , refl
∈-fetch (x ∷ xs) (Data.List.Relation.Unary.Any.there m) = let (k , f) = ∈-fetch xs m in Data.Nat.suc k , f

-- ★ the compiled program (D460–D462): the bridge's facts of `ir` over `tbl`
-- (`Bridge.Program.Build.Bridged`; the compile pipeline's: `Bridge.Program.Linked.bridged`), and its
-- lowering's image with everything the route reads of it (`Apex.ImageInterface.ImageCore`, any
-- image's: the register path's `VCode.Apex.FileRoute.coreV`); the equation to the compiler's image is the
-- files' last step (`VCode.Apex.FileRoute`)
module Core (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir)
  {inl : Bool} (L : ImageCore A tbl ir bf inl) where
  module BF = Once.LinCore.Bridge.Program.Build.Bridged bf
  module LI = ImageCore L
  -- the symbol facts, from the invariants (D535)
  module SW = Once.LinCore.ImageSyms.Inv.With (fs-numerics FS) (fs-ffi FS) bw {FS}
                (Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm) LI.budget LI.tail LI.sym-inv

  image : AbstractTrace
  image = LI.image

  P′ : AbstractTrace
  P′ = Rooms.room-checks (FrameSemantics.fs-rooms FS) image

  -- ★ the file's table: the program's blocks (D464: `Image.ArithBlocks.imageBlocks`, as `Emit.blocksOf`)
  bs = Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm
  env = block-env (file-table (Backend.payload B) bs)

  -- ★ WHAT THE NEW IMAGE OWES THE ARCH LAYER: that its externals miss its table (what
  -- master's `external-sigop-contract` assumes of its file: compiler symbols apart from the
  -- source's names). (Its run facts — a slot in the frame, a closure call's cell, a return
  -- owed and its budget — are the machine's gates now, B1.7b D458: nothing of the run is owed.)
  record Owed : Set where
    field
      o-ext-miss : ExtMiss FS env P′

  -- ★ THE ARITH TABLE (D464): every op call of the image names one of its blocks — an op of the
  -- universe's, lowered (`ImageAll.sigops`), canonical by the bridge (`FlatTop.canon`), so
  -- `Named` (`ImageOwned.named-call`)
  named : Data.List.Relation.Unary.All.All (BT.SigNamed bs) P′
  named = Data.List.Relation.Unary.All.tabulate λ {i} m {A} {B} si e → LI.named-op si (subst (λ j → j ∈ P′) e m)

  o-table : Owed → ArithTable P′ env
  o-table O = table P′ bs named (Owed.o-ext-miss O)

  -- ★ the image facts the arch layer reads: all proved
  emitted : Emitted image
  emitted = LI.emitted

  -- ★★ THE NEW IMAGE ON THE ARCH: its run has the trace of the program (master's `conc-tr`)
  conc-trᴺ : Owed
           → Machine.trace (δ env (compile P′)) init ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
  conc-trᴺ O = sim (irProgram tbl ir) _ _ _ env emitted (o-table O)
                   LI.flat-sound LI.flat-ir

  -- ★★ THE FILE: what the backend writes for the image (its code, its blocks' table, the
  -- externs `ex`; `Emit.emitCore`) runs with the program's trace
  file-trᴺ : (ex : List String) → Owed
           → run-file (Backend.file B P′ (file-table (Backend.payload B) bs) ex) ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)
  file-trᴺ ex O = subst (λ T → T ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics FS) (FrameSemantics.fs-interp FS)) (sym (file-runs P′ bs ex)) (conc-trᴺ O)

  -- ★ its blocks are the compiler's (`Compile.ImageAndFile`: what `Emit` writes), over the bridge's sources
  -- and main (its image: `Apex.ImageInterface.image-eq`, `VCode.Apex.Image.image-eq`)
  blocks-eq : bs ≡ Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm
  blocks-eq = refl

  -- ★★ THE FILE OF THE IMAGE (`Compile.ImageAndFile.fileOfImage`) runs with the program's trace

  -- ★★ THE FILE IS WHAT THE ASSEMBLER DEMANDS (D466): the image's symbols are well-formed
  -- (`Apex.ImageInterface.image-wf`), so the backend's file of it is (`ArchSim.file-wf`)

  file-wfᴺ : Backend.AsmWF B (Backend.file B P′ (file-table (Backend.payload B) bs) (image-externs image))
  file-wfᴺ = wf-room _ _ _ bs (image-externs image) SW.image-wf
               (Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep.room-fit {FS} (FrameSemantics.fs-rooms FS) image LI.core-fit)

  -- …the file of the image (`Compile.ImageAndFile.fileOfImage`, its externs the image's): `Apex.Arch.File`
