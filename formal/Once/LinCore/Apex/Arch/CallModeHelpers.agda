-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.Arch.CallModeHelpers (was `ApexCH`, T4b) — (split from `Apex`, `Apex.Arch.CallMode`, for build time: the call mode's helpers) plan 0.146 B1.7c (D465): ★ THE NEW IMAGE ON ANY ARCH.
--
-- An arch is an `ArchSim` (`Adequacy.ArchCorrectness.Interface`). Over it,
-- the compiled program's new image (the bridge's facts `bf`, D460–D462) has
-- the program's trace: the flat theorem (`FlatTop.ExprApex`) at the arch's
-- start, the image's shape facts (`ImageAll`, `ImageGuard`, and what it
-- still owes, `Owed`: B1.7b), its arith table (D464: `ImageOwned`), into
-- the arch's theorem (`ArchSim.sim`). Nothing here names an arch.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat using (ℕ)
open import Data.Bool.Base using (false)

module Once.LinCore.Apex.Arch.CallModeHelpers (o : CanonicalName) {B : Backend} (A : ArchSim o B) where

open import Data.List using (List)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _,_)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.Denotation.Program using (IRFun)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; AbstractInstr; AbstractReg; Output; instr-ctrl; c-ret; c-start; start-stack-words; instr-call-closure; instr-sigop; instr-alloc-heap; instr-free-heap; SV-Ptr; SV-Code; module LocState; module AllocState)
open import Data.Sum.Base using (_⊎_)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.Adequacy.BlockTable as BT
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.Adequacy.ArchCorrectness.ExpandSim
import Once.Adequacy.ArchCorrectness.ExpandSimCall
import Once.Adequacy.ArchCorrectness.OutlineEmitted
import Once.CCC.Codegen.AllocOutline
import Once.CCC.Codegen.AllocOutlineSizes
import Once.CCC.Codegen.AllocExpandClasses
import Once.CCC.Codegen.AllocClassFacts
import Once.CCC.Codegen.AllocExpandEmitted
import Once.CCC.Codegen.AllocExpand
import Once.SigOp.Info
import Data.Nat
open import Once.LinCore.Apex.ImageInterface using (ImageCore)

open ArchSim A
open FlatMachine {FS} using (fetch; find-thunk; module FlatState)
open FlatState using (fpc; floc; fclosure; fret; falloc)
open Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (Emitted)



-- (`file-wf` at a room-checked image: the pass keeps its start first)

open import Once.LinCore.Apex.Arch.Image o A

module NewImageCH (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
  (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics FS) (Interp.sig (FrameSemantics.fs-interp FS)) tbl ir)
  (L : ImageCore A tbl ir bf false) where
  open Core tbl ir bf L

  module ByAlloc (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) where
    private
      module XS = Once.Adequacy.ArchCorrectness.ExpandSim o A
      module PL = Once.CCC.Codegen.AllocClassFacts.Choice a image
    module CL = Once.CCC.Codegen.AllocExpandClasses
    private
      module CLF = Once.CCC.Codegen.AllocClassFacts.Fetch {FS}
      module CD = Once.CCC.Codegen.AllocExpandEmitted.Code {FS} PL.C PL.small PL.in-range PL.fits
      module EM = Once.CCC.Codegen.AllocExpandEmitted {FS}

    ------------------------------------------------------------------------
    -- ★★ D482: THE ALLOCATOR AS A CALL (the default mode; `--inline-alloc` is the
    -- expansion above): the expansion of the OUTLINED image, its sites calls of one
    -- routine per size of the image's, the same trace
    ------------------------------------------------------------------------

    module XC = Once.Adequacy.ArchCorrectness.ExpandSimCall o A
    private
      module OE = Once.Adequacy.ArchCorrectness.OutlineEmitted o FS slot-size word-eq
    module OS = Once.CCC.Codegen.AllocOutlineSizes {FS}

    -- the routines' sizes: the image's, each once
    -- (spelled as `Compile.ImageAndFile.ofImageₘ`: the file's statement and this compare by names, not by
    -- evaluating the sizes over two spellings of the image; docs/performance-patterns.md A3)
    ksᶜ : List ℕ
    ksᶜ = CL.dsizes image

    imageᵒ : AbstractTrace
    imageᵒ = Once.CCC.Codegen.AllocExpand.outline ksᶜ image

    module PLC = Once.CCC.Codegen.AllocClassFacts.Choice a imageᵒ
    module CDC = Once.CCC.Codegen.AllocExpandEmitted.Code {FS} PLC.C PLC.small PLC.in-range PLC.fits

    imageᶜ : AbstractTrace
    imageᶜ = Once.CCC.Codegen.AllocExpand.expand PLC.C imageᵒ

    P‴ : AbstractTrace
    P‴ = Rooms.room-checks (FrameSemantics.fs-rooms FS) imageᶜ

    module _ where
      ks-pos : ∀ k → k ∈ ksᶜ → 1 Data.Nat.≤ k
      ks-pos = OS.dsizes-pos image (Emitted.em-alloc emitted)

      ks-in : ∀ q k → (Σ AbstractReg λ ar → fetch LI.tail q ≡ just (instr-alloc-heap ar k)) ⊎ (fetch LI.tail q ≡ just (instr-free-heap k)) → k ∈ ksᶜ
      ks-in q k e = OS.in-dsizes image (Data.Nat.suc q) k e

      -- (plan 0.159) the image is emitted for the call mode: every allocation writes Output
      out-at : ∀ q r k → fetch LI.tail q ≡ just (instr-alloc-heap r k) → r ≡ Output
      out-at q r k e = Data.List.Relation.Unary.All.lookup LI.alloc-to (fetch-∈ image (Data.Nat.suc q) e) refl

      emᵒ : Emitted imageᵒ
      emᵒ = OE.emitted ksᶜ LI.budget start-stack-words LI.tail emitted ks-pos ks-in SW.calls-apart SW.skip-labels

      -- an op the room-checked call image calls is one the room-checked image calls
      sig-backᶜ : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) → instr-sigop si ∈ P‴ → instr-sigop si ∈ P′
      sig-backᶜ si m = EM.∈-room (FrameSemantics.fs-rooms FS) image (Once.CCC.Codegen.AllocOutline.sig-out {FS} si ksᶜ LI.budget start-stack-words LI.tail
                         (CDC.exp-sig 0 imageᵒ (Emitted.em-alloc emᵒ) si (EM.room-sig (FrameSemantics.fs-rooms FS) imageᶜ si m))) (λ _ _ ())

    namedᶜ : Data.List.Relation.Unary.All.All (BT.SigNamed bs) P‴
    namedᶜ = Data.List.Relation.Unary.All.tabulate λ {i} m {A} {B} si e →
      LI.named-op si (sig-backᶜ si (subst (λ j → j ∈ P‴) e m))

    ext-missᶜ : Owed → ExtMiss FS env P‴
    ext-missᶜ O si k ex f =
      let (k′ , f′) = ∈-fetch P′ (sig-backᶜ si (fetch-∈ P‴ k f)) in Owed.o-ext-miss O si k′ ex f′

    -- ★★ THE CALL MODE ON THE ARCH: its run has the trace of the program
