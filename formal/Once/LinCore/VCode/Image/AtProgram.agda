-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.AtProgram (was `VImgProgE`, T4b) — plan 0.159 (D743 item 7, D748): ★ THE VCODE
-- IMAGE'S SHAPE FACTS AT THE PROGRAM, over the block evidence as a variable
-- (`VCode.Shape.Program.G.VP es`, D700: the instance's evidence is solved, never
-- compared, `VCode.Apex.LoweredFromObligations.ev`). The image `progC mainV (VP es)` is `shaped` at
-- main's frame (`progC-tail`, `refl`); its `Emitted` (`VCode.Image.Emitted`) from
-- the shape obligations O1–O4 (`LS`, `LR`, `SM`: each function's and main's
-- targets and calls) and the VCode facts the lowering still owes (`Owed`:
-- cells of a word at least, code words naming the program's trampolines);
-- no record word at all (`VCode.Image.EmittedFields`, of every emitted program).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)

module Once.LinCore.VCode.Image.AtProgram (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                              (word-eq : FrameSemantics.frame-word FS ≡ slot-size) (bw : Base → ℕ) where

open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (Bool; true; false)
open import Once.CCC.Label using (EntryId)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_,_)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace; RegOps; instr-load; instr-store; s-word; p-rec; CmpFit)
open import Once.CCC.Machine.AllocTo using (AllocTo)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax (fs-numerics FS) using (One; Defs; LTm)
open import Once.LinCore.Image.Universe (fs-numerics FS) bw using (univ; allK; module In)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics FS) bw using (module ProgramV)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun)
open import Once.LinCore.VCode.Image.EveryInstruction (fs-numerics FS) {FS} using (AllF; module Forms)
open import Once.LinCore.VCode.Image.EmittedFields (fs-numerics FS) {FS} using (LdC; SzI; TgI; CodeP; module E)
open import Once.LinCore.Apex.ImageInterface using (shaped)
import Once.LinCore.VCode.Shape.Program
import Once.LinCore.VCode.Image.Emitted
import Once.LinCore.VCode.Image.FunctionsWalk
import Once.LinCore.VCode.Image.FreeLeaves
import Once.LinCore.VCode.Compile.FreeFunctions
import Data.List.Relation.Unary.All
import Once.CCC.Machine.LeafPoints
import Once.LinCore.VCode.Compile.Emit
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext

open FlatMachine {FS} using (fetch)

module P {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps)
         (es : All (In.BIn (univ ds f)) (allK (univ ds f))) where
  module SG = Once.LinCore.VCode.Shape.Program.G (fs-numerics FS) (fs-ffi FS) bw {FS} ds f ldConst k ro es

  -- the program over the evidence, and main
  VP : List (VFun ℕ)
  VP = SG.VP

  mainV : VFun ℕ
  mainV = ProgramV.mainV ds f (univ ds f) refl

  -- ★ which functions are free, their frames not rounded (plan 0.111): the compiler's (`ProgramV.freeFns`)
  free : EntryId → Bool
  free = ProgramV.freeFns ds f (univ ds f) refl


  private
    module EM = Once.LinCore.VCode.Image.Emitted.Em o FS slot-size word-eq ldConst ld k ro free
    module FL = Once.LinCore.VCode.Image.FreeLeaves.F (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst ld k ro free
    module EE = E ldConst ld k ro free
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog (fs-numerics FS) ldConst k ro free using (progC; frOf)
  open Forms ldConst k ro free using (tailOf)

  -- ★ the image, shaped at main's frame
  image : AbstractTrace
  image = progC mainV VP

  image-shaped : image ≡ shaped (frOf mainV) (tailOf mainV VP)
  image-shaped = refl

  -- ★ what the lowering still owes of its VCode (beyond O1–O4): each cell of a word at least, each code word
  -- a trampoline of the program
  record Owed : Set where
    field
      sizes-main : AllF SzI mainV
      sizes      : All (AllF SzI) VP
      -- D765 continued: every tag a coproduct injection's
      tags-main  : AllF TgI mainV
      tags       : All (AllF TgI) VP
      codes-main : AllF (CodeP VP) mainV
      codes      : All (AllF (CodeP VP)) VP

  private
    vf : ∀ {g} → SG.ShapeE g → AllF SzI g → AllF TgI g → AllF (CodeP VP) g → EM.VFacts VP g
    vf (cl , uq , tg , cs , ai) s t c = record { targets = tg ; calls = cs ; sizes = s ; tags = t ; codes = c }

    vfs : ∀ gs → All SG.ShapeE gs → All (AllF SzI) gs → All (AllF TgI) gs → All (AllF (CodeP VP)) gs → All (EM.VFacts VP) gs
    vfs []       []       []       []       []       = []
    vfs (g ∷ gs) (h ∷ hs) (s ∷ ss) (t ∷ ts) (c ∷ cs) = vf h s t c ∷ vfs gs hs ss ts cs

  -- every function but main is entered by a call
  private
    entered : All (λ g → VFun.retw g ≡ 1) VP
    entered = Once.LinCore.VCode.Image.FunctionsWalk.Entered.funs-entered (fs-numerics FS) bw ds f _ es 0

  -- ★★ the image's `Emitted`, from O1–O3 (`LS`, `LR`: every function's shape; `SM`: main's) and `Owed`; its
  -- leaf points its free functions' code (`VCode.Image.FreeLeaves`, the free set valid over this program: `vd`)
  emitted : SG.LowShE → SG.LowRetE → SG.ShapeE mainV → Owed
          → Once.LinCore.VCode.Compile.FreeFunctions.valid (fs-numerics FS) free mainV VP ≡ true
          → RegOps.align-1 ro ≡ FrameSemantics.frame-align FS
          → Once.Adequacy.ArchCorrectness.FlatCore.RunContext.Emitted o FS slot-size word-eq image
  emitted LS LR SM ow vd al =
    let fm = vf SM (Owed.sizes-main ow) (Owed.tags-main ow) (Owed.codes-main ow)
        fs = vfs VP (SG.all-shape-of LS LR) (Owed.sizes ow) (Owed.tags ow) (Owed.codes ow)
    in EM.emitted mainV VP
         (subst (λ a → Once.CCC.Machine.LeafPoints.Leaves {FS} a image) al
                (FL.At.leaves mainV VP vd (EM.VFacts.targets fm) (Data.List.Relation.Unary.All.map EM.VFacts.targets fs) refl entered))
         fm fs

  -- ★ no record word (any emitted program)
  no-lrec : ∀ p w r → fetch image p ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
  no-lrec = EE.no-lrec mainV VP

  no-srec : ∀ p w r → fetch image p ≡ just (instr-store r (p-rec w)) → ⊥
  no-srec = EE.no-srec mainV VP

  -- (what an image owes of the lists: plan 0.159, a loop may hold one, `Compile.LoopHeads`)
  NoList : Set
  NoList = ∀ p l → fetch image p ≡ just (instr-list l) → ⊥

  -- ★ (plan 0.159) an allocation writes any register only where the target's allocator does; a compare's
  -- operand is one a machine at memop flag `m` reads
  alloc-to : All (AllocTo (RegOps.alloc-any ro)) image
  alloc-to = EE.em-to mainV VP

  core-fit : ∀ {m} → (RegOps.mem-opnd ro ≡ true → m ≡ true) → (RegOps.imm-opnd ro ≡ true → m ≡ true) → All (CmpFit m) image
  core-fit mo im = EE.em-fit mo im mainV VP
