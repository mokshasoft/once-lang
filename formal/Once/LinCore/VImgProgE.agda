-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImgProgE — plan 0.159 (D743 item 7, D748): ★ THE VCODE
-- IMAGE'S SHAPE FACTS AT THE PROGRAM, over the block evidence as a variable
-- (`VShProgE.G.VP es`, D700: the instance's evidence is solved, never
-- compared, `VApexLO.ev`). The image `progC mainV (VP es)` is `shaped` at
-- main's frame (`progC-tail`, `refl`); its `Emitted` (`VImgEmitted`) from
-- the shape obligations O1–O4 (`LS`, `LR`, `SM`: each function's and main's
-- targets and calls) and the VCode facts the lowering still owes (`Owed`:
-- cells of a word at least, code words naming the program's trampolines);
-- no record word at all (`VImgEm`, of every emitted program).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.LinCore.Flat using (Base)
open import Data.Nat using (ℕ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

module Once.LinCore.VImgProgE (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                              (word-eq : FrameSemantics.frame-word FS ≡ slot-size) (bw : Base → ℕ) where

open import Data.Bool using (true)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (just)
open import Data.Empty using (⊥)
open import Data.Product using (_,_; proj₁; proj₂)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace; RegOps; instr-ctrl; c-start; start-stack-words; instr-load; instr-store; s-word; p-rec)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core (fs-numerics FS) using (One; Defs; LTm)
open import Once.LinCore.Keys (fs-numerics FS) bw using (univ; allK; module In)
open import Once.LinCore.VLower (fs-numerics FS) bw using (module ProgramV)
open import Once.LinCore.VCode (fs-numerics FS) using (VFun)
open import Once.LinCore.VImgQ (fs-numerics FS) {FS} using (AllF; module Forms)
open import Once.LinCore.VImgEm (fs-numerics FS) {FS} using (LdC; SzI; CodeP; module E)
open import Once.LinCore.ApexImage using (shaped)
import Once.LinCore.VShProgE
import Once.LinCore.VImgEmitted
import Once.LinCore.VEmit
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext

open FlatMachine {FS} using (fetch)

module P {Γ} (ds : Defs Γ) (f : LTm Γ One One) (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps)
         (es : All (In.BIn (univ ds f)) (allK (univ ds f))) where
  module SG = Once.LinCore.VShProgE.G (fs-numerics FS) (fs-ffi FS) bw {FS} ds f ldConst k ro es
  module EM = Once.LinCore.VImgEmitted.Em o FS slot-size word-eq ldConst ld k ro
  module EE = E ldConst ld k ro
  open Once.LinCore.VEmit.Emit (fs-numerics FS) ldConst k ro using (progC; frOf)
  open Forms ldConst k ro using (tailOf)

  -- the program over the evidence, and main
  VP : List (VFun ℕ)
  VP = SG.VP

  mainV : VFun ℕ
  mainV = ProgramV.mainV ds f (univ ds f) refl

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
      codes-main : AllF (CodeP VP) mainV
      codes      : All (AllF (CodeP VP)) VP

  private
    vf : ∀ {g} → SG.ShapeE g → AllF SzI g → AllF (CodeP VP) g → EM.VFacts VP g
    vf (cl , uq , tg , cs , ai) s c = record { targets = tg ; calls = cs ; sizes = s ; codes = c }

    vfs : ∀ gs → All SG.ShapeE gs → All (AllF SzI) gs → All (AllF (CodeP VP)) gs → All (EM.VFacts VP) gs
    vfs []       []       []       []       = []
    vfs (g ∷ gs) (h ∷ hs) (s ∷ ss) (c ∷ cs) = vf h s c ∷ vfs gs hs ss cs

  -- ★★ the image's `Emitted`, from O1–O3 (`LS`, `LR`: every function's shape; `SM`: main's) and `Owed`
  emitted : SG.LowShE → SG.LowRetE → SG.ShapeE mainV → Owed
          → Once.Adequacy.ArchCorrectness.FlatCore.RunContext.Emitted o FS slot-size word-eq image
  emitted LS LR SM ow =
    EM.emitted mainV VP (vf SM (Owed.sizes-main ow) (Owed.codes-main ow))
               (vfs VP (SG.all-shape-of LS LR) (Owed.sizes ow) (Owed.codes ow))

  -- ★ no record word (any emitted program)
  no-lrec : ∀ p w r → fetch image p ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
  no-lrec = EE.no-lrec mainV VP

  no-srec : ∀ p w r → fetch image p ≡ just (instr-store r (p-rec w)) → ⊥
  no-srec = EE.no-srec mainV VP
