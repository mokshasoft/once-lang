-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CoreArch — plan 0.146 B1.7 step 3 (D466): ★ THE
-- COMPILER'S FILE ON EACH ARCH (what `Adequacy.Compile.ArchCorrect` asks).
--
-- The compiler's file (`LinCore.Compile.Driver.coreFileOf`) of a program is its new
-- image's (`LinCore.CoreFile.Prog.core-is`), so on each arch (its `ArchSim`,
-- `ArchCorrectness.<Arch>.Sim`):
--   * it is what the assembler demands (`LinCore.Top.Program.file-wf★`; a
--     library's is the empty file, `ArchSim.empty-wf`, D467);
--   * running it follows the program's trace (`LinCore.Top.Program.file★`),
--     at the meaning of the program the module compiles to, unoptimized.
-- What the new image still owes is `CoreOwed`'s. One proof over any arch (`LinCore.CoreArchG`,
-- over a `Glue`: its `ArchSim`, the image's externals, and that the sim's numerics, world, run
-- and assembler check are the arch's); each arch's glue is definitional, here. (The proof sits
-- in its own module, and neither loads `Adequacy.Compile`'s front-end bridges, so this module,
-- which loads the three simulations beside it, fits the per-module cap.)
-- It sits beside `ArchCorrectness`, not under it: it is about source modules
-- (`Resolved`, `moduleToIR`), so it is the apex's join of front and back end,
-- and `ArchCorrectness.*` is back end (D419, the layer gate). So is `CoreOwed`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.Adequacy.CoreArch where

open import Data.Bool using (Bool)
open import Data.Maybe using (just)
open import Data.Sum using (inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (irProgram)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.Parser.Module.Core using (Resolved)
open import Once.Module using (moduleSig)
open import Once.Target.Arch using (Arch; x86-64; x86-32; riscv64; arch-numerics)
open import Once.Compile using (moduleToIR; moduleTable)
open import Once.Compile.Emit using (FileOf; entry-owner)
open import Once.LinCore.Compile.Driver using (coreFileOf)
open import Once.LinCore.CoreArchG using (Glue)
open import Once.Adequacy.FileRun using (AsmWF-of; run-file)
import Once.CCC.Codegen.AllocExpandClasses
import Once.IR
import Once.IRTy
import Once.Adequacy.CoreOwed as CO
import Once.Adequacy.ArchCorrectness.X86-64.ResourceBounds as RB64
import Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds as RB32
import Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds as RBrv

------------------------------------------------------------------------
-- ★ The compiler's file, on any arch (`LinCore.CoreArchG`: the proof over an arch's `Glue`; the
-- arch's run of a file and its assembler's check are `Adequacy.FileRun`'s `run-file`/`AsmWF-of`,
-- `Adequacy.Compile`'s)
------------------------------------------------------------------------

core-tr : ∀ {arch : Arch} {ι : Interp} (G : Glue arch ι)
          (doOpt : Bool) (m : Resolved) (F : FileOf arch) → coreFileOf arch doOpt Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m ≡ inj₂ F
        → ∀ (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) → moduleToIR m ≡ just ir → moduleSig m ≡ Interp.sig ι
        → run-file arch ι F ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (arch-numerics arch) ι
core-tr = Once.LinCore.CoreArchG.core-tr

core-wf : ∀ {arch : Arch} {ι : Interp} (G : Glue arch ι)
          (doOpt : Bool) (m : Resolved) (F : FileOf arch) → coreFileOf arch doOpt Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m ≡ inj₂ F
        → moduleSig m ≡ Interp.sig ι → AsmWF-of arch F
core-wf = Once.LinCore.CoreArchG.core-wf

------------------------------------------------------------------------
-- Each arch's glue (definitional)
------------------------------------------------------------------------

x86-64-glue : ∀ (ι : Interp) → RB64.RegRange entry-owner ι → RB64.AddrNoWrap entry-owner ι → RB64.LitFits entry-owner ι
            → Glue x86-64 ι
x86-64-glue ι r a l = record
  { A = λ tbl → CO.X86-64.A entry-owner tbl ι r a l ; ext-miss = λ tbl → CO.X86-64.ext-miss entry-owner tbl ι r a l tbl
  ; num = λ _ → refl ; gp = λ _ → refl ; int = λ _ → refl ; run = λ _ _ → refl ; wf = λ _ w → w }

x86-32-glue : ∀ (ι : Interp) → RB32.RegRange entry-owner ι → RB32.AddrNoWrap entry-owner ι → RB32.LitFits entry-owner ι
            → Glue x86-32 ι
x86-32-glue ι r a l = record
  { A = λ tbl → CO.X86-32.A entry-owner tbl ι r a l ; ext-miss = λ tbl → CO.X86-32.ext-miss entry-owner tbl ι r a l tbl
  ; num = λ _ → refl ; gp = λ _ → refl ; int = λ _ → refl ; run = λ _ _ → refl ; wf = λ _ w → w }

riscv64-glue : ∀ (ι : Interp) → RBrv.RegRange entry-owner ι → RBrv.SlotAddrNoWrap entry-owner ι → RBrv.AddrNoWrap entry-owner ι
             → RBrv.LitFits entry-owner ι → Glue riscv64 ι
riscv64-glue ι r s a l = record
  { A = λ tbl → CO.RiscV64.A entry-owner tbl ι r s a l ; ext-miss = λ tbl → CO.RiscV64.ext-miss entry-owner tbl ι r s a l tbl
  ; num = λ _ → refl ; gp = λ _ → refl ; int = λ _ → refl ; run = λ _ _ → refl ; wf = λ _ w → w }
