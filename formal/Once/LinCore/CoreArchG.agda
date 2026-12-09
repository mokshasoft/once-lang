-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreArchG — plan 0.159 (slimming `Adequacy.CoreArch`):
-- ★ THE COMPILER'S FILE ON ANY ARCH, the proof over a `Glue`.
--
-- `Adequacy.CoreArch`'s generic part, moved here word for word, so that the
-- module that applies it at each arch's simulation (`CoreArch`: the three
-- `ArchCorrectness.<Arch>.Sim`s and `CoreOwed`) elaborates no proof of its
-- own, and so that neither loads the front end's bridges
-- (`Adequacy.Compile`, 85 modules): the arch's run of a file and its
-- assembler's check are `Adequacy.Compile.run-file`/`AsmWF-of`'s clauses,
-- spelled out here (`run-fileᶜ`/`AsmWF-ofᶜ`, by the arch: at a given arch
-- they reduce to the same CPU terms, so `ArchCorrectness` meets them by
-- one unfolding each).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.CoreArchG where

open import Data.Bool using (Bool)
open import Data.List using (List)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (inj₂)
open import Data.Sum.Properties using (inj₂-injective)
open import Data.Unit using (⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Trace using (Tr; _⊑ᵗ⟨_⟩_)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.Parser.Module.Core using (Resolved)
open import Once.Module using (moduleSig)
open import Once.Target.Arch using (Arch; x86-64; x86-32; riscv64; arch-numerics; arch-gp)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.Target.Backends using (backend)
open import Once.Compile using (moduleToIR; moduleTable)
open import Once.Compile.Emit using (FileOf; entry-owner)
open import Once.Adequacy.CPU.Interface using (ArchSemantics; module ArchSemantics)
open import Once.Adequacy.ImageUnique using (table-names-distinct)
open import Once.LinCore.Emit using (coreFileOf; coreAfter; fileOf; toFileOf)
open import Once.LinCore.CoreFile using (core-gated; core-lib; module Prog)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
import Once.Adequacy.CPU
import Once.CCC.Codegen.AllocExpandClasses
import Once.IR
import Once.IRTy
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; ExtMiss)
import Once.LinCore.Top
import Once.LinCore.Apex
import Once.LinCore.Chosen
import Once.LinCore.ExprBuild

------------------------------------------------------------------------
-- The arch's run of a file and its assembler's check: `Adequacy.Compile.AsmWF-of`/`run-file`,
-- clause for clause
------------------------------------------------------------------------

AsmWF-ofᶜ : (arch : Arch) → FileOf arch → Set
AsmWF-ofᶜ x86-64  = ArchSemantics.AsmWF (Once.Adequacy.CPU.arch-semantics x86-64)
AsmWF-ofᶜ x86-32  = ArchSemantics.AsmWF (Once.Adequacy.CPU.arch-semantics x86-32)
AsmWF-ofᶜ riscv64 = ArchSemantics.AsmWF (Once.Adequacy.CPU.arch-semantics riscv64)

run-fileᶜ : (arch : Arch) → Interp → FileOf arch → Tr ⊤
run-fileᶜ x86-64  ι F = ArchSemantics.run-trace (Once.Adequacy.CPU.arch-semantics x86-64)  ι F (ArchSemantics.initialState (Once.Adequacy.CPU.arch-semantics x86-64)  F)
run-fileᶜ x86-32  ι F = ArchSemantics.run-trace (Once.Adequacy.CPU.arch-semantics x86-32)  ι F (ArchSemantics.initialState (Once.Adequacy.CPU.arch-semantics x86-32)  F)
run-fileᶜ riscv64 ι F = ArchSemantics.run-trace (Once.Adequacy.CPU.arch-semantics riscv64) ι F (ArchSemantics.initialState (Once.Adequacy.CPU.arch-semantics riscv64) F)

------------------------------------------------------------------------
-- What an arch gives the proof
------------------------------------------------------------------------

record Glue (arch : Arch) (ι : Interp) : Set₁ where
  field
    -- its simulation, at a program's table
    A        : List IRFun → ArchSim entry-owner (backend arch)
    -- what the new image still owes (`CoreOwed`): its externals miss its blocks' table
    ext-miss : ∀ tbl (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
                 (bf : Once.LinCore.ExprBuild.Bridged (fs-numerics (ArchSim.FS (A tbl)))
                         (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS (A tbl)))) tbl ir)
             → ExtMiss (ArchSim.FS (A tbl)) (Once.LinCore.Apex.NewImage.env entry-owner (A tbl) tbl ir bf (Once.LinCore.Chosen.apex entry-owner (A tbl) tbl ir bf))
                                           (Once.LinCore.Apex.NewImage.P′ entry-owner (A tbl) tbl ir bf (Once.LinCore.Chosen.apex entry-owner (A tbl) tbl ir bf))
    -- the simulation is the arch's: its numerics, its world, its run of a file, its assembler's check
    num : ∀ tbl → fs-numerics (ArchSim.FS (A tbl)) ≡ arch-numerics arch
    -- …and its general-purpose registers, the compiler's count of them (D534)
    gp  : ∀ tbl → FrameSemantics.fs-gp (ArchSim.FS (A tbl)) ≡ arch-gp arch
    int : ∀ tbl → FrameSemantics.fs-interp (ArchSim.FS (A tbl)) ≡ ι
    run : ∀ tbl F → ArchSim.run-file (A tbl) F ≡ run-fileᶜ arch ι (toFileOf arch F)
    wf  : ∀ F → Backend.AsmWF (backend arch) F → AsmWF-ofᶜ arch (toFileOf arch F)

------------------------------------------------------------------------
-- ★ The compiler's file, on any arch
------------------------------------------------------------------------

module _ {arch : Arch} {ι : Interp} (G : Glue arch ι) where
  open Glue G

  core-tr : ∀ (doOpt : Bool) (m : Resolved) (F : FileOf arch) → coreFileOf arch doOpt Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m ≡ inj₂ F
          → ∀ (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) → moduleToIR m ≡ just ir → moduleSig m ≡ Interp.sig ι
          → run-fileᶜ arch ι F ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (arch-numerics arch) ι
  core-tr doOpt m F e ir mi ls =
    subst (λ H → run-fileᶜ arch ι H ⊑ᵗ⟨ _≡_ ⟩ Tm) (sym (P.core-is doOpt F e))
      (subst (λ R → R ⊑ᵗ⟨ _≡_ ⟩ Tm) (run tbl _)
        (subst₂ (λ fmt ι′ → ArchSim.run-file (A tbl) (fileOf (backend arch) Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false fmt (arch-gp arch) P.EPm.srcs P.EPm.mpm)
                              ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ fmt ι′)
                (num tbl) (int tbl)
                (subst (λ k → ArchSim.run-file (A tbl) (fileOf (backend arch) Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false (fs-numerics (ArchSim.FS (A tbl))) k P.EPm.srcs P.EPm.mpm)
                              ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS (A tbl))) (FrameSemantics.fs-interp (ArchSim.FS (A tbl))))
                       (gp tbl)
                       (T.file★ O P.EPm.srcs P.EPm.src-eq P.EPm.mpm P.EPm.main-eq))))
    where
      tbl = moduleTable m
      Tm = ⟦ just (irProgram tbl ir) ⟧IRᵗ (arch-numerics arch) ι
      module P = Prog arch Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m ir mi using (core-is; module EPm)
      module T = Once.LinCore.Top.Program entry-owner (A tbl) m tbl ir mi (table-names-distinct m) refl
                   (trans ls (cong Interp.sig (sym (int tbl)))) Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false
                   using (file★; bf; module N)
      O : T.N.Owed
      O = record { o-ext-miss = ext-miss tbl ir T.bf }

  core-wf : ∀ (doOpt : Bool) (m : Resolved) (F : FileOf arch) → coreFileOf arch doOpt Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m ≡ inj₂ F
          → moduleSig m ≡ Interp.sig ι → AsmWF-ofᶜ arch F
  core-wf doOpt m F e ls = by (moduleToIR m) refl
    where
      tbl = moduleTable m
      by : ∀ mir → moduleToIR m ≡ mir → AsmWF-ofᶜ arch F
      by nothing mi =
        let (c , x) = core-gated arch doOpt Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m e
        in subst (AsmWF-ofᶜ arch) (inj₂-injective (trans (sym (trans (cong (coreAfter arch Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m) x) (core-lib arch Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m mi c))) e))
                 (wf _ (ArchSim.empty-wf (A tbl)))
      by (just ir) mi =
        subst (AsmWF-ofᶜ arch) (sym (P.core-is doOpt F e))
          (wf _ (subst₂ (λ fmt k → Backend.AsmWF (backend arch) (fileOf (backend arch) Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false fmt k P.EPm.srcs P.EPm.mpm)) (num tbl) (gp tbl)
                   (T.file-wf★ P.EPm.srcs P.EPm.src-eq P.EPm.mpm P.EPm.main-eq)))
        where
          module P = Prog arch Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false m ir mi using (core-is; module EPm)
          module T = Once.LinCore.Top.Program entry-owner (A tbl) m tbl ir mi (table-names-distinct m) refl
                       (trans ls (cong Interp.sig (sym (int tbl)))) Once.CCC.Codegen.AllocExpandClasses.alloc-slab Data.Bool.false
                       using (file-wf★)
