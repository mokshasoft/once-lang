-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.VCodeCorrect — plan 0.159 (D753): ★★ THE `--vcode` FILE
-- OF A SOURCE MODULE, ON ANY ARCH, stated as the slot path's
-- `Adequacy.Compile.ArchCorrect.file-tr`/`file-wf` are.
--
-- The compiler's `--vcode` file (`LinCore.Compile.Driver.coreAfterᵛ`, after master's
-- gates `Compile.checkModule`) of a program is the register lowering's file
-- of its INLINED sources (`Inline.Defs.inlineDefs all`, every size/speed
-- setting: the pass at the decider `choose all`, by definition) at their
-- main (`ProgV.core-is`); a library's is the empty file. So:
--   * the bridge's facts hold at the inlined sources
--     (`LinCore.Inline.Bridged.At.bridged`, for every decider);
--   * the arch's first-cata theorem (`VCodeCorrect.<arch>.File.At.file-tr`,
--     over `VCodeCorrect.Glue.ArchTr`) gives the file's run refines the
--     INLINED table's meaning;
--   * the pass's meaning (`LinCore.Inline.Meaning.inline-meaning`, for
--     every decider; D753 (A), from effect soundness at the table) brings it
--     to master's meaning of the program, `moduleTable m`.
--
-- No premise beyond the world answering the program's declarations. The external ops' names need none (D753 amended): they are the program's
-- references, word names by the checker's guard (D329), carried by the
-- bridge (`ElaborateLinked.DeclIn`), and no word name's symbol is a block's
-- (`LinCore.Bridge.Program.ExternalNames.word-nb`).
-- It sits at the apex, beside `Certified` (plan 0.154 D2: the back end does
-- not reach the front end). It is over ANY arch's simulation and theorem
-- (`VCodeCorrect.Glue`), so its cone is the front end's and the image's
-- (391 modules, 81 MB), not an arch's. Its application at each arch
-- (`VCodeCorrect.<arch>.File.At`) is the per-arch root
-- `VCodeCorrect.<arch>` (D754), checked at the apex cap (`APEX_ROOTS` in
-- `formal/Makefile`, 4500M); their cones and times are recorded in plan
-- 0.159 T4b.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.Adequacy.VCodeCorrect where

open import Data.Bool.Base using (Bool; false)
open import Data.List.Base using (List; [])
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Sum.Properties using (inj₂-injective)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_)
open import Once.Metatheory.Trace using (⊑≈-trans)
open import Once.Denotation.ProgramTrace using (⟦_⟧IRᵗ)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.IR.Semantics.Trace using (Interp; module Interp)
open import Once.IR using (Heap)
open import Once.Parser.Module.Core using (Resolved)
open import Once.Module using (moduleSig)
open import Once.Target.Arch using (Arch; arch-numerics; arch-gp)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.Target.Backends using (backend)
open import Once.Compile using (checkModule; moduleToIR; moduleTable; CompiledFun)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Emit using (FileOf; entry-owner)
open import Once.Compile.Source using (CompiledSrc)
open import Once.CompileSrc using (srcModule; mainOf)
open import Once.CCC.FrameSemantics using (fs-numerics; module FrameSemantics)
open import Once.CCC.Codegen.AllocExpandClasses using (Alloc)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim)
open import Once.Adequacy.FileRun using (AsmWF-of; run-file)
open import Once.Adequacy.CPU using (CalleesOf)
open import Once.Adequacy.ImageUnique using (table-names-distinct)
open import Once.LinCore.Compile.Driver using (coreAfterᵛ; coreAtᵛ; srcsAtᵛ; mainAtᵛ; fileOfᵛ; toFileOf)
open import Once.LinCore.Inline.Defs using (inlineDefs; choose)
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Bridge.Program.Linked
import Once.LinCore.Inline.Bridged
open import Once.Adequacy.VCodeCorrect.Glue using (BridgedAt; FileTrᵛ; FileWfᵛ; ArchTr; ArchWf)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.LinCore.Inline.Meaning using (inline-meaning)
-- Checked with the roots, used by none yet (T4b wired it): a right fold is a
-- forward loop in any monoid (D685), the next arm's lemma (plan 0.159 T3b).
import Once.LinCore.VCode.Arm.Monoid.ForwardFold

------------------------------------------------------------------------
-- 1. THE PASS'S MEANING (D753 (A)): at a compiled program's sources, for
-- every decider, the inlined sources' table means what master's table of
-- the program means — proved (`LinCore.Inline.Meaning.inline-meaning`,
-- from effect soundness at the table), at a world answering the program's
-- declarations.
------------------------------------------------------------------------
-- 2. ★★ THE STATEMENTS: the compiler's `--vcode` file of a module (master's
-- gates, then `coreAfterᵛ`), every allocator mode and size/speed setting.
------------------------------------------------------------------------

VCodeTr : Arch → Interp → Set
VCodeTr arch ι =
  -- (plan 0.111 S2.3, D769: at every implementation's callees `cs`; S2 threads them, unread)
  ∀ (cs : CalleesOf arch) (doOpt all : Bool) (a : Alloc) (inl : Bool) (m : Resolved) (F : FileOf arch)
  → coreAfterᵛ arch a inl all m (checkModule Heap doOpt arch m) ≡ inj₂ F
  → ∀ (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) → moduleToIR m ≡ just ir → moduleSig m ≡ Interp.sig ι
  → run-file arch ι cs F ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (arch-numerics arch) ι

VCodeWf : Arch → Interp → Set
VCodeWf arch ι =
  ∀ (doOpt all : Bool) (a : Alloc) (inl : Bool) (m : Resolved) (F : FileOf arch)
  → coreAfterᵛ arch a inl all m (checkModule Heap doOpt arch m) ≡ inj₂ F
  → moduleSig m ≡ Interp.sig ι → AsmWF-of arch F

------------------------------------------------------------------------
-- 3. WHAT THE `--vcode` DRIVER WRITES
------------------------------------------------------------------------

-- the compiler's file comes after master's gates passed
gatedᵛ : ∀ (arch : Arch) (doOpt all : Bool) (a : Alloc) (inl : Bool) (m : Resolved) {F}
       → coreAfterᵛ arch a inl all m (checkModule Heap doOpt arch m) ≡ inj₂ F
       → Σ (List CompiledFun) λ c → checkModule Heap doOpt arch m ≡ inj₂ c
gatedᵛ arch doOpt all a inl m {F} e = go (checkModule Heap doOpt arch m) refl
  where
    go : ∀ X → checkModule Heap doOpt arch m ≡ X → Σ (List CompiledFun) λ c → checkModule Heap doOpt arch m ≡ inj₂ c
    go (inj₁ e′) x = case trans (sym e) (cong (coreAfterᵛ arch a inl all m) x) of λ ()
    go (inj₂ c)  x = c , x

-- ★ a library's file is the empty one (D467)
libᵛ : ∀ (arch : Arch) (a : Alloc) (inl all : Bool) (m : Resolved) → moduleToIR m ≡ nothing → ∀ c
     → coreAfterᵛ arch a inl all m (inj₂ c) ≡ inj₂ (toFileOf arch (Backend.empty (backend arch)))
libᵛ arch a inl all m mi c = subst (λ r → coreAtᵛ arch a inl all m r ≡ inj₂ (toFileOf arch (Backend.empty (backend arch)))) (sym mi) refl

-- ★ a program's file: the register lowering's of its inlined sources, at their main
module ProgV (arch : Arch) (a : Alloc) (inl all : Bool) (m : Resolved) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
             (mi : moduleToIR m ≡ just ir) where
  module EPm = Once.LinCore.Bridge.Program.Linked.ExprProgram
                 (Once.LinCore.Bridge.Program.Linked.expr-program (arch-numerics arch) m ir mi (table-names-distinct m))

  newF : FileOf arch
  newF = toFileOf arch (fileOfᵛ (backend arch) a inl (arch-numerics arch) (arch-gp arch) (inlineDefs all EPm.srcs) EPm.mpm)

  prog : ∀ c → coreAfterᵛ arch a inl all m (inj₂ c) ≡ inj₂ newF
  prog c =
    subst (λ r → coreAtᵛ arch a inl all m r ≡ inj₂ newF) (sym mi)
      (subst (λ r → srcsAtᵛ arch a inl all r ≡ inj₂ newF) (sym EPm.src-eq)
        (subst (λ r → mainAtᵛ arch a inl (inlineDefs all EPm.srcs) r ≡ inj₂ newF) (sym EPm.main-eq) refl))

  -- ★ the compiler's `--vcode` file of a program is it
  core-is : ∀ doOpt F → coreAfterᵛ arch a inl all m (checkModule Heap doOpt arch m) ≡ inj₂ F → F ≡ newF
  core-is doOpt F e =
    let (c , x) = gatedᵛ arch doOpt all a inl m e
    in inj₂-injective (trans (sym e) (trans (cong (coreAfterᵛ arch a inl all m) x) (prog c)))

------------------------------------------------------------------------
-- 4. AT A SIMULATION: the arch's theorem at the inlined sources' bridge,
-- then the pass's meaning. (Every statement spelled out, no local
-- abbreviation and no module copy of the program, so that two images are
-- only ever compared in one spelling, D700.)
------------------------------------------------------------------------

module AtSim {B : Backend} (A : ArchSim entry-owner B) (k : ℕ) (a : Alloc) (inl all : Bool) where

  -- the arch's file at a bridge and an order of sources (the bridge's main), and its assembler's check
  FileAt : ∀ {tbl ir} → BridgedAt A tbl ir → List CompiledSrc → Set
  FileAt {tbl} {ir} bf tl =
    ArchSim.run-file A (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) B a inl tl (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                          (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))
                          (image-externs (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))))
    ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))

  WfAt : ∀ {tbl ir} → BridgedAt A tbl ir → List CompiledSrc → Set
  WfAt bf tl =
    Backend.AsmWF B (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics (ArchSim.FS A)) B a inl tl (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
                       (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))
                       (image-externs (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))))

  -- (moved along an equal order, its ends given: never inferred by comparing two images, D700)
  moveAt : ∀ {tbl ir} (bf : BridgedAt A tbl ir) {u v : List CompiledSrc} → u ≡ v → FileAt bf u → FileAt bf v
  moveAt bf refl p = p

  moveWfAt : ∀ {tbl ir} (bf : BridgedAt A tbl ir) {u v : List CompiledSrc} → u ≡ v → WfAt bf u → WfAt bf v
  moveWfAt bf refl p = p

  -- ★ the arch's theorem at a bridge is about the driver's file of the sources the bridge orders
  -- (over variables: the bridge and the sources)
  via : ∀ {tbl ir} (bf : BridgedAt A tbl ir) (srcs : List CompiledSrc)
      → Once.LinCore.Bridge.Program.Build.Bridged.tl bf ≡ Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics (ArchSim.FS A)) (inlineDefs all srcs) []
      → FileTrᵛ A tbl ir bf k
      → ArchSim.run-file A (fileOfᵛ B a inl (fs-numerics (ArchSim.FS A)) k (inlineDefs all srcs) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))
        ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))
  via bf srcs e t =
    moveAt bf {u = Once.LinCore.Bridge.Program.Build.Bridged.tl bf} {v = Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics (ArchSim.FS A)) (inlineDefs all srcs) []} e
      (t a inl (image-externs (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))))

  -- …and so is its assembler's check
  viaW : ∀ {tbl ir} (bf : BridgedAt A tbl ir) (srcs : List CompiledSrc)
       → Once.LinCore.Bridge.Program.Build.Bridged.tl bf ≡ Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics (ArchSim.FS A)) (inlineDefs all srcs) []
       → FileWfᵛ A tbl ir bf k
       → Backend.AsmWF B (fileOfᵛ B a inl (fs-numerics (ArchSim.FS A)) k (inlineDefs all srcs) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf))
  viaW bf srcs e w =
    moveWfAt bf {u = Once.LinCore.Bridge.Program.Build.Bridged.tl bf} {v = Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics (ArchSim.FS A)) (inlineDefs all srcs) []} e (w a inl)

  -- the driver's file of sources at a main, against master's meaning of a program
  FileTrS : Resolved → Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit → List CompiledSrc → (T : Type) → T <: EffUU → Set
  FileTrS m ir s T pm = ArchSim.run-file A (fileOfᵛ B a inl (fs-numerics (ArchSim.FS A)) k (inlineDefs all s) pm)
                        ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))

  FileWfS : List CompiledSrc → (T : Type) → T <: EffUU → Set
  FileWfS s T pm = Backend.AsmWF B (fileOfᵛ B a inl (fs-numerics (ArchSim.FS A)) k (inlineDefs all s) pm)

  moveT : ∀ {m ir s s′} → s ≡ s′ → ∀ {T T′} {pm : T <: EffUU} {pm′ : T′ <: EffUU} → _≡_ {A = Σ Type (λ U → U <: EffUU)} (T , pm) (T′ , pm′)
        → FileTrS m ir s T pm → FileTrS m ir s′ T′ pm′
  moveT refl refl t = t

  moveW : ∀ {s s′} → s ≡ s′ → ∀ {T T′} {pm : T <: EffUU} {pm′ : T′ <: EffUU} → _≡_ {A = Σ Type (λ U → U <: EffUU)} (T , pm) (T′ , pm′)
        → FileWfS s T pm → FileWfS s′ T′ pm′
  moveW refl refl t = t

  -- ★ A COMPILED PROGRAM at the simulation: the front end's (`Bridge.Program.Linked`), its inlined sources' bridge
  -- (`Inline.Bridged`, at the compiler's decider)
  module Program (m : Resolved) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) (mi : moduleToIR m ≡ just ir)
                 (ls : moduleSig m ≡ Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) where

    EP : Once.LinCore.Bridge.Program.Linked.ExprProgram (fs-numerics (ArchSim.FS A)) m ir
    EP = Once.LinCore.Bridge.Program.Linked.expr-program (fs-numerics (ArchSim.FS A)) m ir mi (table-names-distinct m)

    -- (only the declarations' fact depends on the signatures: moved alone, as `LinCore.Top.Program.bf`)
    bf : BridgedAt A (Once.LinCore.Bridge.Program.Build.tblOf (fs-numerics (ArchSim.FS A))
                       (Once.LinCore.Inline.Bridged.At.tlᵢ (fs-numerics (ArchSim.FS A)) EP (choose all (Once.LinCore.Bridge.Program.Linked.ExprProgram.srcs EP)))) ir
    bf = record
      { tl = Once.LinCore.Bridge.Program.Build.Bridged.tl IB ; gb = Once.LinCore.Bridge.Program.Build.Bridged.gb IB ; mty = Once.LinCore.Bridge.Program.Build.Bridged.mty IB
      ; mpm = Once.LinCore.Bridge.Program.Build.Bridged.mpm IB ; mg = Once.LinCore.Bridge.Program.Build.Bridged.mg IB ; tbl-eq = Once.LinCore.Bridge.Program.Build.Bridged.tbl-eq IB
      ; mir = Once.LinCore.Bridge.Program.Build.Bridged.mir IB
      ; sd = subst (λ σ → Once.LinCore.Bridge.Program.Build.SrcsDecl (fs-numerics (ArchSim.FS A)) σ (Once.LinCore.Bridge.Program.Build.Bridged.tl IB)) ls (Once.LinCore.Bridge.Program.Build.Bridged.sd IB) }
      where IB = Once.LinCore.Inline.Bridged.At.bridged (fs-numerics (ArchSim.FS A)) EP (choose all (Once.LinCore.Bridge.Program.Linked.ExprProgram.srcs EP))

    private
      -- ★ the arch's theorem at the inlined sources' bridge, then the pass's meaning
      at-inlined : FileTrᵛ A _ ir bf k
                 → FileTrS m ir (Once.LinCore.Bridge.Program.Linked.ExprProgram.srcs EP) (Once.LinCore.Bridge.Program.Build.Bridged.mty bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)
      at-inlined t =
        ⊑≈-trans trans (via bf (Once.LinCore.Bridge.Program.Linked.ExprProgram.srcs EP) refl t)
                 (inline-meaning (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A)) EP (choose all (Once.LinCore.Bridge.Program.Linked.ExprProgram.srcs EP)) ls)

      -- the sources and main the driver reads are the program's
      src≡ : ∀ {srcs} → srcModule Heap false m ≡ inj₂ srcs → Once.LinCore.Bridge.Program.Linked.ExprProgram.srcs EP ≡ srcs
      src≡ se = inj₂-injective (trans (sym (Once.LinCore.Bridge.Program.Linked.ExprProgram.src-eq EP)) se)

      main≡ : ∀ {srcs} → srcModule Heap false m ≡ inj₂ srcs → ∀ {T} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
            → _≡_ {A = Σ Type (λ U → U <: EffUU)} (Once.LinCore.Bridge.Program.Build.Bridged.mty bf , Once.LinCore.Bridge.Program.Build.Bridged.mpm bf) (T , pm)
      main≡ se pm mo = just-injective (trans (sym (Once.LinCore.Bridge.Program.Linked.ExprProgram.main-eq EP)) (trans (cong mainOf (src≡ se)) mo))

    -- ★★ the file the driver writes of the module's sources runs with master's meaning of the program…
    file★ : FileTrᵛ A _ ir bf k
          → ∀ srcs → srcModule Heap false m ≡ inj₂ srcs → ∀ {T} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
          → FileTrS m ir srcs T pm
    file★ t srcs se pm mo = moveT {m} {ir} (src≡ se) (main≡ se pm mo) (at-inlined t)

    -- ★★ …and is what the assembler demands
    wf★ : FileWfᵛ A _ ir bf k
        → ∀ srcs → srcModule Heap false m ≡ inj₂ srcs → ∀ {T} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
        → FileWfS srcs T pm
    wf★ w srcs se pm mo = moveW (src≡ se) (main≡ se pm mo) (viaW bf (Once.LinCore.Bridge.Program.Linked.ExprProgram.srcs EP) refl w)

------------------------------------------------------------------------
-- 5. ★★ THE `--vcode` FILE ON ANY ARCH, over its simulation and theorem (`VCodeCorrect.Glue`)
------------------------------------------------------------------------

module _ {arch : Arch} {ι : Interp}
         -- the arch's simulation at a table, its numerics, world, run of a file and assembler's check the arch's
         (A   : List IRFun → ArchSim entry-owner (backend arch))
         (num : ∀ tbl → fs-numerics (ArchSim.FS (A tbl)) ≡ arch-numerics arch)
         (int : ∀ tbl → FrameSemantics.fs-interp (ArchSim.FS (A tbl)) ≡ ι)
         (run : ∀ tbl F (cs : CalleesOf arch) → ArchSim.run-file (A tbl) F ≡ run-file arch ι cs (toFileOf arch F))
         (wf  : ∀ F → Backend.AsmWF (backend arch) F → AsmWF-of arch (toFileOf arch F))
         -- …and its first cata's theorem (`VCodeCorrect.<arch>.File.At`)
         (tr  : ∀ tbl₀ → ArchTr arch (A tbl₀))
         (fwf : ∀ tbl₀ → ArchWf arch (A tbl₀)) where

  vcode-tr : VCodeTr arch ι
  vcode-tr cs doOpt all a inl m F e ir mi ls =
    subst (λ H → run-file arch ι cs H ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (arch-numerics arch) ι)
          (sym (ProgV.core-is arch a inl all m ir mi doOpt F e))
      (subst (λ R → R ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (arch-numerics arch) ι) (run (moduleTable m) _ cs)
        (subst₂ (λ fmt ι′ → ArchSim.run-file (A (moduleTable m))
                               (fileOfᵛ (backend arch) a inl fmt (arch-gp arch) (inlineDefs all (ProgV.EPm.srcs arch a inl all m ir mi)) (ProgV.EPm.mpm arch a inl all m ir mi))
                             ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ fmt ι′)
                (num (moduleTable m)) (int (moduleTable m))
                (AtSim.Program.file★ (A (moduleTable m)) (arch-gp arch) a inl all m ir mi ls′
                   (tr (moduleTable m) _ ir (AtSim.Program.bf (A (moduleTable m)) (arch-gp arch) a inl all m ir mi ls′))
                   (ProgV.EPm.srcs arch a inl all m ir mi) (ProgV.EPm.src-eq arch a inl all m ir mi)
                   (ProgV.EPm.mpm arch a inl all m ir mi) (ProgV.EPm.main-eq arch a inl all m ir mi))))
    where
      ls′ : moduleSig m ≡ Interp.sig (FrameSemantics.fs-interp (ArchSim.FS (A (moduleTable m))))
      ls′ = trans ls (cong Interp.sig (sym (int (moduleTable m))))

  vcode-wf : VCodeWf arch ι
  vcode-wf doOpt all a inl m F e ls = by (moduleToIR m) refl
    where
      ls′ : moduleSig m ≡ Interp.sig (FrameSemantics.fs-interp (ArchSim.FS (A (moduleTable m))))
      ls′ = trans ls (cong Interp.sig (sym (int (moduleTable m))))
      by : ∀ mir → moduleToIR m ≡ mir → AsmWF-of arch F
      by nothing mi =
        let (c , x) = gatedᵛ arch doOpt all a inl m e
        in subst (AsmWF-of arch) (inj₂-injective (trans (sym (trans (cong (coreAfterᵛ arch a inl all m) x) (libᵛ arch a inl all m mi c))) e))
                 (wf _ (ArchSim.empty-wf (A (moduleTable m))))
      by (just ir) mi =
        subst (AsmWF-of arch) (sym (ProgV.core-is arch a inl all m ir mi doOpt F e))
          (wf _ (subst (λ fmt → Backend.AsmWF (backend arch)
                                  (fileOfᵛ (backend arch) a inl fmt (arch-gp arch) (inlineDefs all (ProgV.EPm.srcs arch a inl all m ir mi)) (ProgV.EPm.mpm arch a inl all m ir mi)))
                       (num (moduleTable m))
                       (AtSim.Program.wf★ (A (moduleTable m)) (arch-gp arch) a inl all m ir mi ls′
                          (fwf (moduleTable m) _ ir (AtSim.Program.bf (A (moduleTable m)) (arch-gp arch) a inl all m ir mi ls′))
                          (ProgV.EPm.srcs arch a inl all m ir mi) (ProgV.EPm.src-eq arch a inl all m ir mi)
                          (ProgV.EPm.mpm arch a inl all m ir mi) (ProgV.EPm.main-eq arch a inl all m ir mi))))
