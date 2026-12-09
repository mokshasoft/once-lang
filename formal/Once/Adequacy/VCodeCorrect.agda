-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.VCodeCorrect — plan 0.159 (D753): ★★ THE `--vcode` FILE
-- OF A SOURCE MODULE, ON ANY ARCH, stated as the slot path's
-- `Adequacy.Compile.ArchCorrect.file-tr`/`file-wf` are.
--
-- The compiler's `--vcode` file (`LinCore.Emit.coreAfterᵛ`, after master's
-- gates `Compile.checkModule`) of a program is the register lowering's file
-- of its INLINED sources (`InlineDefs.inlineDefs all`, every size/speed
-- setting: the pass at the decider `choose all`, by definition) at their
-- main (`ProgV.core-is`); a library's is the empty file. So:
--   * the bridge's facts hold at the inlined sources
--     (`LinCore.Inline.Bridged.At.bridged`, for every decider);
--   * the arch's first-cata theorem (`Target/<arch>/VTop.At.file-tr`,
--     over `VCodeCorrect.Glue.ArchTr`) gives the file's run refines the
--     INLINED table's meaning;
--   * the pass's meaning obligation (`InlineMeaning`, for every decider)
--     brings it to master's meaning of the program, `moduleTable m`.
--
-- Two NAMED PREMISES of `vcode-tr`, each the open half of a D753 item:
--   * `InlineMeaning m ir`: inlining keeps the table's meaning, at every
--     decider (D753 (A): the pass's soundness; `Inline.Pass`/`Inline.Bridged`
--     prove its syntactic half, not this one);
--   * `ExtNames (moduleSig m)`: the program's declared signatures are lexer
--     names (D752). D753 (B) asked for it over canonical names, discharged
--     from the parser; the parser guarantees no capitalised module path
--     (`import arith.block` with a primitive `d0` renders
--     `arith.block.d0`, a block symbol), so it stays a premise on `m`.
-- It sits at the apex, beside `Certified` (plan 0.154 D2: the back end does
-- not reach the front end). It is over ANY arch's simulation and theorem
-- (`VCodeCorrect.Glue`), so its cone is the front end's and the image's
-- (391 modules, 81 MB), not an arch's. OPEN: its application at each arch
-- (`Target/<arch>/VTop.At`). That needs the arch's VTop cone (623 modules,
-- 280 MB, already at the heap's edge alone) together with this one's front
-- end (+38 MB): 318 MB, over what fits; the per-arch cones must be slimmed
-- first (plan 0.159 T4b).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.Adequacy.VCodeCorrect where

open import Data.Bool using (Bool; false)
open import Data.List using (List; [])
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Sum.Properties using (inj₂-injective)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Type using (Type)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Sub using (_<:_)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_; _≈ᵗ⟨_⟩_)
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
open import Once.Adequacy.ImageUnique using (table-names-distinct)
open import Once.LinCore.Emit using (coreAfterᵛ; coreAtᵛ; srcsAtᵛ; mainAtᵛ; fileOfᵛ; toFileOf)
open import Once.LinCore.ExtNames using (ExtNames)
open import Once.LinCore.InlineDefs using (Decider; inlineDefs; choose)
import Once.IR
import Once.IRTy
import Once.LinCore.ExprBuild
import Once.LinCore.ExprImage
import Once.LinCore.ExprLinked
import Once.LinCore.Inline.Bridged
open import Once.Adequacy.VCodeCorrect.Glue using (BridgedAt; FileTrᵛ; FileWfᵛ; ArchTr; ArchWf)
open import Once.CCC.Codegen.ImageExterns using (image-externs)

------------------------------------------------------------------------
-- 1. THE PASS'S MEANING OBLIGATION (D753 (A)), named: at a compiled
-- program's sources, for every decider, the inlined sources' table means
-- what master's table of the program means (`ExprProgram.tbl-eq`: master's
-- table is the sources').
------------------------------------------------------------------------

InlineMeaning : Resolved → Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit → Set
InlineMeaning m ir =
  ∀ (fmt : TargetNum) (ι : Interp) (EP : Once.LinCore.ExprLinked.ExprProgram fmt m ir) (d : Decider)
  → ⟦ just (irProgram (Once.LinCore.ExprBuild.tblOf fmt (Once.LinCore.Inline.Bridged.At.tlᵢ fmt EP d)) ir) ⟧IRᵗ fmt ι
    ≈ᵗ⟨ _≡_ ⟩
    ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ fmt ι

------------------------------------------------------------------------
-- 2. ★★ THE STATEMENTS: the compiler's `--vcode` file of a module (master's
-- gates, then `coreAfterᵛ`), every allocator mode and size/speed setting.
------------------------------------------------------------------------

VCodeTr : Arch → Interp → Set
VCodeTr arch ι =
  ∀ (doOpt all : Bool) (a : Alloc) (inl : Bool) (m : Resolved) (F : FileOf arch)
  → coreAfterᵛ arch a inl all m (checkModule Heap doOpt arch m) ≡ inj₂ F
  → ∀ (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) → moduleToIR m ≡ just ir → moduleSig m ≡ Interp.sig ι
  → ExtNames (moduleSig m) → InlineMeaning m ir
  → run-file arch ι F ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (arch-numerics arch) ι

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
  module EPm = Once.LinCore.ExprLinked.ExprProgram
                 (Once.LinCore.ExprLinked.expr-program (arch-numerics arch) m ir mi (table-names-distinct m))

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
    ArchSim.run-file A (Once.LinCore.ExprImage.fileAtᵛ (fs-numerics (ArchSim.FS A)) B a inl tl (Once.LinCore.ExprBuild.Bridged.mpm bf)
                          (Once.LinCore.ExprImage.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl (Once.LinCore.ExprBuild.Bridged.mpm bf))
                          (image-externs (Once.LinCore.ExprImage.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl (Once.LinCore.ExprBuild.Bridged.mpm bf))))
    ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))

  WfAt : ∀ {tbl ir} → BridgedAt A tbl ir → List CompiledSrc → Set
  WfAt bf tl =
    Backend.AsmWF B (Once.LinCore.ExprImage.fileAtᵛ (fs-numerics (ArchSim.FS A)) B a inl tl (Once.LinCore.ExprBuild.Bridged.mpm bf)
                       (Once.LinCore.ExprImage.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl (Once.LinCore.ExprBuild.Bridged.mpm bf))
                       (image-externs (Once.LinCore.ExprImage.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k tl (Once.LinCore.ExprBuild.Bridged.mpm bf))))

  -- (moved along an equal order, its ends given: never inferred by comparing two images, D700)
  moveAt : ∀ {tbl ir} (bf : BridgedAt A tbl ir) {u v : List CompiledSrc} → u ≡ v → FileAt bf u → FileAt bf v
  moveAt bf refl p = p

  moveWfAt : ∀ {tbl ir} (bf : BridgedAt A tbl ir) {u v : List CompiledSrc} → u ≡ v → WfAt bf u → WfAt bf v
  moveWfAt bf refl p = p

  -- ★ the arch's theorem at a bridge is about the driver's file of the sources the bridge orders
  -- (over variables: the bridge and the sources)
  via : ∀ {tbl ir} (bf : BridgedAt A tbl ir) (srcs : List CompiledSrc)
      → Once.LinCore.ExprBuild.Bridged.tl bf ≡ Once.LinCore.ExprBuild.srcOrder (fs-numerics (ArchSim.FS A)) (inlineDefs all srcs) []
      → FileTrᵛ A tbl ir bf k → ExtNames (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A)))
      → ArchSim.run-file A (fileOfᵛ B a inl (fs-numerics (ArchSim.FS A)) k (inlineDefs all srcs) (Once.LinCore.ExprBuild.Bridged.mpm bf))
        ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram tbl ir) ⟧IRᵗ (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A))
  via bf srcs e t en =
    moveAt bf {u = Once.LinCore.ExprBuild.Bridged.tl bf} {v = Once.LinCore.ExprBuild.srcOrder (fs-numerics (ArchSim.FS A)) (inlineDefs all srcs) []} e
      (t a inl (image-externs (Once.LinCore.ExprImage.imageAtV (fs-numerics (ArchSim.FS A)) (Backend.reg-ops B) k (Once.LinCore.ExprBuild.Bridged.tl bf) (Once.LinCore.ExprBuild.Bridged.mpm bf))) en)

  -- …and so is its assembler's check
  viaW : ∀ {tbl ir} (bf : BridgedAt A tbl ir) (srcs : List CompiledSrc)
       → Once.LinCore.ExprBuild.Bridged.tl bf ≡ Once.LinCore.ExprBuild.srcOrder (fs-numerics (ArchSim.FS A)) (inlineDefs all srcs) []
       → FileWfᵛ A tbl ir bf k
       → Backend.AsmWF B (fileOfᵛ B a inl (fs-numerics (ArchSim.FS A)) k (inlineDefs all srcs) (Once.LinCore.ExprBuild.Bridged.mpm bf))
  viaW bf srcs e w =
    moveWfAt bf {u = Once.LinCore.ExprBuild.Bridged.tl bf} {v = Once.LinCore.ExprBuild.srcOrder (fs-numerics (ArchSim.FS A)) (inlineDefs all srcs) []} e (w a inl)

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

  -- ★ A COMPILED PROGRAM at the simulation: the front end's (`ExprLinked`), its inlined sources' bridge
  -- (`Inline.Bridged`, at the compiler's decider)
  module Program (m : Resolved) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) (mi : moduleToIR m ≡ just ir)
                 (ls : moduleSig m ≡ Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) where

    EP : Once.LinCore.ExprLinked.ExprProgram (fs-numerics (ArchSim.FS A)) m ir
    EP = Once.LinCore.ExprLinked.expr-program (fs-numerics (ArchSim.FS A)) m ir mi (table-names-distinct m)

    -- (only the declarations' fact depends on the signatures: moved alone, as `LinCore.Top.Program.bf`)
    bf : BridgedAt A (Once.LinCore.ExprBuild.tblOf (fs-numerics (ArchSim.FS A))
                       (Once.LinCore.Inline.Bridged.At.tlᵢ (fs-numerics (ArchSim.FS A)) EP (choose all (Once.LinCore.ExprLinked.ExprProgram.srcs EP)))) ir
    bf = record
      { tl = Once.LinCore.ExprBuild.Bridged.tl IB ; gb = Once.LinCore.ExprBuild.Bridged.gb IB ; mty = Once.LinCore.ExprBuild.Bridged.mty IB
      ; mpm = Once.LinCore.ExprBuild.Bridged.mpm IB ; mg = Once.LinCore.ExprBuild.Bridged.mg IB ; tbl-eq = Once.LinCore.ExprBuild.Bridged.tbl-eq IB
      ; mir = Once.LinCore.ExprBuild.Bridged.mir IB
      ; sd = subst (λ σ → Once.LinCore.ExprBuild.SrcsDecl (fs-numerics (ArchSim.FS A)) σ (Once.LinCore.ExprBuild.Bridged.tl IB)) ls (Once.LinCore.ExprBuild.Bridged.sd IB) }
      where IB = Once.LinCore.Inline.Bridged.At.bridged (fs-numerics (ArchSim.FS A)) EP (choose all (Once.LinCore.ExprLinked.ExprProgram.srcs EP))

    private
      -- ★ the arch's theorem at the inlined sources' bridge, then the pass's meaning
      at-inlined : FileTrᵛ A _ ir bf k → ExtNames (moduleSig m) → InlineMeaning m ir
                 → FileTrS m ir (Once.LinCore.ExprLinked.ExprProgram.srcs EP) (Once.LinCore.ExprBuild.Bridged.mty bf) (Once.LinCore.ExprBuild.Bridged.mpm bf)
      at-inlined t en im =
        ⊑≈-trans trans (via bf (Once.LinCore.ExprLinked.ExprProgram.srcs EP) refl t (subst ExtNames ls en))
                 (im (fs-numerics (ArchSim.FS A)) (FrameSemantics.fs-interp (ArchSim.FS A)) EP (choose all (Once.LinCore.ExprLinked.ExprProgram.srcs EP)))

      -- the sources and main the driver reads are the program's
      src≡ : ∀ {srcs} → srcModule Heap false m ≡ inj₂ srcs → Once.LinCore.ExprLinked.ExprProgram.srcs EP ≡ srcs
      src≡ se = inj₂-injective (trans (sym (Once.LinCore.ExprLinked.ExprProgram.src-eq EP)) se)

      main≡ : ∀ {srcs} → srcModule Heap false m ≡ inj₂ srcs → ∀ {T} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
            → _≡_ {A = Σ Type (λ U → U <: EffUU)} (Once.LinCore.ExprBuild.Bridged.mty bf , Once.LinCore.ExprBuild.Bridged.mpm bf) (T , pm)
      main≡ se pm mo = just-injective (trans (sym (Once.LinCore.ExprLinked.ExprProgram.main-eq EP)) (trans (cong mainOf (src≡ se)) mo))

    -- ★★ the file the driver writes of the module's sources runs with master's meaning of the program…
    file★ : FileTrᵛ A _ ir bf k → ExtNames (moduleSig m) → InlineMeaning m ir
          → ∀ srcs → srcModule Heap false m ≡ inj₂ srcs → ∀ {T} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
          → FileTrS m ir srcs T pm
    file★ t en im srcs se pm mo = moveT {m} {ir} (src≡ se) (main≡ se pm mo) (at-inlined t en im)

    -- ★★ …and is what the assembler demands
    wf★ : FileWfᵛ A _ ir bf k
        → ∀ srcs → srcModule Heap false m ≡ inj₂ srcs → ∀ {T} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
        → FileWfS srcs T pm
    wf★ w srcs se pm mo = moveW (src≡ se) (main≡ se pm mo) (viaW bf (Once.LinCore.ExprLinked.ExprProgram.srcs EP) refl w)

------------------------------------------------------------------------
-- 5. ★★ THE `--vcode` FILE ON ANY ARCH, over its simulation and theorem (`VCodeCorrect.Glue`)
------------------------------------------------------------------------

module _ {arch : Arch} {ι : Interp}
         -- the arch's simulation at a table, its numerics, world, run of a file and assembler's check the arch's
         (A   : List IRFun → ArchSim entry-owner (backend arch))
         (num : ∀ tbl → fs-numerics (ArchSim.FS (A tbl)) ≡ arch-numerics arch)
         (int : ∀ tbl → FrameSemantics.fs-interp (ArchSim.FS (A tbl)) ≡ ι)
         (run : ∀ tbl F → ArchSim.run-file (A tbl) F ≡ run-file arch ι (toFileOf arch F))
         (wf  : ∀ F → Backend.AsmWF (backend arch) F → AsmWF-of arch (toFileOf arch F))
         -- …and its first cata's theorem (`Target/<arch>/VTop.At`)
         (tr  : ∀ tbl₀ → ArchTr arch (A tbl₀))
         (fwf : ∀ tbl₀ → ArchWf arch (A tbl₀)) where

  vcode-tr : VCodeTr arch ι
  vcode-tr doOpt all a inl m F e ir mi ls en im =
    subst (λ H → run-file arch ι H ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (arch-numerics arch) ι)
          (sym (ProgV.core-is arch a inl all m ir mi doOpt F e))
      (subst (λ R → R ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ (arch-numerics arch) ι) (run (moduleTable m) _)
        (subst₂ (λ fmt ι′ → ArchSim.run-file (A (moduleTable m))
                               (fileOfᵛ (backend arch) a inl fmt (arch-gp arch) (inlineDefs all (ProgV.EPm.srcs arch a inl all m ir mi)) (ProgV.EPm.mpm arch a inl all m ir mi))
                             ⊑ᵗ⟨ _≡_ ⟩ ⟦ just (irProgram (moduleTable m) ir) ⟧IRᵗ fmt ι′)
                (num (moduleTable m)) (int (moduleTable m))
                (AtSim.Program.file★ (A (moduleTable m)) (arch-gp arch) a inl all m ir mi ls′
                   (tr (moduleTable m) _ ir (AtSim.Program.bf (A (moduleTable m)) (arch-gp arch) a inl all m ir mi ls′)) en im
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
