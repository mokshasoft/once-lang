-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Compile.Driver (was `Emit`, T4b) — plan 0.146 B1.7 step 2d (D460–D463): THE COMPILER'S
-- NEW IMAGE, from the definitions' sources.
--
-- The image the apex proves (`LinCore.Apex.Arch.Image.NewImage`): the bridge's program
-- (`Bridge.Program.Build`: the sources' table, `main`'s call at its grade), lowered
-- (`Lower.Program′.image`, the literal loader), with its room checks; its
-- arith blocks its ops' (`Image.ArithBlocks`, D464), its externs read off it (D466);
-- written by the arch's backend (`Target.Backends.backend`, D465: nothing
-- here names an arch). Master's gates run first (type
-- errors, literal ranges, `main`'s type: `Compile.checkModule`); a library (no
-- `main`) is the empty file (D467).
------------------------------------------------------------------------

module Once.LinCore.Compile.Driver where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_; _×_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Data.String using (String)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (yes; no)

open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Spec.Name using (bare)
open import Once.CanonicalName using (_≟ᶜ_)
open import Once.Type.SubDecide using (_<:?_)
open import Once.Type using (fits-int; fits-float)
open import Once.Target.Arch using (Arch; arch-numerics; arch-gp)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Once.Target.Backends using (backend)
open import Once.IR using (Heap)
open import Once.Parser.Module.Core using (Resolved)
open import Once.Denotation.Program using (IRProgram; irProgram)
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; instr-load-const; RegOps)
open import Once.LinCore.Core.FlatTypes using (Base; int; float; Lit)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
open import Once.Compile
  using (printResult; checkModule; moduleToIR; CompiledFun)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Emit using (FileOf; printFile)
open import Once.IR using (IR)
open import Once.IRTy using (⌊_⌋)
open import Once.Target.Arch using (x86-64; x86-32; riscv64)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.CompileSrc using (srcModule; mainOf)
open import Once.Compile.Source using (CompiledSrc; module CompiledSrc)
open CompiledSrc using (csName; csType)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
open import Once.Spec.Name using (CanonicalName)
open import Once.Target.ABI.Window using (rooms-of)
import Once.LinCore.Lower
import Once.LinCore.Image.ArithBlocks
import Once.LinCore.Image.Universe
open import Once.Arith.Machine.IR using (ArithBlock)
open import Once.CCC.Codegen.AllocExpandClasses using (Alloc)
open import Once.LinCore.Inline.Defs using (inlineDefs)
import Once.LinCore.Core.Show
import Once.LinCore.CoreOpt.Pipeline

-- ★ the new image's file, by a backend at its numerics (`Compile.ImageAndFile.fileAt`: the image the
-- proof is about, over the sources in the table's order; its externs, the image's: D466)
-- (`inl`: the allocator inlined, `--inline-alloc`; otherwise a call, D482)
-- (`k`: the arch's general-purpose registers, D534)
fileOf : (rooms : CanonicalName → ℕ) (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) (k : ℕ) → List CompiledSrc → ∀ {T : Type} → T <: EffUU → Backend.File B
fileOf rooms B a inl fmt k srcs pm =
  Once.LinCore.Compile.ImageAndFile.fileAt fmt rooms B a inl k (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm
    (image-externs (Once.LinCore.Compile.ImageAndFile.imageAt fmt k (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm))

-- the backend's file is the arch's (`Compile.FileOf`, what the CPU model decodes)
toFileOf : (arch : Arch) → Backend.File (backend arch) → FileOf arch
toFileOf x86-64  F = F
toFileOf x86-32  F = F
toFileOf riscv64 F = F

-- ★ a program's file: the new image of its sources, at their main
mainAt : (arch : Arch) → (CanonicalName → ℕ) → Alloc → Bool → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ FileOf arch
mainAt arch needs a inl srcs (just (T , pm)) = inj₂ (toFileOf arch (fileOf (rooms-of arch needs) (backend arch) a inl (arch-numerics arch) (arch-gp arch) srcs pm))
mainAt arch needs a inl srcs nothing         = inj₁ "internal error: the sources have no main the program has"

srcsAt : (arch : Arch) → (CanonicalName → ℕ) → Alloc → Bool → String ⊎ List CompiledSrc → String ⊎ FileOf arch
srcsAt arch needs a inl (inj₁ e)    = inj₁ e
srcsAt arch needs a inl (inj₂ srcs) = mainAt arch needs a inl srcs (mainOf srcs)

-- a library (no `main`) is the empty file (D467: nothing links a Once library; its gates ran)
coreAt : (arch : Arch) → (CanonicalName → ℕ) → Alloc → Bool → Resolved → Maybe (IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ Once.Spec.Type.Unit {0} ⌋) → String ⊎ FileOf arch
coreAt arch needs a inl mod nothing  = inj₂ (toFileOf arch (Backend.empty (backend arch)))
coreAt arch needs a inl mod (just _) = srcsAt arch needs a inl (srcModule Heap false mod)

coreAfter : (arch : Arch) → (CanonicalName → ℕ) → Alloc → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ FileOf arch
coreAfter arch needs a inl mod (inj₁ e) = inj₁ e
coreAfter arch needs a inl mod (inj₂ _) = coreAt arch needs a inl mod (moduleToIR mod)

-- ★★ THE COMPILER'S FILE (D466, D467): master's gates (type errors, literal ranges, `main`'s type:
-- `Compile.checkModule`), then a program's new image, a library's empty file. The optimizer does
-- not run on the new image (it takes the sources, D461): `doOpt` reaches only the gates.
coreFileOf : (arch : Arch) → (CanonicalName → ℕ) → Bool → Alloc → Bool → Resolved → String ⊎ FileOf arch
coreFileOf arch needs doOpt a inl mod = coreAfter arch needs a inl mod (checkModule Heap doOpt arch mod)

-- the assembly text the CLI writes
assemblyCore : Bool → Alloc → Bool → (arch : Arch) → (CanonicalName → ℕ) → Resolved → String ⊎ String
assemblyCore doOpt a inl arch needs mod = printResult arch (coreFileOf arch needs doOpt a inl mod)

-- ★ D489: `--unchecked` — the same pipeline (the gates, a program's image, a library's empty file), its
-- file without room checks (`Compile.ImageAndFile.fileAtᵘ`). OUTSIDE the proof: the certified chain above is not
-- this one, and no theorem is about its file.
fileOfᵘ : (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) (k : ℕ) → List CompiledSrc → ∀ {T : Type} → T <: EffUU → Backend.File B
fileOfᵘ B a inl fmt k srcs pm =
  Once.LinCore.Compile.ImageAndFile.fileAtᵘ fmt B a inl k (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm
    (image-externs (Once.LinCore.Compile.ImageAndFile.imageAt fmt k (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm))

mainAtᵘ : (arch : Arch) → Alloc → Bool → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ FileOf arch
mainAtᵘ arch a inl srcs (just (T , pm)) = inj₂ (toFileOf arch (fileOfᵘ (backend arch) a inl (arch-numerics arch) (arch-gp arch) srcs pm))
mainAtᵘ arch a inl srcs nothing         = inj₁ "internal error: the sources have no main the program has"

srcsAtᵘ : (arch : Arch) → Alloc → Bool → String ⊎ List CompiledSrc → String ⊎ FileOf arch
srcsAtᵘ arch a inl (inj₁ e)    = inj₁ e
srcsAtᵘ arch a inl (inj₂ srcs) = mainAtᵘ arch a inl srcs (mainOf srcs)

coreAtᵘ : (arch : Arch) → Alloc → Bool → Resolved → Maybe (IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ Once.Spec.Type.Unit {0} ⌋) → String ⊎ FileOf arch
coreAtᵘ arch a inl mod nothing  = inj₂ (toFileOf arch (Backend.empty (backend arch)))
coreAtᵘ arch a inl mod (just _) = srcsAtᵘ arch a inl (srcModule Heap false mod)

coreAfterᵘ : (arch : Arch) → Alloc → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ FileOf arch
coreAfterᵘ arch a inl mod (inj₁ e) = inj₁ e
coreAfterᵘ arch a inl mod (inj₂ _) = coreAtᵘ arch a inl mod (moduleToIR mod)

assemblyCoreᵘ : Bool → Alloc → Bool → Arch → Resolved → String ⊎ String
assemblyCoreᵘ doOpt a inl arch mod = printResult arch (coreAfterᵘ arch a inl mod (checkModule Heap doOpt arch mod))

-- ★ D524: `--vcode` — the same pipeline, the image through the register lowering
-- (`Compile.ImageAndFile.fileAtᵛ`: plumbing as renaming; D537: colours `< arch-gp` in registers).
-- Proved: `Adequacy.VCodeCorrect` (D754).
fileOfᵛ : (rooms : CanonicalName → ℕ) (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → Backend.File B
fileOfᵛ rooms B a inl fmt k srcs pm = fileOfᵛ₁ B a inl fmt k (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm
  where
    -- (the sources' order, then the image, each computed once: B8)
    fileOfᵛ₂ : (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace → Backend.File B
    fileOfᵛ₂ B a inl fmt tl pm im = Once.LinCore.Compile.ImageAndFile.fileAtᵛ fmt rooms B a inl tl pm im (image-externs im)

    fileOfᵛ₁ : (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → Backend.File B
    fileOfᵛ₁ B a inl fmt k tl pm = fileOfᵛ₂ B a inl fmt tl pm (Once.LinCore.Compile.ImageAndFile.imageAtV fmt (Backend.reg-ops B) k tl pm)

mainAtᵛ : (arch : Arch) → (CanonicalName → ℕ) → Alloc → Bool → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ FileOf arch
mainAtᵛ arch needs a inl srcs (just (T , pm)) = inj₂ (toFileOf arch (fileOfᵛ (rooms-of arch needs) (backend arch) a inl (arch-numerics arch) (arch-gp arch) srcs pm))
mainAtᵛ arch needs a inl srcs nothing         = inj₁ "internal error: the sources have no main the program has"

-- ★ D624: the definitions inlined first (`Inline.Defs`: single uses always; every one when `all`, D623's
-- speed choice), so the bridge sees their bodies. (plan 0.159 T3b S2, D768: one function, shared by
-- the file, `srcsAtᵛ`, and the report, `reportAtᵛ`)
vcodeSrcs : Bool → List CompiledSrc → List CompiledSrc
vcodeSrcs all srcs = inlineDefs all srcs

srcsAtᵛ : (arch : Arch) → (CanonicalName → ℕ) → Alloc → Bool → Bool → String ⊎ List CompiledSrc → String ⊎ FileOf arch
srcsAtᵛ arch needs a inl all (inj₁ e)    = inj₁ e
srcsAtᵛ arch needs a inl all (inj₂ srcs) = mainAtᵛ arch needs a inl (vcodeSrcs all srcs) (mainOf srcs)

-- ★ plan 0.159 T3b S2 (D768): `--report` — the `--vcode` image's decided fold blocks
-- (`Compile.ImageAndFile.reportAtV`: `Compile.Report` over the universe the image is lowered from),
-- over the sources and the table order the file is built from (`vcodeSrcs`, `srcOrder`)
reportMain : Arch → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ String
reportMain arch srcs (just (T , pm)) =
  inj₂ (Once.LinCore.Compile.ImageAndFile.reportAtV (arch-numerics arch) (Once.LinCore.Bridge.Program.Build.srcOrder (arch-numerics arch) srcs []) pm)
reportMain arch srcs nothing         = inj₁ "--report: the module has no main"

reportAtᵛ : Arch → Bool → String ⊎ List CompiledSrc → String ⊎ String
reportAtᵛ arch all (inj₁ e)    = inj₁ e
reportAtᵛ arch all (inj₂ srcs) = reportMain arch (vcodeSrcs all srcs) (mainOf srcs)

-- ★ the report and the file are of one program: both of `vcodeSrcs all srcs` at its `main`

reportAfter : Arch → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ String
reportAfter arch all mod (inj₁ e) = inj₁ e
reportAfter arch all mod (inj₂ _) = reportAtᵛ arch all (srcModule Heap false mod)

-- what the CLI writes to `OUTPUT.report` (`--vcode --report`; `all`: `--inline`)
reportᵛ : Bool → Bool → Arch → Resolved → String ⊎ String
reportᵛ all doOpt arch mod = reportAfter arch all mod (checkModule Heap doOpt arch mod)

coreAtᵛ : (arch : Arch) → (CanonicalName → ℕ) → Alloc → Bool → Bool → Resolved → Maybe (IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ Once.Spec.Type.Unit {0} ⌋) → String ⊎ FileOf arch
coreAtᵛ arch needs a inl all mod nothing  = inj₂ (toFileOf arch (Backend.empty (backend arch)))
coreAtᵛ arch needs a inl all mod (just _) = srcsAtᵛ arch needs a inl all (srcModule Heap false mod)

coreAfterᵛ : (arch : Arch) → (CanonicalName → ℕ) → Alloc → Bool → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ FileOf arch
coreAfterᵛ arch needs a inl all mod (inj₁ e) = inj₁ e
coreAfterᵛ arch needs a inl all mod (inj₂ _) = coreAtᵛ arch needs a inl all mod (moduleToIR mod)

-- ★ D489 on the register lowering (`--unchecked`, plan 0.159 T5): the same pipeline, its file without room checks
-- (`Compile.ImageAndFile.fileAtᵛᵘ`). OUTSIDE the proof: no theorem is about its file.
fileOfᵛᵘ : (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → Backend.File B
fileOfᵛᵘ B a inl fmt k srcs pm = fileOfᵛᵘ₁ (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs [])
  where
    fileOfᵛᵘ₂ : List CompiledSrc → AbstractTrace → Backend.File B
    fileOfᵛᵘ₂ tl im = Once.LinCore.Compile.ImageAndFile.fileAtᵛᵘ fmt B a inl tl pm im (image-externs im)

    fileOfᵛᵘ₁ : List CompiledSrc → Backend.File B
    fileOfᵛᵘ₁ tl = fileOfᵛᵘ₂ tl (Once.LinCore.Compile.ImageAndFile.imageAtV fmt (Backend.reg-ops B) k tl pm)

mainAtᵛᵘ : (arch : Arch) → Alloc → Bool → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ FileOf arch
mainAtᵛᵘ arch a inl srcs (just (T , pm)) = inj₂ (toFileOf arch (fileOfᵛᵘ (backend arch) a inl (arch-numerics arch) (arch-gp arch) srcs pm))
mainAtᵛᵘ arch a inl srcs nothing         = inj₁ "internal error: the sources have no main the program has"

srcsAtᵛᵘ : (arch : Arch) → Alloc → Bool → Bool → String ⊎ List CompiledSrc → String ⊎ FileOf arch
srcsAtᵛᵘ arch a inl all (inj₁ e)    = inj₁ e
srcsAtᵛᵘ arch a inl all (inj₂ srcs) = mainAtᵛᵘ arch a inl (vcodeSrcs all srcs) (mainOf srcs)

coreAtᵛᵘ : (arch : Arch) → Alloc → Bool → Bool → Resolved → Maybe (IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ Once.Spec.Type.Unit {0} ⌋) → String ⊎ FileOf arch
coreAtᵛᵘ arch a inl all mod nothing  = inj₂ (toFileOf arch (Backend.empty (backend arch)))
coreAtᵛᵘ arch a inl all mod (just _) = srcsAtᵛᵘ arch a inl all (srcModule Heap false mod)

coreAfterᵛᵘ : (arch : Arch) → Alloc → Bool → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ FileOf arch
coreAfterᵛᵘ arch a inl all mod (inj₁ e) = inj₁ e
coreAfterᵛᵘ arch a inl all mod (inj₂ _) = coreAtᵛᵘ arch a inl all mod (moduleToIR mod)

assemblyᵛᵘ : Bool → Alloc → Bool → Bool → Arch → Resolved → String ⊎ String
assemblyᵛᵘ doOpt a inl all arch mod = printResult arch (coreAfterᵛᵘ arch a inl all mod (checkModule Heap doOpt arch mod))

-- ★ plan 0.159 T1: the core of the `--vcode` path printed (`--dump-core`): the table, then main
coreTextMain : Arch → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ String
coreTextMain arch srcs (just (T , pm)) =
  let fmt = arch-numerics arch
      et  = Once.LinCore.Bridge.Program.Build.exprTable fmt (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs [])
      ds  = Once.LinCore.Bridge.Program.Build.ETProg.defs et
      m   = Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs et) pm
  -- the core as the bridge gives it, then after the pass the image is built from (`CoreOpt.Pipeline`: `CoreOpt.Lifted`, D746, then `CoreOpt.LentPass`, T3b S6b)
  in inj₂ (Data.String.concat
             ( "-- the bridge's core\n" ∷ Once.LinCore.Core.Show.showDefs fmt ds ∷ "main = " ∷ Once.LinCore.Core.Show.showTm fmt ds m
             ∷ "\n\n-- after CoreOpt\n" ∷ Once.LinCore.Core.Show.showDefs fmt (Once.LinCore.CoreOpt.Pipeline.coreDefs fmt ds)
             ∷ "main = " ∷ Once.LinCore.Core.Show.showTm fmt (Once.LinCore.CoreOpt.Pipeline.coreDefs fmt ds) (Once.LinCore.CoreOpt.Pipeline.coreTm fmt ds m) ∷ "\n" ∷ []))
coreTextMain arch srcs nothing = inj₁ "--dump-core: the module has no main"

coreTextᵛ : Arch → Bool → String ⊎ List CompiledSrc → String ⊎ String
coreTextᵛ arch all (inj₁ e)    = inj₁ e
coreTextᵛ arch all (inj₂ srcs) = coreTextMain arch (inlineDefs all srcs) (mainOf srcs)

coreAfterText : Arch → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ String
coreAfterText arch all mod (inj₁ e) = inj₁ e
coreAfterText arch all mod (inj₂ _) = coreTextᵛ arch all (srcModule Heap false mod)

dumpCoreᵛ : Bool → Bool → Arch → Resolved → String ⊎ String
dumpCoreᵛ all doOpt arch mod = coreAfterText arch all mod (checkModule Heap doOpt arch mod)

------------------------------------------------------------------------
-- ★★ T4e (plan 0.159): THE DISPATCH. The CLI writes a module's file at a setting through
-- `assemblyFlags` (`Extract.Root.assembly`, the only assembly the CLI runs), and the resource claims
-- (`Implementation.NoLeak`, `BoundedStack`, `NoCopy`) are stated at every setting over `settingImage`,
-- the image that setting's file is built from (`Compile.SettingImage.file-at`, proved). A new path is a
-- new `Path`: the dispatch, the image and the claims' cases each gain a case, so none can bypass them.
------------------------------------------------------------------------

-- the driver's checked path: `--vcode`, the register lowering of the sources with their definitions
-- inlined (`all`: `--inline`, every one; otherwise single uses only, D624). D775: the slot lowering is
-- no checked path (`--slot`, outside the proof as `--unchecked` is: `assemblyFlags`), so no claim is
-- stated over it and the apex does not build it; its code stays until plan 0.159 T5 deletes it.
data Path : Set where
  vcode : Bool → Path

-- ★ a CHECKED setting: every flag that changes the emitted code but `--target` (the arch's lowering,
-- below the flat level) and `--unchecked` (D489: outside the proof, so outside the claims' settings):
-- the path, the allocator (`--alloc`) and its mode (`--inline-alloc`)
record Setting : Set where
  constructor setting
  field
    path        : Path
    alloc       : Alloc
    inlineAlloc : Bool

-- ★ a checked setting's file of a module: master's gates, then a program's image, a library's empty file
coreFileAt : Setting → Bool → (arch : Arch) → (CanonicalName → ℕ) → Resolved → String ⊎ FileOf arch
coreFileAt (setting (vcode all) a inl) doOpt arch needs mod = coreAfterᵛ arch needs a inl all mod (checkModule Heap doOpt arch mod)

assemblyAt : Setting → Bool → (arch : Arch) → (CanonicalName → ℕ) → Resolved → String ⊎ String
assemblyAt s doOpt arch needs mod = printResult arch (coreFileAt s doOpt arch needs mod)

-- ★★ WHAT THE CLI RUNS, from its flags (`--slot`, `--unchecked`, `--inline`, `--alloc`, `--inline-alloc`,
-- `--no-optimize`). D775: by default the checked setting's file, the register lowering (`--inline` its
-- choice); with `--unchecked` that file without room checks (D489, plan 0.159 T5), OUTSIDE the proof. `--slot`
-- the slot lowering, OUTSIDE the proof (no claim is stated over it); with `--unchecked` also without room checks
assemblyFlags : (sl unchecked all : Bool) → Alloc → (inl doOpt : Bool) → Arch → (CanonicalName → ℕ) → Resolved → String ⊎ String
assemblyFlags false false all a inl doOpt arch needs mod = assemblyAt (setting (vcode all) a inl) doOpt arch needs mod
assemblyFlags false true  all a inl doOpt arch needs mod = assemblyᵛᵘ doOpt a inl all arch mod
assemblyFlags true  true  all a inl doOpt arch needs mod = assemblyCoreᵘ doOpt a inl arch mod
assemblyFlags true  false all a inl doOpt arch needs mod = assemblyCore doOpt a inl arch needs mod

-- ★ the sources a setting's image is over, in the table's order (`--vcode`: inlined first)
settingOrder : Setting → TargetNum → List CompiledSrc → List CompiledSrc
settingOrder (setting (vcode all) a inl) fmt srcs = Once.LinCore.Bridge.Program.Build.srcOrder fmt (inlineDefs all srcs) []

-- ★★ THE IMAGE a checked setting's file is built from (before its cells, `--alloc`/`--inline-alloc`, and
-- its room checks), at numerics `fmt`, the arch's register SigOps `io` and `k` general-purpose registers
settingImage : Setting → (fmt : TargetNum) → RegOps → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace
settingImage (setting (vcode all) a inl) fmt io k srcs pm =
  Once.LinCore.Compile.ImageAndFile.imageAtV fmt io k (Once.LinCore.Bridge.Program.Build.srcOrder fmt (inlineDefs all srcs) []) pm

-- its copy blocks at a type with cells, by their index in its universe (what `NoCopy` says no run enters)
settingCellCopies : Setting → (fmt : TargetNum) → List CompiledSrc → ∀ {T : Type} → T <: EffUU → List ℕ
settingCellCopies (setting (vcode all) a inl) fmt srcs pm =
  Once.LinCore.Compile.ImageAndFile.cellCopiesV fmt (Once.LinCore.Bridge.Program.Build.srcOrder fmt (inlineDefs all srcs) []) pm
