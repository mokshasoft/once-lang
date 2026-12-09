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

open import Data.Bool using (Bool; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Product using (Σ; _,_)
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
open import Once.CCC.Machine.SMCore using (AbstractTrace; AbstractInstr; instr-load-const)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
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
import Once.LinCore.Lower
import Once.LinCore.Image.ArithBlocks
import Once.LinCore.Image.Universe
open import Once.Arith.Machine.IR using (ArithBlock)
open import Once.CCC.Codegen.AllocExpandClasses using (Alloc)
open import Once.LinCore.Inline.Defs using (inlineDefs)
import Once.LinCore.Core.Show
import Once.LinCore.CoreOpt.Rewrite

-- ★ the new image's file, by a backend at its numerics (`Compile.ImageAndFile.fileAt`: the image the
-- proof is about, over the sources in the table's order; its externs, the image's: D466)
-- (`inl`: the allocator inlined, `--inline-alloc`; otherwise a call, D482)
-- (`k`: the arch's general-purpose registers, D534)
fileOf : (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) (k : ℕ) → List CompiledSrc → ∀ {T : Type} → T <: EffUU → Backend.File B
fileOf B a inl fmt k srcs pm =
  Once.LinCore.Compile.ImageAndFile.fileAt fmt B a inl k (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm
    (image-externs (Once.LinCore.Compile.ImageAndFile.imageAt fmt k (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm))

-- the backend's file is the arch's (`Compile.FileOf`, what the CPU model decodes)
toFileOf : (arch : Arch) → Backend.File (backend arch) → FileOf arch
toFileOf x86-64  F = F
toFileOf x86-32  F = F
toFileOf riscv64 F = F

-- ★ a program's file: the new image of its sources, at their main
mainAt : (arch : Arch) → Alloc → Bool → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ FileOf arch
mainAt arch a inl srcs (just (T , pm)) = inj₂ (toFileOf arch (fileOf (backend arch) a inl (arch-numerics arch) (arch-gp arch) srcs pm))
mainAt arch a inl srcs nothing         = inj₁ "internal error: the sources have no main the program has"

srcsAt : (arch : Arch) → Alloc → Bool → String ⊎ List CompiledSrc → String ⊎ FileOf arch
srcsAt arch a inl (inj₁ e)    = inj₁ e
srcsAt arch a inl (inj₂ srcs) = mainAt arch a inl srcs (mainOf srcs)

-- a library (no `main`) is the empty file (D467: nothing links a Once library; its gates ran)
coreAt : (arch : Arch) → Alloc → Bool → Resolved → Maybe (IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ Once.Spec.Type.Unit {0} ⌋) → String ⊎ FileOf arch
coreAt arch a inl mod nothing  = inj₂ (toFileOf arch (Backend.empty (backend arch)))
coreAt arch a inl mod (just _) = srcsAt arch a inl (srcModule Heap false mod)

coreAfter : (arch : Arch) → Alloc → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ FileOf arch
coreAfter arch a inl mod (inj₁ e) = inj₁ e
coreAfter arch a inl mod (inj₂ _) = coreAt arch a inl mod (moduleToIR mod)

-- ★★ THE COMPILER'S FILE (D466, D467): master's gates (type errors, literal ranges, `main`'s type:
-- `Compile.checkModule`), then a program's new image, a library's empty file. The optimizer does
-- not run on the new image (it takes the sources, D461): `doOpt` reaches only the gates.
coreFileOf : (arch : Arch) → Bool → Alloc → Bool → Resolved → String ⊎ FileOf arch
coreFileOf arch doOpt a inl mod = coreAfter arch a inl mod (checkModule Heap doOpt arch mod)

-- the assembly text the CLI writes
assemblyCore : Bool → Alloc → Bool → Arch → Resolved → String ⊎ String
assemblyCore doOpt a inl arch mod = printResult arch (coreFileOf arch doOpt a inl mod)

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
fileOfᵛ : (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → Backend.File B
fileOfᵛ B a inl fmt k srcs pm = fileOfᵛ₁ B a inl fmt k (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm
  where
    -- (the sources' order, then the image, each computed once: B8)
    fileOfᵛ₂ : (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace → Backend.File B
    fileOfᵛ₂ B a inl fmt tl pm im = Once.LinCore.Compile.ImageAndFile.fileAtᵛ fmt B a inl tl pm im (image-externs im)

    fileOfᵛ₁ : (B : Backend) (a : Alloc) (inl : Bool) (fmt : TargetNum) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → Backend.File B
    fileOfᵛ₁ B a inl fmt k tl pm = fileOfᵛ₂ B a inl fmt tl pm (Once.LinCore.Compile.ImageAndFile.imageAtV fmt (Backend.reg-ops B) k tl pm)

mainAtᵛ : (arch : Arch) → Alloc → Bool → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ FileOf arch
mainAtᵛ arch a inl srcs (just (T , pm)) = inj₂ (toFileOf arch (fileOfᵛ (backend arch) a inl (arch-numerics arch) (arch-gp arch) srcs pm))
mainAtᵛ arch a inl srcs nothing         = inj₁ "internal error: the sources have no main the program has"

-- ★ D624: the definitions inlined first (`Inline.Defs`: single uses always; every one when `all`, D623's
-- speed choice), so the bridge sees their bodies
srcsAtᵛ : (arch : Arch) → Alloc → Bool → Bool → String ⊎ List CompiledSrc → String ⊎ FileOf arch
srcsAtᵛ arch a inl all (inj₁ e)    = inj₁ e
srcsAtᵛ arch a inl all (inj₂ srcs) = mainAtᵛ arch a inl (inlineDefs all srcs) (mainOf srcs)

coreAtᵛ : (arch : Arch) → Alloc → Bool → Bool → Resolved → Maybe (IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ Once.Spec.Type.Unit {0} ⌋) → String ⊎ FileOf arch
coreAtᵛ arch a inl all mod nothing  = inj₂ (toFileOf arch (Backend.empty (backend arch)))
coreAtᵛ arch a inl all mod (just _) = srcsAtᵛ arch a inl all (srcModule Heap false mod)

coreAfterᵛ : (arch : Arch) → Alloc → Bool → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ FileOf arch
coreAfterᵛ arch a inl all mod (inj₁ e) = inj₁ e
coreAfterᵛ arch a inl all mod (inj₂ _) = coreAtᵛ arch a inl all mod (moduleToIR mod)

-- ★ plan 0.159 T1: the core of the `--vcode` path printed (`--dump-core`): the table, then main
coreTextMain : Arch → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ String
coreTextMain arch srcs (just (T , pm)) =
  let fmt = arch-numerics arch
      et  = Once.LinCore.Bridge.Program.Build.exprTable fmt (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs [])
      ds  = Once.LinCore.Bridge.Program.Build.ETProg.defs et
      m   = Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs et) pm
  -- the core as the bridge gives it, then after `CoreOpt.Rewrite`
  in inj₂ (Data.String.concat
             ( "-- the bridge's core\n" ∷ Once.LinCore.Core.Show.showDefs fmt ds ∷ "main = " ∷ Once.LinCore.Core.Show.showTm fmt m
             ∷ "\n\n-- after CoreOpt\n" ∷ Once.LinCore.Core.Show.showDefs fmt (Once.LinCore.CoreOpt.Rewrite.optDefs fmt ds)
             ∷ "main = " ∷ Once.LinCore.Core.Show.showTm fmt (Once.LinCore.CoreOpt.Rewrite.opt fmt m) ∷ "\n" ∷ []))
coreTextMain arch srcs nothing = inj₁ "--dump-core: the module has no main"

coreTextᵛ : Arch → Bool → String ⊎ List CompiledSrc → String ⊎ String
coreTextᵛ arch all (inj₁ e)    = inj₁ e
coreTextᵛ arch all (inj₂ srcs) = coreTextMain arch (inlineDefs all srcs) (mainOf srcs)

coreAfterText : Arch → Bool → Resolved → String ⊎ List CompiledFun → String ⊎ String
coreAfterText arch all mod (inj₁ e) = inj₁ e
coreAfterText arch all mod (inj₂ _) = coreTextᵛ arch all (srcModule Heap false mod)

dumpCoreᵛ : Bool → Bool → Arch → Resolved → String ⊎ String
dumpCoreᵛ all doOpt arch mod = coreAfterText arch all mod (checkModule Heap doOpt arch mod)

-- `all`: `--inline` (every definition inlined, the speed choice); otherwise single uses only
assemblyCoreᵛ : Bool → Bool → Alloc → Bool → Arch → Resolved → String ⊎ String
assemblyCoreᵛ all doOpt a inl arch mod = printResult arch (coreAfterᵛ arch a inl all mod (checkModule Heap doOpt arch mod))
