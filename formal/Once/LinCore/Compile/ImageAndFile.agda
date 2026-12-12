-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Compile.ImageAndFile (was `ExprImage`, T4b) — plan 0.146 B1.7 step 3 (D463–D465): THE NEW IMAGE
-- AND ITS FILE, over the table's sources: one definition for the compiler
-- (`Emit`) and the proof (`FlatTop`, `Apex`), so the file the compiler writes
-- is, by definition, the one the theorem is about (as `Loader` is for the
-- literals).
------------------------------------------------------------------------

open import Data.Bool using (Bool; true; false)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.Compile.ImageAndFile (fmt : TargetNum) where

open import Data.List using (List)
open import Data.Nat using (ℕ)
open import Data.String using (String)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc; module CompiledSrc)
import Once.Compile.Source
import Once.Spec.Name
import Data.Nat
open import Once.CCC.Machine.SMCore using (AbstractTrace)
open import Once.CCC.Codegen.RoomChecks using (room-checks)
open import Once.Arith.Machine.IR using (ArithBlock)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Lower
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.Core.Syntax
import Once.SigOp.Info
import Data.Bool
open import Data.Bool using (Bool; true; false)
open import Relation.Binary.PropositionalEquality using (refl; _≡_)
import Once.LinCore.Image.Universe
import Once.LinCore.Compile.Report
import Once.LinCore.Image.ArithBlocks
import Once.LinCore.Image.Machine
import Once.LinCore.Linearity.CopyFree
import Data.Product
import Once.CCC.Codegen.AllocExpand
import Once.CCC.Codegen.AllocExpandClasses

-- the image of the bridge's program over the sources `tl`, main at `pm` (before its room checks), for
-- an arch with `k` general-purpose registers (D534: `Target.Arch.arch-gp`, the proof's `fs-gp`; the
-- slot lowering uses none)
imageAt : ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace
imageAt k tl pm =
  Once.LinCore.Lower.Program′.image fmt bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl))
    (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) pm) ldConst

-- its arith blocks: its ops' own and their comparisons' (D464)
blocksAt : List CompiledSrc → ∀ {T : Type} → T <: EffUU → List ArithBlock
blocksAt tl pm =
  Once.LinCore.Image.ArithBlocks.imageBlocks fmt bw
    (Once.LinCore.Image.Universe.univ fmt bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl))
      (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) pm))

-- ★ its file, by a backend: the room-checked image, its blocks' table, the externs
-- D470: the image with its cells through the allocator's free lists (the
-- compiler's choice, `--alloc`: `AllocExpandClasses.classes`), what it emits
imageAtˣ : ℕ → Once.CCC.Codegen.AllocExpandClasses.Alloc → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace
imageAtˣ k a tl pm = Once.CCC.Codegen.AllocExpand.expand (Once.CCC.Codegen.AllocExpandClasses.classes a (imageAt k tl pm)) (imageAt k tl pm)

-- D482: the call mode — the allocator a call, one routine per size of the image's: the expansion
-- of the OUTLINED image (`AllocExpand.outline`, its sizes `dsizes`)
imageAtᶜ : ℕ → Once.CCC.Codegen.AllocExpandClasses.Alloc → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace
imageAtᶜ k a tl pm =
  let o = Once.CCC.Codegen.AllocExpand.outline (Once.CCC.Codegen.AllocExpandClasses.dsizes (imageAt k tl pm)) (imageAt k tl pm)
  in Once.CCC.Codegen.AllocExpand.expand (Once.CCC.Codegen.AllocExpandClasses.classes a o) o

-- the mode: `true` inlines the allocator (`--inline-alloc`), `false` calls it (the default)
imageAtₘ : Bool → ℕ → Once.CCC.Codegen.AllocExpandClasses.Alloc → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace
imageAtₘ true  = imageAtˣ
imageAtₘ false = imageAtᶜ

-- ★ D533: the same, of ANY image (the apex states its theorems over the lowering's image, and
-- `Apex.ImageInterface.image-eq` moves them to the compiler's: `fileAt` is this at `imageAt`)
ofImageₘ : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → AbstractTrace → AbstractTrace
ofImageₘ true  a im = Once.CCC.Codegen.AllocExpand.expand (Once.CCC.Codegen.AllocExpandClasses.classes a im) im
ofImageₘ false a im =
  let o = Once.CCC.Codegen.AllocExpand.outline (Once.CCC.Codegen.AllocExpandClasses.dsizes im) im
  in Once.CCC.Codegen.AllocExpand.expand (Once.CCC.Codegen.AllocExpandClasses.classes a o) o

fileOfImage : (B : Backend) → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → AbstractTrace → List ArithBlock → List String → Backend.File B
fileOfImage B a inl im bs ex = Backend.file B (room-checks (ofImageₘ inl a im)) (file-table (Backend.payload B) bs) ex

fileAt : (B : Backend) → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → List String → Backend.File B
fileAt B a inl k tl pm ex = fileOfImage B a inl (imageAt k tl pm) (blocksAt tl pm) ex

-- ★ D489: the same file WITHOUT its room checks (`--unchecked`, plan 0.157 S1). OUTSIDE the proof: no
-- theorem is about this file, and running out of memory (stack or cells) is not detected; the
-- compiler says so when it writes one. For comparing with master and for trusted inputs, until the
-- verified bound (D488) removes the checks a bounded program does not need.
fileAtᵘ : (B : Backend) → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → List String → Backend.File B
fileAtᵘ B a inl k tl pm ex = Backend.file B (imageAtₘ inl k a tl pm) (file-table (Backend.payload B) (blocksAt tl pm)) ex

-- ★ D524 (`--vcode`, plan 0.159): the image through the register lowering (`VCode.Compile.Lower`:
-- plumbing as renaming; `VCode.Compile.Emit`: each name at its colour's location, D537), its cells
-- and room checks as the default's. Proved (D754): `Adequacy.VCodeCorrect` states that this file of a
-- module, run on the arch, refines the module's meaning (`VCodeCorrect.<arch>`; every allocator mode
-- and inlining setting).
-- (`io`: the arch's register SigOps, `Backend.reg-ops`, D628/D635. Each stage's result a function's
-- argument, computed once: B8)
InlineOp : Set₁
InlineOp = Once.CCC.Machine.SMCore.RegOps

imageU : InlineOp → ℕ → ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs fmt Γ) (f : Once.LinCore.Core.Syntax.LTm fmt Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
       → (U : Once.LinCore.Image.Universe.Univ fmt bw) → Once.LinCore.Image.Universe.univ fmt bw ds f ≡ U → AbstractTrace
imageU io k ds f U e =
  Once.LinCore.VCode.Compile.Emit.Emit.Prog.progC fmt ldConst k io (Once.LinCore.VCode.Compile.Lower.ProgramV.freeFns fmt bw ds f U e) (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV fmt bw ds f U e) (Once.LinCore.VCode.Compile.Lower.ProgramV.vprog fmt bw ds f U e)

imageV : InlineOp → ℕ → ∀ {Γ} → Once.LinCore.Core.Syntax.Defs fmt Γ → Once.LinCore.Core.Syntax.LTm fmt Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One → AbstractTrace
imageV io k ds f = imageU io k ds f (Once.LinCore.Image.Universe.univ fmt bw ds f) refl

-- plan 0.159 T1 b (D625): the core passes first (`CoreOpt.Pipeline`: `CoreOpt.Lifted`, D746, CoreOpt's pass with its helpers lifted, known closures' bodies in place; then `CoreOpt.LentPass`, T3b S6b)
imageT : InlineOp → ℕ → Once.LinCore.Bridge.Program.Build.ETProg fmt → ∀ {T : Type} → T <: EffUU → AbstractTrace
imageT io k et pm =
  imageV io k (Once.LinCore.CoreOpt.Pipeline.coreDefs fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs et))
              (Once.LinCore.CoreOpt.Pipeline.coreTm fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs et) (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs et) pm))

-- ★ plan 0.159 T3b S2 (D768): the universe `imageT`'s image is lowered from (`imageV` computes
-- `univ ds f` at these very arguments): the report's keys are the image's own. It is spelled
-- with `imageT`'s argument terms verbatim, and `imageT` is NOT re-spelled through shared names: a
-- second spelling of the concrete program makes every `refl` over `imageAtV` (`VCode.Apex.
-- ImageEquation.T.imageAtV≡`) compare the two by evaluating the passes (D700; measured: over 420 s)
univT : Once.LinCore.Bridge.Program.Build.ETProg fmt → ∀ {T : Type} → T <: EffUU → Once.LinCore.Image.Universe.Univ fmt bw
univT et pm =
  Once.LinCore.Image.Universe.univ fmt bw
    (Once.LinCore.CoreOpt.Pipeline.coreDefs fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs et))
    (Once.LinCore.CoreOpt.Pipeline.coreTm fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs et) (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs et) pm))

-- ★ the `--report` text of the `--vcode` image over the sources `tl` (`Compile.Report.reportText` of
-- `univT`, the universe `imageAtV`'s image is lowered from)
reportAtV : List CompiledSrc → ∀ {T : Type} → T <: EffUU → String
reportAtV tl pm = Once.LinCore.Compile.Report.reportText fmt bw (univT (Once.LinCore.Bridge.Program.Build.exprTable fmt tl) pm)

imageAtV : InlineOp → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace
imageAtV io k tl pm = imageT io k (Once.LinCore.Bridge.Program.Build.exprTable fmt tl) pm

-- its cells (`inl`: the allocator inline, else called)
expandO : Once.CCC.Codegen.AllocExpandClasses.Alloc → AbstractTrace → AbstractTrace
expandO a o = Once.CCC.Codegen.AllocExpand.expand (Once.CCC.Codegen.AllocExpandClasses.classes a o) o

expandV : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → AbstractTrace → AbstractTrace
expandV true  a im = expandO a im
expandV false a im = expandO a (Once.CCC.Codegen.AllocExpand.outline (Once.CCC.Codegen.AllocExpandClasses.dsizes im) im)

-- ★ the file of an image `im` (`imageAtV`), its externs `ex`
fileAtᵛ : (B : Backend) → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → List CompiledSrc → ∀ {T : Type} → T <: EffUU
        → AbstractTrace → List String → Backend.File B
fileAtᵛ B a inl tl pm im ex = Backend.file B (room-checks (expandV inl a im)) (file-table (Backend.payload B) (blocksAt tl pm)) ex

-- ★ D489 on the register lowering (`--unchecked`, plan 0.159 T5): the same file WITHOUT its room checks. OUTSIDE
-- the proof, as `fileAtᵘ` is: no theorem is about this file, and running out of memory (stack or cells) is not
-- detected; the compiler says so when it writes one.
fileAtᵛᵘ : (B : Backend) → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → List CompiledSrc → ∀ {T : Type} → T <: EffUU
         → AbstractTrace → List String → Backend.File B
fileAtᵛᵘ B a inl tl pm im ex = Backend.file B (expandV inl a im) (file-table (Backend.payload B) (blocksAt tl pm)) ex

-- ★ D500: where the program is not linear (`Linearity.Linear.sites`), by definition, at the program's
-- lent-called closure types (D498: its universe's)
import Once.LinCore.Linearity.Linear
import Data.List as L
import Data.String as Str
import Data.Nat.Show
open import Data.Product using (_,_)

linearSites : List CompiledSrc → ∀ {T : Type} → T <: EffUU → List String
linearSites tl pm = L.concatMap perDef tl
  where
    lc = Once.LinCore.Image.Universe.Univ.lct (Once.LinCore.Image.Universe.univ fmt bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl))
           (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) pm))
    nameOf : CompiledSrc → String
    nameOf c = Str.intersperse "." (Once.Spec.Name.CanonicalName.parts (CompiledSrc.csName c))
    vars : L.List Data.Nat.ℕ → String
    vars vs = Str.intersperse ", " (L.map (λ i → "#" Str.++ Data.Nat.Show.show i) vs)
    perDef : CompiledSrc → List String
    perDef c = L.map (λ { (k , vs) → nameOf c Str.++ ": " Str.++ k Str.++ (if L.null vs then "" else " (variables " Str.++ vars vs Str.++ ")") })
                     (Once.LinCore.Linearity.Linear.sites fmt lc (Once.Compile.Source.Src.expr (CompiledSrc.csSrc c)))
      where open import Data.Bool using (if_then_else_)

-- ★ D501: the image's copy blocks at a type with cells, by their index in the universe's keys
-- (`Lower.nameOf j` names a block's entry, `Lower.tl j` its trampoline's): what `NoCopy` says no run enters
private
  cellCopyIdx : List (Data.Product.Σ (Once.LinCore.Image.Machine.BSig fmt bw) (Once.LinCore.Image.Machine.Key fmt bw)) → Data.Nat.ℕ → List Data.Nat.ℕ
  cellCopyIdx L.[]                                  j = L.[]
  cellCopyIdx ((_ , Once.LinCore.Image.Machine.kcopy A) L.∷ ks) j =
    (if Once.LinCore.Linearity.CopyFree.cells fmt A then j L.∷ L.[] else L.[]) L.++ cellCopyIdx ks (Data.Nat.suc j)
    where open import Data.Bool using (if_then_else_)
  {-# CATCHALL #-}
  cellCopyIdx (_ L.∷ ks)                            j = cellCopyIdx ks (Data.Nat.suc j)

cellCopies : List CompiledSrc → ∀ {T : Type} → T <: EffUU → List Data.Nat.ℕ
cellCopies tl pm =
  cellCopyIdx (Once.LinCore.Image.Universe.allK fmt bw (Once.LinCore.Image.Universe.univ fmt bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl))
    (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) pm))) 0

-- ★ T4e: the same, of the `--vcode` image's universe (`imageT`: its table after the core passes,
-- `CoreOpt.Pipeline`), whose blocks the register lowering names by the same `Lower.nameOf j`/`tl j`
cellCopiesV : List CompiledSrc → ∀ {T : Type} → T <: EffUU → List Data.Nat.ℕ
cellCopiesV tl pm =
  cellCopyIdx (Once.LinCore.Image.Universe.allK fmt bw (Once.LinCore.Image.Universe.univ fmt bw
    (Once.LinCore.CoreOpt.Pipeline.coreDefs fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)))
    (Once.LinCore.CoreOpt.Pipeline.coreTm fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) pm)))) 0
