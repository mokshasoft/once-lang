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
import Data.Maybe
open import Data.Maybe using (Maybe)
import Data.Nat.Properties
import Once.LinCore.VCode.Syntax
open import Once.CCC.Machine.SMCore using (AbstractTrace)
import Once.LinCore.VCode.Compile.ZfJoin
import Once.LinCore.VCode.Compile.LitFuse
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.Spec.Name using (CanonicalName)
open import Once.Arith.Machine.IR using (ArithBlock)
open import Once.Target.Backend using (Backend; module Backend; file-table)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Compile.Accumulate
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Compile.EntryTest
import Once.LinCore.VCode.Compile.Sink
import Once.LinCore.VCode.Compile.Simplify
import Once.LinCore.VCode.Compile.LiveFunctions
import Once.LinCore.VCode.Compile.Dead
import Once.LinCore.VCode.Show
import Data.String
import Data.List
open import Data.List using (List; []; _∷_)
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

-- its arith blocks: its ops' own and their comparisons' (D464)
blocksAt : List CompiledSrc → ∀ {T : Type} → T <: EffUU → List ArithBlock
blocksAt tl pm =
  Once.LinCore.Image.ArithBlocks.imageBlocks fmt bw
    (Once.LinCore.Image.Universe.univ fmt bw (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl))
      (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) pm))

-- ★ D533: an image with its cells: inlined (`true`, `--inline-alloc`; D470: through the allocator's
-- free lists, `--alloc`: `AllocExpandClasses.classes`) or the allocator a call, one routine per size
-- (`false`, the default, D482: the expansion of the OUTLINED image, `AllocExpand.outline`, `dsizes`)
ofImageₘ : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → AbstractTrace → AbstractTrace
ofImageₘ true  a im = Once.CCC.Codegen.AllocExpand.expand (Once.CCC.Codegen.AllocExpandClasses.classes a im) im
ofImageₘ false a im =
  let o = Once.CCC.Codegen.AllocExpand.outline (Once.CCC.Codegen.AllocExpandClasses.dsizes im) im
  in Once.CCC.Codegen.AllocExpand.expand (Once.CCC.Codegen.AllocExpandClasses.classes a o) o

-- ★ its file, by a backend: the room-checked image, its blocks' table, the externs
-- (`rooms`: an external call's room, by the callee's name, which the room checks run at)
fileOfImage : (CanonicalName → ℕ) → (B : Backend) → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → AbstractTrace → List ArithBlock → List String → Backend.File B
fileOfImage rooms B a inl im bs ex = Backend.file B (Rooms.room-checks rooms (ofImageₘ inl a im)) (file-table (Backend.payload B) bs) ex

-- ★ D524 (`--vcode`, plan 0.159): the image through the register lowering (`VCode.Compile.Lower`:
-- plumbing as renaming; `VCode.Compile.Emit`: each name at its colour's location, D537), its cells
-- and room checks as the default's. Proved (D754): `Adequacy.VCodeCorrect` states that this file of a
-- module, run on the arch, refines the module's meaning (`VCodeCorrect.<arch>`; every allocator mode
-- and inlining setting).
-- (`io`: the arch's register SigOps, `Backend.reg-ops`, D628/D635. Each stage's result a function's
-- argument, computed once: B8)
InlineOp : Set₁
InlineOp = Once.CCC.Machine.SMCore.RegOps

-- (plan 0.159) the arch's register ops at an allocator mode: an allocation may write any register in
-- the inline mode only (`RegOps.alloc-any`; by call the routine answers in Output)
-- (plan 0.159 C3: and whether the allocator has one list)
isPool : Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool
isPool Once.CCC.Codegen.AllocExpandClasses.alloc-pool = true
isPool Once.CCC.Codegen.AllocExpandClasses.alloc-slab = false

opsAt : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → InlineOp → InlineOp
opsAt inl a io = record io { alloc-any = inl ; one-list = isPool a }

-- ★ plan 0.159 C3: a block size's free list, as the allocator will choose it (`AllocExpandClasses.slab`, `pool`): its
-- own, or the one list there is (the pool, or more sizes than lists)
open Once.LinCore.VCode.Syntax fmt using (_⨾_)

sizesK : Once.LinCore.VCode.Syntax.VCode fmt ℕ → List ℕ
sizesK (Once.LinCore.VCode.Syntax.valloc d k ⨾ c)   = k ∷ sizesK c
sizesK (Once.LinCore.VCode.Syntax.vfree p k ⨾ c)    = k ∷ sizesK c
sizesK (Once.LinCore.VCode.Syntax.vfreec f l k ⨾ c) = k ∷ sizesK c
{-# CATCHALL #-}
sizesK (i ⨾ c)                                      = sizesK c
{-# CATCHALL #-}
sizesK c                                                                      = []

sizesF : Once.LinCore.VCode.Syntax.VFun fmt ℕ → List ℕ
sizesF f = sizesK (Once.LinCore.VCode.Syntax.VFun.entry f)
           Data.List.++ Data.List.concatMap (λ b → sizesK (Once.LinCore.VCode.Syntax.VBlock.body b)) (Once.LinCore.VCode.Syntax.VFun.blocks f)

listAt : Bool → ℕ → ℕ
listAt true  k = k
listAt false k = 0

ownLists : Bool → List (Once.LinCore.VCode.Syntax.VFun fmt ℕ) → Bool
ownLists one fs = Data.Bool.not one Data.Bool.∧ Once.CCC.Codegen.AllocExpandClasses.fits-slab
                    (Data.List.length (Data.List.deduplicate Data.Nat.Properties._≟_ (Data.List.concatMap sizesF fs)))

-- the VCode passes of one function; then those that read the target's registers and the lists' choice
passA : Once.LinCore.VCode.Syntax.VFun fmt ℕ → Once.LinCore.VCode.Syntax.VFun fmt ℕ
-- (the entry's test read once the copies before it are gone)
passA g = Once.LinCore.VCode.Compile.EntryTest.testF fmt (Once.LinCore.VCode.Compile.Dead.deadA fmt (Once.LinCore.VCode.Compile.Sink.sinkF fmt (Once.LinCore.VCode.Compile.Simplify.simpF fmt g)))

-- (each of the functions after `passA` and the lists' choice an ARGUMENT, so computed once, not per function: an
-- Agda `let` is substituted, B8)
-- (`regs`: the target's registers; `pick`: the loop forms taken, plan 0.159 C4)
-- (opaque: a proof reads the pair it hands on, `VCode.Passes.Compiled.passB-pair`, and never runs the passes)
opaque
  passB : ∀ {A : Set} → ℕ → Bool → (List (Once.LinCore.VCode.Syntax.VFun fmt ℕ) → List (List (Once.LinCore.VCode.Syntax.VFun fmt ℕ)) → List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
        → (Once.LinCore.VCode.Syntax.VFun fmt ℕ → List (Once.LinCore.VCode.Syntax.VFun fmt ℕ) → A)
        → List (List (Once.LinCore.VCode.Syntax.VFun fmt ℕ)) → Once.LinCore.VCode.Syntax.VFun fmt ℕ → List (Once.LinCore.VCode.Syntax.VFun fmt ℕ) → A
  passB {A} regs one pick k gs m fs = choose (ownLists one (m ∷ fs))
    where
      -- (then the functions main reaches, only: `LiveFunctions`)
      live : Once.LinCore.VCode.Syntax.VFun fmt ℕ → List (Once.LinCore.VCode.Syntax.VFun fmt ℕ) → A
      live m′ fs′ = k m′ (Once.LinCore.VCode.Compile.LiveFunctions.liveFns fmt m′ fs′)

      choose : Bool → A
      choose own = live (Once.LinCore.VCode.Compile.Dead.deadB fmt regs (listAt own) m)
                     (pick (Data.List.map (Once.LinCore.VCode.Compile.Dead.deadB fmt regs (listAt own)) fs)
                           (Data.List.map (Data.List.map (λ g → Once.LinCore.VCode.Compile.Dead.deadB fmt regs (listAt own) (passA g))) gs))

imageU : InlineOp → ℕ → ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs fmt Γ) (f : Once.LinCore.Core.Syntax.LTm fmt Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
       → (U : Once.LinCore.Image.Universe.Univ fmt bw) → Once.LinCore.Image.Universe.univ fmt bw ds f ≡ U → AbstractTrace
imageU io k ds f U e =
  passB k (Once.CCC.Machine.SMCore.RegOps.one-list io)
    (Once.LinCore.VCode.Compile.Emit.EmitAt.pickLoops fmt ldConst k io (λ _ → k))
    (Once.LinCore.VCode.Compile.High.Search.progH fmt ldConst k io (Once.LinCore.VCode.Compile.Lower.ProgramV.freeFns fmt bw ds f U e))
    (Once.LinCore.VCode.Compile.Accumulate.ProgramA.aloops fmt bw ds f U e)
    (passA (Once.LinCore.VCode.Compile.Accumulate.ProgramA.mainA fmt bw ds f U e))
    (Data.List.map passA (Once.LinCore.VCode.Compile.Accumulate.ProgramA.aprog fmt bw ds f U e))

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

-- PROTOTYPE (plan 0.159, debug): the simplified VCode of each function, after the report
vcodeV : ∀ {Γ} → Once.LinCore.Core.Syntax.Defs fmt Γ → Once.LinCore.Core.Syntax.LTm fmt Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One → String
vcodeV ds f = passB 9 false (λ fs gs → Data.List.concat (Data.List.zipWith (λ { f [] → f ∷ [] ; f (g ∷ hs) → g ∷ hs }) fs gs)) (λ m fs → "\n-- VCode (simplified, sunk)\n" Data.String.++ sh m Data.String.++ Data.String.concat (Data.List.map sh fs))
                (Once.LinCore.VCode.Compile.Accumulate.ProgramA.aloops fmt bw ds f (Once.LinCore.Image.Universe.univ fmt bw ds f) refl)
                (passA (Once.LinCore.VCode.Compile.Accumulate.ProgramA.mainA fmt bw ds f (Once.LinCore.Image.Universe.univ fmt bw ds f) refl))
                (Data.List.map passA (Once.LinCore.VCode.Compile.Accumulate.ProgramA.aprog fmt bw ds f (Once.LinCore.Image.Universe.univ fmt bw ds f) refl))
  where
    sh = Once.LinCore.VCode.Show.showF fmt

vcodeT : Once.LinCore.Bridge.Program.Build.ETProg fmt → ∀ {T : Type} → T <: EffUU → String
vcodeT et pm =
  vcodeV (Once.LinCore.CoreOpt.Pipeline.coreDefs fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs et))
         (Once.LinCore.CoreOpt.Pipeline.coreTm fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs et) (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs et) pm))

-- (which of its keys have a loop form)
loopedV : ∀ {Γ} → Once.LinCore.Core.Syntax.Defs fmt Γ → Once.LinCore.Core.Syntax.LTm fmt Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One → List Bool
loopedV ds f = Once.LinCore.VCode.Compile.Lower.ProgramV.looped fmt bw ds f (Once.LinCore.Image.Universe.univ fmt bw ds f) refl

loopedT : Once.LinCore.Bridge.Program.Build.ETProg fmt → ∀ {T : Type} → T <: EffUU → List Bool
loopedT et pm =
  loopedV (Once.LinCore.CoreOpt.Pipeline.coreDefs fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs et))
          (Once.LinCore.CoreOpt.Pipeline.coreTm fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs et) (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs et) pm))

reportAtV : List CompiledSrc → ∀ {T : Type} → T <: EffUU → String
reportAtV tl pm = Once.LinCore.Compile.Report.reportText fmt bw (univT (Once.LinCore.Bridge.Program.Build.exprTable fmt tl) pm) (loopedT (Once.LinCore.Bridge.Program.Build.exprTable fmt tl) pm)
  Data.String.++ vcodeT (Once.LinCore.Bridge.Program.Build.exprTable fmt tl) pm

imageAtV : InlineOp → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → AbstractTrace
imageAtV io k tl pm = imageT io k (Once.LinCore.Bridge.Program.Build.exprTable fmt tl) pm

-- its cells (`inl`: the allocator inline, else called)
expandO : Once.CCC.Codegen.AllocExpandClasses.Alloc → AbstractTrace → AbstractTrace
expandO a o = Once.CCC.Codegen.AllocExpand.expand (Once.CCC.Codegen.AllocExpandClasses.classes a o) o

expandV : Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → AbstractTrace → AbstractTrace
expandV true  a im = expandO a im
expandV false a im = expandO a (Once.CCC.Codegen.AllocExpand.outline (Once.CCC.Codegen.AllocExpandClasses.dsizes im) im)

-- ★ decision B: the file's passes: a literal added to an answer as part of its op (`VCode.Compile.LitFuse`, plan 0.159
-- P1), then the compare with 0 the arithmetic before it made (`VCode.Compile.ZfJoin`), at the backend's memop flag
-- (proved: `Apex.Arch.LitFuse`, `Apex.Arch.ZfJoin`)
joinV : Backend → AbstractTrace → AbstractTrace
joinV B im = Once.LinCore.VCode.Compile.ZfJoin.zfJoin (Once.CCC.Machine.SMCore.RegOps.mem-opnd (Backend.reg-ops B))
               (Once.LinCore.VCode.Compile.LitFuse.Pass.fuse (Once.CCC.Machine.SMCore.RegOps.mem-opnd (Backend.reg-ops B)) (Backend.reg-ops B) (Backend.code-size B) im)

-- ★ the file of an image `im` (`imageAtV`), its externs `ex`
fileAtᵛ : (CanonicalName → ℕ) → (B : Backend) → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → List CompiledSrc → ∀ {T : Type} → T <: EffUU
        → AbstractTrace → List String → Backend.File B
fileAtᵛ rooms B a inl tl pm im ex = Backend.file B (Rooms.room-checks rooms (expandV inl a (joinV B im))) (file-table (Backend.payload B) (blocksAt tl pm)) ex

-- ★ D489 on the register lowering (`--unchecked`, plan 0.159 T5): the same file WITHOUT its room checks. OUTSIDE
-- the proof: no theorem is about this file, and running out of memory (stack or cells) is not
-- detected; the compiler says so when it writes one.
fileAtᵛᵘ : (B : Backend) → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → List CompiledSrc → ∀ {T : Type} → T <: EffUU
         → AbstractTrace → List String → Backend.File B
fileAtᵛᵘ B a inl tl pm im ex = Backend.file B (expandV inl a (joinV B im)) (file-table (Backend.payload B) (blocksAt tl pm)) ex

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

-- ★ T4e: the same, of the `--vcode` image's universe (`imageT`: its table after the core passes,
-- `CoreOpt.Pipeline`), whose blocks the register lowering names by the same `Lower.nameOf j`/`tl j`
cellCopiesV : List CompiledSrc → ∀ {T : Type} → T <: EffUU → List Data.Nat.ℕ
cellCopiesV tl pm =
  cellCopyIdx (Once.LinCore.Image.Universe.allK fmt bw (Once.LinCore.Image.Universe.univ fmt bw
    (Once.LinCore.CoreOpt.Pipeline.coreDefs fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)))
    (Once.LinCore.CoreOpt.Pipeline.coreTm fmt (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) (Once.LinCore.Bridge.Program.Build.mainCore fmt (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable fmt tl)) pm)))) 0
