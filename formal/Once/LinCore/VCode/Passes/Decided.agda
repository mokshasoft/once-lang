-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Decided — plan 0.159 arm 1 (list-sum) B: the three decisions that take a program's root
-- off every postulate (D819), at the program the compiler is given, as text (`--report`, D821).
--
-- `noPass?` (`Passes.Owed.pass-sim`, `ops-kept`), `noArm?` (`ops-kept`, `Shape.OwedArmLands.arm-lands`) and `covered?`
-- (`Top.Uncovered`) are the root's own `Dec`s, applied here to the same terms the root applies them to
-- (`Top.FlatFacts.emits`: the core defs and main of `exprTable tl`, the register ops `opsAt inl al`), for each `inl`
-- and allocator, so the line printed is what the root decides: `yes` on all three is a root with no postulate on its
-- path. Nothing here is proved: it only runs the decisions.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Passes.Decided (FS : FrameSemantics) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String; _++_)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw)
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Core.Syntax
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Shape.NoArm
import Once.CCC.Codegen.PushCheck
import Once.CCC.Codegen.RoomChecks
import Once.CCC.Machine.SMCore
import Once.Target.Backend
import Once.Spec.Name

private
  yn : ∀ {P : Set} → Dec P → String
  yn (yes _) = "yes"
  yn (no _)  = "no"

-- ★ the decisions at a program (plan 0.159 arm 2: and the push mode's check) (`ds`, `f`), its register count `k` and ops `ro`
decisions : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
              (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
              (k : ℕ) (ro : RegOps) → String
decisions ds f k ro =
  "noPass " ++ yn (Once.LinCore.VCode.Passes.Compiled.noPass? FS ds f k ro)
  ++ " noArm " ++ yn (Once.LinCore.VCode.Shape.NoArm.noArm? (fs-numerics FS) (fs-ffi FS) bw
                        (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
  ++ " covered " ++ yn (Once.LinCore.VCode.Passes.Compiled.covered? FS (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
  ++ " pushCovered " ++ yn (Once.LinCore.VCode.Passes.Compiled.pushCovered? FS (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))

private
  atET : Once.LinCore.Bridge.Program.Build.ETProg (fs-numerics FS) → ∀ {T : Type} → T <: EffUU → ℕ → RegOps → String
  atET et pm k ro =
    decisions (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.defs et))
              (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.defs et)
                 (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.rs et) pm))
              k ro

  line : Once.LinCore.Bridge.Program.Build.ETProg (fs-numerics FS) → ∀ {T : Type} → T <: EffUU → ℕ → RegOps
       → Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → String → String
  line et pm k bro inl al s =
    "decided " ++ s ++ ": " ++ atET et pm k (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics FS) inl al bro) ++ "\n"

  linesET : Once.LinCore.Bridge.Program.Build.ETProg (fs-numerics FS) → ∀ {T : Type} → T <: EffUU → ℕ → RegOps → String
  linesET et pm k bro =
    line et pm k bro false Once.CCC.Codegen.AllocExpandClasses.alloc-slab "slab"
    ++ line et pm k bro false Once.CCC.Codegen.AllocExpandClasses.alloc-pool "pool"
    ++ line et pm k bro true Once.CCC.Codegen.AllocExpandClasses.alloc-slab "slab.ia"
    ++ line et pm k bro true Once.CCC.Codegen.AllocExpandClasses.alloc-pool "pool.ia"

-- ★ the report's lines: the decisions at the compiler's program (`tl`, its main `pm`), for each setting the root
-- quantifies over (`Top.File.file-tr`/`file-wf`: every allocator, inlined or called), at the backend's ops `bro`
decidedText : List CompiledSrc → ∀ {T : Type} → T <: EffUU → ℕ → RegOps → String
decidedText tl pm k bro = linesET (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics FS) tl) pm k bro

-- ★ (plan 0.159 arm 2 B) the push tables' decision (`CCC.Codegen.PushCheck.pushOK?`, what `FlatCore.RunLow.low-push`
-- reads) on the image the file is printed from (`tl` in the file's order, `srcOrder`) (`Compile.ImageAndFile.fileAtᵛ`'s: room checks over the cells expanded
-- over the joined image), at each setting the root quantifies over, at the backend `B` and rooms; on a refusal, why
private
  pushIm : Once.Target.Backend.Backend → (Once.Spec.Name.CanonicalName → ℕ) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU
         → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → Once.CCC.Machine.SMCore.AbstractTrace
  pushIm B rooms k tl pm a inl =
    Once.CCC.Codegen.RoomChecks.Rooms.room-checks rooms
      (Once.LinCore.Compile.ImageAndFile.expandV (fs-numerics FS) inl a
        (Once.LinCore.Compile.ImageAndFile.joinV (fs-numerics FS) B
          (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics FS)
             (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics FS) inl a (Once.Target.Backend.Backend.reg-ops B)) k tl pm)))

  pushYN : Bool → String → String
  pushYN true  _ = "yes"
  pushYN false w = "no (" ++ w ++ ")"

  pushLn : Once.Target.Backend.Backend → (Once.Spec.Name.CanonicalName → ℕ) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU
         → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → String → String
  pushLn B rooms k tl pm a inl s =
    "decided push " ++ s ++ ": "
    ++ pushYN (Once.CCC.Codegen.PushCheck.pushOK? {FS} (pushIm B rooms k tl pm a inl))
              (Once.CCC.Codegen.PushCheck.pushWhy {FS} (pushIm B rooms k tl pm a inl)) ++ "\n"

pushText : Once.Target.Backend.Backend → (Once.Spec.Name.CanonicalName → ℕ) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → String
pushText B rooms k tl pm =
  pushLn B rooms k tl pm Once.CCC.Codegen.AllocExpandClasses.alloc-slab false "slab"
  ++ pushLn B rooms k tl pm Once.CCC.Codegen.AllocExpandClasses.alloc-pool false "pool"
  ++ pushLn B rooms k tl pm Once.CCC.Codegen.AllocExpandClasses.alloc-slab true "slab.ia"
  ++ pushLn B rooms k tl pm Once.CCC.Codegen.AllocExpandClasses.alloc-pool true "pool.ia"
