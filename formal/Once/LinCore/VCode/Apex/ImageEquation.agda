-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.ImageEquation (was `VImageEq`, T4b) — plan 0.159 (D749): ★ THE IMAGE EQUATION. The
-- apex instance's program (`VCode.Apex.Instance.I.Pv`, i.e. `VCode.Sim.Owed.Function.F.Prog`) is the
-- compiler's `ProgramV.vprog`, and the image `VCode.Apex.Lowered.L.image` (main's start
-- body, then that program, `VCode.Compile.Emit.Emit.progC`) is the compiler's `--vcode`
-- image (`Compile.ImageAndFile.imageV`, and `imageAtV` at a table's program).
--
-- D700, D749: two spellings of the program differ in module copies (of
-- `Image.Universe.ProgramW`, and of `Core.Syntax.One`, the implicit indices of `univ ds f`
-- each module elaborates). Compared directly, each side is reduced into the
-- block evidence and the reducts are compared by evaluating it (over the
-- 60 s cap). So nothing is compared across spellings:
--   * `VCode.Sim.Owed.Function.F.Prog≡vprog`: `funsOf (allK U) blocks-all 0 ≡ vprog` is
--     `refl` over a VARIABLE universe equation (`VCode.Sim.Owed.Function.GV`, the evidence
--     stuck at `subst … eV`), instantiated at `refl` in `F`'s own copies;
--   * `vprog-univ`/`mainV-univ` (here): `ProgramV` at any `(V , eV)` is
--     `ProgramV` at the universe's own `(univ ds f , refl)` (the singleton:
--     `eV` matched on `refl`), so the two spellings meet by unification.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Bool.Base using (Bool; false)
open import Once.CCC.Label using (EntryId)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂; trans)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps; Registers; AbstractTrace)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
import Once.LinCore.Compile.Loader
import Once.LinCore.Core.Syntax
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.Machine.Literals
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.CoreOpt.Pipeline

module Once.LinCore.VCode.Apex.ImageEquation (Mach : FrameSemantics) where

open import Once.LinCore.VCode.Syntax (fs-numerics Mach) using (VFun)

------------------------------------------------------------------------
-- ★ `ProgramV` at any universe equation is `ProgramV` at the universe's own (`ds`, `f` in `Core`'s
-- own spelling, as `Compile.ImageAndFile`'s: `univ ds f`'s implicit indices the unapplied `Core.Syntax.One`)
------------------------------------------------------------------------

module U (bw : Base → ℕ) {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics Mach) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics Mach) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) where

  vprog-univ : ∀ V (eV : Once.LinCore.Image.Universe.univ (fs-numerics Mach) bw ds f ≡ V)
             → Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics Mach) bw ds f V eV
             ≡ Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics Mach) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics Mach) bw ds f) refl
  vprog-univ _ refl = refl

  mainV-univ : ∀ V (eV : Once.LinCore.Image.Universe.univ (fs-numerics Mach) bw ds f ≡ V)
             → Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics Mach) bw ds f V eV
             ≡ Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics Mach) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics Mach) bw ds f) refl
  mainV-univ _ refl = refl

------------------------------------------------------------------------
-- ★★ at the apex instance: its program is the compiler's
------------------------------------------------------------------------

module P (bw : Base → ℕ) {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics Mach) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics Mach) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  private
    fr = Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image

  opaque
    unfolding Once.LinCore.VCode.Apex.Instance.I.Pv

    -- the instance's program, unsealed (`VCode.Apex.InstanceUnsealed.Q.pvF≡`'s)
    pvF : Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image
        ≡ Once.LinCore.VCode.Sim.Owed.Function.F.Prog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f (Once.LinCore.Machine.Literals.ldConst Mach bw) fr (Once.LinCore.Machine.Literals.wordOf Mach bw)
    pvF = refl

  -- ★ the instance's program is the compiler's (`F.Prog≡vprog`, then `vprog-univ` at `F`'s own universe
  -- equation, found by unification)
  pv≡ : Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image
      ≡ Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics Mach) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics Mach) bw ds f) refl
  pv≡ = trans pvF (trans (Once.LinCore.VCode.Sim.Owed.Function.F.Prog≡vprog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f (Once.LinCore.Machine.Literals.ldConst Mach bw) fr (Once.LinCore.Machine.Literals.wordOf Mach bw))
                         (U.vprog-univ bw ds f _ _))

------------------------------------------------------------------------
-- ★★ THE IMAGE EQUATION, at `Loader`'s widths (`VCode.Apex.Lowered.L.image`: `progC mainV Pv` at the instance, main
-- in any module's spelling `ProgramV.mainV ds f V eV`, met by unification; `image` the instance's image
-- parameter, `VCode.Apex.EmissionFacts.At.image₀` in `VCode.Apex.Lowered`). (D700: `cong₂`'s and `trans`'s implicit ends given,
-- not inferred.)
------------------------------------------------------------------------

module E {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics Mach) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics Mach) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  -- the compiler's main and program (`Compile.ImageAndFile.imageU`'s, at the universe's own equation)
  mainO : VFun ℕ
  mainO = Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f) refl

  progO : List (VFun ℕ)
  progO = Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f) refl

  -- its free functions (plan 0.111, `ProgramV.freeFns`)
  freeO : EntryId → Bool
  freeO = Once.LinCore.VCode.Compile.Lower.ProgramV.freeFns (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f) refl

  private
    -- the compiler's image, unfolded (`Compile.ImageAndFile.imageU`'s body; `Machine.Literals.ldConst` is `Compile.Loader.ldConst`)
    toV : Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics Mach) (Once.LinCore.Machine.Literals.ldConst Mach Once.LinCore.Compile.Loader.bw) k ro freeO mainO progO ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f
    toV = refl

  -- ★ main in any spelling `m` (`ProgramV.mainV ds f V eV` in a module's copies: `U.mainV-univ`, its
  -- universe equation found by unification), with the instance's program
  image-eqM : ∀ (m : VFun ℕ) → m ≡ mainO
            → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics Mach) (Once.LinCore.Machine.Literals.ldConst Mach Once.LinCore.Compile.Loader.bw) k ro freeO m (Once.LinCore.VCode.Apex.Instance.I.Pv Mach Once.LinCore.Compile.Loader.bw ds f k ro entry-frame entry-regs image) ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f
  image-eqM m em =
    trans {i = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics Mach) (Once.LinCore.Machine.Literals.ldConst Mach Once.LinCore.Compile.Loader.bw) k ro freeO m (Once.LinCore.VCode.Apex.Instance.I.Pv Mach Once.LinCore.Compile.Loader.bw ds f k ro entry-frame entry-regs image)} {j = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics Mach) (Once.LinCore.Machine.Literals.ldConst Mach Once.LinCore.Compile.Loader.bw) k ro freeO mainO progO} {k = Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f}
          (cong₂ (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics Mach) (Once.LinCore.Machine.Literals.ldConst Mach Once.LinCore.Compile.Loader.bw) k ro freeO) {m} {mainO} {Once.LinCore.VCode.Apex.Instance.I.Pv Mach Once.LinCore.Compile.Loader.bw ds f k ro entry-frame entry-regs image} {progO} em (P.pv≡ Once.LinCore.Compile.Loader.bw ds f k ro entry-frame entry-regs image))
          toV

  -- ★★ the instance's image is the compiler's `--vcode` image of `ds`, `f`
  image-eq : ∀ V (eV : Once.LinCore.Image.Universe.univ (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f ≡ V)
           → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics Mach) (Once.LinCore.Machine.Literals.ldConst Mach Once.LinCore.Compile.Loader.bw) k ro freeO (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f V eV) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach Once.LinCore.Compile.Loader.bw ds f k ro entry-frame entry-regs image)
           ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k ds f
  image-eq V eV = image-eqM (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics Mach) Once.LinCore.Compile.Loader.bw ds f V eV) (U.mainV-univ Once.LinCore.Compile.Loader.bw ds f V eV)

------------------------------------------------------------------------
-- ★ at a table's program: the compiler's `imageAtV` is `imageV` at its core passes' output (`CoreOpt.Pipeline`,
-- D746; spelled as `Compile.ImageAndFile.imageT` spells it). With `E.image-eq` at that `ds`, `f` (in the same
-- spelling: a differently spelled program's `univ ds f` is compared by evaluating the passes), the
-- instance's image is `imageAtV`.
------------------------------------------------------------------------

module T (k : ℕ) (ro : RegOps) (tl : List CompiledSrc) {Ty : Type} (pm : Ty <: EffUU) where

  imageAtV≡ : Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics Mach) ro k tl pm
            ≡ Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics Mach) ro k
                (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) tl)))
                (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) tl)) (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics Mach) (Once.LinCore.Bridge.Program.Build.ETProg.rs (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics Mach) tl)) pm))
  imageAtV≡ = refl
