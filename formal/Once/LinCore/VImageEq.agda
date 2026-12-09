-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VImageEq — plan 0.159 (D749): ★ THE IMAGE EQUATION. The
-- apex instance's program (`VApexI.I.Pv`, i.e. `VFnOwed.F.Prog`) is the
-- compiler's `ProgramV.vprog`, and the image `VApexL.L.image` (main's start
-- body, then that program, `VEmit.Emit.progC`) is the compiler's `--vcode`
-- image (`ExprImage.imageV`, and `imageAtV` at a table's program).
--
-- D700, D749: two spellings of the program differ in module copies (of
-- `Keys.ProgramW`, and of `Core.One`, the implicit indices of `univ ds f`
-- each module elaborates). Compared directly, each side is reduced into the
-- block evidence and the reducts are compared by evaluating it (over the
-- 60 s cap). So nothing is compared across spellings:
--   * `VFnOwed.F.Prog≡vprog`: `funsOf (allK U) blocks-all 0 ≡ vprog` is
--     `refl` over a VARIABLE universe equation (`VFnOwed.GV`, the evidence
--     stuck at `subst … eV`), instantiated at `refl` in `F`'s own copies;
--   * `vprog-univ`/`mainV-univ` (here): `ProgramV` at any `(V , eV)` is
--     `ProgramV` at the universe's own `(univ ds f , refl)` (the singleton:
--     `eV` matched on `refl`), so the two spellings meet by unification.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂; trans)
open import Once.LinCore.Flat using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps; Registers; AbstractTrace)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
import Once.LinCore.Loader
import Once.LinCore.Core
import Once.LinCore.VLower
import Once.LinCore.Keys
import Once.LinCore.VEmit
import Once.LinCore.VApexI
import Once.LinCore.VFnOwed
import Once.LinCore.MachineLit
import Once.LinCore.ExprImage
import Once.LinCore.ExprBuild
import Once.LinCore.CoreOptL

module Once.LinCore.VImageEq (Mach : FrameSemantics) where

open import Once.LinCore.VCode (fs-numerics Mach) using (VFun)

------------------------------------------------------------------------
-- ★ `ProgramV` at any universe equation is `ProgramV` at the universe's own (`ds`, `f` in `Core`'s
-- own spelling, as `ExprImage`'s: `univ ds f`'s implicit indices the unapplied `Core.One`)
------------------------------------------------------------------------

module U (bw : Base → ℕ) {Γ} (ds : Once.LinCore.Core.Defs (fs-numerics Mach) Γ)
         (f : Once.LinCore.Core.LTm (fs-numerics Mach) Γ Once.LinCore.Core.One Once.LinCore.Core.One) where

  vprog-univ : ∀ V (eV : Once.LinCore.Keys.univ (fs-numerics Mach) bw ds f ≡ V)
             → Once.LinCore.VLower.ProgramV.vprog (fs-numerics Mach) bw ds f V eV
             ≡ Once.LinCore.VLower.ProgramV.vprog (fs-numerics Mach) bw ds f (Once.LinCore.Keys.univ (fs-numerics Mach) bw ds f) refl
  vprog-univ _ refl = refl

  mainV-univ : ∀ V (eV : Once.LinCore.Keys.univ (fs-numerics Mach) bw ds f ≡ V)
             → Once.LinCore.VLower.ProgramV.mainV (fs-numerics Mach) bw ds f V eV
             ≡ Once.LinCore.VLower.ProgramV.mainV (fs-numerics Mach) bw ds f (Once.LinCore.Keys.univ (fs-numerics Mach) bw ds f) refl
  mainV-univ _ refl = refl

------------------------------------------------------------------------
-- ★★ at the apex instance: its program is the compiler's
------------------------------------------------------------------------

module P (bw : Base → ℕ) {Γ} (ds : Once.LinCore.Core.Defs (fs-numerics Mach) Γ)
         (f : Once.LinCore.Core.LTm (fs-numerics Mach) Γ Once.LinCore.Core.One Once.LinCore.Core.One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  private
    fr = Once.LinCore.VApexI.I.fr Mach bw ds f k ro entry-frame entry-regs image

  opaque
    unfolding Once.LinCore.VApexI.I.Pv

    -- the instance's program, unsealed (`VApexEq.Q.pvF≡`'s)
    pvF : Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image
        ≡ Once.LinCore.VFnOwed.F.Prog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f (Once.LinCore.MachineLit.ldConst Mach bw) fr (Once.LinCore.MachineLit.wordOf Mach bw)
    pvF = refl

  -- ★ the instance's program is the compiler's (`F.Prog≡vprog`, then `vprog-univ` at `F`'s own universe
  -- equation, found by unification)
  pv≡ : Once.LinCore.VApexI.I.Pv Mach bw ds f k ro entry-frame entry-regs image
      ≡ Once.LinCore.VLower.ProgramV.vprog (fs-numerics Mach) bw ds f (Once.LinCore.Keys.univ (fs-numerics Mach) bw ds f) refl
  pv≡ = trans pvF (trans (Once.LinCore.VFnOwed.F.Prog≡vprog (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f (Once.LinCore.MachineLit.ldConst Mach bw) fr (Once.LinCore.MachineLit.wordOf Mach bw))
                         (U.vprog-univ bw ds f _ _))

------------------------------------------------------------------------
-- ★★ THE IMAGE EQUATION, at `Loader`'s widths (`VApexL.L.image`: `progC mainV Pv` at the instance, main
-- in any module's spelling `ProgramV.mainV ds f V eV`, met by unification; `image` the instance's image
-- parameter, `VApexFacts.At.image₀` in `VApexL`). (D700: `cong₂`'s and `trans`'s implicit ends given,
-- not inferred.)
------------------------------------------------------------------------

module E {Γ} (ds : Once.LinCore.Core.Defs (fs-numerics Mach) Γ)
         (f : Once.LinCore.Core.LTm (fs-numerics Mach) Γ Once.LinCore.Core.One Once.LinCore.Core.One)
         (k : ℕ) (ro : RegOps)
         (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where

  -- the compiler's main and program (`ExprImage.imageU`'s, at the universe's own equation)
  mainO : VFun ℕ
  mainO = Once.LinCore.VLower.ProgramV.mainV (fs-numerics Mach) Once.LinCore.Loader.bw ds f (Once.LinCore.Keys.univ (fs-numerics Mach) Once.LinCore.Loader.bw ds f) refl

  progO : List (VFun ℕ)
  progO = Once.LinCore.VLower.ProgramV.vprog (fs-numerics Mach) Once.LinCore.Loader.bw ds f (Once.LinCore.Keys.univ (fs-numerics Mach) Once.LinCore.Loader.bw ds f) refl

  private
    -- the compiler's image, unfolded (`ExprImage.imageU`'s body; `MachineLit.ldConst` is `Loader.ldConst`)
    toV : Once.LinCore.VEmit.Emit.progC (fs-numerics Mach) (Once.LinCore.MachineLit.ldConst Mach Once.LinCore.Loader.bw) k ro mainO progO ≡ Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k ds f
    toV = refl

  -- ★ main in any spelling `m` (`ProgramV.mainV ds f V eV` in a module's copies: `U.mainV-univ`, its
  -- universe equation found by unification), with the instance's program
  image-eqM : ∀ (m : VFun ℕ) → m ≡ mainO
            → Once.LinCore.VEmit.Emit.progC (fs-numerics Mach) (Once.LinCore.MachineLit.ldConst Mach Once.LinCore.Loader.bw) k ro m (Once.LinCore.VApexI.I.Pv Mach Once.LinCore.Loader.bw ds f k ro entry-frame entry-regs image) ≡ Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k ds f
  image-eqM m em =
    trans {i = Once.LinCore.VEmit.Emit.progC (fs-numerics Mach) (Once.LinCore.MachineLit.ldConst Mach Once.LinCore.Loader.bw) k ro m (Once.LinCore.VApexI.I.Pv Mach Once.LinCore.Loader.bw ds f k ro entry-frame entry-regs image)} {j = Once.LinCore.VEmit.Emit.progC (fs-numerics Mach) (Once.LinCore.MachineLit.ldConst Mach Once.LinCore.Loader.bw) k ro mainO progO} {k = Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k ds f}
          (cong₂ (Once.LinCore.VEmit.Emit.progC (fs-numerics Mach) (Once.LinCore.MachineLit.ldConst Mach Once.LinCore.Loader.bw) k ro) {m} {mainO} {Once.LinCore.VApexI.I.Pv Mach Once.LinCore.Loader.bw ds f k ro entry-frame entry-regs image} {progO} em (P.pv≡ Once.LinCore.Loader.bw ds f k ro entry-frame entry-regs image))
          toV

  -- ★★ the instance's image is the compiler's `--vcode` image of `ds`, `f`
  image-eq : ∀ V (eV : Once.LinCore.Keys.univ (fs-numerics Mach) Once.LinCore.Loader.bw ds f ≡ V)
           → Once.LinCore.VEmit.Emit.progC (fs-numerics Mach) (Once.LinCore.MachineLit.ldConst Mach Once.LinCore.Loader.bw) k ro (Once.LinCore.VLower.ProgramV.mainV (fs-numerics Mach) Once.LinCore.Loader.bw ds f V eV) (Once.LinCore.VApexI.I.Pv Mach Once.LinCore.Loader.bw ds f k ro entry-frame entry-regs image)
           ≡ Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k ds f
  image-eq V eV = image-eqM (Once.LinCore.VLower.ProgramV.mainV (fs-numerics Mach) Once.LinCore.Loader.bw ds f V eV) (U.mainV-univ Once.LinCore.Loader.bw ds f V eV)

------------------------------------------------------------------------
-- ★ at a table's program: the compiler's `imageAtV` is `imageV` at its core passes' output (`CoreOptL`,
-- D746; spelled as `ExprImage.imageT` spells it). With `E.image-eq` at that `ds`, `f` (in the same
-- spelling: a differently spelled program's `univ ds f` is compared by evaluating the passes), the
-- instance's image is `imageAtV`.
------------------------------------------------------------------------

module T (k : ℕ) (ro : RegOps) (tl : List CompiledSrc) {Ty : Type} (pm : Ty <: EffUU) where

  imageAtV≡ : Once.LinCore.ExprImage.imageAtV (fs-numerics Mach) ro k tl pm
            ≡ Once.LinCore.ExprImage.imageV (fs-numerics Mach) ro k
                (Once.LinCore.CoreOptL.optDefs (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.defs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) tl)))
                (Once.LinCore.CoreOptL.opt (fs-numerics Mach) (Once.LinCore.ExprBuild.mainCore (fs-numerics Mach) (Once.LinCore.ExprBuild.ETProg.rs (Once.LinCore.ExprBuild.exprTable (fs-numerics Mach) tl)) pm))
  imageAtV≡ = refl
