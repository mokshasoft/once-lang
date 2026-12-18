-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Compiled — plan 0.159 P1: ★★ THE PROGRAM AN IMAGE IS EMITTED FROM (`Compiled`): its main and
-- functions, its free set, the register bounds it is emitted at; and the compiler's image has one (`compiled`): what the
-- lowering emits (D806: no VCode pass).
--
-- Every fact past here takes a VARIABLE `c : Compiled k ro im` and the program's own facts (`Covered c`, decided by
-- `covered?`); `compiled` is opaque and the one place that names the compiler, so no type runs a pass or the lowering
-- (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Passes.Compiled (FS : FrameSemantics) where

open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; length; map)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst; trans)
open import Relation.Nullary using (Dec)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore using (AbstractTrace; RegOps)
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun)
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Check.Program
import Once.LinCore.VCode.Compile.Accumulate
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Emit.BoundsChosen
import Once.LinCore.VCode.Emit.NoPush
import Data.List.Relation.Unary.All

-- ★ a program `im` is the emission of, at bounds it keeps (`N`: past its names' numbers)
record Compiled (k : ℕ) (ro : RegOps) (im : AbstractTrace) : Set where
  constructor compiled-of
  field
    mainF  : VFun ℕ
    VP     : List (VFun ℕ)
    free   : EntryId → Bool
    N      : ℕ
    H      : CanonicalName → ℕ
    -- (D809: the program emitted, `progR`: a function that pushes and reaches its frame through the frame register)
    imageR : Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progR (fs-numerics FS) ldConst k ro H free mainF VP ≡ im

module _ {k : ℕ} {ro : RegOps} {im : AbstractTrace} (c : Compiled k ro im) where
  open Compiled c

  -- ★★ it has what the emission's proofs read, and that is decided
  Covered : Set
  Covered = Once.LinCore.VCode.Check.Program.P.ProgOK (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP

  covered? : Dec Covered
  covered? = Once.LinCore.VCode.Check.Program.P.progOK? (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP

  -- ★ D809: a covered program's image is the program the proofs are of: none of its functions pushes, so none has a
  -- frame register (`VCode.Emit.NoPush.Covered.progR≡`)
  -- (opaque: its users read the equation, never its proof — unfolded, checking `Apex.FlatImage` exhausted the heap)
  opaque
    image≡ : Covered → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics FS) ldConst k ro H free mainF VP ≡ im
    image≡ ok = trans (sym (Once.LinCore.VCode.Emit.NoPush.Covered.progR≡ (fs-numerics FS) {FS} ldConst k ro H free mainF VP
                             (Data.List.Relation.Unary.All.map
                               Once.LinCore.VCode.Check.Program.P.FunIs.covered
                               (Once.LinCore.VCode.Check.Program.P.ProgOK.funs-are ok))))
                      imageR

-- ★ what the bounds' search gives has one
searched : ∀ k ro free N mainF VP → Compiled k ro (Once.LinCore.VCode.Compile.High.Search.progH (fs-numerics FS) ldConst k ro free mainF VP)
searched k ro free N mainF VP =
  let (H , e , _) = Once.LinCore.VCode.Emit.BoundsChosen.C.chosen (fs-numerics FS) ldConst k ro free mainF VP
  in compiled-of mainF VP free N H (sym e)

opaque
  unfolding Once.LinCore.Compile.ImageAndFile.passB

  -- the passes hand their program on, whatever reads it (a variable `K`, so nothing is compared by running the reader)
  handed : ∀ {A : Set} pick (K : VFun ℕ → List (VFun ℕ) → A) gs m fs
         → Σ (VFun ℕ × List (VFun ℕ)) λ q → Once.LinCore.Compile.ImageAndFile.passB (fs-numerics FS) pick K gs m fs ≡ K (proj₁ q) (proj₂ q)
  handed pick K gs m fs = Once.LinCore.Compile.ImageAndFile.passB (fs-numerics FS) pick _,_ gs m fs , refl

-- ★ so the emission of what they leave has one (at a variable program)
passed : ∀ k ro pick free N gs m fs
       → Compiled k ro (Once.LinCore.Compile.ImageAndFile.passB (fs-numerics FS) pick
                          (Once.LinCore.VCode.Compile.High.Search.progH (fs-numerics FS) ldConst k ro free) gs m fs)
passed k ro pick free N gs m fs =
  let (q , e) = handed pick (Once.LinCore.VCode.Compile.High.Search.progH (fs-numerics FS) ldConst k ro free) gs m fs
  in subst (Compiled k ro) (sym e) (searched k ro free N (proj₁ q) (proj₂ q))

opaque
  -- ★★ the compiler's image has one. Names: the keys' blocks, main, the entries the accumulating loops add (one a key)
  compiled : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
               (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) k ro
           → Compiled k ro (Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f)
  compiled ds f k ro = passed k ro _ _ (2 + (n + n)) _ _ _
    where
      n : ℕ
      n = length (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
