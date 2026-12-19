-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Narrow — plan 0.159 route 1: ★ WHERE NO PASS ACTS, THE EMITTED PROGRAM IS THE LOWERING'S.
-- Between the lowering's program (`ProgramV.vprog`, main `mainV`) and the one emitted (`Passes.Compiled.compiled`'s
-- `VP`, `mainF`) stand the accumulating loops (`Compile.Accumulate`: its `entries`) and the loops taken
-- (`Emit.pickLoops`: its forms `vloops`); since route 1 both run at the same sizing (`Apex.Instance.I.fr-eq`). A program
-- with no entry and no loop form (list-sum: its fold is a forward monoid fold, no accumulating one, no loop form at any
-- key) has `VP ≡ vprog` and `mainF ≡ mainV`: the condition is DECIDED per program (`NoPass?`), so `Passes.Owed`'s
-- postulate covers only the programs a pass touches. The equations are `Passes.Compiled.compiled-vp-eq`/`-main-eq` (stated
-- where `compiled` unfolds, D700), over `Passes.AccId`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no; _×-dec_)
open import Data.Nat.Base using (ℕ)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw)

module Once.LinCore.VCode.Passes.Narrow (FS : FrameSemantics) where

open import Once.LinCore.Core.Syntax (fs-numerics FS) using (One; Defs; LTm)
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Compile.Accumulate
import Once.LinCore.VCode.Passes.AccId

-- (D700: every name fully qualified — a module copy is a new constant, compared with the qualified spelling by evaluation)
module N {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) where

  -- ★ no pass acts: no accumulating loop's entry, no loop form
  NoPass : Set
  NoPass = (Once.LinCore.VCode.Compile.Accumulate.ProgramA.entries (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) ≡ [] × Once.LinCore.VCode.Passes.AccId.NoForms FS k ro (Once.LinCore.VCode.Compile.Lower.ProgramV.vloops (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)

  noPass? : Dec NoPass
  noPass? = nil? (Once.LinCore.VCode.Compile.Accumulate.ProgramA.entries (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) ×-dec Once.LinCore.VCode.Passes.AccId.noForms? FS k ro (Once.LinCore.VCode.Compile.Lower.ProgramV.vloops (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
    where
      nil? : ∀ {A : Set} (xs : List A) → Dec (xs ≡ [])
      nil? []      = yes refl
      nil? (_ ∷ _) = no (λ ())
