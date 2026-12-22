-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.OpsKept — plan 0.159 (the narrowing of `Passes.Owed.ops-kept`): ★ WHERE NO PASS ACTS AND
-- EVERY ARM KEY IS A REC KEY, THE EMITTED PROGRAM'S OPS ARE THE UNIVERSE'S: it is the lowering's
-- (`Passes.Compiled.compiled-vp-eq`, `-main-eq`), whose ops are (`Image.ProgramOps.P.ops-at`); a rec key's functions
-- hold only the universe's ops (`Arm.Recursion.Ops.RO.Src.rec-arm`: tree-general's, plan 0.159 arm 2 B).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw)

module Once.LinCore.VCode.Passes.OpsKept (FS : FrameSemantics) where

import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.ProgramOps
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Shape.NoArm
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.Image.Machine
import Once.LinCore.VCode.Shape.OwedAccLands
import Once.LinCore.VCode.Compile.Lower
import Data.Maybe.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Data.Bool.Base using (false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)

-- ★ an arm key of a universe whose arm keys are rec keys owes its ops to the tree recursion's proof (`Arm.Recursion.Ops`)
module _ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) where
  private
    V = Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f
    module W  = Once.LinCore.Image.Universe.ProgramW (fs-numerics FS) bw ds f V refl
    module PO = Once.LinCore.VCode.Image.ProgramOps.P (fs-numerics FS) (fs-ffi FS) bw {FS} ds f V refl
    module S  = Once.LinCore.VCode.Arm.Recursion.Ops.RO.Src (fs-numerics FS) bw {FS} V W.ncty W.blocks-in
    module I  = Once.LinCore.Image.Universe.In (fs-numerics FS) bw V

    one : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics FS) (fs-ffi FS) bw κ
        → I.BAIn (σ , κ) → PO.ArmOps (σ , κ)
    one κ (inj₁ na) ba a      = ⊥-elim (na a)
    one κ (inj₂ ro) ba a j ev = S.rec-arm κ ro (proj₂ ba) (PO.low-ops κ) j ev

    go : ∀ {xs} → All (λ x → Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics FS) (fs-ffi FS) bw (proj₂ x)) xs → All I.BAIn xs → All PO.ArmOps xs
    go {[]}            []       []       = []
    go {(σ , κ) ∷ xs} (r ∷ rs) (b ∷ bs) = one κ r b ∷ go rs bs

  arm-ops : Once.LinCore.VCode.Shape.NoArm.RecArms (fs-numerics FS) (fs-ffi FS) bw V → All PO.ArmOps (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)
  arm-ops ra = go ra W.algs-all

  -- (plan 0.159 arm 3) a universe with no accumulator entry: every key's entries are none
  acc-ops : Once.LinCore.VCode.Shape.OwedAccLands.NoAcc.NoAcc FS bw V W.ncty → All PO.AccOps (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)
  acc-ops na = Data.List.Relation.Unary.All.map (λ {a} e j → none a e j) na
    where
      none : ∀ a → Once.LinCore.VCode.Shape.OwedAccLands.NoAcc.NoEntry FS bw V W.ncty a → PO.AccOps a
      none (σ , κ) e j = go′ (Once.LinCore.VCode.Compile.Lower.Lowering.accFn₀ (fs-numerics FS) bw V W.ncty κ) e
        where
          go′ : ∀ m → Data.Maybe.Base.is-just m ≡ false
              → All (Once.LinCore.VCode.Image.EveryInstruction.AllF (fs-numerics FS) {FS} (Once.LinCore.VCode.Image.Ops.OpIn (fs-numerics FS) bw {FS} V))
                    (Data.Maybe.Base.maybe′ (λ g → Once.LinCore.VCode.Compile.Lower.Lowering.accNamed (fs-numerics FS) bw V W.ncty j g ∷ []) [] m)
          go′ Data.Maybe.Base.nothing q = []

-- ★★ where no pass acts and every arm key is a rec key, the program is the lowering's, whose ops are the universe's
ops-narrow : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
               (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps)
           → Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro
           → Once.LinCore.VCode.Shape.NoArm.RecArms (fs-numerics FS) (fs-ffi FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
           → Once.LinCore.VCode.Shape.OwedAccLands.NoAcc.NoAcc FS bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
               (Once.LinCore.Image.Universe.ProgramW.ncty (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
           → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
               (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
               (Once.LinCore.VCode.Passes.Compiled.Compiled.VP (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
ops-narrow ds f k ro np ra na =
  Once.LinCore.VCode.Image.ProgramOps.P.ops-at (fs-numerics FS) (fs-ffi FS) bw {FS} ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl (arm-ops ds f ra) (acc-ops ds f na)
    (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
    (Once.LinCore.VCode.Passes.Compiled.Compiled.VP (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
    (Once.LinCore.VCode.Passes.Compiled.compiled-main-eq FS ds f k ro np)
    (Once.LinCore.VCode.Passes.Compiled.compiled-vp-eq FS ds f k ro np)
