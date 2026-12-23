-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.ZfJoin — plan 0.159, decision B: THE COMPARE WITH 0 THE ARITHMETIC
-- BEFORE IT ALREADY MADE.
--
-- A compare-and-branch of `Gp g` with the literal 0 on equality (or its negation), where the flags hold `Gp g`'s zero
-- test (`CCC.Machine.ZeroFlag`: a subtraction into `Gp g` before it, at most moves between): the branch's condition
-- becomes `cd-zf (Gp g)` (`SMCore.zfTest`), which a target whose arithmetic sets a zero flag lowers as the lone jump on
-- it (x86 `jcc`; riscv `beqz`/`bnez`, the compare's own code). A 1:1 rewrite of the image (`zfJoin`): positions, labels,
-- entries and every other instruction kept, so the flat run is state for state the original's (`ZfJoinLaws`), and the
-- placement the lowering's proof reads (`ZeroFlag.ZfGuard`) holds by construction.
--
-- Fires only where the run's answer is the same: the compare's operand is one the target reads
-- (`ropnds-fit m`, `m` the target's memop flag: on riscv it never fires, its compare with an
-- immediate is not emitted).
------------------------------------------------------------------------

module Once.LinCore.VCode.Compile.ZfJoin where

open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Nat.Base using (ℕ; zero; _≡ᵇ_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Unit.Base using (⊤)
open import Data.Empty using (⊥)
open import Once.Arith.CmpOp using (CmpOp; c-eq; c-ne)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; Gp; ro-lit; instr-ctrl; c-branch-reg; cd-cmp; cd-zf; ropnds-fit)
open import Once.CCC.Machine.ZeroFlag using (after)

-- the view of a compare with the literal 0 of a general register
data CmpZero : AbstractInstr → Set where
  cz : ∀ (o : CmpOp) (g : ℕ) (z : Bool) (ℓ : LabelId) → CmpZero (instr-ctrl (c-branch-reg (cd-cmp o (Gp g) (ro-lit zero)) z ℓ))

cmpZero : ∀ (j : AbstractInstr) → Maybe (CmpZero j)
cmpZero (instr-ctrl (c-branch-reg (cd-cmp o (Gp g) (ro-lit zero)) z ℓ)) = just (cz o g z ℓ)
{-# CATCHALL #-}
cmpZero _                                                              = nothing

-- the polarity of the compare with 0 at the compare's (`cd-cmp`'s "tag 0" the comparison false)
zfPol : CmpOp → Bool → Maybe Bool
zfPol c-eq z = just z
zfPol c-ne z = just (not z)
{-# CATCHALL #-}
zfPol _    z = nothing

zfMk : ℕ → Maybe Bool → LabelId → AbstractInstr → AbstractInstr
zfMk g (just z′) ℓ j = instr-ctrl (c-branch-reg (cd-zf (Gp g)) z′ ℓ)
zfMk g nothing   ℓ j = j

-- fires where the register known is the compare's and the target reads the literal
zfIf : Bool → ℕ → Maybe Bool → LabelId → AbstractInstr → AbstractInstr
zfIf true  g p ℓ j = zfMk g p ℓ j
zfIf false g p ℓ j = j

zfFire : Bool → ℕ → ∀ {j} → CmpZero j → AbstractInstr
zfFire m g (cz o g′ z ℓ) =
  zfIf ((g ≡ᵇ g′) ∧ ropnds-fit m m (ro-lit zero ∷ [])) g′ (zfPol o z) ℓ
       (instr-ctrl (c-branch-reg (cd-cmp o (Gp g′) (ro-lit zero)) z ℓ))

-- the instruction `j` where `k` is known, over the view
zfAtV : Bool → Maybe ℕ → (j : AbstractInstr) → Maybe (CmpZero j) → AbstractInstr
zfAtV m (just g) j (just c) = zfFire m g c
zfAtV m (just g) j nothing  = j
zfAtV m nothing  j c        = j

zfAt : Bool → Maybe ℕ → AbstractInstr → AbstractInstr
zfAt m k j = zfAtV m k j (cmpZero j)

-- ★ THE PASS (a rewritten instruction is a branch: nothing is known past it, nor past the original)
zfFrom : Bool → Maybe ℕ → AbstractTrace → AbstractTrace
zfFrom m k []      = []
zfFrom m k (j ∷ t) = zfAt m k j ∷ zfFrom m (after k j) t

zfJoin : Bool → AbstractTrace → AbstractTrace
zfJoin m t = zfFrom m nothing t

-- the instructions the rewrite leaves alone in the original (no compare as a condition) and in the result
-- (no compare with 0 as a condition): what its laws read back and forth
NotCmpI : AbstractInstr → Set
NotCmpI (instr-ctrl (c-branch-reg (cd-cmp _ _ _) _ _)) = ⊥
{-# CATCHALL #-}
NotCmpI _                                             = ⊤

NotZfI : AbstractInstr → Set
NotZfI (instr-ctrl (c-branch-reg (cd-zf _) _ _)) = ⊥
{-# CATCHALL #-}
NotZfI _                                        = ⊤
