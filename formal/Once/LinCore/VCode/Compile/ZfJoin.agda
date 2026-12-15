-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.ZfJoin — plan 0.159, decision B: THE COMPARE WITH 0 THE ARITHMETIC
-- BEFORE IT ALREADY MADE.
--
-- A register SigOp into `Gp g` whose block's root is an `Int` add or subtract, and right after it a
-- compare-and-branch of `Gp g` with the literal 0 on equality (or its negation): the branch's
-- condition becomes `cd-zf (Gp g)` (`SMCore.zfTest`), the compare with 0 as a condition of its own,
-- which a target whose arithmetic sets a zero flag lowers as the lone jump on it (x86 `jcc`; riscv
-- `beqz`/`bnez`, the compare's own code). A 1:1 rewrite of the image (`zfJoin`): positions, labels,
-- entries and every other instruction kept, so the flat run is state for state the original's
-- (`ZfJoinLaws`), and the placement the lowering's proof reads (`cd-zf` right after its writer) holds
-- by construction.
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
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.CCC.Label using (LabelId)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; AbstractReg; Gp; ROpnd; ro-lit; instr-reg-op; r-sigop; instr-ctrl
        ; c-branch-reg; cd-cmp; cd-zf; ropnds-fit; zfRoot)

-- the view of a writer: a register SigOp into a general register
data SigInto : AbstractInstr → Set where
  si-gp : ∀ {A B} (si : SigOpInfo A B) (as : List ROpnd) (g : ℕ) → SigInto (instr-reg-op (r-sigop si as (Gp g)))

sigInto : ∀ (i : AbstractInstr) → Maybe (SigInto i)
sigInto (instr-reg-op (r-sigop si as (Gp g))) = just (si-gp si as g)
{-# CATCHALL #-}
sigInto _                                     = nothing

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

-- fires where the writer's register is the compare's, its root an add or subtract, and the target reads the literal
zfIf : Bool → ℕ → Maybe Bool → LabelId → AbstractInstr → AbstractInstr
zfIf true  g p ℓ j = zfMk g p ℓ j
zfIf false g p ℓ j = j

zfFire : Bool → ∀ {i} → SigInto i → ∀ {j} → CmpZero j → AbstractInstr
zfFire m (si-gp si as g) (cz o g′ z ℓ) =
  zfIf ((g ≡ᵇ g′) ∧ zfRoot (SigOpInfo.sem si) ∧ ropnds-fit m (ro-lit zero ∷ [])) g′ (zfPol o z) ℓ
       (instr-ctrl (c-branch-reg (cd-cmp o (Gp g′) (ro-lit zero)) z ℓ))

-- the instruction `j` after the instruction `i`, over the two views
zfAtV : Bool → ∀ {i} → Maybe (SigInto i) → (j : AbstractInstr) → Maybe (CmpZero j) → AbstractInstr
zfAtV m (just w) j (just c) = zfFire m w c
zfAtV m (just w) j nothing  = j
zfAtV m nothing  j c        = j

zfAt : Bool → AbstractInstr → AbstractInstr → AbstractInstr
zfAt m i j = zfAtV m (sigInto i) j (cmpZero j)

-- ★ THE PASS: each instruction past the first after its original predecessor (a rewritten one is a
-- branch, never a writer, so the predecessor's view is the same either way)
zfNext : Bool → AbstractInstr → AbstractTrace → AbstractTrace
zfNext m i []      = []
zfNext m i (j ∷ t) = zfAt m i j ∷ zfNext m j t

zfJoin : Bool → AbstractTrace → AbstractTrace
zfJoin m []      = []
zfJoin m (i ∷ t) = i ∷ zfNext m i t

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
