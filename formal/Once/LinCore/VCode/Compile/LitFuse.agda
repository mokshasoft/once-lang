-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.LitFuse — plan 0.159 P1: ★ A LITERAL ADDED TO AN ANSWER, AS PART OF ITS OP. An image
-- pass, the file's (`Compile.ImageAndFile.joinV`, before `ZfJoin`), one for one: two adjacent register ops into one
-- register `g`,
--     g := e(as) ;  g := g + k        ↦        g := e(as) + k ;  g := g
-- the second an identity, which the arch lowers to no code (its chain has no operation, on the register it reads).
-- It fires where the arch's code of the pair is shorter so (`Backend.code-size`): on x86, `lea 0(a,a,2), g; add $k, g`
-- becomes `lea k(a,a,2), g`, and `lea 0(a,b), g; add $k, g` becomes `lea k(a,b), g` (the peephole that did this on
-- the finished code was outside the theorem; plan 0.159 P1, repairs 17). And where each of the four ops is one the
-- target computes inline and kills no fixed register (what its proof reads, `LitFuseLaws`).
------------------------------------------------------------------------

module Once.LinCore.VCode.Compile.LitFuse where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.Nat.Base using (ℕ; _+_; _<ᵇ_; _≡ᵇ_)
open import Data.Integer.Base using (+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Relation.Nullary using (Dec; yes; no)
import Data.Nat.Properties
open import Once.Spec.Name using (CanonicalName)
open import Once.Spec.Type using (Base; ∅ₖ; b-Int; b-*)
open import Once.SigOp.Info using (SigOpInfo; mk-info'; blockV)
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.Shape using (shape-int; shape-pair; here-int; go-fst; go-snd)
open import Once.Arith.Machine.IR using (MArithIR; aadd; alit; ainput; shape-as-type; numtype-as-type)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; RegOps; ROpnd; ro-reg; ro-lit; Gp; instr-reg-op; r-sigop; ropndLits; ropnds-fit)

------------------------------------------------------------------------
-- the two views
------------------------------------------------------------------------

-- an `Int` block into a general register
Info : ∀ {sh} → CanonicalName → MArithIR sh NInt → Base ∅ₖ (shape-as-type sh) → SigOpInfo (shape-as-type sh) (numtype-as-type NInt)
Info n e bA = mk-info' n (blockV e refl refl) bA b-Int

Blk : ∀ {sh} → CanonicalName → MArithIR sh NInt → Base ∅ₖ (shape-as-type sh) → List ROpnd → ℕ → AbstractInstr
Blk n e bA as g = instr-reg-op (r-sigop (Info n e bA) as (Gp g))

data PlusV : AbstractInstr → Set where
  pv : ∀ {sh} n (e : MArithIR sh NInt) bA as g → PlusV (Blk n e bA as g)

plusV : ∀ i → Maybe (PlusV i)
plusV (instr-reg-op (r-sigop (mk-info' n (blockV {n = NInt} e refl refl) bA b-Int) as (Gp g))) = just (pv n e bA as g)
{-# CATCHALL #-}
plusV _                                                                                       = nothing

-- the add of a literal to a register, in place
AddE : MArithIR (shape-pair shape-int shape-int) NInt
AddE = aadd (ainput (go-fst here-int)) (ainput (go-snd here-int))

AddOp : CanonicalName → ℕ → ℕ → AbstractInstr
AddOp n g k = Blk n AddE (b-* b-Int b-Int) (ro-reg (Gp g) ∷ ro-lit k ∷ []) g

data AddV : AbstractInstr → Set where
  av : ∀ n g k → AddV (AddOp n g k)

private
  avAt : ∀ n g g′ k → Maybe (AddV (Blk n AddE (b-* b-Int b-Int) (ro-reg (Gp g) ∷ ro-lit k ∷ []) g′))
  avAt n g g′ k = at (g Data.Nat.Properties.≟ g′)
    where
      at : Dec (g ≡ g′) → Maybe (AddV (Blk n AddE (b-* b-Int b-Int) (ro-reg (Gp g) ∷ ro-lit k ∷ []) g′))
      at (yes refl) = just (av n g k)
      at (no _)     = nothing

addV : ∀ j → Maybe (AddV j)
addV (instr-reg-op (r-sigop (mk-info' n (blockV {n = NInt} (aadd (ainput (go-fst here-int)) (ainput (go-snd here-int))) refl refl) (b-* b-Int b-Int) b-Int)
                            (ro-reg (Gp g) ∷ ro-lit k ∷ []) (Gp g′))) = avAt n g g′ k
{-# CATCHALL #-}
addV _ = nothing

------------------------------------------------------------------------
-- the rewrite of a pair
------------------------------------------------------------------------

-- the block with the literal added
plusI : ∀ {i} → PlusV i → ℕ → AbstractInstr
plusI (pv n e bA as g) k = Blk n (aadd e (alit (+ k))) bA as g

-- the identity of `g`
IdOp : CanonicalName → ℕ → AbstractInstr
IdOp n g = Blk {shape-int} n (ainput here-int) b-Int (ro-reg (Gp g) ∷ []) g

dstP : ∀ {i} → PlusV i → ℕ
dstP (pv n e bA as g) = g

module Pass (m : Bool) (ro : RegOps) (size : AbstractInstr → ℕ) where

  -- a register op the target computes inline, killing no fixed register, at operands it reads
  good : AbstractInstr → Bool
  good (instr-reg-op (r-sigop si as d)) =
    (RegOps.inline ro si ∨ RegOps.inlineL ro si (ropndLits as)) ∧ (not (RegOps.rkill ro si (ropndLits as)) ∧ ropnds-fit m m as)
  {-# CATCHALL #-}
  good _ = false

  -- ★ whether a pair is rewritten
  fires : ∀ (i j i′ j′ : AbstractInstr) → Bool
  fires i j i′ j′ = (good i ∧ good j) ∧ ((good i′ ∧ good j′) ∧ ((size i′ + size j′) <ᵇ (size i + size j)))

  pairOf : ∀ {i j} → PlusV i → AddV j → AbstractTrace → AbstractTrace → AbstractTrace
  pairOf {i} {j} p (av n g k) r₂ r₁ =
    if (dstP p ≡ᵇ g) ∧ fires i j (plusI p k) (IdOp n g) then plusI p k ∷ IdOp n g ∷ r₂ else i ∷ r₁

  pairAt : ∀ i j → Maybe (PlusV i) → Maybe (AddV j) → AbstractTrace → AbstractTrace → AbstractTrace
  pairAt i j (just p) (just a) r₂ r₁ = pairOf p a r₂ r₁
  pairAt i j (just p) nothing  r₂ r₁ = i ∷ r₁
  pairAt i j nothing  _        r₂ r₁ = i ∷ r₁

  mutual
    -- ★ the pass
    fuse : AbstractTrace → AbstractTrace
    fuse []      = []
    fuse (i ∷ t) = fuseAt i t

    fuseAt : AbstractInstr → AbstractTrace → AbstractTrace
    fuseAt i []      = i ∷ []
    fuseAt i (j ∷ t) = pairAt i j (plusV i) (addV j) (fuse t) (fuseAt j t)

