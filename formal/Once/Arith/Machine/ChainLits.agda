-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ChainLits — plan 0.159: a SigOp's chain reads its literal operands pointwise.
--
-- `Chain.chainSemL lim ls` reads the literal map `ls` only at operand positions
-- (`leafOf`'s `ainput`), so two maps that agree at every position give the
-- same chain. The emission decides a register SigOp at the literals it saw
-- (`VCode.Compile.Emit.litsM`), the flat machine's gate at the emitted
-- operands' (`Flat.litsOf`); `VCode.Emit.RegisterSigop.lits-agree` makes them
-- agree pointwise, and this makes an arch's `RegOps.inlineL` agree.
------------------------------------------------------------------------

module Once.Arith.Machine.ChainLits where

open import Data.Nat using (ℕ)
open import Data.Integer using (+_; -[1+_])
open import Data.Maybe using (Maybe)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂)
open import Once.Arith.Type using (NInt; NFloat)
open import Once.Arith.Machine.Shape using (flat-off)
open import Once.Arith.Machine.IR using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp)
open import Once.Arith.Machine.Chain using (leafOf; leafIn; chainOf; snoc; leafChain; chainSemL; cadd; csub; cmul; cdiv; crem; ccmp)
open import Once.SigOp.Info using (SigOpSem; blockV; primV; ffiV; callsV; emitsV; haltsV)

leafOf-ext : ∀ {sh} lim (ls ls′ : ℕ → Maybe ℕ) → (∀ i → ls i ≡ ls′ i) → (e : MArithIR sh NInt) → leafOf lim ls e ≡ leafOf lim ls′ e
leafOf-ext lim ls ls′ q (ainput p)        = cong (leafIn lim (flat-off p)) (q (flat-off p))
leafOf-ext lim ls ls′ q (alit (+ n))      = refl
leafOf-ext lim ls ls′ q (alit (-[1+ n ])) = refl
leafOf-ext lim ls ls′ q (aadd x y)        = refl
leafOf-ext lim ls ls′ q (asub x y)        = refl
leafOf-ext lim ls ls′ q (amul x y)        = refl
leafOf-ext lim ls ls′ q (adiv x y)        = refl
leafOf-ext lim ls ls′ q (amod x y)        = refl
leafOf-ext lim ls ls′ q (aneg x)          = refl
leafOf-ext lim ls ls′ q (acmp o x y)      = refl
leafOf-ext lim ls ls′ q (afcmp o x y)     = refl

chainOf-ext : ∀ {sh} lim (ls ls′ : ℕ → Maybe ℕ) → (∀ i → ls i ≡ ls′ i) → (e : MArithIR sh NInt) → chainOf lim ls e ≡ chainOf lim ls′ e
chainOf-ext lim ls ls′ q (aadd x y)    = cong₂ (snoc cadd) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (asub x y)    = cong₂ (snoc csub) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (amul x y)    = cong₂ (snoc cmul) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (adiv x y)    = cong₂ (snoc cdiv) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (amod x y)    = cong₂ (snoc crem) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (acmp o x y)  = cong₂ (snoc (ccmp o)) (chainOf-ext lim ls ls′ q x) (leafOf-ext lim ls ls′ q y)
chainOf-ext lim ls ls′ q (alit z)      = cong leafChain (leafOf-ext lim ls ls′ q (alit z))
chainOf-ext lim ls ls′ q (ainput p)    = cong leafChain (leafOf-ext lim ls ls′ q (ainput p))
chainOf-ext lim ls ls′ q (aneg x)      = cong leafChain (leafOf-ext lim ls ls′ q (aneg x))
chainOf-ext lim ls ls′ q (afcmp o x y) = cong leafChain (leafOf-ext lim ls ls′ q (afcmp o x y))

-- ★ a SigOp's chain, at two literal maps that agree at every operand position
chainSemL-ext : ∀ {A B} lim (ls ls′ : ℕ → Maybe ℕ) → (∀ i → ls i ≡ ls′ i) → (s : SigOpSem A B) → chainSemL lim ls s ≡ chainSemL lim ls′ s
chainSemL-ext lim ls ls′ q (blockV {n = NInt} e a b)   = chainOf-ext lim ls ls′ q e
chainSemL-ext lim ls ls′ q (blockV {n = NFloat} e a b) = refl
chainSemL-ext lim ls ls′ q (primV x)                    = refl
chainSemL-ext lim ls ls′ q ffiV                         = refl
chainSemL-ext lim ls ls′ q callsV                       = refl
chainSemL-ext lim ls ls′ q (emitsV b)                   = refl
chainSemL-ext lim ls ls′ q (haltsV b)                   = refl
