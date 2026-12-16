-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Reads — plan 0.159 T3b S5 (D768; docs/design/t3b/design.md §4.2):
-- how often a cons layer's normal form reads the list's head (`v0`) and its folded tail (`v1`).
--
-- A read is a variable's occurrence. An arith block reads what its body's inputs select from its
-- operand (`ainput π`: the component at `π`, as often as the body names it), so a block that drops
-- or repeats a component is counted as it computes. A normal form is a tree the normaliser may have
-- built by copying, so the count is fuelled as the normaliser is (`CoreOpt.Normalise.Fuelled`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Reads (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Product using (_×_; _,_)
open import Once.SigOp.Info using (SigOpSem; blockV; module SigOpInfo)
open import Once.Arith.Machine.IR using (MArithIR; alit; aflit; ainput; aadd; asub; amul; adiv; amod; aneg; ai2f; acmp; afcmp)
open import Once.Arith.Machine.Shape using (Path; go-fst; go-snd)
open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.CoreOpt.Normalise fmt using (Fuelled; give; unread; bindF; tick; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op; sv-in; sv-cond; sv-app;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct)

-- the head's reads, the tail's
Reads : Set
Reads = ℕ × ℕ

-- the operand's component at a path (the whole of it, where its structure is not known)
component : ∀ {sh n} → Path sh n → SV → SV
component (go-fst π) (sv-pair a _) = component π a
component (go-snd π) (sv-pair _ b) = component π b
{-# CATCHALL #-}
component _ x = x

-- two parts' reads
both : Fuelled Reads → Fuelled Reads → Fuelled Reads
both m m′ = bindF m λ (h , t) → bindF m′ λ (h′ , t′) → give (h + h′ , t + t′)

mutual
  -- ★ the reads of a normal form, by depth and budget (as `CoreOpt.Normalise.nf`)
  reads : ℕ → SV → Fuelled Reads
  reads zero    v = unread
  reads (suc d) v = tick (readsOf d v)

  readsOf : ℕ → SV → Fuelled Reads
  readsOf d sv-unit                = give (0 , 0)
  readsOf d (sv-pair a b)          = both (reads d a) (reads d b)
  readsOf d (sv-inl a)             = reads d a
  readsOf d (sv-inr b)             = reads d b
  readsOf d (sv-var zero)          = give (1 , 0)
  readsOf d (sv-var (suc zero))    = give (0 , 1)
  readsOf d (sv-var (suc (suc _))) = give (0 , 0)
  readsOf d sv-hidden              = give (0 , 0)
  readsOf d (sv-lit _)             = give (0 , 0)
  readsOf d (sv-op s x)            = opReads d (SigOpInfo.sem (Sig.info s)) x
  readsOf d (sv-lam1 _ _ c)        = reads d c
  readsOf d (sv-lamω _ _ c)        = reads d c
  readsOf d (sv-lamωᶜ _ _ c)       = reads d c
  readsOf d (sv-ct c)              = reads d c
  readsOf d (sv-in c)              = reads d c
  readsOf d (sv-cond c a b)        = both (reads d c) (both (reads d a) (reads d b))
  readsOf d (sv-app k a)           = both (reads d (sv-var k)) (reads d a)

  opReads : ∀ {A B} → ℕ → SigOpSem A B → SV → Fuelled Reads
  opReads d (blockV e _ _) x = blockReads d e x
  {-# CATCHALL #-}
  opReads d _ x = reads d x

  -- a block's body's
  blockReads : ∀ {sh n} → ℕ → MArithIR sh n → SV → Fuelled Reads
  blockReads d (alit _)      x = give (0 , 0)
  blockReads d (aflit _)     x = give (0 , 0)
  blockReads d (ainput π)    x = reads d (component π x)
  blockReads d (aadd a b)    x = both (blockReads d a x) (blockReads d b x)
  blockReads d (asub a b)    x = both (blockReads d a x) (blockReads d b x)
  blockReads d (amul a b)    x = both (blockReads d a x) (blockReads d b x)
  blockReads d (adiv a b)    x = both (blockReads d a x) (blockReads d b x)
  blockReads d (amod a b)    x = both (blockReads d a x) (blockReads d b x)
  blockReads d (aneg a)      x = blockReads d a x
  blockReads d (ai2f a)      x = blockReads d a x
  blockReads d (acmp _ a b)  x = both (blockReads d a x) (blockReads d b x)
  blockReads d (afcmp _ a b) x = both (blockReads d a x) (blockReads d b x)
