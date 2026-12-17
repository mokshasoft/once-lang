-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.Bounds — plan 0.159 C12.4 (2026-12-17): THE BOUNDS CHECKED ON THE CODE THEY GAVE.
--
-- `Compile.High` finds for each function how many registers it writes, from the first, with those it calls; a name live
-- across its call sits above them. Here that is read off the emitted program, one walk: each instruction writes below
-- its function's bound and calls only functions of a bound no larger. `High.progH` emits at the bounds found only when
-- this holds, so the proof (`VCode.Emit.BoundsHeld`) needs nothing of how they were found.
--
-- A bound of `k` or more says nothing (names have the first `k` registers): a closure's, main's, every function's when
-- the check fails.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.LinCore.VCode.Compile.Bounds where

open import Data.Nat using (ℕ; _<ᵇ_; _≤ᵇ_)
open import Data.Bool using (Bool; true; _∧_; _∨_)
open import Data.List using ([]; _∷_)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Once.CCC.Machine.SMCore

module Held (H : CanonicalName → ℕ) (k : ℕ) where
  -- a function's bound, by its entry
  boundE : EntryId → ℕ
  boundE (e-fn g)    = H g
  boundE (e-thunk _) = k

  regᵇ : ℕ → AbstractReg → Bool
  regᵇ h (Gp i) = i <ᵇ h
  {-# CATCHALL #-}
  regᵇ h _      = true

  -- what the instruction writes and whom it calls, within `h` (`cs`: the registers a SigOp's call may change)
  instrᵇ : ℕ → ℕ → AbstractInstr → Bool
  instrᵇ cs h (instr-load _ r)               = regᵇ h r
  instrᵇ cs h (instr-sigop _)                = cs ≤ᵇ h
  instrᵇ cs h (instr-alloc-heap r _)         = regᵇ h r
  instrᵇ cs h (instr-reg-op (r-bit d))       = regᵇ h d
  instrᵇ cs h (instr-reg-op (r-sigop _ _ d)) = regᵇ h d
  instrᵇ cs h (instr-list (l-take d _))      = regᵇ h d
  instrᵇ cs h (instr-list (l-bump d _))      = regᵇ h d
  instrᵇ cs h (instr-list (l-bumpt d _))     = regᵇ h d
  instrᵇ cs h (instr-ctrl (c-call-fn g))     = H g ≤ᵇ h
  instrᵇ cs h (instr-ctrl (c-call-top g))    = H g ≤ᵇ h
  instrᵇ cs h instr-call-closure             = k ≤ᵇ h
  {-# CATCHALL #-}
  instrᵇ cs h _                              = true

  -- the bound of the function an instruction is in: the entry's own from its entry on, else the one walked
  enter : ℕ → AbstractInstr → ℕ
  enter h (instr-ctrl (c-entry e b)) = boundE e
  {-# CATCHALL #-}
  enter h _                          = h

  -- ★ the walk: `h` the bound of the function walked
  heldT : ℕ → ℕ → AbstractTrace → Bool
  heldT cs h []      = true
  heldT cs h (i ∷ t) = ((k ≤ᵇ enter h i) ∨ instrᵇ cs (enter h i) i) ∧ heldT cs (enter h i) t
