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
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List using ([]; _∷_; _++_)
open import Data.Bool.ListAction using (all)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Once.CCC.Machine.SMCore

-- ★ plan 0.159 C4: a loop form of a function (`Lower.ProgramV.vloops`) pushes words, and while any is pushed the stack
-- pointer is below the frame: such a function may reach no slot of it, neither for a name with no register nor for
-- the arguments of an op that is not in line, and it may call nothing that takes its arguments there. So it is taken
-- where its code, as emitted, does none of it.
frameless : AbstractInstr → Bool
frameless (instr-load (s-word (p-slot _)) _) = false
frameless (instr-load (s-addr-slot _) _)     = false
frameless (instr-store _ (p-slot _))         = false
frameless (instr-sigop _)                    = false
frameless instr-call-closure                 = false
frameless (instr-ctrl (c-call-fn _))         = false
{-# CATCHALL #-}
frameless _                                  = true

-- (D812 proofs) code that reaches the frame — not all `frameless` — holds an instruction that does: a fact `P` of each of
-- its instructions gives what one that reaches the frame gives (`SuspendedCallers.FunP.bufit`)
framed-in : ∀ {P : AbstractInstr → Set} {R : Set} → (∀ {i} → P i → frameless i ≡ false → R)
          → ∀ t → All P t → all frameless t ≡ false → R
framed-in f []      []       ()
framed-in {P} {R} f (i ∷ t) (p ∷ ps) e = go (frameless i) refl e
  where
    go : ∀ b → frameless i ≡ b → (b ∧ all frameless t) ≡ false → R
    go false q _  = f p q
    go true  q e′ = framed-in f t ps e′

-- …and code that reaches none: each instruction reaches none (`ImageBounds.rest-bare`)
frameless-all : ∀ t → all frameless t ≡ true → All (λ i → frameless i ≡ true) t
frameless-all []      _ = []
frameless-all (i ∷ t) e = go (frameless i) refl e
  where
    go : ∀ b → frameless i ≡ b → (b ∧ all frameless t) ≡ true → All (λ i → frameless i ≡ true) (i ∷ t)
    go true  q e′ = q ∷ frameless-all t e′

-- …and code around it
fr-++ˡ : ∀ t u → all frameless t ≡ false → all frameless (t ++ u) ≡ false
fr-++ˡ (i ∷ t) u e = go (frameless i) e
  where
    go : ∀ b → (b ∧ all frameless t) ≡ false → (b ∧ all frameless (t ++ u)) ≡ false
    go false _  = refl
    go true  e′ = fr-++ˡ t u e′

fr-if : ∀ b {t u} → all frameless t ≡ false → all frameless u ≡ false → all frameless (if b then t else u) ≡ false
fr-if true  p q = p
fr-if false p q = q

fr-++ʳ : ∀ t u → all frameless u ≡ false → all frameless (t ++ u) ≡ false
fr-++ʳ []      u e = e
fr-++ʳ (i ∷ t) u e = go (frameless i)
  where
    go : ∀ b → (b ∧ all frameless (t ++ u)) ≡ false
    go false = refl
    go true  = fr-++ʳ t u e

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
  instrᵇ cs h (instr-ctrl (c-pop d))         = regᵇ h d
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
