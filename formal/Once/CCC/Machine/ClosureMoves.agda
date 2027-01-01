-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.ClosureMoves — D924: WHERE A SAVED CLOSURE IS STILL IN ITS REGISTER, read off an image.
--
-- A target may keep the closure pointer in a scratch register from its save to the call only (`RegRoles.clos-on` false:
-- x86-32's `edx`). A walk of the image's instructions: the save puts it there, a load or a store (the call's arguments'
-- moves) keeps it, past anything else nothing is known.
--
--   * `closOK?`: in an image each closure call is reached with it known. Decided on the image, as the push tables are
--     (`Codegen.PushCheck.pushOK?`);
--   * a target's proof carries it along a run (`FlatCore.ZfArrive.clos-arrive`, `FlatCore.EventEngine.ClosAt`).
------------------------------------------------------------------------

module Once.CCC.Machine.ClosureMoves where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.List.Base using ([]; _∷_)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; instr-load; instr-store; instr-save-closure-reg; instr-call-closure)

-- the call's moves
data MoveI : AbstractInstr → Set where
  mv-load  : ∀ s r → MoveI (instr-load s r)
  mv-store : ∀ r p → MoveI (instr-store r p)

-- ★ whether it is known past an instruction
past : Bool → AbstractInstr → Bool
past z instr-save-closure-reg = true
past z (instr-load s r)       = z
past z (instr-store r p)      = z
{-# CATCHALL #-}
past z _                      = false

-- past an instruction it is known: the save, or a move where it was
data Saved (z : Bool) : AbstractInstr → Set where
  sv-save : Saved z instr-save-closure-reg
  sv-move : ∀ {i} → MoveI i → z ≡ true → Saved z i

saved : ∀ z i → past z i ≡ true → Saved z i
saved z instr-save-closure-reg e = sv-save
saved z (instr-load s r)       e = sv-move (mv-load s r) e
saved z (instr-store r p)      e = sv-move (mv-store r p) e

-- what is known at a position of an image
known-at : Bool → AbstractTrace → ℕ → Bool
known-at z t       zero    = z
known-at z []      (suc p) = false
known-at z (i ∷ t) (suc p) = known-at (past z i) t p

------------------------------------------------------------------------
-- ★ THE GUARD
------------------------------------------------------------------------
callOK : Bool → AbstractInstr → Bool
callOK z instr-call-closure = z
{-# CATCHALL #-}
callOK z _                  = true

guardOK : Bool → AbstractTrace → Bool
guardOK z []      = true
guardOK z (i ∷ t) = callOK z i ∧ guardOK (past z i) t

closOK? : AbstractTrace → Bool
closOK? = guardOK false
