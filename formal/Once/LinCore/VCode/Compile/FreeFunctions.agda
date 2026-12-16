-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.FreeFunctions — WHICH FUNCTIONS REACH NO EXTERNAL
-- CALL (plan 0.111, the user 2026-12-11). Only an external call needs the stack
-- pointer aligned (`Spec.ABI.Asks`), so only the frames of functions from which
-- one is reachable are rounded (`Emit.Prog.frOf`). A FREE function makes no
-- external call (internal SigOps, arithmetic, are fine) and no closure call
-- (its code is not known), and directly calls only free functions; `main`, which
-- the Host starts aligned, is never free.
--
-- Freeness is by NAME, as calls are: every function of a name must qualify.
-- `freeSet` starts from every function but `main` and drops, until nothing
-- changes, those whose code does not qualify against the set so far (the
-- greatest such set). Then it CHECKS the set (`valid`); if the check fails it
-- takes no function as free, which is the rounding of every frame. The proofs
-- read the check only (`valid-freeSet`), never the search.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.FreeFunctions (fmt : TargetNum) where

open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; filterᵇ; map; length)
open import Data.Bool.ListAction using (all; any)
open import Data.Nat.Base using (ℕ; zero; suc)
import Data.Nat.Base
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk; _≡ᵇᴱ_)
open import Once.Spec.Name using (CanonicalName; canonical)
open import Agda.Builtin.String using (String; primStringEquality)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; SigOpSem; sigop-owner; External; ext-ffi; ext-calls; ext-emits; ext-halts)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
  using (VFun; module VFun; VBlock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave; vop; vcall; vcallt; vcallc)

-- an internal SigOp (computed by the compiler's code, no call out)
isInj₁ : ∀ {A B : Set} → A ⊎ B → Bool
isInj₁ (inj₁ _) = true
isInj₁ (inj₂ _) = false

internal? : ∀ {A B} → SigOpInfo A B → Bool
internal? si = isInj₁ (sigop-owner (SigOpInfo.sem si))

-- an external one is not internal
external-not-internal : ∀ {A B} {s : SigOpSem A B} → External s → isInj₁ (sigop-owner s) ≡ false
external-not-internal ext-ffi   = refl
external-not-internal ext-calls = refl
external-not-internal ext-emits = refl
external-not-internal ext-halts = refl

-- an instruction a free function may hold, against a set of free names
freeV : (EntryId → Bool) → VIns ℕ → Bool
freeV S (vop s _ _)        = internal? (Sig.info s)
freeV S (vcall g _ _)      = S (e-fn g)
freeV S (vcallt g _ _)     = S (e-fn g)
freeV S (vcallc _ _ _ _)   = false
{-# CATCHALL #-}
freeV S _                  = true

freeC : (EntryId → Bool) → VCode ℕ → Bool
freeC S (i ⨾ c)             = freeV S i ∧ freeC S c
freeC S (jmp _ _)           = true
freeC S (brt _ _ _ _ _)     = true
freeC S (ret _)             = true
freeC S leave               = true

freeF : (EntryId → Bool) → VFun ℕ → Bool
freeF S f = freeC S (VFun.entry f) ∧ all (λ b → freeC S (VBlock.body b)) (VFun.blocks f)

-- ★ the check: main is not free, and every function of a free name qualifies
valid : (EntryId → Bool) → VFun ℕ → List (VFun ℕ) → Bool
valid S mainF fs = not (S (VFun.name mainF)) ∧ all (λ f → not (S (VFun.name f)) ∨ freeF S f) (mainF ∷ fs)

-- (names compared by the strings' primitive equality, a Bool: the search and the set need no proof of it,
-- only `valid`'s result is proved, by computation. The decided `_≡ᵇᴱ_` built a proof per character: the
-- search was 52% of the seL4 caps image's compile, 2026-12-14)
eqStrs : List String → List String → Bool
eqStrs []       []       = true
eqStrs (p ∷ ps) (q ∷ qs) = primStringEquality p q ∧ eqStrs ps qs
eqStrs []       (q ∷ qs) = false
eqStrs (p ∷ ps) []       = false

eqName : EntryId → EntryId → Bool
eqName (e-fn (canonical ps)) (e-fn (canonical qs)) = eqStrs ps qs
eqName (e-thunk a)           (e-thunk b)           = e-thunk a ≡ᵇᴱ e-thunk b
eqName (e-fn f)              (e-thunk b)           = false
eqName (e-thunk a)           (e-fn g)              = false

-- a name in a list
mem : List EntryId → EntryId → Bool
mem xs x = any (eqName x) xs

-- the search: drop the names some function of which does not qualify, until a round drops none
-- (at most as often as there are functions). A round names the functions that fail once, then
-- filters by that list (not a scan of every function per name: the search was cubic in the
-- function count, 12x the whole compile of `monoid-and`). Only the check is proved
-- (`valid-freeSet`), so the search's shape is free; a round only drops names, so an unchanged
-- length is the fixpoint and the set is the one the full count of rounds gives.
private
  step : VFun ℕ → List (VFun ℕ) → List EntryId → List EntryId
  step mainF fs L = filterᵇ (λ x → not (mem (map VFun.name (filterᵇ (λ f → not (freeF (mem L) f)) (mainF ∷ fs))) x)) L

  iter : ℕ → VFun ℕ → List (VFun ℕ) → List EntryId → List EntryId

  -- (the round's result, against the list it came from)
  iterNext : ℕ → VFun ℕ → List (VFun ℕ) → List EntryId → List EntryId → List EntryId
  iterNext n mainF fs L L′ = if length L′ Data.Nat.Base.≡ᵇ length L then L else iter n mainF fs L′

  iter zero    mainF fs L = L
  iter (suc n) mainF fs L = iterNext n mainF fs L (step mainF fs L)

  -- (the search's names: a function's argument where used, so computed once)
  candidateL : VFun ℕ → List (VFun ℕ) → List EntryId
  candidateL mainF fs = iter (suc (length fs)) mainF fs (filterᵇ (λ x → not (eqName x (VFun.name mainF))) (map VFun.name fs))

  candidate : VFun ℕ → List (VFun ℕ) → EntryId → Bool
  candidate mainF fs = mem (candidateL mainF fs)

  none : EntryId → Bool
  none _ = false

  pick : Bool → (EntryId → Bool) → EntryId → Bool
  pick true  S = S
  pick false S = none

  freeOf : VFun ℕ → List (VFun ℕ) → (EntryId → Bool) → EntryId → Bool
  freeOf mainF fs S = pick (valid S mainF fs) S

-- ★ the free names: the search's, if they check
freeSet : VFun ℕ → List (VFun ℕ) → EntryId → Bool
freeSet mainF fs = freeOf mainF fs (mem (candidateL mainF fs))

private
  -- no name free: every function qualifies vacuously
  none-all : ∀ (fs : List (VFun ℕ)) → all (λ f → not (none (VFun.name f)) ∨ freeF none f) fs ≡ true
  none-all []       = refl
  none-all (f ∷ fs) = none-all fs

  picked : ∀ mainF fs (S : EntryId → Bool) b → valid S mainF fs ≡ b → valid (pick b S) mainF fs ≡ true
  picked mainF fs S true  e = e
  picked mainF fs S false e = none-all fs

-- ★★ the set checks
valid-freeSet : ∀ mainF fs → valid (freeSet mainF fs) mainF fs ≡ true
valid-freeSet mainF fs = picked mainF fs (mem (candidateL mainF fs)) (valid (mem (candidateL mainF fs)) mainF fs) refl
