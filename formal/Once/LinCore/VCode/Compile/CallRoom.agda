-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.CallRoom — plan 0.159 step 4a: ★ A SIGOP CALLED BY A FUNCTION THAT PUSHES ASKS FOR ITS ROOM.
-- A function's entry checks the stack its code may take, a walk's pushes excepted: each push asks for its own word
-- (`c-push`). So with words pushed a SigOp the emitter CALLS (one it does not compute in line, `Emit.quiet`: x86's divide
-- with an operand in a slot) had no room checked for its code's words, and near the memory's end wrote them over the
-- heap. Here a check (`vroom`) of that many words goes before it (`roomFn`). A function that pushes nothing, and a
-- SigOp in line, are as they were.
--
-- A walk's SigOps are the compiler's own (`CoreOpt.Normalise.pureSig`), their words known here (`StackDepth.sigop-need`
-- reads an external's room alone from the callee's name). The simulation holds wherever a check is put
-- (`Passes.Sunk.Sk`'s `room`), and that one is where it is owed is decided on the code emitted (`PushCheck`).
--
-- ★ …AND A RECURSION WITH A FRAME ASKS BEFORE IT CALLS ITSELF (D930). Its entry's check covers the words it keeps and
-- the return address, not the frame register it saves across the call (`Emit.viaF`) nor the frame the callee takes
-- before the callee's own check: `2 + frame` words, asked for here, right before the call. Without it the callee's
-- frame lay over the heap near the memory's end, and the callee's check, a difference of addresses below zero, passed.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _<ᵇ_; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Compile.CallRoom (fmt : TargetNum) (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Once.CCC.Codegen.StackDepth using (sigop-need)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Emit fmt using (module Emit; module EmitAt)
open Emit ldConst k ro using (quiet; pushesF; usesF)
open EmitAt ldConst k ro (λ _ → k) using (colOf; regFramed; module Prog)
-- (a frame as rounded for an external call: at least the one the function has if it is free)
open Prog (λ _ → false) using (frOf)

-- a SigOp's words, where it is called, `p` the instruction before it
words : List ℕ → (ℕ → Bool) → Maybe (VIns ℕ) → VCode ℕ → Sig → Maybe ℕ
words us reg p c s = if quiet us reg p c then nothing else just (sigop-need (λ _ → 0) (Sig.info s))

-- …owed a check before the code `c` (`o`: the words of the function's call of itself). A literal stays next to the SigOp it is made for (the allocator gives the pair's
-- literal no register of its own, `Emit.quietL`), so the check goes before the two
owed : Maybe ℕ → List ℕ → (ℕ → Bool) → Maybe (VIns ℕ) → VCode ℕ → Maybe ℕ
owed o us reg p                 (vlit d v ⨾ (vop s as rs ⨾ c)) = words us reg (just (vlit d v)) (vop s as rs ⨾ c) s
owed o us reg (just (vlit d v)) (vop s as rs ⨾ c)              = nothing
{-# CATCHALL #-}
owed o us reg p                 (vop s as rs ⨾ c)              = words us reg p (vop s as rs ⨾ c) s
owed o us reg p                 (vcallt f as rs ⨾ c)           = o
{-# CATCHALL #-}
owed o us reg p                 c                              = nothing

-- the check, if one is owed
before : Maybe ℕ → VCode ℕ → VCode ℕ
before nothing  c = c
before (just n) c = vroom n ⨾ c

roomC : Maybe ℕ → List ℕ → (ℕ → Bool) → Maybe (VIns ℕ) → VCode ℕ → VCode ℕ
roomC o us reg p (i ⨾ c)             = before (owed o us reg p (i ⨾ c)) (i ⨾ roomC o us reg (just i) c)
roomC o us reg p (jmp l as)          = jmp l as
roomC o us reg p (brt t l₀ a₀ l₁ a₁) = brt t l₀ a₀ l₁ a₁
roomC o us reg p (ret xs)            = ret xs
roomC o us reg p leave               = leave

-- …in a function that pushes
roomIf : Bool → Maybe ℕ → List ℕ → (ℕ → Bool) → VCode ℕ → VCode ℕ
roomIf true  o us reg c = roomC o us reg nothing c
roomIf false o us reg c = c

roomBk : Bool → Maybe ℕ → List ℕ → (ℕ → Bool) → VBlock ℕ → VBlock ℕ
roomBk b o us reg (vblock ps c) = vblock ps (roomIf b o us reg c)

-- (the function's facts arguments, so each is computed once)
roomAt : Bool → Maybe ℕ → List ℕ → (ℕ → ℕ) → VFun ℕ → VFun ℕ
roomAt b o us col f = record f { entry = roomIf b o us (λ n → col n <ᵇ k) (VFun.entry f) ; blocks = map (roomBk b o us (λ n → col n <ᵇ k)) (VFun.blocks f) }

-- the words a call of itself takes before the callee asks: the saved frame register, the return address, the frame
selfRoom : Bool → ℕ → Maybe ℕ
selfRoom true  fr = just (2 + fr)
selfRoom false fr = nothing

-- ★ a function
roomFn : VFun ℕ → VFun ℕ
roomFn f = roomAt (pushesF f) (selfRoom (regFramed f) (frOf f)) (usesF f) (colOf f) f
