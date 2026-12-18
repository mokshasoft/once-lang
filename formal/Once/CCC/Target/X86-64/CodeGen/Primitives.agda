-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.CodeGen.Primitives
--
-- Plan 0.30 cleanup: the per-SigOp and per-primitive-constant code
-- emitters used by the LIVE backend (`AbstractToX86` delegates to these
-- for `instr-sigop` / `instr-load-const`). Extracted out of the legacy
-- `CodeGen.Compile` (the dead `compile-ir` path) so the live path no
-- longer imports that module — a prerequisite for retiring `compile-ir`
-- once the correctness proofs are re-based onto `ir-to-trace`.
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.CodeGen.Primitives where

open import Data.Nat.Base using (ℕ)
import Data.Nat
open import Data.Bool.Base using (if_then_else_)
open import Data.List.Base using ([]; _∷_; length)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Once.CCC.Target.X86-64.Syntax
  using (reg; imm; mov; clr; Instr; call-sym; Program)
open import Once.Target.X86-64.PhysReg using (Reg)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Spec.Name using (CanonicalName)
open import Once.Type using (FitsInReg; fits-int; fits-float)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Float.Word using (round)
import Once.Spec.Word as OnceWord
module IntW = OnceWord.Width 64
  using (fromℤ)
open import Once.Semantics.Machine using (LitPayload)

------------------------------------------------------------------------
-- Plan 0.11: SigOp call by symbolic name.
------------------------------------------------------------------------
compile-sigOp : CanonicalName → Program
compile-sigOp name = call-sym (once-symbol-path name) ∷ []

compile-sigOp-size : CanonicalName → ℕ
compile-sigOp-size _ = 1

compile-sigOp-length : ∀ (name : CanonicalName) → length (compile-sigOp name) ≡ compile-sigOp-size name
compile-sigOp-length _ = refl

------------------------------------------------------------------------
-- Plan 0.11: const literal codegen. `FitsInReg` evidence dispatches;
-- each register-fittable primitive emits its immediate-load.
------------------------------------------------------------------------
-- Plan 0.73 (D113): the argument is the literal's PAYLOAD, not its denotation.
-- At `Int` those coincide (the pattern is width-free); at `Float` the payload
-- is the source dyadic and this is where it becomes bits.
compile-const : ∀ {A} → Reg → (p : FitsInReg A) → LitPayload p → Program   -- D527: into a given register
-- D115: an `Int` literal's payload is a `ℤ` (source syntax), so the emitter
-- MATERIALISES it at this target's width — two's complement, 64 bits. Exactly
-- what the float case beside it does with `round`; before D115 the int case
-- could skip this only because literals were never negative.
compile-const R fits-int   n = constW R (IntW.fromℤ n) ∷ []
  where
    -- (D812, arm 1 list-sum A) the word 0 by the zeroing idiom (`clr`, `xorl`), as the hand's `sumL`
    constW : Reg → ℕ → Instr
    constW R w = if w Data.Nat.≡ᵇ 0 then clr R else mov (reg R) (imm w)
-- D079 (2026-08-03): a float CONSTANT is a 64-bit pattern, so it loads as
-- an ordinary immediate (gas promotes `movq $big` to `movabs`) — no FPU
-- needed. Was `ud2`, which made the machines diverge on this route.
compile-const R fits-float v = mov (reg R) (imm (round binary64 v)) ∷ []

compile-const-size : ∀ {A} → FitsInReg A → ℕ
compile-const-size fits-int   = 1
compile-const-size fits-float = 1

compile-const-length : ∀ {A} (R : Reg) (p : FitsInReg A) (v : LitPayload p) →
                        length (compile-const R p v) ≡ compile-const-size p
compile-const-length _ fits-int   _ = refl
compile-const-length _ fits-float _ = refl
