-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.RiscV64 — RiscV64 ArchSemantics instance
--
-- Wires the existing `Once.CCC.Target.RiscV64.Semantics` (clean
-- step / exec / run shape, RISC-V ISA Manual conformance) into the
-- portable `ArchSemantics` interface.
--
-- Concrete fields:
--   - Program      = List Instr  (from Once.CCC.Target.RiscV64.Syntax)
--   - State        = the existing record (regs, memory, pc, halted)
--   - initialState = RV.Semantics.initState
--   - run          = RV.Semantics.run  ← THE TRUST POINT.
--                    Reviewers verify each clause of `run` (which calls
--                    `step` → `execInstr`) against the RISC-V ISA Manual.
--   - observe      = read exit code from `a0` after halt.
--
-- Postulated:
--   - decode   : byte-encoding-of-Instr decoder.
------------------------------------------------------------------------

module Once.Adequacy.CPU.RiscV64 where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (if_then_else_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.Product.Base using (Σ; proj₁)
open import Data.Empty using (⊥-elim)
open import Data.String using (_≟_)
open import Relation.Nullary using (Dec; yes; no; isYes)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Data.String using (_==_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Data.Maybe
import Once.CCC.Target.RiscV64.File as RF
open import Data.String.Base using (String)
open import Data.Product.Base using (_×_)

open import Data.Unit.Base using (⊤)
open import Once.Spec.Trace using (Tr)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Target.Arch using (arch-numerics; riscv64)
open import Once.Arith.Backend.CallAnswer using (CallResolver; answer-at)
open import Once.Adequacy.CPU.Interface using (Byte; ArchSemantics)

import Once.CCC.Target.RiscV64.Semantics as RV

-- Plan 0.54 Phase B / Option 2: the emit-and-continue trace over the REAL
-- riscv64 machine (arith blocks dispatched, Pure ⇒ no event), instanced from
-- the arch-generic `Arith.Backend.RunTraceCore` exactly like x86-64. This
-- DERIVES `run-trace` from `RV.run`'s step semantics, replacing the old opaque
-- observable postulate with the real machine + three small named sub-gaps.
import Once.Arith.Backend.RiscV64.RunTrace as RT
open import Once.Adequacy.CPU.RiscV64.ABIMachine using (Callees)
open import Once.Adequacy.ArchCorrectness.ArithSimRiscV64 using (val-riscv64)

------------------------------------------------------------------------
-- run-trace-riscv64 — DERIVED (no longer an opaque observable postulate).
-- Its remaining ingredients are the SAME named gaps x86-64 carries:
--   * `val-riscv64`        — the concrete XInstr arith interpreter (DEFINED).
--   * `arith-env-riscv64`  — the arith-block table (label ↦ block × N),
--                            recoverable from the compiled program.
--   * `ev-riscv64`         — label→SigOp resolution (the inverse of the
--                            per-arch symbol lowering; correctness = conc-flat-sim).
------------------------------------------------------------------------

postulate
  ev-riscv64        : String → RV.State → List SigOpEvent
  -- plan 0.105: WHICH answering call a label is, and its argument — the same
  -- label→SigOp resolution boundary as `ev-riscv64` (the loaded binary's
  -- symbol table and argument decoding). The answer itself is DEFINED
  -- (`CallAnswer.answer-at`): the world's, at the binary's log.
  call-at-riscv64   : CallResolver RV.State

-- Plan 0.107: the arith blocks are IN THE FILE, so which block a symbol names is
-- a lookup, not a postulate (it was `arith-env-riscv64`).
block-env : List (String × RF.Payload) → String → Maybe RF.Payload
block-env []              _ = nothing
block-env ((s′ , p) ∷ bs) s = if s′ == s then just p else block-env bs s

-- Plan 0.129 B5: a symbol that is in the table is found.
block-env-hit : ∀ (bs : List (String × RF.Payload)) (s : String) → Any (λ x → proj₁ x ≡ s) bs
              → Σ _ (λ pl → block-env bs s ≡ just pl)
block-env-hit []              s ()
block-env-hit ((s′ , p) ∷ bs) s a = go (s′ ≟ s) a
  where
    go : (d : Dec (s′ ≡ s)) → Any (λ x → proj₁ x ≡ s) ((s′ , p) ∷ bs)
       → Σ _ (λ pl → (if isYes d then just p else block-env bs s) ≡ just pl)
    go (yes _)  _            = p , refl
    go (no ¬e)  (here e)  = ⊥-elim (¬e e)
    go (no _)   (there a) = block-env-hit bs s a

-- plan 0.123 α′ (f1): …and what is found is an entry under that symbol.
open import Data.Maybe.Properties using (just-injective)
open import Data.Product.Base using (proj₂)
block-env-sound : ∀ (bs : List (String × RF.Payload)) (s : String) {pl : RF.Payload} → block-env bs s ≡ just pl
                → Any (λ x → proj₁ x ≡ s × proj₂ x ≡ pl) bs
block-env-sound []              s ()
block-env-sound ((s′ , p) ∷ bs) s {pl} eq = go (s′ ≟ s) eq
  where
    go : (d : Dec (s′ ≡ s)) → (if isYes d then just p else block-env bs s) ≡ just pl
       → Any (λ x → proj₁ x ≡ s × proj₂ x ≡ pl) ((s′ , p) ∷ bs)
    go (yes e) eq′ = here (e , just-injective eq′)
    go (no _)  eq′ = there (block-env-sound bs s eq′)

-- D320: the binary's TRACE — the machine read off step by step (`RT.Run.δ`,
-- `MachineTrace`): no fuel, so a run that never calls again never arrives.
-- Plan 0.111 S2.3 (D769): at the implementation's callees too, threaded to the
-- call (`RT.Called`, `RT.ret-call-by`), not yet read.
run-trace-riscv64 : Interp → Callees → RF.Image → RV.State → Tr ⊤
run-trace-riscv64 ι cs P s =
  Machine.trace (RT.Called.RunBy.δ cs val-riscv64 (answer-at (arch-numerics riscv64) ι call-at-riscv64) ev-riscv64 (block-env (RF.Image.blocks P)) (RF.Image.code P)) ([] , s)

postulate
  -- The CPU's decoder (the ISA's encoding) — only ever used through
  -- `as-faithful`.
  decode-riscv64 : List Byte → Maybe RF.Image
  -- GNU `as` (RISC-V).
  assemble-riscv64 : String → List Byte
  -- THE TRUST POINT (plan 0.107): `as` does what it should.
  as-faithful-riscv64 : ∀ (F : RF.Image) → RF.AsmWF F
                      → decode-riscv64 (assemble-riscv64 (RF.print F)) ≡ just F

arch-semantics : ArchSemantics
arch-semantics = record
  { Program      = RF.Image
  ; State        = RV.State
  ; Callees      = Callees
  ; initialState = λ P → RV.initStateAt (Data.Maybe.fromMaybe 0 (RF.Image.entry P))
  ; run          = λ P → RV.run (RF.Image.code P)
  ; run-trace    = run-trace-riscv64
  ; decode       = decode-riscv64
  ; assemble     = assemble-riscv64
  ; File         = RF.Image
  ; print        = RF.print
  ; program      = λ F → F
  ; AsmWF        = RF.AsmWF
  ; as-faithful  = as-faithful-riscv64
  }
