-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.X86-32 — X86-32 ArchSemantics instance
--
-- Same pattern as RiscV64 / X86-64: wires the simple-shape semantics
-- into the portable `ArchSemantics` interface. Trust point is the
-- body of `X86-32.Semantics.execInstr`.
------------------------------------------------------------------------

module Once.Adequacy.CPU.X86-32 where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.String.Base using (String)
open import Data.Product.Base using (_×_)

open import Data.Unit.Base using (⊤)
open import Once.Spec.Trace using (Tr)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Target.Arch using (arch-numerics; x86-32)
open import Once.Adequacy.CPU.Interface using (Byte; ArchSemantics)

import Data.Maybe
import Once.CCC.Target.X86-32.Semantics as X32
import Once.CCC.Target.X86-32.File as RF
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

-- Plan 0.54 Phase B / Option 2: the emit-and-continue trace over the REAL
-- x86-32 machine, instanced from `Arith.Backend.RunTraceCore` like x86-64/riscv64.
-- DERIVES `run-trace` from `X32.run`'s step semantics, replacing the old opaque
-- observable postulate with the real machine + three small named sub-gaps.
import Once.Arith.Backend.X86-32.RunTrace as RT
open import Once.Adequacy.CPU.X86-32.ABIMachine using (Callees; machine)
open import Once.Target.X86-32.ABI using (fastcall-i386)
import Once.Adequacy.CPU.Observed as Observed
open import Once.Adequacy.ArchCorrectness.ArithSimX86-32 using (val-x86-32)

------------------------------------------------------------------------
-- run-trace-x86-32 — DERIVED (no longer an opaque observable postulate). Its
-- remaining ingredients are the SAME named gaps x86-64/riscv64 carry:
--   * `val-x86-32`        — the concrete XInstr arith interpreter (DEFINED).
--   * `block-env`        — the arith-block table, read off the file (plan 0.107).
--   * `ev-x86-32`  — what is observed of a call (DEFINED, plan 0.111).
------------------------------------------------------------------------

-- Plan 0.111 S4 (b): WHAT IS OBSERVED OF A CALL is defined (it was a postulate): the
-- operation the symbol names in the implementation's signature, at the argument the
-- machine holds (`CPU.Observed`).
ev-x86-32 : Callees → String → X32.State → List SigOpEvent
ev-x86-32 = Observed.observed machine fastcall-i386

-- Plan 0.105: at the world `ι` the binary runs in — its external calls are
-- answered by `ι`, and the answer lands in the return register.
-- Plan 0.107: the arith blocks are IN THE FILE, so which block a symbol names is
-- a lookup, not a postulate (it was `arith-env-x86-32`).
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
-- Plan 0.111 S3b (D769): an external call is the implementation's callee's
-- (`RT.ret-call-by`); the world `ι` is read by no step.
run-trace-x86-32 : Interp → Callees → RF.Image → X32.State → Tr ⊤
run-trace-x86-32 ι cs P s =
  Machine.trace (RT.Run.δ val-x86-32 (RT.ret-call-by cs) (ev-x86-32 cs) (block-env (RF.Image.blocks P)) (RF.Image.code P)) ([] , s)

postulate
  decode-x86-32 : List Byte → Maybe RF.Image
  -- GNU `as --target=x86-32` trust point; removed by B1.
  assemble-x86-32 : String → List Byte
  -- THE TRUST POINT (plan 0.107): `as` does what it should.
  as-faithful-x86-32 : ∀ (F : RF.Image) → RF.AsmWF F
                  → decode-x86-32 (assemble-x86-32 (RF.print F)) ≡ just F

arch-semantics : ArchSemantics
arch-semantics = record
  { Program      = RF.Image
  ; State        = X32.State
  ; Callees      = Callees
  ; initialState = λ P → X32.initStateAt (Data.Maybe.fromMaybe 0 (RF.Image.entry P))
  ; run          = λ P → X32.run (RF.Image.code P)
  ; run-trace    = run-trace-x86-32
  ; decode       = decode-x86-32
  ; assemble     = assemble-x86-32
  ; File         = RF.Image
  ; print        = RF.print
  ; program      = λ F → F
  ; AsmWF        = RF.AsmWF
  ; as-faithful  = as-faithful-x86-32
  }
