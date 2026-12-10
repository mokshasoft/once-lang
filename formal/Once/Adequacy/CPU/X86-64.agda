-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CPU.X86-64 — X86-64 ArchSemantics instance
--
-- Wires `Once.CCC.Target.X86-64.Semantics` (clean step / exec / run
-- shape, restored from history) into the portable `ArchSemantics`
-- interface.
--
-- Concrete fields (real ISA semantics):
--   - Program      = List Instr  (from Once.CCC.Target.X86-64.Syntax)
--   - State        = the existing record (regs, memory, flags, pc, halted)
--   - initialState = X86-64.Semantics.initState
--   - run          = X86-64.Semantics.run  ← THE TRUST POINT.
--                    Reviewers verify each clause of `execInstr` against
--                    the Intel SDM.
--
-- Postulated bridges (will be discharged):
--   - observe  : Maybe State → Behavior   (waiting for `Behavior`)
--   - decode   : List Byte → Maybe Program (byte-encoding of Instr)
--
-- DirectSimulation remains the lower-level proof tool used to discharge
-- arch-specific lemmas about `run`.
------------------------------------------------------------------------

module Once.Adequacy.CPU.X86-64 where

open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe using (Maybe)
open import Data.String.Base using (String)
open import Data.Nat.Base using (ℕ)
import Data.Nat as ℕ
open import Data.Product.Base using (_×_)

open import Data.Unit.Base using (⊤)
open import Once.Spec.Trace using (Tr)
open import Once.Adequacy.MachineTrace using (module Machine)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.Target.Arch using (arch-numerics; x86-64)
open import Once.Arith.Backend.CallAnswer using (CallResolver; answer-at)
open import Once.Adequacy.CPU.Interface using (Byte; ArchSemantics)

import Data.Maybe
import Once.CCC.Target.X86-64.Semantics as X64
import Once.CCC.Target.X86-64.File as RF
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
-- x86-64 machine (arith blocks dispatched, Pure ⇒ no event), instanced from
-- the arch-generic `Arith.Backend.RunTraceCore`. This DERIVES `run-trace` from
-- `X64.run`'s step semantics, replacing the old opaque observable postulate.
open import Once.Arith.Backend.XInstr.Syntax as XI
import Once.Float.Word as FA
open import Once.Arith.CmpOp using (cmp-bit; fcmp-bit)
open import Once.Float.Word using (round)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Target.X86-64.PhysReg using (Reg; rsp; rdi)
open import Once.Arith.Backend.X86-64.Emit using (arith-reg)
open import Once.Arith.Machine.Shape using (InputPath; flat-addr)
import Once.Arith.Backend.X86-64.RunTrace as RT
open import Once.Adequacy.CPU.X86-64.ABIMachine using (Callees)
open X64 using (State; readReg; readMem)
open X64.State using (regs; memory)
import Once.Spec.Word as OnceWord
import Once.Word as OnceWordL
module W = OnceWord.Word64
  using (_%ˢ_; _/ˢ_; _⊕_; _⊖_; _⊗_; fromℤ; toℤ; ⊝_)
module WL = OnceWordL.WidthLaws 64
  using (sdiv2ᵏ; shlᵂ)
open import Data.Nat.Base using (_*_)
open import Data.Maybe using (just; nothing)

------------------------------------------------------------------------
-- run-trace-x86-64 — DERIVED (no longer an opaque observable postulate).
-- It is the trace of `RunTraceMachine`'s step view at the x86-64 telescope; its remaining
-- ingredients are the named gaps below — smaller and more honest than the
-- monolithic observable they replace:
--   * `val-x86-64`        — the concrete XInstr arith interpreter (step 4:
--                           the real per-XInstr semantics over `State`).
--   * `arith-env-x86-64`  — the arith-block table (which `once_arith.block.*`
--                           label ↦ which block), extracted from the program
--                           (step 4: derive from `prog`'s emitted blocks).
--   * `ev-x86-64`         — label→SigOp resolution: the honest boundary axiom.
------------------------------------------------------------------------

-- ── val-x86-64 — the concrete XInstr arith interpreter (Plan 0.54 rung B / B2.2).
-- DEFINED (was a postulate). Mirrors `exec-xinstr` (Arith.Backend.Correct, over
-- ArithAbsState) onto the REAL `X64.State`: registers via `readReg`, spill/reload
-- via `readMem` at `rsp − 8·(slot+1)`, arg-load by chasing the InputPath from
-- `rdi` through memory (Fst = +0, Snd = +8, matching CCC's pair layout). The
-- word ops are `Word64` — the SAME width `block-semM` uses (`X64.Word = W.Word = ℕ`),
-- so the value bridge `val = semM` (B2.3) is stated at one width.
-- `val i s r` is the value written to register `r` by `i`; `step-of` only reads
-- it at `r ∈ writes i`, so single-target instructions ignore `r`.
-- Exposed (not private): `scratch-addr` / `path-load` are the memory addresses
-- `val` reads, so the concrete↔abstract R-scratch / R-input correspondences
-- (B2.3) are stated against exactly them.
rd : State → XReg → X64.Word
rd s x = readReg (regs s) (arith-reg x)

def : Maybe X64.Word → X64.Word
def (just w) = w
def nothing  = 0

-- Scratch slots live at `8·slot(%rsp)` — ADDITIVE from the reserved frame base
-- (the post-prologue rsp), exactly like riscv64/x86-32's `8·slot(sp)`. Both
-- stacks grow downward (prologue `sub rsp, 8N`); addressing UP from the lowered
-- rsp keeps every slot inside the reserved frame [rsp, rsp+8N) and makes the
-- slot→address map unconditionally injective (see `sa-inj`, no frontier needed).
scratch-addr : State → XScratch → X64.Word
scratch-addr s sc = readReg (regs s) rsp ℕ.+ (8 * XScratch.slot sc)

-- D391: a leaf of the flat input (D381) is ONE word at its offset `k` from the
-- input pointer (`Shape.flat-addr`).
-- D396: the empty path is the input itself, register-resident (`movq %rdi, …`)
path-load : State → InputPath → ℕ → X64.Word
path-load s []      k = readReg (regs s) rdi
path-load s (x ∷ p) k = def (readMem (memory s) (flat-addr 8 (readReg (regs s) rdi) (x ∷ p) k))

val-x86-64 : XInstr → X64.State → Reg → X64.Word
val-x86-64 (XI.Xmov-imm d z)          s _ = W.fromℤ z
val-x86-64 (XI.Xmov-rr d src)         s _ = rd s src
val-x86-64 (XI.Xmov-r-m sc src)       s _ = rd s src            -- writes = []; unused
val-x86-64 (XI.Xmov-m-r d sc)         s _ = def (readMem (memory s) (scratch-addr s sc))
val-x86-64 (XI.Xmov-arg d p k)        s _ = path-load s p k
val-x86-64 (XI.Xadd-rr d src)         s _ = rd s d W.⊕ rd s src
val-x86-64 (XI.Xsub-rr d src)         s _ = rd s d W.⊖ rd s src
val-x86-64 (XI.Ximul-rr d src)        s _ = rd s d W.⊗ rd s src
val-x86-64 (XI.Xdiv-rrr d a b)        s _ = rd s a W./ˢ rd s b
val-x86-64 (XI.Xrem-rrr d a b)        s _ = rd s a W.%ˢ rd s b
val-x86-64 (XI.Xdiv-safe-rrr d a b)   s _ = rd s a W./ˢ rd s b
val-x86-64 (XI.Xrem-safe-rrr d a b)   s _ = rd s a W.%ˢ rd s b
val-x86-64 (XI.Xcmp-rrr o d a b)      s _ = cmp-bit 64 o (rd s a) (rd s b)
val-x86-64 (XI.Xshl-rri d src imm)    s _ = WL.shlᵂ (rd s src) imm
val-x86-64 (XI.Xsdiv-pow2-rri d src imm) s _ = WL.sdiv2ᵏ (rd s src) imm
val-x86-64 (XI.Xneg-r d)              s _ = W.⊝ (rd s d)
-- PLAN 0.75 F4: the INTENDED value of each float instruction, DEFINED — the
-- D117 pattern. That the real `addsd` / `fadd.d` computes it is the named
-- `float-xinstr-sim` residual in `ArithSimCore`, and the pins in
-- `Once.Spec.Float.Arith` against compiled C are what check it.
val-x86-64 (XI.Xfadd-rr d src)         s _ = FA.fadd binary64 (rd s d) (rd s src)
val-x86-64 (XI.Xfsub-rr d src)         s _ = FA.fsub binary64 (rd s d) (rd s src)
val-x86-64 (XI.Xfmul-rr d src)         s _ = FA.fmul binary64 (rd s d) (rd s src)
-- Three-address, so both operands are read from their own registers.
val-x86-64 (XI.Xfdiv-rrr d a b)         s _ = FA.fdiv binary64 (rd s a) (rd s b)
-- plan 0.150: the float comparison's 0/1 word, defined the same way.
val-x86-64 (XI.Xfcmp-rrr o d a b) s _ = fcmp-bit binary64 o (rd s a) (rd s b)
val-x86-64 (XI.Xfsubr-rr d src)        s _ = FA.fsub binary64 (rd s src) (rd s d)
val-x86-64 (XI.Xfneg-r d)              s _ = FA.fneg binary64 (rd s d)
val-x86-64 (XI.Xi2f-r d src)           s _ = FA.i2f binary64 (W.toℤ (rd s src))
val-x86-64 (XI.Xmov-fimm d dc)         s _ = round binary64 dc
val-x86-64 (XI.Xmov-farg d p k)        s _ = path-load s p k
val-x86-64 (XI.Xmov-out src)          s _ = rd s src

postulate
  ev-x86-64        : String → X64.State → List SigOpEvent
  -- plan 0.105: WHICH answering call a label is, and its argument — the same
  -- label→SigOp resolution boundary as `ev-x86-64` (the loaded binary's
  -- symbol table and argument decoding). The answer itself is DEFINED
  -- (`CallAnswer.answer-at`): the world's, at the binary's log.
  call-at-x86-64   : CallResolver X64.State

-- Plan 0.105: at the world `ι` the binary runs in — its external calls are
-- answered by `ι`, and the answer lands in the return register.
-- Plan 0.107: the arith blocks are IN THE FILE, so which block a symbol names is
-- a lookup, not a postulate (it was `arith-env-x86-64`).
block-env : List (String × RF.Payload) → String → Maybe (List XI.XInstr × ℕ)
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
run-trace-x86-64 : Interp → Callees → RF.Image → X64.State → Tr ⊤
run-trace-x86-64 ι cs P s =
  Machine.trace (RT.Called.RunBy.δ cs val-x86-64 (answer-at (arch-numerics x86-64) ι call-at-x86-64) ev-x86-64 (block-env (RF.Image.blocks P)) (RF.Image.code P)) ([] , s)

postulate
  -- decode-x86-64 — POSTULATED. Concrete byte-encoder/decoder per the
  -- Intel SDM is significant work; left as a named gap for now.
  decode-x86-64 : List Byte → Maybe RF.Image

  -- assemble-x86-64 — POSTULATED. GNU `as --target=x86-64` trust point;
  -- removed when the in-Agda assembler (B1) lands.
  assemble-x86-64 : String → List Byte
  -- THE TRUST POINT (plan 0.107): `as` does what it should.
  as-faithful-x86-64 : ∀ (F : RF.Image) → RF.AsmWF F
                  → decode-x86-64 (assemble-x86-64 (RF.print F)) ≡ just F

------------------------------------------------------------------------
-- The instance.
------------------------------------------------------------------------

arch-semantics : ArchSemantics
arch-semantics = record
  { Program      = RF.Image
  ; State        = X64.State
  ; Callees      = Callees
  ; initialState = λ P → X64.initStateAt (Data.Maybe.fromMaybe 0 (RF.Image.entry P))
  ; run          = λ P → X64.run (RF.Image.code P)
  ; run-trace    = run-trace-x86-64
  ; decode       = decode-x86-64
  ; assemble     = assemble-x86-64
  ; File         = RF.Image
  ; print        = RF.print
  ; program      = λ F → F
  ; AsmWF        = RF.AsmWF
  ; as-faithful  = as-faithful-x86-64
  }
