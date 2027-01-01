-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas
--
-- riscv64's per-instruction step lemmas — one `execInstr` reduction each,
-- stated the way x86-64's are (plan 0.65 G2).
--
-- CRUCIAL, and copied deliberately from x86-64's own note: these are stated
-- over an OPAQUE state `s`, never destructuring `Memory` into a clause
-- pattern. Binding `mem : Memory` as a pattern and proving by `refl` makes the
-- coverage checker try to split a function type (`SplitError.NotADatatype`);
-- over opaque `s` the reduction goes through. The fetched instruction is a
-- hypothesis (`refl` at concrete call sites), as are reads and jump targets.
--
-- These could not be written until riscv64's `step`/`exec` became WITH-FREE
-- (that change is in `Target.RiscV64.Semantics`, and is definitionally a
-- no-op): stated over a `with`-generated auxiliary, `rewrite ft` does not
-- fire. That was riscv64's third asymmetry with x86-64 and the first in the
-- semantics rather than the emitter.
--
-- `beq` IS NOW HERE (0.65 G2), with its two outcomes. It was held back until
-- the branch-block law existed to consume it; that law is riscv64's real
-- structural difference from x86-64 — ONE instruction where x86-64 needs
-- `cmp ; je` — so the block is one step shorter and there is no flags register
-- in between.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≡ᵇ_; _<ᵇ_)
open import Data.List.Base using ([]; _∷_; drop)
open import Data.Bool using (true; false; if_then_else_; not)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Integer.Base using (ℤ)
import Data.Integer.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)

open import Once.CCC.Label using (thunk)
open import Once.CCC.Target.RiscV64.Syntax
open import Once.Target.RiscV64.PhysReg using (ra; zero; s2; sp)
open import Once.CCC.Target.RiscV64.Semantics

open State using (regs; memory; pc; halted)

------------------------------------------------------------------------
-- exec-1 : one step of `exec`, driven by the step result. Rewrites ONLY the
-- three Bools/Maybe involved, so no memory application is generalised.
------------------------------------------------------------------------
exec-1 : ∀ {prog n s s'}
       → halted s ≡ false
       → step-not-halted prog s ≡ just s'
       → halted s' ≡ false
       → exec (suc n) prog s ≡ exec n prog s'
exec-1 hs snh hs' rewrite hs | snh | hs' = refl

------------------------------------------------------------------------
-- Per-instruction step lemmas.
------------------------------------------------------------------------

-- THE ELIMINATORS (with-gate, plan 0.156): a step lemma added after the gate's
-- baseline carries no `rewrite` of its own. It is `fetch-exec` (the fetch's one
-- abstraction) followed by the clause's own reduction (`if_then_else_`,
-- `skip-fwd`), or by `jump-to-exec` (the label's search). Each is the
-- generalisation of a lemma that already carried the abstraction (step-label,
-- step-beq-taken), which now reads out of it.

-- THE FETCH: a step at a fetched instruction is that instruction's `execInstr`
fetch-exec : ∀ {prog s i} → fetch prog (pc s) ≡ just i → step-not-halted prog s ≡ execInstr prog s i
fetch-exec ft rewrite ft = refl

-- a jump's landing: at the label found, or a halt when it is missing
land : State → Maybe ℕ → Maybe State
land s (just p) = just (record s { pc = p })
land s nothing  = just (record s { halted = true })

-- `jump-to` is the landing at the label's search, either outcome
jump-to-exec : ∀ {prog s target} → jump-to prog s target ≡ land s (find-label prog target)
jump-to-exec {prog} {s} {target} with find-label prog target
... | just p  = refl
... | nothing = refl

-- label: pc advances, nothing else.
step-label : ∀ {prog s n}
           → fetch prog (pc s) ≡ just (label n)
           → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-label {prog} ft = fetch-exec {prog} ft

-- nop: the same, and the only other instruction that touches nothing else.
step-nop : ∀ {prog s}
         → fetch prog (pc s) ≡ just nop
         → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-nop ft rewrite ft = refl

-- mv rd, rs  (pseudo for `addi rd, rs, 0`) — x86-64's `mov reg, reg`.
step-mv : ∀ {prog s rd rs}
        → fetch prog (pc s) ≡ just (mv rd rs)
        → step-not-halted prog s
          ≡ just (record s { regs = writeReg (regs s) rd (readReg (regs s) rs)
                           ; pc = pc s + 1 })
step-mv ft rewrite ft = refl

-- li rd, imm — NOW OVER EVERY IMMEDIATE, both signs (plan 0.70 phase D). It
-- used to be restricted to non-negative ones, "because the negative case is a
-- different post-state (`0`)". That post-state was a DEFECT, not a case: a real
-- `li a0, -1` loads all-ones. `execInstr` reads the immediate with `W.fromℤ` —
-- D054's two's-complement reading, which also norms — so the two signs are one
-- clause and the lemma no longer has to dodge half its domain.
step-li : ∀ {prog s rd} {imm : ℤ}
        → fetch prog (pc s) ≡ just (li rd imm)
        → step-not-halted prog s
          ≡ just (record s { regs = writeReg (regs s) rd (W.fromℤ imm)
                           ; pc = pc s + 1 })
step-li ft rewrite ft = refl

--
-- PLAN 0.70 PHASE C: the machine's arithmetic is MODULAR, so these three say
-- `⊕`/`⊖` — and they are stated that way from the START rather than stated in
-- ℕ and converted later, which is the mistake x86-64 paid for once. A consumer
-- wanting plain `+`/`∸` converts with `Once.Word.Width.⊕≡+`/`⊖≡∸` and pays the
-- range obligation there, where it belongs: on the LAYOUT, never on the
-- instruction (D054 — wraparound is defined semantics, not something to prove
-- absent).
-- …and `addi`, likewise over both signs: it is `rs + sext(imm)`, ONE modular
-- addition once the immediate is read as a word.
step-addi : ∀ {prog s rd rs} {imm : ℤ}
          → fetch prog (pc s) ≡ just (addi rd rs imm)
          → step-not-halted prog s
            ≡ just (record s { regs = writeReg (regs s) rd
                                        (readReg (regs s) rs W.⊕ W.fromℤ imm)
                             ; pc = pc s + 1 })
step-addi ft rewrite ft = refl

-- plan 0.108: sltu rd, rs1, rs2 (with rs1 = zero, the `snez` of `out-nz`)
step-sltu : ∀ {prog s rd rs1 rs2}
          → fetch prog (pc s) ≡ just (sltu rd rs1 rs2)
          → step-not-halted prog s
            ≡ just (record s { regs = writeReg (regs s) rd
                                        (if readReg (regs s) rs1 <ᵇ readReg (regs s) rs2 then 1 else 0)
                             ; pc = pc s + 1 })
step-sltu ft rewrite ft = refl

-- add rd, rs1, rs2
step-add : ∀ {prog s rd rs1 rs2}
         → fetch prog (pc s) ≡ just (add rd rs1 rs2)
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (regs s) rd
                                       (readReg (regs s) rs1 W.⊕ readReg (regs s) rs2)
                            ; pc = pc s + 1 })
step-add ft rewrite ft = refl

-- sub rd, rs1, rs2
step-sub : ∀ {prog s rd rs1 rs2}
         → fetch prog (pc s) ≡ just (sub rd rs1 rs2)
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (regs s) rd
                                       (readReg (regs s) rs1 W.⊖ readReg (regs s) rs2)
                            ; pc = pc s + 1 })
step-sub ft rewrite ft = refl

-- ld rd, offset(rs) — the SUCCESS case; the read value is a hypothesis, so
-- the `with` inside `execInstr` is resolved by the caller (x86-64's
-- `step-mov-rm` takes the read the same way).
step-ld : ∀ {prog s rd rs offset v}
        → fetch prog (pc s) ≡ just (ld rd rs offset)
        → readMem (memory s) (effectiveAddr (regs s) rs offset) ≡ just v
        → step-not-halted prog s
          ≡ just (record s { regs = writeReg (regs s) rd v ; pc = pc s + 1 })
step-ld ft rd rewrite ft | rd = refl

-- sd rs, offset(rd)
step-sd : ∀ {prog s rs rd offset}
        → fetch prog (pc s) ≡ just (sd rs rd offset)
        → step-not-halted prog s
          ≡ just (record s { memory = writeMem (memory s)
                                        (effectiveAddr (regs s) rd offset)
                                        (readReg (regs s) rs)
                           ; pc = pc s + 1 })
step-sd ft rewrite ft = refl

-- lla rd, ℓ : RESOLVES the label (D096, applied to riscv64 2026-08-13) — it
-- used to write 0, which made the modelled machine jump to 0 on every closure
-- application. Two outcomes now, exactly as `j` has: the body's index, or halt
-- when the label is absent.
step-lla : ∀ {prog s rd ℓ jix}
         → fetch prog (pc s) ≡ just (lla rd ℓ)
         → find-label prog (thunk ℓ) ≡ just jix
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (regs s) rd jix ; pc = pc s + 1 })
step-lla ft fl rewrite ft | fl = refl

-- plan 0.107: a DATA symbol's address — the runtime's `.bss` heap, at
-- `heap-base` (D367).
step-lla-sym : ∀ {prog s rd x}
             → fetch prog (pc s) ≡ just (lla-sym rd x)
             → step-not-halted prog s
               ≡ just (record s { regs = writeReg (regs s) rd heap-base ; pc = pc s + 1 })
step-lla-sym ft rewrite ft = refl

step-lla-missing : ∀ {prog s rd ℓ}
                 → fetch prog (pc s) ≡ just (lla rd ℓ)
                 → find-label prog (thunk ℓ) ≡ nothing
                 → step-not-halted prog s ≡ just (record s { halted = true })
step-lla-missing ft fl rewrite ft | fl = refl

-- j target : the label RESOLVES (plan 0.63) — x86-64's `jmp`.
step-j : ∀ {prog s target}
       → fetch prog (pc s) ≡ just (j target)
       → step-not-halted prog s ≡ jump-to prog s target
step-j ft rewrite ft = refl

-- ret : pc := ra. The `ra` spill/restore around it is `c-thunk`/`c-ret`'s
-- business (D102 restored it); this is just the transfer.
-- …and the `execInstr` readout of a LOAD, which the stuck routes need where the
-- block-steps need `step-ld`. Stated here rather than at the consumer because
-- `execInstr (ld …)` is a `with` on the read, and the rewrite only fires in the
-- vocabulary the clause itself is written in.
execInstr-ld : ∀ prog s rd rs offset v
             → readMem (memory s) (effectiveAddr (regs s) rs offset) ≡ just v
             → execInstr prog s (ld rd rs offset)
               ≡ just (record s { regs = writeReg (regs s) rd v ; pc = pc s + 1 })
execInstr-ld prog s rd rs offset v eq rewrite eq = refl

-- jalr rd, rs, offset : the INDIRECT CALL. `instr-call-closure` lowers to
-- `jalr ra, t1, 0` — the link register gets the return address and the pc goes
-- to the register's value. No memory is touched, which is the whole of the ABI
-- difference the call window models (plan 0.65 G2).
step-jalr : ∀ {prog s rd rs offset}
          → fetch prog (pc s) ≡ just (jalr rd rs offset)
          → step-not-halted prog s
            ≡ just (record s { regs = writeReg (regs s) rd (pc s + 1)
                             ; pc = effectiveAddr (regs s) rs offset })
step-jalr ft rewrite ft = refl

step-ret : ∀ {prog s}
         → fetch prog (pc s) ≡ just ret
         → step-not-halted prog s ≡ just (record s { pc = readReg (regs s) ra })
step-ret ft rewrite ft = refl

-- call-sym : an external symbol halts the abstract machine, as on x86-64.
step-call-sym : ∀ {prog s nm}
              → fetch prog (pc s) ≡ just (call-sym nm)
              → step-not-halted prog s ≡ just (record s { halted = true })
step-call-sym ft rewrite ft = refl

-- unimp : the trap.
step-unimp : ∀ {prog s}
           → fetch prog (pc s) ≡ just unimp
           → step-not-halted prog s ≡ just (record s { halted = true })
step-unimp ft rewrite ft = refl

-- off the end of the program: halt. (x86-64's `step-not-halted` has the same
-- clause; it is what makes a jump to a missing label halt rather than stick.)
step-fetch-none : ∀ {prog s}
                → fetch prog (pc s) ≡ nothing
                → step-not-halted prog s ≡ just (record s { halted = true })
step-fetch-none ft rewrite ft = refl

------------------------------------------------------------------------
-- THE BRANCH, both outcomes. RISC-V compares two REGISTERS directly, with no
-- flags register in between — which is structural difference #1 from plan 0.65,
-- and the reason this is one lemma pair rather than a `cmp` lemma plus a `je`
-- lemma. `beq rs1, zero` reads as "rs1 ≡ 0" only because `readReg rf zero` is
-- hardwired to `0` (and `writeReg rf zero` is ignored), which the model does
-- get right.
------------------------------------------------------------------------

step-beq-taken : ∀ {prog s rs1 rs2 target tgt}
               → fetch prog (pc s) ≡ just (beq rs1 rs2 target)
               → (readReg (regs s) rs1 ≡ᵇ readReg (regs s) rs2) ≡ true
               → find-label prog target ≡ just tgt
               → step-not-halted prog s ≡ just (record s { pc = tgt })
step-beq-taken {prog} {s} {rs1} {rs2} {target} ft eq fl =
  trans (fetch-exec {prog} ft)
    (trans (cong (λ b → if b then jump-to prog s target else just (record s { pc = pc s + 1 })) eq)
      (trans (jump-to-exec {prog} {s} {target}) (cong (land s) fl)))

step-beq-not : ∀ {prog s rs1 rs2 target}
             → fetch prog (pc s) ≡ just (beq rs1 rs2 target)
             → (readReg (regs s) rs1 ≡ᵇ readReg (regs s) rs2) ≡ false
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-beq-not ft ne rewrite ft | ne = refl

-- D641: `bne` (the register branch's other polarity)
step-bne-taken : ∀ {prog s rs1 rs2 target tgt}
               → fetch prog (pc s) ≡ just (bne rs1 rs2 target)
               → (readReg (regs s) rs1 ≡ᵇ readReg (regs s) rs2) ≡ false
               → find-label prog target ≡ just tgt
               → step-not-halted prog s ≡ just (record s { pc = tgt })
step-bne-taken {prog} {s} {rs1} {rs2} {target} ft ne fl =
  trans (fetch-exec {prog} ft)
    (trans (cong (λ b → if b then just (record s { pc = pc s + 1 }) else jump-to prog s target) ne)
      (trans (jump-to-exec {prog} {s} {target}) (cong (land s) fl)))

step-bne-not : ∀ {prog s rs1 rs2 target}
             → fetch prog (pc s) ≡ just (bne rs1 rs2 target)
             → (readReg (regs s) rs1 ≡ᵇ readReg (regs s) rs2) ≡ true
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-bne-not {prog} {s} {rs1} {rs2} {target} ft eq =
  trans (fetch-exec {prog} ft) (cong (λ b → if b then just (record s { pc = pc s + 1 }) else jump-to prog s target) eq)

-- Plan 0.123 A.4: the room check's skip, `bgeu rs1, rs2, 1f`, taken when
-- rs1 ≥ rs2 (unsigned) and not when rs1 < rs2, and its `1:` target.
step-bgeu-taken : ∀ {prog s rs1 rs2 tgt}
                → fetch prog (pc s) ≡ just (bgeu-fwd rs1 rs2)
                → (readReg (regs s) rs1 <ᵇ readReg (regs s) rs2) ≡ false
                → find-local-1 prog (pc s + 1) ≡ just tgt
                → step-not-halted prog s ≡ just (record s { pc = tgt })
step-bgeu-taken ft lt fl rewrite ft | lt | fl = refl

step-bgeu-not : ∀ {prog s rs1 rs2}
              → fetch prog (pc s) ≡ just (bgeu-fwd rs1 rs2)
              → (readReg (regs s) rs1 <ᵇ readReg (regs s) rs2) ≡ true
              → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-bgeu-not ft lt rewrite ft | lt = refl

-- D491: the second forward label
step-bgeu2-taken : ∀ {prog s rs1 rs2 tgt}
                 → fetch prog (pc s) ≡ just (bgeu-fwd2 rs1 rs2)
                 → (readReg (regs s) rs1 <ᵇ readReg (regs s) rs2) ≡ false
                 → find-local-2 prog (pc s + 1) ≡ just tgt
                 → step-not-halted prog s ≡ just (record s { pc = tgt })
step-bgeu2-taken {prog} {s} ft lt fl = trans (fetch-exec {prog} ft) (cong₂ (skip-fwd s) lt fl)

step-bgeu2-not : ∀ {prog s rs1 rs2}
               → fetch prog (pc s) ≡ just (bgeu-fwd2 rs1 rs2)
               → (readReg (regs s) rs1 <ᵇ readReg (regs s) rs2) ≡ true
               → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-bgeu2-not {prog} {s} ft lt = trans (fetch-exec {prog} ft) (cong (λ b → skip-fwd s b (find-local-2 prog (pc s + 1))) lt)

step-local-1 : ∀ {prog s}
             → fetch prog (pc s) ≡ just local-1
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-local-1 ft rewrite ft = refl

-- The skip's scan: past the call, the next `1:`.
drop-fetch : ∀ {prog : Program} {i x} → fetch prog i ≡ just x → drop i prog ≡ x ∷ drop (suc i) prog
drop-fetch {[]}     ()
drop-fetch {y ∷ ys} {zero}  refl = refl
drop-fetch {y ∷ ys} {suc i} ft   = drop-fetch {ys} {i} ft

find-local-1-past-call : ∀ {prog i nm}
  → fetch prog i ≡ just (call-sym nm) → fetch prog (suc i) ≡ just local-1
  → find-local-1 prog i ≡ just (suc i)
find-local-1-past-call {prog} {i} f1 f2
  rewrite drop-fetch {prog} {i} f1 | drop-fetch {prog} {suc i} f2 = refl

step-local-2 : ∀ {prog s}
             → fetch prog (pc s) ≡ just local-2
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-local-2 {prog} ft = fetch-exec {prog} ft

-- a scan at a fetched instruction: it looks at that instruction first
fl1-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-1 prog i ≡ find-local-1-go (x ∷ drop (suc i) prog) i
fl1-at {prog} {i} f = cong (λ l → find-local-1-go l i) (drop-fetch {prog} {i} f)

fl2-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-2 prog i ≡ find-local-2-go (x ∷ drop (suc i) prog) i
fl2-at {prog} {i} f = cong (λ l → find-local-2-go l i) (drop-fetch {prog} {i} f)

-- the `2:` scan, one instruction at a time
skip2 : ∀ {prog i x} → fetch prog i ≡ just x → is-l2 x ≡ false → find-local-2 prog i ≡ find-local-2 prog (suc i)
skip2 {prog} {i} f n = trans (fl2-at {prog} {i} f) (cong (λ b → l2-or b i (find-local-2 prog (suc i))) n)

hit2 : ∀ {prog i} → fetch prog i ≡ just local-2 → find-local-2 prog i ≡ just i
hit2 {prog} {i} f = fl2-at {prog} {i} f

-- (plan 0.159 W4) a checked push's skip, `bltu rs1, rs2, 2f`: taken when the first is below the second
step-bltu2-taken : ∀ {prog s rs1 rs2 tgt}
                 → fetch prog (pc s) ≡ just (bltu-fwd2 rs1 rs2)
                 → (readReg (regs s) rs1 <ᵇ readReg (regs s) rs2) ≡ true
                 → find-local-2 prog (pc s + 1) ≡ just tgt
                 → step-not-halted prog s ≡ just (record s { pc = tgt })
step-bltu2-taken {prog} {s} ft lt fl = trans (fetch-exec {prog} ft) (cong₂ (skip-fwd s) (cong not lt) fl)

step-bltu2-not : ∀ {prog s rs1 rs2}
               → fetch prog (pc s) ≡ just (bltu-fwd2 rs1 rs2)
               → (readReg (regs s) rs1 <ᵇ readReg (regs s) rs2) ≡ false
               → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-bltu2-not {prog} {s} ft lt = trans (fetch-exec {prog} ft) (cong (λ b → skip-fwd s (not b) (find-local-2 prog (pc s + 1))) lt)

-- …and a cell's push skipped at a null, `beqz rs, 3f`
step-beqz3-taken : ∀ {prog s rs tgt}
                 → fetch prog (pc s) ≡ just (beqz-fwd3 rs)
                 → (0 <ᵇ readReg (regs s) rs) ≡ false
                 → find-local-3 prog (pc s + 1) ≡ just tgt
                 → step-not-halted prog s ≡ just (record s { pc = tgt })
step-beqz3-taken {prog} {s} ft z fl = trans (fetch-exec {prog} ft) (cong₂ (skip-fwd s) z fl)

step-beqz3-not : ∀ {prog s rs}
               → fetch prog (pc s) ≡ just (beqz-fwd3 rs)
               → (0 <ᵇ readReg (regs s) rs) ≡ true
               → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-beqz3-not {prog} {s} ft z = trans (fetch-exec {prog} ft) (cong (λ b → skip-fwd s b (find-local-3 prog (pc s + 1))) z)

step-local-3 : ∀ {prog s}
             → fetch prog (pc s) ≡ just local-3
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-local-3 {prog} ft = fetch-exec {prog} ft

fl3-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-3 prog i ≡ find-local-3-go (x ∷ drop (suc i) prog) i
fl3-at {prog} {i} f = cong (λ l → find-local-3-go l i) (drop-fetch {prog} {i} f)

-- past the checked push (`bltu ; call ; 2: ; addi ; sd`), the next `3:`
find-local-3-past-push : ∀ {prog i nm r}
  → fetch prog i ≡ just (bltu-fwd2 s2 sp) → fetch prog (1 + i) ≡ just (call-sym nm)
  → fetch prog (2 + i) ≡ just local-2 → fetch prog (3 + i) ≡ just (addi sp sp (Data.Integer.Base.-_ (Data.Integer.Base.+ slot-size)))
  → fetch prog (4 + i) ≡ just (sd r sp 0) → fetch prog (5 + i) ≡ just local-3
  → find-local-3 prog i ≡ just (5 + i)
find-local-3-past-push {prog} {i} f0 f1 f2 f3 f4 f5 =
  trans (fl3-at {prog} {i} f0) (trans (fl3-at {prog} {1 + i} f1) (trans (fl3-at {prog} {2 + i} f2)
    (trans (fl3-at {prog} {3 + i} f3) (trans (fl3-at {prog} {4 + i} f4) (fl3-at {prog} {5 + i} f5)))))

-- D491: past the limit's store (`li r, n ; sub r, x, r ; lla-sym r′, m ; sd r, r′, 0`)
find-local-1-past-lower : ∀ {prog i r r′ x n m o}
  → fetch prog i ≡ just (li r n) → fetch prog (suc i) ≡ just (sub r x r)
  → fetch prog (suc (suc i)) ≡ just (lla-sym r′ m) → fetch prog (suc (suc (suc i))) ≡ just (sd r r′ o)
  → fetch prog (suc (suc (suc (suc i)))) ≡ just local-1
  → find-local-1 prog i ≡ just (suc (suc (suc (suc i))))
find-local-1-past-lower {prog} {i} f1 f2 f3 f4 f5 =
  trans (fl1-at {prog} {i} f1) (trans (fl1-at {prog} {suc i} f2) (trans (fl1-at {prog} {suc (suc i)} f3)
    (trans (fl1-at {prog} {suc (suc (suc i))} f4) (fl1-at {prog} {suc (suc (suc (suc i)))} f5))))

-- …and `j` with its label RESOLVED, which is the form a block-step wants
-- (`step-j` above leaves the `jump-to` unreduced). Same shape as
-- `step-beq-taken`: the `with` inside `jump-to` is on `find-label prog target`,
-- so rewriting by that equation fires straight through it.
step-j-found : ∀ {prog s target tgt}
             → fetch prog (pc s) ≡ just (j target)
             → find-label prog target ≡ just tgt
             → step-not-halted prog s ≡ just (record s { pc = tgt })
step-j-found ft fl rewrite ft | fl = refl

-- D245: THE DIRECT CALL's transfer, `jal rd, label`: the link is written, then
-- the label resolves as `j`'s does.
step-jal-found : ∀ {prog s rd target tgt}
               → fetch prog (pc s) ≡ just (jal rd target)
               → find-label prog target ≡ just tgt
               → step-not-halted prog s
                 ≡ just (record s { regs = writeReg (regs s) rd (pc s + 1) ; pc = tgt })
step-jal-found ft fl rewrite ft | fl = refl
