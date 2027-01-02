-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.StepLemmas
--
-- Plan 0.66 X2: x86-32's thin SEMANTIC API over its CPU model — the same
-- module x86-64 and riscv64 carry, at this ISA.
--
-- Every lemma below is a PREMISE-FREE READOUT of one `execInstr` clause: a
-- fetch hypothesis (and, where the clause reads, a read hypothesis) in, the
-- post-state out, proved by `rewrite`. That discipline is not stylistic —
-- x86-64 measured a `norm`-premise formulation of `step-mov-ri` that DID NOT
-- TYPECHECK IN 900 s, because a `rewrite` by a modulus equation forces
-- reduction against `2 ^ 32` at every use. Consumers that know their immediate
-- fits convert with `WL.norm-id`, where they have the facts to pay for it.
--
-- THREE PLACES x86-32 GENUINELY DIFFERS FROM x86-64, and they are the reason
-- this is written rather than copied:
--
--   1. `updateFlags` takes ONE argument (`Word → Flags`), not two. Plan 0.66
--      called this out in advance as the test of whether 0.65's core obeyed
--      its own rule — the core takes the branch OUTCOME in read-back form and
--      never mentions `Flags`. It does: nothing below is exported to it.
--   2. There is no `rip+label` operand. A code address is loaded by its own
--      instruction, `mov-code r ℓ`, which RESOLVES the label — so D096's split
--      lemma is a single clean readout here (`step-mov-code`), and `step-lea`
--      is stated for every addressing mode without exception.
--   3. `jmp` takes an OPERAND (a computed address); the label jump is
--      `jmp-l`. `step-jmp-l` is therefore the one the emitter's control flow
--      uses, and `step-jmp` is stated for completeness of the read.
--
-- `slot-size` is 4 here, but no lemma says 4: they say `slot-size`, which is
-- what makes the width axis a genuine variable rather than a coincidence.
--
-- THE ELIMINATORS (with-gate, plan 0.156): a step lemma added after the gate's
-- baseline carries no `rewrite` of its own. It is `fetch-exec` (the fetch's one
-- abstraction) followed by the clause's own reduction, or by one of the
-- operand/label eliminators (`exec-mov`, `exec-add`, `exec-sub`, `je-exec`,
-- `jne-exec`). Each eliminator is the generalisation of a lemma that already
-- carried the `rewrite` (step-label, step-mov-rm, step-add-rr, step-sub-rr,
-- step-je-taken, step-jne-taken), which now reads out of it.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.X86-32.StepLemmas where

open import Once.Memory.Memory using (≡ᵇ-refl)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_; _<_; s≤s; z≤n)
open import Data.Bool using (true; false; if_then_else_; _∨_)
open import Data.List.Base using ([]; _∷_; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)

open import Once.CCC.Label using (thunk)
open import Once.CCC.Target.X86-32.Syntax
open import Once.Target.X86-32.PhysReg using (esp; esi)
open import Once.CCC.Target.X86-32.Semantics
import Data.Nat.DivMod
import Data.Nat.Properties
import Data.Nat.Base

open State using (regs; memory; flags; pc; halted)
open Flags using (zf; cf)

------------------------------------------------------------------------
-- Memory algebra
--
-- Characterises reads WITHOUT unfolding `writeMem` chains, which is what keeps
-- every proof below clear of the function-typed `Memory` (splitting on it is
-- `SplitError.NotADatatype`).
------------------------------------------------------------------------

-- An address never equals itself plus a positive offset.
self≢plus : ∀ n k → (n ≡ᵇ (n + suc k)) ≡ false
self≢plus zero    k = refl
self≢plus (suc n) k = self≢plus n k

-- Offsets off a common base compare by their offsets.
+-cancelᵇ : ∀ p a b → ((p + a) ≡ᵇ (p + b)) ≡ (a ≡ᵇ b)
+-cancelᵇ zero    a b = refl
+-cancelᵇ (suc p) a b = +-cancelᵇ p a b

-- read-own-write
read-write-same : ∀ m a v → readMem (writeMem m a v) a ≡ just v
read-write-same m a v rewrite ≡ᵇ-refl a = refl

-- read-other-write (addresses provably distinct)
read-write-diff : ∀ m a b v → (a ≡ᵇ b) ≡ false
                → readMem (writeMem m b v) a ≡ readMem m a
read-write-diff m a b v a≢b rewrite a≢b = refl

------------------------------------------------------------------------
-- exec-1 : one step of `exec`, driven by the step result. Rewrites ONLY
-- `halted` (Bool) and `step-not-halted` (Maybe State) — never a memory
-- application, so the split-mem problem cannot arise.
------------------------------------------------------------------------
exec-1 : ∀ {prog n s s'}
       → halted s ≡ false
       → step-not-halted prog s ≡ just s'
       → halted s' ≡ false
       → exec (suc n) prog s ≡ exec n prog s'
exec-1 hs snh hs' rewrite hs | snh | hs' = refl

------------------------------------------------------------------------
-- Per-instruction step-lemmas, over an OPAQUE state `s`.
------------------------------------------------------------------------

-- THE FETCH: a step at a fetched instruction is that instruction's `execInstr`
-- (step-label's `rewrite`, generalised to every instruction).
fetch-exec : ∀ {prog s i} → fetch prog (pc s) ≡ just i → step-not-halted prog s ≡ execInstr prog s i
fetch-exec ft rewrite ft = refl

-- a jump's landing: at the label found, or a halt when it is missing
land : State → Maybe ℕ → Maybe State
land s (just p) = just (record s { pc = p })
land s nothing  = just (record s { halted = true })

-- label: pc advances, nothing else.
step-label : ∀ {prog s n}
           → fetch prog (pc s) ≡ just (label n)
           → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-label {prog} ft = fetch-exec {prog} ft

-- nop: the same shape, and the emitter does emit it.
step-nop : ∀ {prog s}
         → fetch prog (pc s) ≡ just nop
         → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-nop {prog} ft = fetch-exec {prog} ft

-- mov reg ← reg
step-mov-rr : ∀ {prog s r r'}
            → fetch prog (pc s) ≡ just (mov (reg r) (reg r'))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r')
                               ; pc = pc s + 1 })
step-mov-rr {prog} ft = fetch-exec {prog} ft

-- mov reg ← imm. THE LITERAL SEAM (plan 0.70 phase D): the machine NORMS an
-- immediate, because an instruction's immediate field is a machine word — 32
-- bits wide here — and a wider value has no encoding. Says exactly what
-- `execInstr` does and nothing more.
step-mov-ri : ∀ {prog s r n}
            → fetch prog (pc s) ≡ just (mov (reg r) (imm n))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (W.norm n) ; pc = pc s + 1 })
step-mov-ri {prog} ft = fetch-exec {prog} ft

-- mov ← an operand read (step-mov-rm's `rewrite`, at any operands)
exec-mov : ∀ {prog s dst src v} → readOperand s src ≡ just v
         → execInstr prog s (mov dst src) ≡ just (record (writeOperand s dst v) { pc = pc s + 1 })
exec-mov rd rewrite rd = refl

-- …and of a word not there: no step
exec-mov-none : ∀ {prog s dst src} → readOperand s src ≡ nothing → execInstr prog s (mov dst src) ≡ nothing
exec-mov-none rd rewrite rd = refl

-- mov reg ← [mem]: needs the read value.
step-mov-rm : ∀ {prog s r m v}
            → fetch prog (pc s) ≡ just (mov (reg r) (mem m))
            → readMem (memory s) (effectiveAddr s m) ≡ just v
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r v ; pc = pc s + 1 })
step-mov-rm {prog} {s} {r} {m} ft rd = trans (fetch-exec {prog} ft) (exec-mov {prog} {s} {reg r} {mem m} rd)

-- mov [mem] ← imm
step-mov-mi : ∀ {prog s m n}
            → fetch prog (pc s) ≡ just (mov (mem m) (imm n))
            → step-not-halted prog s
              ≡ just (record s { memory = writeMem (memory s) (effectiveAddr s m) (W.norm n)
                               ; pc = pc s + 1 })
step-mov-mi ft rewrite ft = refl

-- mov [mem] ← reg
step-mov-mr : ∀ {prog s m r}
            → fetch prog (pc s) ≡ just (mov (mem m) (reg r))
            → step-not-halted prog s
              ≡ just (record s { memory = writeMem (memory s) (effectiveAddr s m)
                                          (readReg (regs s) r)
                               ; pc = pc s + 1 })
step-mov-mr ft rewrite ft = refl

-- THE CODE ADDRESS (D096/D103 at this arch): `movl $.L_thunk_ℓ, r` puts the
-- label's INDEX in `r`, resolved exactly as a jump resolves a target. Until
-- 2026-08-13 this clause advanced the pc and left `r` UNTOUCHED, which is the
-- defect that made a code address not an address at all.
step-mov-code : ∀ {prog s r ℓ j}
              → fetch prog (pc s) ≡ just (mov-code r ℓ)
              → find-label prog (thunk ℓ) ≡ just j
              → step-not-halted prog s
                ≡ just (record s { regs = writeReg (regs s) r j ; pc = pc s + 1 })
step-mov-code ft fl rewrite ft | fl = refl

-- …and the MISS route: an unresolvable code label halts rather than stepping.
step-mov-code-miss : ∀ {prog s r ℓ}
                   → fetch prog (pc s) ≡ just (mov-code r ℓ)
                   → find-label prog (thunk ℓ) ≡ nothing
                   → step-not-halted prog s ≡ just (record s { halted = true })
step-mov-code-miss ft fl rewrite ft | fl = refl

-- lea reg, [mem]: reg := effectiveAddr mem. Stated for EVERY addressing mode —
-- x86-32 has no `rip+label`, so D096's exception does not arise here.
step-lea : ∀ {prog s r m}
         → fetch prog (pc s) ≡ just (lea r m)
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (regs s) r (effectiveAddr s m)
                            ; pc = pc s + 1 })
step-lea ft rewrite ft = refl

-- push reg: esp := esp − 4 ; [esp] := reg ; pc += 1
step-push : ∀ {prog s r}
          → fetch prog (pc s) ≡ just (push (reg r))
          → step-not-halted prog s
            ≡ just (record s { regs   = writeReg (regs s) esp (readReg (regs s) esp ∸ slot-size)
                             ; memory = writeMem (memory s) (readReg (regs s) esp ∸ slot-size)
                                                 (readReg (regs s) r)
                             ; pc     = pc s + 1 })
step-push ft rewrite ft = refl

-- pop reg: reg := [esp] ; esp := esp + 4 ; pc += 1  (needs [esp] mapped)
step-pop : ∀ {prog s r v}
         → fetch prog (pc s) ≡ just (pop r)
         → readMem (memory s) (readReg (regs s) esp) ≡ just v
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (writeReg (regs s) r v) esp
                                              (readReg (regs s) esp + slot-size)
                            ; pc   = pc s + 1 })
step-pop ft rd rewrite ft | rd = refl

-- add reg, imm. Plan 0.70 phase C: the machine adds MODULARLY at 32 bits, so
-- this says `⊕` and carries NO no-overflow premise (D054: wraparound is defined
-- semantics). A consumer needing plain `+` converts with `WL.⊕≡+`, paying the
-- `< modulus` obligation as a LAYOUT bound of the HeapRoom/StackRoom family
-- (D087) — never as an assumption about what user values do.
step-add-ri : ∀ {prog s r n}
            → fetch prog (pc s) ≡ just (add (reg r) (imm n))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r W.⊕ W.norm n)
                               ; flags = updateFlags (readReg (regs s) r W.⊕ W.norm n)
                               ; pc = pc s + 1 })
step-add-ri ft rewrite ft = refl

-- plan 0.108: sbb reg, reg (the branch-free `≠ 0`: `sbb eax, eax`)
step-sbb-rr : ∀ {prog s r r'}
            → fetch prog (pc s) ≡ just (sbb (reg r) (reg r'))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r
                                          ((readReg (regs s) r W.⊖ readReg (regs s) r')
                                             W.⊖ (if Flags.cf (flags s) then 1 else 0))
                               ; flags = updateFlags ((readReg (regs s) r W.⊖ readReg (regs s) r')
                                                        W.⊖ (if Flags.cf (flags s) then 1 else 0))
                               ; pc = pc s + 1 })
step-sbb-rr ft rewrite ft = refl

-- plan 0.108: what `cmp x, 1 ; sbb r, r ; add r, 1` leaves — `x ≠ 0`, as 0/1
-- (see the x86-64 `nz-val`).
nz-val : ∀ (x : ℕ) → x < W.modulus
       → ((x W.⊖ x) W.⊖ (if (x <ᵇ W.norm 1) then 1 else 0)) W.⊕ W.norm 1
         ≡ (if x ≡ᵇ 0 then 0 else 1)
nz-val x rng =
  trans (cong (λ m → ((x W.⊖ x) W.⊖ (if (x <ᵇ m) then 1 else 0)) W.⊕ m) n1) (go x rng)
  where
    n1 : W.norm 1 ≡ 1
    n1 = WL.norm-id (WL.1<modulus (s≤s z≤n))
    go : ∀ (y : ℕ) → y < W.modulus
       → ((y W.⊖ y) W.⊖ (if (y <ᵇ 1) then 1 else 0)) W.⊕ 1 ≡ (if y ≡ᵇ 0 then 0 else 1)
    go zero             _   = WL.sbb-zero (WL.1<modulus (s≤s z≤n))
    go (suc zero)       rng = WL.sbb-pos 1 rng (WL.1<modulus (s≤s z≤n))
    go (suc (suc k))    rng = WL.sbb-pos (suc (suc k)) rng (WL.1<modulus (s≤s z≤n))

-- sub reg, imm. Modular likewise (`⊖`); a consumer that knows the subtraction
-- does not borrow converts with `WL.⊖≡∸`, which is exactly what the `fits`/`room`
-- premises beside every stack reservation supply.
step-sub-ri : ∀ {prog s r n}
            → fetch prog (pc s) ≡ just (sub (reg r) (imm n))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r W.⊖ W.norm n)
                               ; flags = updateFlags (readReg (regs s) r W.⊖ W.norm n)
                               ; pc = pc s + 1 })
step-sub-ri ft rewrite ft = refl

-- D378: sub reg, reg and add reg, reg — the room check's difference and its
-- restore. Modular (`⊖`, `⊕`), with the flags of the result.
-- sub of two operand reads (step-sub-rr's `rewrite`, at any operands)
exec-sub : ∀ {prog s dst src d v} → readOperand s dst ≡ just d → readOperand s src ≡ just v
         → execInstr prog s (sub dst src)
           ≡ just (record (writeOperand s dst (d W.⊖ v)) { pc = pc s + 1 ; flags = updateFlags (d W.⊖ v) })
exec-sub rd rv rewrite rd | rv = refl

step-sub-rr : ∀ {prog s r r'}
            → fetch prog (pc s) ≡ just (sub (reg r) (reg r'))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r W.⊖ readReg (regs s) r')
                               ; flags = updateFlags (readReg (regs s) r W.⊖ readReg (regs s) r')
                               ; pc = pc s + 1 })
step-sub-rr {prog} {s} {r} {r'} ft = trans (fetch-exec {prog} ft) (exec-sub {prog} {s} {reg r} {reg r'} refl refl)

-- D488 (a3): sub reg, mem — the cells' check against the limit's word
step-sub-rm : ∀ {prog s r m v}
            → fetch prog (pc s) ≡ just (sub (reg r) (mem m))
            → readMem (memory s) (effectiveAddr s m) ≡ just v
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r W.⊖ v)
                               ; flags = updateFlags (readReg (regs s) r W.⊖ v)
                               ; pc = pc s + 1 })
step-sub-rm {prog} {s} {r} {m} ft rd = trans (fetch-exec {prog} ft) (exec-sub {prog} {s} {reg r} {mem m} refl rd)

-- add of two operand reads (step-add-rr's `rewrite`, at any operands)
exec-add : ∀ {prog s dst src d v} → readOperand s dst ≡ just d → readOperand s src ≡ just v
         → execInstr prog s (add dst src)
           ≡ just (record (writeOperand s dst (d W.⊕ v)) { pc = pc s + 1 ; flags = updateFlags (d W.⊕ v) })
exec-add rd rv rewrite rd | rv = refl

step-add-rr : ∀ {prog s r r'}
            → fetch prog (pc s) ≡ just (add (reg r) (reg r'))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r W.⊕ readReg (regs s) r')
                               ; flags = updateFlags (readReg (regs s) r W.⊕ readReg (regs s) r')
                               ; pc = pc s + 1 })
step-add-rr {prog} {s} {r} {r'} ft = trans (fetch-exec {prog} ft) (exec-add {prog} {s} {reg r} {reg r'} refl refl)

-- cmp reg, imm: sets flags, touches no register.
step-cmp-ri : ∀ {prog s r n}
            → fetch prog (pc s) ≡ just (cmp (reg r) (imm n))
            → step-not-halted prog s
              ≡ just (record s { pc = pc s + 1
                               ; flags = mkflags (readReg (regs s) r ≡ᵇ W.norm n)
                                                 (readReg (regs s) r <ᵇ W.norm n) (readReg (regs s) r W.<ˢ W.norm n) })
step-cmp-ri ft rewrite ft = refl

-- cmp of two operand reads, at any operands: `Semantics.cmp-on` on the reads (x86-64's `exec-cmp`)
exec-cmp : ∀ {prog s a b x y} → readOperand s a ≡ just x → readOperand s b ≡ just y
         → execInstr prog s (cmp a b) ≡ just (record s { pc = pc s + 1 ; flags = mkflags (x ≡ᵇ y) (x <ᵇ y) (x W.<ˢ y) })
exec-cmp {prog} {s} ra rb = cong₂ (cmp-on s) ra rb

-- cmp reg, mem — the frontier's check against the limit's word
step-cmp-rm : ∀ {prog s r m v}
            → fetch prog (pc s) ≡ just (cmp (reg r) (mem m))
            → readMem (memory s) (effectiveAddr s m) ≡ just v
            → step-not-halted prog s
              ≡ just (record s { flags = mkflags (readReg (regs s) r ≡ᵇ v) (readReg (regs s) r <ᵇ v) (readReg (regs s) r W.<ˢ v) ; pc = pc s + 1 })
step-cmp-rm {prog} {s} {r} {m} ft rd = trans (fetch-exec {prog} ft) (exec-cmp {prog} {s} {reg r} {mem m} refl rd)

-- cmp [mem], imm (reads memory — needs the read value). This is the tag branch.
step-cmp-mi : ∀ {prog s m n v}
            → fetch prog (pc s) ≡ just (cmp (mem m) (imm n))
            → readMem (memory s) (effectiveAddr s m) ≡ just v
            → step-not-halted prog s
              ≡ just (record s { pc = pc s + 1
                               ; flags = mkflags (v ≡ᵇ W.norm n) (v <ᵇ W.norm n) (v W.<ˢ W.norm n) })
step-cmp-mi ft rd rewrite ft | rd = refl

-- THE CALL: read the target through the closure register, push the return
-- address one slot down, and transfer control. x86-32's call PUSHES, like
-- x86-64's — the return address does NOT live in a register, so none of
-- riscv64's four-layer spill machinery (D106) applies here.
step-call : ∀ {prog s m v}
          → fetch prog (pc s) ≡ just (call (mem m))
          → readMem (memory s) (effectiveAddr s m) ≡ just v
          → step-not-halted prog s
            ≡ just (record s { regs   = writeReg (regs s) esp (readReg (regs s) esp ∸ slot-size)
                             ; memory = writeMem (memory s) (readReg (regs s) esp ∸ slot-size)
                                                 (pc s + 1)
                             ; pc     = v })
step-call ft rd rewrite ft | rd = refl

-- A SIGOP CALL HALTS the modelled machine: `call-sym` is the boundary where an
-- external body runs, and the trace layer resumes past it.
step-call-sym : ∀ {prog s nm}
              → fetch prog (pc s) ≡ just (call-sym nm)
              → step-not-halted prog s ≡ just (record s { halted = true })
step-call-sym ft rewrite ft = refl

-- D245: THE DIRECT CALL: resolve the label as `jmp-l` does, push the return
-- address as `call` does, transfer.
step-call-l : ∀ {prog s n tgt}
            → fetch prog (pc s) ≡ just (call-l n)
            → find-label prog n ≡ just tgt
            → step-not-halted prog s
              ≡ just (record s { regs   = writeReg (regs s) esp (readReg (regs s) esp ∸ slot-size)
                               ; memory = writeMem (memory s) (readReg (regs s) esp ∸ slot-size)
                                                   (pc s + 1)
                               ; pc     = tgt })
step-call-l ft fl rewrite ft | fl = refl

-- THE RETURN: pop the address at `[%esp]`, raise `%esp` by a slot, jump there.
-- The read is exactly the cell `RetAddrs` describes.
step-ret : ∀ {prog s v}
         → fetch prog (pc s) ≡ just ret
         → readMem (memory s) (readReg (regs s) esp) ≡ just v
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (regs s) esp (readReg (regs s) esp + slot-size)
                            ; pc = v })
step-ret ft rd rewrite ft | rd = refl

-- jmp-l: the LABEL jump the emitter uses for flat control (plan 0.63).
step-jmp-l : ∀ {prog s n tgt}
           → fetch prog (pc s) ≡ just (jmp-l n)
           → find-label prog n ≡ just tgt
           → step-not-halted prog s ≡ just (record s { pc = tgt })
step-jmp-l ft fl rewrite ft | fl = refl

step-jmp-l-miss : ∀ {prog s n}
                → fetch prog (pc s) ≡ just (jmp-l n)
                → find-label prog n ≡ nothing
                → step-not-halted prog s ≡ just (record s { halted = true })
step-jmp-l-miss ft fl rewrite ft | fl = refl

-- jmp through an OPERAND (a computed address). Not emitted by the CCC
-- lowering; stated so the ISA readout is complete.
step-jmp-i : ∀ {prog s n}
           → fetch prog (pc s) ≡ just (jmp (imm n))
           → step-not-halted prog s ≡ just (record s { pc = W.norm n })
step-jmp-i ft rewrite ft = refl

-- je / jne when they jump: they land where the label is (step-je-taken's and
-- step-jne-taken's abstraction, at either outcome of the label's search)
je-exec : ∀ {prog s n} → zf (flags s) ≡ true → execInstr prog s (je n) ≡ land s (find-label prog n)
je-exec {prog} {s} {n} z rewrite z with find-label prog n
... | just p  = refl
... | nothing = refl

jne-exec : ∀ {prog s n} → zf (flags s) ≡ false → execInstr prog s (jne n) ≡ land s (find-label prog n)
jne-exec {prog} {s} {n} z rewrite z with find-label prog n
... | just p  = refl
... | nothing = refl

-- je taken / not taken (driven by zf), and the missing-label route.
step-je-taken : ∀ {prog s n tgt}
              → fetch prog (pc s) ≡ just (je n)
              → zf (flags s) ≡ true
              → find-label prog n ≡ just tgt
              → step-not-halted prog s ≡ just (record s { pc = tgt })
step-je-taken {prog} {s} {n} ft zf-eq fl = trans (fetch-exec {prog} ft) (trans (je-exec {prog} {s} {n} zf-eq) (cong (land s) fl))

step-je-miss : ∀ {prog s n}
             → fetch prog (pc s) ≡ just (je n)
             → zf (flags s) ≡ true
             → find-label prog n ≡ nothing
             → step-not-halted prog s ≡ just (record s { halted = true })
step-je-miss ft zf-eq fl rewrite ft | zf-eq | fl = refl

step-je-not : ∀ {prog s n}
            → fetch prog (pc s) ≡ just (je n)
            → zf (flags s) ≡ false
            → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-je-not ft zf-eq rewrite ft | zf-eq = refl

step-jne-taken : ∀ {prog s n tgt}
               → fetch prog (pc s) ≡ just (jne n)
               → zf (flags s) ≡ false
               → find-label prog n ≡ just tgt
               → step-not-halted prog s ≡ just (record s { pc = tgt })
step-jne-taken {prog} {s} {n} ft zf-eq fl = trans (fetch-exec {prog} ft) (trans (jne-exec {prog} {s} {n} zf-eq) (cong (land s) fl))

step-jne-not : ∀ {prog s n}
             → fetch prog (pc s) ≡ just (jne n)
             → zf (flags s) ≡ true
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-jne-not ft zf-eq rewrite ft | zf-eq = refl

-- D642: `test r,r` (the register branch's): ZF is the register's being 0
step-test-rr : ∀ {prog s r}
             → fetch prog (pc s) ≡ just (test (reg r) (reg r))
             → step-not-halted prog s
               ≡ just (record s { pc = pc s + 1 ; flags = mkflags (readReg (regs s) r ≡ᵇ 0) false false })
step-test-rr {prog} ft = fetch-exec {prog} ft

-- Plan 0.123 A.4: the room check's instructions (as on x86-64). `cmp` of two
-- registers, the forward skip taken or not (CF or ZF), and its `1:` target.
step-cmp-rr : ∀ {prog s r r'}
            → fetch prog (pc s) ≡ just (cmp (reg r) (reg r'))
            → step-not-halted prog s
              ≡ just (record s { pc = pc s + 1
                               ; flags = mkflags (readReg (regs s) r ≡ᵇ readReg (regs s) r')
                                                 (readReg (regs s) r <ᵇ readReg (regs s) r') (readReg (regs s) r W.<ˢ readReg (regs s) r') })
step-cmp-rr ft rewrite ft = refl

step-jbe-taken : ∀ {prog s tgt}
               → fetch prog (pc s) ≡ just jbe-fwd
               → (cf (flags s) ∨ zf (flags s)) ≡ true
               → find-local-1 prog (pc s + 1) ≡ just tgt
               → step-not-halted prog s ≡ just (record s { pc = tgt })
step-jbe-taken ft be fl rewrite ft | be | fl = refl

step-jbe-not : ∀ {prog s}
             → fetch prog (pc s) ≡ just jbe-fwd
             → (cf (flags s) ∨ zf (flags s)) ≡ false
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-jbe-not ft be rewrite ft | be = refl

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

-- D492: the second forward label
step-jbe2-taken : ∀ {prog s tgt}
                → fetch prog (pc s) ≡ just jbe-fwd2
                → (cf (flags s) ∨ zf (flags s)) ≡ true
                → find-local-2 prog (pc s + 1) ≡ just tgt
                → step-not-halted prog s ≡ just (record s { pc = tgt })
step-jbe2-taken {prog} {s} ft be fl = trans (fetch-exec {prog} ft) (cong₂ (jump-fwd s) be fl)

step-jbe2-not : ∀ {prog s}
              → fetch prog (pc s) ≡ just jbe-fwd2
              → (cf (flags s) ∨ zf (flags s)) ≡ false
              → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-jbe2-not {prog} {s} ft be = trans (fetch-exec {prog} ft) (cong (λ b → jump-fwd s b (find-local-2 prog (pc s + 1))) be)

step-local-2 : ∀ {prog s}
             → fetch prog (pc s) ≡ just local-2
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-local-2 {prog} ft = fetch-exec {prog} ft

-- (the other tree walks W4) a checked push's branch (`push-room`): below on the carry
step-jb2-taken : ∀ {prog s tgt}
               → fetch prog (pc s) ≡ just jb-fwd2
               → cf (flags s) ≡ true
               → find-local-2 prog (pc s + 1) ≡ just tgt
               → step-not-halted prog s ≡ just (record s { pc = tgt })
step-jb2-taken {prog} {s} ft be fl = trans (fetch-exec {prog} ft) (cong₂ (jump-fwd s) be fl)

step-jb2-not : ∀ {prog s}
             → fetch prog (pc s) ≡ just jb-fwd2
             → cf (flags s) ≡ false
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-jb2-not {prog} {s} ft be = trans (fetch-exec {prog} ft) (cong (λ b → jump-fwd s b (find-local-2 prog (pc s + 1))) be)


-- a scan at a fetched instruction: it looks at that instruction first
fl1-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-1 prog i ≡ find-local-1-go (x ∷ drop (suc i) prog) i
fl1-at {prog} {i} f = cong (λ l → find-local-1-go l i) (drop-fetch {prog} {i} f)

fl2-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-2 prog i ≡ find-local-2-go (x ∷ drop (suc i) prog) i
fl2-at {prog} {i} f = cong (λ l → find-local-2-go l i) (drop-fetch {prog} {i} f)

-- the `2:` scan, one instruction at a time
skip2 : ∀ {prog i x} → fetch prog i ≡ just x → is-l2 x ≡ false → find-local-2 prog i ≡ find-local-2 prog (suc i)
skip2 {prog} {i} f n = trans (fl2-at f) (cong (λ b → l2-or b i (find-local-2 prog (suc i))) n)

hit2 : ∀ {prog i} → fetch prog i ≡ just local-2 → find-local-2 prog i ≡ just i
hit2 f = fl2-at f

-- (the other tree walks W4) a cell's push skipped at a null: past the checked push, the next `3:`
fl3-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-3 prog i ≡ find-local-3-go (x ∷ drop (suc i) prog) i
fl3-at {prog} {i} f = cong (λ l → find-local-3-go l i) (drop-fetch {prog} {i} f)

find-local-3-past-push : ∀ {prog i nm r}
  → fetch prog i ≡ just (cmp (reg esi) (reg esp)) → fetch prog (1 + i) ≡ just jb-fwd2
  → fetch prog (2 + i) ≡ just (call-sym nm) → fetch prog (3 + i) ≡ just local-2
  → fetch prog (4 + i) ≡ just (push (reg r)) → fetch prog (5 + i) ≡ just local-3
  → find-local-3 prog i ≡ just (5 + i)
find-local-3-past-push {prog} {i} f0 f1 f2 f3 f4 f5 =
  trans (fl3-at {prog} {i} f0) (trans (fl3-at {prog} {1 + i} f1) (trans (fl3-at {prog} {2 + i} f2)
    (trans (fl3-at {prog} {3 + i} f3) (trans (fl3-at {prog} {4 + i} f4) (fl3-at {prog} {5 + i} f5)))))

step-je3-taken : ∀ {prog s tgt}
               → fetch prog (pc s) ≡ just je-fwd3
               → zf (flags s) ≡ true
               → find-local-3 prog (pc s + 1) ≡ just tgt
               → step-not-halted prog s ≡ just (record s { pc = tgt })
step-je3-taken {prog} {s} ft be fl = trans (fetch-exec {prog} ft) (cong₂ (jump-fwd s) be fl)

step-je3-not : ∀ {prog s}
             → fetch prog (pc s) ≡ just je-fwd3
             → zf (flags s) ≡ false
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-je3-not {prog} {s} ft be = trans (fetch-exec {prog} ft) (cong (λ b → jump-fwd s b (find-local-3 prog (pc s + 1))) be)

step-local-3 : ∀ {prog s}
             → fetch prog (pc s) ≡ just local-3
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-local-3 {prog} ft = fetch-exec {prog} ft

-- (the other tree walks W4) the checked push's skip: past the call, the next `2:`
find-local-2-past-call : ∀ {prog i nm}
  → fetch prog i ≡ just (call-sym nm) → fetch prog (suc i) ≡ just local-2
  → find-local-2 prog i ≡ just (suc i)
find-local-2-past-call {prog} {i} f1 f2 = trans (fl2-at {prog} {i} f1) (fl2-at {prog} {suc i} f2)

-- D492: past the limit's store (`mov %esp, r ; sub $n, r ; mov r, m`)
find-local-1-past-lower : ∀ {prog i r n m}
  → fetch prog i ≡ just (mov (reg r) (reg esp)) → fetch prog (suc i) ≡ just (sub (reg r) (imm n))
  → fetch prog (suc (suc i)) ≡ just (mov (mem m) (reg r)) → fetch prog (suc (suc (suc i))) ≡ just local-1
  → find-local-1 prog i ≡ just (suc (suc (suc i)))
find-local-1-past-lower {prog} {i} f1 f2 f3 f4 =
  trans (fl1-at {prog} {i} f1) (trans (fl1-at {prog} {suc i} f2)
    (trans (fl1-at {prog} {suc (suc i)} f3) (fl1-at {prog} {suc (suc (suc i))} f4)))

-- ud2 traps: the emitter uses it for the unemittable structured nodes, so the
-- correspondence needs its halt route to be a readout like any other.
step-ud2 : ∀ {prog s}
         → fetch prog (pc s) ≡ just ud2
         → step-not-halted prog s ≡ just (record s { halted = true })
step-ud2 ft rewrite ft = refl

------------------------------------------------------------------------
-- Chaining: a `Steps prog k s s'` is k consecutive non-halting steps. Each
-- link's post-state is FORCED by its `step-not-halted ≡ just s'` equation, so
-- the intermediate states are inferred from the step-lemmas; only the phase's
-- final state must be written.
------------------------------------------------------------------------
infixr 5 _∷_
data Steps (prog : Program) : ℕ → State → State → Set where
  [] : ∀ {s} → Steps prog 0 s s
  _∷_ : ∀ {k s s' s''}
      → (halted s ≡ false × step-not-halted prog s ≡ just s' × halted s' ≡ false)
      → Steps prog k s' s''
      → Steps prog (suc k) s s''

exec-steps : ∀ {prog} {k} b {s s'} → Steps prog k s s' → exec (k + b) prog s ≡ exec b prog s'
exec-steps b []                       = refl
exec-steps b (_∷_ {k = k} (hs , snh , hs') rest) =
  trans (exec-1 {n = k + b} hs snh hs') (exec-steps b rest)

-- a bit is its own low byte
bit-mod : ∀ b → (if b then 1 else 0) Data.Nat.DivMod.% 256 ≡ (if b then 1 else 0)
bit-mod true  = refl
bit-mod false = refl

-- (plan 0.159 / plan 0.165) `set<cc> r8 ; movzb r, r8`: the low byte the `set` wrote is the condition's bit
-- (what `setLow` leaves under the low byte is a multiple of 256)
low-set : ∀ w b → lowByte (setLow w b) ≡ (if b then 1 else 0)
low-set w b =
  trans (cong (λ q → (q + (if b then 1 else 0)) Data.Nat.DivMod.% 256)
              (trans (cong (_∸ (w Data.Nat.DivMod.% 256)) (Data.Nat.DivMod.m≡m%n+[m/n]*n w 256))
                     (Data.Nat.Properties.m+n∸m≡n (w Data.Nat.DivMod.% 256) ((w Data.Nat.DivMod./ 256) Data.Nat.Base.* 256))))
  (trans (cong (Data.Nat.DivMod._% 256) (Data.Nat.Properties.+-comm ((w Data.Nat.DivMod./ 256) Data.Nat.Base.* 256) (if b then 1 else 0)))
  (trans (Data.Nat.DivMod.[m+kn]%n≡m%n (if b then 1 else 0) (w Data.Nat.DivMod./ 256) 256)
         (bit-mod b)))
