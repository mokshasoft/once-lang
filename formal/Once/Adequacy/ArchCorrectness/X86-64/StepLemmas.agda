-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.StepLemmas
--
-- Plan 0.27 (C3): a thin SEMANTIC API over the X86-64 CPU model, so loop
-- proofs reason by COMPOSING per-step lemmas instead of normalising `exec`
-- and `rewrite`-ing equalities into its half-reduced guts. The latter
-- (raw-reduction altitude) is what produced the recurring `with`-aux and
-- `cannot split on non-datatype Memory` friction: generalising a memory
-- read inside `exec`'s reduction forces a higher-order split of the
-- function-typed `Memory`. Here:
--
--   * the memory algebra (read-own-write / read-other-write + address
--     disjointness) characterises reads WITHOUT unfolding writeMem chains;
--   * `exec-1` peels one step, rewriting only `halted` (Bool) and the step
--     result (Maybe State) — never a memory application — so it is immune
--     to the split-mem problem;
--   * per-instruction step-lemmas characterise `step-not-halted` for the
--     shapes that read (mov-from-mem) or branch (je/jne); read-free
--     instructions need no lemma (their step is `refl`).
--
-- Loop proofs then chain `exec-1`s, letting Agda INFER the intermediate
-- states from each `step-not-halted ≡ just s'` equation.
--
-- THE ELIMINATORS (with-gate, plan 0.156): a step lemma added after the gate's
-- baseline carries no `rewrite` of its own. It is `fetch-exec` (the fetch's one
-- abstraction) followed by the clause's own reduction, or by one of the
-- operand/label eliminators (`exec-mov`, `exec-add`, `exec-sub`, `exec-cmp`,
-- `je-exec`, `jne-exec`). Each eliminator is the generalisation of a lemma that
-- already carried the `rewrite` (step-label, step-mov-rm, step-add-ri,
-- step-sub-ri, step-cmp-mi, step-je-taken, step-jne-taken), which now reads
-- out of it.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.X86-64.StepLemmas where

open import Once.Memory.Memory using (≡ᵇ-refl)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_; _<_; s≤s; z≤n)
open import Data.Bool using (true; false; if_then_else_; _∨_; not)
open import Data.List.Base using ([]; _∷_; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)

open import Once.CCC.Label using (thunk)
open import Once.CCC.Target.X86-64.Syntax
open import Once.Target.X86-64.PhysReg using (rsp; r15)
open import Once.CCC.Target.X86-64.Semantics
import Data.Nat.DivMod
import Data.Nat.Properties
import Data.Nat.Base

open State using (regs; memory; flags; pc; halted)
open Flags using (zf; cf)

------------------------------------------------------------------------
-- Memory algebra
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
-- exec-1 : one step of `exec`, driven by the step result.
--
-- Rewrites ONLY `halted s` (Bool) and `step-not-halted prog s` (Maybe
-- State) and `halted s'` (Bool). No memory application is generalised, so
-- the `cannot split mem` problem cannot arise.
------------------------------------------------------------------------
exec-1 : ∀ {prog n s s'}
       → halted s ≡ false
       → step-not-halted prog s ≡ just s'
       → halted s' ≡ false
       → exec (suc n) prog s ≡ exec n prog s'
exec-1 hs snh hs' rewrite hs | snh | hs' = refl

------------------------------------------------------------------------
-- Per-instruction step-lemmas.
--
-- CRUCIAL: these are stated over an OPAQUE state `s` (never destructuring
-- `Memory` into a clause pattern). Binding `mem : Memory` as a pattern and
-- proving by `refl`/`rewrite` makes Agda's coverage checker try to split
-- the function-typed `Memory` → `SplitError.NotADatatype`. Over opaque `s`
-- the reduction goes through. The fetched instruction is supplied as a
-- hypothesis (`refl` at concrete call sites); reads/flags/jump targets are
-- supplied likewise, characterised via the memory algebra above.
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

-- mov reg ← reg
step-mov-rr : ∀ {prog s r r'}
            → fetch prog (pc s) ≡ just (mov (reg r) (reg r'))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r')
                               ; pc = pc s + 1 })
step-mov-rr ft rewrite ft = refl

-- push reg: sp := rsp − 8 ; [sp] := reg ; pc += 1
step-push : ∀ {prog s r}
          → fetch prog (pc s) ≡ just (push (reg r))
          → step-not-halted prog s
            ≡ just (record s { regs   = writeReg (regs s) rsp (readReg (regs s) rsp ∸ slot-size)
                             ; memory = writeMem (memory s) (readReg (regs s) rsp ∸ slot-size) (readReg (regs s) r)
                             ; pc     = pc s + 1 })
step-push ft rewrite ft = refl

-- lea reg, mem: reg := effectiveAddr mem ; pc += 1.
--
-- D096 SPLIT THIS IN TWO. A `rip+label` operand no longer goes through
-- `effectiveAddr` — `execInstr` RESOLVES it against the program — so the
-- general form is stated for the addressing modes that do, and the code
-- address gets its own lemma below. Stating one lemma over an arbitrary `m`
-- would now be FALSE at `rip+label`, which is precisely the defect that was
-- being papered over.
step-lea : ∀ {prog s r b d}
         → fetch prog (pc s) ≡ just (lea r (base+disp b d))
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (regs s) r (effectiveAddr s (base+disp b d))
                            ; pc = pc s + 1 })
step-lea ft rewrite ft = refl

-- …and THE CODE ADDRESS (D096): `lea r, .L_thunk_ℓ(%rip)` puts the label's
-- INDEX in `r`, resolved exactly as `jmp` resolves a target. This is the lemma
-- that makes a code address a real address, which is what the closure call
-- needs before it can jump to one.
-- plan 0.107: a DATA symbol's address — the runtime's `.bss` heap, at
-- `heap-base` (D367; `effectiveAddr`'s `rip+sym` clause).
step-lea-sym : ∀ {prog s r x d}
             → fetch prog (pc s) ≡ just (lea r (rip+sym x d))
             → step-not-halted prog s
               ≡ just (record s { regs = writeReg (regs s) r (heap-base + d) ; pc = pc s + 1 })
step-lea-sym ft rewrite ft = refl

step-lea-label : ∀ {prog s r ℓ j}
               → fetch prog (pc s) ≡ just (lea r (rip+label ℓ))
               → find-label prog (thunk ℓ) ≡ just j
               → step-not-halted prog s
                 ≡ just (record s { regs = writeReg (regs s) r j ; pc = pc s + 1 })
step-lea-label ft fl rewrite ft | fl = refl

-- pop reg: reg := [rsp] ; rsp := rsp + 8 ; pc += 1  (needs [rsp] mapped)
step-pop : ∀ {prog s r v}
         → fetch prog (pc s) ≡ just (pop r)
         → readMem (memory s) (readReg (regs s) rsp) ≡ just v
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (writeReg (regs s) r v) rsp (readReg (regs s) rsp + slot-size)
                            ; pc   = pc s + 1 })
step-pop ft rd rewrite ft | rd = refl

-- mov reg ← imm
--
-- PLAN 0.70 PHASE D — THE LITERAL SEAM, NOW VISIBLE. The machine NORMS an
-- immediate, because an instruction's immediate field is a machine word and a
-- wider value has no encoding. So this lemma can only conclude `writeReg r n`
-- so these lemmas say `W.norm n` — EXACTLY what `execInstr` does, and nothing
-- more. A consumer that knows its immediate fits converts with `WL.norm-id`,
-- paying the range obligation where it has the facts to pay it. At the
-- `instr-load-const` site that obligation IS the seam `lit-word : Carrier →
-- Word` used to pass over silently: the model used to admit a register holding
-- a value no register can hold.
--
-- STATED THIS WAY DELIBERATELY, and not with a `n < modulus` premise discharged
-- by `rewrite` here: that formulation was written first and DID NOT TYPECHECK IN
-- 900s. A `rewrite` by a `norm` equation inside these lemmas forces reduction
-- against `modulus = 2 ^ 64` at every use. Keeping them premise-free keeps them
-- pure `refl` readouts of `execInstr`, which is what this module is for.
step-mov-ri : ∀ {prog s r n}
            → fetch prog (pc s) ≡ just (mov (reg r) (imm n))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (W.norm n) ; pc = pc s + 1 })
step-mov-ri ft rewrite ft = refl

-- mov ← an operand read (step-mov-rm's `rewrite`, at any operands)
exec-mov : ∀ {prog s dst src v} → readOperand s src ≡ just v
         → execInstr prog s (mov dst src) ≡ just (record (writeOperand s dst v) { pc = pc s + 1 })
exec-mov rd rewrite rd = refl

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

-- cmp reg, imm: sets flags.
step-cmp-ri : ∀ {prog s r n}
            → fetch prog (pc s) ≡ just (cmp (reg r) (imm n))
            → step-not-halted prog s
              ≡ just (record s { flags = mkflags (readReg (regs s) r ≡ᵇ W.norm n)
                                                 (readReg (regs s) r <ᵇ W.norm n) (readReg (regs s) r W.<ˢ W.norm n)
                               ; pc = pc s + 1 })
step-cmp-ri ft rewrite ft = refl

-- cmp of two operand reads, at any operands: `Semantics.cmp-on` on the reads
exec-cmp : ∀ {prog s a b x y} → readOperand s a ≡ just x → readOperand s b ≡ just y
         → execInstr prog s (cmp a b) ≡ just (record s { pc = pc s + 1 ; flags = mkflags (x ≡ᵇ y) (x <ᵇ y) (x W.<ˢ y) })
exec-cmp {prog} {s} ra rb = cong₂ (cmp-on s) ra rb

-- cmp [mem], imm (reads memory — needs the read value).
-- D488 (a3): cmp reg, mem — the cells' check against the limit's word
step-cmp-rm : ∀ {prog s r m v}
            → fetch prog (pc s) ≡ just (cmp (reg r) (mem m))
            → readMem (memory s) (effectiveAddr s m) ≡ just v
            → step-not-halted prog s
              ≡ just (record s { flags = mkflags (readReg (regs s) r ≡ᵇ v) (readReg (regs s) r <ᵇ v) (readReg (regs s) r W.<ˢ v) ; pc = pc s + 1 })
step-cmp-rm {prog} {s} {r} {m} ft rd = trans (fetch-exec {prog} ft) (exec-cmp {prog} {s} {reg r} {mem m} refl rd)

step-cmp-mi : ∀ {prog s m n v}
            → fetch prog (pc s) ≡ just (cmp (mem m) (imm n))
            → readMem (memory s) (effectiveAddr s m) ≡ just v
            → step-not-halted prog s
              ≡ just (record s { flags = mkflags (v ≡ᵇ W.norm n) (v <ᵇ W.norm n) (v W.<ˢ W.norm n) ; pc = pc s + 1 })
step-cmp-mi {prog} {s} {m} {n} ft rd = trans (fetch-exec {prog} ft) (exec-cmp {prog} {s} {mem m} {imm n} rd refl)

-- THE CALL (D098): read the target through the closure register, push the
-- return address one slot down, and transfer control. A fetch and a READ, like
-- `step-mov-rm` — the read being the closure record's code cell.
step-call : ∀ {prog s m v}
          → fetch prog (pc s) ≡ just (call (mem m))
          → readMem (memory s) (effectiveAddr s m) ≡ just v
          → step-not-halted prog s
            ≡ just (record s { regs   = writeReg (regs s) rsp (readReg (regs s) rsp ∸ slot-size)
                             ; memory = writeMem (memory s) (readReg (regs s) rsp ∸ slot-size)
                                                 (pc s + 1)
                             ; pc     = v })
step-call ft rd rewrite ft | rd = refl

-- D245: THE DIRECT CALL: resolve the label as `jmp` does, push the return
-- address as `call` does, transfer.
step-call-l : ∀ {prog s n tgt}
            → fetch prog (pc s) ≡ just (call-l n)
            → find-label prog n ≡ just tgt
            → step-not-halted prog s
              ≡ just (record s { regs   = writeReg (regs s) rsp (readReg (regs s) rsp ∸ slot-size)
                               ; memory = writeMem (memory s) (readReg (regs s) rsp ∸ slot-size)
                                                   (pc s + 1)
                               ; pc     = tgt })
step-call-l ft fl rewrite ft | fl = refl

-- THE RETURN (D095): pop the address at `[%rsp]`, raise `%rsp` by a slot and
-- jump there. Same shape as `step-mov-rm` — a fetch and a READ — which is why
-- the correspondence needs the pending-return component before it can use
-- this: the read is exactly the cell `RetAddrs` describes.
step-ret : ∀ {prog s v}
         → fetch prog (pc s) ≡ just ret
         → readMem (memory s) (readReg (regs s) rsp) ≡ just v
         → step-not-halted prog s
           ≡ just (record s { regs = writeReg (regs s) rsp (readReg (regs s) rsp + slot-size)
                            ; pc = v })
step-ret ft rd rewrite ft | rd = refl

-- add reg, imm
-- Plan 0.70 phase C: the machine adds MODULARLY, so this says `⊕` — D054's
-- "wraparound is correct, defined semantics, not something the programmer or
-- the compiler must prove absent". There is NO no-overflow premise here and
-- there must not be one: that would be the "narrow regime where the impossible
-- accidentally holds" D054 names as the thing to avoid.
--
-- A consumer that needs plain `+` converts with `Once.Word.Width.⊕≡+`, paying
-- the `< modulus` obligation there. Every `add` the compiler emits computes an
-- ADDRESS (`rsp`, `r15`) or `out-nz`'s 0/1 flag — never a user `Int`, which
-- goes through the Arith backend over `Once.Word` and wraps there by design. So that obligation is a LAYOUT
-- bound of the `HeapRoom`/`StackRoom`/`CallRoom` family (D087: a parameter,
-- not a postulate), never an assumption about what user values do.
-- add of two operand reads (step-add-ri's `rewrite`, at any operands)
exec-add : ∀ {prog s dst src d v} → readOperand s dst ≡ just d → readOperand s src ≡ just v
         → execInstr prog s (add dst src)
           ≡ just (record (writeOperand s dst (d W.⊕ v)) { pc = pc s + 1 ; flags = updateFlags (d W.⊕ v) d })
exec-add rd rv rewrite rd | rv = refl

step-add-ri : ∀ {prog s r n}
            → fetch prog (pc s) ≡ just (add (reg r) (imm n))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r W.⊕ W.norm n)
                               ; flags = updateFlags (readReg (regs s) r W.⊕ W.norm n)
                                                     (readReg (regs s) r)
                               ; pc = pc s + 1 })
step-add-ri {prog} {s} {r} {n} ft = trans (fetch-exec {prog} ft) (exec-add {prog} {s} {reg r} {imm n} refl refl)

-- plan 0.108: sbb reg, reg (the branch-free `≠ 0`: `sbb rax, rax`)
step-sbb-rr : ∀ {prog s r r'}
            → fetch prog (pc s) ≡ just (sbb (reg r) (reg r'))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r
                                          ((readReg (regs s) r W.⊖ readReg (regs s) r')
                                             W.⊖ (if Flags.cf (flags s) then 1 else 0))
                               ; flags = updateFlags ((readReg (regs s) r W.⊖ readReg (regs s) r')
                                                        W.⊖ (if Flags.cf (flags s) then 1 else 0))
                                                     (readReg (regs s) r)
                               ; pc = pc s + 1 })
step-sbb-rr ft rewrite ft = refl

-- plan 0.108: what `cmp x, 1 ; sbb r, r ; add r, 1` leaves — `x ≠ 0`, as 0/1.
-- Top-level and over plain numbers, so the block-step does not elaborate the
-- arithmetic against its state records.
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
    go zero    _   = WL.sbb-zero (WL.1<modulus (s≤s z≤n))
    go (suc zero)    rng = WL.sbb-pos 1 rng (WL.1<modulus (s≤s z≤n))
    go (suc (suc k)) rng = WL.sbb-pos (suc (suc k)) rng (WL.1<modulus (s≤s z≤n))

-- sub reg, imm
-- Plan 0.70 phase C: the machine subtracts MODULARLY, so this says `⊖`. A
-- consumer that knows the subtraction does not borrow converts to `∸` with
-- `Once.Word.Width.⊖≡∸` — which is exactly what the `fits`/`room` premises
-- beside every stack reservation already supply.
-- sub of two operand reads (step-sub-ri's `rewrite`, at any operands)
exec-sub : ∀ {prog s dst src d v} → readOperand s dst ≡ just d → readOperand s src ≡ just v
         → execInstr prog s (sub dst src)
           ≡ just (record (writeOperand s dst (d W.⊖ v)) { pc = pc s + 1 ; flags = updateFlags (d W.⊖ v) d })
exec-sub rd rv rewrite rd | rv = refl

step-sub-ri : ∀ {prog s r n}
            → fetch prog (pc s) ≡ just (sub (reg r) (imm n))
            → step-not-halted prog s
              ≡ just (record s { regs = writeReg (regs s) r (readReg (regs s) r W.⊖ W.norm n)
                               ; flags = updateFlags (readReg (regs s) r W.⊖ W.norm n)
                                                     (readReg (regs s) r)
                               ; pc = pc s + 1 })
step-sub-ri {prog} {s} {r} {n} ft = trans (fetch-exec {prog} ft) (exec-sub {prog} {s} {reg r} {imm n} refl refl)

-- jmp: jump to the resolved label.
step-jmp : ∀ {prog s n tgt}
         → fetch prog (pc s) ≡ just (jmp n)
         → find-label prog n ≡ just tgt
         → step-not-halted prog s ≡ just (record s { pc = tgt })
step-jmp ft fl rewrite ft | fl = refl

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

-- je taken / not taken (driven by zf).
step-je-taken : ∀ {prog s n tgt}
              → fetch prog (pc s) ≡ just (je n)
              → zf (flags s) ≡ true
              → find-label prog n ≡ just tgt
              → step-not-halted prog s ≡ just (record s { pc = tgt })
step-je-taken {prog} {s} {n} ft zf-eq fl = trans (fetch-exec {prog} ft) (trans (je-exec {prog} {s} {n} zf-eq) (cong (land s) fl))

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

-- Plan 0.123 A.4: the room check's instructions. `cmp` of two registers, the
-- forward skip taken or not (driven by CF or ZF), and its `1:` target.
step-cmp-rr : ∀ {prog s r r'}
            → fetch prog (pc s) ≡ just (cmp (reg r) (reg r'))
            → step-not-halted prog s
              ≡ just (record s { flags = mkflags (readReg (regs s) r ≡ᵇ readReg (regs s) r')
                                                 (readReg (regs s) r <ᵇ readReg (regs s) r') (readReg (regs s) r W.<ˢ readReg (regs s) r')
                               ; pc = pc s + 1 })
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

-- plan 0.159: a room check's jump to the Host's `once_exhausted` falls through when it passes
-- (`ja`: carry or zero set, below or equal; `jae`: carry set, below)
step-ja-not : ∀ {prog s nm}
            → fetch prog (pc s) ≡ just (ja-sym nm)
            → (cf (flags s) ∨ zf (flags s)) ≡ true
            → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-ja-not {prog} {s} ft be = trans (fetch-exec {prog} ft) (cong (λ b → jump-fwd s (not b) nothing) be)

step-jae-not : ∀ {prog s nm}
             → fetch prog (pc s) ≡ just (jae-sym nm)
             → cf (flags s) ≡ true
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-jae-not {prog} {s} ft be = trans (fetch-exec {prog} ft) (cong (λ b → jump-fwd s (not b) nothing) be)

step-local-1 : ∀ {prog s}
             → fetch prog (pc s) ≡ just local-1
             → step-not-halted prog s ≡ just (record s { pc = pc s + 1 })
step-local-1 ft rewrite ft = refl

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

-- a scan at a fetched instruction: it looks at that instruction first
fl1-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-1 prog i ≡ find-local-1-go (x ∷ drop (suc i) prog) i
fl1-at {prog} {i} f = cong (λ l → find-local-1-go l i) (drop-fetch {prog} {i} f)

fl2-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-2 prog i ≡ find-local-2-go (x ∷ drop (suc i) prog) i
fl2-at {prog} {i} f = cong (λ l → find-local-2-go l i) (drop-fetch {prog} {i} f)

-- (the other tree walks W4) a cell's push skipped at a null: past the checked push, the next `3:`
fl3-at : ∀ {prog i x} → fetch prog i ≡ just x → find-local-3 prog i ≡ find-local-3-go (x ∷ drop (suc i) prog) i
fl3-at {prog} {i} f = cong (λ l → find-local-3-go l i) (drop-fetch {prog} {i} f)

find-local-3-past-push : ∀ {prog i nm r}
  → fetch prog i ≡ just (cmp (reg r15) (reg rsp)) → fetch prog (1 + i) ≡ just (jae-sym nm)
  → fetch prog (2 + i) ≡ just (push (reg r)) → fetch prog (3 + i) ≡ just local-3
  → find-local-3 prog i ≡ just (3 + i)
find-local-3-past-push {prog} {i} f0 f1 f2 f3 =
  trans (fl3-at {prog} {i} f0) (trans (fl3-at {prog} {1 + i} f1) (trans (fl3-at {prog} {2 + i} f2) (fl3-at {prog} {3 + i} f3)))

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

-- D492: past the limit's store (`mov %rsp, %r11 ; sub $n, %r11 ; mov %r11, m`)
find-local-1-past-lower : ∀ {prog i r n m}
  → fetch prog i ≡ just (mov (reg r) (reg rsp)) → fetch prog (suc i) ≡ just (sub (reg r) (imm n))
  → fetch prog (suc (suc i)) ≡ just (mov (mem m) (reg r)) → fetch prog (suc (suc (suc i))) ≡ just local-1
  → find-local-1 prog i ≡ just (suc (suc (suc i)))
find-local-1-past-lower {prog} {i} f1 f2 f3 f4 =
  trans (fl1-at {prog} {i} f1) (trans (fl1-at {prog} {suc i} f2)
    (trans (fl1-at {prog} {suc (suc i)} f3) (fl1-at {prog} {suc (suc (suc i))} f4)))

-- D492: past the region's check and the limit's store, the next `2:`
-- (`lea ; cmp ; ja once_exhausted ; mov ; sub ; mov ; 2:`)
find-local-2-past-lower : ∀ {prog i r b d n nm m}
  → fetch prog i ≡ just (lea r (base+disp b d)) → fetch prog (suc i) ≡ just (cmp (reg r) (reg rsp))
  → fetch prog (2 + i) ≡ just (ja-sym nm) → fetch prog (3 + i) ≡ just (mov (reg r) (reg rsp))
  → fetch prog (4 + i) ≡ just (sub (reg r) (imm n)) → fetch prog (5 + i) ≡ just (mov (mem m) (reg r))
  → fetch prog (6 + i) ≡ just local-2
  → find-local-2 prog i ≡ just (6 + i)
find-local-2-past-lower {prog} {i} f1 f2 f3 f4 f5 f6 f7 =
  trans (fl2-at {prog} {i} f1) (trans (fl2-at {prog} {suc i} f2) (trans (fl2-at {prog} {2 + i} f3)
    (trans (fl2-at {prog} {3 + i} f4) (trans (fl2-at {prog} {4 + i} f5) (trans (fl2-at {prog} {5 + i} f6)
      (fl2-at {prog} {6 + i} f7))))))

------------------------------------------------------------------------
-- Chaining: a `Steps prog k s s'` is k consecutive non-halting steps.
-- Each link's post-state s' is FORCED by its `step-not-halted ≡ just s'`
-- equation, so the intermediate states are inferred from the step-lemmas;
-- only the phase's final state must be written. `exec-steps` discharges
-- the fuel split. (Build on `exec-1`; never touches a memory pattern.)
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
