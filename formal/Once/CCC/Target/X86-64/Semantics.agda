-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.Semantics
--
-- Operational semantics for the x86-64 instruction subset.
-- Defines how instructions modify machine state.
--
-- Restored from `Once.Target.X86.Semantics` (deleted in commit
-- 5ec55198 when X86v3 / DirectSim consolidated). This module
-- provides the clean `Program / State / step / exec / run` shape
-- that downstream proofs work against; DirectSim remains as the
-- lower-level proof engineering tool.
--
-- Trust point: the BODY of `execInstr` (clause-by-clause). Reviewer
-- compares each case against Intel SDM. No separate matches-spec
-- axiom — same convention as CompCert's `Asm.v`.
--
-- Based on the Sail x86-64 formal specification from REMS project.
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.Semantics where

open import Once.CCC.Target.X86-64.Syntax
open import Once.Target.X86-64.PhysReg using (Reg; rax; rbx; rcx; rdx; rsi; rdi; rbp; rsp; r8; r9; r10; r11; r12; r13; r14; r15)
open import Once.CCC.Label using (Label; _≡ᵇᴸ_; thunk; module LabelId)
open LabelId using (idx)
-- Plan 0.70 phase C (PROBE): the machine's arithmetic is MODULAR.
import Once.Spec.Word as W64
import Once.Word as W64L
module W = W64.Width 64
  using (_⊕_; _⊖_; _⊗_; modulus; modulus≢0; fromℤ; toℤ; norm; _<ˢ_; _/ˢ_; _%ˢ_; negOne; intMin)
module WL = W64L.WidthLaws 64
  using (1<modulus; norm-id; sbb-pos; sbb-zero; ⊕-normʳ; ⊕≡+; ⊖-normʳ; ⊖≡∸)

import Data.Integer.Base
import Data.Integer.DivMod
import Data.Nat.Base
import Data.Nat.Properties
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≡ᵇ_; _%_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; not)
import Data.Bool
open import Data.List.Base using ([]; _∷_; drop)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Function.Base using (case_of_)

------------------------------------------------------------------------
-- Machine State
------------------------------------------------------------------------

-- | 64-bit word (represented as ℕ for simplicity)
Word : Set
Word = ℕ

-- | Register file: mapping from registers to values
record RegFile : Set where
  constructor mkregfile
  field
    get-rax : Word
    get-rbx : Word
    get-rcx : Word
    get-rdx : Word
    get-rsi : Word
    get-rdi : Word
    get-rbp : Word
    get-rsp : Word
    get-r8  : Word
    get-r9  : Word
    get-r10 : Word
    get-r11 : Word
    get-r12 : Word
    get-r13 : Word
    get-r14 : Word
    get-r15 : Word

open RegFile

-- | Read a register
readReg : RegFile → Reg → Word
readReg rf rax = get-rax rf
readReg rf rbx = get-rbx rf
readReg rf rcx = get-rcx rf
readReg rf rdx = get-rdx rf
readReg rf rsi = get-rsi rf
readReg rf rdi = get-rdi rf
readReg rf rbp = get-rbp rf
readReg rf rsp = get-rsp rf
readReg rf r8  = get-r8 rf
readReg rf r9  = get-r9 rf
readReg rf r10 = get-r10 rf
readReg rf r11 = get-r11 rf
readReg rf r12 = get-r12 rf
readReg rf r13 = get-r13 rf
readReg rf r14 = get-r14 rf
readReg rf r15 = get-r15 rf

-- | Write a register
writeReg : RegFile → Reg → Word → RegFile
writeReg rf rax v = record rf { get-rax = v }
writeReg rf rbx v = record rf { get-rbx = v }
writeReg rf rcx v = record rf { get-rcx = v }
writeReg rf rdx v = record rf { get-rdx = v }
writeReg rf rsi v = record rf { get-rsi = v }
writeReg rf rdi v = record rf { get-rdi = v }
writeReg rf rbp v = record rf { get-rbp = v }
writeReg rf rsp v = record rf { get-rsp = v }
writeReg rf r8  v = record rf { get-r8 = v }
writeReg rf r9  v = record rf { get-r9 = v }
writeReg rf r10 v = record rf { get-r10 = v }
writeReg rf r11 v = record rf { get-r11 = v }
writeReg rf r12 v = record rf { get-r12 = v }
writeReg rf r13 v = record rf { get-r13 = v }
writeReg rf r14 v = record rf { get-r14 = v }
writeReg rf r15 v = record rf { get-r15 = v }

-- ADDRESSES ARE NOT VALUES (plan 0.70 phase A).
--
-- The machine word has been doing two jobs under one name. As a VALUE it is
-- what `Int` computes, and D054 already settled that this is MODULAR. As an
-- ADDRESS it is what memory is indexed by and what the layout separation
-- (`hfront ≤ lo ≤ %rsp`) is ORDERED by — and modular arithmetic supplies
-- neither that order nor the cancellation `slot-addr-inj` needs.
--
-- Naming them apart is the first step of making the machine finite. Both are
-- `ℕ` today, so this is definitionally a no-op; what changes is that the two
-- roles are now VISIBLE, and phases B/C can move them separately.
Addr : Set
Addr = ℕ

-- | Memory: mapping from addresses to values
Memory : Set
Memory = Addr → Maybe Word

readMem : Memory → Addr → Maybe Word
readMem m addr = m addr

writeMem : Memory → Addr → Word → Memory
writeMem m addr val = λ a → if a ≡ᵇ addr then just val else m a

-- | Flags register (simplified: just zero / carry / sign)
record Flags : Set where
  constructor mkflags
  field
    zf : Bool
    cf : Bool
    sf : Bool

open Flags

-- | Machine state
record State : Set where
  constructor mkstate
  field
    regs   : RegFile
    memory : Memory
    flags  : Flags
    pc     : ℕ
    halted : Bool

open State

------------------------------------------------------------------------
-- Initial state
------------------------------------------------------------------------

emptyMemory : Memory
emptyMemory = λ _ → nothing

initFlags : Flags
initFlags = mkflags false false false

------------------------------------------------------------------------
-- THE ENTRY MEMORY LAYOUT (plan 0.54 rung D).
--
-- The loader hands `main` a stack; `_start` points `%r15` at the heap pool
-- (`Once.Target.X86-64`: `leaq once_heap_base(%rip), %r15`). The two regions
-- then grow TOWARDS each other — the heap up (`add r15, n*8`), the stack down
-- (`sub rsp, n*8`) — so all the disjointness the correspondence needs follows
-- from ONE inequality, `heap-frontier ≤ %rsp`, carried per step. No maximum
-- stack depth has to be known (it cannot be: a SigOp's stack use is outside the
-- model), and no address has to be pinned (different systems, different memory
-- sizes — only the ordering matters).
--
-- `%rsp`'s entry value is therefore OPAQUE: the one thing the loader tells us.
-- (The heap base WAS 0 "without loss of generality" — addresses are ℕ and only
-- the relative order matters.)
-- D367: …BUT NOT AT 0. A heap pointer is a WORD, and the cata walk's stacks
-- branch on a cell that holds either the sentinel's tag 0 or a μ node's
-- address — so an address of 0 would read as the empty stack. The heap base
-- is therefore one word up (`heap-base`), and the loader's stack top is above
-- it (`stack-top = heap-base + stack-span`, the span opaque): the order is
-- still all that is assumed, now with the one fact that the first heap word
-- is not address 0. `%r15` starts at the base — what `_start`'s symbol load
-- puts there anyway — so the entry correspondence's frontier IS the base.
heap-base : Word
heap-base = 8

postulate
  stack-span : Word         -- how far above the heap base the loader's %rsp sits

-- D472: the region's first 64 words are the allocator record (`SMCore.rec-size`
-- words of 8 bytes).
-- The model places every data symbol at `heap-base` and the region (`%r15`'s
-- start) here, past it: the record (the program's `.bss`) and the Host's region
-- are two disjoint areas, each addressed only by offsets inside it — the same
-- w.l.o.g. ordering the heap's base already is (D367)
heap-front : Word
heap-front = heap-base + 64 * 8

stack-top : Word            -- the %rsp the loader hands `main`
stack-top = heap-front + stack-span

emptyRegFile : RegFile
emptyRegFile = mkregfile 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0

-- Plan 0.107: the environment hands the program over AT ITS ENTRY POINT.
initStateAt : ℕ → State
initStateAt e = mkstate (writeReg (writeReg emptyRegFile rsp stack-top) r15 heap-front) emptyMemory initFlags e false

initState : State
initState = initStateAt 0

------------------------------------------------------------------------
-- Operand evaluation
------------------------------------------------------------------------

effectiveAddr : State → Mem → Addr
effectiveAddr s (base r)         = readReg (regs s) r
effectiveAddr s (base+disp r d)  = readReg (regs s) r + d
effectiveAddr s (rip+disp d)     = pc s + d
-- Plan 0.63 (D089): the operand now carries the label's IDENTITY, so the
-- address it yields is `idx` — numerically the same value this returned
-- before, when the payload was the bare counter. That this is a FICTION (a
-- label number is not an instruction index) is D081's open question, recorded
-- in plan 0.63's FINDING and owned by `events-running-call`; D089 neither
-- fixes nor worsens it.
-- D096: this clause is now UNREACHABLE FROM EMITTED CODE. The only producer of
-- a `rip+label` operand is `lea` (`AbstractToX86`: `lea rax (rip+label n)`),
-- and `execInstr` resolves that one against the program rather than coming
-- here. It survives only because `effectiveAddr` is total over `Mem`; a
-- `rip+label` inside a `mem` operand is not something codegen emits, and if it
-- ever is, it must resolve the same way — not through this line.
effectiveAddr s (rip+label n)    = idx n
-- Plan 0.107: the runtime's only data symbol is the `.bss` heap, placed at 0
-- without loss of generality (only the order of addresses matters).
effectiveAddr s (rip+sym _ d)    = heap-base + d

readOperand : State → Operand → Maybe Word
readOperand s (reg r) = just (readReg (regs s) r)
readOperand s (mem m) = readMem (memory s) (effectiveAddr s m)
readOperand s (imm n) = just (W.norm n)

writeOperand : State → Operand → Word → State
writeOperand s (reg r) v = record s { regs = writeReg (regs s) r v }
writeOperand s (mem m) v = record s { memory = writeMem (memory s) (effectiveAddr s m) v }
writeOperand s (imm _) _ = s

------------------------------------------------------------------------
-- Flags helper
------------------------------------------------------------------------

updateFlags : Word → Word → Flags
updateFlags result _ = mkflags (result ≡ᵇ 0) false false

_<ᵇ_ : ℕ → ℕ → Bool
zero <ᵇ zero  = false
zero <ᵇ suc _ = true
suc _ <ᵇ zero  = false
suc m <ᵇ suc n = m <ᵇ n

------------------------------------------------------------------------
-- Label resolution for jumps.
--
-- Plan 0.27: jumps are LABEL-based (matching Emit, which renders `jmp n`
-- as `jmp .L<n>` and lets the assembler resolve the target). The previous
-- semantics treated the operand as a forward-relative offset
-- (`pc + 1 + target`), which (a) did not match Emit and (b) made BACKWARD
-- jumps — i.e. loops — inexpressible. `find-label prog n` scans the
-- program for `label n` and returns its absolute pc, so a jump can target
-- a label appearing EARLIER in the program (a loop back-edge) as well as
-- later. This is the control-flow needed for the recursion-scheme
-- worklist loops (A2).
------------------------------------------------------------------------

-- find-label's scanner, lifted to top-level so the abstract↔x86
-- correspondence proofs can induct on it (Plan 0.32 Phase D composition).
find-label-go : Label → Program → ℕ → Maybe ℕ
find-label-go target []             _ = nothing
find-label-go target (label m ∷ is) i = if m ≡ᵇᴸ target then just i else find-label-go target is (suc i)
{-# CATCHALL #-}
find-label-go target (_       ∷ is) i = find-label-go target is (suc i)

find-label : Program → Label → Maybe ℕ
find-label prog target = find-label-go target prog 0

-- Plan 0.123 A.4: the next `1:` at or after index `from` (GNU `as`'s `1f`).
find-local-1-go : Program → ℕ → Maybe ℕ
find-local-1-go []             i = nothing
find-local-1-go (local-1 ∷ is) i = just i
{-# CATCHALL #-}
find-local-1-go (_ ∷ is)       i = find-local-1-go is (suc i)

find-local-1 : Program → ℕ → Maybe ℕ
find-local-1 prog from = find-local-1-go (drop from prog) from

-- D492: the next `2:` (GNU `as`'s `2f`)
find-local-2-go : Program → ℕ → Maybe ℕ
find-local-2-go []             i = nothing
find-local-2-go (local-2 ∷ is) i = just i
{-# CATCHALL #-}
find-local-2-go (_ ∷ is)       i = find-local-2-go is (suc i)

find-local-2 : Program → ℕ → Maybe ℕ
find-local-2 prog from = find-local-2-go (drop from prog) from

-- plan 0.159 shape 1: the next `3:`, one instruction at a time
is-l3 : Instr → Bool
is-l3 local-3 = true
{-# CATCHALL #-}
is-l3 _       = false

l3-or : Bool → ℕ → Maybe ℕ → Maybe ℕ
l3-or true  i _ = just i
l3-or false i r = r

find-local-3-go : Program → ℕ → Maybe ℕ
find-local-3-go []       i = nothing
find-local-3-go (x ∷ is) i = l3-or (is-l3 x) i (find-local-3-go is (suc i))

find-local-3 : Program → ℕ → Maybe ℕ
find-local-3 prog from = find-local-3-go (drop from prog) from

------------------------------------------------------------------------
-- Instruction semantics
------------------------------------------------------------------------

-- D492: a forward skip, taken to the label found (a missing label halts), else on
-- plan 0.159: when a conditional jump to a symbol jumps: `ja` above (CF and ZF clear), `jae` above or equal (CF clear)
ja-fires jae-fires : State → Bool
ja-fires s  = not (cf (flags s) ∨ zf (flags s))
jae-fires s = not (cf (flags s))

jump-fwd : State → Bool → Maybe ℕ → Maybe State
jump-fwd s true  (just pc') = just (record s { pc = pc' })
jump-fwd s true  nothing    = just (record s { halted = true })
jump-fwd s false _          = just (record s { pc = pc s + 1 })

-- (plan 0.159 C11) a signed product into rdx:rax
mul-wide : State → Data.Integer.Base.ℤ → State
mul-wide s p = record s { regs = writeReg (writeReg (regs s) rax (W.fromℤ p)) rdx (W.fromℤ (Data.Integer.DivMod._/ℕ_ p W.modulus {{W.modulus≢0}})) ; pc = pc s + 1 }

-- D763: `imul r, src` once the source is read (`execInstr`'s clause)
imul-on : State → Reg → Maybe Word → Maybe State
imul-on s r nothing  = nothing
imul-on s r (just v) =
  let d      = readReg (regs s) r
      result = d W.⊗ v
  in just (record s { regs  = writeReg (regs s) r result
                    ; pc    = pc s + 1
                    ; flags = updateFlags result d })

-- PROTOTYPE (plan 0.165 step 3): the dividend's sign into rdx; the signed divide of rax (sign-extended into rdx)
-- by a word, a zero divisor or `intMin / −1` a fault
sign-on : State → State
sign-on s = record s { regs = writeReg (regs s) rdx (if readReg (regs s) rax W.<ˢ 0 then W.negOne else 0) ; pc = pc s + 1 }

-- `cmp a, b` on its two operands' words: the flags of `a − b` (ZF equal, CF unsigned less, SF signed
-- less), nothing when either read fails. Named, as `idiv-on`, so a step lemma is `cong₂` on the reads.
cmp-on : State → Maybe Word → Maybe Word → Maybe State
cmp-on s nothing   _         = nothing
cmp-on s (just v1) nothing   = nothing
cmp-on s (just v1) (just v2) = just (record s { pc = pc s + 1 ; flags = mkflags (v1 ≡ᵇ v2) (v1 <ᵇ v2) (v1 W.<ˢ v2) })

idiv-on : State → Maybe Word → Maybe State
idiv-on s nothing  = nothing
idiv-on s (just v) =
  let a = readReg (regs s) rax
  in if (v ≡ᵇ 0) ∨ ((a ≡ᵇ W.intMin) Data.Bool.∧ (v ≡ᵇ W.negOne)) then nothing
     else just (record s { regs = writeReg (writeReg (regs s) rax (a W./ˢ v)) rdx (a W.%ˢ v) ; pc = pc s + 1 })

-- (plan 0.165 C1) a conditional jump on a `cmp`'s flags (`sf`: the signed less, SF ≠ OF)
ccHolds : Cc → Flags → Bool
ccHolds cc-e  f = zf f
ccHolds cc-ne f = not (zf f)
ccHolds cc-l  f = sf f
ccHolds cc-ge f = not (sf f)
ccHolds cc-g  f = not (sf f ∨ zf f)
ccHolds cc-le f = sf f ∨ zf f

-- (plan 0.165 step 1) `set<cc> r8` (Intel SDM, SETcc r/m8): the register's low byte := 1 if the condition
-- holds of the flags, else 0; its upper bytes kept. `movzb d r`, printed `movzbq r8, d` (MOVZX r64, r/m8): d := the low byte of r (destination first, as `Emit.showInstr`).
lowByte : Word → Word
lowByte w = w % 256

setLow : Word → Bool → Word
setLow w b = (w ∸ lowByte w) + (if b then 1 else 0)

execInstr : Program → State → Instr → Maybe State

execInstr prog s (mov dst src) =
  case readOperand s src of λ where
    nothing  → nothing
    (just v) → just (record (writeOperand s dst v) { pc = pc s + 1 })

-- THE CODE-ADDRESS DEFECT, FIXED (D096). `lea r, .L_thunk_ℓ(%rip)` used to
-- yield `effectiveAddr … (rip+label ℓ) = idx ℓ` — the label's IDENTITY, D089's
-- local counter — which is not a position in anything. This machine is
-- INDEX-ADDRESSED: `pc` is a position in `prog`, `find-label` returns one, and
-- `jmp`/`je`/`ret` all move `pc` to one. So the faithful value of a code
-- address is the label's INDEX, and it is resolved here, exactly as `jmp`
-- resolves its target — an absent label halts, as there too.
--
-- This was not a coarser view of the CPU, it was WRONG: real hardware yields
-- the label's address, and a value produced here is later JUMPED TO by `call`
-- (`call *0x8(%r12)`), so under the old clause the modelled machine and the
-- real one part company on any program that applies a closure. That made
-- `x86-64-loader-faithful` false for those programs — the fiction was hiding
-- inside the trusted axiom. It went unnoticed because until D092 the abstract
-- call was the identity, so nothing in the proof cone used the value as an
-- address.
execInstr prog s (lea r (rip+label ℓ)) =
  case find-label prog (thunk ℓ) of λ where
    (just j) → just (record s { regs = writeReg (regs s) r j ; pc = pc s + 1 })
    nothing  → just (record s { halted = true })

{-# CATCHALL #-}
execInstr prog s (lea r m) =
  just (record s { regs = writeReg (regs s) r (effectiveAddr s m)
                 ; pc = pc s + 1 })

execInstr prog s (add dst src) =
  case readOperand s dst of λ where
    nothing  → nothing
    (just d) → case readOperand s src of λ where
      nothing  → nothing
      (just v) →
        let result = d W.⊕ v
        in just (record (writeOperand s dst result)
                 { pc    = pc s + 1
                 ; flags = updateFlags result d })

execInstr prog s (sub dst src) =
  case readOperand s dst of λ where
    nothing  → nothing
    (just d) → case readOperand s src of λ where
      nothing  → nothing
      (just v) →
        let result = d W.⊖ v
        in just (record (writeOperand s dst result)
                 { pc    = pc s + 1
                 ; flags = updateFlags result d })

execInstr prog s (sbb dst src) =
  case readOperand s dst of λ where
    nothing  → nothing
    (just d) → case readOperand s src of λ where
      nothing  → nothing
      (just v) →
        let result = (d W.⊖ v) W.⊖ (if Flags.cf (flags s) then 1 else 0)
        in just (record (writeOperand s dst result)
                 { pc    = pc s + 1
                 ; flags = updateFlags result d })

-- D763: `imul dst, src` (Intel SDM, IMUL, the two-operand form `IMUL r64, r/m64`, and the
-- three-operand `IMUL r64, r/m64, imm32` with r/m64 = dst): dst := the low 64 bits of
-- dst × src. The low word of a two's-complement product is the low word of the unsigned
-- product of the two words, so on this model's words (ℕ below 2^64) it is `⊗`, the product
-- mod 2^64 — the wrap-around of the Spec's `Int` `*` (D054). An immediate is read as
-- every immediate here (`readOperand`: `norm n`); the lowering gives only `n < 2^31`,
-- where the sign extension of imm32 is `n`. Flags: the SDM leaves ZF and SF undefined
-- and sets CF = OF = signed overflow; the model sets them as `add`'s (ZF from the
-- result, CF and SF clear), the same approximation `add`/`sub` make: nothing branches on
-- the flags of an arithmetic instruction (a branch follows its own `cmp`/`test`).
-- (`imul-on`: the clause on the source's word, read or not.)
execInstr prog s cqto = just (sign-on s)
execInstr prog s (idiv src) = idiv-on s (readOperand s src)
-- (plan 0.159 C11; Intel SDM) IMUL's three-operand form, the low word; its one-operand form, the signed product's
-- two words; SAR, the signed word shifted (rounded down); LEA, flags unchanged
execInstr prog s (imul3 d a n) = just (record s { regs = writeReg (regs s) d (readReg (regs s) a W.⊗ W.norm n) ; pc = pc s + 1 })
execInstr prog s (imul1 r) = just (mul-wide s (W.toℤ (readReg (regs s) rax) Data.Integer.Base.* W.toℤ (readReg (regs s) r)))
execInstr prog s (sar r n) =
  just (record s { regs = writeReg (regs s) r (W.fromℤ (Data.Integer.DivMod._/ℕ_ (W.toℤ (readReg (regs s) r)) (2 Data.Nat.Base.^ n) {{Data.Nat.Properties.m^n≢0 2 n}})) ; pc = pc s + 1 })
execInstr prog s (leax d b i sc k) =
  just (record s { regs = writeReg (regs s) d (readReg (regs s) b W.⊕ readReg (regs s) i W.⊗ W.norm sc W.⊕ W.norm k) ; pc = pc s + 1 })
execInstr prog s (leai d a k) =
  just (record s { regs = writeReg (regs s) d (readReg (regs s) a W.⊕ W.norm k) ; pc = pc s + 1 })
execInstr prog s (clr r) =
  just (record s { regs = writeReg (regs s) r 0 ; flags = mkflags true false false ; pc = pc s + 1 })
execInstr prog s (imul r src) = imul-on s r (readOperand s src)

execInstr prog s (setcc c r) =
  just (record (writeOperand s (reg r) (setLow (readReg (regs s) r) (ccHolds c (flags s)))) { pc = pc s + 1 })
execInstr prog s (movzb d r) =
  just (record (writeOperand s (reg d) (lowByte (readReg (regs s) r))) { pc = pc s + 1 })

execInstr prog s (cmp op1 op2) = cmp-on s (readOperand s op1) (readOperand s op2)

execInstr prog s (test op1 op2) =
  case readOperand s op1 of λ where
    nothing   → nothing
    (just v1) → case readOperand s op2 of λ where
      nothing  → nothing
      (just _) →
        just (record s { pc    = pc s + 1
                       ; flags = mkflags (v1 ≡ᵇ 0) false false })

-- Jumps target a LABEL (resolved by find-label to its absolute pc),
-- matching Emit (`jmp .L<n>`). Backward targets (loop back-edges) are
-- supported; an unresolved label halts (a malformed program).
execInstr prog s (jmp target) =
  case find-label prog target of λ where
    (just pc') → just (record s { pc = pc' })
    nothing    → just (record s { halted = true })

execInstr prog s (je target) with zf (flags s)
... | true  = case find-label prog target of λ where
                (just pc') → just (record s { pc = pc' })
                nothing    → just (record s { halted = true })
... | false = just (record s { pc = pc s + 1 })

execInstr prog s (jne target) with zf (flags s)
... | true  = just (record s { pc = pc s + 1 })
... | false = case find-label prog target of λ where
                (just pc') → just (record s { pc = pc' })
                nothing    → just (record s { halted = true })

execInstr prog s (jcc c target) = jump-fwd s (ccHolds c (flags s)) (find-label prog target)

-- Plan 0.123 A.4: below-or-equal (CF or ZF) jumps forward to the next `1:`.
execInstr prog s jbe-fwd with cf (flags s) ∨ zf (flags s)
... | true  = case find-local-1 prog (pc s + 1) of λ where
                (just pc') → just (record s { pc = pc' })
                nothing    → just (record s { halted = true })
... | false = just (record s { pc = pc s + 1 })

execInstr prog s local-1 = just (record s { pc = pc s + 1 })

-- D492: below-or-equal jumps forward to the next `2:`
execInstr prog s jbe-fwd2 = jump-fwd s (cf (flags s) ∨ zf (flags s)) (find-local-2 prog (pc s + 1))
-- …below
execInstr prog s jb-fwd2 = jump-fwd s (cf (flags s)) (find-local-2 prog (pc s + 1))
-- equal jumps forward to the next `3:`
execInstr prog s je-fwd3 = jump-fwd s (zf (flags s)) (find-local-3 prog (pc s + 1))
execInstr prog s local-3 = just (record s { pc = pc s + 1 })

execInstr prog s local-2 = just (record s { pc = pc s + 1 })

-- the room check's failure jumps to the Host's `exhausted`, outside this semantics as `call-sym` is: modeled as halt
-- (when it jumps: `ja-fires`, `jae-fires`, which the trace reads as the call, `RunTrace.matchCall`)
execInstr prog s (ja-sym _) = jump-fwd s (ja-fires s) nothing
execInstr prog s (jae-sym _) = jump-fwd s (jae-fires s) nothing

-- call: push return address, jump to target
execInstr prog s (call target) =
  case readOperand s target of λ where
    nothing     → nothing
    (just addr) →
      let retAddr = pc s + 1
          sp     = readReg (regs s) rsp
          newSp  = sp ∸ slot-size
      in just (record s { regs   = writeReg (regs s) rsp newSp
                        ; memory = writeMem (memory s) newSp retAddr
                        ; pc     = addr })

-- call-sym: External symbol call (SigOp dispatch). Outside this
-- abstract semantics' scope; modeled as halt — the SigOp /
-- interpretation layer handles the actual external call/return.
execInstr prog s (call-sym _) =
  just (record s { halted = true })

-- D245: a DIRECT call resolves its label as `jmp` does and transfers as `call`
-- does: push the return address, jump. An absent label halts.
execInstr prog s (call-l target) =
  case find-label prog target of λ where
    (just addr) →
      let retAddr = pc s + 1
          sp     = readReg (regs s) rsp
          newSp  = sp ∸ slot-size
      in just (record s { regs   = writeReg (regs s) rsp newSp
                        ; memory = writeMem (memory s) newSp retAddr
                        ; pc     = addr })
    nothing     → just (record s { halted = true })

-- ret: pop return address, jump
execInstr prog s ret =
  case readMem (memory s) (readReg (regs s) rsp) of λ where
    nothing        → nothing
    (just retAddr) →
      let sp = readReg (regs s) rsp
      in just (record s { regs = writeReg (regs s) rsp (sp + slot-size)
                        ; pc   = retAddr })

execInstr prog s (push src) =
  case readOperand s src of λ where
    nothing  → nothing
    (just v) →
      let sp    = readReg (regs s) rsp
          newSp = sp ∸ slot-size
      in just (record s { regs   = writeReg (regs s) rsp newSp
                        ; memory = writeMem (memory s) newSp v
                        ; pc     = pc s + 1 })

execInstr prog s (pop r) =
  case readMem (memory s) (readReg (regs s) rsp) of λ where
    nothing  → nothing
    (just v) →
      let sp = readReg (regs s) rsp
      in just (record s { regs = writeReg (writeReg (regs s) r v) rsp (sp + slot-size)
                        ; pc   = pc s + 1 })

execInstr prog s nop =
  just (record s { pc = pc s + 1 })

execInstr prog s ud2 =
  just (record s { halted = true })

-- syscall: external syscall. Outside abstract semantics' scope (kernel
-- transition); modeled as halt — interpretation layer dispatches
-- the actual syscall.
execInstr prog s syscall =
  just (record s { halted = true })

execInstr prog s (label _) =
  just (record s { pc = pc s + 1 })

------------------------------------------------------------------------
-- Program execution
------------------------------------------------------------------------

-- | Fetch instruction at program counter
fetch : Program → ℕ → Maybe Instr
fetch []       _       = nothing
fetch (i ∷ _)  zero    = just i
fetch (_ ∷ is) (suc n) = fetch is n

step-not-halted : Program → State → Maybe State
step-not-halted prog s = case fetch prog (pc s) of λ where
  nothing      → just (record s { halted = true })
  (just instr) → execInstr prog s instr

step : Program → State → Maybe State
step prog s = if halted s then just s else step-not-halted prog s

-- Plan 0.27 (C3): `exec` is written with `if_then_else_` + an explicit
-- `exec-cont` (which pattern-matches the `Maybe` directly) rather than the
-- nested `with halted s | step prog s | halted s'` it used before. The two
-- are DEFINITIONALLY equal on every input (so all `run`-by-`refl` examples
-- are unaffected), but the `with`-free form reduces TRANSPARENTLY: a
-- `rewrite` of a memory/register read inside `execInstr` now fires through
-- `exec`, instead of being frozen behind a generated `with`-auxiliary.
-- This is what makes the structured-recursion loop refinement proofs
-- (reading freshly-written heap cells) tractable.
exec      : ℕ → Program → State → Maybe State
exec-cont : ℕ → Program → Maybe State → Maybe State

exec zero    _    s = just s
exec (suc n) prog s = if halted s then just s else exec-cont n prog (step-not-halted prog s)

exec-cont _ _    nothing   = nothing
exec-cont n prog (just s') = if halted s' then just s' else exec n prog s'

defaultFuel : ℕ
defaultFuel = 10000

run : Program → State → Maybe State
run = exec defaultFuel
