-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.Semantics
--
-- Operational semantics for the x86-32 instruction subset.
-- Same shape as `Once.CCC.Target.X86-64.Semantics`; downstream
-- proofs work uniformly across 32/64-bit via the `ArchSemantics`
-- record.
--
-- Trust point: `execInstr`'s body. Reviewer compares each clause
-- against Intel SDM (32-bit subset).
------------------------------------------------------------------------

module Once.CCC.Target.X86-32.Semantics where

open import Once.CCC.Target.X86-32.Syntax
open import Once.Target.X86-32.PhysReg using (Reg; eax; ebx; ecx; edx; esi; edi; ebp; esp)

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
-- Plan 0.63: provenance-typed labels, shared with x86-64 (`Label` comes in
-- re-exported from `Syntax`; the scan needs its boolean equality).
open import Once.CCC.Label using (_≡ᵇᴸ_; Label; thunk)
-- PLAN 0.70 PHASE C: the machine's arithmetic is MODULAR (D054), at THIS
-- target's width — 32, which is the whole reason `Once.Word` is parameterised
-- by `bits` rather than fixed at 64.
import Once.Spec.Word as W32
import Once.Word as W32L
module W = W32.Width 32
  using (_⊕_; _⊖_; _⊗_; modulus; modulus≢0; fromℤ; toℤ; norm; _<ˢ_; _/ˢ_; _%ˢ_; negOne; intMin)
module WL = W32L.WidthLaws 32
  using (1<modulus; norm-id; norm-range; room-word; sbb-pos; sbb-zero; ⊕-normʳ; ⊕≡+; ⊖-normʳ; ⊖≡∸
        ; ⊖⊕-cancel)

------------------------------------------------------------------------
-- Machine State
------------------------------------------------------------------------

-- 32-bit word as ℕ.
Word : Set
Word = ℕ

record RegFile : Set where
  constructor mkregfile
  field
    get-eax : Word
    get-ebx : Word
    get-ecx : Word
    get-edx : Word
    get-esi : Word
    get-edi : Word
    get-ebp : Word
    get-esp : Word

open RegFile

readReg : RegFile → Reg → Word
readReg rf eax = get-eax rf
readReg rf ebx = get-ebx rf
readReg rf ecx = get-ecx rf
readReg rf edx = get-edx rf
readReg rf esi = get-esi rf
readReg rf edi = get-edi rf
readReg rf ebp = get-ebp rf
readReg rf esp = get-esp rf

writeReg : RegFile → Reg → Word → RegFile
writeReg rf eax v = record rf { get-eax = v }
writeReg rf ebx v = record rf { get-ebx = v }
writeReg rf ecx v = record rf { get-ecx = v }
writeReg rf edx v = record rf { get-edx = v }
writeReg rf esi v = record rf { get-esi = v }
writeReg rf edi v = record rf { get-edi = v }
writeReg rf ebp v = record rf { get-ebp = v }
writeReg rf esp v = record rf { get-esp = v }

-- ADDRESSES ARE NOT VALUES (plan 0.70 phase A). The machine word has been
-- doing two jobs under one name: as a VALUE it is what `Int` computes and is
-- MODULAR (D054); as an ADDRESS it indexes memory and carries the layout
-- ORDER (`hfront ≤ lo ≤ sp`), which modular arithmetic does not supply.
-- Both are `ℕ` today, so this is definitionally a no-op — it is NAMING, not a
-- check: `Addr = ℕ` is transparent, so the typechecker still cannot tell them
-- apart. Making it opaque is a separate, expensive decision (see the plan).
Addr : Set
Addr = ℕ

Memory : Set
Memory = Addr → Maybe Word

readMem : Memory → Addr → Maybe Word
readMem m addr = m addr

writeMem : Memory → Addr → Word → Memory
writeMem m addr val = λ a → if a ≡ᵇ addr then just val else m a

record Flags : Set where
  constructor mkflags
  field
    zf : Bool
    cf : Bool
    sf : Bool

open Flags

record State : Set where
  constructor mkstate
  field
    regs   : RegFile
    memory : Memory
    flags  : Flags
    pc     : ℕ
    halted : Bool

open State

emptyRegFile : RegFile
emptyRegFile = mkregfile 0 0 0 0 0 0 0 0

emptyMemory : Memory
emptyMemory = λ _ → nothing

initFlags : Flags
initFlags = mkflags false false false

------------------------------------------------------------------------
-- THE LOADER'S STACK POINTER (plan 0.66, 2026-08-17).
--
-- `initState` USED TO SET `esp` TO ZERO, and that is not a model of anything:
-- the stack grows DOWN, so a `main` handed `esp ≡ 0` underflows on its first
-- frame, and the entry correspondence's `sp-eq`/`lo-le` are not provable
-- against it. x86-64 and riscv64 both had this hole and both had it hidden by
-- a whole-cloth simulation postulate at the apex (D107); x86-32 still HAS that
-- postulate, so the model is fixed here BEFORE the correspondence exists —
-- while there is no island for a wrong model to hide in.
--
-- Stated exactly as the other two arches state it: the entry `esp` is OPAQUE —
-- the one thing the loader tells us. (The heap base WAS 0 "without loss of
-- generality".)
-- D367: …BUT NOT AT 0. A heap pointer is a WORD, and the cata walk's stacks
-- branch on a cell that holds either the sentinel's tag 0 or a μ node's
-- address — so an address of 0 would read as the empty stack. The heap base
-- is therefore one word up (`heap-base`), and the loader's stack top is above
-- it (`stack-top = heap-base + stack-span`, the span opaque): the order is
-- still all that is assumed, now with the one fact that the first heap word
-- is not address 0. `%esi` starts at the base — what `_start`'s symbol load
-- puts there anyway — so the entry correspondence's frontier IS the base.
heap-base : Word
heap-base = 4

postulate
  stack-span : Word         -- how far above the heap base the loader's %esp sits

-- D472: the region's first 64 words are the allocator record (`SMCore.rec-size`
-- words of 4 bytes).
-- The model places every data symbol at `heap-base` and the region (`%esi`'s
-- start) here, past it: the record (the program's `.bss`) and the Host's region
-- are two disjoint areas, each addressed only by offsets inside it — the same
-- w.l.o.g. ordering the heap's base already is (D367)
heap-front : Word
heap-front = heap-base + 64 * 4

stack-top : Word            -- the %esp the loader hands `main`
stack-top = heap-front + stack-span

-- Plan 0.107: the environment hands the program over AT ITS ENTRY POINT.
initStateAt : ℕ → State
initStateAt e = mkstate (writeReg (writeReg emptyRegFile esp stack-top) esi heap-front) emptyMemory initFlags e false

initState : State
initState = initStateAt 0

------------------------------------------------------------------------
-- Operand evaluation
------------------------------------------------------------------------

effectiveAddr : State → Mem → Addr
effectiveAddr s (base r)         = readReg (regs s) r
effectiveAddr s (base+disp r d)  = readReg (regs s) r + d
effectiveAddr s (label-rel n)    = n
-- Plan 0.107: the `.bss` heap symbol, placed at 0 without loss of generality.
effectiveAddr s (abs-sym _ d)    = heap-base + d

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

updateFlags : Word → Flags
updateFlags result = mkflags (result ≡ᵇ 0) false false

_<ᵇ_ : ℕ → ℕ → Bool
zero <ᵇ zero  = false
zero <ᵇ suc _ = true
suc _ <ᵇ zero  = false
suc m <ᵇ suc n = m <ᵇ n

------------------------------------------------------------------------
-- Label resolution (Plan 0.63) — the x86-64 development, ported verbatim.
--
-- `find-label prog ℓ` scans for `label ℓ` and returns its absolute pc, so a
-- jump can target a label appearing EARLIER in the program (a loop back-edge)
-- as well as later. Cross-provenance never matches (`_≡ᵇᴸ_`'s catch-all), so a
-- `c-jmp` cannot land on a closure-body entry and a call cannot land on a jump
-- label — definitionally, not by the accident of a shared counter (D082).
--
-- `find-label-go` is top-level (not a `where`) for the same reason it is on
-- x86-64: the abstract↔concrete correspondence proofs induct on it.
------------------------------------------------------------------------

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

-- D491: the next `2:` (GNU `as`'s `2f`)
-- (one instruction at a time: is it the label, else on)
is-l2 : Instr → Bool
is-l2 local-2 = true
{-# CATCHALL #-}
is-l2 _       = false

l2-or : Bool → ℕ → Maybe ℕ → Maybe ℕ
l2-or true  i _ = just i
l2-or false i r = r

find-local-2-go : Program → ℕ → Maybe ℕ
find-local-2-go []       i = nothing
find-local-2-go (x ∷ is) i = l2-or (is-l2 x) i (find-local-2-go is (suc i))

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

-- D491: a forward skip, taken to the label found (a missing label halts), else on
jump-fwd : State → Bool → Maybe ℕ → Maybe State
jump-fwd s true  (just pc') = just (record s { pc = pc' })
jump-fwd s true  nothing    = just (record s { halted = true })
jump-fwd s false _          = just (record s { pc = pc s + 1 })

-- (plan 0.159 C11) a signed product into edx:eax
mul-wide : State → Data.Integer.Base.ℤ → State
mul-wide s p = record s { regs = writeReg (writeReg (regs s) eax (W.fromℤ p)) edx (W.fromℤ (Data.Integer.DivMod._/ℕ_ p W.modulus {{W.modulus≢0}})) ; pc = pc s + 1 }

-- D762: `imul r, src` once the source is read (`execInstr`'s clause)
imul-on : State → Reg → Maybe Word → Maybe State
imul-on s r nothing  = nothing
imul-on s r (just v) =
  let result = readReg (regs s) r W.⊗ v
  in just (record s { regs = writeReg (regs s) r result
                    ; pc = pc s + 1 ; flags = updateFlags result })

-- PROTOTYPE (plan 0.165 step 3): the dividend's sign into edx; the signed divide of eax (sign-extended into edx)
-- by a word, a zero divisor or `intMin / −1` a fault
sign-on : State → State
sign-on s = record s { regs = writeReg (regs s) edx (if readReg (regs s) eax W.<ˢ 0 then W.negOne else 0) ; pc = pc s + 1 }

-- `cmp a, b` on its two operands' words: the flags of `a − b` (ZF equal, CF unsigned less, SF signed
-- less), nothing when either read fails. Named, as `idiv-on`, so a step lemma is `cong₂` on the reads.
cmp-on : State → Maybe Word → Maybe Word → Maybe State
cmp-on s nothing   _         = nothing
cmp-on s (just v1) nothing   = nothing
cmp-on s (just v1) (just v2) = just (record s { pc = pc s + 1 ; flags = mkflags (v1 ≡ᵇ v2) (v1 <ᵇ v2) (v1 W.<ˢ v2) })

idiv-on : State → Maybe Word → Maybe State
idiv-on s nothing  = nothing
idiv-on s (just v) =
  let a = readReg (regs s) eax
  in if (v ≡ᵇ 0) ∨ ((a ≡ᵇ W.intMin) Data.Bool.∧ (v ≡ᵇ W.negOne)) then nothing
     else just (record s { regs = writeReg (writeReg (regs s) eax (a W./ˢ v)) edx (a W.%ˢ v) ; pc = pc s + 1 })

-- (plan 0.165 C1) a conditional jump on a `cmp`'s flags (`sf`: the signed less, SF ≠ OF)
ccHolds : Cc → Flags → Bool
ccHolds cc-e  f = zf f
ccHolds cc-ne f = not (zf f)
ccHolds cc-l  f = sf f
ccHolds cc-ge f = not (sf f)
ccHolds cc-g  f = not (sf f ∨ zf f)
ccHolds cc-le f = sf f ∨ zf f

-- (plan 0.165 step 1) `set<cc> r8` (Intel SDM, SETcc r/m8): the register's low byte := 1 if the condition
-- holds of the flags, else 0; its upper bytes kept. `movzb d r`, printed `movzbl r8, d` (MOVZX r32, r/m8): d := the low byte of r (destination first, as `Emit.showInstr`).
-- In 32-bit mode only eax, ebx, ecx, edx have a low byte (al, bl, cl, dl): on the others the instruction
-- does not exist, and the model faults.
lowByte : Word → Word
lowByte w = w % 256

setLow : Word → Bool → Word
setLow w b = (w ∸ lowByte w) + (if b then 1 else 0)

hasLow : Reg → Bool
hasLow eax = true
hasLow ebx = true
hasLow ecx = true
hasLow edx = true
{-# CATCHALL #-}
hasLow r   = false

execInstr : Program → State → Instr → Maybe State

execInstr prog s (mov dst src) =
  case readOperand s src of λ where
    nothing  → nothing
    (just v) → just (record (writeOperand s dst v) { pc = pc s + 1 })

execInstr prog s (lea r m) =
  just (record s { regs = writeReg (regs s) r (effectiveAddr s m)
                 ; pc = pc s + 1 })

execInstr prog s (push src) =
  case readOperand s src of λ where
    nothing  → nothing
    (just v) →
      let sp    = readReg (regs s) esp
          newSp = sp ∸ slot-size
      in just (record s { regs   = writeReg (regs s) esp newSp
                        ; memory = writeMem (memory s) newSp v
                        ; pc     = pc s + 1 })

execInstr prog s (pop r) =
  case readMem (memory s) (readReg (regs s) esp) of λ where
    nothing  → nothing
    (just v) →
      let sp = readReg (regs s) esp
      in just (record s { regs = writeReg (writeReg (regs s) r v) esp (sp + slot-size)
                        ; pc   = pc s + 1 })

execInstr prog s (add dst src) =
  case readOperand s dst of λ where
    nothing  → nothing
    (just d) → case readOperand s src of λ where
      nothing  → nothing
      (just v) →
        let result = d W.⊕ v
        in just (record (writeOperand s dst result)
                 { pc = pc s + 1 ; flags = updateFlags result })

execInstr prog s (sub dst src) =
  case readOperand s dst of λ where
    nothing  → nothing
    (just d) → case readOperand s src of λ where
      nothing  → nothing
      (just v) →
        let result = d W.⊖ v
        in just (record (writeOperand s dst result)
                 { pc = pc s + 1 ; flags = updateFlags result })

execInstr prog s (sbb dst src) =
  case readOperand s dst of λ where
    nothing  → nothing
    (just d) → case readOperand s src of λ where
      nothing  → nothing
      (just v) →
        let result = (d W.⊖ v) W.⊖ (if Flags.cf (flags s) then 1 else 0)
        in just (record (writeOperand s dst result)
                 { pc = pc s + 1 ; flags = updateFlags result })

-- D762: `imul dst, src` (Intel SDM, IMUL, `IMUL r32, r/m32`, and `IMUL r32, r/m32, imm32`
-- with r/m32 = dst): dst := the low 32 bits of dst × src. The low word of a two's-complement
-- product is the low word of the unsigned product of the two words, so on this model's words
-- (ℕ below 2^32) it is `⊗`, the product mod 2^32 — the wrap-around of the Spec's `Int` `*` at
-- this target's width (D054). An immediate is read as every immediate here (`readOperand`);
-- the lowering gives only `n < 2^31`, where imm32 is `n`. Flags: the SDM leaves ZF and SF
-- undefined and sets CF = OF = signed overflow; the model sets them as `add`'s, the same
-- approximation `add`/`sub` make: nothing branches on an arithmetic instruction's flags.
-- (`imul-on`: the clause on the source's word, read or not.)
execInstr prog s cltd = just (sign-on s)
execInstr prog s (idiv src) = idiv-on s (readOperand s src)
-- (plan 0.159 C11; Intel SDM) IMUL's three-operand form, the low word; its one-operand form, the signed product's
-- two words; SAR, the signed word shifted (rounded down); LEA, flags unchanged
execInstr prog s (imul3 d a n) = just (record s { regs = writeReg (regs s) d (readReg (regs s) a W.⊗ W.norm n) ; pc = pc s + 1 })
execInstr prog s (imul1 r) = just (mul-wide s (W.toℤ (readReg (regs s) eax) Data.Integer.Base.* W.toℤ (readReg (regs s) r)))
execInstr prog s (sar r n) =
  just (record s { regs = writeReg (regs s) r (W.fromℤ (Data.Integer.DivMod._/ℕ_ (W.toℤ (readReg (regs s) r)) (2 Data.Nat.Base.^ n) {{Data.Nat.Properties.m^n≢0 2 n}})) ; pc = pc s + 1 })
execInstr prog s (leax d b i sc k) =
  just (record s { regs = writeReg (regs s) d (readReg (regs s) b W.⊕ readReg (regs s) i W.⊗ W.norm sc W.⊕ W.norm k) ; pc = pc s + 1 })
execInstr prog s (leai d a k) =
  just (record s { regs = writeReg (regs s) d (readReg (regs s) a W.⊕ W.norm k) ; pc = pc s + 1 })
execInstr prog s (imul r src) = imul-on s r (readOperand s src)

execInstr prog s (setcc c r) =
  if hasLow r then just (record (writeOperand s (reg r) (setLow (readReg (regs s) r) (ccHolds c (flags s)))) { pc = pc s + 1 })
  else nothing
execInstr prog s (movzb d r) =
  if hasLow r then just (record (writeOperand s (reg d) (lowByte (readReg (regs s) r))) { pc = pc s + 1 })
  else nothing

execInstr prog s (cmp op1 op2) = cmp-on s (readOperand s op1) (readOperand s op2)

execInstr prog s (test op1 op2) =
  case readOperand s op1 of λ where
    nothing   → nothing
    (just v1) → case readOperand s op2 of λ where
      nothing   → nothing
      (just _)  →
        just (record s { pc    = pc s + 1
                       ; flags = mkflags (v1 ≡ᵇ 0) false false })

execInstr prog s (jmp target) =
  case readOperand s target of λ where
    nothing     → nothing
    (just addr) → just (record s { pc = addr })

-- Plan 0.63: the conditional branches RESOLVE THEIR LABEL, exactly as x86-64
-- does (`find-label` below), instead of adding a relative offset to the pc.
-- The old form could not model a BACK-edge (the loop the cata worklist needs)
-- and, now that `c-thunk`/`c-label` share one provenance-typed label space,
-- it could not name a target at all. Missing label ⇒ halt, as on x86-64.
execInstr prog s (je target) with zf (flags s)
... | true  = case find-label prog target of λ where
                (just pc') → just (record s { pc = pc' })
                nothing    → just (record s { halted = true })
... | false = just (record s { pc = pc s + 1 })

execInstr prog s (jcc c target) = jump-fwd s (ccHolds c (flags s)) (find-label prog target)

execInstr prog s (jne target) with zf (flags s)
... | true  = just (record s { pc = pc s + 1 })
... | false = case find-label prog target of λ where
                (just pc') → just (record s { pc = pc' })
                nothing    → just (record s { halted = true })

-- Plan 0.123 A.4: below-or-equal (CF or ZF) jumps forward to the next `1:`.
execInstr prog s jbe-fwd with cf (flags s) ∨ zf (flags s)
... | true  = case find-local-1 prog (pc s + 1) of λ where
                (just pc') → just (record s { pc = pc' })
                nothing    → just (record s { halted = true })
... | false = just (record s { pc = pc s + 1 })

execInstr prog s local-1 = just (record s { pc = pc s + 1 })

-- D491: below-or-equal jumps forward to the next `2:`
execInstr prog s jbe-fwd2 = jump-fwd s (cf (flags s) ∨ zf (flags s)) (find-local-2 prog (pc s + 1))
-- …below
execInstr prog s jb-fwd2 = jump-fwd s (cf (flags s)) (find-local-2 prog (pc s + 1))
-- equal jumps forward to the next `3:`
execInstr prog s je-fwd3 = jump-fwd s (zf (flags s)) (find-local-3 prog (pc s + 1))
execInstr prog s local-3 = just (record s { pc = pc s + 1 })

execInstr prog s local-2 = just (record s { pc = pc s + 1 })

execInstr prog s (call target) =
  case readOperand s target of λ where
    nothing     → nothing
    (just addr) →
      let retAddr = pc s + 1
          sp     = readReg (regs s) esp
          newSp  = sp ∸ slot-size
      in just (record s { regs   = writeReg (regs s) esp newSp
                        ; memory = writeMem (memory s) newSp retAddr
                        ; pc     = addr })

-- call-sym: SigOp dispatch — abstract semantics halts; SigOp /
-- interpretation layer handles real external behavior.
execInstr prog s (call-sym _) =
  just (record s { halted = true })

-- D245: a DIRECT call resolves its label as `jmp` does and transfers as `call`
-- does: push the return address, jump. An absent label halts.
execInstr prog s (call-l target) =
  case find-label prog target of λ where
    (just addr) →
      let retAddr = pc s + 1
          sp     = readReg (regs s) esp
          newSp  = sp ∸ slot-size
      in just (record s { regs   = writeReg (regs s) esp newSp
                        ; memory = writeMem (memory s) newSp retAddr
                        ; pc     = addr })
    nothing     → just (record s { halted = true })

execInstr prog s ret =
  case readMem (memory s) (readReg (regs s) esp) of λ where
    nothing        → nothing
    (just retAddr) →
      let sp = readReg (regs s) esp
      in just (record s { regs = writeReg (regs s) esp (sp + slot-size)
                        ; pc   = retAddr })

execInstr prog s nop =
  just (record s { pc = pc s + 1 })

execInstr prog s ud2 =
  just (record s { halted = true })

execInstr prog s (label _) =
  just (record s { pc = pc s + 1 })

-- THE CODE-ADDRESS DEFECT, FIXED (D096/D103, applied to x86-32 2026-08-13).
--
-- `mov-code r, $.L_thunk_ℓ` used to advance the pc and leave `r` UNTOUCHED —
-- not even a definite value, so the register kept whatever it held before. Its
-- comment said this "mirrors x86-64's `lea` of a `rip+label`", which was true
-- when written and became false at D096.
--
-- The value is JUMPED THROUGH: `IRToTrace` emits `instr-load-code-addr ℓ` to
-- build a closure record, x86-32 lowers it here, the result goes in the
-- record's second cell, and `instr-call-closure` lowers to
-- `call *4(%ebx)`. So the modelled machine transferred control to a stale
-- register value on every closure application while the real one jumped to the
-- body — `x86-32-loader-faithful` was FALSE for every program that applies a
-- closure.
--
-- This machine is INDEX-ADDRESSED (`pc` is a position in `prog`, `find-label`
-- returns one, `jmp-l` moves `pc` to one), so the faithful value of a code
-- address is the label's INDEX, resolved exactly as `jmp-l` resolves its
-- target. An absent label halts, as there.
execInstr prog s (mov-code r ℓ) =
  case find-label prog (thunk ℓ) of λ where
    (just pc') → just (record s { regs = writeReg (regs s) r pc' ; pc = pc s + 1 })
    nothing    → just (record s { halted = true })
-- Plan 0.63: `jmp-l` is the LABEL jump and now resolves like x86-64's `jmp`.
execInstr prog s (jmp-l target) =
  case find-label prog target of λ where
    (just pc') → just (record s { pc = pc' })
    nothing    → just (record s { halted = true })

------------------------------------------------------------------------
-- Program execution
------------------------------------------------------------------------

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

-- PLAN 0.66 X2: written with `if_then_else_` + an explicit `exec-cont` (which
-- pattern-matches the `Maybe` directly) rather than the nested
-- `with halted s | step prog s | halted s'` it used before. This is the shape
-- x86-64 has carried since plan 0.27 (C3), adopted here for the same reason
-- and after hitting the same wall: `exec-1` — one step of `exec`, driven by
-- the step result — is NOT PROVABLE against the `with` form, because the
-- scrutinees freeze behind a generated auxiliary
-- (`Semantics.with-670 s false n prog | (step prog s | halted s)`) that no
-- `rewrite` of `halted`/`step-not-halted` can reach.
--
-- The two forms are DEFINITIONALLY EQUAL on every input: in the `else` branch
-- `halted s` is `false`, which is exactly where `step prog s` reduces to
-- `step-not-halted prog s`. So every `run`-by-`refl` example, and the extracted
-- interpreter, are unaffected — this is fighting the definition rather than the
-- proof, which is the cheaper fight.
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
