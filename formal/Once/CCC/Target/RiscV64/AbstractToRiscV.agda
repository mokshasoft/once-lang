-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.AbstractToRiscV
--
-- Compilation from AbstractInstr to RISC-V 64 instructions.
--
-- Each AbstractInstr compiles to a short sequence of RV64 instructions.
-- This module provides the mapping; simulation proofs are in
-- DirectSimulation.agda.
--
-- RISC-V calling convention (LP64):
--   - a0-a7: argument registers
--   - s0 (fp): frame pointer (callee-saved)
--   - s1-s11: callee-saved registers
--   - sp: stack pointer
--   - ra: return address
--
-- Once's register mapping:
--   - a0: Input1 AND Output register
--     (RISC-V LP64 uses a0 for both first argument and return value.
--      This means id, fold, unfold, arr compile to ZERO instructions!)
--   - s0 (fp): frame pointer
--   - s1: closure/environment pointer (callee-saved)
--   - t0-t2: scratch registers for complex operations
--
-- NOTE: Unlike x86 (separate rdi/rax), RISC-V can use a0 for both
-- input and output because they're the same in the LP64 ABI.
-- For operations that need both an address AND a value (like
-- store-indirect), we use t0 as a temporary.
------------------------------------------------------------------------

module Once.CCC.Target.RiscV64.AbstractToRiscV where

open import Data.Nat using (ℕ; zero; suc)
import Data.Nat as ℕ
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)
open import Data.Integer using (+_)
open import Data.List using (List; []; _∷_; _++_)
import Data.Maybe
open import Data.Bool using (Bool; true; false)
open import Once.Target.SymbolFresh using (host-leave-symbol; host-exhausted-symbol; alloc-record-symbol)
open import Once.Target.Symbol using (once-symbol-path)

-- Import RISC-V syntax
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Float.Word using (round)
import Once.Spec.Word as OnceWord
module IntW = OnceWord.Width 64
  using (fromℤ; modulus)
open import Once.CCC.Target.RiscV64.Syntax
  using (ld; sd; sub; sltu; seqz; addi; li; lla; lla-sym; mv; beq; bne; blt; bge; jal; jalr; j; ret; call-sym; bgeu-fwd; local-1; bgeu-fwd2; local-2; bltu-fwd2; beqz-fwd3; local-3; label; unimp; Program; slot-size; slots)
open import Once.Target.RiscV64.PhysReg using (Reg; a0; a1; t0; sp; s2; fp; t1; s1; ra; t2; t3; zero; s3; s4; gp-order)
import Once.Target.GpOrder
open import Once.CCC.Target.RiscV64.RegSigop using (rsigop-riscv; arch)
open import Once.Arith.Machine.ThreeAddr using (module ThreeAddr)
open import Data.Maybe using (Maybe; just; nothing)
open import Once.CCC.Label using (once; callee; e-fn; Label)
open import Once.Spec.Name using (CanonicalName)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; Internal; External; sigop-owner)
import Once.CCC.Codegen.SigOpCall as SigOpCall
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.String using (String)
open import Once.Type using (fits-int; fits-float)

-- Import AbstractInstr from SMCore
open import Once.Arith.CmpOp using (CmpOp; c-lt; c-le; c-gt; c-ge; c-eq; c-ne)
open import Once.CCC.Machine.SMCore
  using (start-stack-words; module Room; AbstractInstr; AbstractTrace; AbstractReg; Input1; Output; Gp; Place; p-slot; p-at; p-rec; Src; s-reg; s-word; s-addr-slot; s-addr-at; s-tag; s-const; s-code; instr-load; instr-store; instr-alloc-heap; instr-call-closure; instr-sigop; instr-save-closure-reg; instr-reg-op; instr-free-heap; instr-free-chain; instr-list; l-bumpt; l-fits; l-room; l-link; l-next; free-link; instr-room; instr-ctrl; out-nz; out-z; r-dead; r-bit; r-sigop; ROpnd; ro-reg; ro-at; ro-lit; c-label; c-jmp; c-branch-tag-zero; c-branch-reg; cd-tag; cd-cmp; cd-zf; cd-mem; c-ret; c-entry; c-call-fn; c-start; c-leave; c-push; c-pop; c-push-at; c-keep; c-call-top)
open import Once.CCC.Machine.Locations using (Slot)

------------------------------------------------------------------------
-- Slot to displacement conversion
--
-- Convert a logical slot number to a RISC-V displacement.
-- Slots are indexed from current frame, growing upward (higher addresses).
------------------------------------------------------------------------

slot-to-disp : Slot → ℕ
slot-to-disp n = n ℕ.* slot-size

------------------------------------------------------------------------
-- AbstractInstr → RISC-V Program
--
-- Each AbstractInstr compiles to a short RV64 instruction sequence.
-- The mapping follows the SlotMachine operational semantics.
--
-- Register mapping (optimized for RISC-V LP64):
--   Input1  → a0 (primary value register)
--   Output → a0 (same! a0 serves both roles)
--   Frame  → fp (s0)
--   Closure → s1 (environment pointer, callee-saved)
--   Temp   → t0 (when we need separate addr/value)
------------------------------------------------------------------------

-- D378: the room check's code for a need of `k` words (see `instr-room` below)
room-code : ℕ → Program
room-code k =
  sub t1 sp s2 ∷
  li t2 (+ slots k) ∷
  bgeu-fwd t1 t2 ∷
  call-sym host-exhausted-symbol ∷
  local-1 ∷ []

-- D488: the check when its need is a word, else the call it would make
fits-or-out : Bool → Program → Program
fits-or-out true  c = c
fits-or-out false _ = call-sym host-exhausted-symbol ∷ []

-- …whether a need of `k` words is a word
room-fits? : ℕ → Bool
room-fits? k = slots k Data.Nat.<ᵇ IntW.modulus
  where import Data.Nat

-- D488 (a3): a part whose need is no word: the call, the record named first (as the
-- part's code names it: one shape of references)
out-code : Program
out-code = lla-sym t1 alloc-record-symbol ∷ call-sym host-exhausted-symbol ∷ []

part : Bool → Program → Program
part true  c = c
part false _ = out-code

-- the cells' part: the room `L − frontier` (no borrow) against `8h`
heap-room : ℕ → Program
heap-room h =
  lla-sym t1 alloc-record-symbol ∷
  ld t1 t1 0 ∷
  sub t1 t1 s2 ∷
  li t2 (+ slots h) ∷
  bgeu-fwd t1 t2 ∷
  call-sym host-exhausted-symbol ∷
  local-1 ∷ []

-- the stack's: the room `sp − L` (no borrow) against `8s`
stack-room : ℕ → Program
stack-room k =
  lla-sym t1 alloc-record-symbol ∷
  ld t1 t1 0 ∷
  sub t1 sp t1 ∷
  li t2 (+ slots k) ∷
  bgeu-fwd t1 t2 ∷
  call-sym host-exhausted-symbol ∷
  local-1 ∷ []

heap-code : ℕ → Program
heap-code zero      = []
heap-code h@(suc _) = part (room-fits? h) (heap-room h)

stack-code : ℕ → Program
stack-code zero      = []
stack-code k@(suc _) = part (room-fits? k) (stack-room k)

-- D492 (the moving limit): a check's stack part with words `s` (cells `h`). If the room
-- `sp − L` holds `8s` (`stack-room`'s compare), on (`bgeu …, 2f`); else the region must
-- hold the cells and the stack (the start's check: the room `sp − frontier` against
-- `8(h+s)`; also what makes `sp − 8s` borrow-free), and `L := sp − 8s` (`2:`). A stack part
-- whose words are no word cannot fit: it names the record, calls, and names the record (the
-- references in their order), never past the call.
-- (the slow side, from the region's test on, to `2:`)
lower-slow : Bool → ℕ → ℕ → Program
lower-slow c h k =
  fits-or-out c (room-code (h Data.Nat.+ k)) ++
  (li t2 (+ slots k) ∷
   sub t2 sp t2 ∷
   lla-sym t1 alloc-record-symbol ∷
   sd t2 t1 0 ∷
   local-2 ∷ [])

-- ★ plan 0.159 C2: a push's check, for its one word: there is room iff the frontier is below the stack pointer (both are
-- words' addresses), against the frontier's own register. The limit `L` is not asked, nor lowered: a function that
-- pushes allocates nothing and calls nothing while a pushed word is there (`VCode.Compile.Lower.TreeDown`), and
-- has popped them all when it ends, so nothing reads `L` meanwhile and the stack is above it again after.
push-room : Program
push-room = bltu-fwd2 s2 sp ∷ call-sym host-exhausted-symbol ∷ local-2 ∷ []

-- ★ plan 0.159 C4: a fresh block's room in a loop with words pushed: the frontier past it at or below the stack pointer
top-code : ℕ → Program
top-code h = part (room-fits? h)
  (sub t1 sp s2 ∷ li t2 (+ slots h) ∷ bgeu-fwd t1 t2 ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ [])

-- …and where the loop is left, its words popped: the frontier at or below the limit, as all other code has it
fits-code : Program
fits-code = lla-sym t1 alloc-record-symbol ∷ ld t1 t1 0 ∷ bgeu-fwd t1 s2 ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []

lower-room-c : Bool → ℕ → ℕ → Program
lower-room-c c h k =
  lla-sym t1 alloc-record-symbol ∷
  ld t1 t1 0 ∷
  sub t1 sp t1 ∷
  li t2 (+ slots k) ∷
  bgeu-fwd2 t1 t2 ∷ lower-slow c h k

lower-room : ℕ → ℕ → Program
lower-room h k = lower-room-c (room-fits? (h Data.Nat.+ k)) h k

lower-out : Program
lower-out = lla-sym t1 alloc-record-symbol ∷ call-sym host-exhausted-symbol ∷ lla-sym t1 alloc-record-symbol ∷ []

lower-pick : Bool → ℕ → ℕ → Program
lower-pick true  h k = lower-room h k
lower-pick false h k = lower-out

lower-code : ℕ → ℕ → Program
lower-code h k = lower-pick (room-fits? k) h k

room-code′ : ℕ → ℕ → Program
room-code′ h zero        = heap-code h
room-code′ h s@(suc _)   = lower-code h s ++ heap-code h

-- D488: the start past its check: the frame, then the stack limit into record word 0
start-tail : ℕ → ℕ → Program
start-tail b rsv =
  addi sp sp (Data.Integer.-_ (+ (slots b))) ∷
  li t2 (+ slots rsv) ∷
  sub t2 sp t2 ∷
  lla-sym t1 alloc-record-symbol ∷
  sd t2 t1 0 ∷ []
  where import Data.Integer

-- D528: the roles' registers (the argument in t0, the result in a0)
reg-for : AbstractReg → Reg
reg-for Input1 = t0
reg-for Output = a0
-- Plan 0.166 step 5 (D792): `Gp i` is the i-th of the arch's allocation order (`PhysReg.gp-order`)
reg-for (Gp i) = Once.Target.GpOrder.at gp-order i

-- plan 0.111 S2.1 (D770): the moves into the convention's registers before an
-- external call: the destination (`a1`, from Output's `a0`) when the answer is
-- a block (`SigOpCall.block-answer`), then the argument (`a0`, from Input1's `t0`)
ext-move : Bool → Program
ext-move true  = mv a1 a0 ∷ mv a0 t0 ∷ []
ext-move false = mv a0 t0 ∷ []

-- a SigOp's call on this target (`SigOpCall.Lower`, the same rule on every target)
module SigOpLower = SigOpCall.Lower call-sym ext-move

sigop-code : ∀ {A B} {σ : SigOpSem A B} → Internal σ ⊎ External σ → Bool → String → Program
sigop-code = SigOpLower.sigop-code

sigop-code-int : ∀ {A B} {σ : SigOpSem A B} → Internal σ → ∀ d sym
               → sigop-code (sigop-owner σ) d sym ≡ call-sym sym ∷ []
sigop-code-int = SigOpLower.sigop-code-int

sigop-code-ext : ∀ {A B} {σ : SigOpSem A B} → External σ → ∀ d sym
               → sigop-code (sigop-owner σ) d sym ≡ ext-move d ++ call-sym sym ∷ []
sigop-code-ext = SigOpLower.sigop-code-ext

-- D638: a register SigOp's operands, registers and literals (none in memory on this arch)
regs-of : List ROpnd → Maybe (List (ThreeAddr.Opnd arch))
regs-of []              = just []
regs-of (ro-reg r ∷ os) = Data.Maybe.map (ThreeAddr.rg (reg-for r) ∷_) (regs-of os)
regs-of (ro-at _ _ ∷ _) = nothing
regs-of (ro-lit n ∷ os) = Data.Maybe.map (ThreeAddr.li n ∷_) (regs-of os)

rsigop-or : ∀ {A B} → SigOpInfo A B → Reg → Maybe (List (ThreeAddr.Opnd arch)) → Program
rsigop-or si d (just rs) = rsigop-riscv si rs d
rsigop-or si d nothing   = unimp ∷ []

-- a place's word as base register and offset, after the setup it needs: a slot
-- is sp-relative; a flat value's word k is at 8k from its pointer (plan 0.123
-- B.4; beyond the 12-bit immediate the assembler adds first, as for slots); the
-- allocator record's word k is at 8k from the record symbol, whose address t1
-- (no role's) holds (D470/D472; 8k < 512 fits the immediate).
place-setup : Place → Program
place-setup (p-slot _)  = []
place-setup (p-at _ _)  = []
place-setup (p-rec _)   = lla-sym t1 alloc-record-symbol ∷ []

place-base : Place → Reg
place-base (p-slot _)  = sp
place-base (p-at r _)  = reg-for r
place-base (p-rec _)   = t1

place-off : Place → ℕ
place-off (p-slot k)  = slot-to-disp k
place-off (p-at _ k)  = slot-to-disp k
place-off (p-rec k)   = slot-to-disp k

-- (plan 0.165 C1) a comparison's branch on registers `a`, `b`: the jump when `a o b` is not `z`
cmpBr : CmpOp → Bool → Reg → Reg → Label → Program
cmpBr c-eq false a b ℓ = beq a b ℓ ∷ []
cmpBr c-ne false a b ℓ = bne a b ℓ ∷ []
cmpBr c-lt false a b ℓ = blt a b ℓ ∷ []
cmpBr c-ge false a b ℓ = bge a b ℓ ∷ []
cmpBr c-gt false a b ℓ = blt b a ℓ ∷ []
cmpBr c-le false a b ℓ = bge b a ℓ ∷ []
cmpBr c-eq true  a b ℓ = bne a b ℓ ∷ []
cmpBr c-ne true  a b ℓ = beq a b ℓ ∷ []
cmpBr c-lt true  a b ℓ = bge a b ℓ ∷ []
cmpBr c-ge true  a b ℓ = blt a b ℓ ∷ []
cmpBr c-gt true  a b ℓ = bge b a ℓ ∷ []
cmpBr c-le true  a b ℓ = blt b a ℓ ∷ []

-- …its second operand a register, a literal (0 the zero register, another formed in `t3`; plan 0.159 C11), or in
-- memory (none on this arch)
cmpBrO : CmpOp → Bool → Reg → ROpnd → Label → Program
cmpBrO o z a (ro-reg b)       ℓ = cmpBr o z a (reg-for b) ℓ
cmpBrO o z a (ro-lit 0)       ℓ = cmpBr o z a zero ℓ
cmpBrO o z a (ro-lit (suc n)) ℓ = li t3 (+ suc n) ∷ cmpBr o z a t3 ℓ
cmpBrO o z a (ro-at _ _)      ℓ = unimp ∷ []

compile-abstract : AbstractInstr → Program

-- D528: a load is `mv`, `ld`, `addi`, `li` or `lla` into the register; a store
-- one `sd` from it (a record word's after its symbol's address).
compile-abstract (instr-load (s-reg r′) r)              = mv (reg-for r) (reg-for r′) ∷ []
compile-abstract (instr-load (s-word p) r)              = place-setup p ++ ld (reg-for r) (place-base p) (place-off p) ∷ []
compile-abstract (instr-load (s-addr-slot k) r)         = addi (reg-for r) sp (+ (slot-to-disp k)) ∷ []
compile-abstract (instr-load (s-addr-at r′ k) r)        = addi (reg-for r) (reg-for r′) (+ (slot-to-disp k)) ∷ []
compile-abstract (instr-load (s-tag n) r)               = li (reg-for r) (+ n) ∷ []
compile-abstract (instr-load (s-const fits-int v) r)    = li (reg-for r) (+ (IntW.fromℤ v)) ∷ []
compile-abstract (instr-load (s-const fits-float v) r)  = li (reg-for r) (+ (round binary64 v)) ∷ []
compile-abstract (instr-load (s-code ℓ) r)              = lla (reg-for r) ℓ ∷ []
compile-abstract (instr-store r p)                      = place-setup p ++ sd (reg-for r) (place-base p) (place-off p) ∷ []

-- instr-alloc-heap: allocate a heap cell.
-- Plan 0.53: mirror x86-64's r15 bump allocator. s2 holds the heap top
-- pointer (set by the Host's `enter` to the region's bottom, C.5). To allocate n slots:
--   mv   a0, s2       ; Output := current heap top
--   addi s2, s2, n*8  ; bump heap top by n words
-- The freshly-allocated block lives at the OLD s2 value (now in a0).
compile-abstract (instr-alloc-heap r n) =
  mv (reg-for r) s2 ∷
  addi s2 s2 (+ (slots n)) ∷ []

-- instr-dealloc-stack: deallocate N slots from stack
-- RV64: addi sp, sp, N*8

-- instr-push-frame: push new frame with capacity N
-- RV64: addi sp, sp, -8    (reserve space for old fp)
--       sd fp, 0(sp)       (save old fp)
--       mv fp, sp          (set new fp)
--       addi sp, sp, -N*8  (reserve space for N slots)

-- instr-pop-frame: restore caller frame
-- RV64: mv sp, fp         (restore sp to frame pointer)
--       ld fp, 0(sp)      (restore old fp)
--       addi sp, fp, 8    (set sp to fp+8, popping saved fp)
-- Note: we use fp as base (not sp) to distinguish from dealloc-stack

-- instr-call-closure: jump to closure code (via indirect call).
-- Closure in s1, code-ptr at [s1 + 8]. Plan 0.53: load the code pointer
-- into t1 (NOT t0) — t0 carries the Input1/argument pointer that the callee
-- reads via `ld a0, 8(t0)`, and it must survive the call. This mirrors
-- x86-64's `call *0x8(%r12)`, a memory-indirect call that never clobbers the
-- argument register %rdi.
-- RV64: ld   t1, 8(s1)     (load code pointer into scratch t1)
--       addi sp, sp, -8   (reserve THIS CALL'S return-address slot)
--       jalr ra, t1, 0    (call through t1; t0 preserved for the callee)
--
-- WHY THE CALLER RESERVES THE SLOT (plan 0.65 G2, 2026-08-16). The abstract
-- `instr-call-closure` is `enter-call`: it descends the frame by ONE slot,
-- because D086 says the CALL owns the return-address slot. x86-64's `call`
-- does exactly that in hardware. RISC-V's `jalr` does not move `sp` at all, so
-- until this line the reservation was folded into the callee's marker
-- (`slots (suc b)`) — arithmetically right at the END of the pair, and wrong
-- in BETWEEN: at the callee's entry, one abstract instruction after the call,
-- the concrete `sp` was one slot above the abstract frame base and `sp-eq`
-- was simply false. That window is the correspondence's granularity, so a
-- fact true only across two instructions is not available to it.
--
-- Splitting the reservation the way the model splits it costs one `addi` per
-- call site and makes the concrete call's FRAME effect equal the abstract
-- one on both arches. What is left over is the genuine ABI difference — RISC-V
-- leaves the return ADDRESS in `ra` until the callee spills it — and that one
-- no emitter change can erase; it is what `FlatState.flink` models.
compile-abstract instr-call-closure =
  ld t1 s1 slot-size ∷
  addi sp sp (Data.Integer.-_ (+ slot-size)) ∷
  jalr ra t1 0 ∷ []
  where import Data.Integer

------------------------------------------------------------------------
-- Worklist operations (for Cata/recursion scheme support)
--
-- These are placeholders for the recursive worklist-based iteration.
-- A full implementation would include counter management.
------------------------------------------------------------------------

-- worklist-init: Initialize worklist (no-op in simplified model)
-- RV64: (empty - no runtime effect)

-- worklist-push: Push Output to worklist at slot
-- RV64: sd a0, slot*8(sp)  (same as store-at-slot)

-- worklist-pop: Pop from worklist at slot to Output
-- RV64: ld a0, slot*8(sp)  (same as load-from-slot)

-- worklist-check: Check if worklist is empty (no-op in simplified model)
-- RV64: (empty - proofs use Star-based reasoning, not loop mechanics)

-- instr-reclaim-to: set next-slot to n (allocation bookkeeping only)
-- RV64: (empty - pure AllocState update, no machine effect)
-- instr-free-heap: no code yet (plan 0.123 M2: the bump allocator never
-- reuses a block; the free-list and pop code come with M3)
compile-abstract (instr-free-heap n) = []
-- (D634: the chain free is the allocator's: `AllocExpand.chain-code`, expanded before)
compile-abstract (instr-free-chain n _ _) = []
-- D814 (PROTOTYPE): a block linked to a list, the head read into the scratch `t2`
compile-abstract (instr-list (l-link r h)) =
  place-setup (p-rec h) ++ ld t2 (place-base (p-rec h)) (place-off (p-rec h)) ∷ sd t2 (reg-for r) (slot-to-disp free-link) ∷ []
-- (the hand-gap sweep S3) a list's head moved on, the link read into the scratch `t2`
compile-abstract (instr-list (l-next r h)) =
  place-setup (p-rec h) ++ ld t2 (reg-for r) (slot-to-disp free-link) ∷ sd t2 (place-base (p-rec h)) (place-off (p-rec h)) ∷ []
-- (plan 0.159 C3: the others are expanded before this, `AllocExpand`)
compile-abstract (instr-list (l-bumpt r n)) = top-code n ++ mv (reg-for r) s2 ∷ addi s2 s2 (+ (slots n)) ∷ []
compile-abstract (instr-list l-fits)        = fits-code
compile-abstract (instr-list (l-room n))    = top-code n
{-# CATCHALL #-}
compile-abstract (instr-list o) = []
-- instr-room k (plan 0.123 A.4): the next k words fit iff the room between the
-- frontier and the stack pointer holds them; if not, call the Host's
-- `once_exhausted`, which ends the run. The room `sp − s2` is computed, not the
-- sum `s2 + 8k`: the frontier is never above the stack pointer, so the
-- difference cannot borrow, where the sum could wrap and pass a check that
-- must fail (D378). t1 and t2 are no role's; `li` because `addi`'s 12-bit
-- immediate cannot hold every k.
-- riscv64: sub t1, sp, s2 ; li t2, 8k ; bgeu t1, t2, 1f ; call once_exhausted ; 1:
-- D485: a check of no words emits nothing (the layout's separation is its room)
-- D488 (a3): the check is two parts against the stack limit `L` (record word 0):
-- cells, `frontier + 8h ≤ L`; stack, `L + 8s ≤ sp`; a part of 0 emits nothing
-- D492: the stack part first (it may lower the limit), then the cells' part
compile-abstract (instr-room r) = room-code′ (Room.room-h r) (Room.room-s r)
-- D488: a need that is no word no region meets: the check is then the call itself

-- Plan 0.11: name-agnostic SigOp codegen.
-- Emit a single symbolic call; linker resolves the name at build time
-- to the externally-defined function body. CCC stays name-agnostic.
-- plan 0.111 S2.1 (D770): an EXTERNAL call follows the convention
-- (`Once.Target.RiscV64.ABI.lp64-riscv64`, D768): the argument in `a0`, moved from
-- Input1's `t0`, and a block answer's destination in `a1` (D4), moved first from
-- Output's `a0` (where the lowering put the buffer, D451). An internal SigOp's
-- block is Once's own code and keeps Once's registers: the call alone.
compile-abstract (instr-sigop si) =
  sigop-code (sigop-owner (SigOpInfo.sem si)) (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si))
-- Plan 0.2.4.2: save closure-register. On RV64 the closure pointer
-- lives in s1; Input1 is in t0. Move t0 into s1 so the subsequent
-- `ld t0, 8(s1); jalr ra, t0, 0` resolves correctly.
compile-abstract instr-save-closure-reg =
  mv s1 t0 ∷ []

-- Plan 0.53 (mirror x86-64 M5): register ops (plan 0.135: `out-nz` is the
-- one op left).
-- plan 0.108: `out-nz` (Output := Output ≠ 0) is `snez a0, a0`.
compile-abstract (instr-reg-op out-nz)             = sltu a0 zero a0 ∷ []
compile-abstract (instr-reg-op out-z)              = seqz a0 a0 ∷ []
compile-abstract (instr-reg-op (r-dead _))         = []
compile-abstract (instr-reg-op (r-bit _))         = []
-- D638: a register-operand SigOp: the three-address chain (`RegSigop`); every operand a register
-- (`reg-ops.mem-opnd` is false, so `VEmit` gives no word in memory)
compile-abstract (instr-reg-op (r-sigop si as d)) = rsigop-or si (reg-for d) (regs-of as)
-- Plan 0.53 (mirror x86-64 M3/0.34): flat control lowers 1-to-1. Labels/jumps
-- use the SHARED provenance-typed label space (Plan 0.63, D082 — `once` for a
-- compiler jump); the conditional branches are single compare-and-branch (no
-- flags on RISC-V). Input1 pointer = t0.
compile-abstract (instr-ctrl (c-label n))               = label (once n) ∷ []
compile-abstract (instr-ctrl (c-jmp n))                 = j (once n) ∷ []
-- Plan 0.63: closure-body entry / return, and the provenance that makes the
-- entry NAMEABLE. `instr-load-code-addr n` lowers to `lla rd, .L_thunk_<n>`,
-- so the body's entry marker must emit that symbol — hence `thunk`, the same
-- choice x86-64 makes, for the same definitional-disjointness reason.
--
-- Until the flip (2026-08-05) this emitted a bare `label n` while
-- `emit-thunk-body` defined `.L_thunk_<n>` as separate TEXT. With the bodies
-- inline that text is gone, so the `lla` referenced an undefined symbol — a
-- link failure caught by the exit tests and invisible to the proofs.
--
-- Plan 0.69: THE BODY MUST SPILL `ra`. On x86 the return address is on the
-- stack, so a body that calls something cannot lose it. On RISC-V it lives in
-- a REGISTER, and `instr-call-closure` lowers to `jalr ra t1 0` — so a body
-- that performs any call overwrites its own return address, and its `ret`
-- (= `jalr zero, ra, 0`) jumps back into itself. That is the hang the exit
-- tests saw. The dead `emit-thunk-body` path (`Once.Target.RiscV64`) always
-- did this; the flip inlined the body and left the spill behind.
--
-- One extra slot on top of the body's own budget holds it, and THE CALLER NOW
-- RESERVES THAT SLOT (2026-08-16 — see `instr-call-closure`). So this marker
-- reserves the body's own `slots b` and the spill lands at `slots b (sp)`,
-- which is the caller-reserved word just above the body's slots 0 … b-1 —
-- the same cell as before the split, since the total descent is unchanged.
-- `c-ret` releases `slots (suc b)` for the same reason and is untouched.
compile-abstract (instr-ctrl (c-entry e b))             = label (callee e) ∷ addi sp sp (Data.Integer.-_ (+ (slots b))) ∷ sd ra sp (slots b) ∷ []
-- plan 0.107: the start (`once_main`) — the outermost frame (the Host set the
-- heap register `s2`, plan 0.123 C.5);
-- nothing called the program, so no `ra` to spill.
-- D488: the start checks that `main`'s frame and the stack it reserves fit
-- (the room check's code at `start-stack-words + b`), reserves the frame, and
-- sets the stack limit, record word 0, to `sp − 8·start-stack-words` (`t1`,
-- `t2` are no role's)
compile-abstract (instr-ctrl (c-start b rsv))               =
  fits-or-out (room-fits? (rsv Data.Nat.+ b)) (room-code (rsv Data.Nat.+ b)) ++ start-tail b rsv
  where import Data.Nat
-- D320: the program leaves by the Host's `leave`, a call of its one fixed symbol.
compile-abstract (instr-ctrl c-leave)                   = call-sym host-leave-symbol ∷ []
-- plan 0.159 shape 1: a word pushed, its room checked first; popped
compile-abstract (instr-ctrl (c-push r))                =
  push-room ++ addi sp sp (Data.Integer.-_ (+ slot-size)) ∷ sd (reg-for r) sp 0 ∷ []
  where import Data.Integer
compile-abstract (instr-ctrl (c-pop r))                 = ld (reg-for r) sp 0 ∷ addi sp sp (+ slot-size) ∷ []
-- (plan 0.159 C9) pushed, and called, the room asked before
compile-abstract (instr-ctrl (c-keep r))                = addi sp sp (Data.Integer.-_ (+ slot-size)) ∷ sd (reg-for r) sp 0 ∷ []
  where import Data.Integer
compile-abstract (instr-ctrl (c-call-top f))            =
  addi sp sp (Data.Integer.-_ (+ slot-size)) ∷ jal ra (callee (e-fn f)) ∷ []
  where import Data.Integer
-- (the room check uses no register, so the word read stays in `t1`)
compile-abstract (instr-ctrl (c-push-at r k))           =
  ld t1 (reg-for r) (slots k) ∷ beqz-fwd3 t1 ∷ push-room ++
  addi sp sp (Data.Integer.-_ (+ slot-size)) ∷ sd t1 sp 0 ∷ local-3 ∷ []
  where import Data.Integer
compile-abstract (instr-ctrl (c-ret b))                 = ld ra sp (slots b) ∷ addi sp sp (+ (slots (suc b))) ∷ ret ∷ []
-- D245: a direct call of a program function. The caller reserves the callee's
-- return-address slot, as at a closure call (`instr-call-closure`), then `jal`.
compile-abstract (instr-ctrl (c-call-fn f))             =
  addi sp sp (Data.Integer.-_ (+ slot-size)) ∷ jal ra (callee (e-fn f)) ∷ []
  where import Data.Integer
compile-abstract (instr-ctrl (c-branch-tag-zero n))     = ld t1 t0 0 ∷ beq t1 zero (once n) ∷ []
-- D630: a register's word tested
compile-abstract (instr-ctrl (c-branch-reg (cd-mem r k) true n))  = ld t3 (reg-for r) (slot-to-disp k) ∷ beq t3 zero (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-mem r k) false n)) = ld t3 (reg-for r) (slot-to-disp k) ∷ bne t3 zero (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-tag r) true n))  = beq (reg-for r) zero (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-tag r) false n)) = bne (reg-for r) zero (once n) ∷ []
-- (plan 0.165 C1) a comparison's branch: one compare-and-branch on the two registers (`true`: the jump
-- when the comparison is false; an operand in memory is not made on this arch, D638)
compile-abstract (instr-ctrl (c-branch-reg (cd-cmp o r x) z n)) = cmpBrO o z (reg-for r) x (once n)
-- (decision B) the compare with 0 against the zero register, `cmpBr c-eq` at `zero`
compile-abstract (instr-ctrl (c-branch-reg (cd-zf r) false n))  = beq (reg-for r) zero (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-zf r) true n))   = bne (reg-for r) zero (once n) ∷ []

------------------------------------------------------------------------
-- Trace compilation: compile a whole trace to RISC-V
------------------------------------------------------------------------

-- Plan 0.65 (G1 validation): the plain block-wise lowering, which riscv64 did
-- not have. `FlatCore.FlatComposition` is stated over it — every abstract
-- instruction lowers to a contiguous block and the machine pc is the sum of the
-- block lengths before it — so the correspondence needs it whether or not the
-- emitter's own entry point is `compile-trace-cnt`. Mirrors x86-64's exactly.
compile-trace : AbstractTrace → Program
compile-trace [] = []
compile-trace (i ∷ is) = compile-abstract i ++ compile-trace is

-- Plan 0.53: the trace compiler the emitter calls (mirror x86-64's
-- compile-trace-cnt). Its label counter served the nested case-on-tag/loop
-- expansions, retired by plan 0.135; it now passes through untouched.
compile-trace-cnt : CanonicalName → ℕ → AbstractTrace → ℕ × Program
compile-trace-cnt o n [] = n , []
compile-trace-cnt o n (i ∷ rest) =
  let (n1 , pr) = compile-trace-cnt o n rest
  in n1 , compile-abstract i ++ pr

------------------------------------------------------------------------
-- WHERE THE TWO LOWERINGS AGREE (plan 0.65, 2026-08-12).
--
-- x86-64 has had this since plan 0.54 rung D and riscv64 had NONE of it —
-- found by porting the correspondence core to a second arch. It matters: the
-- correspondence is stated over `compile-trace`, the plain fold, while
-- `Once.Target.RiscV64` emits `compile-trace-cnt`. Without this theorem a
-- riscv64 correspondence would be about a program the compiler does not emit,
-- which is the same class of gap as the ones this plan keeps finding.
--
-- (Stated on `NoNested` traces until plan 0.135 retired the two nested
-- instructions the lowerings disagreed on; it now holds outright.)
------------------------------------------------------------------------
compile-trace-cnt-agrees : ∀ (o : CanonicalName) (n : ℕ) (t : AbstractTrace)
                         → compile-trace-cnt o n t ≡ (n , compile-trace t)
compile-trace-cnt-agrees o n [] = refl
compile-trace-cnt-agrees o n (i ∷ rest) =
  cong (λ p → proj₁ p , compile-abstract i ++ proj₂ p)
       (compile-trace-cnt-agrees o n rest)
