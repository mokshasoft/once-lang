-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.AbstractToX86
--
-- Compilation from AbstractInstr to x86 instructions.
--
-- Each AbstractInstr compiles to a short sequence of x86 instructions.
-- This module provides the mapping; simulation proofs are in
-- AbstractSimulation.agda.
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.AbstractToX86 where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat as ℕ
open import Data.List using ([]; _∷_; _++_)

-- Plan 0.30 cleanup: the live constant emitter lives in CodeGen.Primitives
-- (decoupled from the dead compile-ir in CodeGen.Compile).
import Once.CCC.Target.X86-64.CodeGen.Primitives as CompileX86-64

open import Once.CCC.Target.X86-64.RegSigop using (rsigop-x86; ccOf)
import Data.List

open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

-- Import X86 syntax
open import Data.Bool.Base using (Bool; true; false)
open import Once.CCC.Target.X86-64.Syntax
  using (Operand; base; base+disp; rip+label; rip+sym; reg; mem; imm; mov; lea; add; sub; sbb; imul; cmp; push; pop; call; call-l; call-sym; ret; jmp; je; jne; jcc; Cc; cc-e; cc-ne; cc-l; cc-ge; cc-g; cc-le; test; setcc; movzb; label; jbe-fwd2; je-fwd3; local-3; local-2; ja-sym; jae-sym; Program; slot-size; slots)
open import Once.Target.X86-64.PhysReg using (Reg; rax; rdi; rsi; rsp; r15; rbp; rbx; r12; r11; r13; r14; gp-order)
import Once.Target.GpOrder

-- Import AbstractInstr from SMCore
open import Once.CCC.Machine.SMCore
open import Once.Arith.CmpOp using (CmpOp; c-lt; c-le; c-gt; c-ge; c-eq; c-ne)
open import Once.CCC.Machine.Locations using (Slot)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Once.Spec.Name using (CanonicalName)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; Internal; External; sigop-owner)
import Once.CCC.Codegen.SigOpCall as SigOpCall
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Data.Sum using (_⊎_)
open import Data.String using (String)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.SymbolFresh using (host-leave-symbol; host-exhausted-symbol; alloc-record-symbol)
open import Once.CCC.Label using (once; callee; e-fn)

------------------------------------------------------------------------
-- Slot to displacement conversion
--
-- Convert a logical slot number to an x86 displacement.
-- Slots are indexed from current frame, growing upward (higher addresses).
------------------------------------------------------------------------

slot-to-disp : Slot → ℕ
slot-to-disp n = n ℕ.* slot-size

------------------------------------------------------------------------
-- AbstractInstr → x86 Program
--
-- Each AbstractInstr compiles to a short x86 instruction sequence.
-- The mapping follows the SlotMachine operational semantics.
------------------------------------------------------------------------

-- D488 (a3): the cells' part: `leaq 8h(%r15), %r11 ; cmpq L, %r11 ; ja once_exhausted` (the failure out of line: the Host ends the run, so no call)
heap-code : ℕ → Program
heap-code zero      = []
heap-code h@(suc _) =
  lea r11 (base+disp r15 (slots h)) ∷
  cmp (reg r11) (mem (rip+sym alloc-record-symbol 0)) ∷
  ja-sym host-exhausted-symbol ∷ []

-- …the stack's: `movq L, %r11 ; leaq 8s(%r11), %r11 ; cmpq %rsp, %r11 ; ja once_exhausted`
stack-code : ℕ → Program
stack-code zero      = []
stack-code s@(suc _) =
  mov (reg r11) (mem (rip+sym alloc-record-symbol 0)) ∷
  lea r11 (base+disp r11 (slots s)) ∷
  cmp (reg r11) (reg rsp) ∷
  ja-sym host-exhausted-symbol ∷ []

-- D492 (the moving limit): the stack part of a check with words `s` (cells `h`): if the
-- stack fits above the limit, on (`movq L, %r11 ; leaq 8s(%r11), %r11 ; cmpq %rsp, %r11 ;
-- jbe 2f`); else the region must hold the cells and the stack below `%rsp` (`leaq
-- 8(h+s)(%r15), %r11 ; cmpq %rsp, %r11 ; ja once_exhausted`, which also
-- makes `%rsp − 8s` borrow-free) and the limit moves down to it (`movq %rsp, %r11 ; subq
-- $8s, %r11 ; movq %r11, L ; 2:`). The cells' part (`heap-code h`) follows, against the
-- limit as it now is. The fast path is the old stack part's four instructions.
-- (the slow side, from the region's test on, to `2:`)
lower-slow : ℕ → ℕ → Program
lower-slow h s =
  lea r11 (base+disp r15 (slots (h + s))) ∷
  cmp (reg r11) (reg rsp) ∷
  ja-sym host-exhausted-symbol ∷
  mov (reg r11) (reg rsp) ∷
  sub (reg r11) (imm (slots s)) ∷
  mov (mem (rip+sym alloc-record-symbol 0)) (reg r11) ∷
  local-2 ∷ []

lower-code : ℕ → ℕ → Program
lower-code h s =
  mov (reg r11) (mem (rip+sym alloc-record-symbol 0)) ∷
  lea r11 (base+disp r11 (slots s)) ∷
  cmp (reg r11) (reg rsp) ∷
  jbe-fwd2 ∷
  lower-slow h s

-- ★ plan 0.159 C2: a push's check, for its one word: there is room iff the frontier is below the stack pointer (both are
-- words' addresses), against the frontier's own register. The limit `L` is not asked, nor lowered: a function that
-- pushes allocates nothing and calls nothing while a pushed word is there (`VCode.Compile.Lower.TreeDown`), and
-- has popped them all when it ends, so nothing reads `L` meanwhile and the stack is above it again after.
push-room : Program
push-room = cmp (reg r15) (reg rsp) ∷ jae-sym host-exhausted-symbol ∷ []

-- ★ plan 0.159 C4: a fresh block's room in a loop with words pushed: the frontier past it at or below the stack pointer
top-room : ℕ → Program
top-room h = lea r11 (base+disp r15 (slots h)) ∷ cmp (reg r11) (reg rsp) ∷ ja-sym host-exhausted-symbol ∷ []

-- …and where the loop is left, its words popped: the frontier at or below the limit, as all other code has it
fits-code : Program
fits-code = cmp (reg r15) (mem (rip+sym alloc-record-symbol 0)) ∷ ja-sym host-exhausted-symbol ∷ []

room-code : ℕ → ℕ → Program
room-code h zero        = heap-code h
room-code h s@(suc _)   = lower-code h s ++ heap-code h

-- D528: the roles' registers (SysV: the argument in rdi, the result in rax)
reg-for : AbstractReg → Reg
reg-for Input1 = rdi
reg-for Output = rax
-- Plan 0.166 step 5 (D792): `Gp i` is the i-th of the arch's allocation order (`PhysReg.gp-order`)
reg-for (Gp i) = Once.Target.GpOrder.at gp-order i

-- plan 0.111 S2.4 (D770): the moves into the convention's registers before an
-- external call (`Once.Target.X86-64.ABI`, D768): the argument is already in
-- `rdi` (Input1); a block answer's destination (`SigOpCall.block-answer`)
-- moves from Output's `rax`, where the lowering put it (D451), to `dst` = `rsi` (D4)
ext-move : Bool → Program
ext-move true  = mov (reg rsi) (reg rax) ∷ []
ext-move false = []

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

-- D814 (PROTOTYPE, plan 0.159 arm 1 lever 4): the record's word `head-reg-word` (the first list's head,
-- `AllocExpand.head-word 0`; the pool's only one) lives in `%r14` for the whole program, as the frontier in
-- `%r15` (the hand's `%r14`); `%r14` is out of `gp-order`, so no name is coloured there
head-reg-word : ℕ
head-reg-word = 3

recOf : Bool → ℕ → Operand
recOf true  k = reg r14
recOf false k = mem (rip+sym alloc-record-symbol (slot-to-disp k))

-- a move of a word from `s` to `d`, one of them a register (else through `%r11`)
linkCode : Operand → Operand → Program
linkCode (reg q) d = mov d (reg q) ∷ []
{-# CATCHALL #-}
linkCode s       d = mov (reg r11) s ∷ mov d (reg r11) ∷ []

-- a word of memory at `s` to `d`, a register or memory (then through `%r11`)
nextCode : Operand → Operand → Program
nextCode s (reg q) = mov (reg q) s ∷ []
{-# CATCHALL #-}
nextCode s d       = mov (reg r11) s ∷ mov d (reg r11) ∷ []

-- a place's memory operand. Plan 0.2.4.5 D1 (frameless): a slot is
-- %rsp-relative, private to its function's frame; a flat value's word k is at
-- 8k from its pointer (plan 0.123 B.4); the allocator record's word k at the
-- program's record symbol plus 8k (D470/D472).
place-of : Place → Operand
place-of (p-slot k)  = mem (base+disp rsp (slot-to-disp k))
place-of (p-at r k)  = mem (base+disp (reg-for r) (slot-to-disp k))
place-of (p-rec k)   = recOf (k ℕ.≡ᵇ head-reg-word) k

-- ★ D636: a register SigOp's operand: its register, or a word in memory as a place's
ropnd-of : ROpnd → Operand
ropnd-of (ro-reg r)  = reg (reg-for r)
ropnd-of (ro-at r k) = place-of (p-at r k)
ropnd-of (ro-lit n)  = imm n


-- (cata roadmap PROTOTYPE) a frame of no words adjusts nothing: `sub/add $0` elided (the allocator's routines)
spAdj : (ℕ → Once.CCC.Target.X86-64.Syntax.Instr) → ℕ → Program
spAdj f zero    = []
spAdj f (suc n) = f (suc n) ∷ []

compile-abstract : AbstractInstr → Program

-- D528: a load is one `mov` or `lea` into the register, a store one `mov` from it.
-- A literal is an immediate (gas promotes a wide `movq $big` to `movabs`), a tag
-- a small immediate, a closure body's address RIP-relative (plan 0.2.4.2).
compile-abstract (instr-load (s-reg r′) r)       = mov (reg (reg-for r)) (reg (reg-for r′)) ∷ []
compile-abstract (instr-load (s-word p) r)       = mov (reg (reg-for r)) (place-of p) ∷ []
compile-abstract (instr-load (s-addr-slot k) r)  = lea (reg-for r) (base+disp rsp (slot-to-disp k)) ∷ []
compile-abstract (instr-load (s-addr-at r′ k) r) = lea (reg-for r) (base+disp (reg-for r′) (slot-to-disp k)) ∷ []
compile-abstract (instr-load (s-tag n) r)        = mov (reg (reg-for r)) (imm n) ∷ []
compile-abstract (instr-load (s-const p v) r)    = CompileX86-64.compile-const (reg-for r) p v
compile-abstract (instr-load (s-code ℓ) r)       = lea (reg-for r) (rip+label ℓ) ∷ []
compile-abstract (instr-store r p)               = mov (place-of p) (reg (reg-for r)) ∷ []

-- instr-alloc-heap: bump-allocator implementation.
-- Plan 0.14: r15 holds the heap top pointer (initialized by the runtime
-- at program startup). To allocate n slots:
--   mov rax, r15      ; Output := current heap top
--   add r15, n*8      ; bump heap top by n words
-- The freshly-allocated block lives at the OLD r15 value (now in rax).
-- This is a single-threaded bump allocator; no GC, no recycling. Heap
-- size is bounded by the initial allocation (see runtime).
compile-abstract (instr-alloc-heap r n) =
  mov (reg (reg-for r)) (reg r15) ∷
  add (reg r15) (imm (slots n)) ∷ []

-- instr-dealloc-stack: deallocate N slots from stack
-- x86: add rsp, N*8

-- instr-push-frame: push new frame with capacity N
-- x86: push rbp; mov rbp, rsp; sub rsp, N*8

-- instr-pop-frame: restore caller frame
-- x86: mov rsp, rbp; pop rbp

-- instr-call-closure: jump to closure code (via indirect call)
-- Closure in r12, code-ptr at [r12 + 8]
-- x86: call [r12 + 8]
compile-abstract instr-call-closure =
  call (mem (base+disp r12 slot-size)) ∷ []

------------------------------------------------------------------------
-- OCP-0003: Worklist Instructions
--
-- Worklist operations support loop-based tree traversal at runtime.
-- These are simplified implementations matching the abstract semantics.
-- A full implementation would include counter management.
------------------------------------------------------------------------

-- worklist-init: Initialize worklist (no-op in simplified model)
-- x86: (empty - no runtime effect)

-- worklist-push: Push Output to worklist at slot
-- x86: mov [rsp + slot*8], rax  (same as store-at-slot)

-- worklist-pop: Pop from worklist at slot to Output
-- x86: mov rax, [rsp + slot*8]  (same as load-from-slot)

-- worklist-check: Check if worklist is empty (no-op in simplified model)
-- x86: (empty - proofs use Star-based reasoning, not loop mechanics)

-- instr-reclaim-to: set next-slot to n (allocation bookkeeping only)
-- x86: (empty - pure AllocState update, no machine effect)
-- instr-free-heap: no code yet (plan 0.123 M2: the bump allocator never
-- reuses a block; the free-list and pop code come with M3)
compile-abstract (instr-free-heap n) = []
-- (D634: the chain free is the allocator's: `AllocExpand.chain-code`, expanded before)
compile-abstract (instr-free-chain n _ _) = []
-- D814 (PROTOTYPE): a block linked to a list: one move where the head is in `%r14` (the hand's `SPLICE2`, its
-- first half), else through the scratch `%r11`
compile-abstract (instr-list (l-link r h))  = linkCode (place-of (p-rec h)) (place-of (p-at r free-link))
-- (the hand-gap sweep S3) a list's head moved on: one load where the head is in `%r14` (the hand's `movq 8(dst), %r14`)
compile-abstract (instr-list (l-next r h))  = nextCode (place-of (p-at r free-link)) (place-of (p-rec h))
-- (plan 0.159 C3: the others are expanded before this, `AllocExpand`)
compile-abstract (instr-list (l-bumpt r n)) = top-room n ++ mov (reg (reg-for r)) (reg r15) ∷ add (reg r15) (imm (slots n)) ∷ []
compile-abstract (instr-list l-fits)        = fits-code
compile-abstract (instr-list (l-room n))    = top-room n
{-# CATCHALL #-}
compile-abstract (instr-list o) = []
-- instr-room k (plan 0.123 A.4): the next k words fit iff the frontier plus
-- them is at or below the stack pointer; if not, call the Host's `once_exhausted`,
-- which ends the run. r11 is no role's, and `ja` jumps to it only on failure.
-- x86: leaq 8k(%r15), %r11 ; cmpq %rsp, %r11 ; ja once_exhausted
-- D485: a check of no words emits nothing (the layout keeps the frontier at or below
-- the stack pointer: `FlatCorrespondence.sep`)
-- D488 (a3): the check is two parts against the stack limit `L` (record word 0):
-- cells, `frontier + 8h ≤ L`; stack, `L + 8s ≤ %rsp`; a part of 0 emits nothing
-- D492: the stack part first (it may lower the limit), then the cells' part
compile-abstract (instr-room r) = room-code (Room.room-h r) (Room.room-s r)

-- Plan 0.10 Phase B: SigOp dispatch, one symbolic call.
-- plan 0.111 S2.4 (D770): an EXTERNAL call follows the convention (D768): a
-- block answer's destination in `rsi` (`ext-move`); an internal SigOp's block
-- is Once's own code: the call alone.
compile-abstract (instr-sigop si) =
  sigop-code (sigop-owner (SigOpInfo.sem si)) (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si))

-- Plan 0.2.4.2 Phase D follow-up: save Input1 register to the
-- closure register. On x86-64 SysV: rdi holds the apply argument
-- (Input1), r12 is reserved as the closure pointer for the indirect
-- call `call *0x8(%r12)`.
compile-abstract instr-save-closure-reg =
  mov (reg r12) (reg rdi) ∷ []

-- Plan 0.29 (M5): register ops (plan 0.135: `out-nz` is the one op left).
-- plan 0.108: `out-nz` (Output := Output ≠ 0), branch-free: CF := (rax <u 1),
-- rax := −CF, rax := 1 − CF.
compile-abstract (instr-reg-op out-nz)             = cmp (reg rax) (imm 1) ∷ sbb (reg rax) (reg rax) ∷ add (reg rax) (imm 1) ∷ []
compile-abstract (instr-reg-op out-z)              = test (reg rax) (reg rax) ∷ setcc cc-e rax ∷ movzb rax rax ∷ []
compile-abstract (instr-reg-op (r-dead _))         = []
compile-abstract (instr-reg-op (r-bit _))         = []
-- ★ D629: a register-operand SigOp (`RegSigop`: a chain body inline, any other the block's call)
compile-abstract (instr-reg-op (r-sigop si as d)) = rsigop-x86 si (Data.List.map ropnd-of as) (reg-for d)
-- Plan 0.32 (M3): flat control flow lowers 1-to-1 to x86 (the whole point
-- of flattening — abstract jump ↔ target jump, no structured expansion).
compile-abstract (instr-ctrl (c-label n))          = label (once n) ∷ []
compile-abstract (instr-ctrl (c-jmp n))            = jmp (once n) ∷ []
-- Plan 0.63 (D082 + step 2a): a closure-body entry is a label in the
-- `thunk` provenance — same emitted text (`.L_thunk_<n>:`), disjoint from
-- every jump target by `_≡ᵇᴸ_`'s catch-all — FOLLOWED BY the body's frame
-- reservation, and a return RELEASES that frame before returning. Both
-- blocks are byte-for-byte what `emit-thunk-body` emits as text today.
compile-abstract (instr-ctrl (c-entry e b))        = label (callee e) ∷ spAdj (λ n → sub (reg rsp) (imm n)) (slots b)
-- plan 0.107: the start (`once_main`) — the outermost frame (nothing called the
-- program, so no return to spill). The Host set the heap register (C.5).
-- D488: the start checks that `main`'s frame and the stack it reserves fit
-- (the room check's code at `start-stack-words + b`), reserves the frame, and
-- sets the stack limit, record word 0, to `rsp − 8·start-stack-words`
-- (D492 stage 4: the reserve is the instruction's, `rsv`)
compile-abstract (instr-ctrl (c-start b rsv))          =
  lea r11 (base+disp r15 (slots (rsv + b))) ∷
  cmp (reg r11) (reg rsp) ∷
  ja-sym host-exhausted-symbol ∷
  sub (reg rsp) (imm (slots b)) ∷
  mov (reg r11) (reg rsp) ∷
  sub (reg r11) (imm (slots rsv)) ∷
  mov (mem (rip+sym alloc-record-symbol 0)) (reg r11) ∷ []
-- D320: the program leaves by the Host's `leave`, a call of its one fixed symbol.
compile-abstract (instr-ctrl c-leave)                   = call-sym host-leave-symbol ∷ []
-- plan 0.159 shape 1: a word pushed, its room checked first; popped
compile-abstract (instr-ctrl (c-push r))           = push-room ++ push (reg (reg-for r)) ∷ []
compile-abstract (instr-ctrl (c-pop r))            = pop (reg-for r) ∷ []
-- (plan 0.159 C9) pushed, and called, the room asked before
compile-abstract (instr-ctrl (c-keep r))           = push (reg (reg-for r)) ∷ []
compile-abstract (instr-ctrl (c-call-top f))       = call-l (callee (e-fn f)) ∷ []
-- (the word read once, into the scratch register: read from the cell twice, a tree's map is 6 % slower)
compile-abstract (instr-ctrl (c-push-at r k))      =
  mov (reg r11) (place-of (p-at r k)) ∷ test (reg r11) (reg r11) ∷ je-fwd3 ∷ push-room ++ push (reg r11) ∷ local-3 ∷ []
-- D245: a direct call of a program function is `call once_<f>`.
compile-abstract (instr-ctrl (c-call-fn f))        = call-l (callee (e-fn f)) ∷ []
compile-abstract (instr-ctrl (c-ret b))            = spAdj (λ n → add (reg rsp) (imm n)) (slots b) ++ ret ∷ []
-- Plan 0.34: a conditional branch lowers to cmp+je (2 instrs). On a
-- flag-less target (RISC-V) this is a single compare-and-branch.
compile-abstract (instr-ctrl (c-branch-tag-zero n)) =
  cmp (mem (base+disp rdi 0)) (imm 0) ∷ je (once n) ∷ []
-- ★ D630: a register's word tested (a tag 0 is the word 0; a heap pointer is not)
compile-abstract (instr-ctrl (c-branch-reg (cd-mem r k) true n))  = cmp (place-of (p-at r k)) (imm 0) ∷ je (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-mem r k) false n)) = cmp (place-of (p-at r k)) (imm 0) ∷ jne (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-tag r) true n))  = test (reg (reg-for r)) (reg (reg-for r)) ∷ je (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-tag r) false n)) = test (reg (reg-for r)) (reg (reg-for r)) ∷ jne (once n) ∷ []
-- (plan 0.165 C1) a comparison's branch: `cmpq x, r` then the jump on its condition (`true`: when the
-- comparison is false)
compile-abstract (instr-ctrl (c-branch-reg (cd-cmp o r x) z n)) = cmp (reg (reg-for r)) (ropnd-of x) ∷ jcc (ccOf o z) (once n) ∷ []
-- (decision B) the compare with 0 the subtraction before it made (`CCC.Machine.ZeroFlag`): the jump on its zero flag
compile-abstract (instr-ctrl (c-branch-reg (cd-zf r) true n))   = jne (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-zf r) false n))  = je (once n) ∷ []

------------------------------------------------------------------------
-- Trace compilation: compile a whole trace to x86
--
-- `compile-trace-cnt o n` is what the compiler emits. It threaded a label
-- counter for the nested `instr-case-on-tag`/`instr-loop` expansions; plan
-- 0.135 retired both, so every instruction lowers block-wise and the counter
-- passes through untouched (`compile-trace-cnt-agrees`).
------------------------------------------------------------------------

compile-trace-cnt : CanonicalName → ℕ → AbstractTrace → ℕ × Program

compile-trace-cnt o n [] = n , []
compile-trace-cnt o n (i ∷ rest) =
  let (n1 , pr) = compile-trace-cnt o n rest
  in n1 , compile-abstract i ++ pr

-- Backward-compatible non-threaded variant — direct foldr.
compile-trace : AbstractTrace → Program
compile-trace [] = []
compile-trace (i ∷ is) = compile-abstract i ++ compile-trace is

-- The two lowerings agree — same program, counter untouched. This is what
-- lets the flat↔x86 correspondence, which is stated over `compile-trace`, be
-- ABOUT the program `Once.Target.X86-64` actually emits (`compile-trace-cnt`).
-- (Plan 0.54 rung D stated it on `NoNested` traces only; with the nested
-- instructions retired, plan 0.135, it holds outright.)
compile-trace-cnt-agrees : ∀ (o : CanonicalName) (n : ℕ) (t : AbstractTrace)
                         → compile-trace-cnt o n t ≡ (n , compile-trace t)
compile-trace-cnt-agrees o n [] = refl
compile-trace-cnt-agrees o n (i ∷ rest) =
  cong (λ p → proj₁ p , compile-abstract i ++ proj₂ p)
       (compile-trace-cnt-agrees o n rest)
