-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.AbstractToX86-32
--
-- Compilation from AbstractInstr to x86-32 instructions.
--
-- Each AbstractInstr compiles to a short sequence of x86-32 instructions.
-- This module provides the mapping; simulation proofs would go in
-- DirectSimulation.agda.
--
-- x86-32 calling convention (cdecl):
--   - Arguments pushed on stack right-to-left
--   - Return value in eax (or eax:edx for 64-bit)
--   - Callee-saved: ebx, esi, edi, ebp
--   - Caller-saved: eax, ecx, edx
--
-- Once's mapping:
--   - eax: Output register (return value)
--   - ecx: Input1 register (first logical argument)
--   - ebp: unused by the slot machine (slots are esp-relative)
--   - ebx: a name's register (callee-saved), the third of `gp-order`
--   - edx: the closure pointer, from `instr-save-closure-reg` to the call
------------------------------------------------------------------------

module Once.CCC.Target.X86-32.AbstractToX86-32 where

open import Data.Nat.Base using (ℕ; zero; suc; _∸_; _+_; _<ᵇ_)
open import Data.Bool.Base using (Bool; true; false)
import Data.Nat as ℕ
open import Data.List using ([]; _∷_; _++_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Once.Target.SymbolFresh using (host-leave-symbol; host-exhausted-symbol; alloc-record-symbol)
open import Once.Target.Symbol using (once-symbol-path)

-- Import x86-32 syntax
open import Once.CCC.Target.X86-32.Syntax
  using (Operand; Instr; base; base+disp; abs-sym; reg; mem; imm; mov; lea; add; sub; sbb; imul; cmp; push; pop; call; call-sym; ret; je; jbe-fwd; local-1; jbe-fwd2; jb-fwd2; je-fwd3; local-3; local-2; label; call-l; mov-code; jmp-l; ud2; test; jne; jcc; Cc; cc-e; cc-ne; cc-l; cc-ge; cc-g; cc-le; setcc; movzb; Program; slot-size; slots)
open import Once.CCC.Label using (once; callee; e-fn)
open import Once.Target.X86-32.PhysReg using (Reg; eax; ecx; edx; esp; esi; ebp; edi; gp-order)
import Once.Target.GpOrder
open import Once.CCC.Target.X86-32.RegSigop using (rsigop-x86-32; ccOf)
import Data.List
open import Once.Spec.Name using (CanonicalName)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; Internal; External; sigop-owner)
import Once.CCC.Codegen.SigOpCall as SigOpCall
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Data.Sum using (_⊎_)
open import Data.String using (String)
open import Once.Type using (fits-int; fits-float)
open import Once.Spec.Float.Dyadic using (binary32)
open import Once.Float.Word using (round)
import Once.Spec.Word as OnceWord
module IntW = OnceWord.Width 32
  using (fromℤ; modulus)

-- Import AbstractInstr from SMCore
open import Once.Arith.CmpOp using (CmpOp; c-lt; c-le; c-gt; c-ge; c-eq; c-ne)
open import Once.CCC.Machine.SMCore
  using (start-stack-words; module Room; AbstractInstr; AbstractTrace; AbstractReg; Input1; Output; Gp; Place; p-slot; p-at; p-rec; Src; s-reg; s-word; s-addr-slot; s-addr-at; s-tag; s-const; s-code; instr-load; instr-store; instr-alloc-heap; instr-call-closure; instr-sigop; instr-save-closure-reg; instr-reg-op; instr-free-heap; instr-free-chain; instr-list; l-bumpt; l-fits; l-room; l-link; l-next; free-link; instr-room; instr-ctrl; out-nz; out-z; r-dead; r-bit; r-sigop; ROpnd; ro-reg; ro-at; ro-lit; c-label; c-jmp; c-branch-tag-zero; c-branch-reg; cd-tag; cd-cmp; cd-zf; cd-mem; c-ret; c-entry; c-call-fn; c-start; c-leave; c-push; c-pop; c-push-at; c-keep; c-call-top)
open import Once.CCC.Machine.Locations using (Slot)

------------------------------------------------------------------------
-- Slot to displacement conversion
--
-- Convert a logical slot number to an x86-32 displacement.
-- Slots are indexed from current frame, growing upward (higher addresses).
------------------------------------------------------------------------

slot-to-disp : Slot → ℕ
slot-to-disp n = n ℕ.* slot-size

------------------------------------------------------------------------
-- AbstractInstr → x86-32 Program
--
-- Each AbstractInstr compiles to a short x86-32 instruction sequence.
-- The mapping follows the SlotMachine operational semantics.
--
-- Key register mapping:
--   Input1  → ecx
--   Output → eax
--   Frame  → esp (slots are ESP-relative, as on x86-64 — plan 0.69)
--   Closure → edx (live from its load to the call only)
------------------------------------------------------------------------

-- D378: the room check's code for a need of `k` words (see `instr-room` below)
room-code : ℕ → Program
room-code k =
  sub (reg esi) (reg esp) ∷
  sub (reg esi) (imm 1) ∷
  cmp (reg esi) (imm (IntW.modulus ∸ suc (slots k))) ∷
  jbe-fwd ∷
  call-sym host-exhausted-symbol ∷
  local-1 ∷
  add (reg esi) (imm 1) ∷
  add (reg esi) (reg esp) ∷ []

-- D488: the check when its need is a word, else the call it would make
fits-or-out : Bool → Program → Program
fits-or-out true  c = c
fits-or-out false _ = call-sym host-exhausted-symbol ∷ []

-- …whether a need of `k` words is a word
room-fits? : ℕ → Bool
room-fits? k = slots k <ᵇ IntW.modulus

-- D488 (a3): a part whose need is no word: the call, the limit's word read first (as
-- the part's code reads it: one shape of references)
out-code : Program
out-code = mov (reg edx) (mem (abs-sym alloc-record-symbol 0)) ∷ call-sym host-exhausted-symbol ∷ []

part : Bool → Program → Program
part true  c = c
part false _ = out-code

-- the cells' part, the room `L − esi` in edx (no borrow: the frontier is at or below
-- `L`), compared as the room check compares (D378): `edx := esi − L − 1`, which is
-- `2³² − (L − esi) − 1`, against `2³² − 4h − 1`
heap-room : ℕ → Program
heap-room h =
  mov (reg edx) (reg esi) ∷
  sub (reg edx) (mem (abs-sym alloc-record-symbol 0)) ∷
  sub (reg edx) (imm 1) ∷
  cmp (reg edx) (imm (IntW.modulus ∸ suc (slots h))) ∷
  jbe-fwd ∷
  call-sym host-exhausted-symbol ∷
  local-1 ∷ []

-- the stack's: the room `esp − L` (no borrow: the limit is at or below the stack pointer)
stack-room : ℕ → Program
stack-room k =
  mov (reg edx) (mem (abs-sym alloc-record-symbol 0)) ∷
  sub (reg edx) (reg esp) ∷
  sub (reg edx) (imm 1) ∷
  cmp (reg edx) (imm (IntW.modulus ∸ suc (slots k))) ∷
  jbe-fwd ∷
  call-sym host-exhausted-symbol ∷
  local-1 ∷ []

heap-code : ℕ → Program
heap-code zero      = []
heap-code h@(suc _) = part (room-fits? h) (heap-room h)

stack-code : ℕ → Program
stack-code zero      = []
stack-code k@(suc _) = part (room-fits? k) (stack-room k)

-- D491 (the moving limit): a check's stack part with words `s` (cells `h`). If the room
-- `esp − L` holds `4s` (`stack-room`'s compare), on (`jbe 2f`); else the region must hold
-- the cells and the stack (the start's check, D378's room `esp − esi` against `4(h+s)`, the
-- frontier register restored past its skip; also what makes `esp − 4s` borrow-free), and
-- `L := esp − 4s` (`2:`). A stack part whose words are no word cannot fit: it reads the
-- record, calls, and writes the record (the references in their order), never past the call.
-- (the region's part given whether its need is a word)
-- (the slow side, from the region's test on, to `2:`)
lower-slow : Bool → ℕ → ℕ → Program
lower-slow c h k =
  fits-or-out c (room-code (h + k)) ++
  (mov (reg edx) (reg esp) ∷
   sub (reg edx) (imm (slots k)) ∷
   mov (mem (abs-sym alloc-record-symbol 0)) (reg edx) ∷
   local-2 ∷ [])

-- ★ plan 0.159 C2: a push's check, for its one word: there is room iff the frontier is below the stack pointer (both are
-- words' addresses), against the frontier's own register. The limit `L` is not asked, nor lowered: a function that
-- pushes allocates nothing and calls nothing while a pushed word is there (`VCode.Compile.Lower.TreeDown`), and
-- has popped them all when it ends, so nothing reads `L` meanwhile and the stack is above it again after.
push-room : Program
push-room = cmp (reg esi) (reg esp) ∷ jb-fwd2 ∷ call-sym host-exhausted-symbol ∷ local-2 ∷ []

-- ★ plan 0.159 C4: a fresh block's room in a loop with words pushed: the frontier past it at or below the stack pointer
top-code : ℕ → Program
top-code h = part (room-fits? h)
  (mov (reg edx) (reg esi) ∷ sub (reg edx) (reg esp) ∷ sub (reg edx) (imm 1) ∷ cmp (reg edx) (imm (IntW.modulus ∸ suc (slots h)))
   ∷ jbe-fwd ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ [])

-- …and where the loop is left, its words popped: the frontier at or below the limit, as all other code has it
fits-code : Program
fits-code = cmp (reg esi) (mem (abs-sym alloc-record-symbol 0)) ∷ jbe-fwd ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []

lower-room-c : Bool → ℕ → ℕ → Program
lower-room-c c h k =
  mov (reg edx) (mem (abs-sym alloc-record-symbol 0)) ∷
  sub (reg edx) (reg esp) ∷
  sub (reg edx) (imm 1) ∷
  cmp (reg edx) (imm (IntW.modulus ∸ suc (slots k))) ∷
  jbe-fwd2 ∷ lower-slow c h k

lower-room : ℕ → ℕ → Program
lower-room h k = lower-room-c (room-fits? (h + k)) h k

lower-out : Program
lower-out =
  mov (reg edx) (mem (abs-sym alloc-record-symbol 0)) ∷
  call-sym host-exhausted-symbol ∷
  mov (mem (abs-sym alloc-record-symbol 0)) (reg edx) ∷ []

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
  sub (reg esp) (imm (slots b)) ∷
  mov (reg edx) (reg esp) ∷
  sub (reg edx) (imm (slots rsv)) ∷
  mov (mem (abs-sym alloc-record-symbol 0)) (reg edx) ∷ []

-- D527: the roles' registers (the argument in ecx, the result in eax)
reg-for : AbstractReg → Reg
reg-for Input1 = ecx
reg-for Output = eax
-- D636/D791: `Gp i` is the i-th of the arch's allocation order (`PhysReg.gp-order`: edi, ebp and ebx,
-- callee-saved for C; not edx, the arith blocks' and the room checks' scratch, the chains' spare)
reg-for (Gp i) = Once.Target.GpOrder.at gp-order i

-- plan 0.111 S2.4 (D769): the moves into the convention's registers before an
-- external call (`Once.Target.X86-32.ABI`, D767): the argument is already in
-- `ecx` (Input1); a block answer's destination (`SigOpCall.block-answer`)
-- moves from Output's `eax`, where the lowering put it (D451), to `dst` = `edx`
-- (D4; edx is no role's and no Gp's, D636)
ext-move : Bool → Program
ext-move true  = mov (reg edx) (reg eax) ∷ []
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

-- a place's memory operand: a slot esp-relative; a flat value's word k at 4k
-- from its pointer (plan 0.123 B.4); the allocator record's word k at the
-- record symbol plus 4k (D470/D472)
place-of : Place → Operand
place-of (p-slot k)  = mem (base+disp esp (slot-to-disp k))
place-of (p-at r k)  = mem (base+disp (reg-for r) (slot-to-disp k))
place-of (p-rec k)   = mem (abs-sym alloc-record-symbol (slot-to-disp k))

-- ★ D636: a register SigOp's operand: its register, or a word in memory as a place's
ropnd-of : ROpnd → Operand
ropnd-of (ro-reg r)  = reg (reg-for r)
ropnd-of (ro-at r k) = place-of (p-at r k)
ropnd-of (ro-lit n)  = imm n


-- (cata roadmap PROTOTYPE) a frame of no words adjusts nothing: `sub/add $0` elided (the allocator's routines)
spAdj : (ℕ → Instr) → ℕ → Program
spAdj f zero    = []
spAdj f (suc n) = f (suc n) ∷ []

compile-abstract : AbstractInstr → Program

-- D527: a load is one `mov` or `lea` into the register, a store one `mov` from
-- it. A FLOAT LITERAL IS SINGLE PRECISION HERE (plan 0.66, D109): on a 32-bit
-- target a `Float` is single, as in every 32-bit ABI, so it loads like any other
-- immediate (`enc-sv` uses the same encoder, the core's `fenc`). D115: an `Int`
-- literal is materialised at 32 bits, two's complement.
compile-abstract (instr-load (s-reg r′) r)              = mov (reg (reg-for r)) (reg (reg-for r′)) ∷ []
compile-abstract (instr-load (s-word p) r)              = mov (reg (reg-for r)) (place-of p) ∷ []
compile-abstract (instr-load (s-addr-slot k) r)         = lea (reg-for r) (base+disp esp (slot-to-disp k)) ∷ []
compile-abstract (instr-load (s-addr-at r′ k) r)        = lea (reg-for r) (base+disp (reg-for r′) (slot-to-disp k)) ∷ []
compile-abstract (instr-load (s-tag n) r)               = mov (reg (reg-for r)) (imm n) ∷ []
compile-abstract (instr-load (s-const fits-int v) r)    = mov (reg (reg-for r)) (imm (IntW.fromℤ v)) ∷ []
compile-abstract (instr-load (s-const fits-float v) r)  = mov (reg (reg-for r)) (imm (round binary32 v)) ∷ []
compile-abstract (instr-load (s-code ℓ) r)              = mov-code (reg-for r) ℓ ∷ []
compile-abstract (instr-store r p)                      = mov (place-of p) (reg (reg-for r)) ∷ []

-- instr-alloc-heap: allocate a heap cell.
-- Plan 0.53: mirror x86-64's r15 bump allocator with esi (i386 has no r15).
-- esi = heap top (set by the Host's `enter` to the region's bottom, C.5):
--   mov eax, esi       ; Output := current heap top
--   add esi, n*4       ; bump by n words (4-byte i386 words)
compile-abstract (instr-alloc-heap r n) =
  mov (reg (reg-for r)) (reg esi) ∷
  add (reg esi) (imm (slots n)) ∷ []

-- instr-dealloc-stack: deallocate N slots from stack
-- x86-32: add esp, N*4

-- instr-push-frame: push new frame with capacity N
-- x86-32: push ebp; mov ebp, esp; sub esp, N*4

-- instr-pop-frame: restore caller frame
-- x86-32: mov esp, ebp; pop ebp

-- instr-call-closure: jump to closure code (via indirect call)
-- Closure in edx, code-ptr at [edx + 4]
-- x86-32: call [edx + 4]
compile-abstract instr-call-closure =
  call (mem (base+disp edx slot-size)) ∷ []

------------------------------------------------------------------------
-- Worklist operations (for Cata/recursion scheme support)
--
-- These are placeholders for the recursive worklist-based iteration.
-- A full implementation would include counter management.
------------------------------------------------------------------------

-- worklist-init: Initialize worklist (no-op in simplified model)
-- x86-32: (empty - no runtime effect)

-- worklist-push: Push Output to worklist at slot
-- x86-32: mov [esp + slot*4], eax  (same as store-at-slot)

-- worklist-pop: Pop from worklist at slot to Output
-- x86-32: mov eax, [esp + slot*4]  (same as load-from-slot)

-- worklist-check: Check if worklist is empty (no-op in simplified model)
-- x86-32: (empty - proofs use Star-based reasoning, not loop mechanics)

-- instr-reclaim-to: set next-slot to n (allocation bookkeeping only)
-- x86-32: (empty - pure AllocState update, no machine effect)
-- instr-free-heap: no code yet (plan 0.123 M2: the bump allocator never
-- reuses a block; the free-list and pop code come with M3)
compile-abstract (instr-free-heap n) = []
-- (D633: the chain free is the allocator's: `AllocExpand.chain-code`, expanded before)
compile-abstract (instr-free-chain n _ _) = []
-- (plan 0.159 C3: the others are expanded before this, `AllocExpand`)
compile-abstract (instr-list (l-bumpt r n)) = top-code n ++ mov (reg (reg-for r)) (reg esi) ∷ add (reg esi) (imm (slots n)) ∷ []
compile-abstract (instr-list l-fits)        = fits-code
compile-abstract (instr-list (l-room n))    = top-code n
-- D813 (PROTOTYPE): a block linked to a list, the head read into the scratch `edx`
compile-abstract (instr-list (l-link r h))  = mov (reg edx) (place-of (p-rec h)) ∷ mov (place-of (p-at r free-link)) (reg edx) ∷ []
compile-abstract (instr-list (l-next r h))  = mov (reg edx) (place-of (p-at r free-link)) ∷ mov (place-of (p-rec h)) (reg edx) ∷ []
{-# CATCHALL #-}
compile-abstract (instr-list o) = []
-- instr-room k (plan 0.123 A.4): the next k words fit iff the room between the
-- frontier and the stack pointer holds them; if not, call the Host's
-- `once_exhausted`, which ends the run. Every register has a role or is the
-- frame pointer, so the frontier register itself carries the comparison and is
-- restored past the skip (the call never returns, so only the fitting path
-- needs it back).
--
-- D378: the ROOM is compared, never the sum `frontier + 4k`, which can wrap and
-- pass a check that must fail. With D = esp − esi (no borrow: the frontier is
-- not above the stack pointer), `esi − esp − 1` is exactly 2³² − D − 1, so
-- `jbe` against 2³² − 4k − 1 skips iff D ≥ 4k — at every D, none included.
-- x86-32: subl %esp, %esi ; subl $1, %esi ; cmpl $(2³²−4k−1), %esi ; jbe 1f ;
--         call once_exhausted ; 1: addl $1, %esi ; addl %esp, %esi
-- D485: a check of no words emits nothing (the layout's separation is its room)
-- D488 (a3): the check is two parts against the stack limit `L` (record word 0):
-- cells, `frontier + 4h ≤ L`; stack, `L + 4s ≤ %esp`; a part of 0 emits nothing
-- D491: the stack part first (it may lower the limit), then the cells' part
compile-abstract (instr-room r) = room-code′ (Room.room-h r) (Room.room-s r)
-- D488: a need that is no word (`4k ≥ 2³²`) no region meets: the check is then the call
-- itself (`fits-or-out`), so no assumption says needs fit

-- Plan 0.11: name-agnostic SigOp codegen.
-- Emit a single symbolic call; linker resolves the name at build time
-- to the externally-defined function body. CCC stays name-agnostic.
-- plan 0.111 S2.4 (D769): an EXTERNAL call follows the convention (D767): a
-- block answer's destination in `edx` (`ext-move`); an internal SigOp's block
-- is Once's own code: the call alone.
compile-abstract (instr-sigop si) =
  sigop-code (sigop-owner (SigOpInfo.sem si)) (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si))
-- Plan 0.2.4.2: save closure-register. On x86-32 the closure pointer
-- lives in edx (x86-64's r12): nothing between this move and the call (the arguments' moves)
-- uses edx. Input1 is in ecx. Move ecx into edx so the `call [edx + 4]` resolves correctly.
compile-abstract instr-save-closure-reg =
  mov (reg edx) (reg ecx) ∷ []

-- Plan 0.53 (mirror x86-64 M5): register ops (plan 0.135: `out-nz` is the
-- one op left; edx = closure, esi = heap, ecx = Input1, eax = Output,
-- ebp = frame).
-- plan 0.108: `out-nz`, branch-free (see the x86-64 lowering).
compile-abstract (instr-reg-op out-nz)             = cmp (reg eax) (imm 1) ∷ sbb (reg eax) (reg eax) ∷ add (reg eax) (imm 1) ∷ []
compile-abstract (instr-reg-op out-z)              = test (reg eax) (reg eax) ∷ setcc cc-e eax ∷ movzb eax eax ∷ []
compile-abstract (instr-reg-op (r-dead _))         = []
compile-abstract (instr-reg-op (r-bit _))         = []
-- D636: a register-operand SigOp: the two-address chain (`RegSigop`)
compile-abstract (instr-reg-op (r-sigop si as d)) = rsigop-x86-32 si (Data.List.map ropnd-of as) (reg-for d)
-- Plan 0.53 (mirror x86-64 M3/0.34): flat control. Input1 ptr = ecx (tag at
-- 0(ecx)).
compile-abstract (instr-ctrl (c-label n))               = label (once n) ∷ []
compile-abstract (instr-ctrl (c-jmp n))                 = jmp-l (once n) ∷ []
-- Plan 0.63: closure-body entry / return, and the label provenance that makes
-- the entry NAMEABLE. `instr-load-code-addr n` renders `.L_thunk_<n>`; the
-- body's entry marker must emit exactly that symbol, so it carries the `thunk`
-- provenance — the same choice x86-64 makes (D082), for the same reason: a
-- `c-jmp` can never land on a body entry, definitionally.
--
-- Until the flip (2026-08-05) this emitted a bare `label n` while
-- `emit-thunk-body` defined `.L_thunk_<n>` as separate TEXT. With the bodies
-- inline that text is gone, so the reference had no definition — an undefined
-- symbol at link, caught by the exit tests, invisible to the proofs.
compile-abstract (instr-ctrl (c-entry e b))             = label (callee e) ∷ spAdj (λ n → sub (reg esp) (imm n)) (slots b)
-- plan 0.107: the start (`once_main`) — the outermost frame. The Host set the
-- heap register (plan 0.123 C.5).
-- D488: the start checks that `main`'s frame and the stack it reserves fit
-- (the room check's code at `start-stack-words + b`), reserves the frame, and
-- sets the stack limit, record word 0, to `esp − 4·start-stack-words`
-- (`edx` is no role's)
compile-abstract (instr-ctrl (c-start b rsv))               =
  fits-or-out (room-fits? (rsv + b)) (room-code (rsv + b)) ++ start-tail b rsv
-- D320: the program leaves by the Host's `leave`, a call of its one fixed symbol.
compile-abstract (instr-ctrl c-leave)                   = call-sym host-leave-symbol ∷ []
-- plan 0.159 shape 1: a word pushed, its room checked first; popped
compile-abstract (instr-ctrl (c-push r))                = push-room ++ push (reg (reg-for r)) ∷ []
compile-abstract (instr-ctrl (c-pop r))                 = pop (reg-for r) ∷ []
-- (plan 0.159 C9) pushed, and called, the room asked before
compile-abstract (instr-ctrl (c-keep r))                = push (reg (reg-for r)) ∷ []
compile-abstract (instr-ctrl (c-call-top f))            = call-l (callee (e-fn f)) ∷ []
-- (the word read once, into the scratch register, as on x86-64)
compile-abstract (instr-ctrl (c-push-at r k))           =
  mov (reg edx) (place-of (p-at r k)) ∷ test (reg edx) (reg edx) ∷ je-fwd3 ∷ push-room ++ push (reg edx) ∷ local-3 ∷ []
-- D245: a direct call of a program function is `call once_<f>`.
compile-abstract (instr-ctrl (c-call-fn f))             = call-l (callee (e-fn f)) ∷ []
compile-abstract (instr-ctrl (c-ret b))                 = spAdj (λ n → add (reg esp) (imm n)) (slots b) ++ ret ∷ []
compile-abstract (instr-ctrl (c-branch-tag-zero n))     = cmp (mem (base ecx)) (imm 0) ∷ je (once n) ∷ []
-- D629: a register's word tested
compile-abstract (instr-ctrl (c-branch-reg (cd-mem r k) true n))  = cmp (place-of (p-at r k)) (imm 0) ∷ je (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-mem r k) false n)) = cmp (place-of (p-at r k)) (imm 0) ∷ jne (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-tag r) true n))  = test (reg (reg-for r)) (reg (reg-for r)) ∷ je (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-tag r) false n)) = test (reg (reg-for r)) (reg (reg-for r)) ∷ jne (once n) ∷ []
-- (plan 0.165 C1) a comparison's branch: `cmpl x, r` then the jump on its condition (`true`: when the
-- comparison is false)
compile-abstract (instr-ctrl (c-branch-reg (cd-cmp o r x) z n)) = cmp (reg (reg-for r)) (ropnd-of x) ∷ jcc (ccOf o z) (once n) ∷ []
-- (decision B) for now the compare with 0 made again, `test` (x86-64's lone `jcc` once its flags fact is shared)
compile-abstract (instr-ctrl (c-branch-reg (cd-zf r) true n))   = jne (once n) ∷ []
compile-abstract (instr-ctrl (c-branch-reg (cd-zf r) false n))  = je (once n) ∷ []

------------------------------------------------------------------------
-- Trace compilation: compile a whole trace to x86-32
------------------------------------------------------------------------

-- Plan 0.53: the trace compiler the emitter calls (mirror x86-64's
-- compile-trace-cnt). Its label counter served the nested case-on-tag/loop
-- expansions, retired by plan 0.135; it now passes through untouched.
compile-trace-cnt : CanonicalName → ℕ → AbstractTrace → ℕ × Program
compile-trace-cnt o n [] = n , []
compile-trace-cnt o n (i ∷ rest) =
  let (n1 , pr) = compile-trace-cnt o n rest
  in n1 , compile-abstract i ++ pr

compile-trace : AbstractTrace → Program
compile-trace [] = []
compile-trace (i ∷ is) = compile-abstract i ++ compile-trace is

------------------------------------------------------------------------
-- WHERE THE TWO LOWERINGS AGREE (plan 0.65, 2026-08-12).
--
-- The third target gets what x86-64 has had since plan 0.54 rung D and
-- riscv64 gained today. The correspondence is stated over `compile-trace`,
-- the plain fold, while `Once.Target.X86-32` emits `compile-trace-cnt`;
-- without this theorem an x86-32 correspondence would be about a program the
-- compiler does not emit.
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
