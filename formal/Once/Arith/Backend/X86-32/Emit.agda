-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.X86-32.Emit
--
-- Plan 0.53 — x86-32 arith-block emitter. Mirrors
-- `Once.Arith.Backend.X86-64.Emit` (x86-64) with i386 conventions.
--
-- Calling convention (matching the rest of Once's x86-32 codegen):
--   - `%ecx` holds the block input value pointer (Input1). A primitive Int
--     lives at `0(%ecx)`; a nested pair's `Fst`/`Snd` map to byte offsets
--     `0` / `4` (4-byte i386 words).
--   - The Int result is returned in `%eax` (Output); `%eax` also doubles as
--     the path-walk scratch.
--   - The 4 abstract arith registers (`AbsReg 0..3`) map to `%edx`, `%edi`,
--     `%ebx`, `%esi`. `%ebx` (closure) and `%esi` (heap) are GLOBAL in the
--     wider codegen, so the block saves/restores them (push/pop). `%edx` and
--     `%edi` are free (Scratch / Count, dead across a SigOp call).
--   - Scratch stack slots live at `4*slot(%esp)` within a reserved frame.
--     The block is a leaf (no calls), so it needs no return-address save
--     beyond what `ret` already handles.
------------------------------------------------------------------------

module Once.Arith.Backend.X86-32.Emit where

open import Data.Integer.Show using () renaming (show to showℤ)
open import Data.Nat.Base using (ℕ; _*_; _∸_)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Once.Float.Word using (round)
open import Once.Spec.Float.Dyadic using (binary32)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_)
open import Data.String.Base using (String; _++_)

open import Once.Arith.Backend.XInstr.Syntax
open import Once.Arith.CmpOp using (CmpOp; c-lt; c-le; c-gt; c-ge; c-eq; c-ne; FCmpOp; fcmp)
open import Once.Spec.Theory
  using (float-rounded; float-order; float-equality; ‵==ᵈ; ‵!=ᵈ; ‵<ᵈ; ‵<=ᵈ; ‵>ᵈ; ‵>=ᵈ; ‵<; ‵<=; ‵>; ‵>=; ‵==; ‵!=)
open import Once.Arith.Backend.XInstr.CodeGen using (emit-program)
open import Once.Arith.Machine.Shape using (InputPath)
open import Once.Arith.Machine.Compile using (compile-abs; required-scratch; normalize)
open import Once.Arith.Type using (NInt; NFloat)
open import Once.Arith.Machine.IR using (ArithBlock; mk-block)
open Once.Arith.Machine.IR.ArithBlock using (block-body)
open import Once.Arith.SigOp.Block using (block-name)
open import Once.Target.Symbol using (once-symbol-own)

------------------------------------------------------------------------
-- Register / scratch text
------------------------------------------------------------------------

open import Once.Target.X86-32.PhysReg using (Reg; edx; edi; showReg; owner)
open import Once.Target.RegConvention using (ccc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

-- ia32 is register-POOR: CCC live-uses all 8 GPRs, so there are NO CCC-free
-- registers. The arith block BORROWS edx/edi/ebx/esi (all `ccc`-owned) from the
-- single shared `Once.Target.X86-32.PhysReg` and PRESERVES them by save/restore
-- (the push/pop in the block framing below). So — unlike x86-64/riscv — the
-- honest fact is `arith-borrows : owner (arith-reg x) ≡ ccc`, marking that
-- PreservesCCC here is restore-correctness, not disjointness.
arith-reg : XReg → Reg
arith-reg XR0 = edx
arith-reg XR1 = edi

arith-borrows : ∀ x → owner (arith-reg x) ≡ ccc
arith-borrows XR0 = refl
arith-borrows XR1 = refl

reg-text : XReg → String
reg-text x = showReg (arith-reg x)

-- | A scratch slot lives at `4*slot(%esp)` within the reserved frame.
scratch-text : XScratch → String
scratch-text record { slot = s } =
  showℕ (4 * s) ++ "(%esp)"

------------------------------------------------------------------------
-- Per-instruction text
------------------------------------------------------------------------

-- | The binary32 canonicalising fixup. See the header.
canon-nan-32 : String → String
canon-nan-32 dst =
  "    ucomiss %xmm0, %xmm0\n" ++
  "    jnp 1f\n" ++
  "    pcmpeqd %xmm1, %xmm1\n" ++
  "    psrld $23, %xmm1\n" ++
  "    pslld $22, %xmm1\n" ++
  "    movaps %xmm1, %xmm0\n" ++
  "1:\n" ++
  "    movd %xmm0, " ++ dst ++ "\n"

-- D391: a leaf of the flat input (D381) is ONE word at its offset `k` from the
-- input pointer `%ecx`; a whole-input scalar (`[]`) is `%ecx` itself. (A float
-- leaf is loaded exactly as an integer one is.)
------------------------------------------------------------------------
-- plan 0.150: the FLOAT COMPARISONS (`Xfcmp-rrr`), at binary32 — the x86-64
-- sequences one format narrower, with ONE difference forced by the register
-- file: `%edx` is an ARITH register here (XR0), so the only GPR scratch is
-- `%eax` (the `Xdiv-rrr`/`Xcmp-rrr` footprint, `ExecArith.writes`). The second
-- key therefore waits on the stack (`pushl`, as `Xdiv-rrr` stashes its
-- divisor) and is compared from memory; the `%esp` restore comes after the
-- `setcc`, since `addl` clobbers the flags. Both operands are copied to
-- `%xmm0`/`%xmm1` before anything is written, so `dst` may alias either.
--
-- IEEE row: `ucomiss` (unordered sets ZF, PF, CF), `==.`/`!=.` combining the
-- parity flag through `%ah`. Order row: canonical NaN `0x7fc00000`, then the
-- unsigned key (sign bit set if non-negative, complemented if negative).
-- Identity row: word equality of the NaN-canonicalised patterns.
------------------------------------------------------------------------

-- | The NaN-canonical pattern of `xmm` into `%eax`, labels `l1`/`l2`.
fcanon-32 : String → String → String → String
fcanon-32 xmm l1 l2 =
  "    ucomiss " ++ xmm ++ ", " ++ xmm ++ "\n" ++
  "    jnp " ++ l1 ++ "f\n" ++
  "    movl $0x7fc00000, %eax\n" ++
  "    jmp " ++ l2 ++ "f\n" ++
  l1 ++ ":\n" ++
  "    movd " ++ xmm ++ ", %eax\n" ++
  l2 ++ ":\n"

-- | The unsigned-sortable totalOrder key of `%eax`, in place.
fkey-32 : String → String → String
fkey-32 l3 l4 =
  "    testl %eax, %eax\n" ++
  "    js " ++ l3 ++ "f\n" ++
  "    btcl $31, %eax\n" ++
  "    jmp " ++ l4 ++ "f\n" ++
  l3 ++ ":\n" ++
  "    notl %eax\n" ++
  l4 ++ ":\n"

fload-32 : String → String → String
fload-32 a b =
  "    movd " ++ a ++ ", %xmm0\n" ++
  "    movd " ++ b ++ ", %xmm1\n"

-- | The 0/1 result in `%al`, zero-extended into `dst`.
fset-32 : String → String
fset-32 dst =
  "    movzbl %al, %eax\n" ++
  "    movl %eax, " ++ dst ++ "\n"

-- | Key (or canonical pattern) of `b` pushed, of `a` in `%eax`, then the
-- compare `a − b`, `setcc`, and the stack restored.
fstack-cmp-32 : String → String
fstack-cmp-32 setcc =
  "    cmpl (%esp), %eax\n" ++
  "    " ++ setcc ++ " %al\n" ++
  "    addl $4, %esp\n"

forder-32 : String → String → String → String
forder-32 a b setcc =
  fload-32 a b ++
  fcanon-32 "%xmm1" "1" "2" ++ fkey-32 "3" "4" ++
  "    pushl %eax\n" ++
  fcanon-32 "%xmm0" "5" "6" ++ fkey-32 "7" "8" ++
  fstack-cmp-32 setcc

fident-32 : String → String → String → String
fident-32 a b setcc =
  fload-32 a b ++
  fcanon-32 "%xmm1" "1" "2" ++
  "    pushl %eax\n" ++
  fcanon-32 "%xmm0" "3" "4" ++
  fstack-cmp-32 setcc

fcmp-text-32 : FCmpOp → (dst a b : String) → String
fcmp-text-32 (fcmp float-rounded ‵<ᵈ) d a b =
  fload-32 a b ++ "    ucomiss %xmm0, %xmm1\n    seta %al\n" ++ fset-32 d
fcmp-text-32 (fcmp float-rounded ‵<=ᵈ) d a b =
  fload-32 a b ++ "    ucomiss %xmm0, %xmm1\n    setae %al\n" ++ fset-32 d
fcmp-text-32 (fcmp float-rounded ‵>ᵈ) d a b =
  fload-32 a b ++ "    ucomiss %xmm1, %xmm0\n    seta %al\n" ++ fset-32 d
fcmp-text-32 (fcmp float-rounded ‵>=ᵈ) d a b =
  fload-32 a b ++ "    ucomiss %xmm1, %xmm0\n    setae %al\n" ++ fset-32 d
fcmp-text-32 (fcmp float-rounded ‵==ᵈ) d a b =
  fload-32 a b ++
  "    ucomiss %xmm1, %xmm0\n    sete %al\n    setnp %ah\n    andb %ah, %al\n" ++ fset-32 d
fcmp-text-32 (fcmp float-rounded ‵!=ᵈ) d a b =
  fload-32 a b ++
  "    ucomiss %xmm1, %xmm0\n    setne %al\n    setp %ah\n    orb %ah, %al\n" ++ fset-32 d
fcmp-text-32 (fcmp float-order ‵<)  d a b = forder-32 a b "setb"  ++ fset-32 d
fcmp-text-32 (fcmp float-order ‵<=) d a b = forder-32 a b "setbe" ++ fset-32 d
fcmp-text-32 (fcmp float-order ‵>)  d a b = forder-32 a b "seta"  ++ fset-32 d
fcmp-text-32 (fcmp float-order ‵>=) d a b = forder-32 a b "setae" ++ fset-32 d
fcmp-text-32 (fcmp float-equality ‵==) d a b = fident-32 a b "sete"  ++ fset-32 d
fcmp-text-32 (fcmp float-equality ‵!=) d a b = fident-32 a b "setne" ++ fset-32 d

arg-load-text : XReg → InputPath → ℕ → String
arg-load-text dst [] _      = "    movl %ecx, " ++ reg-text dst ++ "\n"
arg-load-text dst (_ ∷ _) k = "    movl " ++ showℕ (4 * k) ++ "(%ecx), " ++ reg-text dst ++ "\n"

instr-text : XInstr → String
instr-text (Xmov-imm dst z)   = "    movl $" ++ showℤ z ++ ", " ++ reg-text dst ++ "\n"
instr-text (Xmov-rr dst src)  = "    movl " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n"
instr-text (Xmov-r-m s src)   = "    movl " ++ reg-text src ++ ", " ++ scratch-text s ++ "\n"
instr-text (Xmov-m-r dst s)   = "    movl " ++ scratch-text s ++ ", " ++ reg-text dst ++ "\n"
-- A float leaf is loaded exactly as an integer one is.
instr-text (Xmov-farg dst path k) = arg-load-text dst path k
instr-text (Xmov-arg dst path k)  = arg-load-text dst path k
instr-text (Xadd-rr dst src)  = "    addl " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n"
instr-text (Xsub-rr dst src)  = "    subl " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n"
instr-text (Ximul-rr dst src) = "    imull " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n"
-- D055 total signed division. `idivl` uses edx:eax implicitly; since %edx is
-- an arith register (XR0) here, the divisor is stashed on the stack so
-- `cltd`/`idivl` can freely clobber %edx, and both operands are read before
-- any clobber. Result in %eax. Guards div-by-0 and INT_MIN/-1 (both #DE).
-- plan 0.108: a SIGNED comparison into a 0/1 word (see the x86-64 emitter;
-- `%eax` is the arith scratch here too).
instr-text (Xcmp-rrr o dst a b) =
     "    cmpl " ++ reg-text b ++ ", " ++ reg-text a ++ "\n" ++
     "    " ++ setcc o ++ " %al\n" ++
     "    movzbl %al, %eax\n" ++
     "    movl %eax, " ++ reg-text dst ++ "\n"
  where setcc : CmpOp → String
        setcc c-lt = "setl"
        setcc c-le = "setle"
        setcc c-gt = "setg"
        setcc c-ge = "setge"
        setcc c-eq = "sete"
        setcc c-ne = "setne"
instr-text (Xdiv-rrr dst a b) =
     "    pushl " ++ reg-text b ++ "\n" ++
     "    movl " ++ reg-text a ++ ", %eax\n" ++
     "    cmpl $0, (%esp)\n" ++
     "    jne 1f\n" ++
     "    movl $-1, %eax\n" ++            -- a / 0 = -1
     "    jmp 3f\n" ++
     "1:\n" ++
     "    cmpl $-1, (%esp)\n" ++
     "    jne 2f\n" ++
     "    cmpl $0x80000000, %eax\n" ++
     "    jne 2f\n" ++
     "    movl $0x80000000, %eax\n" ++    -- INT_MIN / -1 = INT_MIN
     "    jmp 3f\n" ++
     "2:\n" ++
     "    cltd\n" ++
     "    idivl (%esp)\n" ++
     "3:\n" ++
     "    addl $4, %esp\n" ++
     "    movl %eax, " ++ reg-text dst ++ "\n"
instr-text (Xrem-rrr dst a b) =
     "    pushl " ++ reg-text b ++ "\n" ++
     "    movl " ++ reg-text a ++ ", %eax\n" ++
     "    cmpl $0, (%esp)\n" ++
     "    jne 1f\n" ++
     "    jmp 3f\n" ++                    -- a % 0 = a  (a already in %eax)
     "1:\n" ++
     "    cmpl $-1, (%esp)\n" ++
     "    jne 2f\n" ++
     "    cmpl $0x80000000, %eax\n" ++
     "    jne 2f\n" ++
     "    xorl %eax, %eax\n" ++           -- INT_MIN % -1 = 0
     "    jmp 3f\n" ++
     "2:\n" ++
     "    cltd\n" ++
     "    idivl (%esp)\n" ++
     "    movl %edx, %eax\n" ++           -- remainder is in %edx
     "3:\n" ++
     "    addl $4, %esp\n" ++
     "    movl %eax, " ++ reg-text dst ++ "\n"
-- Guard-ELIDED div/rem (divisor a compile-time-safe literal, ≠ 0, ≠ −1 — see
-- `compile-go`'s `safe-divisor?`). BARE cltd/idivl, no #DE guard. The divisor
-- is still stashed on the stack so cltd/idivl may freely clobber %edx (an arith
-- register), and both operands are read before any clobber.
instr-text (Xdiv-safe-rrr dst a b) =
     "    pushl " ++ reg-text b ++ "\n" ++
     "    movl " ++ reg-text a ++ ", %eax\n" ++
     "    cltd\n" ++
     "    idivl (%esp)\n" ++
     "    addl $4, %esp\n" ++
     "    movl %eax, " ++ reg-text dst ++ "\n"
instr-text (Xrem-safe-rrr dst a b) =
     "    pushl " ++ reg-text b ++ "\n" ++
     "    movl " ++ reg-text a ++ ", %eax\n" ++
     "    cltd\n" ++
     "    idivl (%esp)\n" ++
     "    movl %edx, %eax\n" ++           -- remainder is in %edx
     "    addl $4, %esp\n" ++
     "    movl %eax, " ++ reg-text dst ++ "\n"
-- Strength-reduced multiply by a power-of-two literal: left shift by `imm`
-- (32-bit widths; `imm ≤ 30 < 32`, so the shift count is in range).
instr-text (Xshl-rri dst src imm) =
     "    movl " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n" ++
     "    sall $" ++ showℕ imm ++ ", " ++ reg-text dst ++ "\n"
-- Strength-reduced signed divide by `2^imm` (truncate toward zero) — the
-- branchless sign-bias idiom realising `sdiv2ᵏ` at 32-bit width. `%eax` is
-- the path-walk scratch (never an arith register). bias = (src<0 ? 2^imm−1 :
-- 0), then arithmetic-shift-right (src + bias) by imm. `src` read twice
-- before `dst` is written, so correct even when `dst ≡ src`.
instr-text (Xsdiv-pow2-rri dst src imm) =
     "    movl " ++ reg-text src ++ ", %eax\n" ++
     "    sarl $31, %eax\n" ++                                  -- eax = src<0 ? -1 : 0
     "    shrl $" ++ showℕ (32 ∸ imm) ++ ", %eax\n" ++          -- eax = src<0 ? 2^imm−1 : 0
     "    addl " ++ reg-text src ++ ", %eax\n" ++               -- eax = src + bias
     "    sarl $" ++ showℕ imm ++ ", %eax\n" ++                 -- eax = quotient
     "    movl %eax, " ++ reg-text dst ++ "\n"
instr-text (Xneg-r dst)       = "    negl " ++ reg-text dst ++ "\n"

------------------------------------------------------------------------
-- PLAN 0.75 F4: the float instructions, at BINARY32.
--
-- The format is the target's, and here it is the narrow one — which is the
-- whole point of D113's parameterisation: the same `Decimal` payload rounds
-- to four bytes here and eight on x86-64, from one `round`.
--
-- D055's NaN canonicalisation, emitted — the binary32 twin of x86-64's. Same
-- construction, one format narrower:
--
--     pcmpeqd %xmm1, %xmm1   -- all ones
--     psrld   $23,   %xmm1   -- 0x000001FF   (9 ones)
--     pslld   $22,   %xmm1   -- bits 22..30 = 0x7FC00000
--
-- which is `nan binary32` — `(2^8 − 1) · 2^23 + 2^22`. Not applied to `fneg`,
-- which is a sign-bit flip and exact on every pattern including NaN.
------------------------------------------------------------------------
instr-text (Xfadd-rr dst src) =
  "    movd " ++ reg-text dst ++ ", %xmm0\n" ++
  "    movd " ++ reg-text src ++ ", %xmm1\n" ++
  "    addss %xmm1, %xmm0\n" ++
  canon-nan-32 (reg-text dst)
instr-text (Xfsub-rr dst src) =
  "    movd " ++ reg-text dst ++ ", %xmm0\n" ++
  "    movd " ++ reg-text src ++ ", %xmm1\n" ++
  "    subss %xmm1, %xmm0\n" ++
  canon-nan-32 (reg-text dst)
instr-text (Xfsubr-rr dst src) =
  "    movd " ++ reg-text src ++ ", %xmm0\n" ++
  "    movd " ++ reg-text dst ++ ", %xmm1\n" ++
  "    subss %xmm1, %xmm0\n" ++
  canon-nan-32 (reg-text dst)
instr-text (Xfmul-rr dst src) =
  "    movd " ++ reg-text dst ++ ", %xmm0\n" ++
  "    movd " ++ reg-text src ++ ", %xmm1\n" ++
  "    mulss %xmm1, %xmm0\n" ++
  canon-nan-32 (reg-text dst)
-- Three-address, so both sources are read into the FP scratch pair BEFORE
-- the destination is written — which is what lets `dst` alias `b`.
instr-text (Xfdiv-rrr dst a b) =
  "    movd " ++ reg-text a ++ ", %xmm0\n" ++
  "    movd " ++ reg-text b ++ ", %xmm1\n" ++
  "    divss %xmm1, %xmm0\n" ++
  canon-nan-32 (reg-text dst)
instr-text (Xfcmp-rrr o dst a b) = fcmp-text-32 o (reg-text dst) (reg-text a) (reg-text b)
instr-text (Xfneg-r dst) =
  "    xorl $-2147483648, " ++ reg-text dst ++ "\n"
instr-text (Xi2f-r dst src) =
  "    cvtsi2ssl " ++ reg-text src ++ ", %xmm0\n" ++
  "    movd %xmm0, " ++ reg-text dst ++ "\n"
instr-text (Xmov-fimm dst dc) =
  "    movl $" ++ showℕ (round binary32 dc) ++ ", " ++ reg-text dst ++ "\n"
instr-text (Xmov-out src)     = "    movl " ++ reg-text src ++ ", %eax\n"

program-text : XProgram → String
program-text []       = ""
program-text (i ∷ is) = instr-text i ++ program-text is

------------------------------------------------------------------------
-- Block subroutine emission
------------------------------------------------------------------------

-- | A complete arith-block subroutine. Saves/restores the two borrowed
-- global registers (%ebx = closure, %esi = heap) around the body, and
-- reserves `4 * required-scratch` bytes of scratch below them.
--
--   <sym>:
--       pushl %ebx ; pushl %esi        ; save borrowed abstract regs
--       subl $N, %esp                  ; reserve scratch
--       <emitted instructions>
--       addl $N, %esp
--       popl %esi ; popl %ebx
--       ret
-- Plan 0.107: THE BLOCK'S PAYLOAD — read by both the printer (`emit-payload`)
-- and the decoded file's block table (`Target.X86-32.File`). DESTRUCTURED, not
-- `with block-kind blk`: with-abstraction on one projection of a record does not
-- refine another projection's TYPE.
block-payload : ArithBlock → XProgram × ℕ
block-payload (mk-block sh NInt body) =
  let nbody = normalize body   -- div-guard elision + degenerate folds
  in emit-program (compile-abs nbody) , required-scratch nbody
block-payload (mk-block sh NFloat body) =
  -- no `normalize`: the div-guard / degenerate-divisor pre-pass is Int-only.
  emit-program (compile-abs body) , required-scratch body

emit-payload : (sym : String) → XProgram × ℕ → String
emit-payload sym (instr , n) =
  let pad = showℕ (4 * n)
  in sym ++ ":\n" ++
     -- Save ALL four borrowed abstract-reg registers: %ebx (closure) and
     -- %esi (heap) are global; %edx (Scratch) and %edi (Count) are the
     -- CCC reg-op registers, live across a cata loop whose algebra calls
     -- this block. Clobbering %edx would corrupt the loop counter.
     "    pushl %ebx\n" ++
     "    pushl %esi\n" ++
     "    pushl %edx\n" ++
     "    pushl %edi\n" ++
     "    subl $" ++ pad ++ ", %esp\n" ++
     program-text instr ++
     "    addl $" ++ pad ++ ", %esp\n" ++
     "    popl %edi\n" ++
     "    popl %edx\n" ++
     "    popl %esi\n" ++
     "    popl %ebx\n" ++
     "    ret\n\n"

emit-arith-block : (sym : String) → ArithBlock → String
emit-arith-block sym blk = emit-payload sym (block-payload blk)

------------------------------------------------------------------------
-- Block-list emission
------------------------------------------------------------------------

arith-block-symbol : ArithBlock → String
arith-block-symbol blk = once-symbol-own (block-name (block-body blk))

emit-arith-blocks : List ArithBlock → String
emit-arith-blocks []       = ""
emit-arith-blocks (b ∷ bs) =
  ".globl " ++ arith-block-symbol b ++ "\n" ++
  emit-arith-block (arith-block-symbol b) b ++
  emit-arith-blocks bs
