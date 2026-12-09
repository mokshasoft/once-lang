-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.X86-64.Emit
--
-- Plan 0.20 Phase G — translate the arith subsystem's `XInstr`
-- subset to AT&T-syntax x86-64 assembly text, and assemble a full
-- block subroutine (prologue + body + epilogue) ready to concatenate
-- after the main program text.
--
-- Calling convention (SysV / matching the rest of Once's codegen):
--   - `%rdi` holds the *block input value pointer*. For a primitive
--     `Int` input the value lives at `0(%rdi)`; for a nested pair the
--     `Fst`/`Snd` walk maps to byte offsets `0` and `+8`.
--   - The block's `Int` result is returned in `%rax` per the SysV
--     return-value convention. The wrapping `SigOp arith.block.*`
--     call site treats the result the same way `compile-const`
--     emits its integer literals.
--   - The abstract reg file `XR0..XR3` maps to `%r8-%r11` — acquired
--     from the single shared `Once.Target.X86-64.PhysReg` declaration
--     via `arith-reg`. These are chosen to be BOTH caller-saved (so the
--     frameless block owes no callee-save across the `call`) AND in the
--     set CCC never emits. The latter makes non-clobbering DEFINITIONAL:
--     `arith-disjoint : owner (arith-reg x) ≡ arith` is a `refl` (Plan
--     0.55), replacing the old — and, for `r12`/`r15`, false — comment
--     that claimed `r12-r15` were CCC scratch (they are CCC's closure and
--     heap-top pointers).
--   - Scratch stack slots are addressed via `[%rsp - 8*(slot+1)]`
--     after the prologue subtracts `8 * required-scratch` from
--     `%rsp`. The reservation matches `Once.Arith.Backend.XInstr.Syntax`'s
--     comment.
------------------------------------------------------------------------

module Once.Arith.Backend.X86-64.Emit where

open import Data.Integer.Show using () renaming (show to showℤ)
open import Data.Nat.Base using (ℕ; _*_; _∸_)
open import Data.Nat.Show using () renaming (show to showℕ)
open import Once.Float.Word using (round)
open import Once.Spec.Float.Dyadic using (binary64)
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
open import Once.Target.X86-64.PhysReg using (Reg; r8; r9; showReg; owner)
open import Once.Target.RegConvention using (arith)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

------------------------------------------------------------------------
-- Register / scratch text
--
-- The arith block acquires its 4 working registers from the SINGLE shared
-- `Once.Target.X86-64.PhysReg` declaration (Plan 0.55), choosing registers
-- CCC never emits — so `arith-disjoint` below is a `refl`, and the
-- "does-not-clobber-CCC" property is definitional rather than assumed.
------------------------------------------------------------------------

arith-reg : XReg → Reg
arith-reg XR0 = r8
arith-reg XR1 = r9

-- Every arith working register is `arith`-owned, hence never a CCC-live
-- register (`owner`'s `ccc`/`io` classes are distinct constructors).
arith-disjoint : ∀ x → owner (arith-reg x) ≡ arith
arith-disjoint XR0 = refl
arith-disjoint XR1 = refl

reg-text : XReg → String
reg-text x = showReg (arith-reg x)

-- | A scratch slot lives at `8*slot(%rsp)` — ADDITIVE from the reserved frame
-- base, exactly like riscv64/x86-32's `8*slot(sp)`. The prologue reserves
-- `8 * required-scratch` bytes (`sub $N, %rsp`); addressing UP from the lowered
-- %rsp keeps every slot inside the reserved frame [%rsp, %rsp+N).
scratch-text : XScratch → String
scratch-text record { slot = s } =
  showℕ (8 * s) ++ "(%rsp)"

------------------------------------------------------------------------
-- Per-instruction text
------------------------------------------------------------------------

-- | The fixup, appended to every op that can produce a NaN. Numeric local
-- labels, as the integer divide already uses.
canon-nan-64 : String → String
canon-nan-64 dst =
  "    ucomisd %xmm0, %xmm0\n" ++
  "    jnp 1f\n" ++
  "    pcmpeqd %xmm1, %xmm1\n" ++
  "    psrlq $52, %xmm1\n" ++
  "    psllq $51, %xmm1\n" ++
  "    movapd %xmm1, %xmm0\n" ++
  "1:\n" ++
  "    movq %xmm0, " ++ dst ++ "\n"

-- D391: a leaf of the flat input (D381) is ONE word at its offset `k` from the
-- input pointer `%rdi`; a whole-input scalar (`[]`) is `%rdi` itself. (A float
-- leaf is loaded exactly as an integer one is.)
------------------------------------------------------------------------
-- plan 0.150: the FLOAT COMPARISONS (`Xfcmp-rrr`), at binary64.
--
-- Both operands are copied out (to `%xmm0`/`%xmm1`, or to the keys in
-- `%rax`/`%rdx`) BEFORE `dst` is written, so `dst` may alias either. Scratch:
-- `%rax`, `%rdx`, `%xmm0`, `%xmm1` — the `Xdiv-rrr` footprint (`Confine`).
--
-- The IEEE row (`==. !=. <. <=. >. >=.`) is `ucomisd`: unordered sets ZF, PF
-- and CF, so `seta`/`setae` (CF = 0) are false on NaN; `==.` additionally
-- needs "not unordered" (`setnp`) and `!=.` is "≠ or unordered" (`setp`).
-- (AT&T `ucomisd %xmm1, %xmm0` sets the flags of `xmm0 − xmm1`.)
--
-- The order row (`< <= > >=`, totalOrder on level-2 values: −∞ < … < −0 <
-- +0 < … < +∞ < NaN) maps each operand to an UNSIGNED-sortable key: a NaN
-- becomes THE canonical NaN `0x7ff8000000000000` (so every NaN is one value,
-- above +∞), then a non-negative pattern gets its sign bit set and a negative
-- one is complemented. The identity row (`== !=`, NaN == NaN, −0 ≠ +0) is the
-- word equality of the NaN-canonicalised patterns.
------------------------------------------------------------------------

-- | `movq src, %xmm` then the NaN-canonical pattern into `gpr`, with the
-- numeric local labels `l1`/`l2`.
fcanon-64 : String → String → String → String → String → String
fcanon-64 src xmm gpr l1 l2 =
  "    movq " ++ src ++ ", " ++ xmm ++ "\n" ++
  "    ucomisd " ++ xmm ++ ", " ++ xmm ++ "\n" ++
  "    jnp " ++ l1 ++ "f\n" ++
  "    movabsq $0x7ff8000000000000, " ++ gpr ++ "\n" ++
  "    jmp " ++ l2 ++ "f\n" ++
  l1 ++ ":\n" ++
  "    movq " ++ xmm ++ ", " ++ gpr ++ "\n" ++
  l2 ++ ":\n"

-- | The unsigned-sortable totalOrder key of the pattern in `gpr`, in place.
fkey-64 : String → String → String → String
fkey-64 gpr l3 l4 =
  "    testq " ++ gpr ++ ", " ++ gpr ++ "\n" ++
  "    js " ++ l3 ++ "f\n" ++
  "    btcq $63, " ++ gpr ++ "\n" ++
  "    jmp " ++ l4 ++ "f\n" ++
  l3 ++ ":\n" ++
  "    notq " ++ gpr ++ "\n" ++
  l4 ++ ":\n"

-- | The 0/1 result in `%al`, zero-extended into `dst`.
fset-64 : String → String
fset-64 dst =
  "    movzbq %al, %rax\n" ++
  "    movq %rax, " ++ dst ++ "\n"

-- | The IEEE row: both operands to `%xmm0`/`%xmm1`, then `ucomisd`.
fieee-64 : String → String → String
fieee-64 a b =
  "    movq " ++ a ++ ", %xmm0\n" ++
  "    movq " ++ b ++ ", %xmm1\n"

-- | The order row: keys of `a` in `%rax`, of `b` in `%rdx`, then `cmpq`.
forder-64 : String → String → String
forder-64 a b =
  fcanon-64 a "%xmm0" "%rax" "1" "2" ++ fkey-64 "%rax" "3" "4" ++
  fcanon-64 b "%xmm1" "%rdx" "5" "6" ++ fkey-64 "%rdx" "7" "8" ++
  "    cmpq %rdx, %rax\n"

-- | The identity row: canonical patterns of `a` in `%rax`, of `b` in `%rdx`.
fident-64 : String → String → String
fident-64 a b =
  fcanon-64 a "%xmm0" "%rax" "1" "2" ++
  fcanon-64 b "%xmm1" "%rdx" "3" "4" ++
  "    cmpq %rdx, %rax\n"

fcmp-text-64 : FCmpOp → (dst a b : String) → String
fcmp-text-64 (fcmp float-rounded ‵<ᵈ) d a b =
  fieee-64 a b ++ "    ucomisd %xmm0, %xmm1\n    seta %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-rounded ‵<=ᵈ) d a b =
  fieee-64 a b ++ "    ucomisd %xmm0, %xmm1\n    setae %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-rounded ‵>ᵈ) d a b =
  fieee-64 a b ++ "    ucomisd %xmm1, %xmm0\n    seta %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-rounded ‵>=ᵈ) d a b =
  fieee-64 a b ++ "    ucomisd %xmm1, %xmm0\n    setae %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-rounded ‵==ᵈ) d a b =
  fieee-64 a b ++
  "    ucomisd %xmm1, %xmm0\n    sete %al\n    setnp %dl\n    andb %dl, %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-rounded ‵!=ᵈ) d a b =
  fieee-64 a b ++
  "    ucomisd %xmm1, %xmm0\n    setne %al\n    setp %dl\n    orb %dl, %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-order ‵<)  d a b = forder-64 a b ++ "    setb %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-order ‵<=) d a b = forder-64 a b ++ "    setbe %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-order ‵>)  d a b = forder-64 a b ++ "    seta %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-order ‵>=) d a b = forder-64 a b ++ "    setae %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-equality ‵==) d a b = fident-64 a b ++ "    sete %al\n" ++ fset-64 d
fcmp-text-64 (fcmp float-equality ‵!=) d a b = fident-64 a b ++ "    setne %al\n" ++ fset-64 d

arg-load-text : XReg → InputPath → ℕ → String
arg-load-text dst [] _      = "    movq %rdi, " ++ reg-text dst ++ "\n"
arg-load-text dst (_ ∷ _) k = "    movq " ++ showℕ (8 * k) ++ "(%rdi), " ++ reg-text dst ++ "\n"

instr-text : XInstr → String
instr-text (Xmov-imm dst z)   = "    movq $" ++ showℤ z ++ ", " ++ reg-text dst ++ "\n"
instr-text (Xmov-rr dst src)  = "    movq " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n"
instr-text (Xmov-r-m s src)   = "    movq " ++ reg-text src ++ ", " ++ scratch-text s ++ "\n"
instr-text (Xmov-m-r dst s)   = "    movq " ++ scratch-text s ++ ", " ++ reg-text dst ++ "\n"
-- A float input leaf is an 8-byte load, exactly as an integer one is — the
-- kinds differ in the OPERATIONS, not in how a leaf is fetched.
instr-text (Xmov-farg dst path k) = arg-load-text dst path k
instr-text (Xmov-arg dst path k)  = arg-load-text dst path k
instr-text (Xadd-rr dst src)  = "    addq " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n"
instr-text (Xsub-rr dst src)  = "    subq " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n"
instr-text (Ximul-rr dst src) = "    imulq " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n"
-- D055 total signed division. x86 `idiv` traps (#DE) on divisor 0 AND on
-- INT_MIN/-1, so we guard both cases before ever executing `idivq`.
-- Result computed in %rax; %rdx is caller-saved scratch (never an arith
-- register). GNU-as numeric local labels (`1f`/`2f`/`3f`) are per-emission
-- reusable, so multiple div/rem sequences never collide.
-- plan 0.108: a SIGNED comparison into a 0/1 word. `cmpq b, a` sets the flags
-- of `a − b`; `set<cc>` reads them; `%rax` is the arith scratch (as for
-- division). Both operands are read before anything is written.
instr-text (Xcmp-rrr o dst a b) =
     "    cmpq " ++ reg-text b ++ ", " ++ reg-text a ++ "\n" ++
     "    " ++ setcc o ++ " %al\n" ++
     "    movzbq %al, %rax\n" ++
     "    movq %rax, " ++ reg-text dst ++ "\n"
  where setcc : CmpOp → String
        setcc c-lt = "setl"
        setcc c-le = "setle"
        setcc c-gt = "setg"
        setcc c-ge = "setge"
        setcc c-eq = "sete"
        setcc c-ne = "setne"
instr-text (Xdiv-rrr dst a b) =
     "    movq " ++ reg-text a ++ ", %rax\n" ++
     "    testq " ++ reg-text b ++ ", " ++ reg-text b ++ "\n" ++
     "    jne 1f\n" ++
     "    movq $-1, %rax\n" ++            -- a / 0 = -1
     "    jmp 3f\n" ++
     "1:\n" ++
     "    cmpq $-1, " ++ reg-text b ++ "\n" ++
     "    jne 2f\n" ++
     "    movabsq $0x8000000000000000, %rdx\n" ++
     "    cmpq %rdx, %rax\n" ++
     "    jne 2f\n" ++
     "    movq %rdx, %rax\n" ++           -- INT_MIN / -1 = INT_MIN
     "    jmp 3f\n" ++
     "2:\n" ++
     "    cqto\n" ++
     "    idivq " ++ reg-text b ++ "\n" ++
     "3:\n" ++
     "    movq %rax, " ++ reg-text dst ++ "\n"
instr-text (Xrem-rrr dst a b) =
     "    movq " ++ reg-text a ++ ", %rax\n" ++
     "    testq " ++ reg-text b ++ ", " ++ reg-text b ++ "\n" ++
     "    jne 1f\n" ++
     "    jmp 3f\n" ++                    -- a % 0 = a  (a already in %rax)
     "1:\n" ++
     "    cmpq $-1, " ++ reg-text b ++ "\n" ++
     "    jne 2f\n" ++
     "    movabsq $0x8000000000000000, %rdx\n" ++
     "    cmpq %rdx, %rax\n" ++
     "    jne 2f\n" ++
     "    xorl %eax, %eax\n" ++           -- INT_MIN % -1 = 0
     "    jmp 3f\n" ++
     "2:\n" ++
     "    cqto\n" ++
     "    idivq " ++ reg-text b ++ "\n" ++
     "    movq %rdx, %rax\n" ++           -- remainder is in %rdx
     "3:\n" ++
     "    movq %rax, " ++ reg-text dst ++ "\n"
-- Guard-ELIDED div/rem. The divisor is a compile-time-safe literal (nonzero,
-- ≠ −1, verified by `compile-go`'s `safe-divisor?`), so neither #DE case can
-- arise: BARE cqto/idivq, no test/cmp/jmp guard. Same trusted-printer seam as
-- the guarded idivq — safety is guaranteed by construction at the call site.
instr-text (Xdiv-safe-rrr dst a b) =
     "    movq " ++ reg-text a ++ ", %rax\n" ++
     "    cqto\n" ++
     "    idivq " ++ reg-text b ++ "\n" ++
     "    movq %rax, " ++ reg-text dst ++ "\n"
instr-text (Xrem-safe-rrr dst a b) =
     "    movq " ++ reg-text a ++ ", %rax\n" ++
     "    cqto\n" ++
     "    idivq " ++ reg-text b ++ "\n" ++
     "    movq %rdx, " ++ reg-text dst ++ "\n"   -- remainder is in %rdx
-- Strength-reduced multiply by a power-of-two literal: left shift by `imm`.
-- `imm ≤ 30 < 64`, so the shift count is always in range.
instr-text (Xshl-rri dst src imm) =
     "    movq " ++ reg-text src ++ ", " ++ reg-text dst ++ "\n" ++
     "    salq $" ++ showℕ imm ++ ", " ++ reg-text dst ++ "\n"
-- Strength-reduced signed divide by `2^imm` (truncate toward zero) — the
-- branchless GCC sign-bias idiom realising `sdiv2ᵏ`. `%rax` is caller-saved
-- scratch (never an arith register). Computes bias = (src<0 ? 2^imm−1 : 0),
-- then arithmetic-shift-right (src + bias) by imm. `src` is read twice before
-- `dst` is written, so it is correct even when `dst ≡ src`.
instr-text (Xsdiv-pow2-rri dst src imm) =
     "    movq " ++ reg-text src ++ ", %rax\n" ++
     "    sarq $63, %rax\n" ++                                  -- rax = src<0 ? -1 : 0
     "    shrq $" ++ showℕ (64 ∸ imm) ++ ", %rax\n" ++          -- rax = src<0 ? 2^imm−1 : 0
     "    addq " ++ reg-text src ++ ", %rax\n" ++               -- rax = src + bias
     "    sarq $" ++ showℕ imm ++ ", %rax\n" ++                 -- rax = quotient
     "    movq %rax, " ++ reg-text dst ++ "\n"
instr-text (Xneg-r dst)       = "    negq " ++ reg-text dst ++ "\n"

------------------------------------------------------------------------
-- PLAN 0.75 F4: the float instructions.
--
-- FLOAT VALUES LIVE IN GPRs BETWEEN OPERATIONS, and move to `%xmm` only for
-- the operation itself. That is what lets spill/reload/mov stay the integer
-- `movq` they already are — a bit pattern is 8 bytes either way — instead of
-- the abstract register file needing a second half.
--
-- D055's NaN CANONICALISATION, emitted. x86 sets the sign on an invalid result
-- and PROPAGATES an operand's NaN payload; Once promises ONE canonical NaN on
-- every target, and RISC-V produces it natively. So the fixup belongs here, and
-- here only — the cost lands where the hardware forces it and everyone gets the
-- same answer.
--
-- `ucomisd %xmm0, %xmm0` sets PF exactly when the operand is unordered with
-- itself, which is exactly when it is a NaN. The constant is built IN REGISTER
-- rather than loaded:
--
--     pcmpeqd %xmm1, %xmm1   -- all ones
--     psrlq   $52,   %xmm1   -- 0x0000000000000FFF   (12 ones)
--     psllq   $51,   %xmm1   -- bits 51..62 = 0x7FF8000000000000
--
-- which is `nan binary64` — `(2^11 − 1) · 2^52 + 2^51`. Building it avoids a
-- scratch GPR (so no new entry in `Confine.writes`) and avoids a rodata slot
-- (so `instr-text` stays a function of the instruction alone).
--
-- NOT applied to `fneg`: the spec's `fneg` is a sign-bit flip that is exact on
-- every pattern INCLUDING NaN, so canonicalising there would contradict it.
------------------------------------------------------------------------


instr-text (Xfadd-rr dst src) =
  "    movq " ++ reg-text dst ++ ", %xmm0\n" ++
  "    movq " ++ reg-text src ++ ", %xmm1\n" ++
  "    addsd %xmm1, %xmm0\n" ++
  canon-nan-64 (reg-text dst)
instr-text (Xfsub-rr dst src) =
  "    movq " ++ reg-text dst ++ ", %xmm0\n" ++
  "    movq " ++ reg-text src ++ ", %xmm1\n" ++
  "    subsd %xmm1, %xmm0\n" ++
  canon-nan-64 (reg-text dst)
-- REVERSE subtract: `dst := src − dst`. The operand order is the whole
-- difference, and it is why this instruction exists (see `XInstr.Syntax`).
instr-text (Xfsubr-rr dst src) =
  "    movq " ++ reg-text src ++ ", %xmm0\n" ++
  "    movq " ++ reg-text dst ++ ", %xmm1\n" ++
  "    subsd %xmm1, %xmm0\n" ++
  canon-nan-64 (reg-text dst)
instr-text (Xfmul-rr dst src) =
  "    movq " ++ reg-text dst ++ ", %xmm0\n" ++
  "    movq " ++ reg-text src ++ ", %xmm1\n" ++
  "    mulsd %xmm1, %xmm0\n" ++
  canon-nan-64 (reg-text dst)
-- Negation is a SIGN-BIT FLIP done in the GPR — exact on every pattern,
-- including NaN and −0, which `0 − x` would not be.
--
-- `btcq $63` and NOT a `movabsq` mask through `%rax`: the mask version
-- CLOBBERS a second register, and the correspondence models this instruction
-- as a SINGLE write. Complementing the bit in place keeps the model honest
-- rather than needing the `rax` peel that `Xsdiv-pow2-rri` carries.
-- Three-address, so both sources are read into the FP scratch pair BEFORE
-- the destination is written — which is what lets `dst` alias `b`.
instr-text (Xfdiv-rrr dst a b) =
  "    movq " ++ reg-text a ++ ", %xmm0\n" ++
  "    movq " ++ reg-text b ++ ", %xmm1\n" ++
  "    divsd %xmm1, %xmm0\n" ++
  canon-nan-64 (reg-text dst)
instr-text (Xfcmp-rrr o dst a b) = fcmp-text-64 o (reg-text dst) (reg-text a) (reg-text b)
instr-text (Xfneg-r dst) =
  "    btcq $63, " ++ reg-text dst ++ "\n"
instr-text (Xi2f-r dst src) =
  "    cvtsi2sdq " ++ reg-text src ++ ", %xmm0\n" ++
  "    movq %xmm0, " ++ reg-text dst ++ "\n"
-- The literal is materialised as its ROUNDED PATTERN at THIS target's format
-- — the one rounding, at the backend (D117). A narrower target rounds
-- narrower because it passes its own format.
instr-text (Xmov-fimm dst dc) =
  "    movabsq $" ++ showℕ (round binary64 dc) ++ ", " ++ reg-text dst ++ "\n"
instr-text (Xmov-out src)     = "    movq " ++ reg-text src ++ ", %rax\n"

program-text : XProgram → String
program-text []       = ""
program-text (i ∷ is) = instr-text i ++ program-text is

------------------------------------------------------------------------
-- Block subroutine emission
------------------------------------------------------------------------

-- | Emit a complete arith-block subroutine. The symbol must match
-- the one the call site emits (`once_arith.block.<digest>`); the
-- caller passes that pre-mangled symbol in.
--
-- Layout:
--
--   <sym>:
--       subq $N, %rsp        ; reserve scratch (N = 8 * required-scratch)
--       <emitted instructions>
--       addq $N, %rsp
--       ret
--
-- The block is frameless w.r.t. `%rbp` — like the rest of Once's
-- codegen post-Plan 0.2.4.5 D1. `%rsp` is the only stack pointer
-- the block touches; the prologue's `subq` and epilogue's `addq`
-- are perfectly balanced so the call site sees no stack drift.
-- Plan 0.107: THE BLOCK'S PAYLOAD — read by both the printer (`emit-payload`)
-- and the decoded file's block table (`Target.X86-64.File`). DESTRUCTURED, not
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
  let pad = showℕ (8 * n)
  in sym ++ ":\n" ++
     "    subq $" ++ pad ++ ", %rsp\n" ++
     program-text instr ++
     "    addq $" ++ pad ++ ", %rsp\n" ++
     "    ret\n\n"

emit-arith-block : (sym : String) → ArithBlock → String
emit-arith-block sym blk = emit-payload sym (block-payload blk)

------------------------------------------------------------------------
-- Block-list emission
------------------------------------------------------------------------

-- | The canonical assembly symbol for an `ArithBlock`. Mirrors the
-- name `block-info` puts in the `SigOpInfo` (`bare (block-name …)` =
-- `canonical [block-name]`), mangled through `once-symbol-own` =
-- `once-symbol-path ∘ canonical ∘ [_]` to match `compile-sigOp`'s
-- `once-symbol-path` call-site emission (Plan 0.50 — legacy `once-symbol`
-- left the dots un-encoded, mismatching the call).
arith-block-symbol : ArithBlock → String
arith-block-symbol blk = once-symbol-own (block-name (block-body blk))

-- | Emit a list of arith blocks as concatenated assembly text. Each
-- block becomes a `<once_arith.block.<digest>>:` subroutine; dedup
-- by symbol is the caller's responsibility (the rewrite pass may
-- discover the same block at multiple call sites).
emit-arith-blocks : List ArithBlock → String
emit-arith-blocks []       = ""
emit-arith-blocks (b ∷ bs) =
  ".globl " ++ arith-block-symbol b ++ "\n" ++
  emit-arith-block (arith-block-symbol b) b ++
  emit-arith-blocks bs
