-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.ArithFrame  (plan 0.123 α′ (f2))
--
-- WHAT AN ARITH BLOCK'S SUBROUTINE LEAVES ALONE, on riscv64 (D394's dispatch):
-- every register but its result's, `ra` (the call links it; no role) and the
-- arith working set — so the stack pointer (restored), the input pointer `t0`
-- (no arith instruction writes it), the closure and frontier registers
-- (`AgreeCCC`) — and all of memory outside its frame `[sp − 8n, sp)`, each
-- spill slot below `n` (`SpillBound`). The return address is in `ra`, not
-- memory.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.RiscV64.ArithFrame where

open import Data.Empty using (⊥-elim)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (map⁺)
open import Data.Nat.Base using (ℕ; _+_; _*_; _∸_; _≤_; _<_)
open import Data.Nat.Properties
  using (≤-trans; <-≤-trans; <-irrefl; m≤m+n; +-monoʳ-<; *-monoʳ-<; ∸-monoʳ-≤
        ; m∸n+n≡m)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_]′)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)

open import Once.Arith.Backend.XInstr.Syntax as XI using (XInstr; XR0; XR1; XScratch)
open import Once.Target.GpOrder using (Kept; kept-by)
open import Once.Target.RiscV64.PhysReg using (gp-order; Reg; zero; ra; sp; fp; a0; a1; a2; a3; a4; a5; a6; a7; s1; s2; s3; s4; t0; t1; t2; t3; t4)
open import Once.CCC.Target.RiscV64.Semantics using (State; readReg; writeReg; readMem; Word)
open State
open import Once.Arith.Backend.RiscV64.Emit using (arith-reg)
open import Once.Arith.Backend.RiscV64.Confine using (writes)
open import Once.Arith.Backend.RiscV64.Preserve using (AgreeCCC; AgreeCCC-trans; module PreserveCore)
open PreserveCore using (write-regs; step-of; step-of-preserves)
open Once.Arith.Backend.RiscV64.Preserve.AgreeCCC
open import Once.Arith.Backend.RiscV64.MemPreserve using (readMem-writeMem-other)
import Once.Arith.Backend.RiscV64.ExecArith as EA
open import Once.Arith.Backend.RiscV64.Dispatch using (dispatch-arith; call-frame)
open import Once.Arith.Backend.XInstr.SpillBound using (SpillOK; SpillsWF)
open import Once.Adequacy.ArchCorrectness.RiscV64.RegFacts using (regIx; fromIx; ix-from; facts; module RF)
open RF.RegFacts facts using (write-miss)
open import Once.Target.RegIndex regIx fromIx ix-from using (∈-by; ∉-by)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)

------------------------------------------------------------------------
-- The working set (the two arith registers, and the `a0` a walk, a power-of-two
-- division, a float compare or the output uses): every instruction writes only
-- these, so every register outside it is kept — `t0` (decided, D793).
------------------------------------------------------------------------

work : List Reg
work = a3 ∷ a4 ∷ a0 ∷ []

private
  ar-in : ∀ x → arith-reg x ∈ work
  ar-in XR0 = ∈-by tt
  ar-in XR1 = ∈-by tt

  writes-in : ∀ i → All (_∈ work) (writes i)
  writes-in (XI.Xmov-imm d _)         = ar-in d ∷ []
  writes-in (XI.Xmov-rr d _)          = ar-in d ∷ []
  writes-in (XI.Xmov-r-m _ _)         = []
  writes-in (XI.Xmov-m-r d _)         = ar-in d ∷ []
  writes-in (XI.Xmov-arg d _ _)       = ar-in d ∷ ∈-by tt ∷ []
  writes-in (XI.Xadd-rr d _)          = ar-in d ∷ []
  writes-in (XI.Xsub-rr d _)          = ar-in d ∷ []
  writes-in (XI.Ximul-rr d _)         = ar-in d ∷ []
  writes-in (XI.Xneg-r d)             = ar-in d ∷ []
  writes-in (XI.Xdiv-rrr d _ _)       = ar-in d ∷ []
  writes-in (XI.Xrem-rrr d _ _)       = ar-in d ∷ []
  writes-in (XI.Xdiv-safe-rrr d _ _)  = ar-in d ∷ []
  writes-in (XI.Xrem-safe-rrr d _ _)  = ar-in d ∷ []
  writes-in (XI.Xcmp-rrr _ d _ _)     = ar-in d ∷ []
  writes-in (XI.Xshl-rri d _ _)       = ar-in d ∷ []
  writes-in (XI.Xsdiv-pow2-rri d _ _) = ar-in d ∷ ∈-by tt ∷ []
  writes-in (XI.Xfadd-rr d _)         = ar-in d ∷ []
  writes-in (XI.Xfsub-rr d _)         = ar-in d ∷ []
  writes-in (XI.Xfmul-rr d _)         = ar-in d ∷ []
  writes-in (XI.Xfdiv-rrr d _ _)      = ar-in d ∷ []
  writes-in (XI.Xfcmp-rrr _ d _ _)    = ar-in d ∷ ∈-by tt ∷ []
  writes-in (XI.Xfsubr-rr d _)        = ar-in d ∷ []
  writes-in (XI.Xfneg-r d)            = ar-in d ∷ []
  writes-in (XI.Xi2f-r d _)           = ar-in d ∷ []
  writes-in (XI.Xmov-fimm d _)        = ar-in d ∷ []
  writes-in (XI.Xmov-farg d _ _)      = ar-in d ∷ []
  writes-in (XI.Xmov-out _)           = ∈-by tt ∷ []

  regs-keep : ∀ {r} → ¬ (r ∈ work) → ∀ (ps : List (Reg × Word)) rf → All (λ p → proj₁ p ∈ work) ps
            → readReg (write-regs ps rf) r ≡ readReg rf r
  regs-keep nr []             rf _        = refl
  regs-keep nr ((w , v) ∷ ps) rf (m ∷ ms) =
    trans (regs-keep nr ps (writeReg rf w v) ms) (write-miss rf w _ v (λ e → nr (subst (_∈ work) (sym e) m)))

step-keep : ∀ {r} → ¬ (r ∈ work) → ∀ i (f : Reg → Word) rf → readReg (step-of i f rf) r ≡ readReg rf r
step-keep nr i f rf = regs-keep nr (map (λ r → r , f r) (writes i)) rf (map⁺ (writes-in i))

------------------------------------------------------------------------
-- A spill, or memory untouched.
------------------------------------------------------------------------

data SpillView : XInstr → Set where
  sv-spill : ∀ sc src → SpillView (XI.Xmov-r-m sc src)
  sv-other : ∀ {i} → (∀ val N s → memory (EA.exec1 val N i s) ≡ memory s) → SpillView i

spill? : ∀ i → SpillView i
spill? (XI.Xmov-r-m sc src)      = sv-spill sc src
spill? (XI.Xmov-imm _ _)         = sv-other (λ _ _ _ → refl)
spill? (XI.Xmov-rr _ _)          = sv-other (λ _ _ _ → refl)
spill? (XI.Xmov-m-r _ _)         = sv-other (λ _ _ _ → refl)
spill? (XI.Xmov-arg _ _ _)       = sv-other (λ _ _ _ → refl)
spill? (XI.Xadd-rr _ _)          = sv-other (λ _ _ _ → refl)
spill? (XI.Xsub-rr _ _)          = sv-other (λ _ _ _ → refl)
spill? (XI.Ximul-rr _ _)         = sv-other (λ _ _ _ → refl)
spill? (XI.Xneg-r _)             = sv-other (λ _ _ _ → refl)
spill? (XI.Xdiv-rrr _ _ _)       = sv-other (λ _ _ _ → refl)
spill? (XI.Xrem-rrr _ _ _)       = sv-other (λ _ _ _ → refl)
spill? (XI.Xdiv-safe-rrr _ _ _)  = sv-other (λ _ _ _ → refl)
spill? (XI.Xrem-safe-rrr _ _ _)  = sv-other (λ _ _ _ → refl)
spill? (XI.Xcmp-rrr _ _ _ _)     = sv-other (λ _ _ _ → refl)
spill? (XI.Xshl-rri _ _ _)       = sv-other (λ _ _ _ → refl)
spill? (XI.Xsdiv-pow2-rri _ _ _) = sv-other (λ _ _ _ → refl)
spill? (XI.Xfadd-rr _ _)         = sv-other (λ _ _ _ → refl)
spill? (XI.Xfsub-rr _ _)         = sv-other (λ _ _ _ → refl)
spill? (XI.Xfmul-rr _ _)         = sv-other (λ _ _ _ → refl)
spill? (XI.Xfdiv-rrr _ _ _)      = sv-other (λ _ _ _ → refl)
spill? (XI.Xfcmp-rrr _ _ _ _)    = sv-other (λ _ _ _ → refl)
spill? (XI.Xfsubr-rr _ _)        = sv-other (λ _ _ _ → refl)
spill? (XI.Xfneg-r _)            = sv-other (λ _ _ _ → refl)
spill? (XI.Xi2f-r _ _)           = sv-other (λ _ _ _ → refl)
spill? (XI.Xmov-fimm _ _)        = sv-other (λ _ _ _ → refl)
spill? (XI.Xmov-farg _ _ _)      = sv-other (λ _ _ _ → refl)
spill? (XI.Xmov-out _)           = sv-other (λ _ _ _ → refl)

------------------------------------------------------------------------
-- THE BLOCK: registers, halt flag, and memory outside `[sp, sp + 8n)`.
------------------------------------------------------------------------

module _ (val : XInstr → State → Reg → Word) (N : ℕ) where

  block-ccc : ∀ blk s → AgreeCCC (regs s) (regs (EA.ExecArithCore.exec-arith-block val N blk s))
  block-ccc []       s = Once.Arith.Backend.RiscV64.Preserve.agree-refl-ccc (regs s)
  block-ccc (i ∷ is) s = AgreeCCC-trans (step-of-preserves i (val i s) (regs s)) (block-ccc is (EA.exec1 val N i s))

  block-keep : ∀ {r} → ¬ (r ∈ work) → ∀ blk s → readReg (regs (EA.ExecArithCore.exec-arith-block val N blk s)) r ≡ readReg (regs s) r
  block-keep nr []       s = refl
  block-keep nr (i ∷ is) s = trans (block-keep nr is (EA.exec1 val N i s)) (step-keep nr i (val i s) (regs s))

  block-halt : ∀ blk s → halted (EA.ExecArithCore.exec-arith-block val N blk s) ≡ halted s
  block-halt []       s = refl
  block-halt (i ∷ is) s = block-halt is (EA.exec1 val N i s)

  -- the frame is `[sp, sp + 8n)`; everything else stays
  block-mem : ∀ (n : ℕ) blk s → SpillsWF n blk → ∀ a
            → (a < readReg (regs s) sp) ⊎ (readReg (regs s) sp + 8 * n ≤ a)
            → readMem (memory (EA.ExecArithCore.exec-arith-block val N blk s)) a ≡ readMem (memory s) a
  block-mem n []       s _          a out = refl
  block-mem n (i ∷ is) s (ok , oks) a out =
    trans (block-mem n is (EA.exec1 val N i s) oks a
             (subst (λ r → (a < r) ⊎ (r + 8 * n ≤ a)) (a-sp (step-of-preserves i (val i s) (regs s))) out))
          (one (spill? i) ok)
    where
      bp = readReg (regs s) sp
      one : SpillView i → SpillOK n i → readMem (memory (EA.exec1 val N i s)) a ≡ readMem (memory s) a
      one (sv-other k)       _  = cong (λ m → readMem m a) (k val N s)
      one (sv-spill sc src)  lt = readMem-writeMem-other (memory s) (bp + 8 * XScratch.slot sc) _ a ne
        where
          ne : a ≢ bp + 8 * XScratch.slot sc
          ne eq = [ (λ a<sp → <-irrefl refl (<-≤-trans a<sp (subst (bp ≤_) (sym eq) (m≤m+n bp _))))
                  , (λ hi → <-irrefl refl (<-≤-trans (subst (_< bp + 8 * n) (sym eq) (+-monoʳ-< bp (*-monoʳ-< 8 lt))) hi)) ]′ out

------------------------------------------------------------------------
-- THE SUBROUTINE (D394): `call` links `ra`, the block runs in the frame
-- below the caller's `sp`, and the caller's `sp` comes back.
------------------------------------------------------------------------

module _ (val : XInstr → State → Reg → Word) where

  module Sub (n : ℕ) (blk : List XInstr) (s : State) (W : ℕ)
             (ok : SpillsWF n blk) (fits : 8 * n ≤ W) (rm : W ≤ readReg (regs s) sp) where

    private
      s₁ = call-frame val n s
    rsp′ = readReg (regs s) sp
    s′ = dispatch-arith val blk n s

    sub-sp : readReg (regs s′) sp ≡ rsp′
    sub-sp = refl

    sub-t0 : readReg (regs s′) t0 ≡ readReg (regs s) t0
    sub-t0 = block-keep val (8 * n) {t0} (∉-by tt) blk s₁

    sub-s1 : readReg (regs s′) s1 ≡ readReg (regs s) s1
    sub-s1 = sym (a-s1 (block-ccc val (8 * n) blk s₁))

    sub-s2 : readReg (regs s′) s2 ≡ readReg (regs s) s2
    sub-s2 = sym (a-s2 (block-ccc val (8 * n) blk s₁))

    -- D637: the allocatable registers
    sub-s3 : readReg (regs s′) s3 ≡ readReg (regs s) s3
    sub-s3 = sym (a-s3 (block-ccc val (8 * n) blk s₁))

    sub-s4 : readReg (regs s′) s4 ≡ readReg (regs s) s4
    sub-s4 = sym (a-s4 (block-ccc val (8 * n) blk s₁))

    -- plan 0.166 step 5 (D791): `fp` (s0) is the last allocatable register, callee-saved, kept by the block
    sub-fp : readReg (regs s′) fp ≡ readReg (regs s) fp
    sub-fp = sym (a-fp (block-ccc val (8 * n) blk s₁))

    -- the kept allocatable registers, in `PhysReg.gp-order`'s order (D791)
    sub-kept : Kept (λ r → readReg (regs s′) r ≡ readReg (regs s) r) gp-order
    sub-kept = kept-by sub-s3 (sub-s4 ∷ sub-fp ∷ [])

    sub-halt : halted s′ ≡ halted s
    sub-halt = block-halt val (8 * n) blk s₁

    sub-mem : ∀ a → (a < rsp′ ∸ W) ⊎ (rsp′ ≤ a) → readMem (memory s′) a ≡ readMem (memory s) a
    sub-mem a out = block-mem val (8 * n) n blk s₁ ok a frame
      where
        top : (rsp′ ∸ 8 * n) + 8 * n ≡ rsp′
        top = m∸n+n≡m (≤-trans fits rm)
        frame : (a < rsp′ ∸ 8 * n) ⊎ ((rsp′ ∸ 8 * n) + 8 * n ≤ a)
        frame = [ (λ lo → inj₁ (<-≤-trans lo (∸-monoʳ-≤ rsp′ fits)))
                , (λ hi → inj₂ (subst (_≤ a) (sym top) hi)) ]′ out
