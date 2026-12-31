-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition
--
-- THE SECOND INSTANCE OF `FlatCore.{HeadView,FlatComposition}`
-- (plan 0.65, 2026-08-12).
--
-- Written now, and not at G2, for one reason: a core with a single instance
-- is not known to be generic, only known to typecheck. Everything below is
-- what riscv64 has to say for itself — which instructions are labels, that the
-- scan steps past the ones that are not and decides on the ones that are, and
-- how THIS emitter lowers each abstract instruction. The 500 lines of
-- block-offset arithmetic and scan preservation come back by instantiation,
-- unchanged, and every law is discharged exactly as x86-64 discharges it.
--
-- TWO PLACES WHERE riscv64 IS GENUINELY DIFFERENT, and they are the test:
--
--   * `c-thunk n b` lowers to THREE instructions (`label ; addi sp ; sd ra`)
--     where x86-64's is two. `hv-otherlabel` carries its tail explicitly, so
--     the difference is one longer list in one clause — nothing in the core
--     moves. That field was introduced for x86-64's two-instruction block and
--     this is the first evidence it was the right shape rather than a shape
--     that happened to fit.
--   * a branch's block length differs per arch (riscv64 compares registers
--     directly, x86-64 goes through flags). That difference does not surface
--     here — block LENGTH is data, not structure — which is precisely why it
--     belongs to the branch-block law of G1d step 3 and not to this layer.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition (FS : FrameSemantics) where

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (just; nothing)
open import Data.Integer using (+_) renaming (-_ to ℤ-)
open import Data.List.Base using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (Label; _≡ᵇᴸ_; once)
open import Once.Arith.CmpOp using (c-eq; c-ne; c-lt; c-ge; c-gt; c-le)
import Data.List.Relation.Unary.All
import Once.CCC.Target.RiscV64.AbstractToRiscV
open import Once.Type using (fits-int; fits-float)
import Once.CCC.Target.RiscV64.Semantics as R
import Once.CCC.Target.RiscV64.Syntax as RS
open import Once.CCC.Target.RiscV64.Syntax
  using (Program; ld; sd; add; sub; mul; sltu; divr; remr; slt; seqz; xori1; blt; bge; addi; li; auipc; lla; lla-sym; mv; beq; bne; jal; jalr; j; ret; call; call-sym; nop; unimp; bgeu-fwd; local-1; bgeu-fwd2; local-2; slli; bltu-fwd2; beqz-fwd3; local-3; label; slots)
open import Once.Target.RiscV64.PhysReg using (sp; ra; t1; t2; s2)
import Once.Target.SymbolFresh
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (compile-abstract; regs-of; rsigop-or; reg-for; compile-trace; fits-or-out; room-code; room-fits?; start-tail; part; heap-room; heap-code; room-code′; lower-pick; lower-room-c; sigop-code)
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; Internal; External; sigop-owner)
open import Data.Sum using (_⊎_; inj₁; inj₂)

------------------------------------------------------------------------
-- WHICH INSTRUCTIONS ARE LABELS, and the three scan equations that follow.
-- One `refl` per constructor, exactly as on x86-64: the case split is what
-- makes `R.find-label-go`'s catch-all reduce.
------------------------------------------------------------------------
is-label? : RS.Instr → Bool
is-label? (label _) = true
is-label? (ld _ _ _) = false
is-label? (sd _ _ _) = false
is-label? (add _ _ _) = false
is-label? (sub _ _ _) = false
is-label? (sltu _ _ _) = false
is-label? (mul _ _ _) = false
is-label? (divr _ _ _) = false
is-label? (remr _ _ _) = false
is-label? (slt _ _ _) = false
is-label? (seqz _ _) = false
is-label? (xori1 _ _) = false
is-label? (blt _ _ _) = false
is-label? (bge _ _ _) = false
is-label? (addi _ _ _) = false
is-label? (li _ _) = false
is-label? (auipc _ _) = false
is-label? (lla _ _) = false
is-label? (lla-sym _ _) = false
is-label? (mv _ _) = false
is-label? (beq _ _ _) = false
is-label? (bne _ _ _) = false
is-label? (jal _ _) = false
is-label? (jalr _ _ _) = false
is-label? (j _) = false
is-label? ret = false
is-label? (call _) = false
is-label? (call-sym _) = false
is-label? nop = false
is-label? unimp = false
is-label? (bgeu-fwd _ _) = false
is-label? local-1 = false
is-label? (bgeu-fwd2 _ _) = false
is-label? local-2 = false
is-label? (slli _ _ _) = false
is-label? (bltu-fwd2 _ _) = false
is-label? (beqz-fwd3 _) = false
is-label? local-3 = false

skip-law : ∀ (t : Label) (i : RS.Instr) (rest : Program) (xi : ℕ)
         → is-label? i ≡ false
         → R.find-label-go t (i ∷ rest) xi ≡ R.find-label-go t rest (suc xi)
skip-law t (label _) rest xi ()
skip-law t (ld _ _ _) rest xi _ = refl
skip-law t (sd _ _ _) rest xi _ = refl
skip-law t (add _ _ _) rest xi _ = refl
skip-law t (sub _ _ _) rest xi _ = refl
skip-law t (sltu _ _ _) rest xi _ = refl
skip-law t (mul _ _ _) rest xi _ = refl
skip-law t (divr _ _ _) rest xi _ = refl
skip-law t (remr _ _ _) rest xi _ = refl
skip-law t (slt _ _ _) rest xi _ = refl
skip-law t (seqz _ _) rest xi _ = refl
skip-law t (xori1 _ _) rest xi _ = refl
skip-law t (blt _ _ _) rest xi _ = refl
skip-law t (bge _ _ _) rest xi _ = refl
skip-law t (addi _ _ _) rest xi _ = refl
skip-law t (li _ _) rest xi _ = refl
skip-law t (auipc _ _) rest xi _ = refl
skip-law t (lla _ _) rest xi _ = refl
skip-law t (lla-sym _ _) rest xi _ = refl
skip-law t (mv _ _) rest xi _ = refl
skip-law t (beq _ _ _) rest xi _ = refl
skip-law t (bne _ _ _) rest xi _ = refl
skip-law t (jal _ _) rest xi _ = refl
skip-law t (jalr _ _ _) rest xi _ = refl
skip-law t (j _) rest xi _ = refl
skip-law t ret rest xi _ = refl
skip-law t (call _) rest xi _ = refl
skip-law t (call-sym _) rest xi _ = refl
skip-law t nop rest xi _ = refl
skip-law t unimp rest xi _ = refl
skip-law t (bgeu-fwd _ _) rest xi _ = refl
skip-law t local-1 rest xi _ = refl
skip-law t (bgeu-fwd2 _ _) rest xi _ = refl
skip-law t local-2 rest xi _ = refl
skip-law t (slli _ _ _) rest xi _ = refl
skip-law t (bltu-fwd2 _ _) rest xi _ = refl
skip-law t (beqz-fwd3 _) rest xi _ = refl
skip-law t local-3 rest xi _ = refl

label-hit : ∀ (ℓ t : Label) (rest : Program) (xi : ℕ)
          → (ℓ ≡ᵇᴸ t) ≡ true
          → R.find-label-go t (label ℓ ∷ rest) xi ≡ just xi
label-hit ℓ t rest xi eq rewrite eq = refl

label-miss : ∀ (ℓ t : Label) (rest : Program) (xi : ℕ)
           → (ℓ ≡ᵇᴸ t) ≡ false
           → R.find-label-go t (label ℓ ∷ rest) xi ≡ R.find-label-go t rest (suc xi)
label-miss ℓ t rest xi eq rewrite eq = refl

import Once.Adequacy.ArchCorrectness.FlatCore.HeadView
module HeadView′ = Once.Adequacy.ArchCorrectness.FlatCore.HeadView
       FS RS.Instr compile-abstract is-label? label
  using (HeadView; has-label; hv-clabel; hv-otherlabel; hv-plain; no-label-all)
open HeadView′
import Once.CCC.Target.RiscV64.RegSigop as RSig
open import Once.Arith.Machine.ThreeAddr using (module ThreeAddr)

-- (plan 0.165) a compare's code: `slt`, `xori`, `sub`, `seqz`, `sltu` — no label
cmp-nl : ∀ o d a b → Data.List.Relation.Unary.All.All (λ i → is-label? i ≡ false) (RSig.cmpR o d a b)
cmp-nl c-eq d a b = refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]
cmp-nl c-ne d a b = refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]
cmp-nl c-lt d a b = refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]
cmp-nl c-ge d a b = refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]
cmp-nl c-gt d a b = refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]
cmp-nl c-le d a b = refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]

-- (plan 0.165 C1) the compare-and-branch: one `b<cc>`, or the trap off its register operands — no label
cmpBr-r : ∀ o z a b ℓ → has-label (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a b ℓ) ≡ false
cmpBr-r c-eq false a b ℓ = refl
cmpBr-r c-ne false a b ℓ = refl
cmpBr-r c-lt false a b ℓ = refl
cmpBr-r c-ge false a b ℓ = refl
cmpBr-r c-gt false a b ℓ = refl
cmpBr-r c-le false a b ℓ = refl
cmpBr-r c-eq true  a b ℓ = refl
cmpBr-r c-ne true  a b ℓ = refl
cmpBr-r c-lt true  a b ℓ = refl
cmpBr-r c-ge true  a b ℓ = refl
cmpBr-r c-gt true  a b ℓ = refl
cmpBr-r c-le true  a b ℓ = refl

-- (plan 0.159 C11) …its second operand a register, a literal (the zero register, or one formed by `li`), or none
cmpBr-nl : ∀ o z a x ℓ → has-label (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBrO o z a x ℓ) ≡ false
cmpBr-nl o z a (ro-reg b)       ℓ = cmpBr-r o z a (reg-for b) ℓ
cmpBr-nl o z a (ro-lit zero)    ℓ = cmpBr-r o z a Once.Target.RiscV64.PhysReg.zero ℓ
cmpBr-nl o z a (ro-lit (suc n)) ℓ = cmpBr-r o z a Once.Target.RiscV64.PhysReg.t3 ℓ
cmpBr-nl o z a (ro-at _ _)      ℓ = refl

reg-op-no-label : ∀ (op : RegOp) → has-label (compile-abstract (instr-reg-op op)) ≡ false
reg-op-no-label out-nz = refl
reg-op-no-label out-z = refl
reg-op-no-label (r-dead _) = refl
reg-op-no-label (r-bit _) = refl
-- D637: the three-address chain: adds, subs, `li`, `mv`, the trap — no label
reg-op-no-label (r-sigop si as d) = ro (regs-of as)
  where
    ro : ∀ m → has-label (rsigop-or si (reg-for d) m) ≡ false
    ro (just rs) = no-label-all _ (ThreeAddr.Only.rsigop-all RSig.arch {P = λ i → is-label? i ≡ false}
                     (record { par = λ _ _ _ → refl ; psr = λ _ _ _ → refl ; pmr = λ _ _ _ → refl ; pdr = λ _ _ _ → refl
                             ; prr = λ _ _ _ → refl ; pan = λ _ _ _ → refl ; psn = λ _ _ _ → refl ; psh = λ _ _ _ → refl
                             ; pli = λ _ _ → refl ; pmv = λ _ _ → refl ; pt = refl ; pcm = cmp-nl })
                     si rs (reg-for d))
    ro nothing   = refl

-- plan 0.111 S2.1 (D769): a SigOp's call, after the moves when external: no label
sigop-no-label : ∀ {A B} {σ : SigOpSem A B} (w : Internal σ ⊎ External σ) d sym
               → has-label (sigop-code w d sym) ≡ false
sigop-no-label (inj₁ _) d     sym = refl
sigop-no-label (inj₂ _) true  sym = refl
sigop-no-label (inj₂ _) false sym = refl


------------------------------------------------------------------------
-- How THIS emitter lowers each abstract instruction, as far as the scans can
-- see it. The one interesting clause is `c-thunk`, whose block is three
-- instructions long — the label, the frame reservation, and the `ra` spill
-- D102 restored.
------------------------------------------------------------------------
-- D488: a check is its code or its call, and the start that code then the frame and the limit:
-- no label either way
fo-no-label : ∀ (c : Bool) k → has-label (fits-or-out c (room-code k)) ≡ false
fo-no-label true  k = refl
fo-no-label false k = refl

start-no-label : ∀ (c : Bool) k b r → has-label (fits-or-out c (room-code k) ++ start-tail b r) ≡ false
start-no-label true  k b r = refl
start-no-label false k b r = refl

-- (plan 0.159 C4) a fresh block's room with words pushed (its code or the call), then code with no label: no label
top-nl : ∀ (c : Bool) n rest → has-label rest ≡ false
       → has-label (part c (sub t1 sp s2 ∷ li t2 (+ slots n) ∷ bgeu-fwd t1 t2 ∷ call-sym Once.Target.SymbolFresh.host-exhausted-symbol ∷ local-1 ∷ []) ++ rest) ≡ false
top-nl true  n rest e = e
top-nl false n rest e = e

top-nl0 : ∀ (c : Bool) n
        → has-label (part c (sub t1 sp s2 ∷ li t2 (+ slots n) ∷ bgeu-fwd t1 t2 ∷ call-sym Once.Target.SymbolFresh.host-exhausted-symbol ∷ local-1 ∷ [])) ≡ false
top-nl0 true  n = refl
top-nl0 false n = refl

-- D488 (a3): a check's two parts (each its code or the call) have no label
part-no-label : ∀ (c : Bool) (code : Program) → has-label code ≡ false → has-label (part c code) ≡ false
part-no-label true  code e = e
part-no-label false code e = refl

hc-no-label : ∀ h → has-label (heap-code h) ≡ false
hc-no-label zero        = refl
hc-no-label h@(suc _)   = part-no-label (room-fits? h) (heap-room h) refl

-- (D491: the limit's part first, when there are stack words)
room-no-label : ∀ h k → has-label (room-code′ h k) ≡ false
room-no-label h zero      = hc-no-label h
room-no-label h k@(suc _) = by (room-fits? k)
  where
    lr : ∀ c → has-label (lower-room-c c h k ++ heap-code h) ≡ false
    lr true  = hc-no-label h
    lr false = hc-no-label h
    by : ∀ d → has-label (lower-pick d h k ++ heap-code h) ≡ false
    by true  = lr (room-fits? (h Data.Nat.+ k))
    by false = hc-no-label h

headView : ∀ (i : AbstractInstr) → HeadView i
headView (instr-load (s-reg _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-slot _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-at _ _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-rec _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-addr-slot _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-addr-at _ _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-tag _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-const fits-int _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-const fits-float _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-code _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-store _ (p-slot _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-store _ (p-at _ _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-store _ (p-rec _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView instr-call-closure = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView instr-save-closure-reg = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-free-heap _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-room q) = hv-plain (room-no-label (Room.room-h q) (Room.room-s q)) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-alloc-heap ar _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-sigop si) = hv-plain (sigop-no-label (sigop-owner (SigOpInfo.sem si)) (block-answer (SigOpInfo.conB si)) _) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-reg-op op) = hv-plain (reg-op-no-label op) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-label m)) = hv-clabel m refl (λ _ _ _ → refl) (λ _ _ _ → refl)
-- THREE instructions, where x86-64's is two: the entry label, the frame
-- reservation, and the `ra` spill (D102). `hv-otherlabel`'s explicit tail
-- absorbs the difference — no core change, one longer list here.
headView (instr-ctrl (c-call-fn f)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-start b rsv)) = hv-plain (start-no-label (room-fits? (rsv + b)) (rsv + b) b rsv) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl c-leave) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-entry m b)) =
  hv-otherlabel m (addi sp sp (ℤ- (+ (slots b))) ∷ sd ra sp (slots b) ∷ []) refl refl
                (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-ret b)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-jmp m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-tag-zero m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
-- D629: a register's test and its branch; D633: the chain free (spliced before lowering: no code)
headView (instr-ctrl (c-branch-reg (cd-tag r) true m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-reg (cd-tag r) false m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-reg (cd-zf r) true m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-reg (cd-zf r) false m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
-- (plan 0.165 C1) the compare-and-branch
headView (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) = hv-plain (cmpBr-nl o z (reg-for r) x (once m)) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-free-chain _ _ _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
-- (plan 0.159) a register's memory word tested, and the push mode's words and calls: no label (their local `2:`/`3:`
-- are not labels)
headView (instr-ctrl (c-branch-reg (cd-mem r k) true m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-reg (cd-mem r k) false m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-push r)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-pop r)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-push-at r k)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-keep r)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-call-top f)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
-- (plan 0.159 C3) a loop's hold on its free list
headView (instr-list (l-take r n)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-list (l-give r n)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-list (l-bump r n)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-list (l-bumpt r n)) = hv-plain (top-nl (room-fits? n) n _ refl) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-list l-fits) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-list (l-room n)) = hv-plain (top-nl0 (room-fits? n) n) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-list (l-link r h)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-list (l-next r h)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)

------------------------------------------------------------------------
-- …and the whole block-offset and scan-preservation development comes back.
-- Every equation riscv64 supplies below the line is `refl`, exactly as on
-- x86-64 — which is the evidence the parameterisation is over facts the two
-- arches genuinely share.
------------------------------------------------------------------------
import Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition
module FlatComposition = Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition FS RS.Instr
       compile-abstract compile-trace refl (λ _ _ → refl)
       R.fetch (λ _ → refl) (λ _ _ → refl) (λ _ _ _ → refl)
       is-label? label R.find-label-go (λ _ _ → refl) skip-law
       label-hit label-miss headView
  using (blk-len; blk-off; blk-off-suc; fetch-block-2nd; fetch-block-3rd; fetch-block-head
        ; fetch-block-nth; find-label-corr; find-thunk-corr)
