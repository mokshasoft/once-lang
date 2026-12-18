-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.RiscV64.FileSymbols — plan 0.107 phase d, layer 1: THE LOWERING IS
-- SYMBOL-FAITHFUL. The symbols the lowered program defines and references are
-- exactly the abstract image's (`Once.CCC.Codegen.ImageSymbols`): one clause
-- per abstract instruction, each `refl` — its lowering is a concrete list, so
-- the file's symbol walk computes through it.
------------------------------------------------------------------------

module Once.CCC.Target.RiscV64.FileSymbols where

import Data.Nat
open import Data.List.Base using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Codegen.ImageSymbols using (instr-defs; instr-refs; adefs; arefs; part-refs; stack-refs)
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (rsigop-or; regs-of; reg-for; compile-abstract; compile-trace; fits-or-out; room-code; room-fits?; start-tail; part; heap-room; stack-room; heap-code; stack-code; room-code′; lower-code; lower-pick; sigop-code)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.List.Properties using (++-assoc)
open import Data.Bool.Base using (Bool; true; false)
open import Once.Target.SymbolFresh using (host-exhausted-symbol; alloc-record-symbol)
open import Once.CCC.Target.RiscV64.File using (label-defs; refs; ref-syms)
open import Once.CCC.Target.RiscV64.Syntax using (Program)
import Once.CCC.Target.RiscV64.Syntax
import Once.CCC.Target.RiscV64.RegSigop as RSig
open import Once.Arith.Machine.ThreeAddr using (module ThreeAddr)
open import Data.Maybe.Base using (just; nothing)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Once.Arith.CmpOp using (c-eq; c-ne; c-lt; c-ge; c-gt; c-le)
import Once.CCC.Target.RiscV64.AbstractToRiscV
import Once.CCC.Label
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Once.SigOp.Info

-- D488: a check is its code or its call; both define nothing and reference `once_exhausted`
-- (`T`: what follows it in the instruction's block)
private
  fo-defs : ∀ (c : Bool) (k : Data.Nat.ℕ) (T r : Program)
          → label-defs ((fits-or-out c (room-code k) ++ T) ++ r) ≡ label-defs (T ++ r)
  fo-defs true  k T r = refl
  fo-defs false k T r = refl
  fo-refs : ∀ (c : Bool) (k : Data.Nat.ℕ) (T r : Program)
          → refs ((fits-or-out c (room-code k) ++ T) ++ r) ≡ host-exhausted-symbol ∷ refs (T ++ r)
  fo-refs true  k T r = refl
  fo-refs false k T r = refl
  fo-defs₁ : ∀ (c : Bool) (k : Data.Nat.ℕ) (r : Program)
           → label-defs (fits-or-out c (room-code k) ++ r) ≡ label-defs r
  fo-defs₁ true  k r = refl
  fo-defs₁ false k r = refl
  fo-refs₁ : ∀ (c : Bool) (k : Data.Nat.ℕ) (r : Program)
           → refs (fits-or-out c (room-code k) ++ r) ≡ host-exhausted-symbol ∷ refs r
  fo-refs₁ true  k r = refl
  fo-refs₁ false k r = refl

-- D488 (a3): a check's two parts define nothing; each reads the record, then may call
private
  pdefs : ∀ (c : Bool) (code r : Program) → label-defs (code ++ r) ≡ label-defs r → label-defs (part c code ++ r) ≡ label-defs r
  pdefs true  code r e = e
  pdefs false code r e = refl
  prefs : ∀ (c : Bool) (code r : Program) → refs (code ++ r) ≡ alloc-record-symbol ∷ host-exhausted-symbol ∷ refs r
        → refs (part c code ++ r) ≡ alloc-record-symbol ∷ host-exhausted-symbol ∷ refs r
  prefs true  code r e = e
  prefs false code r e = refl
  hc-defs : ∀ (h : Data.Nat.ℕ) (r : Program) → label-defs (heap-code h ++ r) ≡ label-defs r
  hc-defs Data.Nat.zero      r = refl
  hc-defs h@(Data.Nat.suc _) r = pdefs (room-fits? h) (heap-room h) r refl
  sc-defs : ∀ (k : Data.Nat.ℕ) (r : Program) → label-defs (stack-code k ++ r) ≡ label-defs r
  sc-defs Data.Nat.zero      r = refl
  sc-defs k@(Data.Nat.suc _) r = pdefs (room-fits? k) (stack-room k) r refl
  hc-refs : ∀ (h : Data.Nat.ℕ) (r : Program) → refs (heap-code h ++ r) ≡ part-refs h ++ refs r
  hc-refs Data.Nat.zero      r = refl
  hc-refs h@(Data.Nat.suc _) r = prefs (room-fits? h) (heap-room h) r refl
  sc-refs : ∀ (k : Data.Nat.ℕ) (r : Program) → refs (stack-code k ++ r) ≡ part-refs k ++ refs r
  sc-refs Data.Nat.zero      r = refl
  sc-refs k@(Data.Nat.suc _) r = prefs (room-fits? k) (stack-room k) r refl
  -- D491: the limit's part, in either form, defines no label and names the record, then
  -- `once_exhausted`, then the record
  lp-defs : ∀ (c : Bool) (h k : Data.Nat.ℕ) (r : Program) → label-defs (lower-pick c h k ++ r) ≡ label-defs r
  lp-defs true  h k r = fo-defs (room-fits? (h Data.Nat.+ k)) (h Data.Nat.+ k) _ r
  lp-defs false h k r = refl
  lp-refs : ∀ (c : Bool) (h k : Data.Nat.ℕ) (r : Program)
          → refs (lower-pick c h k ++ r) ≡ alloc-record-symbol ∷ host-exhausted-symbol ∷ alloc-record-symbol ∷ refs r
  lp-refs true  h k r = cong (alloc-record-symbol ∷_) (fo-refs (room-fits? (h Data.Nat.+ k)) (h Data.Nat.+ k) _ r)
  lp-refs false h k r = refl
  room-defs : ∀ (h k : Data.Nat.ℕ) (r : Program) → label-defs (room-code′ h k ++ r) ≡ label-defs r
  room-defs h Data.Nat.zero      r = hc-defs h r
  room-defs h k@(Data.Nat.suc _) r =
    trans (cong label-defs (++-assoc (lower-code h k) (heap-code h) r))
          (trans (lp-defs (room-fits? k) h k (heap-code h ++ r)) (hc-defs h r))
  room-refs : ∀ (h k : Data.Nat.ℕ) (r : Program)
            → refs (room-code′ h k ++ r) ≡ (stack-refs k ++ part-refs h) ++ refs r
  room-refs h Data.Nat.zero      r = hc-refs h r
  room-refs h k@(Data.Nat.suc _) r =
    trans (cong refs (++-assoc (lower-code h k) (heap-code h) r))
          (trans (lp-refs (room-fits? k) h k (heap-code h ++ r))
                 (cong (λ x → alloc-record-symbol ∷ host-exhausted-symbol ∷ alloc-record-symbol ∷ x) (hc-refs h r)))

------------------------------------------------------------------------
-- D637: a register SigOp's chain (`ThreeAddr`) defines no label and references no symbol: its
-- instructions are adds, subs, muls (D762), `li`s, `mv`s and the trap
------------------------------------------------------------------------
private
  Clean : Once.CCC.Target.RiscV64.Syntax.Instr → Set
  Clean i = (∀ r → label-defs (i ∷ r) ≡ label-defs r) × (ref-syms i ≡ [])

  -- (plan 0.165) a compare's code: `slt`, `xori`, `sub`, `seqz`, `sltu`
  cmp-clean : ∀ o d a b → All Clean (RSig.cmpR o d a b)
  cmp-clean c-eq d a b = ((λ _ → refl) , refl) ∷ ((λ _ → refl) , refl) ∷ []
  cmp-clean c-ne d a b = ((λ _ → refl) , refl) ∷ ((λ _ → refl) , refl) ∷ []
  cmp-clean c-lt d a b = ((λ _ → refl) , refl) ∷ []
  cmp-clean c-ge d a b = ((λ _ → refl) , refl) ∷ ((λ _ → refl) , refl) ∷ []
  cmp-clean c-gt d a b = ((λ _ → refl) , refl) ∷ []
  cmp-clean c-le d a b = ((λ _ → refl) , refl) ∷ ((λ _ → refl) , refl) ∷ []

  -- (plan 0.165 C1) the compare-and-branch: one `b<cc>`, or the trap; either defines no label
  DClean : Once.CCC.Target.RiscV64.Syntax.Instr → Set
  DClean i = ∀ r → label-defs (i ∷ r) ≡ label-defs r

  cmpBr-dclean : ∀ o z a x ℓ → All DClean (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a (regs-of (x ∷ [])) ℓ)
  cmpBr-dclean c-eq true a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-eq true a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-eq true a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-eq false a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-eq false a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-eq false a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ne true a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ne true a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ne true a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ne false a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ne false a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ne false a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-lt true a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-lt true a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-lt true a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-lt false a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-lt false a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-lt false a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ge true a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ge true a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ge true a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ge false a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ge false a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-ge false a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-gt true a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-gt true a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-gt true a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-gt false a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-gt false a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-gt false a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-le true a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-le true a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-le true a (ro-lit _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-le false a (ro-reg _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-le false a (ro-at _ _) ℓ = (λ _ → refl) ∷ []
  cmpBr-dclean c-le false a (ro-lit _) ℓ = (λ _ → refl) ∷ []

  -- …and at a register operand (the image's fit, decision c) references its label
  cmpBr-refs : ∀ o z a b ℓ (r : Program) → refs (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a (just (b ∷ [])) ℓ ++ r) ≡ Once.CCC.Label.labelSym ℓ ∷ refs r
  cmpBr-refs c-eq true  a b ℓ r = refl
  cmpBr-refs c-ne true  a b ℓ r = refl
  cmpBr-refs c-lt true  a b ℓ r = refl
  cmpBr-refs c-ge true  a b ℓ r = refl
  cmpBr-refs c-gt true  a b ℓ r = refl
  cmpBr-refs c-le true  a b ℓ r = refl
  cmpBr-refs c-eq false a b ℓ r = refl
  cmpBr-refs c-ne false a b ℓ r = refl
  cmpBr-refs c-lt false a b ℓ r = refl
  cmpBr-refs c-ge false a b ℓ r = refl
  cmpBr-refs c-gt false a b ℓ r = refl
  cmpBr-refs c-le false a b ℓ r = refl

  dclean-defs : ∀ (xs r : Program) → All DClean xs → label-defs (xs ++ r) ≡ label-defs r
  dclean-defs []       r []       = refl
  dclean-defs (i ∷ xs) r (c ∷ cs) = trans (c (xs ++ r)) (dclean-defs xs r cs)

  rsigop-clean : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) d m → All Clean (rsigop-or si d m)
  rsigop-clean si d (just rs) =
    ThreeAddr.Only.rsigop-all RSig.arch Clean (λ _ _ _ → (λ _ → refl) , refl) (λ _ _ _ → (λ _ → refl) , refl) (λ _ _ _ → (λ _ → refl) , refl) (λ _ _ _ → (λ _ → refl) , refl)
      (λ _ _ _ → (λ _ → refl) , refl) (λ _ _ → (λ _ → refl) , refl) (λ _ _ → (λ _ → refl) , refl) ((λ _ → refl) , refl)
      (λ _ _ _ → (λ _ → refl) , refl) (λ _ _ _ → (λ _ → refl) , refl) cmp-clean si rs d
  rsigop-clean si d nothing   = ((λ _ → refl) , refl) ∷ []

  defs-clean : ∀ (xs r : Program) → All Clean xs → label-defs (xs ++ r) ≡ label-defs r
  defs-clean []       r []       = refl
  defs-clean (i ∷ xs) r (c ∷ cs) = trans (proj₁ c (xs ++ r)) (defs-clean xs r cs)

  refs-clean : ∀ (xs r : Program) → All Clean xs → refs (xs ++ r) ≡ refs r
  refs-clean []       r []       = refl
  refs-clean (i ∷ xs) r (c ∷ cs) = cong₂ _++_ (proj₂ c) (refs-clean xs r cs)

  -- plan 0.111 S2.1 (D769): a SigOp's call, after the moves when external,
  -- defines no label and names its symbol
  sigop-defs : ∀ {A B} {σ : Once.SigOp.Info.SigOpSem A B} (w : Once.SigOp.Info.Internal σ ⊎ Once.SigOp.Info.External σ) d sym (r : Program)
             → label-defs (sigop-code w d sym ++ r) ≡ label-defs r
  sigop-defs (inj₁ _) d     sym r = refl
  sigop-defs (inj₂ _) true  sym r = refl
  sigop-defs (inj₂ _) false sym r = refl

  sigop-refs : ∀ {A B} {σ : Once.SigOp.Info.SigOpSem A B} (w : Once.SigOp.Info.Internal σ ⊎ Once.SigOp.Info.External σ) d sym (r : Program)
             → refs (sigop-code w d sym ++ r) ≡ sym ∷ refs r
  sigop-refs (inj₁ _) d     sym r = refl
  sigop-refs (inj₂ _) true  sym r = refl
  sigop-refs (inj₂ _) false sym r = refl

defs-step : ∀ (i : AbstractInstr) (r : Program)
          → label-defs (compile-abstract i ++ r) ≡ instr-defs i ++ label-defs r
defs-step (instr-load (s-reg _) _) r = refl
defs-step (instr-load (s-word (p-slot _)) _) r = refl
defs-step (instr-load (s-word (p-at _ _)) _) r = refl
defs-step (instr-load (s-word (p-rec _)) _) r = refl
defs-step (instr-load (s-addr-slot _) _) r = refl
defs-step (instr-load (s-addr-at _ _) _) r = refl
defs-step (instr-load (s-tag _) _) r = refl
defs-step (instr-load (s-const fits-int _) _) r = refl
defs-step (instr-load (s-const fits-float _) _) r = refl
defs-step (instr-load (s-code _) _) r = refl
defs-step (instr-store _ (p-slot _)) r = refl
defs-step (instr-store _ (p-at _ _)) r = refl
defs-step (instr-store _ (p-rec _)) r = refl
defs-step (instr-free-heap k) r = refl
defs-step (instr-free-chain k _ _) r = refl
defs-step (instr-room q) r = room-defs (Room.room-h q) (Room.room-s q) r
defs-step instr-call-closure r = refl
defs-step (instr-sigop si) r = sigop-defs (Once.SigOp.Info.sigop-owner (Once.SigOp.Info.SigOpInfo.sem si)) _ _ r
defs-step instr-save-closure-reg r = refl
defs-step (instr-alloc-heap ar k) r = refl
defs-step (instr-reg-op out-nz) r = refl
defs-step (instr-reg-op (r-sigop si as d)) r = defs-clean _ r (rsigop-clean si (reg-for d) (regs-of as))
defs-step (instr-reg-op out-z) r = refl
defs-step (instr-reg-op (r-dead _)) r = refl
defs-step (instr-reg-op (r-bit _)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-tag _) true n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-tag _) false n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-zf _) true n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-zf _) false n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-cmp o a x) z n)) r = dclean-defs _ r (cmpBr-dclean o z (reg-for a) x (Once.CCC.Label.once n))
defs-step (instr-ctrl (c-label n)) r = refl
defs-step (instr-ctrl (c-jmp n)) r = refl
defs-step (instr-ctrl (c-branch-tag-zero n)) r = refl
defs-step (instr-ctrl (c-entry e b)) r = refl
defs-step (instr-ctrl (c-ret b)) r = refl
defs-step (instr-ctrl (c-call-fn f)) r = refl
defs-step (instr-ctrl (c-start b rsv)) r = fo-defs (room-fits? (rsv Data.Nat.+ b)) (rsv Data.Nat.+ b) (start-tail b rsv) r
defs-step (instr-ctrl c-leave) r = refl

-- (decision c) at an image whose compares fit (`SMCore.CmpFit`, riscv64 reads no word in memory): the
-- compare-and-branch is the branch, not the trap
refs-step : ∀ (i : AbstractInstr) (r : Program) → CmpFit false i
          → refs (compile-abstract i ++ r) ≡ instr-refs i ++ refs r
refs-step (instr-load (s-reg _) _) r _ = refl
refs-step (instr-load (s-word (p-slot _)) _) r _ = refl
refs-step (instr-load (s-word (p-at _ _)) _) r _ = refl
refs-step (instr-load (s-word (p-rec _)) _) r _ = refl
refs-step (instr-load (s-addr-slot _) _) r _ = refl
refs-step (instr-load (s-addr-at _ _) _) r _ = refl
refs-step (instr-load (s-tag _) _) r _ = refl
refs-step (instr-load (s-const fits-int _) _) r _ = refl
refs-step (instr-load (s-const fits-float _) _) r _ = refl
refs-step (instr-load (s-code _) _) r _ = refl
refs-step (instr-store _ (p-slot _)) r _ = refl
refs-step (instr-store _ (p-at _ _)) r _ = refl
refs-step (instr-store _ (p-rec _)) r _ = refl
refs-step (instr-free-heap k) r _ = refl
refs-step (instr-free-chain k _ _) r _ = refl
refs-step (instr-room q) r _ = room-refs (Room.room-h q) (Room.room-s q) r
refs-step instr-call-closure r _ = refl
refs-step (instr-sigop si) r _ = sigop-refs (Once.SigOp.Info.sigop-owner (Once.SigOp.Info.SigOpInfo.sem si)) _ _ r
refs-step instr-save-closure-reg r _ = refl
refs-step (instr-alloc-heap ar k) r _ = refl
refs-step (instr-reg-op out-nz) r _ = refl
refs-step (instr-reg-op (r-sigop si as d)) r _ = refs-clean _ r (rsigop-clean si (reg-for d) (regs-of as))
refs-step (instr-reg-op out-z) r _ = refl
refs-step (instr-reg-op (r-dead _)) r _ = refl
refs-step (instr-reg-op (r-bit _)) r _ = refl
refs-step (instr-ctrl (c-branch-reg (cd-tag _) true n)) r _ = refl
refs-step (instr-ctrl (c-branch-reg (cd-tag _) false n)) r _ = refl
refs-step (instr-ctrl (c-branch-reg (cd-zf _) true n)) r _ = refl
refs-step (instr-ctrl (c-branch-reg (cd-zf _) false n)) r _ = refl
refs-step (instr-ctrl (c-branch-reg (cd-cmp o a (ro-reg b)) z n)) r f = cmpBr-refs o z (reg-for a) (reg-for b) (Once.CCC.Label.once n) r
refs-step (instr-ctrl (c-branch-reg (cd-cmp o a (ro-at b k)) z n)) r ()
refs-step (instr-ctrl (c-branch-reg (cd-cmp o a (ro-lit k)) z n)) r ()
refs-step (instr-ctrl (c-label n)) r _ = refl
refs-step (instr-ctrl (c-jmp n)) r _ = refl
refs-step (instr-ctrl (c-branch-tag-zero n)) r _ = refl
refs-step (instr-ctrl (c-entry e b)) r _ = refl
refs-step (instr-ctrl (c-ret b)) r _ = refl
refs-step (instr-ctrl (c-call-fn f)) r _ = refl
refs-step (instr-ctrl (c-start b rsv)) r _ = fo-refs (room-fits? (rsv Data.Nat.+ b)) (rsv Data.Nat.+ b) (start-tail b rsv) r
refs-step (instr-ctrl c-leave) r _ = refl

defs-lower : ∀ (t : AbstractTrace) → label-defs (compile-trace t) ≡ adefs t
defs-lower []       = refl
defs-lower (i ∷ is) = trans (defs-step i (compile-trace is)) (cong (instr-defs i ++_) (defs-lower is))

refs-lower : ∀ (t : AbstractTrace) → All (CmpFit false) t → refs (compile-trace t) ≡ arefs t
refs-lower []       []       = refl
refs-lower (i ∷ is) (f ∷ fs) = trans (refs-step i (compile-trace is) f) (cong (instr-refs i ++_) (refs-lower is fs))
