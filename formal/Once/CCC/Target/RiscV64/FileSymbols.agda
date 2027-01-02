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
import Once.Target.RiscV64.PhysReg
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
open import Once.CCC.Target.RiscV64.Syntax using (Program; sub; li; bgeu-fwd; call-sym; local-1; slots)
open import Once.Target.RiscV64.PhysReg using (t1; t2; sp; s2)
open import Data.Integer using (+_)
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
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Unary.Any using (there)
import Data.List.Membership.Propositional.Properties
import Data.List.Base
import Data.String.Base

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
  -- D492: the limit's part, in either form, defines no label and names the record, then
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
-- D638: a register SigOp's chain (`ThreeAddr`) defines no label and references no symbol: its
-- instructions are adds, subs, muls (D763), `li`s, `mv`s and the trap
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

  cmpBr-dr : ∀ o z a b ℓ → All DClean (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a b ℓ)
  cmpBr-dr c-eq false a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-ne false a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-lt false a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-ge false a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-gt false a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-le false a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-eq true  a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-ne true  a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-lt true  a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-ge true  a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-gt true  a b ℓ = (λ _ → refl) ∷ []
  cmpBr-dr c-le true  a b ℓ = (λ _ → refl) ∷ []

  -- (plan 0.159 C11) …its second operand a register, a literal (the zero register, or one formed by `li`), or the trap
  cmpBr-dclean : ∀ o z a x ℓ → All DClean (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBrO o z a x ℓ)
  cmpBr-dclean o z a (ro-reg b)               ℓ = cmpBr-dr o z a (reg-for b) ℓ
  cmpBr-dclean o z a (ro-lit Data.Nat.zero)    ℓ = cmpBr-dr o z a Once.Target.RiscV64.PhysReg.zero ℓ
  cmpBr-dclean o z a (ro-lit (Data.Nat.suc n)) ℓ = (λ _ → refl) ∷ cmpBr-dr o z a Once.Target.RiscV64.PhysReg.t3 ℓ
  cmpBr-dclean o z a (ro-at _ _)              ℓ = (λ _ → refl) ∷ []

  -- …and at a register operand (the image's fit, decision c) references its label
  cmpBr-refs : ∀ o z a b ℓ (r : Program) → refs (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a b ℓ ++ r) ≡ Once.CCC.Label.labelSym ℓ ∷ refs r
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
    ThreeAddr.Only.rsigop-all RSig.arch {P = Clean}
      (record { par = λ _ _ _ → (λ _ → refl) , refl ; psr = λ _ _ _ → (λ _ → refl) , refl ; pmr = λ _ _ _ → (λ _ → refl) , refl
              ; pdr = λ _ _ _ → (λ _ → refl) , refl ; prr = λ _ _ _ → (λ _ → refl) , refl ; pan = λ _ _ _ → (λ _ → refl) , refl
              ; psn = λ _ _ _ → (λ _ → refl) , refl ; psh = λ _ _ _ → (λ _ → refl) , refl ; pli = λ _ _ → (λ _ → refl) , refl
              ; pmv = λ _ _ → (λ _ → refl) , refl ; pt = (λ _ → refl) , refl ; pcm = cmp-clean })
      si rs d
  rsigop-clean si d nothing   = ((λ _ → refl) , refl) ∷ []

  defs-clean : ∀ (xs r : Program) → All Clean xs → label-defs (xs ++ r) ≡ label-defs r
  defs-clean []       r []       = refl
  defs-clean (i ∷ xs) r (c ∷ cs) = trans (proj₁ c (xs ++ r)) (defs-clean xs r cs)

  refs-clean : ∀ (xs r : Program) → All Clean xs → refs (xs ++ r) ≡ refs r
  refs-clean []       r []       = refl
  refs-clean (i ∷ xs) r (c ∷ cs) = cong₂ _++_ (proj₂ c) (refs-clean xs r cs)

  -- plan 0.111 S2.1 (D770): a SigOp's call, after the moves when external,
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

-- (plan 0.159 C4) a fresh block's room with words pushed (its code or the call) defines no label and calls the Host
top-defs : ∀ (c : Bool) n (x r : Program) → label-defs ((part c (sub t1 sp s2 ∷ li t2 (+ slots n) ∷ bgeu-fwd t1 t2 ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []) ++ x) ++ r) ≡ label-defs (x ++ r)
top-defs true  n x r = refl
top-defs false n x r = refl

top-refs : ∀ (c : Bool) n (x r : Program) → refs ((part c (sub t1 sp s2 ∷ li t2 (+ slots n) ∷ bgeu-fwd t1 t2 ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []) ++ x) ++ r) ⊆ alloc-record-symbol ∷ host-exhausted-symbol ∷ refs (x ++ r)
top-refs true  n x r = λ m → there m
top-refs false n x r = λ m → m

top-defs0 : ∀ (c : Bool) n (r : Program) → label-defs (part c (sub t1 sp s2 ∷ li t2 (+ slots n) ∷ bgeu-fwd t1 t2 ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []) ++ r) ≡ label-defs r
top-defs0 true  n r = refl
top-defs0 false n r = refl

top-refs0 : ∀ (c : Bool) n (r : Program) → refs (part c (sub t1 sp s2 ∷ li t2 (+ slots n) ∷ bgeu-fwd t1 t2 ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []) ++ r) ⊆ alloc-record-symbol ∷ host-exhausted-symbol ∷ refs r
top-refs0 true  n r = λ m → there m
top-refs0 false n r = λ m → m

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
defs-step (instr-ctrl (c-branch-reg (cd-mem _ _) true n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-mem _ _) false n)) r = refl
defs-step (instr-ctrl (c-push _)) r = refl
defs-step (instr-ctrl (c-pop _)) r = refl
defs-step (instr-ctrl (c-push-at _ _)) r = refl
defs-step (instr-ctrl (c-keep _)) r = refl
defs-step (instr-ctrl (c-call-top _)) r = refl
defs-step (instr-list (l-take _ _)) r = refl
defs-step (instr-list (l-give _ _)) r = refl
defs-step (instr-list (l-bump _ _)) r = refl
defs-step (instr-list (l-bumpt d n)) r = top-defs (room-fits? n) n _ r
defs-step (instr-list l-fits) r = refl
defs-step (instr-list (l-room n)) r = top-defs0 (room-fits? n) n r
defs-step (instr-list (l-link _ _)) r = refl
defs-step (instr-list (l-next _ _)) r = refl

≡⇒⊆ : ∀ {xs ys : Data.List.Base.List Data.String.Base.String} → xs ≡ ys → xs ⊆ ys
≡⇒⊆ refl m = m

++-mono-r : ∀ (zs : Data.List.Base.List Data.String.Base.String) {xs ys : Data.List.Base.List Data.String.Base.String} → xs ⊆ ys → zs ++ xs ⊆ zs ++ ys
++-mono-r zs h m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ zs m)
  where by : _ → _
        by (inj₁ a) = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ a
        by (inj₂ b) = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ zs (h b)

-- (decision c) at an image whose compares fit (`SMCore.CmpFit`, riscv64 reads no word in memory, but literals: D918): the
-- compare-and-branch is the branch, not the trap
refs-step : ∀ (i : AbstractInstr) (r : Program) → CmpFit false true i
          → refs (compile-abstract i ++ r) ⊆ instr-refs i ++ refs r
refs-step (instr-load (s-reg _) _) r _ = λ m → m
refs-step (instr-load (s-word (p-slot _)) _) r _ = λ m → m
refs-step (instr-load (s-word (p-at _ _)) _) r _ = λ m → m
refs-step (instr-load (s-word (p-rec _)) _) r _ = λ m → m
refs-step (instr-load (s-addr-slot _) _) r _ = λ m → m
refs-step (instr-load (s-addr-at _ _) _) r _ = λ m → m
refs-step (instr-load (s-tag _) _) r _ = λ m → m
refs-step (instr-load (s-const fits-int _) _) r _ = λ m → m
refs-step (instr-load (s-const fits-float _) _) r _ = λ m → m
refs-step (instr-load (s-code _) _) r _ = λ m → m
refs-step (instr-store _ (p-slot _)) r _ = λ m → m
refs-step (instr-store _ (p-at _ _)) r _ = λ m → m
refs-step (instr-store _ (p-rec _)) r _ = λ m → m
refs-step (instr-free-heap k) r _ = λ m → m
refs-step (instr-free-chain k _ _) r _ = λ m → m
refs-step (instr-room q) r _ = ≡⇒⊆ (room-refs (Room.room-h q) (Room.room-s q) r)
refs-step instr-call-closure r _ = λ m → m
refs-step (instr-sigop si) r _ = ≡⇒⊆ (sigop-refs (Once.SigOp.Info.sigop-owner (Once.SigOp.Info.SigOpInfo.sem si)) _ _ r)
refs-step instr-save-closure-reg r _ = λ m → m
refs-step (instr-alloc-heap ar k) r _ = λ m → m
refs-step (instr-reg-op out-nz) r _ = λ m → m
refs-step (instr-reg-op (r-sigop si as d)) r _ = ≡⇒⊆ (refs-clean _ r (rsigop-clean si (reg-for d) (regs-of as)))
refs-step (instr-reg-op out-z) r _ = λ m → m
refs-step (instr-reg-op (r-dead _)) r _ = λ m → m
refs-step (instr-reg-op (r-bit _)) r _ = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-tag _) true n)) r _ = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-tag _) false n)) r _ = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-zf _) true n)) r _ = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-zf _) false n)) r _ = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-cmp o a (ro-reg b)) z n)) r f = ≡⇒⊆ (cmpBr-refs o z (reg-for a) (reg-for b) (Once.CCC.Label.once n) r)
refs-step (instr-ctrl (c-branch-reg (cd-cmp o a (ro-at b k)) z n)) r ()
refs-step (instr-ctrl (c-branch-reg (cd-cmp o a (ro-lit Data.Nat.zero)) z n)) r f = ≡⇒⊆ (cmpBr-refs o z (reg-for a) Once.Target.RiscV64.PhysReg.zero (Once.CCC.Label.once n) r)
refs-step (instr-ctrl (c-branch-reg (cd-cmp o a (ro-lit (Data.Nat.suc k))) z n)) r f = ≡⇒⊆ (cmpBr-refs o z (reg-for a) Once.Target.RiscV64.PhysReg.t3 (Once.CCC.Label.once n) r)
refs-step (instr-ctrl (c-label n)) r _ = λ m → m
refs-step (instr-ctrl (c-jmp n)) r _ = λ m → m
refs-step (instr-ctrl (c-branch-tag-zero n)) r _ = λ m → m
refs-step (instr-ctrl (c-entry e b)) r _ = λ m → m
refs-step (instr-ctrl (c-ret b)) r _ = λ m → m
refs-step (instr-ctrl (c-call-fn f)) r _ = λ m → m
refs-step (instr-ctrl (c-start b rsv)) r _ = ≡⇒⊆ (fo-refs (room-fits? (rsv Data.Nat.+ b)) (rsv Data.Nat.+ b) (start-tail b rsv) r)
refs-step (instr-ctrl c-leave) r _ = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-mem _ _) true n)) r _ = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-mem _ _) false n)) r _ = λ m → m
refs-step (instr-ctrl (c-push _)) r _ = λ m → m
refs-step (instr-ctrl (c-pop _)) r _ = λ m → m
refs-step (instr-ctrl (c-push-at _ _)) r _ = λ m → m
refs-step (instr-ctrl (c-keep _)) r _ = λ m → m
refs-step (instr-ctrl (c-call-top _)) r _ = λ m → m
refs-step (instr-list (l-take _ _)) r _ = λ m → m
refs-step (instr-list (l-give _ _)) r _ = λ m → m
refs-step (instr-list (l-bump _ _)) r _ = λ m → m
refs-step (instr-list (l-bumpt d n)) r _ = top-refs (room-fits? n) n _ r
refs-step (instr-list l-fits) r _ = λ m → m
refs-step (instr-list (l-room n)) r _ = top-refs0 (room-fits? n) n r
refs-step (instr-list (l-link _ _)) r _ = λ m → m
refs-step (instr-list (l-next _ _)) r _ = λ m → m

defs-lower : ∀ (t : AbstractTrace) → label-defs (compile-trace t) ≡ adefs t
defs-lower []       = refl
defs-lower (i ∷ is) = trans (defs-step i (compile-trace is)) (cong (instr-defs i ++_) (defs-lower is))

-- (D814, as x86-64's) the code's names a sublist of the image's: a room no word count fits loads the record too
refs-lower : ∀ (t : AbstractTrace) → All (CmpFit false true) t → refs (compile-trace t) ⊆ arefs t
refs-lower []       []       = λ m → m
refs-lower (i ∷ is) (f ∷ fs) = λ m → ++-mono-r (instr-refs i) (refs-lower is fs) (refs-step i (compile-trace is) f m)
