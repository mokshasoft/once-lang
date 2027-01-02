-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-32.FileSymbols — plan 0.107 phase d, layer 1: THE LOWERING IS
-- SYMBOL-FAITHFUL. The symbols the lowered program defines and references are
-- exactly the abstract image's (`Once.CCC.Codegen.ImageSymbols`): one clause
-- per abstract instruction, each `refl` — its lowering is a concrete list, so
-- the file's symbol walk computes through it.
------------------------------------------------------------------------

module Once.CCC.Target.X86-32.FileSymbols where

import Data.Nat
import Data.String.Base
open import Data.List.Relation.Unary.Any using (there)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.List.Relation.Binary.Subset.Propositional.Properties using (++⁺ʳ)
open import Data.List using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Codegen.ImageSymbols using (instr-defs; instr-refs; adefs; arefs; part-refs; stack-refs)
open import Once.CCC.Target.X86-32.AbstractToX86-32 using (ropnd-of; reg-for; compile-abstract; compile-trace; fits-or-out; room-code; room-fits?; start-tail; part; heap-room; stack-room; heap-code; stack-code; room-code′; lower-code; lower-pick; sigop-code)
open import Data.List.Properties using (++-assoc)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
import Once.Target.X86-32.PhysReg
open Once.Target.X86-32.PhysReg using (edx; esi; esp)
open import Once.Target.SymbolFresh using (host-exhausted-symbol; alloc-record-symbol)
open import Once.CCC.Target.X86-32.File using (label-defs; refs; ref-syms)
open import Once.CCC.Target.X86-32.Syntax using (Program; Operand; reg; mem; imm; base+disp; mov; sub; cmp; jbe-fwd; call-sym; local-1)
import Once.CCC.Target.X86-32.Syntax
import Once.CCC.Target.X86-32.RegSigop as RSig
open import Once.CCC.Target.X86-32.RegSigop using (rsigop-x86-32)
open import Once.Arith.Machine.TwoAddr using (module TwoAddr)
open import Data.List using (map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
import Once.Arith.Machine.ReciprocalEach
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Once.SigOp.Info
open import Data.Sum using (_⊎_; inj₁; inj₂)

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
-- D637: a register SigOp's chain (`TwoAddr`) defines no label and references no symbol: its
-- instructions are movs, adds, subs, imuls (D763) and the trap over registers, words at registers and immediates
------------------------------------------------------------------------
private
  data NoSym : Operand → Set where
    ns-reg : ∀ r → NoSym (reg r)
    ns-at  : ∀ r k → NoSym (mem (base+disp r k))
    ns-imm : ∀ n → NoSym (imm n)

  Clean : Once.CCC.Target.X86-32.Syntax.Instr → Set
  Clean i = (∀ r → label-defs (i ∷ r) ≡ label-defs r) × (ref-syms i ≡ [])

  mov-clean : ∀ a b → NoSym a → NoSym b → Clean (mov a b)
  mov-clean _ _ (ns-reg _)   (ns-reg _)   = (λ _ → refl) , refl
  mov-clean _ _ (ns-reg _)   (ns-at _ _)  = (λ _ → refl) , refl
  mov-clean _ _ (ns-reg _)   (ns-imm _)   = (λ _ → refl) , refl
  mov-clean _ _ (ns-at _ _)  _            = (λ _ → refl) , refl
  mov-clean _ _ (ns-imm _)   _            = (λ _ → refl) , refl

  sub-clean : ∀ a b → NoSym a → NoSym b → Clean (sub a b)
  sub-clean _ _ (ns-reg _)   (ns-reg _)   = (λ _ → refl) , refl
  sub-clean _ _ (ns-reg _)   (ns-at _ _)  = (λ _ → refl) , refl
  sub-clean _ _ (ns-reg _)   (ns-imm _)   = (λ _ → refl) , refl
  sub-clean _ _ (ns-at _ _)  _            = (λ _ → refl) , refl
  sub-clean _ _ (ns-imm _)   _            = (λ _ → refl) , refl

  ropnd-ns : ∀ o → NoSym (ropnd-of o)
  ropnd-ns (ro-reg r)  = ns-reg _
  ropnd-ns (ro-at r k) = ns-at _ _
  ropnd-ns (ro-lit n)  = ns-imm _

  cmp-clean : ∀ t b → NoSym b → Clean (Once.CCC.Target.X86-32.Syntax.cmp (reg t) b)
  cmp-clean _ _ (ns-reg _)  = (λ _ → refl) , refl
  cmp-clean _ _ (ns-at _ _) = (λ _ → refl) , refl
  cmp-clean _ _ (ns-imm _)  = (λ _ → refl) , refl

  mul-clean : ∀ d a n → Clean (RSig.mulN d a n)
  mul-clean d a n = go (RSig.scaled n)
    where
      go : ∀ c → Clean (if c then RSig.scaleN3 d a n 0 else Once.CCC.Target.X86-32.Syntax.imul3 d a n)
      go true  = (λ _ → refl) , refl
      go false = (λ _ → refl) , refl

  div-clean : Once.Arith.Machine.ReciprocalEach.Each RSig.div-arch Clean
  div-clean = record
    { mr = λ _ _ → (λ _ → refl) , refl ; mn = λ _ _ → (λ _ → refl) , refl ; mh = λ _ → (λ _ → refl) , refl
    ; sb = λ _ _ → (λ _ → refl) , refl ; ad = λ _ _ _ → (λ _ → refl) , refl ; sr = λ _ _ → (λ _ → refl) , refl ; ml = mul-clean }

  each-clean : TwoAddr.Each RSig.arch NoSym Clean
  each-clean = record
    { qr = ns-reg ; qi = ns-imm
    ; pm = mov-clean ; pa = λ _ _ _ _ → (λ _ → refl) , refl ; ps = sub-clean ; pml = λ _ _ _ → (λ _ → refl) , refl
    ; par = λ _ _ _ → (λ _ → refl) , refl ; pan = λ _ _ _ → (λ _ → refl) , refl ; pmn = mul-clean ; psc = λ _ _ _ _ → (λ _ → refl) , refl ; prk = λ _ _ _ _ → (λ _ → refl) , refl
    ; pt = (λ _ → refl) , refl
    ; pdv = Once.Arith.Machine.ReciprocalEach.Only.divide-all RSig.div-arch Clean div-clean
    ; pcm = λ o t b q → cmp-clean t b q ∷ ((λ _ → refl) , refl) ∷ ((λ _ → refl) , refl) ∷ [] }

  chain-clean : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) as d → All Clean (rsigop-x86-32 si (map ropnd-of as) (reg-for d))
  chain-clean si as d =
    TwoAddr.Only.rsigop-all RSig.arch each-clean si _ _
      (Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.universal ropnd-ns as))

  defs-clean : ∀ (xs r : Program) → All Clean xs → label-defs (xs ++ r) ≡ label-defs r
  defs-clean []       r []       = refl
  defs-clean (i ∷ xs) r (c ∷ cs) = trans (proj₁ c (xs ++ r)) (defs-clean xs r cs)

  refs-clean : ∀ (xs r : Program) → All Clean xs → refs (xs ++ r) ≡ refs r
  refs-clean []       r []       = refl
  refs-clean (i ∷ xs) r (c ∷ cs) = cong₂ _++_ (proj₂ c) (refs-clean xs r cs)

-- plan 0.111 S2.4 (D770): a SigOp's call, after the move when external,
-- defines no label and names its symbol
private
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

-- (frame elision) a frame's adjustment, of any size, defines and references nothing
spAdj-defs : ∀ (f : Data.Nat.ℕ → Once.CCC.Target.X86-32.Syntax.Instr) → (∀ n r → label-defs (f n ∷ r) ≡ label-defs r)
           → ∀ k r → label-defs (Once.CCC.Target.X86-32.AbstractToX86-32.spAdj f k ++ r) ≡ label-defs r
spAdj-defs f h Data.Nat.zero    r = refl
spAdj-defs f h (Data.Nat.suc k) r = h (Data.Nat.suc k) r

spAdj-refs : ∀ (f : Data.Nat.ℕ → Once.CCC.Target.X86-32.Syntax.Instr) → (∀ n → ref-syms (f n) ≡ [])
           → ∀ k r → refs (Once.CCC.Target.X86-32.AbstractToX86-32.spAdj f k ++ r) ≡ refs r
spAdj-refs f h Data.Nat.zero    r = refl
spAdj-refs f h (Data.Nat.suc k) r = cong (_++ refs r) (h (Data.Nat.suc k))

-- (plan 0.159 C4) a fresh block's room with words pushed (`top-code`: its code or the call) defines no label and calls the Host
top-defs : ∀ (c : Bool) k (x r : Program)
         → label-defs ((part c (mov (reg edx) (reg esi) ∷ sub (reg edx) (reg esp) ∷ sub (reg edx) (imm 1)
             ∷ cmp (reg edx) (imm k) ∷ jbe-fwd ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []) ++ x) ++ r) ≡ label-defs (x ++ r)
top-defs true  k x r = refl
top-defs false k x r = refl

top-refs : ∀ (c : Bool) k (x r : Program)
         → refs ((part c (mov (reg edx) (reg esi) ∷ sub (reg edx) (reg esp) ∷ sub (reg edx) (imm 1)
             ∷ cmp (reg edx) (imm k) ∷ jbe-fwd ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []) ++ x) ++ r) ⊆ alloc-record-symbol ∷ host-exhausted-symbol ∷ refs (x ++ r)
top-refs true  k x r = λ m → there m
top-refs false k x r = λ m → m

top-defs0 : ∀ (c : Bool) k (r : Program) → label-defs (part c (mov (reg edx) (reg esi) ∷ sub (reg edx) (reg esp) ∷ sub (reg edx) (imm 1)
             ∷ cmp (reg edx) (imm k) ∷ jbe-fwd ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []) ++ r) ≡ label-defs r
top-defs0 true  k r = refl
top-defs0 false k r = refl

top-refs0 : ∀ (c : Bool) k (r : Program) → refs (part c (mov (reg edx) (reg esi) ∷ sub (reg edx) (reg esp) ∷ sub (reg edx) (imm 1)
             ∷ cmp (reg edx) (imm k) ∷ jbe-fwd ∷ call-sym host-exhausted-symbol ∷ local-1 ∷ []) ++ r) ⊆ alloc-record-symbol ∷ host-exhausted-symbol ∷ refs r
top-refs0 true  k r = λ m → there m
top-refs0 false k r = λ m → m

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
defs-step (instr-reg-op out-z) r = refl
defs-step (instr-reg-op (r-dead _)) r = refl
defs-step (instr-reg-op (r-bit _)) r = refl
defs-step (instr-reg-op (r-sigop si as d)) r = defs-clean _ r (chain-clean si as d)
defs-step (instr-ctrl (c-branch-reg (cd-tag _) true n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-tag _) false n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-reg _)) z n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-at _ _)) z n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-lit _)) z n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-mem _ _) true n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-mem _ _) false n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-zf _) true n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-zf _) false n)) r = refl
defs-step (instr-ctrl (c-label n)) r = refl
defs-step (instr-ctrl (c-jmp n)) r = refl
defs-step (instr-ctrl (c-branch-tag-zero n)) r = refl
defs-step (instr-ctrl (c-entry e b)) r = cong (_ ∷_) (spAdj-defs (λ n → Once.CCC.Target.X86-32.Syntax.sub (reg Once.Target.X86-32.PhysReg.esp) (imm n)) (λ _ _ → refl) (b Data.Nat.* Once.CCC.Target.X86-32.Syntax.slot-size) r)
defs-step (instr-ctrl (c-ret b)) r = trans (cong label-defs (++-assoc (Once.CCC.Target.X86-32.AbstractToX86-32.spAdj (λ n → Once.CCC.Target.X86-32.Syntax.add (reg Once.Target.X86-32.PhysReg.esp) (imm n)) (b Data.Nat.* Once.CCC.Target.X86-32.Syntax.slot-size)) (Once.CCC.Target.X86-32.Syntax.ret ∷ []) r)) (spAdj-defs (λ n → Once.CCC.Target.X86-32.Syntax.add (reg Once.Target.X86-32.PhysReg.esp) (imm n)) (λ _ _ → refl) (b Data.Nat.* Once.CCC.Target.X86-32.Syntax.slot-size) (Once.CCC.Target.X86-32.Syntax.ret ∷ r))
defs-step (instr-ctrl (c-call-fn f)) r = refl
defs-step (instr-ctrl (c-start b rsv)) r = fo-defs (room-fits? (rsv Data.Nat.+ b)) (rsv Data.Nat.+ b) (start-tail b rsv) r
defs-step (instr-ctrl c-leave) r = refl
defs-step (instr-ctrl (c-push _)) r = refl
defs-step (instr-ctrl (c-pop _)) r = refl
defs-step (instr-ctrl (c-push-at _ _)) r = refl
defs-step (instr-ctrl (c-keep _)) r = refl
defs-step (instr-ctrl (c-call-top _)) r = refl
defs-step (instr-list (l-take _ _)) r = refl
defs-step (instr-list (l-give _ _)) r = refl
defs-step (instr-list (l-bump _ _)) r = refl
defs-step (instr-list (l-bumpt d n)) r = top-defs (room-fits? n) _ _ r
defs-step (instr-list l-fits) r = refl
defs-step (instr-list (l-room n)) r = top-defs0 (room-fits? n) _ r
defs-step (instr-list (l-link _ _)) r = refl
defs-step (instr-list (l-next _ _)) r = refl

≡⇒⊆ : ∀ {xs ys : Data.List.List Data.String.Base.String} → xs ≡ ys → xs ⊆ ys
≡⇒⊆ refl m = m

refs-step : ∀ (i : AbstractInstr) (r : Program)
          → refs (compile-abstract i ++ r) ⊆ instr-refs i ++ refs r
refs-step (instr-load (s-reg _) _) r = λ m → m
refs-step (instr-load (s-word (p-slot _)) _) r = λ m → m
refs-step (instr-load (s-word (p-at _ _)) _) r = λ m → m
refs-step (instr-load (s-word (p-rec _)) _) r = λ m → m
refs-step (instr-load (s-addr-slot _) _) r = λ m → m
refs-step (instr-load (s-addr-at _ _) _) r = λ m → m
refs-step (instr-load (s-tag _) _) r = λ m → m
refs-step (instr-load (s-const fits-int _) _) r = λ m → m
refs-step (instr-load (s-const fits-float _) _) r = λ m → m
refs-step (instr-load (s-code _) _) r = λ m → m
refs-step (instr-store _ (p-slot _)) r = λ m → m
refs-step (instr-store _ (p-at _ _)) r = λ m → m
refs-step (instr-store _ (p-rec _)) r = λ m → m
refs-step (instr-free-heap k) r = λ m → m
refs-step (instr-free-chain k _ _) r = λ m → m
refs-step (instr-room q) r = ≡⇒⊆ (room-refs (Room.room-h q) (Room.room-s q) r)
refs-step instr-call-closure r = λ m → m
refs-step (instr-sigop si) r = ≡⇒⊆ (sigop-refs (Once.SigOp.Info.sigop-owner (Once.SigOp.Info.SigOpInfo.sem si)) _ _ r)
refs-step instr-save-closure-reg r = λ m → m
refs-step (instr-alloc-heap ar k) r = λ m → m
refs-step (instr-reg-op out-nz) r = λ m → m
refs-step (instr-reg-op out-z) r = λ m → m
refs-step (instr-reg-op (r-dead _)) r = λ m → m
refs-step (instr-reg-op (r-bit _)) r = λ m → m
refs-step (instr-reg-op (r-sigop si as d)) r = ≡⇒⊆ (refs-clean _ r (chain-clean si as d))
refs-step (instr-ctrl (c-branch-reg (cd-tag _) true n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-tag _) false n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-reg _)) z n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-at _ _)) z n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-lit _)) z n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-mem _ _) true n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-mem _ _) false n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-zf _) true n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-zf _) false n)) r = λ m → m
refs-step (instr-ctrl (c-label n)) r = λ m → m
refs-step (instr-ctrl (c-jmp n)) r = λ m → m
refs-step (instr-ctrl (c-branch-tag-zero n)) r = λ m → m
refs-step (instr-ctrl (c-entry e b)) r = ≡⇒⊆ (spAdj-refs (λ n → Once.CCC.Target.X86-32.Syntax.sub (reg Once.Target.X86-32.PhysReg.esp) (imm n)) (λ _ → refl) (b Data.Nat.* Once.CCC.Target.X86-32.Syntax.slot-size) r)
refs-step (instr-ctrl (c-ret b)) r = ≡⇒⊆ (trans (cong refs (++-assoc (Once.CCC.Target.X86-32.AbstractToX86-32.spAdj (λ n → Once.CCC.Target.X86-32.Syntax.add (reg Once.Target.X86-32.PhysReg.esp) (imm n)) (b Data.Nat.* Once.CCC.Target.X86-32.Syntax.slot-size)) (Once.CCC.Target.X86-32.Syntax.ret ∷ []) r)) (spAdj-refs (λ n → Once.CCC.Target.X86-32.Syntax.add (reg Once.Target.X86-32.PhysReg.esp) (imm n)) (λ _ → refl) (b Data.Nat.* Once.CCC.Target.X86-32.Syntax.slot-size) (Once.CCC.Target.X86-32.Syntax.ret ∷ r)))
refs-step (instr-ctrl (c-call-fn f)) r = λ m → m
refs-step (instr-ctrl (c-start b rsv)) r = ≡⇒⊆ (fo-refs (room-fits? (rsv Data.Nat.+ b)) (rsv Data.Nat.+ b) (start-tail b rsv) r)
refs-step (instr-ctrl c-leave) r = λ m → m
refs-step (instr-ctrl (c-push _)) r = λ m → m
refs-step (instr-ctrl (c-pop _)) r = λ m → m
refs-step (instr-ctrl (c-push-at _ _)) r = λ m → m
refs-step (instr-ctrl (c-keep _)) r = λ m → m
refs-step (instr-ctrl (c-call-top _)) r = λ m → m
refs-step (instr-list (l-take _ _)) r = λ m → m
refs-step (instr-list (l-give _ _)) r = λ m → m
refs-step (instr-list (l-bump _ _)) r = λ m → m
refs-step (instr-list (l-bumpt d n)) r = top-refs (room-fits? n) _ _ r
refs-step (instr-list l-fits) r = λ m → m
refs-step (instr-list (l-room n)) r = top-refs0 (room-fits? n) _ r
refs-step (instr-list (l-link _ _)) r = λ m → m
refs-step (instr-list (l-next _ _)) r = λ m → m

defs-lower : ∀ (t : AbstractTrace) → label-defs (compile-trace t) ≡ adefs t
defs-lower []       = refl
defs-lower (i ∷ is) = trans (defs-step i (compile-trace is)) (cong (instr-defs i ++_) (defs-lower is))

-- (D814, as x86-64's) the code's names a sublist of the image's: a room no word count fits loads the record too
refs-lower : ∀ (t : AbstractTrace) → refs (compile-trace t) ⊆ arefs t
refs-lower []       = λ m → m
refs-lower (i ∷ is) = λ m → ++⁺ʳ (instr-refs i) (refs-lower is) (refs-step i (compile-trace is) m)
