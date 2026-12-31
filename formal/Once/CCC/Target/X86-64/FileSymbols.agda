-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Target.X86-64.FileSymbols — plan 0.107 phase d, layer 1: THE LOWERING IS
-- SYMBOL-FAITHFUL. The symbols the lowered program defines and references are
-- exactly the abstract image's (`Once.CCC.Codegen.ImageSymbols`): one clause
-- per abstract instruction, each `refl` — its lowering is a concrete list, so
-- the file's symbol walk computes through it.
------------------------------------------------------------------------

module Once.CCC.Target.X86-64.FileSymbols where

import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Codegen.ImageSymbols using (instr-defs; instr-refs; adefs; arefs; part-refs; stack-refs)
open import Once.CCC.Target.X86-64.AbstractToX86 using (ropnd-of; reg-for; compile-abstract; compile-trace; heap-code; stack-code; room-code; lower-code; sigop-code)
open import Data.List.Properties using (++-assoc)
open import Once.CCC.Target.X86-64.File using (label-defs; refs; ref-syms)
open import Once.CCC.Target.X86-64.Syntax using (Program; Operand; reg; mem; imm; base+disp; mov)
import Once.CCC.Target.X86-64.Syntax
import Once.Spec.Word
import Once.CCC.Target.X86-64.RegSigop as RSig
import Once.Target.X86-64.PhysReg
import Once.Arith.Machine.ReciprocalEach
open import Once.CCC.Target.X86-64.RegSigop using (rsigop-x86)
open import Once.Arith.Machine.TwoAddr using (module TwoAddr)
open import Data.List using (map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Any using (there)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
import Data.List.Membership.Propositional.Properties
import Data.Sum.Base
open import Data.String using (String)
open import Data.List using (List)
open import Once.Target.SymbolFresh using (alloc-record-symbol)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Once.SigOp.Info
open import Data.Sum using (_⊎_; inj₁; inj₂)

-- D488 (a3): a check's two parts define nothing; each reads the record, then may call
private
  hc-defs : ∀ (h : Data.Nat.ℕ) (r : Program) → label-defs (heap-code h ++ r) ≡ label-defs r
  hc-defs Data.Nat.zero    r = refl
  hc-defs (Data.Nat.suc _) r = refl
  sc-defs : ∀ (k : Data.Nat.ℕ) (r : Program) → label-defs (stack-code k ++ r) ≡ label-defs r
  sc-defs Data.Nat.zero    r = refl
  sc-defs (Data.Nat.suc _) r = refl
  hc-refs : ∀ (h : Data.Nat.ℕ) (r : Program) → refs (heap-code h ++ r) ≡ part-refs h ++ refs r
  hc-refs Data.Nat.zero    r = refl
  hc-refs (Data.Nat.suc _) r = refl
  sc-refs : ∀ (k : Data.Nat.ℕ) (r : Program) → refs (stack-code k ++ r) ≡ part-refs k ++ refs r
  sc-refs Data.Nat.zero    r = refl
  sc-refs (Data.Nat.suc _) r = refl
  room-defs : ∀ (h k : Data.Nat.ℕ) (r : Program) → label-defs (room-code h k ++ r) ≡ label-defs r
  room-defs h Data.Nat.zero    r = hc-defs h r
  room-defs h (Data.Nat.suc k) r =
    trans (cong label-defs (++-assoc (lower-code h (Data.Nat.suc k)) (heap-code h) r)) (hc-defs h r)
  room-refs : ∀ (h k : Data.Nat.ℕ) (r : Program)
            → refs (room-code h k ++ r) ≡ (stack-refs k ++ part-refs h) ++ refs r
  room-refs h Data.Nat.zero    r = hc-refs h r
  room-refs h (Data.Nat.suc k) r =
    trans (cong refs (++-assoc (lower-code h (Data.Nat.suc k)) (heap-code h) r))
          (cong (λ x → stack-refs (Data.Nat.suc k) Data.List.++ x) (hc-refs h r))

------------------------------------------------------------------------
-- D636: a register SigOp's chain (`TwoAddr`) defines no label and references no symbol: its
-- instructions are movs, adds, subs and the trap over registers, words at registers and immediates
------------------------------------------------------------------------
private
  data NoSym : Operand → Set where
    ns-reg : ∀ r → NoSym (reg r)
    ns-at  : ∀ r k → NoSym (mem (base+disp r k))
    ns-imm : ∀ n → NoSym (imm n)

  Clean : Once.CCC.Target.X86-64.Syntax.Instr → Set
  Clean i = (∀ r → label-defs (i ∷ r) ≡ label-defs r) × (ref-syms i ≡ [])

  mov-clean : ∀ a b → NoSym a → NoSym b → Clean (mov a b)
  mov-clean _ _ (ns-reg _)   (ns-reg _)   = (λ _ → refl) , refl
  mov-clean _ _ (ns-reg _)   (ns-at _ _)  = (λ _ → refl) , refl
  mov-clean _ _ (ns-reg _)   (ns-imm _)   = (λ _ → refl) , refl
  mov-clean _ _ (ns-at _ _)  _            = (λ _ → refl) , refl
  mov-clean _ _ (ns-imm _)   _            = (λ _ → refl) , refl

  ropnd-ns : ∀ o → NoSym (ropnd-of o)
  ropnd-ns (ro-reg r)  = ns-reg _
  ropnd-ns (ro-at r k) = ns-at _ _
  ropnd-ns (ro-lit n)  = ns-imm _

  cmp-clean : ∀ t b → NoSym b → Clean (Once.CCC.Target.X86-64.Syntax.cmp (reg t) b)
  cmp-clean _ _ (ns-reg _)  = (λ _ → refl) , refl
  cmp-clean _ _ (ns-at _ _) = (λ _ → refl) , refl
  cmp-clean _ _ (ns-imm _)  = (λ _ → refl) , refl

  mul-clean : ∀ d a n → Clean (RSig.mulN d a n)
  mul-clean d a n = go (RSig.scaled n)
    where
      go : ∀ c → Clean (if c then RSig.scaleN3 d a n 0 else Once.CCC.Target.X86-64.Syntax.imul3 d a n)
      go true  = (λ _ → refl) , refl
      go false = (λ _ → refl) , refl

  div-clean : Once.Arith.Machine.ReciprocalEach.Each RSig.div-arch Clean
  div-clean = record
    { mr = λ _ _ → (λ _ → refl) , refl ; mn = λ _ _ → (λ _ → refl) , refl ; mh = λ _ → (λ _ → refl) , refl
    ; sb = λ _ _ → (λ _ → refl) , refl ; ad = λ _ _ _ → (λ _ → refl) , refl ; sr = λ _ _ → (λ _ → refl) , refl ; ml = mul-clean }

  each-clean : TwoAddr.Each RSig.arch NoSym Clean
  each-clean = record
    { qr = ns-reg ; qi = ns-imm
    ; pm = mov-clean ; pa = λ _ _ _ _ → (λ _ → refl) , refl ; ps = λ _ _ _ _ → (λ _ → refl) , refl ; pml = λ _ _ _ → (λ _ → refl) , refl
    ; par = λ _ _ _ → (λ _ → refl) , refl ; pan = λ _ _ _ → (λ _ → refl) , refl ; pmn = mul-clean ; psc = λ _ _ _ _ → (λ _ → refl) , refl ; prk = λ _ _ _ _ → (λ _ → refl) , refl
    ; pt = (λ _ → refl) , refl
    ; pdv = Once.Arith.Machine.ReciprocalEach.Only.divide-all RSig.div-arch Clean div-clean
    ; pcm = λ o t b q → cmp-clean t b q ∷ ((λ _ → refl) , refl) ∷ ((λ _ → refl) , refl) ∷ [] }

  chain-clean : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B) as d → All Clean (rsigop-x86 si (map ropnd-of as) (reg-for d))
  chain-clean si as d =
    TwoAddr.Only.rsigop-all RSig.arch each-clean si _ _
      (Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.universal ropnd-ns as))

  defs-clean : ∀ (xs r : Program) → All Clean xs → label-defs (xs ++ r) ≡ label-defs r
  defs-clean []       r []       = refl
  defs-clean (i ∷ xs) r (c ∷ cs) = trans (proj₁ c (xs ++ r)) (defs-clean xs r cs)

  refs-clean : ∀ (xs r : Program) → All Clean xs → refs (xs ++ r) ≡ refs r
  refs-clean []       r []       = refl
  refs-clean (i ∷ xs) r (c ∷ cs) = cong₂ _++_ (proj₂ c) (refs-clean xs r cs)

-- plan 0.111 S2.4 (D769): a SigOp's call, after the move when external,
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
spAdj-defs : ∀ (f : Data.Nat.ℕ → Once.CCC.Target.X86-64.Syntax.Instr) → (∀ n r → label-defs (f n ∷ r) ≡ label-defs r)
           → ∀ k r → label-defs (Once.CCC.Target.X86-64.AbstractToX86.spAdj f k ++ r) ≡ label-defs r
spAdj-defs f h Data.Nat.zero    r = refl
spAdj-defs f h (Data.Nat.suc k) r = h (Data.Nat.suc k) r

spAdj-refs : ∀ (f : Data.Nat.ℕ → Once.CCC.Target.X86-64.Syntax.Instr) → (∀ n → ref-syms (f n) ≡ [])
           → ∀ k r → refs (Once.CCC.Target.X86-64.AbstractToX86.spAdj f k ++ r) ≡ refs r
spAdj-refs f h Data.Nat.zero    r = refl
spAdj-refs f h (Data.Nat.suc k) r = cong (_++ refs r) (h (Data.Nat.suc k))

defs-step : ∀ (i : AbstractInstr) (r : Program)
          → label-defs (compile-abstract i ++ r) ≡ instr-defs i ++ label-defs r
defs-step (instr-load (s-reg _) _) r = refl
defs-step (instr-load (s-word (p-slot _)) _) r = refl
defs-step (instr-load (s-word (p-at _ _)) _) r = refl
defs-step (instr-load (s-word (p-rec _)) _) r = refl
defs-step (instr-load (s-addr-slot _) _) r = refl
defs-step (instr-load (s-addr-at _ _) _) r = refl
defs-step (instr-load (s-tag _) _) r = refl
defs-step (instr-load (s-const fits-int n) d) r = cw (Once.Spec.Word.Width.fromℤ 64 n Data.Nat.≡ᵇ 0)
  where -- (D812: the word 0 by `clr`, either way no label)
        cw : ∀ b → label-defs ((if b then Once.CCC.Target.X86-64.Syntax.clr (reg-for d) else mov (reg (reg-for d)) (imm (Once.Spec.Word.Width.fromℤ 64 n))) ∷ r) ≡ label-defs r
        cw true  = refl
        cw false = refl
defs-step (instr-load (s-const fits-float _) _) r = refl
defs-step (instr-load (s-code _) _) r = refl
defs-step (instr-store _ (p-slot _)) r = refl
defs-step (instr-store _ (p-at _ _)) r = refl
defs-step (instr-store _ (p-rec _)) r = refl
defs-step (instr-free-heap k) r = refl
defs-step (instr-free-chain k cf cl) r = refl
defs-step (instr-room q) r = room-defs (Room.room-h q) (Room.room-s q) r
defs-step instr-call-closure r = refl
defs-step (instr-list (l-take _ _)) r = refl
defs-step (instr-list (l-give _ _)) r = refl
defs-step (instr-list (l-bump _ _)) r = refl
defs-step (instr-list (l-bumpt _ _)) r = refl
defs-step (instr-list (l-fits)) r = refl
defs-step (instr-list (l-room _)) r = refl
defs-step (instr-list (l-link q h)) r = go (h Data.Nat.≡ᵇ Once.CCC.Target.X86-64.AbstractToX86.head-reg-word)
  where go : ∀ b → label-defs (Once.CCC.Target.X86-64.AbstractToX86.linkCode (Once.CCC.Target.X86-64.AbstractToX86.recOf b h)
                                (Once.CCC.Target.X86-64.AbstractToX86.place-of (p-at q free-link)) ++ r) ≡ label-defs r
        go true  = refl
        go false = refl
defs-step (instr-list (l-next q h)) r = go (h Data.Nat.≡ᵇ Once.CCC.Target.X86-64.AbstractToX86.head-reg-word)
  where go : ∀ b → label-defs (Once.CCC.Target.X86-64.AbstractToX86.nextCode (Once.CCC.Target.X86-64.AbstractToX86.place-of (p-at q free-link))
                                (Once.CCC.Target.X86-64.AbstractToX86.recOf b h) ++ r) ≡ label-defs r
        go true  = refl
        go false = refl
defs-step (instr-ctrl (c-push _)) r = refl
defs-step (instr-ctrl (c-pop _)) r = refl
defs-step (instr-ctrl (c-push-at _ _)) r = refl
defs-step (instr-ctrl (c-keep _)) r = refl
defs-step (instr-ctrl (c-call-top _)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-mem _ _) true _)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-mem _ _) false _)) r = refl
defs-step (instr-sigop si) r = sigop-defs (Once.SigOp.Info.sigop-owner (Once.SigOp.Info.SigOpInfo.sem si)) _ _ r
defs-step instr-save-closure-reg r = refl
defs-step (instr-alloc-heap ar k) r = refl
defs-step (instr-reg-op out-nz) r = refl
defs-step (instr-reg-op out-z) r = refl
defs-step (instr-reg-op (r-dead d₀)) r = refl
defs-step (instr-reg-op (r-bit d₀)) r = refl
defs-step (instr-reg-op (r-sigop si as d)) r = defs-clean _ r (chain-clean si as d)
defs-step (instr-ctrl (c-branch-reg (cd-tag _) true n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-tag _) false n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-reg _)) z n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-at _ _)) z n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-lit _)) z n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-zf _) true n)) r = refl
defs-step (instr-ctrl (c-branch-reg (cd-zf _) false n)) r = refl
defs-step (instr-ctrl (c-label n)) r = refl
defs-step (instr-ctrl (c-jmp n)) r = refl
defs-step (instr-ctrl (c-branch-tag-zero n)) r = refl
defs-step (instr-ctrl (c-entry e b)) r = cong (_ ∷_) (spAdj-defs (λ n → Once.CCC.Target.X86-64.Syntax.sub (reg Once.Target.X86-64.PhysReg.rsp) (imm n)) (λ _ _ → refl) (b Data.Nat.* Once.CCC.Target.X86-64.Syntax.slot-size) r)
defs-step (instr-ctrl (c-ret b)) r = trans (cong label-defs (++-assoc (Once.CCC.Target.X86-64.AbstractToX86.spAdj (λ n → Once.CCC.Target.X86-64.Syntax.add (reg Once.Target.X86-64.PhysReg.rsp) (imm n)) (b Data.Nat.* Once.CCC.Target.X86-64.Syntax.slot-size)) (Once.CCC.Target.X86-64.Syntax.ret ∷ []) r)) (spAdj-defs (λ n → Once.CCC.Target.X86-64.Syntax.add (reg Once.Target.X86-64.PhysReg.rsp) (imm n)) (λ _ _ → refl) (b Data.Nat.* Once.CCC.Target.X86-64.Syntax.slot-size) (Once.CCC.Target.X86-64.Syntax.ret ∷ r))
defs-step (instr-ctrl (c-call-fn f)) r = refl
defs-step (instr-ctrl (c-start b rsv)) r = refl
defs-step (instr-ctrl c-leave) r = refl

-- ★ D813: x86-64's code names the record's symbol where the generic image does, but where the record's word is in
-- `%r14` (`AbstractToX86.recOf`): a sublist of the image's (the file defines the symbol either way, `CoreFileWF.X86-64`)
≡⇒⊆ : ∀ {xs ys : List String} → xs ≡ ys → xs ⊆ ys
≡⇒⊆ refl m = m

++-mono-r : ∀ (zs : List String) {xs ys : List String} → xs ⊆ ys → zs ++ xs ⊆ zs ++ ys
++-mono-r zs h m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ zs m)
  where by : ∀ {x} → (x ∈ zs) Data.Sum.Base.⊎ (x ∈ _) → x ∈ zs ++ _
        by (Data.Sum.Base.inj₁ a) = Data.List.Membership.Propositional.Properties.∈-++⁺ˡ a
        by (Data.Sum.Base.inj₂ b) = Data.List.Membership.Propositional.Properties.∈-++⁺ʳ zs (h b)

rec-load-refs : ∀ k d r → refs (compile-abstract (instr-load (s-word (p-rec k)) d) ++ r) ⊆ instr-refs (instr-load (s-word (p-rec k)) d) ++ refs r
rec-load-refs k d r = go (k Data.Nat.≡ᵇ Once.CCC.Target.X86-64.AbstractToX86.head-reg-word)
  where go : ∀ b → refs (mov (reg (reg-for d)) (Once.CCC.Target.X86-64.AbstractToX86.recOf b k) ∷ r) ⊆ alloc-record-symbol ∷ refs r
        go true  m = there m
        go false m = m

rec-store-refs : ∀ k d r → refs (compile-abstract (instr-store d (p-rec k)) ++ r) ⊆ instr-refs (instr-store d (p-rec k)) ++ refs r
rec-store-refs k d r = go (k Data.Nat.≡ᵇ Once.CCC.Target.X86-64.AbstractToX86.head-reg-word)
  where go : ∀ b → refs (mov (Once.CCC.Target.X86-64.AbstractToX86.recOf b k) (reg (reg-for d)) ∷ r) ⊆ alloc-record-symbol ∷ refs r
        go true  m = there m
        go false m = m

link-refs : ∀ q h r → refs (compile-abstract (instr-list (l-link q h)) ++ r) ⊆ instr-refs (instr-list (l-link q h)) ++ refs r
link-refs q h r = go (h Data.Nat.≡ᵇ Once.CCC.Target.X86-64.AbstractToX86.head-reg-word)
  where go : ∀ b → refs (Once.CCC.Target.X86-64.AbstractToX86.linkCode (Once.CCC.Target.X86-64.AbstractToX86.recOf b h)
                          (Once.CCC.Target.X86-64.AbstractToX86.place-of (p-at q free-link)) ++ r) ⊆ alloc-record-symbol ∷ refs r
        go true  m = there m
        go false m = m

next-refs : ∀ q h r → refs (compile-abstract (instr-list (l-next q h)) ++ r) ⊆ instr-refs (instr-list (l-next q h)) ++ refs r
next-refs q h r = go (h Data.Nat.≡ᵇ Once.CCC.Target.X86-64.AbstractToX86.head-reg-word)
  where go : ∀ b → refs (Once.CCC.Target.X86-64.AbstractToX86.nextCode (Once.CCC.Target.X86-64.AbstractToX86.place-of (p-at q free-link))
                          (Once.CCC.Target.X86-64.AbstractToX86.recOf b h) ++ r) ⊆ alloc-record-symbol ∷ refs r
        go true  m = there m
        go false m = m

refs-step : ∀ (i : AbstractInstr) (r : Program)
          → refs (compile-abstract i ++ r) ⊆ instr-refs i ++ refs r
refs-step (instr-load (s-reg _) _) r = λ m → m
refs-step (instr-load (s-word (p-slot _)) _) r = λ m → m
refs-step (instr-load (s-word (p-at _ _)) _) r = λ m → m
refs-step (instr-load (s-word (p-rec k)) d) r = rec-load-refs k d r
refs-step (instr-load (s-addr-slot _) _) r = λ m → m
refs-step (instr-load (s-addr-at _ _) _) r = λ m → m
refs-step (instr-load (s-tag _) _) r = λ m → m
refs-step (instr-load (s-const fits-int n) d) r = ≡⇒⊆ (cw (Once.Spec.Word.Width.fromℤ 64 n Data.Nat.≡ᵇ 0))
  where cw : ∀ b → refs ((if b then Once.CCC.Target.X86-64.Syntax.clr (reg-for d) else mov (reg (reg-for d)) (imm (Once.Spec.Word.Width.fromℤ 64 n))) ∷ r) ≡ refs r
        cw true  = refl
        cw false = refl
refs-step (instr-load (s-const fits-float _) _) r = λ m → m
refs-step (instr-load (s-code _) _) r = λ m → m
refs-step (instr-store _ (p-slot _)) r = λ m → m
refs-step (instr-store _ (p-at _ _)) r = λ m → m
refs-step (instr-store d (p-rec k)) r = rec-store-refs k d r
refs-step (instr-free-heap k) r = λ m → m
refs-step (instr-free-chain k cf cl) r = λ m → m
refs-step (instr-room q) r = ≡⇒⊆ (room-refs (Room.room-h q) (Room.room-s q) r)
refs-step instr-call-closure r = λ m → m
refs-step (instr-list (l-take _ _)) r = λ m → m
refs-step (instr-list (l-give _ _)) r = λ m → m
refs-step (instr-list (l-bump _ _)) r = λ m → m
refs-step (instr-list (l-bumpt _ _)) r = λ m → there m
refs-step (instr-list (l-fits)) r = λ m → m
refs-step (instr-list (l-room _)) r = λ m → there m
refs-step (instr-list (l-link q h)) r = link-refs q h r
refs-step (instr-list (l-next q h)) r = next-refs q h r
refs-step (instr-ctrl (c-push _)) r = λ m → m
refs-step (instr-ctrl (c-pop _)) r = λ m → m
refs-step (instr-ctrl (c-push-at _ _)) r = λ m → m
refs-step (instr-ctrl (c-keep _)) r = λ m → m
refs-step (instr-ctrl (c-call-top _)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-mem _ _) true _)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-mem _ _) false _)) r = λ m → m
refs-step (instr-sigop si) r = ≡⇒⊆ (sigop-refs (Once.SigOp.Info.sigop-owner (Once.SigOp.Info.SigOpInfo.sem si)) _ _ r)
refs-step instr-save-closure-reg r = λ m → m
refs-step (instr-alloc-heap ar k) r = λ m → m
refs-step (instr-reg-op out-nz) r = λ m → m
refs-step (instr-reg-op out-z) r = λ m → m
refs-step (instr-reg-op (r-dead d₀)) r = λ m → m
refs-step (instr-reg-op (r-bit d₀)) r = λ m → m
refs-step (instr-reg-op (r-sigop si as d)) r = ≡⇒⊆ (refs-clean _ r (chain-clean si as d))
refs-step (instr-ctrl (c-branch-reg (cd-tag _) true n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-tag _) false n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-reg _)) z n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-at _ _)) z n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-cmp o _ (ro-lit _)) z n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-zf _) true n)) r = λ m → m
refs-step (instr-ctrl (c-branch-reg (cd-zf _) false n)) r = λ m → m
refs-step (instr-ctrl (c-label n)) r = λ m → m
refs-step (instr-ctrl (c-jmp n)) r = λ m → m
refs-step (instr-ctrl (c-branch-tag-zero n)) r = λ m → m
refs-step (instr-ctrl (c-entry e b)) r = ≡⇒⊆ (spAdj-refs (λ n → Once.CCC.Target.X86-64.Syntax.sub (reg Once.Target.X86-64.PhysReg.rsp) (imm n)) (λ _ → refl) (b Data.Nat.* Once.CCC.Target.X86-64.Syntax.slot-size) r)
refs-step (instr-ctrl (c-ret b)) r = ≡⇒⊆ (trans (cong refs (++-assoc (Once.CCC.Target.X86-64.AbstractToX86.spAdj (λ n → Once.CCC.Target.X86-64.Syntax.add (reg Once.Target.X86-64.PhysReg.rsp) (imm n)) (b Data.Nat.* Once.CCC.Target.X86-64.Syntax.slot-size)) (Once.CCC.Target.X86-64.Syntax.ret ∷ []) r)) (spAdj-refs (λ n → Once.CCC.Target.X86-64.Syntax.add (reg Once.Target.X86-64.PhysReg.rsp) (imm n)) (λ _ → refl) (b Data.Nat.* Once.CCC.Target.X86-64.Syntax.slot-size) (Once.CCC.Target.X86-64.Syntax.ret ∷ r)))
refs-step (instr-ctrl (c-call-fn f)) r = λ m → m
refs-step (instr-ctrl (c-start b rsv)) r = λ m → m
refs-step (instr-ctrl c-leave) r = λ m → m

defs-lower : ∀ (t : AbstractTrace) → label-defs (compile-trace t) ≡ adefs t
defs-lower []       = refl
defs-lower (i ∷ is) = trans (defs-step i (compile-trace is)) (cong (instr-defs i ++_) (defs-lower is))

refs-lower : ∀ (t : AbstractTrace) → refs (compile-trace t) ⊆ arefs t
refs-lower []       = λ m → m
refs-lower (i ∷ is) = λ m → ++-mono-r (instr-refs i) (refs-lower is) (refs-step i (compile-trace is) m)
