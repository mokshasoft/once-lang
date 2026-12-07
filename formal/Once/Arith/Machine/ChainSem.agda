-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ChainSem — D643 (plan 0.159): what a CHAIN (`Arith.Machine.Chain`) computes.
-- `chainW lv c` is the chain on words: its first operand, then each `+`/`−` in turn, at the
-- target's width (`Once.Spec.Word`'s `⊕`/`⊖`, as `block-semM`'s). An operand is the input word
-- `lv i` or the literal. ★ `chain-sound`: a body's chain computes the body (`block-semM`) on an
-- argument whose `Int` leaf `p` is word `flat-off p`. Arch-generic: each arch proves its lowering
-- leaves `chainW` in the answer's register, and this gives that it is the SigOp's answer.
------------------------------------------------------------------------

module Once.Arith.Machine.ChainSem where

open import Data.Nat using (ℕ; _<ᵇ_)
open import Data.Integer using (+_; -[1+_])
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; trans)
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.Shape using (Path; flat-off)
open import Once.Arith.Machine.IR
  using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp; shape-as-type)
open import Once.Arith.Machine.Chain
  using (Chain; chain; COp; cadd; csub; Leaf; lword; limm; leafOf; snoc; leafChain; chainOf)
open import Once.Arith.SigOp.BlockSem using (block-semM; readLeafM)
import Once.Spec.Word as OnceWord
open import Once.Spec.Numerics using (TargetNum)
import Once.IR.Semantics.Value OnceWord.Carrier OnceWord.Carrier as M

module _ (tn : TargetNum) where
  module W = OnceWord.Width (TargetNum.int-bits tn)

  Word = OnceWord.Carrier

  leafW : (ℕ → Word) → Leaf → Word
  leafW lv (lword i) = lv i
  leafW lv (limm n)  = W.fromℤ (+ n)

  opW : COp → Word → Word → Word
  opW cadd = W._⊕_
  opW csub = W._⊖_

  -- the ops, in turn, on the word so far
  restW : (ℕ → Word) → Word → List (COp × Leaf) → Word
  restW lv acc []             = acc
  restW lv acc ((o , l) ∷ os) = restW lv (opW o acc (leafW lv l)) os

  -- ★ the chain on words
  chainW : (ℕ → Word) → Chain → Word
  chainW lv (chain f os) = restW lv (leafW lv f) os

  restW-snoc : ∀ lv acc os o l → restW lv acc (os ++ (o , l) ∷ []) ≡ opW o (restW lv acc os) (leafW lv l)
  restW-snoc lv acc []              o l = refl
  restW-snoc lv acc ((o′ , l′) ∷ os) o l = restW-snoc lv (opW o′ acc (leafW lv l′)) os o l

  -- the argument's `Int` leaves are the words, by `flat-off`
  Leaves : ∀ {sh} → (ℕ → Word) → M.⟦ shape-as-type sh ⟧ → Set
  Leaves {sh} lv a = ∀ (p : Path sh NInt) → lv (flat-off p) ≡ readLeafM p a

  private
    lit-leaf : ∀ lv b n {l} → (if b then just (limm n) else nothing) ≡ just l → leafW lv l ≡ W.fromℤ (+ n)
    lit-leaf lv true  n refl = refl
    lit-leaf lv false n ()

  leaf-sound : ∀ {sh} lim (e : MArithIR sh NInt) lv a → Leaves lv a → ∀ {l} → leafOf lim e ≡ just l
             → leafW lv l ≡ block-semM e tn a
  leaf-sound lim (ainput p)        lv a L refl = L p
  leaf-sound lim (alit (+ n))      lv a L eq   = lit-leaf lv (n <ᵇ lim) n eq
  leaf-sound lim (alit -[1+ n ])   lv a L ()
  leaf-sound lim (aadd x y)        lv a L ()
  leaf-sound lim (asub x y)        lv a L ()
  leaf-sound lim (amul x y)        lv a L ()
  leaf-sound lim (adiv x y)        lv a L ()
  leaf-sound lim (amod x y)        lv a L ()
  leaf-sound lim (aneg x)          lv a L ()
  leaf-sound lim (acmp o x y)      lv a L ()
  leaf-sound lim (afcmp o x y)     lv a L ()

  private
    snoc-sound : ∀ o (mc : Maybe Chain) (ml : Maybe Leaf) lv {v₁ v₂}
               → (∀ {c} → mc ≡ just c → chainW lv c ≡ v₁) → (∀ {l} → ml ≡ just l → leafW lv l ≡ v₂)
               → ∀ {c} → snoc o mc ml ≡ just c → chainW lv c ≡ opW o v₁ v₂
    snoc-sound o (just (chain f r)) (just l) lv h₁ h₂ refl =
      trans (restW-snoc lv (leafW lv f) r o l) (cong₂ (opW o) (h₁ refl) (h₂ refl))
    snoc-sound o (just _) nothing lv h₁ h₂ ()
    snoc-sound o nothing  _       lv h₁ h₂ ()

    leafChain-sound : ∀ (ml : Maybe Leaf) lv {v} → (∀ {l} → ml ≡ just l → leafW lv l ≡ v)
                    → ∀ {c} → leafChain ml ≡ just c → chainW lv c ≡ v
    leafChain-sound (just l) lv h refl = h refl
    leafChain-sound nothing  lv h ()

  -- ★ a body's chain computes the body
  chain-sound : ∀ {sh} lim (e : MArithIR sh NInt) lv a → Leaves lv a → ∀ {c} → chainOf lim e ≡ just c
              → chainW lv c ≡ block-semM e tn a
  chain-sound lim (aadd x y) lv a L eq =
    snoc-sound cadd (chainOf lim x) (leafOf lim y) lv (chain-sound lim x lv a L) (leaf-sound lim y lv a L) eq
  chain-sound lim (asub x y) lv a L eq =
    snoc-sound csub (chainOf lim x) (leafOf lim y) lv (chain-sound lim x lv a L) (leaf-sound lim y lv a L) eq
  chain-sound lim (ainput p)    lv a L eq = leafChain-sound (leafOf lim (ainput p)) lv (leaf-sound lim (ainput p) lv a L) eq
  chain-sound lim (alit z)      lv a L eq = leafChain-sound (leafOf lim (alit z)) lv (leaf-sound lim (alit z) lv a L) eq
  chain-sound lim (amul x y)    lv a L ()
  chain-sound lim (adiv x y)    lv a L ()
  chain-sound lim (amod x y)    lv a L ()
  chain-sound lim (aneg x)      lv a L ()
  chain-sound lim (acmp o x y)  lv a L ()
  chain-sound lim (afcmp o x y) lv a L ()
