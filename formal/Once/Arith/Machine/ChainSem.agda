-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ChainSem — D643 (plan 0.159): what a CHAIN (`Arith.Machine.Chain`) computes.
-- `chainW lv c` is the chain on words: its first operand, then each `+`/`−`/`*` in turn, at the
-- target's width (`Once.Spec.Word`'s `⊕`/`⊖`/`⊗`, as `block-semM`'s). An operand is the input word
-- `lv i` or the literal. ★ `chain-sound`: a body's chain computes the body (`block-semM`) on an
-- argument whose `Int` leaf `p` is word `flat-off p`. Arch-generic: each arch proves its lowering
-- leaves `chainW` in the answer's register, and this gives that it is the SigOp's answer.
------------------------------------------------------------------------

module Once.Arith.Machine.ChainSem where

open import Data.Nat.Base using (ℕ; _<ᵇ_)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂; trans)
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.Shape using (Path; flat-off)
open import Once.Arith.Machine.IR
  using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp; shape-as-type)
open import Once.Arith.Machine.Chain
  using (Chain; chain; COp; cadd; csub; cmul; Leaf; lword; limm; leafOf; snoc; leafChain; chainOf)
open import Once.Arith.SigOp.BlockSem using (block-semM; readLeafM)
import Once.Spec.Word as OnceWord
open import Once.Spec.Numerics using (TargetNum)
import Once.IR.Semantics.Value OnceWord.Carrier OnceWord.Carrier as M

-- a property of every input word a chain reads (`lword i`; a literal reads none)
LeafOK : (ℕ → Set) → Leaf → Set
LeafOK P (lword i) = P i
LeafOK P (limm n)  = ⊤

RestOK : (ℕ → Set) → List (COp × Leaf) → Set
RestOK P []             = ⊤
RestOK P ((_ , l) ∷ os) = LeafOK P l × RestOK P os

ChainOK : (ℕ → Set) → Chain → Set
ChainOK P (chain f os) = LeafOK P f × RestOK P os

restOK-snoc : ∀ P r o l → RestOK P r → LeafOK P l → RestOK P (r ++ (o , l) ∷ [])
restOK-snoc P []              o l _        hl = hl , tt
restOK-snoc P ((o′ , l′) ∷ r) o l (h , hr) hl = h , restOK-snoc P r o l hr hl

private
  lit-ok : ∀ P b n {l} → (if b then just (limm n) else nothing) ≡ just l → LeafOK P l
  lit-ok P true  n refl = tt
  lit-ok P false n ()

leafOf-ok : ∀ {sh} (P : ℕ → Set) lim (e : MArithIR sh NInt) → (∀ (p : Path sh NInt) → P (flat-off p))
          → ∀ {l} → leafOf lim e ≡ just l → LeafOK P l
leafOf-ok P lim (ainput p)      H refl = H p
leafOf-ok P lim (alit (+ n))    H eq   = lit-ok P (n <ᵇ lim) n eq
leafOf-ok P lim (alit -[1+ n ]) H ()
leafOf-ok P lim (aadd x y)      H ()
leafOf-ok P lim (asub x y)      H ()
leafOf-ok P lim (amul x y)      H ()
leafOf-ok P lim (adiv x y)      H ()
leafOf-ok P lim (amod x y)      H ()
leafOf-ok P lim (aneg x)        H ()
leafOf-ok P lim (acmp o x y)    H ()
leafOf-ok P lim (afcmp o x y)   H ()

private
  snoc-ok : ∀ P o (mc : Maybe Chain) (ml : Maybe Leaf) → (∀ {c} → mc ≡ just c → ChainOK P c)
          → (∀ {l} → ml ≡ just l → LeafOK P l) → ∀ {c} → snoc o mc ml ≡ just c → ChainOK P c
  snoc-ok P o (just (chain f r)) (just l) h₁ h₂ refl = proj₁ (h₁ refl) , restOK-snoc P r o l (proj₂ (h₁ refl)) (h₂ refl)
  snoc-ok P o (just _) nothing h₁ h₂ ()
  snoc-ok P o nothing  _       h₁ h₂ ()

  leafChain-ok : ∀ P (ml : Maybe Leaf) → (∀ {l} → ml ≡ just l → LeafOK P l) → ∀ {c} → leafChain ml ≡ just c → ChainOK P c
  leafChain-ok P (just l) h refl = h refl , tt
  leafChain-ok P nothing  h ()

-- ★ a body's chain reads only its leaves' words (`flat-off`)
chainOf-ok : ∀ {sh} (P : ℕ → Set) lim (e : MArithIR sh NInt) → (∀ (p : Path sh NInt) → P (flat-off p))
           → ∀ {c} → chainOf lim e ≡ just c → ChainOK P c
chainOf-ok P lim (aadd x y) H eq = snoc-ok P cadd (chainOf lim x) (leafOf lim y) (chainOf-ok P lim x H) (leafOf-ok P lim y H) eq
chainOf-ok P lim (asub x y) H eq = snoc-ok P csub (chainOf lim x) (leafOf lim y) (chainOf-ok P lim x H) (leafOf-ok P lim y H) eq
chainOf-ok P lim (amul x y) H eq = snoc-ok P cmul (chainOf lim x) (leafOf lim y) (chainOf-ok P lim x H) (leafOf-ok P lim y H) eq
chainOf-ok P lim (ainput p)    H eq = leafChain-ok P (leafOf lim (ainput p)) (leafOf-ok P lim (ainput p) H) eq
chainOf-ok P lim (alit z)      H eq = leafChain-ok P (leafOf lim (alit z)) (leafOf-ok P lim (alit z) H) eq
chainOf-ok P lim (adiv x y)    H ()
chainOf-ok P lim (amod x y)    H ()
chainOf-ok P lim (aneg x)      H ()
chainOf-ok P lim (acmp o x y)  H ()
chainOf-ok P lim (afcmp o x y) H ()

-- a weaker property of the same words
chainOK-map : ∀ {P Q : ℕ → Set} → (∀ i → P i → Q i) → ∀ c → ChainOK P c → ChainOK Q c
chainOK-map {P} {Q} f (chain fst os) (h , hs) = leaf fst h , rest os hs
  where
    leaf : ∀ l → LeafOK P l → LeafOK Q l
    leaf (lword i) h = f i h
    leaf (limm n)  h = tt
    rest : ∀ os → RestOK P os → RestOK Q os
    rest []             _        = tt
    rest ((_ , l) ∷ os) (h , hs) = leaf l h , rest os hs

-- the chain at the target's width `bits`
module _ (bits : ℕ) where
  module W = OnceWord.Width bits

  Word = OnceWord.Carrier

  leafW : (ℕ → Word) → Leaf → Word
  leafW lv (lword i) = lv i
  leafW lv (limm n)  = W.fromℤ (+ n)

  opW : COp → Word → Word → Word
  opW cadd = W._⊕_
  opW csub = W._⊖_
  opW cmul = W._⊗_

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

module _ (tn : TargetNum) where
  private
    bits = TargetNum.int-bits tn

  -- the argument's `Int` leaves are the words, by `flat-off`
  Leaves : ∀ {sh} → (ℕ → OnceWord.Carrier) → M.⟦ shape-as-type sh ⟧ → Set
  Leaves {sh} lv a = ∀ (p : Path sh NInt) → lv (flat-off p) ≡ readLeafM p a

  private
    lit-leaf : ∀ lv b n {l} → (if b then just (limm n) else nothing) ≡ just l → leafW bits lv l ≡ OnceWord.Width.fromℤ bits (+ n)
    lit-leaf lv true  n refl = refl
    lit-leaf lv false n ()

  leaf-sound : ∀ {sh} lim (e : MArithIR sh NInt) lv a → Leaves lv a → ∀ {l} → leafOf lim e ≡ just l
             → leafW bits lv l ≡ block-semM e tn a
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
               → (∀ {c} → mc ≡ just c → chainW bits lv c ≡ v₁) → (∀ {l} → ml ≡ just l → leafW bits lv l ≡ v₂)
               → ∀ {c} → snoc o mc ml ≡ just c → chainW bits lv c ≡ opW bits o v₁ v₂
    snoc-sound o (just (chain f r)) (just l) lv h₁ h₂ refl =
      trans (restW-snoc bits lv (leafW bits lv f) r o l) (cong₂ (opW bits o) (h₁ refl) (h₂ refl))
    snoc-sound o (just _) nothing lv h₁ h₂ ()
    snoc-sound o nothing  _       lv h₁ h₂ ()

    leafChain-sound : ∀ (ml : Maybe Leaf) lv {v} → (∀ {l} → ml ≡ just l → leafW bits lv l ≡ v)
                    → ∀ {c} → leafChain ml ≡ just c → chainW bits lv c ≡ v
    leafChain-sound (just l) lv h refl = h refl
    leafChain-sound nothing  lv h ()

  -- ★ a body's chain computes the body
  chain-sound : ∀ {sh} lim (e : MArithIR sh NInt) lv a → Leaves lv a → ∀ {c} → chainOf lim e ≡ just c
              → chainW bits lv c ≡ block-semM e tn a
  chain-sound lim (aadd x y) lv a L eq =
    snoc-sound cadd (chainOf lim x) (leafOf lim y) lv (chain-sound lim x lv a L) (leaf-sound lim y lv a L) eq
  chain-sound lim (asub x y) lv a L eq =
    snoc-sound csub (chainOf lim x) (leafOf lim y) lv (chain-sound lim x lv a L) (leaf-sound lim y lv a L) eq
  chain-sound lim (amul x y) lv a L eq =
    snoc-sound cmul (chainOf lim x) (leafOf lim y) lv (chain-sound lim x lv a L) (leaf-sound lim y lv a L) eq
  chain-sound lim (ainput p)    lv a L eq = leafChain-sound (leafOf lim (ainput p)) lv (leaf-sound lim (ainput p) lv a L) eq
  chain-sound lim (alit z)      lv a L eq = leafChain-sound (leafOf lim (alit z)) lv (leaf-sound lim (alit z) lv a L) eq
  chain-sound lim (adiv x y)    lv a L ()
  chain-sound lim (amod x y)    lv a L ()
  chain-sound lim (aneg x)      lv a L ()
  chain-sound lim (acmp o x y)  lv a L ()
  chain-sound lim (afcmp o x y) lv a L ()
