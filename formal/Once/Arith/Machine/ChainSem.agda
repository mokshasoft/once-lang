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
import Relation.Binary.PropositionalEquality
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.Shape using (Path; flat-off)
open import Once.Arith.Machine.IR
  using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp; shape-as-type)
open import Once.Arith.Machine.Chain
  using (Chain; chain; COp; cadd; csub; cmul; cdiv; crem; ccmp; Leaf; lword; limm; leafOf; leafIn; snoc; leafChain; chainOf)
open import Once.Arith.CmpOp using (cmp-bit)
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

  -- (prototype) an input word known to be a literal: the literal leaf, or the word's
  in-ok : ∀ P b n i → P i → ∀ {l} → (if b then just (limm n) else just (lword i)) ≡ just l → LeafOK P l
  in-ok P true  n i h refl = tt
  in-ok P false n i h refl = h

  leafIn-ok : ∀ P lim i (m : Maybe ℕ) → P i → ∀ {l} → leafIn lim i m ≡ just l → LeafOK P l
  leafIn-ok P lim i (just n) h eq   = in-ok P (n <ᵇ lim) n i h eq
  leafIn-ok P lim i nothing  h refl = h

leafOf-ok : ∀ {sh} (P : ℕ → Set) lim ls (e : MArithIR sh NInt) → (∀ (p : Path sh NInt) → P (flat-off p))
          → ∀ {l} → leafOf lim ls e ≡ just l → LeafOK P l
leafOf-ok P lim ls (ainput p)      H eq   = leafIn-ok P lim (flat-off p) (ls (flat-off p)) (H p) eq
leafOf-ok P lim ls (alit (+ n))    H eq   = lit-ok P (n <ᵇ lim) n eq
leafOf-ok P lim ls (alit -[1+ n ]) H ()
leafOf-ok P lim ls (aadd x y)      H ()
leafOf-ok P lim ls (asub x y)      H ()
leafOf-ok P lim ls (amul x y)      H ()
leafOf-ok P lim ls (adiv x y)      H ()
leafOf-ok P lim ls (amod x y)      H ()
leafOf-ok P lim ls (aneg x)        H ()
leafOf-ok P lim ls (acmp o x y)    H ()
leafOf-ok P lim ls (afcmp o x y)   H ()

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
chainOf-ok : ∀ {sh} (P : ℕ → Set) lim ls (e : MArithIR sh NInt) → (∀ (p : Path sh NInt) → P (flat-off p))
           → ∀ {c} → chainOf lim ls e ≡ just c → ChainOK P c
chainOf-ok P lim ls (aadd x y) H eq = snoc-ok P cadd (chainOf lim ls x) (leafOf lim ls y) (chainOf-ok P lim ls x H) (leafOf-ok P lim ls y H) eq
chainOf-ok P lim ls (asub x y) H eq = snoc-ok P csub (chainOf lim ls x) (leafOf lim ls y) (chainOf-ok P lim ls x H) (leafOf-ok P lim ls y H) eq
chainOf-ok P lim ls (amul x y) H eq = snoc-ok P cmul (chainOf lim ls x) (leafOf lim ls y) (chainOf-ok P lim ls x H) (leafOf-ok P lim ls y H) eq
chainOf-ok P lim ls (adiv x y) H eq = snoc-ok P cdiv (chainOf lim ls x) (leafOf lim ls y) (chainOf-ok P lim ls x H) (leafOf-ok P lim ls y H) eq
chainOf-ok P lim ls (amod x y) H eq = snoc-ok P crem (chainOf lim ls x) (leafOf lim ls y) (chainOf-ok P lim ls x H) (leafOf-ok P lim ls y H) eq
chainOf-ok P lim ls (acmp o x y) H eq = snoc-ok P (ccmp o) (chainOf lim ls x) (leafOf lim ls y) (chainOf-ok P lim ls x H) (leafOf-ok P lim ls y H) eq
chainOf-ok P lim ls (ainput p)    H eq = leafChain-ok P (leafOf lim ls (ainput p)) (leafOf-ok P lim ls (ainput p) H) eq
chainOf-ok P lim ls (alit z)      H eq = leafChain-ok P (leafOf lim ls (alit z)) (leafOf-ok P lim ls (alit z) H) eq
chainOf-ok P lim ls (aneg x)      H ()
chainOf-ok P lim ls (afcmp o x y) H ()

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
  opW cdiv = W._/ˢ_
  opW crem = W._%ˢ_
  opW (ccmp o) = cmp-bit bits o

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

  -- (prototype) the input words known to be literals (`ls`) are those literals' words
  Lits : (ℕ → Maybe ℕ) → (ℕ → OnceWord.Carrier) → Set
  Lits ls lv = ∀ i n → ls i ≡ just n → lv i ≡ OnceWord.Width.fromℤ bits (+ n)

  private
    lit-leaf : ∀ lv b n {l} → (if b then just (limm n) else nothing) ≡ just l → leafW bits lv l ≡ OnceWord.Width.fromℤ bits (+ n)
    lit-leaf lv true  n refl = refl
    lit-leaf lv false n ()

    in-leaf : ∀ lv b n i {v} → (b ≡ true → OnceWord.Width.fromℤ bits (+ n) ≡ v) → lv i ≡ v
            → ∀ {l} → (if b then just (limm n) else just (lword i)) ≡ just l → leafW bits lv l ≡ v
    in-leaf lv true  n i h e refl = h refl
    in-leaf lv false n i h e refl = e

    leafIn-sound : ∀ lim ls lv i {v} → Lits ls lv → lv i ≡ v → ∀ (m : Maybe ℕ) → ls i ≡ m
                 → ∀ {l} → leafIn lim i m ≡ just l → leafW bits lv l ≡ v
    leafIn-sound lim ls lv i Ls e (just n) em eq   = in-leaf lv (n <ᵇ lim) n i (λ _ → trans (Relation.Binary.PropositionalEquality.sym (Ls i n em)) e) e eq
    leafIn-sound lim ls lv i Ls e nothing  em refl = e

  leaf-sound : ∀ {sh} lim ls (e : MArithIR sh NInt) lv a → Leaves lv a → Lits ls lv → ∀ {l} → leafOf lim ls e ≡ just l
             → leafW bits lv l ≡ block-semM e tn a
  leaf-sound lim ls (ainput p)        lv a L Ls eq = leafIn-sound lim ls lv (flat-off p) Ls (L p) (ls (flat-off p)) refl eq
  leaf-sound lim ls (alit (+ n))      lv a L Ls eq = lit-leaf lv (n <ᵇ lim) n eq
  leaf-sound lim ls (alit -[1+ n ])   lv a L Ls ()
  leaf-sound lim ls (aadd x y)        lv a L Ls ()
  leaf-sound lim ls (asub x y)        lv a L Ls ()
  leaf-sound lim ls (amul x y)        lv a L Ls ()
  leaf-sound lim ls (adiv x y)        lv a L Ls ()
  leaf-sound lim ls (amod x y)        lv a L Ls ()
  leaf-sound lim ls (aneg x)          lv a L Ls ()
  leaf-sound lim ls (acmp o x y)      lv a L Ls ()
  leaf-sound lim ls (afcmp o x y)     lv a L Ls ()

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
  -- (prototype: and `/`, `%` (the target's signed ones, as `block-semM`'s; an arch's bare divide needs `safeDiv`) and a compare's
  -- 0/1 word; an input word known to be a literal read as that literal)
  chain-sound : ∀ {sh} lim ls (e : MArithIR sh NInt) lv a → Leaves lv a → Lits ls lv → ∀ {c} → chainOf lim ls e ≡ just c
              → chainW bits lv c ≡ block-semM e tn a
  chain-sound lim ls (aadd x y) lv a L Ls eq =
    snoc-sound cadd (chainOf lim ls x) (leafOf lim ls y) lv (chain-sound lim ls x lv a L Ls) (leaf-sound lim ls y lv a L Ls) eq
  chain-sound lim ls (asub x y) lv a L Ls eq =
    snoc-sound csub (chainOf lim ls x) (leafOf lim ls y) lv (chain-sound lim ls x lv a L Ls) (leaf-sound lim ls y lv a L Ls) eq
  chain-sound lim ls (amul x y) lv a L Ls eq =
    snoc-sound cmul (chainOf lim ls x) (leafOf lim ls y) lv (chain-sound lim ls x lv a L Ls) (leaf-sound lim ls y lv a L Ls) eq
  chain-sound lim ls (adiv x y) lv a L Ls eq =
    snoc-sound cdiv (chainOf lim ls x) (leafOf lim ls y) lv (chain-sound lim ls x lv a L Ls) (leaf-sound lim ls y lv a L Ls) eq
  chain-sound lim ls (amod x y) lv a L Ls eq =
    snoc-sound crem (chainOf lim ls x) (leafOf lim ls y) lv (chain-sound lim ls x lv a L Ls) (leaf-sound lim ls y lv a L Ls) eq
  chain-sound lim ls (acmp o x y) lv a L Ls eq =
    snoc-sound (ccmp o) (chainOf lim ls x) (leafOf lim ls y) lv (chain-sound lim ls x lv a L Ls) (leaf-sound lim ls y lv a L Ls) eq
  chain-sound lim ls (ainput p)    lv a L Ls eq = leafChain-sound (leafOf lim ls (ainput p)) lv (leaf-sound lim ls (ainput p) lv a L Ls) eq
  chain-sound lim ls (alit z)      lv a L Ls eq = leafChain-sound (leafOf lim ls (alit z)) lv (leaf-sound lim ls (alit z) lv a L Ls) eq
  chain-sound lim ls (aneg x)      lv a L Ls ()
  chain-sound lim ls (afcmp o x y) lv a L Ls ()
