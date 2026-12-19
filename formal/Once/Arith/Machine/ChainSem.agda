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
import Data.Nat.Base
import Data.Nat.Properties
import Data.Bool
open import Data.Integer.Base using (+_; -[1+_])
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂; trans)
import Relation.Binary.PropositionalEquality
open import Once.Arith.Type using (NInt; NFloat)
open import Once.SigOp.Info using (SigOpSem; blockV; primV; ffiV; callsV; emitsV; haltsV)
open import Once.Arith.Machine.Shape using (Path; flat-off)
open import Once.Arith.Machine.IR
  using (MArithIR; alit; ainput; aadd; asub; amul; adiv; amod; aneg; acmp; afcmp; shape-as-type)
open import Once.Arith.Machine.Chain
  using (Chain; chain; COp; cadd; csub; cmul; cdiv; crem; ccmp; Leaf; lword; limm; leafOf; leafIn; snoc; leafChain; chainOf; chainSemL)
open import Once.Arith.CmpOp using (cmp-bit)
open import Once.Arith.SigOp.BlockSem using (block-semM; readLeafM)
import Once.Spec.Word as OnceWord
import Once.Word as OnceWordL
import Data.Nat.DivMod
import Once.Arith.CmpOp
open import Once.Spec.Numerics using (TargetNum)
import Once.IR.Semantics.Value OnceWord.Carrier OnceWord.Carrier as M

-- a property of every leaf of a chain: of an input word's index (`P`, `lword i`) and of a literal (`Q`, `limm n`)
LeafP : (ℕ → Set) → (ℕ → Set) → Leaf → Set
LeafP P Q (lword i) = P i
LeafP P Q (limm n)  = Q n

RestP : (ℕ → Set) → (ℕ → Set) → List (COp × Leaf) → Set
RestP P Q []             = ⊤
RestP P Q ((_ , l) ∷ os) = LeafP P Q l × RestP P Q os

ChainP : (ℕ → Set) → (ℕ → Set) → Chain → Set
ChainP P Q (chain f os) = LeafP P Q f × RestP P Q os

-- a property of every input word a chain reads (a literal reads none)
LeafOK : (ℕ → Set) → Leaf → Set
LeafOK P = LeafP P (λ _ → ⊤)

RestOK : (ℕ → Set) → List (COp × Leaf) → Set
RestOK P = RestP P (λ _ → ⊤)

ChainOK : (ℕ → Set) → Chain → Set
ChainOK P = ChainP P (λ _ → ⊤)

-- a literal leaf below the immediate bound `lim` (as `leafOf` forms one)
Below : ℕ → ℕ → Set
Below lim n = n Data.Nat.Base.< lim

restP-snoc : ∀ P Q r o l → RestP P Q r → LeafP P Q l → RestP P Q (r ++ (o , l) ∷ [])
restP-snoc P Q []              o l _        hl = hl , tt
restP-snoc P Q ((o′ , l′) ∷ r) o l (h , hr) hl = h , restP-snoc P Q r o l hr hl

restOK-snoc : ∀ P r o l → RestOK P r → LeafOK P l → RestOK P (r ++ (o , l) ∷ [])
restOK-snoc P = restP-snoc P (λ _ → ⊤)

private
  lit-ok : ∀ P Q b n → (b ≡ true → Q n) → ∀ {l} → (if b then just (limm n) else nothing) ≡ just l → LeafP P Q l
  lit-ok P Q true  n q refl = q refl
  lit-ok P Q false n q ()

  -- (prototype) an input word known to be a literal: the literal leaf, or the word's
  in-ok : ∀ P Q b n i → (b ≡ true → Q n) → P i → ∀ {l} → (if b then just (limm n) else just (lword i)) ≡ just l → LeafP P Q l
  in-ok P Q true  n i q h refl = q refl
  in-ok P Q false n i q h refl = h

  leafIn-ok : ∀ P Q lim i (m : Maybe ℕ) → (∀ n → (n <ᵇ lim) ≡ true → Q n) → P i → ∀ {l} → leafIn lim i m ≡ just l → LeafP P Q l
  leafIn-ok P Q lim i (just n) HQ h eq   = in-ok P Q (n <ᵇ lim) n i (HQ n) h eq
  leafIn-ok P Q lim i nothing  HQ h refl = h

-- a body's leaf: its input words `P`, its literals `Q` (each below `lim`, as `leafOf` tests)
leafOf-okP : ∀ {sh} (P Q : ℕ → Set) lim ls (e : MArithIR sh NInt) → (∀ (p : Path sh NInt) → P (flat-off p))
           → (∀ n → (n <ᵇ lim) ≡ true → Q n) → ∀ {l} → leafOf lim ls e ≡ just l → LeafP P Q l
leafOf-okP P Q lim ls (ainput p)      H HQ eq   = leafIn-ok P Q lim (flat-off p) (ls (flat-off p)) HQ (H p) eq
leafOf-okP P Q lim ls (alit (+ n))    H HQ eq   = lit-ok P Q (n <ᵇ lim) n (HQ n) eq
leafOf-okP P Q lim ls (alit -[1+ n ]) H HQ ()
leafOf-okP P Q lim ls (aadd x y)      H HQ ()
leafOf-okP P Q lim ls (asub x y)      H HQ ()
leafOf-okP P Q lim ls (amul x y)      H HQ ()
leafOf-okP P Q lim ls (adiv x y)      H HQ ()
leafOf-okP P Q lim ls (amod x y)      H HQ ()
leafOf-okP P Q lim ls (aneg x)        H HQ ()
leafOf-okP P Q lim ls (acmp o x y)    H HQ ()
leafOf-okP P Q lim ls (afcmp o x y)   H HQ ()

leafOf-ok : ∀ {sh} (P : ℕ → Set) lim ls (e : MArithIR sh NInt) → (∀ (p : Path sh NInt) → P (flat-off p))
          → ∀ {l} → leafOf lim ls e ≡ just l → LeafOK P l
leafOf-ok P lim ls e H = leafOf-okP P (λ _ → ⊤) lim ls e H (λ _ _ → tt)

private
  snoc-ok : ∀ P Q o (mc : Maybe Chain) (ml : Maybe Leaf) → (∀ {c} → mc ≡ just c → ChainP P Q c)
          → (∀ {l} → ml ≡ just l → LeafP P Q l) → ∀ {c} → snoc o mc ml ≡ just c → ChainP P Q c
  snoc-ok P Q o (just (chain f r)) (just l) h₁ h₂ refl = proj₁ (h₁ refl) , restP-snoc P Q r o l (proj₂ (h₁ refl)) (h₂ refl)
  snoc-ok P Q o (just _) nothing h₁ h₂ ()
  snoc-ok P Q o nothing  _       h₁ h₂ ()

  leafChain-ok : ∀ P Q (ml : Maybe Leaf) → (∀ {l} → ml ≡ just l → LeafP P Q l) → ∀ {c} → leafChain ml ≡ just c → ChainP P Q c
  leafChain-ok P Q (just l) h refl = h refl , tt
  leafChain-ok P Q nothing  h ()

-- ★ a body's chain reads only its leaves' words (`flat-off`), and its literals are below `lim`
chainOf-okP : ∀ {sh} (P Q : ℕ → Set) lim ls (e : MArithIR sh NInt) → (∀ (p : Path sh NInt) → P (flat-off p))
            → (∀ n → (n <ᵇ lim) ≡ true → Q n) → ∀ {c} → chainOf lim ls e ≡ just c → ChainP P Q c
chainOf-okP P Q lim ls (aadd x y) H HQ eq = snoc-ok P Q cadd (chainOf lim ls x) (leafOf lim ls y) (chainOf-okP P Q lim ls x H HQ) (leafOf-okP P Q lim ls y H HQ) eq
chainOf-okP P Q lim ls (asub x y) H HQ eq = snoc-ok P Q csub (chainOf lim ls x) (leafOf lim ls y) (chainOf-okP P Q lim ls x H HQ) (leafOf-okP P Q lim ls y H HQ) eq
chainOf-okP P Q lim ls (amul x y) H HQ eq = snoc-ok P Q cmul (chainOf lim ls x) (leafOf lim ls y) (chainOf-okP P Q lim ls x H HQ) (leafOf-okP P Q lim ls y H HQ) eq
chainOf-okP P Q lim ls (adiv x y) H HQ eq = snoc-ok P Q cdiv (chainOf lim ls x) (leafOf lim ls y) (chainOf-okP P Q lim ls x H HQ) (leafOf-okP P Q lim ls y H HQ) eq
chainOf-okP P Q lim ls (amod x y) H HQ eq = snoc-ok P Q crem (chainOf lim ls x) (leafOf lim ls y) (chainOf-okP P Q lim ls x H HQ) (leafOf-okP P Q lim ls y H HQ) eq
chainOf-okP P Q lim ls (acmp o x y) H HQ eq = snoc-ok P Q (ccmp o) (chainOf lim ls x) (leafOf lim ls y) (chainOf-okP P Q lim ls x H HQ) (leafOf-okP P Q lim ls y H HQ) eq
chainOf-okP P Q lim ls (ainput p)    H HQ eq = leafChain-ok P Q (leafOf lim ls (ainput p)) (leafOf-okP P Q lim ls (ainput p) H HQ) eq
chainOf-okP P Q lim ls (alit z)      H HQ eq = leafChain-ok P Q (leafOf lim ls (alit z)) (leafOf-okP P Q lim ls (alit z) H HQ) eq
chainOf-okP P Q lim ls (aneg x)      H HQ ()
chainOf-okP P Q lim ls (afcmp o x y) H HQ ()

chainOf-ok : ∀ {sh} (P : ℕ → Set) lim ls (e : MArithIR sh NInt) → (∀ (p : Path sh NInt) → P (flat-off p))
           → ∀ {c} → chainOf lim ls e ≡ just c → ChainOK P c
chainOf-ok P lim ls e H = chainOf-okP P (λ _ → ⊤) lim ls e H (λ _ _ → tt)

-- ★ a body's chain: its literals below `lim`
chainOf-below : ∀ {sh} lim ls (e : MArithIR sh NInt) → ∀ {c} → chainOf lim ls e ≡ just c → ChainP (λ _ → ⊤) (Below lim) c
chainOf-below lim ls e =
  chainOf-okP (λ _ → ⊤) (Below lim) lim ls e (λ _ → tt)
    (λ n b → Data.Nat.Properties.<ᵇ⇒< n lim (Relation.Binary.PropositionalEquality.subst Data.Bool.T (Relation.Binary.PropositionalEquality.sym b) tt))

-- …and a SigOp's (task 2b: at the literal operands `ls`)
chainSemL-below : ∀ {A B} lim ls (s : SigOpSem A B) → ∀ {c} → chainSemL lim ls s ≡ just c → ChainP (λ _ → ⊤) (Below lim) c
chainSemL-below lim ls (blockV {n = NInt} e _ _)   eq = chainOf-below lim ls e eq
chainSemL-below lim ls (blockV {n = NFloat} e _ _) ()
chainSemL-below lim ls (primV _)                    ()
chainSemL-below lim ls ffiV                         ()
chainSemL-below lim ls callsV                       ()
chainSemL-below lim ls (emitsV _)                   ()
chainSemL-below lim ls (haltsV _)                   ()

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

-- ★ (0.159 build-proto, decision 3) the chain's words are WORDS (D397): every op's answer is below the modulus
-- when its operands are (the ring ops reduce by `norm`, a quotient and a remainder are in range, a compare is
-- a bit); so are a literal's. Needs a width ≥ 1 (`bits ≡ suc b`)
module _ (bits b : ℕ) (eqb : bits ≡ Data.Nat.Base.suc b) where
  private
    module WL = OnceWordL.WidthLaws bits

    bit-below : ∀ x → (if x then 1 else 0) Data.Nat.Base.< OnceWord.Width.modulus bits
    bit-below true  = WL.2≤modulus b eqb
    bit-below false = WL.0<modulus

  leafW-below : ∀ lv l → LeafOK (λ i → lv i Data.Nat.Base.< OnceWord.Width.modulus bits) l
              → leafW bits lv l Data.Nat.Base.< OnceWord.Width.modulus bits
  leafW-below lv (lword i) h = h
  leafW-below lv (limm n)  h = WL.fromℤ-in-range (+ n)

  opW-below : ∀ o x y → x Data.Nat.Base.< OnceWord.Width.modulus bits → y Data.Nat.Base.< OnceWord.Width.modulus bits
            → opW bits o x y Data.Nat.Base.< OnceWord.Width.modulus bits
  opW-below cadd     x y hx hy = Data.Nat.DivMod.m%n<n _ (OnceWord.Width.modulus bits) {{OnceWord.Width.modulus≢0 bits}}
  opW-below csub     x y hx hy = Data.Nat.DivMod.m%n<n _ (OnceWord.Width.modulus bits) {{OnceWord.Width.modulus≢0 bits}}
  opW-below cmul     x y hx hy = Data.Nat.DivMod.m%n<n _ (OnceWord.Width.modulus bits) {{OnceWord.Width.modulus≢0 bits}}
  opW-below cdiv     x y hx hy = WL./ˢ-in-range b eqb x y
  opW-below crem     x y hx hy = WL.%ˢ-in-range b eqb x y hx
  opW-below (ccmp o) x y hx hy = bit-below (Once.Arith.CmpOp.cmp-word bits o x y)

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
