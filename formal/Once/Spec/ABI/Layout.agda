{-# OPTIONS --safe #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Spec.ABI.Layout — THE WORDS OF A BASE VALUE (D381, plan 0.111 S1, D767).
--
-- SPEC. What crosses a boundary is a value of a base type (`Spec.Signature`'s
-- `BTy`: first order, no `⇒`, so no closure ever crosses). This is the
-- sequence of target words it occupies, lowest address first (in words of
-- `Spec.Numerics.int-bits`):
--
--   int          one word: the value;
--   float        one word: its encoding in the target's format
--                (`Spec.Float.Encoding`). There is one NaN and it has many
--                patterns: an ANSWER is the canonical one (`Written`), an
--                ARGUMENT any that decodes to the value (`Read`), since the
--                program's own negation flips a NaN's sign;
--   unit         no words;
--   a * b        a's words, then b's (flat);
--   a + b        a tag word (0 for `inj₁`, 1 for `inj₂`), then the payload,
--                padded to the larger alternative; the padding is
--                UNSPECIFIED (any word, or none readable: a `Cell`), and
--                a reader does not look at it;
--   void         no value, so no layout.
--
-- `Layout` is a RELATION between values and word sequences (it has no action
-- on arrows, so it is not a functor). On the (×, 1) fragment it is a strict
-- monoidal relation: `words` is a monoid homomorphism (BTy, *, unit) →
-- (ℕ, +, 0), and the associator and unitors of × relate to identities on
-- words (`Once.ABI.Laws`: `layout-assoc`, `layout-unitˡ`, `layout-unitʳ`). So a
-- re-association or a unit of a product costs no code at a boundary. The
-- coproduct structure is NOT free in words: (a + b) + c and a + (b + c) have
-- different tag words, a + void carries a tag, the distributor moves the tag,
-- and the symmetry a × b ≅ b × a permutes words (D767).
------------------------------------------------------------------------

module Once.Spec.ABI.Layout where

open import Data.List using (List; []; _∷_; _++_; length; drop)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _∸_)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.Spec.Signature using (BTy; unit; void; int; float; ⟦_⟧ᵇ)
import Once.Spec.Signature as S
open import Once.Spec.Word using (Carrier)
open import Once.Spec.Float.Dyadic using (FloatFormat)
open import Once.Spec.Float.Encoding using (encode; decode)
open import Once.Spec.Float.Value using (FloatVal)

-- A base type's size in words: static.
words : BTy → ℕ
words unit      = 0
words void      = 0
words int       = 1
words float     = 1
words (a S.* b) = words a + words b
words (a S.+ b) = suc (words a ⊔ words b)

-- A CELL of a block: the word there, or `nothing`, no word that can be read
-- (`Machine.load`). A value's own cells are words.
Cell : Set
Cell = Maybe Carrier

-- THE FORM of a layout, where a value has more than one: the word of a float,
-- and the cell of a sum's padding. As a value is READ (an argument): any
-- pattern of the float, any cell. As it is WRITTEN (an answer): the float's
-- encoding, the word zero, so every cell of an answer is a known word.
record Form : Set₁ where
  field
    float-word : FloatVal → Carrier → Set
    pad-cell   : Cell → Set
open Form

Read Written : FloatFormat → Form
Read    F = record { float-word = λ v w → decode F w ≡ v ; pad-cell = λ _ → ⊤ }
Written F = record { float-word = λ v w → w ≡ encode F v ; pad-cell = λ c → c ≡ just 0 }

-- `Layout E b v ws`: the value `v` of `b` occupies the cells `ws`, lowest
-- address first, in the form `E`.
data Layout (E : Form) : (b : BTy) → ⟦ b ⟧ᵇ → List Cell → Set where
  l-unit  : Layout E unit tt []
  l-int   : ∀ {v} → Layout E int v (just v ∷ [])
  l-float : ∀ {v w} → float-word E v w → Layout E float v (just w ∷ [])
  l-pair  : ∀ {a b x y ws vs} → Layout E a x ws → Layout E b y vs → Layout E (a S.* b) (x , y) (ws ++ vs)
  -- a sum: the tag, the payload, then padding to the larger side
  l-inl   : ∀ {a b x ws pad} → Layout E a x ws → length (ws ++ pad) ≡ words a ⊔ words b → All (pad-cell E) pad
          → Layout E (a S.+ b) (inj₁ x) (just 0 ∷ ws ++ pad)
  l-inr   : ∀ {a b y vs pad} → Layout E b y vs → length (vs ++ pad) ≡ words a ⊔ words b → All (pad-cell E) pad
          → Layout E (a S.+ b) (inj₂ y) (just 1 ∷ vs ++ pad)

-- READING words back: the value the first words of `ws` lay out, and the
-- words after it (a sum's padding skipped unread; a float by
-- `Spec.Float.Encoding.decode`; `nothing` where no value is laid out). It is
-- what the machine observes of an argument (D383, `Spec.ABI.decode-arg`).
-- `Once.ABI.Laws.layout-read`: a value read at the target is read back.

-- a read, then f on its value and k words skipped
after : ∀ {A B : Set} → (A → B) → ℕ → Maybe (A × List Cell) → Maybe (B × List Cell)
after f k nothing         = nothing
after f k (just (x , rs)) = just (f x , drop k rs)

-- a read, then the next one from the words after it
both : ∀ {A B : Set} → Maybe (A × List Cell) → (List Cell → Maybe (B × List Cell))
     → Maybe ((A × B) × List Cell)
both nothing          k = nothing
both (just (x , rs)) k = after (λ y → x , y) 0 (k rs)

readWords : FloatFormat → (b : BTy) → List Cell → Maybe (⟦ b ⟧ᵇ × List Cell)
readWords F unit      ws                   = just (tt , ws)
readWords F void      ws                   = nothing
readWords F int       []                   = nothing
readWords F int       (just w ∷ ws)        = just (w , ws)
readWords F int       (nothing ∷ ws)       = nothing
readWords F float     []                   = nothing
readWords F float     (just w ∷ ws)        = just (decode F w , ws)
readWords F float     (nothing ∷ ws)       = nothing
readWords F (a S.* b) ws                   = both (readWords F a ws) (readWords F b)
readWords F (a S.+ b) []                   = nothing
readWords F (a S.+ b) (just zero ∷ ws)     = after inj₁ ((words a ⊔ words b) ∸ words a) (readWords F a ws)
readWords F (a S.+ b) (just (suc zero) ∷ ws) = after inj₂ ((words a ⊔ words b) ∸ words b) (readWords F b ws)
readWords F (a S.+ b) (just (suc (suc _)) ∷ ws) = nothing
readWords F (a S.+ b) (nothing ∷ ws)       = nothing
