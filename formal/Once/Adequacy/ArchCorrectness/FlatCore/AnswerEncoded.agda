-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.AnswerEncoded (plan 0.111 S4 (c))
--
-- AN ANSWER IN MEMORY: `ArgumentEncoded`'s mirror. Where a callee left a value
-- laid out as the contract says (`Spec.ABI.Layout`, written: a sum's padding
-- zero words), the concrete words encode what the abstract machine writes in
-- place there (`writeTyped`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Word using (Carrier)
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention; module Call)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Type using (fits-int; fits-float)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.Adequacy.ArchCorrectness.FlatCore.AnswerEncoded
  (FS : FrameSemantics)
  {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum)
  (word     : StoredValue FS → Carrier)
  (word-int : ∀ v → word (SV-Lit fits-int v) ≡ v)
  (word-flt : ∀ v → word (SV-Lit fits-float v) ≡ v)
  (word-tag : ∀ n → word (SV-Tag n) ≡ n)
  where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _⊔_; _<_; _≤_; s≤s; z≤n)
open import Data.Nat.Properties using (+-assoc; +-comm; +-suc; +-identityʳ; *-distribʳ-+; +-monoˡ-<; +-cancelˡ-<; m+[n∸m]≡n; m+n∸m≡n; m≤m⊔n; m≤n⊔m; ≮⇒≥; _<?_; ≤-trans; n≤1+n; m≤n+m)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary.Decidable.Core using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst)

open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
import Once.Spec.Signature as S
open import Once.Spec.Type using (Type)
open import Once.Spec.Float.Encoding using (encode)
open import Once.Spec.ABI.Layout using (Cell; Layout; Written; words; l-unit; l-int; l-float; l-pair; l-inl; l-inr)
open import Once.ABI.Laws using (layout-length)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack)
open import Once.LinCore.Moves {FS} using (store-same)
open import Once.LinCore.Machine.ReadLocal {FS} using (Lo; write-lo; zeros-lo; typed-lo; lo-≤)
open MemOps {FS} using (readLoc; writeLoc)
open AbstractExec {FS} using (writeTyped; writeZeros; zero-word; tsize)
open FrameSemantics FS using (Frame)
open Machine M using (State)
open Convention κ using (word-bytes)
open Call M κ tn using (F; WordsAt; []; _∷_)
open import Once.Adequacy.ArchCorrectness.FlatCore.ArgumentEncoded FS M κ tn word word-int word-flt word-tag
  using (Encodes; encodes)
open Encodes

ty : S.BTy → Type
ty = S.⌜_⌝ {0}

-- a Spec value as the machine's: a float by its encoding
stored : ∀ b → S.⟦ b ⟧ᵇ → ⟦ ty b ⟧
stored S.unit      v        = v
stored S.void      v        = v
stored S.int       v        = v
stored S.float     v        = encode F v
stored (a S.* b)   (x , y)  = stored a x , stored b y
stored (a S.+ b)   (inj₁ x) = inj₁ (stored a x)
stored (a S.+ b)   (inj₂ y) = inj₂ (stored b y)

-- the contract's size of a base type is the machine's
words-tsize : ∀ b → words b ≡ tsize (ty b)
words-tsize S.unit    = refl
words-tsize S.void    = refl
words-tsize S.int     = refl
words-tsize S.float   = refl
words-tsize (a S.* b) = cong₂ _+_ (words-tsize a) (words-tsize b)
words-tsize (a S.+ b) = cong₂ (λ m n → suc (m ⊔ n)) (words-tsize a) (words-tsize b)

------------------------------------------------------------------------
-- Ranges of slots
------------------------------------------------------------------------
private
  step : ∀ base m k → (base + m * word-bytes) + k * word-bytes ≡ base + (m + k) * word-bytes
  step base m k = trans (+-assoc base (m * word-bytes) (k * word-bytes)) (cong (base +_) (sym (*-distribʳ-+ word-bytes m k)))

  -- a range, then the one after it
  join : ∀ {s ls f j base} m n → Encodes s ls (AtStack f j) base m → Encodes s ls (AtStack f (m + j)) (base + m * word-bytes) n
       → Encodes s ls (AtStack f j) base (m + n)
  join {s} {ls} {f} {j} {base} m n p q = encodes λ i lt r → go i lt r (i <? m)
    where
      go : ∀ i {v} → i < m + n → readLoc ls (AtStack f (i + j)) ≡ just v → Dec (i < m)
         → Machine.load M s (base + i * word-bytes) ≡ just (word v)
      go i lt r (yes l) = word-at p i l r
      go i lt r (no ¬l) =
        trans (cong (Machine.load M s) (sym (trans (step base m k) (cong (λ x → base + x * word-bytes) mk))))
          (word-at q k (+-cancelˡ-< m k n (subst (_< m + n) (sym mk) lt))
            (trans (cong (λ x → readLoc ls (AtStack f x)) (trans (sym (+-assoc k m j)) (cong (_+ j) (trans (+-comm k m) mk)))) r))
        where k  = i ∸ m
              mk = m+[n∸m]≡n {m} {i} (≮⇒≥ ¬l)

  -- kept by what writes past it
  keep : ∀ {s ls ls′ f j base} m → (∀ l → Lo (m + j) l → readLoc ls′ l ≡ readLoc ls l)
       → Encodes s ls (AtStack f j) base m → Encodes s ls′ (AtStack f j) base m
  keep {f = f} {j} m same p = encodes λ i lt r → word-at p i lt (trans (sym (same (AtStack f (i + j)) (+-monoˡ-< j lt))) r)

  none : ∀ {s ls loc base} → Encodes s ls loc base 0
  none = encodes λ i ()

  one : ∀ {s ls f j base} w → Machine.load M s base ≡ just (word w) → Encodes s (writeLoc ls (AtStack f j) w) (AtStack f j) base 1
  one {s} {ls} {f} {j} {base} w e = encodes go
    where
      go : ∀ i {v} → i < 1 → readLoc (writeLoc ls (AtStack f j) w) (AtStack f (i + j)) ≡ just v
         → Machine.load M s (base + i * word-bytes) ≡ just (word v)
      go zero    _ r = trans (cong (Machine.load M s) (+-identityʳ base))
                         (trans e (cong (λ x → just (word x)) (just-injective (trans (sym (store-same ls f j w)) r))))
      go (suc i) (s≤s ())

  -- one word, then those from the next
  cons : ∀ {s ls f j base} n → Encodes s ls (AtStack f j) base 1 → Encodes s ls (AtStack f (suc j)) (base + word-bytes) n
       → Encodes s ls (AtStack f j) base (suc n)
  cons {s} {ls} {f} {j} {base} n p q =
    join 1 n p (subst (λ k → Encodes s ls (AtStack f (suc j)) (base + k) n) (sym (+-identityʳ word-bytes)) q)

  split : ∀ {s base} ws {vs} → WordsAt s base (ws ++ vs) → WordsAt s base ws × WordsAt s (base + length ws * word-bytes) vs
  split {s} {base} []       {vs} p       = [] , subst (λ a → WordsAt s a vs) (sym (+-identityʳ base)) p
  split {s} {base} (w ∷ ws) {vs} (e ∷ p) =
    e ∷ proj₁ r , subst (λ a → WordsAt s a vs) (+-assoc base word-bytes (length ws * word-bytes)) (proj₂ r)
    where r = split ws p

  zeros : ∀ {s ls f j base} pad → All (_≡ just 0) pad → WordsAt s base pad
        → Encodes s (writeZeros (length pad) (AtStack f j) ls) (AtStack f j) base (length pad)
  zeros []        _            _       = none
  zeros {s} {ls} {f} {j} (_ ∷ pad) (refl ∷ zs) (e ∷ p) =
    cons (length pad)
      (keep 1 (λ l lo → zeros-lo (length pad) f (suc j) (writeLoc ls (AtStack f j) zero-word) l lo)
        (one zero-word (trans e (cong just (sym (word-int 0))))))
      (zeros pad zs p)

------------------------------------------------------------------------
-- THE LEMMA
------------------------------------------------------------------------
private
  -- a sum: its tag, its payload (`t` words, laid out `ws`), zero words to the larger side
  sum-enc : ∀ {s ls f j base t} M′ n ws pad → length ws ≡ t → length (ws ++ pad) ≡ M′ → All (_≡ just 0) pad
          → (write : LocState FS → LocState FS)
          → (∀ s₀ l → Lo (suc j) l → readLoc (write s₀) l ≡ readLoc s₀ l)
          → (∀ s₀ → Encodes s (write s₀) (AtStack f (suc j)) (base + word-bytes) t)
          → Machine.load M s base ≡ just n → WordsAt s (base + word-bytes) (ws ++ pad)
          → Encodes s (writeZeros (M′ ∸ t) (AtStack f (suc t + j)) (write (writeLoc ls (AtStack f j) (SV-Tag n)))) (AtStack f j) base (suc M′)
  sum-enc {s} {ls} {f} {j} {base} {t} M′ n ws pad refl refl zs write low pay tg ws-at =
    subst (λ k → Encodes s (writeZeros k (AtStack f (suc t + j)) S1) (AtStack f j) base (suc M′)) (sym z-is)
      (subst (Encodes s S2 (AtStack f j) base) (cong suc (sym (length-++ ws)))
        (cons (t + length pad) tag (join t (length pad) payload padding)))
    where
      S0 = writeLoc ls (AtStack f j) (SV-Tag n)
      S1 = write S0
      S2 = writeZeros (length pad) (AtStack f (suc t + j)) S1
      z-is : M′ ∸ t ≡ length pad
      z-is = trans (cong (_∸ t) (length-++ ws)) (m+n∸m≡n t (length pad))
      past : ∀ l → Lo (suc t + j) l → readLoc S2 l ≡ readLoc S1 l
      past l lo = zeros-lo (length pad) f (suc t + j) S1 l lo
      tag = keep 1 (λ l lo → trans (past l (lo-≤ l (s≤s (m≤n+m j t)) lo)) (low S0 l lo))
                 (one {ls = ls} (SV-Tag n) (trans tg (cong just (sym (word-tag n)))))
      payload = keep t (λ l lo → past l (subst (λ k → Lo k l) (+-suc t j) lo)) (pay S0)
      padding = subst (λ k → Encodes s S2 (AtStack f k) ((base + word-bytes) + t * word-bytes) (length pad)) (sym (+-suc t j))
                  (zeros pad zs (proj₂ (split ws ws-at)))

answer-encoded : ∀ {b v ws s ls f j base} → Layout (Written F) b v ws → WordsAt s base ws
               → Encodes s (writeTyped (ty b) (stored b v) (AtStack f j) ls) (AtStack f j) base (tsize (ty b))
answer-encoded l-unit p = none
answer-encoded {v = v} l-int (e ∷ []) = one (SV-Lit fits-int v) (trans e (cong just (sym (word-int v))))
answer-encoded {v = v} (l-float refl) (e ∷ []) = one (SV-Lit fits-float (encode F v)) (trans e (cong just (sym (word-flt (encode F v)))))
answer-encoded {a S.* b} {x , y} {s = s} {ls} {f} {j} {base} (l-pair {ws = ws} {vs = vs} p q) ws-at =
  join (tsize (ty a)) (tsize (ty b))
    (keep (tsize (ty a)) (λ l lo → typed-lo (ty b) (stored b y) f (tsize (ty a) + j) _ l lo) (answer-encoded p (proj₁ parts)))
    (answer-encoded q (subst (λ k → WordsAt s (base + k * word-bytes) vs) (trans (layout-length p) (words-tsize a)) (proj₂ parts)))
  where parts = split ws ws-at
answer-encoded {a S.+ b} {inj₁ x} {s = s} {f = f} {j} (l-inl {ws = ws} {pad = pad} p len zs) (e ∷ ws-at) =
  sum-enc (tsize (ty a) ⊔ tsize (ty b)) 0 ws pad (trans (layout-length p) (words-tsize a)) (trans len (cong₂ _⊔_ (words-tsize a) (words-tsize b))) zs
    (writeTyped (ty a) (stored a x) (AtStack f (suc j)))
    (λ s₀ → typed-lo (ty a) (stored a x) f (suc j) s₀)
    (λ s₀ → answer-encoded p (proj₁ (split ws ws-at))) e ws-at
answer-encoded {a S.+ b} {inj₂ y} {s = s} {f = f} {j} (l-inr {vs = vs} {pad = pad} q len zs) (e ∷ ws-at) =
  sum-enc (tsize (ty a) ⊔ tsize (ty b)) 1 vs pad (trans (layout-length q) (words-tsize b)) (trans len (cong₂ _⊔_ (words-tsize a) (words-tsize b))) zs
    (writeTyped (ty b) (stored b y) (AtStack f (suc j)))
    (λ s₀ → typed-lo (ty b) (stored b y) f (suc j) s₀)
    (λ s₀ → answer-encoded q (proj₁ (split vs ws-at))) e ws-at
