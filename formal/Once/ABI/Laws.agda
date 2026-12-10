-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.ABI.Laws — the laws of `Once.Spec.ABI` (plan 0.111 S1, D767).
--
-- The Spec states the layout and the call; these are their proofs (not Spec:
-- checked, never trusted):
--   * the layout is length-exact and total (padding by zeros, as the image
--     writes it, D451);
--   * on (×, 1) it is strict monoidal: `words` is a monoid homomorphism and
--     the associator and unitors of × relate to identities on words;
--   * reading words back gives the value read at the target (`layout-read`),
--     so the machine's observation of an argument is the value the caller
--     asked at (`decode-asks`);
--   * every state holds the unit argument (it has no words).
------------------------------------------------------------------------

module Once.ABI.Laws where

open import Data.Empty using (⊥-elim)
open import Data.List using (List; []; _∷_; _++_; length; drop; replicate)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++; length-replicate)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_; _∸_)
open import Data.Nat.Properties using (m+n∸m≡n; m+[n∸m]≡n; m≤m⊔n; m≤n⊔m)
open import Data.Product using (Σ-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁; inj₂)
open import Data.Sum.Properties using (inj₁-injective; inj₂-injective)
open import Data.Unit using (tt)
open import Function.Bundles using (_⇔_; mk⇔)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Signature using (BTy; unit; void; int; float; ⟦_⟧ᵇ)
import Once.Spec.Signature as S
open import Once.Spec.Word using (Carrier)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.Spec.Boundary using (readAt)
open import Once.Spec.Float.Dyadic using (FloatFormat)
open import Once.Spec.Float.Encoding using (encode; decode)
open import Once.Spec.Float.Value using (fitV)
open import Once.Float.EncodingLaws using (decode-encode)
open import Once.Metatheory.Float.Range using (InRange; fitV-inRange)
open import Once.Spec.ABI.Layout using (words; Layout; l-unit; l-int; l-float; l-pair; l-inl; l-inr; readWords; after; both)
open import Once.Spec.ABI using (Machine; Convention; module Call; absent; in-reg; by-ref)

------------------------------------------------------------------------
-- Lists
------------------------------------------------------------------------

private
  drop-length : ∀ (xs ys : List Carrier) → drop (length xs) (xs ++ ys) ≡ ys
  drop-length []       ys = refl
  drop-length (x ∷ xs) ys = drop-length xs ys

------------------------------------------------------------------------
-- The layout's size and totality
------------------------------------------------------------------------

module _ {F : FloatFormat} where

  layout-length : ∀ {b v ws} → Layout F b v ws → length ws ≡ words b
  layout-length l-unit                    = refl
  layout-length l-int                     = refl
  layout-length l-float                   = refl
  layout-length (l-pair {ws = ws} p q)    = trans (length-++ ws) (cong₂ _+_ (layout-length p) (layout-length q))
  layout-length (l-inl _ len)             = cong suc len
  layout-length (l-inr _ len)             = cong suc len

  private
    -- a payload of m words padded with zeros to n ≥ m words
    padded : ∀ (ws : List Carrier) {m n} → length ws ≡ m → m Data.Nat.≤ n
           → length (ws ++ replicate (n ∸ m) 0) ≡ n
    padded ws {m} {n} len m≤n =
      trans (length-++ ws) (trans (cong₂ _+_ len (length-replicate (n ∸ m))) (m+[n∸m]≡n m≤n))

  layout-total : ∀ (b : BTy) (v : ⟦ b ⟧ᵇ) → Σ[ ws ∈ List Carrier ] Layout F b v ws
  layout-total unit      tt       = [] , l-unit
  layout-total void      ()
  layout-total int       v        = v ∷ [] , l-int
  layout-total float     v        = encode F v ∷ [] , l-float
  layout-total (a S.* b) (x , y)  = pair (layout-total a x) (layout-total b y)
    where
      pair : Σ[ ws ∈ List Carrier ] Layout F a x ws → Σ[ vs ∈ List Carrier ] Layout F b y vs
           → Σ[ us ∈ List Carrier ] Layout F (a S.* b) (x , y) us
      pair (ws , p) (vs , q) = ws ++ vs , l-pair p q
  layout-total (a S.+ b) (inj₁ x) = left (layout-total a x)
    where
      left : Σ[ ws ∈ List Carrier ] Layout F a x ws → Σ[ us ∈ List Carrier ] Layout F (a S.+ b) (inj₁ x) us
      left (ws , p) = 0 ∷ ws ++ replicate ((words a ⊔ words b) ∸ words a) 0
                    , l-inl p (padded ws (layout-length p) (m≤m⊔n (words a) (words b)))
  layout-total (a S.+ b) (inj₂ y) = right (layout-total b y)
    where
      right : Σ[ vs ∈ List Carrier ] Layout F b y vs → Σ[ us ∈ List Carrier ] Layout F (a S.+ b) (inj₂ y) us
      right (vs , q) = 1 ∷ vs ++ replicate ((words a ⊔ words b) ∸ words b) 0
                     , l-inr q (padded vs (layout-length q) (m≤n⊔m (words a) (words b)))

------------------------------------------------------------------------
-- Strict monoidal on (×, 1)
------------------------------------------------------------------------

  -- `words` is a monoid homomorphism (BTy, *, unit) → (ℕ, +, 0)
  words-unit : words unit ≡ 0
  words-unit = refl

  words-* : ∀ a b → words (a S.* b) ≡ words a + words b
  words-* a b = refl

  -- the associator relates to the identity on words
  layout-assoc : ∀ {a b c x y z ws}
               → Layout F ((a S.* b) S.* c) ((x , y) , z) ws ⇔ Layout F (a S.* (b S.* c)) (x , (y , z)) ws
  layout-assoc = mk⇔ to from
    where
      to : ∀ {a b c x y z ws} → Layout F ((a S.* b) S.* c) ((x , y) , z) ws → Layout F (a S.* (b S.* c)) (x , (y , z)) ws
      to (l-pair (l-pair {ws = ws₁} {vs = ws₂} p q) {- c -} r') =
        subst (Layout F _ _) (sym (++-assoc ws₁ ws₂ _)) (l-pair p (l-pair q r'))
      from : ∀ {a b c x y z ws} → Layout F (a S.* (b S.* c)) (x , (y , z)) ws → Layout F ((a S.* b) S.* c) ((x , y) , z) ws
      from (l-pair {ws = ws₁} p (l-pair {ws = ws₂} {vs = ws₃} q r')) =
        subst (Layout F _ _) (++-assoc ws₁ ws₂ ws₃) (l-pair (l-pair p q) r')

  -- the unitors relate to the identity on words
  layout-unitˡ : ∀ {a x ws} → Layout F (unit S.* a) (tt , x) ws ⇔ Layout F a x ws
  layout-unitˡ = mk⇔ to from
    where
      to : ∀ {a x ws} → Layout F (unit S.* a) (tt , x) ws → Layout F a x ws
      to (l-pair l-unit p) = p
      from : ∀ {a x ws} → Layout F a x ws → Layout F (unit S.* a) (tt , x) ws
      from p = l-pair l-unit p

  layout-unitʳ : ∀ {a x ws} → Layout F (a S.* unit) (x , tt) ws ⇔ Layout F a x ws
  layout-unitʳ = mk⇔ to from
    where
      to : ∀ {a x ws} → Layout F (a S.* unit) (x , tt) ws → Layout F a x ws
      to (l-pair {ws = ws₁} p l-unit) = subst (Layout F _ _) (sym (++-identityʳ ws₁)) p
      from : ∀ {a x ws} → Layout F a x ws → Layout F (a S.* unit) (x , tt) ws
      from {ws = ws} p = subst (Layout F _ _) (++-identityʳ ws) (l-pair p l-unit)

------------------------------------------------------------------------
-- Reading back
------------------------------------------------------------------------

module _ (tn : TargetNum) where
  private
    F = TargetNum.float-format tn

  -- a value AT THE TARGET (`readAt` leaves it as it is) is read back from its
  -- layout, whatever follows it
  layout-read : ∀ {b v ws} → Layout F b v ws → readAt tn b v ≡ v
              → ∀ rest → readWords F b (ws ++ rest) ≡ just (v , rest)
  layout-read l-unit _ rest = refl
  layout-read l-int  _ rest = refl
  layout-read (l-float {v = v}) fit rest =
    cong (λ u → just (u , rest)) (decode-encode F v (subst (InRange F) fit (fitV-inRange F v)))
  layout-read {S._*_ a b} {x , y} (l-pair {ws = ws} {vs = vs} p q) fit rest =
    trans (cong (λ us → both (readWords F a us) (readWords F b)) (++-assoc ws vs rest))
      (trans (cong (λ m → both m (readWords F b)) (layout-read p (cong proj₁ fit) (vs ++ rest)))
        (cong (after (λ y′ → x , y′) 0) (layout-read q (cong proj₂ fit) rest)))
  layout-read {S._+_ a b} (l-inl {ws = ws} {pad = pad} p len) fit rest =
    trans (cong (λ us → after inj₁ ((words a ⊔ words b) ∸ words a) (readWords F a us)) (++-assoc ws pad rest))
      (trans (cong (after inj₁ ((words a ⊔ words b) ∸ words a)) (layout-read p (inj₁-injective fit) (pad ++ rest)))
        (trans (cong (λ k → just (_ , drop k (pad ++ rest))) (pad-is ws pad (layout-length p) len))
          (cong (λ us → just (_ , us)) (drop-length pad rest))))
    where
      pad-is : ∀ (ws pad : List Carrier) {m n} → length ws ≡ m → length (ws ++ pad) ≡ n → n ∸ m ≡ length pad
      pad-is ws pad {m} lw lwp =
        trans (cong (_∸ m) (sym lwp)) (trans (cong (_∸ m) (trans (length-++ ws) (cong (_+ length pad) lw))) (m+n∸m≡n m (length pad)))
  layout-read {S._+_ a b} (l-inr {vs = vs} {pad = pad} q len) fit rest =
    trans (cong (λ us → after inj₂ ((words a ⊔ words b) ∸ words b) (readWords F b us)) (++-assoc vs pad rest))
      (trans (cong (after inj₂ ((words a ⊔ words b) ∸ words b)) (layout-read q (inj₂-injective fit) (pad ++ rest)))
        (trans (cong (λ k → just (_ , drop k (pad ++ rest))) (pad-is vs pad (layout-length q) len))
          (cong (λ us → just (_ , us)) (drop-length pad rest))))
    where
      pad-is : ∀ (ws pad : List Carrier) {m n} → length ws ≡ m → length (ws ++ pad) ≡ n → n ∸ m ≡ length pad
      pad-is ws pad {m} lw lwp =
        trans (cong (_∸ m) (sym lwp)) (trans (cong (_∸ m) (trans (length-++ ws) (cong (_+ length pad) lw))) (m+n∸m≡n m (length pad)))

------------------------------------------------------------------------
-- The call
------------------------------------------------------------------------

module _ {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) where
  open Machine M using (State; reg)
  open Convention κ using (arg)
  open Call M κ tn

  -- the unit argument has no words: every state holds it
  unit-arg : ∀ s → s ⊩ᵃ unit ∋ tt
  unit-arg s = [] , l-unit , at-none

  private
    loadWords-at : ∀ {s x ws} → WordsAt s x ws → loadWords s x (length ws) ≡ just ws
    loadWords-at []         = refl
    loadWords-at (e ∷ rest) = cong₂ (Data.Maybe.zipWith _∷_) e (loadWords-at rest)

    wordsOf-at : ∀ {s p ws n} → At s arg (reg s arg) p ws → length ws ≡ n → wordsOf s p n ≡ just ws
    wordsOf-at at-none       _   = refl
    wordsOf-at (at-reg e)    _   = cong (λ w → just (w ∷ [])) e
    wordsOf-at {s} (at-mem _ ws-at) len = trans (cong (loadWords s (reg s arg)) (sym len)) (loadWords-at ws-at)

  -- the machine reads the argument the caller asked at (D383)
  decode-asks : ∀ {a v s} → s ⊩ᵃ a ∋ v → readAt tn a v ≡ v → decode-arg s a ≡ just v
  decode-asks {a} {v} {s} (ws , lay , at) fit =
    trans (cong (λ m → Data.Maybe.map proj₁ (m Data.Maybe.>>= readWords F a)) (wordsOf-at at (layout-length lay)))
      (cong (Data.Maybe.map proj₁)
        (trans (cong (readWords F a) (sym (++-identityʳ ws))) (layout-read tn lay fit [])))
