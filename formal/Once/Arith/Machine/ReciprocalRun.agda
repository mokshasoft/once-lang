-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.ReciprocalRun — plan 0.159 P1: the code `Reciprocal.Divide.divide` writes computes the
-- division by a literal, on any machine that has its instructions (`ReciprocalSem`: each one a block over the
-- registers as a model, `RegModel`). The arithmetic is `ReciprocalLaws`'; here are the registers alone: what each
-- instruction leaves where, and that only `t`, `lo`, `hi` and `tmp` are written.
------------------------------------------------------------------------

module Once.Arith.Machine.ReciprocalRun where

open import Data.Nat.Base using (ℕ; zero; suc; _<_; _≤ᵇ_; _^_; _∸_)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∨_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Integer.Base using (+_)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Once.Spec.Word using (module Width)
open import Once.Arith.Machine.Reciprocal using (ReciprocalArch; module Divide; reciprocal)
import Once.Arith.Machine.RegModel
import Once.Arith.Machine.ReciprocalLaws

-- a machine with the division's instructions
record ReciprocalSem (A : ReciprocalArch) : Set₁ where
  open ReciprocalArch A
  open Width bits
  field
    b          : ℕ
    bits-wide  : bits ≡ suc b
    S          : Set
    get        : S → Reg → ℕ
    Same       : S → S → Set
    same-refl  : ∀ {s} → Same s s
    same-trans : ∀ {s₁ s₂ s₃} → Same s₁ s₂ → Same s₂ s₃ → Same s₁ s₃
    Steps      : S → List Ins → S → Set
    steps-[]   : ∀ {s} → Steps s [] s
    steps-++   : ∀ {s₁ s₂ s₃ is js} → Steps s₁ is s₂ → Steps s₂ js s₃ → Steps s₁ (is ++ js) s₃
    eqR-true   : ∀ {x y} → eqR x y ≡ true → x ≡ y
    eqR-refl   : ∀ x → eqR x x ≡ true
    lo-hi      : eqR lo hi ≡ false
    tmp-lo     : eqR tmp lo ≡ false
    tmp-hi     : eqR tmp hi ≡ false

  module M  = Once.Arith.Machine.RegModel eqR eqR-true get Same same-trans Steps steps-++
  module RL = Once.Arith.Machine.ReciprocalLaws bits b bits-wide

  field
    movR-blk  : ∀ d x f → M.Blk (movR d x ∷ []) f (M.upd f d (f x))
    movN-blk  : ∀ d n f → M.Blk (movN d n ∷ []) f (M.upd f d (norm n))
    -- the product's low word is not read
    mulHi-blk : ∀ a f → Σ ℕ (λ l → M.Blk (mulHi a ∷ []) f (M.upd (M.upd f lo l) hi (RL.highW (f lo) (f a))))
    subR-blk  : ∀ d x f → M.Blk (subR d x ∷ []) f (M.upd f d (f d ⊖ f x))
    addR-blk  : ∀ d x y f → M.Blk (addR d x y ∷ []) f (M.upd f d (f x ⊕ f y))
    sarN-blk  : ∀ d n f → M.Blk (sarN d n ∷ []) f (M.upd f d (RL.sarW (f d) n))
    mulN-blk  : ∀ d x n f → M.Blk (mulN d x n ∷ []) f (M.upd f d (f x ⊗ fromℤ (+ n)))

module Run {A : ReciprocalArch} (X : ReciprocalSem A) where
  open ReciprocalArch A
  open ReciprocalSem X
  open Width bits
  open Divide A
  open M using (Model; Blk; upd; blk-++; upd-miss; upd-hit)

  -- a register the division writes none of
  Out : Reg → Set
  Out r = (eqR r lo ≡ false) × (eqR r hi ≡ false) × (eqR r tmp ≡ false)

  -- what a division's code leaves: the answer in `t`, the registers out of `lo`, `hi`, `tmp` and `t` kept
  Post : List Ins → Model → Reg → ℕ → Set
  Post is f t v = Σ Model (λ g → Blk is f g × (g t ≡ v) × (∀ r → eqR r t ≡ false → Out r → g r ≡ f r))

  -- the quotient or the remainder
  ans : Bool → ℕ → ℕ → ℕ
  ans false x n = x /ˢ fromℤ (+ n)
  ans true  x n = x %ˢ fromℤ (+ n)

  private
    nothing-blk : ∀ {f g} → (∀ r → f r ≡ g r) → Blk [] f g
    nothing-blk e s R = s , steps-[] , (λ r → trans (R r) (e r)) , same-refl

    hit : ∀ f d v → upd f d v d ≡ v
    hit f d v = upd-hit f d v d (eqR-refl d)

    true≢false : ∀ {P : Set} → true ≡ false → P
    true≢false ()

    flip : ∀ x y → eqR x y ≡ false → eqR y x ≡ false
    flip x y e = go (eqR y x) refl
      where
        go : ∀ c → eqR y x ≡ c → eqR y x ≡ false
        go false q = q
        go true  q = true≢false (trans (sym (subst (λ z → eqR x z ≡ true) (sym (eqR-true q)) (eqR-refl x))) e)

  mvR-blk : ∀ d x f → Blk (mvR d x) f (upd f d (f x))
  mvR-blk d x f = go (eqR d x) refl
    where
      go : ∀ c → eqR d x ≡ c → Blk (if c then [] else movR d x ∷ []) f (upd f d (f x))
      go true  e = nothing-blk (M.upd-self f d x e)
      go false e = movR-blk d x f

  -- the answer past a first block that keeps the registers out of the three
  private
    after : ∀ {is js f g t v} → Blk is f g → (∀ r → Out r → g r ≡ f r) → Post js g t v → Post (is ++ js) f t v
    after b k (h , c , e , kp) = h , blk-++ b c , e , (λ r et o → trans (kp r et o) (k r o))

  -- the registers of one division: `x` in `a`, the product's high word in one of the product's registers `q`, the other `o`
  module Pair (q o a : Reg) (qo : eqR q o ≡ false) (aq : eqR a q ≡ false) (ao : eqR a o ≡ false)
              (q-out : ∀ r → Out r → eqR r q ≡ false) (o-out : ∀ r → Out r → eqR r o ≡ false) where

    sarS-blk : ∀ s f → f q < modulus → Blk (sarS q s) f (upd f q (RL.sarW (f q) s))
    sarS-blk zero    f lt = nothing-blk (λ r → go r (eqR r q) refl)
      where
        go : ∀ r c → eqR r q ≡ c → f r ≡ (if c then RL.sarW (f q) 0 else f r)
        go r true  e = trans (cong f (eqR-true e)) (sym (RL.sarW-0 (f q) lt))
        go r false e = refl
    sarS-blk (suc s) f lt = sarN-blk q (suc s) f

    -- `signed`: the high word shifted, less the dividend's sign
    signed-blk : ∀ s f x p → f a ≡ x → f q ≡ p → p < modulus
               → Σ Model (λ g → Blk (signed q o a s) f g × (g q ≡ RL.sarW p s ⊖ RL.sarW x (bits ∸ 1)) × (g a ≡ x) × (∀ r → Out r → g r ≡ f r))
    signed-blk s f x p refl refl lt =
      let f₁ = upd f o (f a)
          f₂ = upd f₁ o (RL.sarW (f₁ o) (bits ∸ 1))
          q₂ : f₂ q ≡ f q
          q₂ = trans (upd-miss f₁ o _ q qo) (upd-miss f o _ q qo)
          f₃ = upd f₂ q (RL.sarW (f₂ q) s)
          f₄ = upd f₃ q (f₃ q ⊖ f₃ o)
          o₃ : f₃ o ≡ RL.sarW (f a) (bits ∸ 1)
          o₃ = trans (upd-miss f₂ q _ o (flip q o qo)) (trans (hit f₁ o _) (cong (λ w → RL.sarW w (bits ∸ 1)) (hit f o _)))
          keep : ∀ r → eqR r q ≡ false → eqR r o ≡ false → f₄ r ≡ f r
          keep r rq ro = trans (upd-miss f₃ q _ r rq) (trans (upd-miss f₂ q _ r rq) (trans (upd-miss f₁ o _ r ro) (upd-miss f o _ r ro)))
      in f₄ , blk-++ (movR-blk o a f) (blk-++ (sarN-blk o (bits ∸ 1) f₁)
                (blk-++ (sarS-blk s f₂ (subst (_< modulus) (sym q₂) lt)) (subR-blk q o f₃)))
         , trans (hit f₃ q _) (cong₂ _⊖_ (trans (hit f₂ q _) (cong (λ w → RL.sarW w s) q₂)) o₃)
         , keep a aq ao , (λ r out → keep r (q-out r out) (o-out r out))

    -- `answer`: the quotient copied, or the remainder formed (in `a` where `t` is `o`: `a` is then `tmp`)
    answer-blk : ∀ t m rem f x → suc m < half → x < modulus → f a ≡ x → f q ≡ x /ˢ fromℤ (+ suc m) → (eqR t o ≡ true → a ≡ tmp)
               → Post (answer t q o a (suc m) rem) f t (ans rem x (suc m))
    answer-blk t m false f x nH lt ea eq tm =
      upd f t (f q) , mvR-blk t q f , trans (hit f t _) eq , (λ r rt _ → upd-miss f t _ r rt)
    answer-blk t m true  f x nH lt ea eq tm = go (eqR t o) refl
      where
        n = suc m
        f₁ = upd f o (f q ⊗ fromℤ (+ n))
        a₁ : f₁ a ≡ x
        a₁ = trans (upd-miss f o _ a ao) ea
        val : ∀ u w → u ≡ x → w ≡ f q ⊗ fromℤ (+ n) → u ⊖ w ≡ x %ˢ fromℤ (+ n)
        val u w eu ew = trans (cong₂ _⊖_ eu (trans ew (cong (_⊗ fromℤ (+ n)) eq))) (RL.remW m nH x lt)

        go : ∀ c → eqR t o ≡ c
           → Post (mulN o q n ∷ (if c then subR a o ∷ mvR t a else mvR t a ++ subR t o ∷ [])) f t (x %ˢ fromℤ (+ n))
        go true e =
          let f₂ = upd f₁ a (f₁ a ⊖ f₁ o)
          in upd f₂ t (f₂ a) , blk-++ (mulN-blk o q n f) (blk-++ (subR-blk a o f₁) (mvR-blk t a f₂))
             , trans (hit f₂ t _) (trans (hit f₁ a _) (val (f₁ a) (f₁ o) a₁ (hit f o _)))
             , (λ r rt out → trans (upd-miss f₂ t _ r rt)
                 (trans (upd-miss f₁ a _ r (subst (λ z → eqR r z ≡ false) (sym (tm e)) (proj₂ (proj₂ out)))) (upd-miss f o _ r (o-out r out))))
        go false e =
          let f₂ = upd f₁ t (f₁ a)
          in upd f₂ t (f₂ t ⊖ f₂ o) , blk-++ (mulN-blk o q n f) (blk-++ (mvR-blk t a f₁) (subR-blk t o f₂))
             , trans (hit f₂ t _) (val (f₂ t) (f₂ o) (trans (hit f₁ t _) a₁) (trans (upd-miss f₁ t _ o (flip t o e)) (hit f o _)))
             , (λ r rt out → trans (upd-miss f₂ t _ r rt) (trans (upd-miss f₁ t _ r rt) (upd-miss f o _ r (o-out r out))))

    -- the two, from the high word in `q`
    rest-blk : ∀ t m rem M s f x → (nH : suc m < half) (lt : x < modulus) (G : RL.Good (suc m) M s)
             → f a ≡ x → f q ≡ RL.prodW m M s G nH x lt → (eqR t o ≡ true → a ≡ tmp)
             → Post (signed q o a s ++ answer t q o a (suc m) rem) f t (ans rem x (suc m))
    rest-blk t m rem M s f x nH lt G ea eq tm =
      let (g , bl , gq , ga , kp) = signed-blk s f x _ ea eq (RL.prodW< m M s G nH x lt)
      in after bl kp (answer-blk t m rem g x nH lt ga (trans gq (RL.quotW m M s G nH x lt)) tm)

  -- ★ the product's registers loaded, then the quotient, of a dividend in none of them
  quotient-blk : ∀ t a m rem M s f → RL.Good (suc m) M s → suc m < half → f a < modulus
               → eqR a lo ≡ false → eqR a hi ≡ false → (eqR t lo ≡ true → a ≡ tmp) → (eqR t hi ≡ true → a ≡ tmp)
               → Post (quotient t a (suc m) rem (M , s)) f t (ans rem (f a) (suc m))
  quotient-blk t a m rem M s f G nH lt al ah tl th =
    after (blk-++ (movN-blk lo M f) (proj₂ (mulHi-blk a f₁))) (λ r o → keep r (proj₁ o) (proj₁ (proj₂ o)))
      (go (2 ^ (bits ∸ 1) ≤ᵇ M) refl)
    where
      f₁ fₗ f₂ : Model
      f₁ = upd f lo (norm M)
      fₗ = upd f₁ lo (proj₁ (mulHi-blk a f₁))
      f₂ = upd fₗ hi (RL.highW (f₁ lo) (f₁ a))

      keep : ∀ r → eqR r lo ≡ false → eqR r hi ≡ false → f₂ r ≡ f r
      keep r rl rh = trans (upd-miss fₗ hi _ r rh) (trans (upd-miss f₁ lo _ r rl) (upd-miss f lo _ r rl))

      a₂ : f₂ a ≡ f a
      a₂ = keep a al ah

      hi₂ : f₂ hi ≡ RL.highW (norm M) (f a)
      hi₂ = trans (hit fₗ hi _) (cong₂ RL.highW (hit f lo _) (upd-miss f lo _ a al))

      module HL = Pair hi lo a (flip lo hi lo-hi) ah al (λ r o → proj₁ (proj₂ o)) (λ r o → proj₁ o)
      module LH = Pair lo hi a lo-hi al ah (λ r o → proj₁ o) (λ r o → proj₁ (proj₂ o))

      go : ∀ c → (2 ^ (bits ∸ 1) ≤ᵇ M) ≡ c
         → Post (if c then addR lo hi a ∷ signed lo hi a s ++ answer t lo hi a (suc m) rem
                      else signed hi lo a s ++ answer t hi lo a (suc m) rem) f₂ t (ans rem (f a) (suc m))
      go false e = HL.rest-blk t m rem M s f₂ (f a) nH lt G a₂ (trans hi₂ (RL.prodW-low m M s G nH (f a) lt e)) tl
      go true  e =
        let f₃ = upd f₂ lo (f₂ hi ⊕ f₂ a)
        in after (addR-blk lo hi a f₂) (λ r o → upd-miss f₂ lo _ r (proj₁ o))
             (LH.rest-blk t m rem M s f₃ (f a) nH lt G (trans (upd-miss f₂ lo _ a al) a₂)
               (trans (hit f₂ lo _) (trans (cong₂ _⊕_ hi₂ a₂) (RL.prodW-high m M s G nH (f a) lt e))) th)

  private
    or-false : ∀ {x y} → (x ∨ y) ≡ false → (x ≡ false) × (y ≡ false)
    or-false {false} e = refl , e
    or-false {true}  ()

  -- ★ the division by a literal
  divide-blk : ∀ t a k rem f → suc k < half → f a < modulus → Post (divide t a (suc k) rem) f t (ans rem (f a) (suc k))
  divide-blk t a zero    false f nH lt = upd f t (f a) , mvR-blk t a f , trans (hit f t _) (sym (RL.div-1 nH (f a) lt)) , (λ r rt _ → upd-miss f t _ r rt)
  divide-blk t a zero    true  f nH lt = upd f t (norm 0) , movN-blk t 0 f , trans (hit f t _) (sym (RL.mod-1 nH (f a) lt)) , (λ r rt _ → upd-miss f t _ r rt)
  divide-blk t a (suc m) rem   f nH lt = go (eqR a lo ∨ eqR a hi ∨ eqR t lo ∨ eqR t hi) refl
    where
      n = suc (suc m)
      R = reciprocal bits (suc m)
      G : RL.Good n (proj₁ R) (proj₂ R)
      G = RL.reciprocal-good m (Data.Nat.Properties.<⇒≤ (Data.Nat.Properties.<-trans nH RL.half<modulus))

      go : ∀ c → (eqR a lo ∨ eqR a hi ∨ eqR t lo ∨ eqR t hi) ≡ c
         → Post (if c then mvR tmp a ++ quotient t tmp n rem R else quotient t a n rem R) f t (ans rem (f a) n)
      go true  e =
        let f₁ = upd f tmp (f a)
            x₁ = hit f tmp (f a)
        in after (mvR-blk tmp a f) (λ r o → upd-miss f tmp _ r (proj₂ (proj₂ o)))
             (subst (λ w → Post (quotient t tmp n rem R) f₁ t (ans rem w n)) x₁
               (quotient-blk t tmp (suc m) rem (proj₁ R) (proj₂ R) f₁ G nH (subst (_< modulus) (sym x₁) lt) tmp-lo tmp-hi (λ _ → refl) (λ _ → refl)))
      go false e =
        let p₁ = or-false e
            p₂ = or-false (proj₂ p₁)
            p₃ = or-false (proj₂ p₂)
        in quotient-blk t a (suc m) rem (proj₁ R) (proj₂ R) f G nH lt (proj₁ p₁) (proj₁ p₂)
             (λ q → true≢false (trans (sym q) (proj₁ p₃))) (λ q → true≢false (trans (sym q) (proj₂ p₃)))
