-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.LivenessConverges (was `VPvConv`, T4b) — plan 0.159, D743 item 4 (`pv`): ★ THE LIVENESS
-- ROUNDS CONVERGE: `VCode.Compile.Check.fixB` holds of `VCode.Compile.Alloc.livesF f` for every `f`.
--
-- A round (`stepL`) is monotone (`step-mono`), so the rounds from the empty
-- sets climb (`chain`). Per name `x`, a round's sets of blocks holding `x`
-- either did not grow — then no later round grows them (`stable-next`) —
-- or grew by a block (`dich`): within `length bs + 1` rounds they stop
-- (`stable-at`), and `livesF`'s `2 + 2·length bs` rounds are past that. A
-- round that stopped early (`eqL`) stopped at an exact fixpoint.
--
-- The early stop's test is a parameter of the last step (`Fix`), with its
-- two facts (sound; `liveIns` unfolds to it). At VAlloc's own test (`eqN`/
-- `eqL`, lifted to its top level, D743 item 4's wiring) the unfolding is
-- `refl` and soundness a short lemma: `fix-ok`, the rounds reach their fixed
-- point for EVERY function (`fixB`). (`fix-ok` was `VPvFix`, merged here by
-- T4b: one concern, and the wiring's 40 lines are no ownership boundary.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Check.LivenessConverges (fmt : TargetNum) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; s≤s⁻¹; _≡ᵇ_)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-mono-≤; +-suc; +-identityʳ; m≤m+n; n≤1+n; m≤n⇒m<n∨m≡n; 1+n≰n; ≡ᵇ⇒≡)
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_; T)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Compile.Alloc fmt using (eqN; eqL; memN; unionN; minusN; useI; defI; loud; module Walk; lookupL; paramsOf; livesF; liveIns)
open import Once.LinCore.VCode.Compile.Check fmt using (fixB)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ; mem-unionʳ; minus-mem; mem-minus)
open import Once.LinCore.VCode.Check.LivenessRounds fmt using (stepL)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (subN-of)
open import Once.LinCore.VCode.Check.Valid fmt using (mem-union′)

private
  ∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
  ∧-i refl e = e

  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

  ind : Bool → ℕ
  ind true  = 1
  ind false = 0

  ind≤1 : ∀ b → ind b ≤ 1
  ind≤1 true  = s≤s z≤n
  ind≤1 false = z≤n

  ind-mono : ∀ {a b} → (a ≡ true → b ≡ true) → ind a ≤ ind b
  ind-mono {false} h = z≤n
  ind-mono {true}  h = subst (λ z → 1 ≤ ind z) (sym (h refl)) (s≤s z≤n)

  lt-or-ge : ∀ l n → (l < n) ⊎ (n ≤ l)
  lt-or-ge l       zero    = inj₂ z≤n
  lt-or-ge zero    (suc n) = inj₁ (s≤s z≤n)
  lt-or-ge (suc l) (suc n) = up (lt-or-ge l n)
    where
      up : (l < n) ⊎ (n ≤ l) → (suc l < suc n) ⊎ (suc n ≤ suc l)
      up (inj₁ q) = inj₁ (s≤s q)
      up (inj₂ q) = inj₂ (s≤s q)

  if-dep : ∀ {A : Set} (P : A → Set) b {x y : A} → (b ≡ true → P x) → (b ≡ false → P y) → P (if b then x else y)
  if-dep P true  t f = t refl
  if-dep P false t f = f refl

-- name `x` in `A`'s sets implies in `B`'s
Imp : ℕ → (ℕ → List ℕ) → (ℕ → List ℕ) → Set
Imp x A B = ∀ l → memN x (A l) ≡ true → memN x (B l) ≡ true

----------------------------------------------------------------------
-- ★ a round is monotone
----------------------------------------------------------------------

module _ (x : ℕ) (P : ℕ → List ℕ) (A B : ℕ → List ℕ) (h : Imp x A B) where
  jl-mono : ∀ l as → memN x (Walk.jlive loud A P l as) ≡ true → memN x (Walk.jlive loud B P l as) ≡ true
  jl-mono l as m = side (mem-union′ x as (minusN (A l) (P l)) m)
    where
      side : (memN x as ≡ true) ⊎ (memN x (minusN (A l) (P l)) ≡ true) → memN x (unionN as (minusN (B l) (P l))) ≡ true
      side (inj₁ q) = mem-unionˡ x as (minusN (B l) (P l)) q
      side (inj₂ q) = mem-unionʳ x as (minusN (B l) (P l))
                        (mem-minus x (B l) (P l) (h l (proj₁ (minus-mem x (A l) (P l) q))) (proj₂ (minus-mem x (A l) (P l) q)))

  walk-mono : ∀ c → memN x (proj₁ (Walk.walk3 loud A P c)) ≡ true → memN x (proj₁ (Walk.walk3 loud B P c)) ≡ true
  walk-mono (i ⨾ c) m = side (mem-union′ x (useI i) (minusN (proj₁ (Walk.walk3 loud A P c)) (defI i)) m)
    where
      side : (memN x (useI i) ≡ true) ⊎ (memN x (minusN (proj₁ (Walk.walk3 loud A P c)) (defI i)) ≡ true)
           → memN x (unionN (useI i) (minusN (proj₁ (Walk.walk3 loud B P c)) (defI i))) ≡ true
      side (inj₁ q) = mem-unionˡ x (useI i) (minusN (proj₁ (Walk.walk3 loud B P c)) (defI i)) q
      side (inj₂ q) =
        mem-unionʳ x (useI i) (minusN (proj₁ (Walk.walk3 loud B P c)) (defI i))
          (mem-minus x (proj₁ (Walk.walk3 loud B P c)) (defI i) (walk-mono c (proj₁ (minus-mem x (proj₁ (Walk.walk3 loud A P c)) (defI i) q)))
                     (proj₂ (minus-mem x (proj₁ (Walk.walk3 loud A P c)) (defI i) q)))
  walk-mono (jmp l as) m = jl-mono l as m
  walk-mono (brt t l₀ a₀ l₁ a₁) m = side (mem-union′ x (t ∷ []) (unionN (Walk.jlive loud A P l₀ a₀) (Walk.jlive loud A P l₁ a₁)) m)
    where
      UB = unionN (Walk.jlive loud B P l₀ a₀) (Walk.jlive loud B P l₁ a₁)
      inner : (memN x (Walk.jlive loud A P l₀ a₀) ≡ true) ⊎ (memN x (Walk.jlive loud A P l₁ a₁) ≡ true) → memN x UB ≡ true
      inner (inj₁ q) = mem-unionˡ x (Walk.jlive loud B P l₀ a₀) (Walk.jlive loud B P l₁ a₁) (jl-mono l₀ a₀ q)
      inner (inj₂ q) = mem-unionʳ x (Walk.jlive loud B P l₀ a₀) (Walk.jlive loud B P l₁ a₁) (jl-mono l₁ a₁ q)
      side : (memN x (t ∷ []) ≡ true) ⊎ (memN x (unionN (Walk.jlive loud A P l₀ a₀) (Walk.jlive loud A P l₁ a₁)) ≡ true)
           → memN x (unionN (t ∷ []) UB) ≡ true
      side (inj₁ q) = mem-unionˡ x (t ∷ []) UB q
      side (inj₂ q) = mem-unionʳ x (t ∷ []) UB (inner (mem-union′ x (Walk.jlive loud A P l₀ a₀) (Walk.jlive loud A P l₁ a₁) q))
  walk-mono (ret xs) m = m
  walk-mono leave    ()

map-mono : ∀ x (g g′ : VBlock ℕ → List ℕ) → (∀ b → memN x (g b) ≡ true → memN x (g′ b) ≡ true)
         → ∀ bs l → memN x (lookupL (map g bs) l) ≡ true → memN x (lookupL (map g′ bs) l) ≡ true
map-mono x g g′ h []       l       ()
map-mono x g g′ h (b ∷ bs) zero    m = h b m
map-mono x g g′ h (b ∷ bs) (suc l) m = map-mono x g g′ h bs l m

step-mono : ∀ x bs (L L′ : List (List ℕ)) → Imp x (lookupL L) (lookupL L′) → Imp x (lookupL (stepL bs L)) (lookupL (stepL bs L′))
step-mono x bs L L′ h l m =
  map-mono x (λ b → proj₁ (Walk.walk loud (lookupL L) (paramsOf bs) (VBlock.body b))) (λ b → proj₁ (Walk.walk loud (lookupL L′) (paramsOf bs) (VBlock.body b)))
    (λ b → walk-mono x (paramsOf bs) (lookupL L) (lookupL L′) h (VBlock.body b)) bs l m

----------------------------------------------------------------------
-- ★ the rounds from the empty sets, over one function's blocks
----------------------------------------------------------------------

module Conv (bs : List (VBlock ℕ)) where
  len : ℕ
  len = length bs

  iter : ℕ → List (List ℕ)
  iter zero    = map (λ _ → []) bs
  iter (suc r) = stepL bs (iter r)

  private
    beyond : ∀ (g : VBlock ℕ → List ℕ) bs′ l → length bs′ ≤ l → lookupL (map g bs′) l ≡ []
    beyond g []        l       _       = refl
    beyond g (b ∷ bs′) zero    ()
    beyond g (b ∷ bs′) (suc l) (s≤s q) = beyond g bs′ l q

    bot-empty : ∀ x bs′ l → memN x (lookupL (map (λ (_ : VBlock ℕ) → []) bs′) l) ≡ false
    bot-empty x []        l       = refl
    bot-empty x (b ∷ bs′) zero    = refl
    bot-empty x (b ∷ bs′) (suc l) = bot-empty x bs′ l

  iter-beyond : ∀ x r l → len ≤ l → memN x (lookupL (iter r) l) ≡ false
  iter-beyond x zero    l q = cong (memN x) (beyond (λ _ → []) bs l q)
  iter-beyond x (suc r) l q = cong (memN x) (beyond (λ b → proj₁ (Walk.walk loud (lookupL (iter r)) (paramsOf bs) (VBlock.body b))) bs l q)

  -- the rounds climb
  chain : ∀ x r → Imp x (lookupL (iter r)) (lookupL (iter (suc r)))
  chain x zero    l m = t≢f (trans (sym m) (bot-empty x bs l))
  chain x (suc r)     = step-mono x bs (iter r) (iter (suc r)) (chain x r)

  -- the blocks below `n` holding `x`
  cnt : ℕ → List (List ℕ) → ℕ → ℕ
  cnt x L zero    = 0
  cnt x L (suc n) = ind (memN x (lookupL L n)) + cnt x L n

  cnt-le : ∀ x L n → cnt x L n ≤ n
  cnt-le x L zero    = z≤n
  cnt-le x L (suc n) = +-mono-≤ (ind≤1 (memN x (lookupL L n))) (cnt-le x L n)

  cnt-mono : ∀ x A B → Imp x (lookupL A) (lookupL B) → ∀ n → cnt x A n ≤ cnt x B n
  cnt-mono x A B h zero    = z≤n
  cnt-mono x A B h (suc n) = +-mono-≤ (ind-mono (h n)) (cnt-mono x A B h n)

  -- ★ a larger round: the same below `n`, or one block more
  dich : ∀ x A B → Imp x (lookupL A) (lookupL B) → ∀ n
       → (∀ l → l < n → memN x (lookupL B l) ≡ true → memN x (lookupL A l) ≡ true) ⊎ (suc (cnt x A n) ≤ cnt x B n)
  dich x A B h zero    = inj₁ (λ l ())
  dich x A B h (suc n) = rec (dich x A B h n)
    where
      Same : ℕ → Set
      Same k = ∀ l → l < k → memN x (lookupL B l) ≡ true → memN x (lookupL A l) ≡ true
      Res : Set
      Res = Same (suc n) ⊎ (suc (ind (memN x (lookupL A n)) + cnt x A n) ≤ ind (memN x (lookupL B n)) + cnt x B n)
      rec : Same n ⊎ (suc (cnt x A n) ≤ cnt x B n) → Res
      rec (inj₂ s) = inj₂ (≤-trans (≤-reflexive (sym (+-suc (ind (memN x (lookupL A n))) (cnt x A n)))) (+-mono-≤ (ind-mono (h n)) s))
      rec (inj₁ st) = atA (memN x (lookupL A n)) refl
        where
          extend : (memN x (lookupL B n) ≡ true → memN x (lookupL A n) ≡ true) → Same (suc n)
          extend atn l q m = pick (m≤n⇒m<n∨m≡n (s≤s⁻¹ q))
            where
              pick : (l < n) ⊎ (l ≡ n) → memN x (lookupL A l) ≡ true
              pick (inj₁ lt) = st l lt m
              pick (inj₂ eq) = subst (λ z → memN x (lookupL A z) ≡ true) (sym eq) (atn (subst (λ z → memN x (lookupL B z) ≡ true) eq m))
          atB : memN x (lookupL A n) ≡ false → ∀ d → memN x (lookupL B n) ≡ d → Res
          atB ea false eb = inj₁ (extend (λ m → t≢f (trans (sym m) eb)))
          atB ea true  eb =
            inj₂ (subst₂ (λ u v → suc (ind u + cnt x A n) ≤ ind v + cnt x B n) (sym ea) (sym eb) (s≤s (cnt-mono x A B h n)))
          atA : ∀ c → memN x (lookupL A n) ≡ c → Res
          atA true  ea = inj₁ (extend (λ _ → ea))
          atA false ea = atB ea (memN x (lookupL B n)) refl

  -- ★ a round that added nothing for `x`: no later round does
  Stable : ℕ → ℕ → Set
  Stable x r = Imp x (lookupL (iter (suc r))) (lookupL (iter r))

  stable-next : ∀ x r → Stable x r → Stable x (suc r)
  stable-next x r s = step-mono x bs (iter (suc r)) (iter r) s

  prog : ∀ x r → Stable x r ⊎ (r ≤ cnt x (iter r) len)
  prog x zero    = inj₂ z≤n
  prog x (suc r) = next (prog x r)
    where
      full : (∀ l → l < len → memN x (lookupL (iter (suc r)) l) ≡ true → memN x (lookupL (iter r) l) ≡ true) → Stable x r
      full st l m = pick (lt-or-ge l len)
        where
          pick : (l < len) ⊎ (len ≤ l) → memN x (lookupL (iter r) l) ≡ true
          pick (inj₁ lt) = st l lt m
          pick (inj₂ ge) = t≢f (trans (sym m) (iter-beyond x (suc r) l ge))
      fork : r ≤ cnt x (iter r) len
           → (∀ l → l < len → memN x (lookupL (iter (suc r)) l) ≡ true → memN x (lookupL (iter r) l) ≡ true)
             ⊎ (suc (cnt x (iter r) len) ≤ cnt x (iter (suc r)) len)
           → Stable x (suc r) ⊎ (suc r ≤ cnt x (iter (suc r)) len)
      fork le (inj₁ st) = inj₁ (stable-next x r (full st))
      fork le (inj₂ s)  = inj₂ (≤-trans (s≤s le) s)
      next : Stable x r ⊎ (r ≤ cnt x (iter r) len) → Stable x (suc r) ⊎ (suc r ≤ cnt x (iter (suc r)) len)
      next (inj₁ s)  = inj₁ (stable-next x r s)
      next (inj₂ le) = fork le (dich x (iter r) (iter (suc r)) (chain x r) len)

  -- ★ past `length bs` rounds, every name stable
  stable-at : ∀ x r → suc len ≤ r → Stable x r
  stable-at x zero    ()
  stable-at x (suc r) q = go (m≤n⇒m<n∨m≡n (s≤s⁻¹ q))
    where
      base : Stable x (suc len)
      base = pick (prog x (suc len))
        where
          pick : Stable x (suc len) ⊎ (suc len ≤ cnt x (iter (suc len)) len) → Stable x (suc len)
          pick (inj₁ s)  = s
          pick (inj₂ le) = ⊥-elim (1+n≰n (≤-trans le (cnt-le x (iter (suc len)) len)))
      go : (len < r) ⊎ (len ≡ r) → Stable x (suc r)
      go (inj₁ lt) = stable-next x r (stable-at x r lt)
      go (inj₂ eq) = subst (λ z → Stable x (suc z)) eq base

  -- a list of live-in sets that a round does not grow
  Post : List (List ℕ) → Set
  Post R = ∀ x → Imp x (lookupL (stepL bs R)) (lookupL R)

  -- ★ such sets pass the fixpoint check
  fixB-of : ∀ R → Post R → fixB (lookupL R) (paramsOf bs) 0 bs ≡ true
  fixB-of R post = gen 0 bs (λ i x m → subst (λ z → memN x (lookupL R z) ≡ true) (sym (+-identityʳ i)) (post x i m))
    where
      g : VBlock ℕ → List ℕ
      g b = proj₁ (Walk.walk loud (lookupL R) (paramsOf bs) (VBlock.body b))
      gen : ∀ l₀ bs′ → (∀ i x → memN x (lookupL (map g bs′) i) ≡ true → memN x (lookupL R (i + l₀)) ≡ true)
          → fixB (lookupL R) (paramsOf bs) l₀ bs′ ≡ true
      gen l₀ []        h = refl
      gen l₀ (b ∷ bs′) h =
        ∧-i (subN-of (g b) (lookupL R l₀) (λ n m → h 0 n m))
            (gen (suc l₀) bs′ (λ i x m → subst (λ z → memN x (lookupL R z) ≡ true) (sym (+-suc i l₀)) (h (suc i) x m)))

  ----------------------------------------------------------------------
  -- ★★ the rounds' result, given the early stop's test (`eqL`, local to `liveIns`)
  ----------------------------------------------------------------------

  module Conn (eqL′ : List (List ℕ) → List (List ℕ) → Bool) (sound : ∀ a b → eqL′ a b ≡ true → a ≡ b)
              (unfold : ∀ n lis → liveIns bs (suc n) lis ≡ (if eqL′ lis (stepL bs lis) then stepL bs lis else liveIns bs n (stepL bs lis))) where
    post-rounds : ∀ n r → suc len ≤ r + n → Post (liveIns bs n (iter r))
    post-rounds zero    r q = λ x → stable-at x r (subst (suc len ≤_) (+-identityʳ r) q)
    post-rounds (suc n) r q =
      subst Post (sym (unfold n (iter r)))
        (if-dep Post (eqL′ (iter r) (iter (suc r))) fixed (λ _ → post-rounds n (suc r) (subst (suc len ≤_) (+-suc r n) q)))
      where
        fixed : eqL′ (iter r) (iter (suc r)) ≡ true → Post (iter (suc r))
        fixed e = subst (λ Z → ∀ x → Imp x (lookupL Z) (lookupL (iter (suc r)))) (cong (stepL bs) (sound (iter r) (iter (suc r)) e)) (λ x l m → m)

    post-lives : Post (liveIns bs (suc (suc (len + len))) (iter zero))
    post-lives = post-rounds (suc (suc (len + len))) zero (s≤s (≤-trans (m≤m+n len len) (n≤1+n (len + len))))

-- ★★ every function's liveness a fixpoint (given `eqL`'s two facts: the wiring makes them `refl` and a lemma)
module Fix (eqL′ : List (List ℕ) → List (List ℕ) → Bool) (sound : ∀ a b → eqL′ a b ≡ true → a ≡ b)
           (unfold : ∀ bs n lis → liveIns bs (suc n) lis ≡ (if eqL′ lis (stepL bs lis) then stepL bs lis else liveIns bs n (stepL bs lis))) where
  fix-ok : ∀ (f : VFun ℕ) → fixB (lookupL (livesF f)) (paramsOf (VFun.blocks f)) 0 (VFun.blocks f) ≡ true
  fix-ok f = Conv.fixB-of (VFun.blocks f) (livesF f) (Conv.Conn.post-lives (VFun.blocks f) eqL′ sound (unfold (VFun.blocks f)))

------------------------------------------------------------------------
-- ★★ At VAlloc's own test (`eqL`): its soundness, and the rounds' fixed point
-- for every function
------------------------------------------------------------------------

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

eqN-sound : ∀ xs ys → eqN xs ys ≡ true → xs ≡ ys
eqN-sound []       []       _ = refl
eqN-sound (x ∷ xs) (y ∷ ys) e = cong₂ _∷_ (≡ᵇ⇒≡ x y (subst T (sym (∧-l {x ≡ᵇ y} e)) tt)) (eqN-sound xs ys (∧-r {x ≡ᵇ y} e))
eqN-sound []       (_ ∷ _)  ()
eqN-sound (_ ∷ _)  []       ()

eqL-sound : ∀ xs ys → eqL xs ys ≡ true → xs ≡ ys
eqL-sound []       []       _ = refl
eqL-sound (x ∷ xs) (y ∷ ys) e = cong₂ _∷_ (eqN-sound x y (∧-l {eqN x y} e)) (eqL-sound xs ys (∧-r {eqN x y} e))
eqL-sound []       (_ ∷ _)  ()
eqL-sound (_ ∷ _)  []       ()

fix-ok : ∀ (f : VFun ℕ) → fixB (lookupL (livesF f)) (paramsOf (VFun.blocks f)) 0 (VFun.blocks f) ≡ true
fix-ok = Fix.fix-ok eqL eqL-sound (λ bs n lis → refl)
