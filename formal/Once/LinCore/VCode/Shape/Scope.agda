-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.Scope (was `VShScope`, T4b) — plan 0.159, D743 item 4 (the lowering's half of
-- `pv`): ★ `Closed` FROM A STATIC SCOPING. A function is SCOPED over a
-- scope `S` (per block, the names defined on every path into its head)
-- when its entry reads only its parameters and what it defined, each block
-- only its parameters, its scope and what it defined, and each jump only
-- names defined, into a block whose scope is defined (`Sc`). Then the
-- liveness rounds keep every block's live-in names among its parameters
-- and its scope (`keep`, by `rounds-ind`), and the entry's live-in names
-- are its parameters: `Closed` (`closed-of`). No fixpoint fact is used:
-- the scoping is an inductive invariant of the rounds themselves.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Shape.Scope (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _+_)
open import Data.Bool using (Bool; true; false; _∨_)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Data.Maybe using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VCode; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; loud; module Walk; blockAt; lookupL; paramsOf; livesF)
open import Once.LinCore.VCode.Emit.Names fmt using (minus-mem)
open import Once.LinCore.VCode.Check.LivenessRounds fmt using (stepL; rounds-ind)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Sub; Closed)
open import Once.LinCore.VCode.Check.Valid fmt using (mem-union′; mem-++ˡ; mem-++ʳ)

private
  t≢f : true ≡ false → ∀ {A : Set} → A
  t≢f ()

  ∨-split : ∀ a {b} → a ∨ b ≡ true → (a ≡ true) ⊎ (b ≡ true)
  ∨-split true  _ = inj₁ refl
  ∨-split false q = inj₂ q

  -- a Bool, either way
  dec : ∀ b → (b ≡ true) ⊎ (b ≡ false)
  dec true  = inj₁ refl
  dec false = inj₂ refl

-- a name in an append: on one side
mem-++′ : ∀ n xs ys → memN n (xs ++ ys) ≡ true → (memN n xs ≡ true) ⊎ (memN n ys ≡ true)
mem-++′ n []       ys m = inj₂ m
mem-++′ n (x ∷ xs) ys m = go (∨-split (n ≡ᵇ x) m)
  where
    go : ((n ≡ᵇ x) ≡ true) ⊎ (memN n (xs ++ ys) ≡ true) → (memN n (x ∷ xs) ≡ true) ⊎ (memN n ys ≡ true)
    go (inj₁ e) = inj₁ (subst (λ z → z ∨ memN n xs ≡ true) (sym e) refl)
    go (inj₂ q) = lift (mem-++′ n xs ys q)
      where
        lift : (memN n xs ≡ true) ⊎ (memN n ys ≡ true) → (memN n (x ∷ xs) ≡ true) ⊎ (memN n ys ≡ true)
        lift (inj₁ r) = inj₁ (orR (n ≡ᵇ x) r)
          where
            orR : ∀ a {b} → b ≡ true → a ∨ b ≡ true
            orR true  _ = refl
            orR false e = e
        lift (inj₂ r) = inj₂ r

sub-++ʳ : ∀ xs {ys} → Sub ys (xs ++ ys)
sub-++ʳ xs {ys} n m = mem-++ʳ n xs ys m

----------------------------------------------------------------------
-- ★ THE SCOPING: `D` the names defined, `S l` block `l`'s head scope
----------------------------------------------------------------------

-- (a containment in a record: injective, so a user's `_⊆_` goal is solved by unification, never by
-- unfolding `memN` at an unknown list)
record _⊆_ (xs D : List ℕ) : Set where
  constructor ⟨_⟩
  field get : Sub xs D
open _⊆_

Sc : (ℕ → List ℕ) → List ℕ → VCode ℕ → Set
Sc S D (i ⨾ c)             = useI i ⊆ D × Sc S (defI i ++ D) c
Sc S D (jmp l as)          = as ⊆ D × S l ⊆ D
Sc S D (brt t l₀ a₀ l₁ a₁) = memN t D ≡ true × (a₀ ⊆ D × S l₀ ⊆ D) × (a₁ ⊆ D × S l₁ ⊆ D)
Sc S D (ret xs)            = xs ⊆ D
Sc S D leave               = ⊤

-- a larger `D` keeps a code scoped
sc-weak : ∀ S {D D′} c → Sub D D′ → Sc S D c → Sc S D′ c
sc-weak S {D} {D′} (i ⨾ c) w (⟨ u ⟩ , r) = ⟨ (λ n m → w n (u n m)) ⟩ , sc-weak S c w′ r
  where
    w′ : Sub (defI i ++ D) (defI i ++ D′)
    w′ n m = go (mem-++′ n (defI i) D m)
      where
        go : (memN n (defI i) ≡ true) ⊎ (memN n D ≡ true) → memN n (defI i ++ D′) ≡ true
        go (inj₁ q) = mem-++ˡ n (defI i) D′ q
        go (inj₂ q) = mem-++ʳ n (defI i) D′ (w n q)
sc-weak S (jmp l as)          w (⟨ a ⟩ , ⟨ s ⟩) = ⟨ (λ n m → w n (a n m)) ⟩ , ⟨ (λ n m → w n (s n m)) ⟩
sc-weak S (brt t l₀ a₀ l₁ a₁) w (m , (⟨ a₀s ⟩ , ⟨ s₀ ⟩) , (⟨ a₁s ⟩ , ⟨ s₁ ⟩)) =
  w t m , (⟨ (λ n m → w n (a₀s n m)) ⟩ , ⟨ (λ n m → w n (s₀ n m)) ⟩) , (⟨ (λ n m → w n (a₁s n m)) ⟩ , ⟨ (λ n m → w n (s₁ n m)) ⟩)
sc-weak S (ret xs)            w ⟨ r ⟩ = ⟨ (λ n m → w n (r n m)) ⟩
sc-weak S leave               w r = tt

-- ★ a name's place in a list, and containments from places (each goal solved by unification)
data _∈ₙ_ (x : ℕ) : List ℕ → Set where
  ∈h : ∀ {xs} → x ∈ₙ (x ∷ xs)
  ∈t : ∀ {y xs} → x ∈ₙ xs → x ∈ₙ (y ∷ xs)

∈ₙ-mem : ∀ {x xs} → x ∈ₙ xs → memN x xs ≡ true
∈ₙ-mem {x} {_ ∷ xs} ∈h     = subst (λ z → z ∨ memN x xs ≡ true) (sym (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt x)) refl
  where import Once.LinCore.VCode.Emit.Names
∈ₙ-mem {x} {y ∷ xs} (∈t p) = orR (x ≡ᵇ y) (∈ₙ-mem p)
  where
    orR : ∀ a {b} → b ≡ true → a ∨ b ≡ true
    orR true  _ = refl
    orR false e = e

∈-++ʳ : ∀ {x} ys {xs} → x ∈ₙ xs → x ∈ₙ (ys ++ xs)
∈-++ʳ []       p = p
∈-++ʳ (y ∷ ys) p = ∈t (∈-++ʳ ys p)

-- a name `memN` finds, placed
mem-∈ₙ : ∀ x xs → memN x xs ≡ true → x ∈ₙ xs
mem-∈ₙ x []       ()
mem-∈ₙ x (y ∷ xs) m = go (∨-split (x ≡ᵇ y) m)
  where
    go : ((x ≡ᵇ y) ≡ true) ⊎ (memN x xs ≡ true) → x ∈ₙ (y ∷ xs)
    go (inj₁ e) = subst (λ z → x ∈ₙ (z ∷ xs)) (Data.Nat.Properties.≡ᵇ⇒≡ x y (subst Data.Bool.T (sym e) tt)) ∈h
      where import Data.Nat.Properties
            import Data.Bool
    go (inj₂ q) = ∈t (mem-∈ₙ x xs q)

⊆-all : ∀ {xs D} → All (_∈ₙ D) xs → xs ⊆ D
⊆-all {xs} {D} a = ⟨ (λ n m → ∈ₙ-mem (lk xs a n m)) ⟩
  where
    lk : ∀ xs → All (_∈ₙ D) xs → ∀ n → memN n xs ≡ true → n ∈ₙ D
    lk []       []       n ()
    lk (x ∷ xs) (p ∷ ps) n m = go (∨-split (n ≡ᵇ x) m)
      where
        go : ((n ≡ᵇ x) ≡ true) ⊎ (memN n xs ≡ true) → n ∈ₙ D
        go (inj₁ e) = subst (_∈ₙ D) (sym (Data.Nat.Properties.≡ᵇ⇒≡ n x (subst Data.Bool.T (sym e) tt))) p
          where import Data.Nat.Properties
                import Data.Bool
        go (inj₂ q) = lk xs ps n q

⊆-[] : ∀ {D} → [] ⊆ D
⊆-[] = ⟨ (λ n ()) ⟩

-- a prefix, and a list in an append's right side
⊆-++ˡ : ∀ xs {D} → xs ⊆ (xs ++ D)
⊆-++ˡ xs {D} = ⟨ (λ n m → mem-++ˡ n xs D m) ⟩

⊆-++ʳ : ∀ ys {xs D} → xs ⊆ D → xs ⊆ (ys ++ D)
⊆-++ʳ ys {xs} {D} ⟨ q ⟩ = ⟨ (λ n m → mem-++ʳ n ys D (q n m)) ⟩

-- an append, into one with a name between
⊆-ins : ∀ xs c as → (xs ++ as) ⊆ (xs ++ c ∷ as)
⊆-ins xs c as = ⟨ (λ n m → go {n} (mem-++′ n xs as m)) ⟩
  where
    go : ∀ {n} → (memN n xs ≡ true) ⊎ (memN n as ≡ true) → memN n (xs ++ c ∷ as) ≡ true
    go {n} (inj₁ q) = mem-++ˡ n xs (c ∷ as) q
    go {n} (inj₂ q) = mem-++ʳ n xs (c ∷ as) (∈ₙ-mem {n} (∈t {y = c} (mem-∈ₙ n as q)))

----------------------------------------------------------------------
-- ★ a scoped code's live-in names are defined, given every block's live-in names among its
-- parameters and its scope
----------------------------------------------------------------------

-- the rounds' invariant
Inv : (ℕ → List ℕ) → (ℕ → List ℕ) → (ℕ → List ℕ) → Set
Inv S P LI = ∀ l n → memN n (LI l) ≡ true → memN n (P l) ≡ false → memN n (S l) ≡ true

module _ (S P LI : ℕ → List ℕ) (H : Inv S P LI) where
  open Walk loud LI P using (walk; jlive)

  jlive-sub : ∀ D l as → Sub as D → Sub (S l) D → Sub (jlive l as) D
  jlive-sub D l as a s n m = go (mem-union′ n as (minusN (LI l) (P l)) m)
    where
      go : (memN n as ≡ true) ⊎ (memN n (minusN (LI l) (P l)) ≡ true) → memN n D ≡ true
      go (inj₁ q) = a n q
      go (inj₂ q) = s n (H l n (proj₁ (minus-mem n (LI l) (P l) q)) (proj₂ (minus-mem n (LI l) (P l) q)))

  walk-sc : ∀ D c → Sc S D c → Sub (proj₁ (walk c)) D
  walk-sc D (i ⨾ c) (⟨ u ⟩ , r) n m = go (mem-union′ n (useI i) (minusN (proj₁ (walk c)) (defI i)) m)
    where
      go : (memN n (useI i) ≡ true) ⊎ (memN n (minusN (proj₁ (walk c)) (defI i)) ≡ true) → memN n D ≡ true
      go (inj₁ q) = u n q
      go (inj₂ q) = back (mem-++′ n (defI i) D (walk-sc (defI i ++ D) c r n (proj₁ mm)))
        where
          mm = minus-mem n (proj₁ (walk c)) (defI i) q
          back : (memN n (defI i) ≡ true) ⊎ (memN n D ≡ true) → memN n D ≡ true
          back (inj₁ d) = t≢f (trans (sym d) (proj₂ mm))
          back (inj₂ d) = d
  walk-sc D (jmp l as) (⟨ a ⟩ , ⟨ s ⟩) = jlive-sub D l as a s
  walk-sc D (brt t l₀ a₀ l₁ a₁) (mt , (⟨ a₀s ⟩ , ⟨ s₀ ⟩) , (⟨ a₁s ⟩ , ⟨ s₁ ⟩)) n m =
    go (mem-union′ n (t ∷ []) (unionN (jlive l₀ a₀) (jlive l₁ a₁)) m)
    where
      one : memN n (t ∷ []) ≡ true → memN n D ≡ true
      one q = go₁ (∨-split (n ≡ᵇ t) q)
        where
          go₁ : ((n ≡ᵇ t) ≡ true) ⊎ (false ≡ true) → memN n D ≡ true
          go₁ (inj₁ e) = subst (λ z → memN z D ≡ true) (sym (Data.Nat.Properties.≡ᵇ⇒≡ n t (subst Data.Bool.T (sym e) tt))) mt
            where import Data.Nat.Properties
          go₁ (inj₂ ())
      go : (memN n (t ∷ []) ≡ true) ⊎ (memN n (unionN (jlive l₀ a₀) (jlive l₁ a₁)) ≡ true) → memN n D ≡ true
      go (inj₁ q) = one q
      go (inj₂ q) = two (mem-union′ n (jlive l₀ a₀) (jlive l₁ a₁) q)
        where
          two : (memN n (jlive l₀ a₀) ≡ true) ⊎ (memN n (jlive l₁ a₁) ≡ true) → memN n D ≡ true
          two (inj₁ r) = jlive-sub D l₀ a₀ a₀s s₀ n r
          two (inj₂ r) = jlive-sub D l₁ a₁ a₁s s₁ n r
  walk-sc D (ret xs) ⟨ r ⟩ = r
  walk-sc D leave    r n ()

----------------------------------------------------------------------
-- ★ THE ROUNDS KEEP THE INVARIANT
----------------------------------------------------------------------

-- a round's list at an index: a block's value, or nothing there
lookup-map : ∀ (g : VBlock ℕ → List ℕ) bs l
           → (lookupL (map g bs) l ≡ []) ⊎ (Σ (VBlock ℕ) λ b → blockAt bs l ≡ just b × lookupL (map g bs) l ≡ g b)
lookup-map g []       l       = inj₁ (lk l)
  where
    lk : ∀ l → lookupL [] l ≡ []
    lk zero    = refl
    lk (suc l) = refl
lookup-map g (b ∷ bs) zero    = inj₂ (b , refl , refl)
lookup-map g (b ∷ bs) (suc l) = lookup-map g bs l

-- ★ a function's blocks scoped: each body over its parameters and its scope
BlocksSc : (ℕ → List ℕ) → List (VBlock ℕ) → Set
BlocksSc S bs = ∀ l {b} → blockAt bs l ≡ just b → Sc S (VBlock.params b ++ S l) (VBlock.body b)

module Rounds (S : ℕ → List ℕ) (bs : List (VBlock ℕ)) (B : BlocksSc S bs) where
  P = paramsOf bs

  InvL : List (List ℕ) → Set
  InvL lis = Inv S P (lookupL lis)

  keep : ∀ lis → InvL lis → InvL (stepL bs lis)
  keep lis iv l n m np = go (lookup-map g bs l)
    where
      g : VBlock ℕ → List ℕ
      g b = proj₁ (Walk.walk loud (lookupL lis) P (VBlock.body b))
      go : (lookupL (map g bs) l ≡ []) ⊎ (Σ (VBlock ℕ) λ b → blockAt bs l ≡ just b × lookupL (map g bs) l ≡ g b)
         → memN n (S l) ≡ true
      go (inj₁ e) = t≢f (trans (sym m) (cong (memN n) e))
      go (inj₂ (b , eb , e)) = side (mem-++′ n (VBlock.params b) (S l) inW)
        where
          inW : memN n (VBlock.params b ++ S l) ≡ true
          inW = walk-sc S P (lookupL lis) iv (VBlock.params b ++ S l) (VBlock.body b) (B l eb) n (subst (λ z → memN n z ≡ true) e m)
          pe : P l ≡ VBlock.params b
          pe = cong (Data.Maybe.maybe′ VBlock.params []) eb
          side : (memN n (VBlock.params b) ≡ true) ⊎ (memN n (S l) ≡ true) → memN n (S l) ≡ true
          side (inj₁ q) = t≢f (trans (sym q) (trans (cong (memN n) (sym pe)) np))
          side (inj₂ q) = q

  start : InvL (map (λ _ → []) bs)
  start l n m np = go (lookup-map (λ _ → []) bs l)
    where
      go : (lookupL (map (λ _ → []) bs) l ≡ []) ⊎ (Σ (VBlock ℕ) λ b → blockAt bs l ≡ just b × lookupL (map (λ _ → []) bs) l ≡ [])
         → memN n (S l) ≡ true
      go (inj₁ e)           = t≢f (trans (sym m) (cong (memN n) e))
      go (inj₂ (_ , _ , e)) = t≢f (trans (sym m) (cong (memN n) e))

-- ★★ a scoped function is closed
closed-of : ∀ (f : VFun ℕ) (S : ℕ → List ℕ) → BlocksSc S (VFun.blocks f) → Sc S (VFun.params f) (VFun.entry f)
          → Closed (lookupL (livesF f)) f
closed-of f S B E =
  walk-sc S (paramsOf bs) (lookupL (livesF f)) iv (VFun.params f) (VFun.entry f) E
  where
    bs = VFun.blocks f
    open Rounds S bs B using (InvL; keep; start)
    iv : InvL (livesF f)
    iv = rounds-ind bs InvL keep (suc (suc (length bs + length bs))) (map (λ _ → []) bs) start
