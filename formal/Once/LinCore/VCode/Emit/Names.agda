-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Names (was `EmitNames`, T4b) — plan 0.159 R4 (d) (D543): ★ THE NAMES IN THEIR
-- LOCATIONS, generic in the machine.
--
-- R4's relation component (d): at a code point, every live name the
-- environment defines holds its word at its location — the location its
-- colour names (`rdC s (col n)`: a register or a frame slot). A step that
-- defines a name `d` and writes its word to `d`'s location, touching no
-- other colour's location, keeps the relation for the code after it: a name
-- live after the definition conflicts with `d` (the walk's edge, `pairs
-- (defI i) out`), so the checker (`VCheck.apart`) gave it another colour,
-- whose location the step did not touch. Here for a single definition; the
-- machine-specific steps (R4 (g)) instantiate it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≡ᵇ_)
open import Data.Nat.Properties using (≡ᵇ⇒≡)
open import Data.Bool using (Bool; true; false; not; _∧_; T; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (yes; no; Dec; does)
import Data.Nat
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Emit.Names (fmt : TargetNum) where

open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; pairs)

------------------------------------------------------------------------
-- ★ THE RELATION, over a machine whose state `S` holds a word per colour
------------------------------------------------------------------------

module Def {S W : Set} (rdC : S → ℕ → Maybe W) (col : ℕ → ℕ) where

  -- every name of `L` the environment defines holds its word at its colour's location
  NamesAt : (ℕ → Maybe W) → S → List ℕ → Set
  NamesAt e s L = ∀ n → memN n L ≡ true → ∀ w → e n ≡ just w → rdC s (col n) ≡ just w

  -- the environment after a definition (`VCode.Syntax.Step.set` at ℕ)
  setE : (ℕ → Maybe W) → ℕ → W → (ℕ → Maybe W)
  setE e d w m = if does (m Data.Nat.≟ d) then just w else e m

  -- ★ A DEFINITION: `d`'s word written at its location, no other colour's location touched,
  -- every name live after it (but `d`) live before it and of another colour
  def-step : ∀ {e s s′ d w} {Lin out : List ℕ}
           → NamesAt e s Lin
           → rdC s′ (col d) ≡ just w
           → (∀ c → c ≢ col d → rdC s′ c ≡ rdC s c)
           → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
           → (∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d)
           → NamesAt (setE e d w) s′ out
  def-step {e} {s} {s′} {d} {w} {Lin} {out} nm wr fr live sep n m w′ en = go (n Data.Nat.≟ d) en
    where
      go : (dc : Dec (n ≡ d)) → (if does dc then just w else e n) ≡ just w′ → rdC s′ (col n) ≡ just w′
      go (yes refl) eq = trans wr eq
      go (no ¬p)    eq = trans (fr (col n) (sep n m ¬p)) (nm n (live n m ¬p) w′ eq)

  -- ★ A COPY: `d` defined as `src`'s word, which `src` holds; `src` alone may share `d`'s colour
  -- (the walk draws no edge between them)
  copy-step : ∀ {e s s′ d src w} {Lin out : List ℕ}
            → NamesAt e s Lin → e src ≡ just w
            → rdC s′ (col d) ≡ just w
            → (∀ c → c ≢ col d → rdC s′ c ≡ rdC s c)
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
            → (∀ n → memN n out ≡ true → n ≢ d → n ≢ src → col n ≢ col d)
            → NamesAt (setE e d w) s′ out
  copy-step {e} {s} {s′} {d} {src} {w} {Lin} {out} nm es wr fr live sep n m w′ en = go (n Data.Nat.≟ d) en
    where
      same : e n ≡ just w′ → n ≡ src → w ≡ w′
      same eq refl = just-inj (trans (sym es) eq)
        where
          just-inj : ∀ {a b : W} → just a ≡ just b → a ≡ b
          just-inj refl = refl
      other : n ≢ d → e n ≡ just w′ → (dc : Dec (n ≡ src)) → rdC s′ (col n) ≡ just w′
      other ¬p eq (no ¬q)  = trans (fr (col n) (sep n m ¬p ¬q)) (nm n (live n m ¬p) w′ eq)
      other ¬p eq (yes q)  = byCol (col n Data.Nat.≟ col d)
        where
          byCol : Dec (col n ≡ col d) → rdC s′ (col n) ≡ just w′
          byCol (yes c) = trans (cong (rdC s′) c) (trans wr (cong just (same eq q)))
          byCol (no ¬c) = trans (fr (col n) ¬c) (nm n (live n m ¬p) w′ eq)
      go : (dc : Dec (n ≡ d)) → (if does dc then just w else e n) ≡ just w′ → rdC s′ (col n) ≡ just w′
      go (yes refl) eq = trans wr eq
      go (no ¬p)    eq = other ¬p eq (n Data.Nat.≟ src)

  -- a step touching no location keeps the relation, for a smaller live set
  keep-step : ∀ {e s s′} {Lin out : List ℕ}
            → NamesAt e s Lin → (∀ c → rdC s′ c ≡ rdC s c) → (∀ n → memN n out ≡ true → memN n Lin ≡ true)
            → NamesAt e s′ out
  keep-step nm fr live n m w en = trans (fr _) (nm n (live n m) w en)

  -- (plan 0.166, D788) a step keeping the colours of `P` (a buffer SigOp: those off its clobbered block) keeps the
  -- relation for the names live after it whose colours are in `P`
  keep-on : ∀ {e s s′} {Lin out : List ℕ} (P : ℕ → Set)
          → NamesAt e s Lin → (∀ c → P c → rdC s′ c ≡ rdC s c) → (∀ n → memN n out ≡ true → memN n Lin ≡ true)
          → (∀ n → memN n out ≡ true → P (col n))
          → NamesAt e s′ out
  keep-on P nm fr live pk n m w en = trans (fr _ (pk n m)) (nm n (live n m) w en)

------------------------------------------------------------------------
-- ★ name sets as lists: the membership lemmas the walk's sets need
------------------------------------------------------------------------

open import Data.Bool using (_∨_)
open import Data.List using (filterᵇ)
open import Data.Unit.Base using (tt)
import Data.List.Properties
import Data.Bool
open import Once.LinCore.VCode.Compile.Alloc fmt using (unionN)

∨-r : ∀ b {c} → b ∨ c ≡ true → b ≡ false → c ≡ true
∨-r false e _  = e
∨-r true  _ ()

∨-l : ∀ b {c} → c ≡ true → b ∨ c ≡ true
∨-l false e = e
∨-l true  e = refl

-- `≡ᵇ` false of distinct numbers, and back
≢⇒≡ᵇ : ∀ {m n} → m ≢ n → (m ≡ᵇ n) ≡ false
≢⇒≡ᵇ {m} {n} ne = go (m ≡ᵇ n) refl
  where
    go : ∀ b → (m ≡ᵇ n) ≡ b → (m ≡ᵇ n) ≡ false
    go true  e = ⊥-elim (ne (≡ᵇ⇒≡ m n (subst T (sym e) tt)))
    go false e = e

≡ᵇ⇒≡′ : ∀ {m n} → (m ≡ᵇ n) ≡ true → m ≡ n
≡ᵇ⇒≡′ {m} {n} e = ≡ᵇ⇒≡ m n (subst T (sym e) tt)

-- a name is not in a one-name list but that name
not-one : ∀ {n d} → n ≢ d → memN n (d ∷ []) ≡ false
not-one {n} {d} ne = subst (λ b → b ∨ false ≡ false) (sym (≢⇒≡ᵇ ne)) refl

-- what a filter keeps
mem-filter : ∀ (p : ℕ → Bool) x xs → memN x xs ≡ true → p x ≡ true → memN x (filterᵇ p xs) ≡ true
mem-filter p x []       () px
mem-filter p x (y ∷ ys) m px = go (p y) refl (x ≡ᵇ y) refl
  where
    acc : p y ≡ true → filterᵇ p (y ∷ ys) ≡ y ∷ filterᵇ p ys
    acc e = Data.List.Properties.filter-accept (λ z → Data.Bool.T? (p z)) (subst T (sym e) tt)
    rej : p y ≡ false → filterᵇ p (y ∷ ys) ≡ filterᵇ p ys
    rej e = Data.List.Properties.filter-reject (λ z → Data.Bool.T? (p z)) (λ t → subst T e t)
    go : ∀ c → p y ≡ c → ∀ b → (x ≡ᵇ y) ≡ b → memN x (filterᵇ p (y ∷ ys)) ≡ true
    go true  e true  eb = subst (λ l → memN x l ≡ true) (sym (acc e)) (subst (λ b → b ∨ memN x (filterᵇ p ys) ≡ true) (sym eb) refl)
    go true  e false eb = subst (λ l → memN x l ≡ true) (sym (acc e)) (∨-l (x ≡ᵇ y) (mem-filter p x ys (∨-r (x ≡ᵇ y) m eb) px))
    go false e true  eb = ⊥-elim (true≢false (trans (sym px) (trans (cong p (≡ᵇ⇒≡′ eb)) e)))
      where
        true≢false : true ≡ false → ⊥
        true≢false ()
    go false e false eb = subst (λ l → memN x l ≡ true) (sym (rej e)) (mem-filter p x ys (∨-r (x ≡ᵇ y) m eb) px)

-- what `minusN` keeps
mem-minus : ∀ x xs ys → memN x xs ≡ true → memN x ys ≡ false → memN x (minusN xs ys) ≡ true
mem-minus x xs ys m nm = mem-filter (λ z → not (memN z ys)) x xs m (cong not nm)

-- a union has its right side's names
mem-unionʳ : ∀ n xs ys → memN n ys ≡ true → memN n (unionN xs ys) ≡ true
mem-unionʳ n []       ys m = m
mem-unionʳ n (x ∷ xs) ys m = go (memN x (unionN xs ys)) refl
  where
    acc = unionN xs ys
    ih  = mem-unionʳ n xs ys m
    go : ∀ c → memN x acc ≡ c → memN n (if memN x acc then acc else x ∷ acc) ≡ true
    go true  e = subst (λ c → memN n (if c then acc else x ∷ acc) ≡ true) (sym e) ih
    go false e = subst (λ c → memN n (if c then acc else x ∷ acc) ≡ true) (sym e) (∨-l (n ≡ᵇ x) ih)

-- a union has its left side's names
mem-unionˡ : ∀ n xs ys → memN n xs ≡ true → memN n (unionN xs ys) ≡ true
mem-unionˡ n []       ys ()
mem-unionˡ n (x ∷ xs) ys m = go (n ≡ᵇ x) refl (memN x (unionN xs ys)) refl
  where
    acc = unionN xs ys
    F : Bool → Set
    F c = memN n (if c then acc else x ∷ acc) ≡ true
    go : ∀ b → (n ≡ᵇ x) ≡ b → ∀ c → memN x acc ≡ c → F (memN x acc)
    go true  eb true  ec = subst F (sym ec) (subst (λ z → memN z acc ≡ true) (sym (≡ᵇ⇒≡′ {n} {x} eb)) ec)
    go true  eb false ec = subst F (sym ec) (subst (λ b → b ∨ memN n acc ≡ true) (sym eb) refl)
    go false eb c     ec = subst F (sym ec) (goR c)
      where
        ih = mem-unionˡ n xs ys (∨-r (n ≡ᵇ x) m eb)
        goR : ∀ c′ → F c′
        goR true  = ih
        goR false = ∨-l (n ≡ᵇ x) ih

-- ★ the walk's live-in set (`unionN (useI i) (minusN out (defI i))`) has every name live after a
-- one-name definition but the defined one
live-def : ∀ (us out : List ℕ) d n → memN n out ≡ true → n ≢ d → memN n (unionN us (minusN out (d ∷ []))) ≡ true
live-def us out d n m ne = mem-unionʳ n us (minusN out (d ∷ [])) (mem-minus n out (d ∷ []) m (not-one ne))

------------------------------------------------------------------------
-- ★ the checker's separation: a definition's edges apart
------------------------------------------------------------------------

open import Data.Bool.Properties using (∧-assoc)
open import Data.Bool.ListAction using (all)
open import Data.List using (concatMap)
open import Once.LinCore.VCode.Compile.Check fmt using (apart)

not-not : ∀ b → not (not b) ≡ b
not-not true  = refl
not-not false = refl

refl-ᵇ : ∀ k → (k ≡ᵇ k) ≡ true
refl-ᵇ Data.Nat.zero    = refl
refl-ᵇ (Data.Nat.suc k) = refl-ᵇ k

∧-l : ∀ b {c} → b ∧ c ≡ true → b ≡ true
∧-l true  e = refl
∧-l false ()

∧-r : ∀ b {c} → b ∧ c ≡ true → c ≡ true
∧-r true  e = e
∧-r false ()

all-++ : ∀ (p : ℕ × ℕ → Bool) xs ys → all p (xs ++ ys) ≡ all p xs ∧ all p ys
all-++ p []       ys = refl
all-++ p (x ∷ xs) ys = trans (cong (p x ∧_) (all-++ p xs ys)) (sym (∧-assoc (p x) (all p xs) (all p ys)))

-- the two sides of an edge list apart
apart-++ˡ : ∀ col xs ys → apart col (xs ++ ys) ≡ true → apart col xs ≡ true
apart-++ˡ col xs ys a = ∧-l (apart col xs) (trans (sym (all-++ _ xs ys)) a)

apart-++ʳ : ∀ col xs ys → apart col (xs ++ ys) ≡ true → apart col ys ≡ true
apart-++ʳ col xs ys a = ∧-r (apart col xs) (trans (sym (all-++ _ xs ys)) a)

-- one name's edges to a list of names: each of them but itself of another colour
apart-one : ∀ col d ys n → apart col (concatMap (λ y → if d ≡ᵇ y then [] else (d , y) ∷ []) ys) ≡ true
          → memN n ys ≡ true → n ≢ d → col n ≢ col d
apart-one col d []       n a () ne
apart-one col d (y ∷ ys) n a m ne = go (n ≡ᵇ y) refl
  where
    G : ℕ → List (ℕ × ℕ)
    G z = if d ≡ᵇ z then [] else (d , z) ∷ []
    here′ : apart col (G y) ≡ true
    here′ = apart-++ˡ col (G y) (concatMap G ys) a
    rest : apart col (concatMap G ys) ≡ true
    rest = apart-++ʳ col (G y) (concatMap G ys) a
    go : ∀ b → (n ≡ᵇ y) ≡ b → col n ≢ col d
    go true  e cn = true≢false (trans (sym (subst (λ z → (col d ≡ᵇ z) ≡ true) (trans (sym cn) (cong col ny)) (refl-ᵇ (col d)))) sep)
      where
        ny : n ≡ y
        ny = ≡ᵇ⇒≡′ e
        dy : (d ≡ᵇ y) ≡ false
        dy = ≢⇒≡ᵇ (λ q → ne (trans ny (sym q)))
        -- the edge (d , y) is apart: `col d ≡ᵇ col y` false
        sep : (col d ≡ᵇ col y) ≡ false
        sep = trans (sym (not-not (col d ≡ᵇ col y)))
                    (cong not (∧-l (not (col d ≡ᵇ col y)) (subst (λ b → apart col (if b then [] else (d , y) ∷ []) ≡ true) dy here′)))
        true≢false : true ≡ false → ⊥
        true≢false ()
    go false e = apart-one col d ys n rest (∨-r (n ≡ᵇ y) m e) ne

-- (D563) what a filter has, what a difference has
filter-mem : ∀ (p : ℕ → Bool) x xs → memN x (filterᵇ p xs) ≡ true → (memN x xs ≡ true) × (p x ≡ true)
filter-mem p x []       ()
filter-mem p x (z ∷ zs) m = go (p z) refl
  where
    acc : p z ≡ true → filterᵇ p (z ∷ zs) ≡ z ∷ filterᵇ p zs
    acc e = Data.List.Properties.filter-accept (λ y → Data.Bool.T? (p y)) (subst T (sym e) tt)
    rej : p z ≡ false → filterᵇ p (z ∷ zs) ≡ filterᵇ p zs
    rej e = Data.List.Properties.filter-reject (λ y → Data.Bool.T? (p y)) (λ t → subst T e t)
    go : ∀ b → p z ≡ b → (memN x (z ∷ zs) ≡ true) × (p x ≡ true)
    go true  e = byX (x ≡ᵇ z) refl
      where
        m′ : (x ≡ᵇ z) ∨ memN x (filterᵇ p zs) ≡ true
        m′ = subst (λ l → memN x l ≡ true) (acc e) m
        byX : ∀ c → (x ≡ᵇ z) ≡ c → (memN x (z ∷ zs) ≡ true) × (p x ≡ true)
        byX true  ex = cong (_∨ memN x zs) ex , trans (cong p (≡ᵇ⇒≡′ ex)) e
        byX false ex = let r = filter-mem p x zs (∨-r (x ≡ᵇ z) m′ ex) in ∨-l (x ≡ᵇ z) (proj₁ r) , proj₂ r
    go false e = let r = filter-mem p x zs (subst (λ l → memN x l ≡ true) (rej e) m) in
                 ∨-l (x ≡ᵇ z) (proj₁ r) , proj₂ r

minus-mem : ∀ x xs ys → memN x (minusN xs ys) ≡ true → (memN x xs ≡ true) × (memN x ys ≡ false)
minus-mem x xs ys m = let r = filter-mem (λ z → not (memN z ys)) x xs m in proj₁ r , trans (sym (not-not (memN x ys))) (cong not (proj₂ r))

-- (D563) a row of `pairs xs ys`: one name's edges
pairs-row : ∀ col xs ys x → apart col (pairs xs ys) ≡ true → memN x xs ≡ true
          → apart col (concatMap (λ y → if x ≡ᵇ y then [] else (x , y) ∷ []) ys) ≡ true
pairs-row col []       ys x a ()
pairs-row col (z ∷ xs) ys x a m = go (x ≡ᵇ z) refl
  where
    row : ℕ → List (ℕ × ℕ)
    row w = concatMap (λ y → if w ≡ᵇ y then [] else (w , y) ∷ []) ys
    go : ∀ b → (x ≡ᵇ z) ≡ b → apart col (row x) ≡ true
    go true  e = subst (λ w → apart col (row w) ≡ true) (sym (≡ᵇ⇒≡′ e)) (apart-++ˡ col (row z) (pairs xs ys) a)
    go false e = pairs-row col xs ys x (apart-++ʳ col (row z) (pairs xs ys) a) (∨-r (x ≡ᵇ z) m e)

------------------------------------------------------------------------
-- ★ (D563) SEVERAL DEFINITIONS IN TURN
------------------------------------------------------------------------

module Sets {S W : Set} (rdC : S → ℕ → Maybe W) (col : ℕ → ℕ) where
  open Def rdC col using (NamesAt; setE; def-step; keep-step)

  -- each name's word written at its location, no other colour's touched
  setsE : (ℕ → Maybe W) → List ℕ → List W → (ℕ → Maybe W)
  setsE e (n ∷ ns) (w ∷ ws) = setsE (setE e n w) ns ws
  setsE e []       _        = e
  setsE e (n ∷ ns) []       = e

  Wr : S → S → ℕ → W → Set
  Wr s s′ d w = rdC s′ (col d) ≡ just w × (∀ c → c ≢ col d → rdC s′ c ≡ rdC s c)

  Chain : S → List ℕ → List W → S → Set
  Chain s []       []       s′ = ∀ c → rdC s′ c ≡ rdC s c
  Chain s (d ∷ ds) (w ∷ ws) s′ = Σ S λ s₁ → Wr s s₁ d w × Chain s₁ ds ws s′
  Chain s []       (_ ∷ _)  s′ = ⊥
  Chain s (_ ∷ _)  []       s′ = ⊥

  sets-step : ∀ ds ws {e s s′} {Lin out : List ℕ} → Chain s ds ws s′ → NamesAt e s Lin
            → (∀ n → memN n out ≡ true → memN n ds ≡ false → memN n Lin ≡ true)
            → (∀ n → memN n out ≡ true → memN n ds ≡ false → ∀ d → memN d ds ≡ true → col n ≢ col d)
            → (∀ d d′ → memN d ds ≡ true → memN d′ ds ≡ true → d′ ≢ d → col d′ ≢ col d)
            → NamesAt (setsE e ds ws) s′ out
  sets-step []       []       {Lin = Lin} {out} ch nm live sepO sepD = keep-step {Lin = Lin} {out} nm ch (λ n m → live n m refl)
  sets-step (d ∷ ds) (w ∷ ws) {e} {s} {s′} {Lin} {out} (s₁ , (wr , fr) , ch) nm live sepO sepD =
    sets-step ds ws {Lin = L₁} {out} ch nm₁ (λ n m nd → mem-minus n out ds m nd) sepO′ (λ x y mx my → sepD x y (tl x mx) (tl y my))
    where
      t≢f : true ≡ false → ⊥
      t≢f ()
      hd : memN d (d ∷ ds) ≡ true
      hd = cong (_∨ memN d ds) (refl-ᵇ d)
      tl : ∀ x → memN x ds ≡ true → memN x (d ∷ ds) ≡ true
      tl x mx = ∨-l (x ≡ᵇ d) mx
      -- not in `d ∷ ds`: not `d`, not in `ds`
      nin : ∀ n → n ≢ d → memN n ds ≡ false → memN n (d ∷ ds) ≡ false
      nin n ne nd = trans (cong (_∨ memN n ds) (≢⇒≡ᵇ ne)) nd
      L₁ = minusN out ds
      nm₁ : NamesAt (setE e d w) s₁ L₁
      nm₁ = def-step {Lin = Lin} {out = L₁} nm wr fr
              (λ n m ne → live n (mem-minus-l n m) (nin n ne (mem-minus-r n m)))
              (λ n m ne → sepO n (mem-minus-l n m) (nin n ne (mem-minus-r n m)) d hd)
        where
          mem-minus-l : ∀ n → memN n L₁ ≡ true → memN n out ≡ true
          mem-minus-l n m = proj₁ (minus-mem n out ds m)
          mem-minus-r : ∀ n → memN n L₁ ≡ true → memN n ds ≡ false
          mem-minus-r n m = proj₂ (minus-mem n out ds m)
      -- a name live after them and not in `ds`: `d` itself (of another colour than the rest), or none of them
      sepO′ : ∀ n → memN n out ≡ true → memN n ds ≡ false → ∀ x → memN x ds ≡ true → col n ≢ col x
      sepO′ n m nd x mx = byD (n Data.Nat.≟ d)
        where
          byD : Dec (n ≡ d) → col n ≢ col x
          byD (yes refl) = sepD x d (tl x mx) hd (λ e → t≢f (trans (sym (subst (λ z → memN z ds ≡ true) (sym e) mx)) nd))
          byD (no ne)    = sepO n m (nin n ne nd) x (tl x mx)
  sets-step []       (_ ∷ _)  () nm live sepO sepD
  sets-step (_ ∷ _)  []       () nm live sepO sepD

------------------------------------------------------------------------
-- ★★ A ONE-NAME DEFINITION ON THE WALK: what `def-step` asks, from the
-- walk at `i ⨾ c` and the checker's separation of its edges
------------------------------------------------------------------------

open import Once.LinCore.VCode.Syntax fmt using (VIns; _⨾_; vmov)
open import Once.LinCore.VCode.Compile.Alloc fmt using (loud; module Walk; useI; defI; copyOf)

module OnWalk (LI P : ℕ → List ℕ) (col : ℕ → ℕ) where
  open Walk loud LI P using (walk)

  -- every name live after the definition (but `d`) is live before it
  def-live : ∀ (i : VIns ℕ) c d → defI i ≡ d ∷ [] → ∀ n → memN n (proj₁ (walk c)) ≡ true → n ≢ d
           → memN n (proj₁ (walk (i ⨾ c))) ≡ true
  def-live i c d eq n m ne =
    subst (λ ds → memN n (unionN (useI i) (minusN (proj₁ (walk c)) ds)) ≡ true) (sym eq) (live-def (useI i) (proj₁ (walk c)) d n m ne)

  -- every name live after it (but `d`) has another colour; the rest of the code's edges are apart
  def-sep : ∀ (i : VIns ℕ) c d → defI i ≡ d ∷ [] → copyOf i ≡ [] → apart col (proj₂ (walk (i ⨾ c))) ≡ true
          → (∀ n → memN n (proj₁ (walk c)) ≡ true → n ≢ d → col n ≢ col d) × apart col (proj₂ (walk c)) ≡ true
  def-sep i c d eq cp a = sep , rest
    where
      out = proj₁ (walk c)
      E₁ = pairs (defI i) (minusN out (copyOf i))
      E₂ = pairs (defI i) (defI i)
      first : apart col E₁ ≡ true
      first = apart-++ˡ col E₁ (E₂ ++ proj₂ (walk c)) a
      first′ : apart col (pairs (d ∷ []) (minusN out [])) ≡ true
      first′ = subst₂ (λ ds cs → apart col (pairs ds (minusN out cs)) ≡ true) eq cp first
        where open import Relation.Binary.PropositionalEquality using (subst₂)
      sep : ∀ n → memN n out ≡ true → n ≢ d → col n ≢ col d
      sep n m ne = apart-one col d (minusN out []) n (apart-++ˡ col (concatMap (λ y → if d ≡ᵇ y then [] else (d , y) ∷ []) (minusN out [])) [] first′) (mem-minus n out [] m refl) ne
      rest : apart col (proj₂ (walk c)) ≡ true
      rest = apart-++ʳ col E₂ (proj₂ (walk c)) (apart-++ʳ col E₁ (E₂ ++ proj₂ (walk c)) a)

  -- ★ A MOVE `vmov d s`: `s` live before it; every name live after it but `d` and `s` of another colour
  move-src : ∀ c d s → memN s (proj₁ (walk (vmov d s ⨾ c))) ≡ true
  move-src c d s = mem-unionˡ s (s ∷ []) (minusN (proj₁ (walk c)) (d ∷ [])) (∨-l′ (s ≡ᵇ s) (refl-ᵇ s))
    where
      ∨-l′ : ∀ b → b ≡ true → b ∨ false ≡ true
      ∨-l′ true _ = refl

  move-sep : ∀ c d s → apart col (proj₂ (walk (vmov d s ⨾ c))) ≡ true
           → (∀ n → memN n (proj₁ (walk c)) ≡ true → n ≢ d → n ≢ s → col n ≢ col d) × apart col (proj₂ (walk c)) ≡ true
  move-sep c d s a = sep , rest
    where
      out = proj₁ (walk c)
      E₁ = pairs (d ∷ []) (minusN out (s ∷ []))
      E₂ = pairs (d ∷ []) (d ∷ [])
      first : apart col E₁ ≡ true
      first = apart-++ˡ col E₁ (E₂ ++ proj₂ (walk c)) a
      sep : ∀ n → memN n out ≡ true → n ≢ d → n ≢ s → col n ≢ col d
      sep n m ne ns = apart-one col d (minusN out (s ∷ [])) n
                        (apart-++ˡ col (concatMap (λ y → if d ≡ᵇ y then [] else (d , y) ∷ []) (minusN out (s ∷ []))) [] first)
                        (mem-minus n out (s ∷ []) m (not-one ns)) ne
      rest : apart col (proj₂ (walk c)) ≡ true
      rest = apart-++ʳ col E₂ (proj₂ (walk c)) (apart-++ʳ col E₁ (E₂ ++ proj₂ (walk c)) a)

  ----------------------------------------------------------------------
  -- ★ (D563) MANY NAMES DEFINED AT ONCE (a sigop's results)
  ----------------------------------------------------------------------

  -- every name live after the definitions (but the defined ones) is live before them
  defs-live : ∀ (i : VIns ℕ) c ds → defI i ≡ ds → ∀ n → memN n (proj₁ (walk c)) ≡ true → memN n ds ≡ false
            → memN n (proj₁ (walk (i ⨾ c))) ≡ true
  defs-live i c ds eq n m nd =
    subst (λ ds′ → memN n (unionN (useI i) (minusN (proj₁ (walk c)) ds′)) ≡ true) (sym eq)
          (mem-unionʳ n (useI i) (minusN (proj₁ (walk c)) ds) (mem-minus n (proj₁ (walk c)) ds m nd))

  -- every name live after them (but the defined ones) of another colour than each; the defined ones of
  -- distinct colours; the rest of the code's edges apart
  defs-sep : ∀ (i : VIns ℕ) c ds → defI i ≡ ds → copyOf i ≡ [] → apart col (proj₂ (walk (i ⨾ c))) ≡ true
           → (∀ n → memN n (proj₁ (walk c)) ≡ true → memN n ds ≡ false → ∀ d → memN d ds ≡ true → col n ≢ col d)
             × (∀ d d′ → memN d ds ≡ true → memN d′ ds ≡ true → d′ ≢ d → col d′ ≢ col d)
             × apart col (proj₂ (walk c)) ≡ true
  defs-sep i c ds eq cp a = sepO , sepD , rest
    where
      open import Relation.Binary.PropositionalEquality using (subst₂)
      out = proj₁ (walk c)
      E₁ = pairs (defI i) (minusN out (copyOf i))
      E₂ = pairs (defI i) (defI i)
      first′ : apart col (pairs ds (minusN out [])) ≡ true
      first′ = subst₂ (λ ds′ cs → apart col (pairs ds′ (minusN out cs)) ≡ true) eq cp (apart-++ˡ col E₁ (E₂ ++ proj₂ (walk c)) a)
      second′ : apart col (pairs ds ds) ≡ true
      second′ = subst (λ ds′ → apart col (pairs ds′ ds′) ≡ true) eq
                      (apart-++ˡ col E₂ (proj₂ (walk c)) (apart-++ʳ col E₁ (E₂ ++ proj₂ (walk c)) a))
      t≢f : true ≡ false → ⊥
      t≢f ()
      sepO : ∀ n → memN n out ≡ true → memN n ds ≡ false → ∀ d → memN d ds ≡ true → col n ≢ col d
      sepO n m nd d md = apart-one col d (minusN out []) n (pairs-row col ds (minusN out []) d first′ md) (mem-minus n out [] m refl)
                                   (λ e → t≢f (trans (sym md) (subst (λ z → memN z ds ≡ false) e nd)))
      sepD : ∀ d d′ → memN d ds ≡ true → memN d′ ds ≡ true → d′ ≢ d → col d′ ≢ col d
      sepD d d′ md md′ ne = apart-one col d ds d′ (pairs-row col ds ds d second′ md) md′ ne
      rest : apart col (proj₂ (walk c)) ≡ true
      rest = apart-++ʳ col E₂ (proj₂ (walk c)) (apart-++ʳ col E₁ (E₂ ++ proj₂ (walk c)) a)
