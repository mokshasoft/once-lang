{-# OPTIONS --safe #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.PathUse (was `PathUse`, T4b) — plan 0.159 S1, D518: WHICH PARTS of each variable an
-- expression reaches.
--
-- The Spec's usage `Ψ` says, per variable, how often it is used. The bridge
-- routes its context by it (`Bridge.Expr.Translate.split`), so a variable both halves touch
-- is copied whole, and each half then drops the components it does not use.
-- A PATH USAGE refines `Ψ` along the variable's product type: for a product,
-- the parts reached are a tree (`LU`), and the context object holds only those
-- (`rt`, `_↾⁺_`). The core never distinguishes One from Many (`bindL`, `split`
-- copy whenever both sides use a slot), so a path usage records PRESENCE only;
-- `Agree P Ψ` says it is present exactly where `Ψ` is non-zero.
--
-- Products only: a sum's side is known only at run time, and its eliminator
-- (`case`) already distributes the context (D518).
------------------------------------------------------------------------

module Once.LinCore.Bridge.Expr.PathUse where

open import Data.Nat using (ℕ; suc)
open import Data.Fin using (Fin; zero; suc)
open import Data.Maybe using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong)

open import Once.Spec.Type using (Ty; _*_)
open import Once.Spec.Grade using (Quantity; Zero; One; Many; _+q_)
open import Once.Type.Grade using (_⊔q_)
open import Once.Spec.Context using (Ctx; ∅; _▸_; lookup; Usage; []; _∷_; zeroUsage; singleUse; _+ᵘ_; _*ᵘ_)
open import Once.Context using (_⊔ᵘ_)

------------------------------------------------------------------------
-- 1. A LIVE path usage of one value, and the type of the parts it reaches.
------------------------------------------------------------------------

data LU {m} : Ty m → Set where
  whole : ∀ {A} → LU A                              -- the value as it is
  onlyL : ∀ {A B} → LU A → LU (A * B)               -- parts of the first component only
  onlyR : ∀ {A B} → LU B → LU (A * B)               -- parts of the second component only
  bothLR  : ∀ {A B} → LU A → LU B → LU (A * B)        -- parts of each

-- the restricted type: the parts reached, as a product in their order
rt : ∀ {m} {A : Ty m} → LU A → Ty m
rt {A = A} whole = A
rt (onlyL u)     = rt u
rt (onlyR v)     = rt v
rt (bothLR u v)    = rt u * rt v

-- two uses together: the parts either reaches (a whole use absorbs)
infixl 6 _∪_
_∪_ : ∀ {m} {A : Ty m} → LU A → LU A → LU A
whole      ∪ v           = whole
onlyL u    ∪ whole       = whole
onlyL u    ∪ onlyL u′    = onlyL (u ∪ u′)
onlyL u    ∪ onlyR v     = bothLR u v
onlyL u    ∪ bothLR u′ v   = bothLR (u ∪ u′) v
onlyR v    ∪ whole       = whole
onlyR v    ∪ onlyL u     = bothLR u v
onlyR v    ∪ onlyR v′    = onlyR (v ∪ v′)
onlyR v    ∪ bothLR u v′   = bothLR u (v ∪ v′)
bothLR u v   ∪ whole       = whole
bothLR u v   ∪ onlyL u′    = bothLR (u ∪ u′) v
bothLR u v   ∪ onlyR v′    = bothLR u (v ∪ v′)
bothLR u v   ∪ bothLR u′ v′  = bothLR (u ∪ u′) (v ∪ v′)

-- `u ⊑ₗ v`: the parts `u` reaches lie among those `v` reaches (a restriction drops the rest)
infix 4 _⊑ₗ_
data _⊑ₗ_ {m} : ∀ {A : Ty m} → LU A → LU A → Set where
  ⊑w  : ∀ {A} {u : LU A} → u ⊑ₗ whole
  ⊑L  : ∀ {A B} {u u′ : LU A} → u ⊑ₗ u′ → onlyL {B = B} u ⊑ₗ onlyL u′
  ⊑LB : ∀ {A B} {u u′ : LU A} {v : LU B} → u ⊑ₗ u′ → onlyL u ⊑ₗ bothLR u′ v
  ⊑R  : ∀ {A B} {v v′ : LU B} → v ⊑ₗ v′ → onlyR {A = A} v ⊑ₗ onlyR v′
  ⊑RB : ∀ {A B} {u : LU A} {v v′ : LU B} → v ⊑ₗ v′ → onlyR v ⊑ₗ bothLR u v′
  ⊑B  : ∀ {A B} {u u′ : LU A} {v v′ : LU B} → u ⊑ₗ u′ → v ⊑ₗ v′ → bothLR u v ⊑ₗ bothLR u′ v′

⊑ₗ-refl : ∀ {m} {A : Ty m} (u : LU A) → u ⊑ₗ u
⊑ₗ-refl whole      = ⊑w
⊑ₗ-refl (onlyL u)  = ⊑L (⊑ₗ-refl u)
⊑ₗ-refl (onlyR v)  = ⊑R (⊑ₗ-refl v)
⊑ₗ-refl (bothLR u v) = ⊑B (⊑ₗ-refl u) (⊑ₗ-refl v)

-- each use lies within the two together
⊑ₗ-∪ˡ : ∀ {m} {A : Ty m} (u v : LU A) → u ⊑ₗ u ∪ v
⊑ₗ-∪ʳ : ∀ {m} {A : Ty m} (u v : LU A) → v ⊑ₗ u ∪ v
⊑ₗ-∪ˡ whole      v           = ⊑w
⊑ₗ-∪ˡ (onlyL u)  whole       = ⊑w
⊑ₗ-∪ˡ (onlyL u)  (onlyL u′)  = ⊑L (⊑ₗ-∪ˡ u u′)
⊑ₗ-∪ˡ (onlyL u)  (onlyR v)   = ⊑LB (⊑ₗ-refl u)
⊑ₗ-∪ˡ (onlyL u)  (bothLR u′ v) = ⊑LB (⊑ₗ-∪ˡ u u′)
⊑ₗ-∪ˡ (onlyR v)  whole       = ⊑w
⊑ₗ-∪ˡ (onlyR v)  (onlyL u)   = ⊑RB (⊑ₗ-refl v)
⊑ₗ-∪ˡ (onlyR v)  (onlyR v′)  = ⊑R (⊑ₗ-∪ˡ v v′)
⊑ₗ-∪ˡ (onlyR v)  (bothLR u v′) = ⊑RB (⊑ₗ-∪ˡ v v′)
⊑ₗ-∪ˡ (bothLR u v) whole       = ⊑w
⊑ₗ-∪ˡ (bothLR u v) (onlyL u′)  = ⊑B (⊑ₗ-∪ˡ u u′) (⊑ₗ-refl v)
⊑ₗ-∪ˡ (bothLR u v) (onlyR v′)  = ⊑B (⊑ₗ-refl u) (⊑ₗ-∪ˡ v v′)
⊑ₗ-∪ˡ (bothLR u v) (bothLR u′ v′) = ⊑B (⊑ₗ-∪ˡ u u′) (⊑ₗ-∪ˡ v v′)
⊑ₗ-∪ʳ whole      v           = ⊑w
⊑ₗ-∪ʳ (onlyL u)  whole       = ⊑w
⊑ₗ-∪ʳ (onlyL u)  (onlyL u′)  = ⊑L (⊑ₗ-∪ʳ u u′)
⊑ₗ-∪ʳ (onlyL u)  (onlyR v)   = ⊑RB (⊑ₗ-refl v)
⊑ₗ-∪ʳ (onlyL u)  (bothLR u′ v) = ⊑B (⊑ₗ-∪ʳ u u′) (⊑ₗ-refl v)
⊑ₗ-∪ʳ (onlyR v)  whole       = ⊑w
⊑ₗ-∪ʳ (onlyR v)  (onlyL u)   = ⊑LB (⊑ₗ-refl u)
⊑ₗ-∪ʳ (onlyR v)  (onlyR v′)  = ⊑R (⊑ₗ-∪ʳ v v′)
⊑ₗ-∪ʳ (onlyR v)  (bothLR u v′) = ⊑B (⊑ₗ-refl u) (⊑ₗ-∪ʳ v v′)
⊑ₗ-∪ʳ (bothLR u v) whole       = ⊑w
⊑ₗ-∪ʳ (bothLR u v) (onlyL u′)  = ⊑LB (⊑ₗ-∪ʳ u u′)
⊑ₗ-∪ʳ (bothLR u v) (onlyR v′)  = ⊑RB (⊑ₗ-∪ʳ v v′)
⊑ₗ-∪ʳ (bothLR u v) (bothLR u′ v′) = ⊑B (⊑ₗ-∪ʳ u u′) (⊑ₗ-∪ʳ v v′)

------------------------------------------------------------------------
-- 2. A path usage of a context: per variable, absent or a live path usage.
------------------------------------------------------------------------

-- (head first, as `Usage`: the head is the last variable bound)
data PUse {m} : ∀ {n} → Ctx m n → Set where
  []  : PUse ∅
  _∷_ : ∀ {n} {Γ : Ctx m n} {A : Ty m} → Maybe (LU A) → PUse Γ → PUse (Γ ▸ A)

infixr 5 _∷_

-- nothing used
zeroP : ∀ {m n} {Γ : Ctx m n} → PUse Γ
zeroP {Γ = ∅}     = []
zeroP {Γ = Γ ▸ A} = nothing ∷ zeroP

-- one variable, whole
singleP : ∀ {m n} {Γ : Ctx m n} → Fin n → PUse Γ
singleP {Γ = Γ ▸ A} zero    = just whole ∷ zeroP
singleP {Γ = Γ ▸ A} (suc i) = nothing ∷ singleP i

-- one variable, at a path usage of its type (a path read: `fst (snd x)`)
data AtP {m} : ∀ {n} → Ctx m n → Fin n → Ty m → Set where
  here  : ∀ {n} {Γ : Ctx m n} {A} → AtP (Γ ▸ A) zero A
  there : ∀ {n} {Γ : Ctx m n} {A B i} → AtP Γ i A → AtP (Γ ▸ B) (suc i) A

pathP : ∀ {m n} {Γ : Ctx m n} {i : Fin n} {A : Ty m} → AtP Γ i A → LU A → PUse Γ
pathP here      u = just u ∷ zeroP
pathP (there a) u = nothing ∷ pathP a u

-- two uses together, variable by variable
_∪ₘ_ : ∀ {m} {A : Ty m} → Maybe (LU A) → Maybe (LU A) → Maybe (LU A)
nothing ∪ₘ y       = y
just u  ∪ₘ nothing = just u
just u  ∪ₘ just v  = just (u ∪ v)

infixl 6 _+ᵖ_
_+ᵖ_ : ∀ {m n} {Γ : Ctx m n} → PUse Γ → PUse Γ → PUse Γ
[]      +ᵖ []      = []
(x ∷ P) +ᵖ (y ∷ Q) = (x ∪ₘ y) ∷ (P +ᵖ Q)

-- the restriction order
data _⊑ₘ_ {m} {A : Ty m} : Maybe (LU A) → Maybe (LU A) → Set where
  ⊑none : ∀ {y} → nothing ⊑ₘ y
  ⊑just : ∀ {u v} → u ⊑ₗ v → just u ⊑ₘ just v

infix 4 _⊑ₘ_ _⊑ᵖ_
data _⊑ᵖ_ {m} : ∀ {n} {Γ : Ctx m n} → PUse Γ → PUse Γ → Set where
  []   : [] ⊑ᵖ []
  _∷_  : ∀ {n} {Γ : Ctx m n} {A} {x y : Maybe (LU A)} {P Q : PUse Γ} → x ⊑ₘ y → P ⊑ᵖ Q → (x ∷ P) ⊑ᵖ (y ∷ Q)

⊑ₘ-refl : ∀ {m} {A : Ty m} (x : Maybe (LU A)) → x ⊑ₘ x
⊑ₘ-refl nothing  = ⊑none
⊑ₘ-refl (just u) = ⊑just (⊑ₗ-refl u)

⊑ᵖ-refl : ∀ {m n} {Γ : Ctx m n} (P : PUse Γ) → P ⊑ᵖ P
⊑ᵖ-refl []      = []
⊑ᵖ-refl (x ∷ P) = ⊑ₘ-refl x ∷ ⊑ᵖ-refl P

⊑ₘ-∪ˡ : ∀ {m} {A : Ty m} (x y : Maybe (LU A)) → x ⊑ₘ x ∪ₘ y
⊑ₘ-∪ˡ nothing  y        = ⊑none
⊑ₘ-∪ˡ (just u) nothing  = ⊑just (⊑ₗ-refl u)
⊑ₘ-∪ˡ (just u) (just v) = ⊑just (⊑ₗ-∪ˡ u v)

⊑ₘ-∪ʳ : ∀ {m} {A : Ty m} (x y : Maybe (LU A)) → y ⊑ₘ x ∪ₘ y
⊑ₘ-∪ʳ nothing  y        = ⊑ₘ-refl y
⊑ₘ-∪ʳ (just u) nothing  = ⊑none
⊑ₘ-∪ʳ (just u) (just v) = ⊑just (⊑ₗ-∪ʳ u v)

⊑ᵖ-+ˡ : ∀ {m n} {Γ : Ctx m n} (P Q : PUse Γ) → P ⊑ᵖ P +ᵖ Q
⊑ᵖ-+ˡ []      []      = []
⊑ᵖ-+ˡ (x ∷ P) (y ∷ Q) = ⊑ₘ-∪ˡ x y ∷ ⊑ᵖ-+ˡ P Q

⊑ᵖ-+ʳ : ∀ {m n} {Γ : Ctx m n} (P Q : PUse Γ) → Q ⊑ᵖ P +ᵖ Q
⊑ᵖ-+ʳ []      []      = []
⊑ᵖ-+ʳ (x ∷ P) (y ∷ Q) = ⊑ₘ-∪ʳ x y ∷ ⊑ᵖ-+ʳ P Q

------------------------------------------------------------------------
-- 3. THE RESTRICTED CONTEXT: the variables present, each at the parts reached
-- (at the all-whole usage, `Once.Context._↾_`).
------------------------------------------------------------------------

liveP : ∀ {m n} {Γ : Ctx m n} → PUse Γ → ℕ
liveP []             = 0
liveP (nothing ∷ P)  = liveP P
liveP (just _ ∷ P)   = suc (liveP P)

infixl 6 _↾⁺_
_↾⁺_ : ∀ {m n} (Γ : Ctx m n) (P : PUse Γ) → Ctx m (liveP P)
∅       ↾⁺ []           = ∅
(Γ ▸ A) ↾⁺ (nothing ∷ P) = Γ ↾⁺ P
(Γ ▸ A) ↾⁺ (just u ∷ P)  = (Γ ↾⁺ P) ▸ rt u

------------------------------------------------------------------------
-- 4. AGREEMENT with the Spec's usage: present exactly where it is non-zero
-- (so the IR's environment `⟦ Γ ↾ Ψ ⟧ᶜ` holds the same variables, whole).
------------------------------------------------------------------------

data AgreeQ {m} {A : Ty m} : Maybe (LU A) → Quantity → Set where
  ag-zero : AgreeQ nothing Zero
  ag-one  : ∀ {u} → AgreeQ (just u) One
  ag-many : ∀ {u} → AgreeQ (just u) Many

data Agree {m} : ∀ {n} {Γ : Ctx m n} → PUse Γ → Usage n → Set where
  []  : Agree [] []
  _∷_ : ∀ {n} {Γ : Ctx m n} {A} {x : Maybe (LU A)} {q} {P : PUse Γ} {Ψ} → AgreeQ x q → Agree P Ψ → Agree (x ∷ P) (q ∷ Ψ)

------------------------------------------------------------------------
-- 5. A PATH, root first: from a variable's type `A` down to `B` through
-- projections (`fst (snd x)`), and the use of `A` it makes.
------------------------------------------------------------------------

data PC {m} : Ty m → Ty m → Set where
  here : ∀ {A} → PC A A
  inL  : ∀ {X Y B} → PC X B → PC (X * Y) B
  inR  : ∀ {X Y B} → PC Y B → PC (X * Y) B

-- one projection more, at the path's end
snocL : ∀ {m} {A X Y : Ty m} → PC A (X * Y) → PC A X
snocL here      = inL here
snocL (inL pc)  = inL (snocL pc)
snocL (inR pc)  = inR (snocL pc)

snocR : ∀ {m} {A X Y : Ty m} → PC A (X * Y) → PC A Y
snocR here      = inR here
snocR (inL pc)  = inL (snocR pc)
snocR (inR pc)  = inR (snocR pc)

-- the use of the variable a path makes: its end, whole
plug : ∀ {m} {A B : Ty m} → PC A B → LU A
plug here      = whole
plug (inL pc)  = onlyL (plug pc)
plug (inR pc)  = onlyR (plug pc)

-- the parts reached are the path's end
rt-plug : ∀ {m} {A B : Ty m} (pc : PC A B) → rt (plug pc) ≡ B
rt-plug here     = refl
rt-plug (inL pc) = rt-plug pc
rt-plug (inR pc) = rt-plug pc

-- one variable, at a use of its type
pathAt : ∀ {m n} {Γ : Ctx m n} (i : Fin n) → LU (lookup Γ i) → PUse Γ
pathAt {Γ = Γ ▸ A} zero    u = just u ∷ zeroP
pathAt {Γ = Γ ▸ A} (suc i) u = nothing ∷ pathAt i u

------------------------------------------------------------------------
-- 6. More of the order: transitivity, the head and the tail.
------------------------------------------------------------------------

⊑ₗ-trans : ∀ {m} {A : Ty m} {u v w : LU A} → u ⊑ₗ v → v ⊑ₗ w → u ⊑ₗ w
⊑ₗ-trans s ⊑w = ⊑w
⊑ₗ-trans (⊑L s)  (⊑L t)  = ⊑L (⊑ₗ-trans s t)
⊑ₗ-trans (⊑L s)  (⊑LB t) = ⊑LB (⊑ₗ-trans s t)
⊑ₗ-trans (⊑LB s) (⊑B t _) = ⊑LB (⊑ₗ-trans s t)
⊑ₗ-trans (⊑R s)  (⊑R t)  = ⊑R (⊑ₗ-trans s t)
⊑ₗ-trans (⊑R s)  (⊑RB t) = ⊑RB (⊑ₗ-trans s t)
⊑ₗ-trans (⊑RB s) (⊑B _ t) = ⊑RB (⊑ₗ-trans s t)
⊑ₗ-trans (⊑B s s′) (⊑B t t′) = ⊑B (⊑ₗ-trans s t) (⊑ₗ-trans s′ t′)

⊑ₘ-trans : ∀ {m} {A : Ty m} {x y z : Maybe (LU A)} → x ⊑ₘ y → y ⊑ₘ z → x ⊑ₘ z
⊑ₘ-trans ⊑none     t          = ⊑none
⊑ₘ-trans (⊑just s) (⊑just t)  = ⊑just (⊑ₗ-trans s t)

⊑ᵖ-trans : ∀ {m n} {Γ : Ctx m n} {P Q R : PUse Γ} → P ⊑ᵖ Q → Q ⊑ᵖ R → P ⊑ᵖ R
⊑ᵖ-trans []       []       = []
⊑ᵖ-trans (s ∷ ss) (t ∷ ts) = ⊑ₘ-trans s t ∷ ⊑ᵖ-trans ss ts

hdP : ∀ {m n} {Γ : Ctx m n} {A : Ty m} → PUse (Γ ▸ A) → Maybe (LU A)
hdP (x ∷ P) = x

tlP : ∀ {m n} {Γ : Ctx m n} {A : Ty m} → PUse (Γ ▸ A) → PUse Γ
tlP (x ∷ P) = P

-- a binder's use within the whole argument (a lambda's read body is read over it)
⊑ᵖ-hdw : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ ▸ A)) → P ⊑ᵖ (just whole ∷ tlP P)
⊑ᵖ-hdw (nothing ∷ P) = ⊑none ∷ ⊑ᵖ-refl P
⊑ᵖ-hdw (just u ∷ P)  = ⊑just ⊑w ∷ ⊑ᵖ-refl P

-- nothing lies below everything
⊑ᵖ-zero : ∀ {m n} {Γ : Ctx m n} (P : PUse Γ) → zeroP ⊑ᵖ P
⊑ᵖ-zero []      = []
⊑ᵖ-zero (x ∷ P) = ⊑none ∷ ⊑ᵖ-zero P

------------------------------------------------------------------------
-- 7. AGREEMENT is kept by the usage algebra (`pu` against an expression's
-- usage, clause for clause: `Bridge.Expr.Translate.agree`).
------------------------------------------------------------------------

agree-zero : ∀ {m n} {Γ : Ctx m n} → Agree (zeroP {Γ = Γ}) zeroUsage
agree-zero {Γ = ∅}     = []
agree-zero {Γ = Γ ▸ A} = ag-zero ∷ agree-zero

agree-pathAt : ∀ {m n} {Γ : Ctx m n} (i : Fin n) (u : LU (lookup Γ i)) → Agree (pathAt {Γ = Γ} i u) (singleUse i One)
agree-pathAt {Γ = Γ ▸ A} zero    u = ag-one ∷ agree-zero
agree-pathAt {Γ = Γ ▸ A} (suc i) u = ag-zero ∷ agree-pathAt {Γ = Γ} i u

-- presence only: another use of the same variable agrees alike
agree-pathAt′ : ∀ {m n} {Γ : Ctx m n} (i : Fin n) (u v : LU (lookup Γ i)) {Ψ : Usage n}
              → Agree (pathAt {Γ = Γ} i u) Ψ → Agree (pathAt {Γ = Γ} i v) Ψ
agree-pathAt′ {Γ = Γ ▸ A} zero    u v (ag-one ∷ a)  = ag-one ∷ a
agree-pathAt′ {Γ = Γ ▸ A} zero    u v (ag-many ∷ a) = ag-many ∷ a
agree-pathAt′ {Γ = Γ ▸ A} (suc i) u v (ag-zero ∷ a) = ag-zero ∷ agree-pathAt′ {Γ = Γ} i u v a

agreeQ-+ : ∀ {m} {A : Ty m} {x y : Maybe (LU A)} {p q : Quantity} → AgreeQ x p → AgreeQ y q → AgreeQ (x ∪ₘ y) (p +q q)
agreeQ-+ ag-zero ag-zero = ag-zero
agreeQ-+ ag-zero ag-one  = ag-one
agreeQ-+ ag-zero ag-many = ag-many
agreeQ-+ ag-one  ag-zero = ag-one
agreeQ-+ ag-one  ag-one  = ag-many
agreeQ-+ ag-one  ag-many = ag-many
agreeQ-+ ag-many ag-zero = ag-many
agreeQ-+ ag-many ag-one  = ag-many
agreeQ-+ ag-many ag-many = ag-many

agree-+ : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Ψ Φ : Usage n} → Agree P Ψ → Agree Q Φ → Agree (P +ᵖ Q) (Ψ +ᵘ Φ)
agree-+ []       []       = []
agree-+ (a ∷ as) (b ∷ bs) = agreeQ-+ a b ∷ agree-+ as bs

agreeQ-⊔ : ∀ {m} {A : Ty m} {x y : Maybe (LU A)} {p q : Quantity} → AgreeQ x p → AgreeQ y q → AgreeQ (x ∪ₘ y) (p ⊔q q)
agreeQ-⊔ ag-zero ag-zero = ag-zero
agreeQ-⊔ ag-zero ag-one  = ag-one
agreeQ-⊔ ag-zero ag-many = ag-many
agreeQ-⊔ ag-one  ag-zero = ag-one
agreeQ-⊔ ag-one  ag-one  = ag-one
agreeQ-⊔ ag-one  ag-many = ag-many
agreeQ-⊔ ag-many ag-zero = ag-many
agreeQ-⊔ ag-many ag-one  = ag-many
agreeQ-⊔ ag-many ag-many = ag-many

agree-⊔ : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Ψ Φ : Usage n} → Agree P Ψ → Agree Q Φ → Agree (P +ᵖ Q) (Ψ ⊔ᵘ Φ)
agree-⊔ []       []       = []
agree-⊔ (a ∷ as) (b ∷ bs) = agreeQ-⊔ a b ∷ agree-⊔ as bs

-- scaling by a used quantity keeps presence
agree-*One : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} → Agree P Ψ → Agree P (One *ᵘ Ψ)
agree-*One []             = []
agree-*One (ag-zero ∷ as) = ag-zero ∷ agree-*One as
agree-*One (ag-one ∷ as)  = ag-one ∷ agree-*One as
agree-*One (ag-many ∷ as) = ag-many ∷ agree-*One as

agree-*Many : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} → Agree P Ψ → Agree P (Many *ᵘ Ψ)
agree-*Many []             = []
agree-*Many (ag-zero ∷ as) = ag-zero ∷ agree-*Many as
agree-*Many (ag-one ∷ as)  = ag-many ∷ agree-*Many as
agree-*Many (ag-many ∷ as) = ag-many ∷ agree-*Many as

agree-tl : ∀ {m n} {Γ : Ctx m n} {A : Ty m} {P : PUse (Γ ▸ A)} {q : Quantity} {Ψ : Usage n} → Agree P (q ∷ Ψ) → Agree (tlP P) Ψ
agree-tl (a ∷ as) = as

-- an erased binder has no slot
agree-hd0 : ∀ {m n} {Γ : Ctx m n} {A : Ty m} {P : PUse (Γ ▸ A)} {Ψ : Usage n} → Agree P (Zero ∷ Ψ) → hdP P ≡ nothing
agree-hd0 (ag-zero ∷ as) = refl

-- nothing added changes nothing
zero-+ᵖ : ∀ {m n} {Γ : Ctx m n} (P : PUse Γ) → zeroP +ᵖ P ≡ P
zero-+ᵖ []      = refl
zero-+ᵖ (x ∷ P) = cong (x ∷_) (zero-+ᵖ P)
