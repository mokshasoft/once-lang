------------------------------------------------------------------------
-- Once.Semantics.Functor.Laws
--
-- Coinductive equational LAWS over the polynomial-functor kernel
-- (`Once.Semantics.Functor`), separated from the definitions module so the
-- denotational meaning can import the kernel *functions* only (Plan 0.47
-- step 3).
--
-- Contents: the relational interpretation `⟦_⟧SF-rel`, the bisimulation
-- relation `_∼S_` and its reflexivity, the relational-map lemmas, and the
-- identity-anamorphism law `anaS-Out-id`, stated UP TO BISIMILARITY.
--
-- Plan 0.159 (small postulates, plan 0.111 §5): the coalgebraic
-- extensionality postulate `bisimS-to-eq` (bisimilar ⇒ equal; provable in
-- Cubical Agda, not in stock Agda) is GONE. Its only uses turned bisimulation
-- witnesses into equalities for laws nobody consumed (`anaS-Out-id` here,
-- `sem-CoIn-CoOut` / `sem-ana-Out-id` in `Once.Semantics.Value.Laws`); those
-- laws are now stated as `_∼S_`, which is what is proved.
------------------------------------------------------------------------

module Once.Semantics.Functor.Laws where

open import Data.Empty using (⊥)
open import Data.Product using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Res using (Res; stopped; returns; Res-rel; rel-stopped; rel-returns)

open import Once.IR.Semantics.Polynomial
open import Once.Spec.Polynomial using (SFunctor; SId; SK; _S⊕_; _S⊗_; sfmap; ⟦_⟧SF)
open Once.IR.Semantics.Polynomial.νS using (unfoldS)

-- | Relational interpretation of semantic functors
--
-- Lifts a relation R : A → B → Set through functor structure.
-- Two F-structures are related if corresponding parts are related.
--
⟦_⟧SF-rel : (F : SFunctor) {A B : Set} (R : A → B → Set)
          → ⟦ F ⟧SF A → ⟦ F ⟧SF B → Set
⟦ SK _ ⟧SF-rel R x y = x ≡ y
⟦ SId ⟧SF-rel R x y = R x y
⟦ F S⊕ G ⟧SF-rel R (inj₁ x) (inj₁ y) = ⟦ F ⟧SF-rel R x y
⟦ F S⊕ G ⟧SF-rel R (inj₁ _) (inj₂ _) = ⊥
⟦ F S⊕ G ⟧SF-rel R (inj₂ _) (inj₁ _) = ⊥
⟦ F S⊕ G ⟧SF-rel R (inj₂ x) (inj₂ y) = ⟦ G ⟧SF-rel R x y
⟦ F S⊗ G ⟧SF-rel R (x₁ , x₂) (y₁ , y₂) = ⟦ F ⟧SF-rel R x₁ y₁ × ⟦ G ⟧SF-rel R x₂ y₂

-- | Bisimulation relation on νS F (coinductive)
--
-- Two coinductive values are bisimilar if their unfoldings are related
-- through the relational interpretation, with bisimilarity at recursive positions.
--
record _∼S_ {F : SFunctor} (x y : νS F) : Set where
  coinductive
  field
    unfoldS-∼ : Res-rel (⟦ F ⟧SF-rel (_∼S_ {F})) (unfoldS x) (unfoldS y)

open _∼S_

-- | Bisimilarity is reflexive (guardedness-checked: the corecursive call sits
-- structurally at `SId` of the mutual `sfmap-∼S-refl`, D062).
mutual
  ∼S-refl : ∀ {F : SFunctor} (x : νS F) → x ∼S x
  unfoldS-∼ (∼S-refl {F} x) = res-∼S-refl F (unfoldS x)

  res-∼S-refl : ∀ {F : SFunctor} (H : SFunctor) (r : Res (⟦ H ⟧SF (νS F)))
              → Res-rel (⟦ H ⟧SF-rel (_∼S_ {F})) r r
  res-∼S-refl H stopped     = rel-stopped
  res-∼S-refl H (returns v) = rel-returns (sfmap-∼S-refl H v)

  sfmap-∼S-refl : ∀ {F : SFunctor} (H : SFunctor) (v : ⟦ H ⟧SF (νS F))
                → ⟦ H ⟧SF-rel (_∼S_ {F}) v v
  sfmap-∼S-refl (SK _)     v         = refl
  sfmap-∼S-refl SId        v         = ∼S-refl v
  sfmap-∼S-refl (H₁ S⊕ H₂) (inj₁ v)  = sfmap-∼S-refl H₁ v
  sfmap-∼S-refl (H₁ S⊕ H₂) (inj₂ v)  = sfmap-∼S-refl H₂ v
  sfmap-∼S-refl (H₁ S⊗ H₂) (v₁ , v₂) = sfmap-∼S-refl H₁ v₁ , sfmap-∼S-refl H₂ v₂

-- | sfmap preserves relational structure
--
-- If R relates recursive positions, then sfmap lifts R through F.
--
sfmap-rel : ∀ F {A B : Set} {R : A → B → Set} {f : A → A} {g : B → B}
          → (∀ a b → R a b → R (f a) (g b))
          → ∀ x y → ⟦ F ⟧SF-rel R x y → ⟦ F ⟧SF-rel R (sfmap F f x) (sfmap F g y)
sfmap-rel (SK _) pres x y r = r
sfmap-rel SId pres x y r = pres x y r
sfmap-rel (F S⊕ G) pres (inj₁ x) (inj₁ y) r = sfmap-rel F pres x y r
sfmap-rel (F S⊕ G) pres (inj₂ x) (inj₂ y) r = sfmap-rel G pres x y r
sfmap-rel (F S⊗ G) pres (x₁ , x₂) (y₁ , y₂) (r₁ , r₂) =
  sfmap-rel F pres x₁ y₁ r₁ , sfmap-rel G pres x₂ y₂ r₂

-- | sfmap f relates to identity when f relates to identity
--
sfmap-f-rel : ∀ F {A : Set} {R : A → A → Set} {f : A → A}
            → (∀ a → R (f a) a)
            → ∀ x → ⟦ F ⟧SF-rel R (sfmap F f x) x
sfmap-f-rel (SK _) hyp x = refl
sfmap-f-rel SId hyp x = hyp x
sfmap-f-rel (F S⊕ G) hyp (inj₁ x) = sfmap-f-rel F hyp x
sfmap-f-rel (F S⊕ G) hyp (inj₂ x) = sfmap-f-rel G hyp x
sfmap-f-rel (F S⊗ G) hyp (x₁ , x₂) = sfmap-f-rel F hyp x₁ , sfmap-f-rel G hyp x₂

-- | anaS unfoldS is bisimilar to id (coinductive proof)
--
-- D062: guardedness-CHECKED (global `--guardedness`). The dual mutual
-- `sfmapAna-bisim` places the corecursive `anaS-unfoldS-bisim` call structurally
-- at `SId`, so Agda sees the guard with no termination-pragma assertion.
mutual
  anaS-unfoldS-bisim : ∀ {F : SFunctor} (x : νS F) → anaS {F} unfoldS x ∼S x
  unfoldS-∼ (anaS-unfoldS-bisim {F} x) = anaLayerS-bisim F (unfoldS x)

  -- plan 0.98: the layer is a `Res`, so the bisimulation compares results —
  -- they stop together, or both return related layers. Split here, in its own
  -- clause, rather than under a `with`: the corecursive call must stay
  -- syntactically under a constructor for guardedness.
  anaLayerS-bisim : ∀ {F : SFunctor} (H : SFunctor) (r : Res (⟦ H ⟧SF (νS F)))
                  → Res-rel (⟦ H ⟧SF-rel (_∼S_ {F})) (anaLayerS H unfoldS r) r
  anaLayerS-bisim H stopped     = rel-stopped
  anaLayerS-bisim H (returns v) = rel-returns (sfmapAna-bisim H v)

  sfmapAna-bisim : ∀ {F : SFunctor} (H : SFunctor) (v : ⟦ H ⟧SF (νS F))
                 → ⟦ H ⟧SF-rel (_∼S_ {F}) (sfmapAna H unfoldS v) v
  sfmapAna-bisim (SK _)     v        = refl
  sfmapAna-bisim SId        v        = anaS-unfoldS-bisim v
  sfmapAna-bisim (H₁ S⊕ H₂) (inj₁ v) = sfmapAna-bisim H₁ v
  sfmapAna-bisim (H₁ S⊕ H₂) (inj₂ v) = sfmapAna-bisim H₂ v
  sfmapAna-bisim (H₁ S⊗ H₂) (v₁ , v₂) = sfmapAna-bisim H₁ v₁ , sfmapAna-bisim H₂ v₂

-- | Identity anamorphism: anaS unfoldS ∼ id, up to bisimilarity (PROVEN).
anaS-Out-id : ∀ (F : SFunctor) (x : νS F) → anaS {F} unfoldS x ∼S x
anaS-Out-id F x = anaS-unfoldS-bisim x
