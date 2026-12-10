------------------------------------------------------------------------
-- Once.Semantics.Value.Laws
--
-- Equational LAWS over the value semantics (`Once.Semantics.Value`),
-- separated from the definitions module so the denotational meaning can
-- import the semantic *functions* without dragging in the extensionality
-- axiom `funext` (Plan 0.47 step 3).
--
-- Contents: the catamorphism identity `sem-cata-In-id` (needs `funext`),
-- the coinductive identity laws `sem-CoIn-CoOut` / `sem-ana-Out-id`, stated
-- UP TO BISIMILARITY (`_∼S_`).
--
-- Plan 0.159 (small postulates, plan 0.111 §5): this module did not check
-- since plan 0.98 made `unfoldS`/`sem-CoOut` `Res`-valued (it has no
-- importer but the equally stale `Once.Semantics.Machine.Laws`; D132 keeps
-- both as the categorical laws). Revived against the `Res` layer, and the
-- coinductive laws no longer go through the removed `bisimS-to-eq`
-- postulate: they state the bisimilarity that is proved. `sem-CoIn-CoOut`
-- now reads "if `CoOut` observes a layer, `CoIn` of it is bisimilar to the
-- value" (an observation may stop since plan 0.98).
------------------------------------------------------------------------

-- Plan 0.72 (D112): `FloatRep` joins `IntRep`, as in `Semantics.Value`.
module Once.Semantics.Value.Laws (IntRep : Set) (FloatRep : Set) where

open import Data.Product using (_×_; _,_)
open import Once.Spec.Type using (WFFun; ∅ₖ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong; sym; trans; subst)

open import Once.Spec.Type using (Fun)
open import Once.IR.Semantics.FunctorMeaning using (translateF)
open import Once.IR.Semantics.Polynomial
open import Once.Spec.Polynomial using (SFunctor; SId; SK; _S⊕_; _S⊗_; inS; μS; ⟦_⟧SF)
open Once.IR.Semantics.Polynomial.νS using (unfoldS)
open import Once.Res using (Res; stopped; returns; mapRes; Res-rel; rel-stopped; rel-returns)
open import Once.Semantics.Functor using (cataS-In-id)
open import Once.Semantics.Functor.Laws
  using (_∼S_; ⟦_⟧SF-rel; sfmap-∼S-refl)
open Once.Semantics.Functor.Laws._∼S_ using (unfoldS-∼)
open import Once.IR.Semantics.Value IntRep FloatRep
open import Once.Semantics.Value IntRep FloatRep

-- | Function extensionality (used only by `sem-cata-In-id`). A valid axiom
--   (provable in Cubical Agda); kept here so the definitions module
--   depends on nothing but its own definitions.
postulate
  funext : ∀ {A : Set} {B : A → Set} {f g : (x : A) → B x} →
           (∀ x → f x ≡ g x) → f ≡ g

------------------------------------------------------------------------
-- Identity Catamorphism
------------------------------------------------------------------------

-- | Identity catamorphism: cata with In algebra is identity (PROVEN).
sem-cata-In-id : ∀ {F : Fun 0} → (wf : WFFun ∅ₖ F) → (x : ⟦μ⟧ F) → sem-cata wf (sem-In F) x ≡ x
sem-cata-In-id {F} wf x =
  let TF = translateF IntRep FloatRep F
      alg′ : ⟦ TF ⟧SF (μS TF) → μS TF
      alg′ y = (inS (coerce-μ-in F (⟦μ⟧ F) (coerce-μ-out wf (⟦μ⟧ F) y)))
      alg′-eq : ∀ y → alg′ y ≡ (inS y)
      alg′-eq y = cong inS (coerce-μ⁻¹-round-trip wf (⟦μ⟧ F) y)
      alg′≡In : alg′ ≡ inS
      alg′≡In = funext alg′-eq
      step1 : cataS {TF} alg′ x ≡ cataS inS x
      step1 = cong (λ f → cataS f x) alg′≡In
      step2 : cataS {TF} inS x ≡ x
      step2 = cataS-In-id x
  in trans step1 step2

------------------------------------------------------------------------
-- Coinductive identity laws (via bisimulation)
------------------------------------------------------------------------

private
  ⊎injˡ : ∀ {A B : Set} {x y : A} → _≡_ {A = A ⊎ B} (inj₁ x) (inj₁ y) → x ≡ y
  ⊎injˡ refl = refl
  ⊎injʳ : ∀ {A B : Set} {x y : B} → _≡_ {A = A ⊎ B} (inj₂ x) (inj₂ y) → x ≡ y
  ⊎injʳ refl = refl
  ×injˡ : ∀ {A B : Set} {x₁ y₁ : A} {x₂ y₂ : B} → _≡_ {A = A × B} (x₁ , x₂) (y₁ , y₂) → x₁ ≡ y₁
  ×injˡ refl = refl
  ×injʳ : ∀ {A B : Set} {x₁ y₁ : A} {x₂ y₂ : B} → _≡_ {A = A × B} (x₁ , x₂) (y₁ , y₂) → x₂ ≡ y₂
  ×injʳ refl = refl

  -- The `CoIn ∘ CoOut` step at one observation: a layer `CoOut` returns,
  -- put back by `CoIn`, is related to the layer `unfoldS` gives. Non-recursive.
  CoIn-CoOut-layer : ∀ {F} (wf : WFFun ∅ₖ F) (r : Res (⟦ translateF IntRep FloatRep F ⟧SF (⟦ν⟧ F)))
                       (l : ⟦ F ⟧F (⟦ν⟧ F))
                   → mapRes (coerce-ν-out wf (⟦ν⟧ F)) r ≡ returns l
                   → Res-rel (⟦ translateF IntRep FloatRep F ⟧SF-rel (_∼S_ {translateF IntRep FloatRep F}))
                       (returns (coerce-ν-in F (⟦ν⟧ F) l)) r
  CoIn-CoOut-layer wf stopped     l ()
  CoIn-CoOut-layer {F} wf (returns v) l eq =
    rel-returns
      (subst (λ z → ⟦ translateF IntRep FloatRep F ⟧SF-rel _∼S_ (coerce-ν-in F (⟦ν⟧ F) z) v)
             (returns-inj eq)
             (subst (λ z → ⟦ translateF IntRep FloatRep F ⟧SF-rel _∼S_ z v)
                    (sym (coerce-μ⁻¹-round-trip wf (⟦ν⟧ F) v))
                    (sfmap-∼S-refl (translateF IntRep FloatRep F) v)))
    where
      returns-inj : ∀ {X : Set} {x y : X} → returns x ≡ returns y → x ≡ y
      returns-inj refl = refl

-- | CoIn after CoOut, up to bisimilarity: when `CoOut` observes a layer `l`
-- of `x`, `CoIn l` is bisimilar to `x` (PROVEN).
sem-CoIn-CoOut : ∀ {F : Fun 0} → (wf : WFFun ∅ₖ F) → (x : ⟦ν⟧ F) (l : ⟦ F ⟧F (⟦ν⟧ F))
               → sem-CoOut wf x ≡ returns l → sem-CoIn F l ∼S x
unfoldS-∼ (sem-CoIn-CoOut wf x l eq) = CoIn-CoOut-layer wf (unfoldS x) l eq

-- | sem-ana with the destructor coalgebra (`sem-CoOut`) is the identity up to
-- bisimilarity, by a DIRECT guarded bisimulation (D062). The round-trip
-- equality is threaded as a DATA argument through the structural
-- `sem-ana-Out-rel`, whose `SId` leaf places the corecursive call
-- STRUCTURALLY (no subst wrapping); `sem-ana-Out-layer` is the `Res` split
-- (plan 0.98), mutual for the same reason as `anaLayerS`.
mutual
  sem-ana-Out-bisim : ∀ {F} (wf : WFFun ∅ₖ F) (v w : ⟦ν⟧ F)
                    → v ≡ w → sem-ana F (sem-CoOut wf) v ∼S w
  unfoldS-∼ (sem-ana-Out-bisim {F} wf v w v≡w) =
    sem-ana-Out-layer wf (unfoldS v) (unfoldS w) (cong unfoldS v≡w)

  sem-ana-Out-layer : ∀ {F} (wf : WFFun ∅ₖ F) (r s : Res (⟦ translateF IntRep FloatRep F ⟧SF (⟦ν⟧ F)))
                    → r ≡ s
                    → Res-rel (⟦ translateF IntRep FloatRep F ⟧SF-rel (_∼S_ {translateF IntRep FloatRep F}))
                        (semAnaLayer F (⟦ν⟧ F) (sem-CoOut wf) (mapRes (coerce-ν-out wf (⟦ν⟧ F)) r)) s
  sem-ana-Out-layer wf stopped     _ refl = rel-stopped
  sem-ana-Out-layer {F} wf (returns a) _ refl =
    rel-returns (sem-ana-Out-rel wf (translateF IntRep FloatRep F)
                  (coerce-ν-in F (⟦ν⟧ F) (coerce-ν-out wf (⟦ν⟧ F) a)) a
                  (coerce-μ⁻¹-round-trip wf (⟦ν⟧ F) a))

  sem-ana-Out-rel : ∀ {F} (wf : WFFun ∅ₖ F) (H : SFunctor)
                    (a b : ⟦ H ⟧SF (⟦ν⟧ F)) → a ≡ b
                  → ⟦ H ⟧SF-rel (_∼S_ {translateF IntRep FloatRep F})
                      (sfmapSemAna F H (sem-CoOut wf) a) b
  sem-ana-Out-rel wf (SK _)     a b a≡b = a≡b
  sem-ana-Out-rel wf SId        a b a≡b = sem-ana-Out-bisim wf a b a≡b
  sem-ana-Out-rel wf (H₁ S⊕ H₂) (inj₁ a) (inj₁ b) eq = sem-ana-Out-rel wf H₁ a b (⊎injˡ eq)
  sem-ana-Out-rel wf (H₁ S⊕ H₂) (inj₁ a) (inj₂ b) ()
  sem-ana-Out-rel wf (H₁ S⊕ H₂) (inj₂ a) (inj₁ b) ()
  sem-ana-Out-rel wf (H₁ S⊕ H₂) (inj₂ a) (inj₂ b) eq = sem-ana-Out-rel wf H₂ a b (⊎injʳ eq)
  sem-ana-Out-rel wf (H₁ S⊗ H₂) (a₁ , a₂) (b₁ , b₂) eq =
    sem-ana-Out-rel wf H₁ a₁ b₁ (×injˡ eq) , sem-ana-Out-rel wf H₂ a₂ b₂ (×injʳ eq)

-- | Identity anamorphism, up to bisimilarity: ana with the CoOut coalgebra
-- is bisimilar to the identity (PROVEN).
sem-ana-Out-id : ∀ {F : Fun 0} → (wf : WFFun ∅ₖ F) → (x : ⟦ν⟧ F) → sem-ana F (sem-CoOut wf) x ∼S x
sem-ana-Out-id {F} wf x = sem-ana-Out-bisim wf x x refl
