------------------------------------------------------------------------
-- Once.LinCore.Core.LentFold.Layer (was `LentFold`, T4b):
-- ★ D522 (c): A FOLD READ IN PLACE, the layer side.
--
-- D520's lent fold gives its algebra the node (lent) and the children's
-- results at the layer's SHAPE (`shapeF`: a `Kμ` payload, which owns cells,
-- stays lent and is a unit there). A layer with no `Kμ` is its own shape, so an
-- owned fold's algebra serves the lent fold unchanged: cast along
-- `shapeL`, which costs no code (`cast` moves the term, not the value).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.Core.LentFold.Layer (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_,_)
open import Data.Sum using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; cong₂; subst)

open import Once.LinCore.Core.Syntax fmt

-- a layer with no payload that owns cells
data NoMu : LF → Set where
  nm-id   : NoMu Idf
  nm-one  : NoMu Kone
  nm-zero : NoMu Kzero
  nm-b    : ∀ b → NoMu (Kb b)
  nm-⊕    : ∀ {F G} → NoMu F → NoMu G → NoMu (F ⊕f G)
  nm-⊗    : ∀ {F G} → NoMu F → NoMu G → NoMu (F ⊗f G)

both : ∀ {P Q R : Set} → (P → Q → R) → Maybe P → Maybe Q → Maybe R
both k (just p) (just q) = just (k p q)
both k (just p) nothing  = nothing
both k nothing  _        = nothing

noMu? : ∀ F → Maybe (NoMu F)
noMu? Idf      = just nm-id
noMu? Kone     = just nm-one
noMu? Kzero    = just nm-zero
noMu? (Kb b)   = just (nm-b b)
noMu? (Kμ _)   = nothing
noMu? (F ⊕f G) = both nm-⊕ (noMu? F) (noMu? G)
noMu? (F ⊗f G) = both nm-⊗ (noMu? F) (noMu? G)

-- such a layer is its own shape: the type, and a value of it
shapeL : ∀ {G} → NoMu G → ∀ X → LF∙ (shapeF G) X ≡ LF∙ G X
shapeL nm-id       X = refl
shapeL nm-one      X = refl
shapeL nm-zero     X = refl
shapeL (nm-b b)    X = refl
shapeL (nm-⊕ m n)  X = cong₂ _⊕t_ (shapeL m X) (shapeL n X)
shapeL (nm-⊗ m n)  X = cong₂ _⊗t_ (shapeL m X) (shapeL n X)

toFS : ∀ {G} {X : Set} → NoMu G → FS (shapeF G) X → FS G X
toFS nm-id      y        = y
toFS nm-one     y        = y
toFS nm-zero    ()
toFS (nm-b b)   y        = y
toFS (nm-⊕ m n) (inj₁ y) = inj₁ (toFS m y)
toFS (nm-⊕ m n) (inj₂ z) = inj₂ (toFS n z)
toFS (nm-⊗ m n) (y , z)  = (toFS m y , toFS n z)

-- moving a value along a sum's or a product's equation moves its parts
subst-⊕₁ : ∀ {A A′ B B′ : LTy} (p : A ≡ A′) (q : B ≡ B′) (a : ⟦ A ⟧)
         → subst ⟦_⟧ (cong₂ _⊕t_ p q) (inj₁ a) ≡ inj₁ (subst ⟦_⟧ p a)
subst-⊕₁ refl refl a = refl

subst-⊕₂ : ∀ {A A′ B B′ : LTy} (p : A ≡ A′) (q : B ≡ B′) (b : ⟦ B ⟧)
         → subst ⟦_⟧ (cong₂ _⊕t_ p q) (inj₂ b) ≡ inj₂ (subst ⟦_⟧ q b)
subst-⊕₂ refl refl b = refl

subst-⊗ : ∀ {A A′ B B′ : LTy} (p : A ≡ A′) (q : B ≡ B′) (a : ⟦ A ⟧) (b : ⟦ B ⟧)
        → subst ⟦_⟧ (cong₂ _⊗t_ p q) (a , b) ≡ (subst ⟦_⟧ p a , subst ⟦_⟧ q b)
subst-⊗ refl refl a b = refl

-- the shape's value, moved along `shapeL`, is the layer's
subst-coh : ∀ {G} (n : NoMu G) X (y : FS (shapeF G) ⟦ X ⟧)
          → subst ⟦_⟧ (shapeL n X) (coh⁻¹ (shapeF G) X y) ≡ coh⁻¹ G X (toFS n y)
subst-coh nm-id      X y        = refl
subst-coh nm-one     X y        = refl
subst-coh nm-zero    X ()
subst-coh (nm-b b)   X y        = refl
subst-coh {G ⊕f H} (nm-⊕ m n) X (inj₁ y) =
  Relation.Binary.PropositionalEquality.trans (subst-⊕₁ (shapeL m X) (shapeL n X) (coh⁻¹ (shapeF G) X y))
                                              (Relation.Binary.PropositionalEquality.cong inj₁ (subst-coh m X y))
subst-coh {G ⊕f H} (nm-⊕ m n) X (inj₂ z) =
  Relation.Binary.PropositionalEquality.trans (subst-⊕₂ (shapeL m X) (shapeL n X) (coh⁻¹ (shapeF H) X z))
                                              (Relation.Binary.PropositionalEquality.cong inj₂ (subst-coh n X z))
subst-coh {G ⊗f H} (nm-⊗ m n) X (y , z) =
  Relation.Binary.PropositionalEquality.trans (subst-⊗ (shapeL m X) (shapeL n X) (coh⁻¹ (shapeF G) X y) (coh⁻¹ (shapeF H) X z))
                                              (cong₂ _,_ (subst-coh m X y) (subst-coh n X z))
