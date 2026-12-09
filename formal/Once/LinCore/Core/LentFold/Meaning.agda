{-# OPTIONS --guardedness #-}
------------------------------------------------------------------------
-- Once.LinCore.Core.LentFold.Meaning (was `LentFoldSem`, T4b):
-- ★ D522 (c): A FOLD READ IN PLACE, the meaning side. Over a layer with no
-- `Kμ` (`Core.LentFold.Layer.NoMu`), the lent fold whose algebra ignores the node means
-- the owned fold: the children's results at the shape are the layer's
-- (`toFS`), node by node.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Core.LentFold.Meaning (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst)

open import Once.IR.Semantics.Iterative using (T∞; _>>=∞_; fmap∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; ret-bind; bind-assoc)
open import Once.LinCore.Core.LentFold.Layer fmt using (NoMu; nm-id; nm-one; nm-zero; nm-b; nm-⊕; nm-⊗; toFS)

module _ {Γ : Cx} (ρ : Env Γ) where
  open Sem ρ using (cataC; travC; bcataC; travS)

  -- a map after a bind, as a continuation
  fmap-bind : ∀ {X Y Z : Set} (m : T∞ X) (f : X → Y) (k : Y → T∞ Z) → (fmap∞ f m >>=∞ k) ≈ (m >>=∞ λ x → k (f x))
  fmap-bind m f k = ≈-trans (bind-assoc m _ k) (>>=-cong ≈-refl (λ _ → ret-bind))

  mutual
    bcata≈ : ∀ F (n : NoMu F) {X : Set} (alg : FS F X → T∞ X) (alg′ : FS F (Mu F) → FS (shapeF F) X → T∞ X)
           → (∀ w y → alg′ w y ≡ alg (toFS n y)) → ∀ x → bcataC F alg′ x ≈ cataC F alg x
    bcata≈ F n alg alg′ h (inμ w) =
      ≈-trans (>>=-cong ≈-refl (λ y → subst (λ m → alg′ w y ≈ m) (h w y) ≈-refl))
              (travS≈ F F n n alg alg′ h w alg)

    -- the traversal, against a continuation of the layer
    travS≈ : ∀ F G (nF : NoMu F) (nG : NoMu G) {X Y : Set} (alg : FS F X → T∞ X) (alg′ : FS F (Mu F) → FS (shapeF F) X → T∞ X)
           → (∀ w y → alg′ w y ≡ alg (toFS nF y)) → ∀ w (k : FS G X → T∞ Y)
           → (travS F G alg′ w >>=∞ λ y → k (toFS nG y)) ≈ (travC F G alg w >>=∞ k)
    travS≈ F _ nF nm-id alg alg′ h y k = >>=-cong (bcata≈ F nF alg alg′ h y) (λ _ → ≈-refl)
    travS≈ F _ nF nm-one alg alg′ h y k = ≈-trans ret-bind (≈-sym ret-bind)
    travS≈ F _ nF nm-zero alg alg′ h () k
    travS≈ F _ nF (nm-b b) alg alg′ h y k = ≈-trans ret-bind (≈-sym ret-bind)
    travS≈ F (G ⊕f H) nF (nm-⊕ m n) alg alg′ h (inj₁ y) k =
      ≈-trans (fmap-bind (travS F G alg′ y) inj₁ _)
        (≈-trans (travS≈ F G nF m alg alg′ h y (λ u → k (inj₁ u)))
                 (≈-sym (fmap-bind (travC F G alg y) inj₁ k)))
    travS≈ F (G ⊕f H) nF (nm-⊕ m n) alg alg′ h (inj₂ z) k =
      ≈-trans (fmap-bind (travS F H alg′ z) inj₂ _)
        (≈-trans (travS≈ F H nF n alg alg′ h z (λ v → k (inj₂ v)))
                 (≈-sym (fmap-bind (travC F H alg z) inj₂ k)))
    travS≈ F (G ⊗f H) nF (nm-⊗ m n) alg alg′ h (y , z) k =
      ≈-trans (bind-assoc (travS F G alg′ y) _ _)
        (≈-trans (>>=-cong ≈-refl (λ u → fmap-bind (travS F H alg′ z) (u ,_) _))
          (≈-trans (>>=-cong ≈-refl (λ u → travS≈ F H nF n alg alg′ h z (λ v → k (toFS m u , v))))
            (≈-trans (travS≈ F G nF m alg alg′ h y (λ u → travC F H alg z >>=∞ λ v → k (u , v)))
              (≈-sym (≈-trans (bind-assoc (travC F G alg y) _ _)
                              (>>=-cong ≈-refl (λ u → fmap-bind (travC F H alg z) (u ,_) k)))))))
