-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.TableFree (was `TableFree`, T4b) — plan 0.146 B1.4b (D442), D512: ★ A TABLE-FREE TERM
-- MEANS THE SAME AT EVERY TABLE.
--
-- `obsT F S` is built from formers that never consult the table (`TF`: no
-- `lapp`, `bapp`, `lcata`, `llam`, …; `bev` runs the lent closure's body at the
-- closure's own table). So its meaning at one table is its meaning at any other
-- (`tf-den`), and `obsT` at one context, retyped (`rt`), is `obsT` at another
-- (`rt-obsT`). D512: a ν is observed at the EMPTY table, in the run (`Events.Semantics.cl-nout`)
-- as in the image (`kobs ε`); `obs-den` is what the run's soundness needs of it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂; subst)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false)
open import Data.Product.Base using (_,_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Image.TableFree
  (fmt : TargetNum) (ans : FFIAnswers)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; >>=-cong)

------------------------------------------------------------------------
-- 1. A TABLE-FREE TERM, and its form at another context.
------------------------------------------------------------------------

data TF {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  tf-id    : ∀ {A E} → TF (lid {A = A} {E = E})
  tf-∘     : ∀ {A B C E} {f : Tm Γ E B C} {g : Tm Γ E A B} → TF f → TF g → TF (f ∘l g)
  tf-⊗     : ∀ {A B C D E} {f : Tm Γ E A B} {g : Tm Γ E C D} → TF f → TF g → TF (f ⊗l g)
  tf-case  : ∀ {A B C E} {f : Tm Γ E A C} {g : Tm Γ E B C} → TF f → TF g → TF (lcase f g)
  tf-inl   : ∀ {A B E} → TF (linl {A = A} {B = B} {E = E})
  tf-inr   : ∀ {A B E} → TF (linr {A = A} {B = B} {E = E})
  tf-lul   : ∀ {A E} → TF (lul {A = A} {E = E})
  tf-lul⁻  : ∀ {A E} → TF (lul⁻ {A = A} {E = E})
  tf-drop  : ∀ {A E} → TF (drop {A = A} {E = E})
  tf-lend  : ∀ {E X A B} {b : Tm Γ (E ⊗t X) A B} → TF b → TF (lend b)
  tf-bsnd  : ∀ {E₁ E₂ A B} {f : Tm Γ E₂ A B} → TF f → TF (bsnd {E₁ = E₁} f)
  tf-bcopy : ∀ {E} → TF (bcopy {E = E})
  tf-bev   : ∀ {g A B} → TF (bev {g = g} {A = A} {B = B})
  tf-unf   : ∀ {F S E} → TF (lunf {F = F} {S = S} {E = E})
  -- (D496: the owned observation's routing)
  tf-dist  : ∀ {X A B E} → TF (ldist {X = X} {A = A} {B = B} {E = E})
  tf-α     : ∀ {A B C E} → TF (lassoc {A = A} {B = B} {C = C} {E = E})
  tf-α⁻    : ∀ {A B C E} → TF (lassoc⁻ {A = A} {B = B} {C = C} {E = E})
  tf-swap  : ∀ {A B E} → TF (lswap {A = A} {B = B} {E = E})

rt : ∀ {Γ Δ E A B} {t : Tm Γ E A B} → TF t → Tm Δ E A B
rt tf-id         = lid
rt (tf-∘ f g)    = rt f ∘l rt g
rt (tf-⊗ f g)    = rt f ⊗l rt g
rt (tf-case f g) = lcase (rt f) (rt g)
rt tf-inl        = linl
rt tf-inr        = linr
rt tf-lul        = lul
rt tf-lul⁻       = lul⁻
rt tf-drop       = drop
rt (tf-lend b)   = lend (rt b)
rt (tf-bsnd f)   = bsnd (rt f)
rt tf-bcopy      = bcopy
rt tf-bev        = bev
rt tf-unf        = lunf
rt tf-dist       = ldist
rt tf-α          = lassoc
rt tf-α⁻         = lassoc⁻
rt tf-swap       = lswap

------------------------------------------------------------------------
-- 3. ★ `obsT` IS TABLE-FREE, and retyped it is `obsT` at the other context.
------------------------------------------------------------------------

strL-tf : ∀ {Γ} F G S → TF (strL {Γ} F G S)
strL-tf F Idf      S = tf-∘ (tf-⊗ (tf-bsnd tf-bcopy) tf-id) tf-lul⁻
strL-tf F Kone     S = tf-id
strL-tf F Kzero    S = tf-id
strL-tf F (Kb b)   S = tf-id
strL-tf F (Kμ G)   S = tf-id
strL-tf F (G ⊕f H) S = tf-case (tf-∘ tf-inl (strL-tf F G S)) (tf-∘ tf-inr (strL-tf F H S))
strL-tf F (G ⊗f H) S = tf-⊗ (strL-tf F G S) (strL-tf F H S)

mapNu-tf : ∀ {Γ} F G S → TF (mapNu {Γ} F G S)
mapNu-tf F Idf      S = tf-unf
mapNu-tf F Kone     S = tf-id
mapNu-tf F Kzero    S = tf-id
mapNu-tf F (Kb b)   S = tf-id
mapNu-tf F (Kμ G)   S = tf-id
mapNu-tf F (G ⊕f H) S = tf-case (tf-∘ tf-inl (mapNu-tf F G S)) (tf-∘ tf-inr (mapNu-tf F H S))
mapNu-tf F (G ⊗f H) S = tf-⊗ (mapNu-tf F G S) (mapNu-tf F H S)

-- ★ D496: the owned form
strO-tf : ∀ {Γ} F G S → TF (strO {Γ} F G S)
strP-tf : ∀ {Γ} F G H S b → TF (strP {Γ} F G H S b)
strO-tf F Idf      S = tf-id
strO-tf F Kone     S = tf-∘ tf-lul (tf-⊗ tf-drop tf-id)
strO-tf F Kzero    S = tf-∘ tf-lul (tf-⊗ tf-drop tf-id)
strO-tf F (Kb b)   S = tf-∘ tf-lul (tf-⊗ tf-drop tf-id)
strO-tf F (Kμ G)   S = tf-∘ tf-lul (tf-⊗ tf-drop tf-id)
strO-tf F (G ⊕f H) S = tf-∘ (tf-case (tf-∘ tf-inl (strO-tf F G S)) (tf-∘ tf-inr (strO-tf F H S))) tf-dist
strO-tf F (G ⊗f H) S = strP-tf F G H S (hasId H)
strP-tf F G H S true  =
  tf-∘ (tf-⊗ tf-id (strO-tf F H S)) (tf-∘ tf-α (tf-∘ (tf-⊗ tf-swap tf-id) (tf-∘ tf-α⁻ (tf-lend (tf-⊗ (strL-tf F G S) tf-id)))))
strP-tf F G H S false =
  tf-∘ (tf-⊗ (strO-tf F G S) tf-id) (tf-∘ tf-α⁻ (tf-lend (tf-⊗ tf-id (strL-tf F H S))))

obsT-tf : ∀ {Γ} F S → TF (obsT {Γ} F S)
obsT-tf F S = tf-∘ (mapNu-tf F F S) (tf-∘ (strO-tf F F S) (tf-lend (tf-bsnd tf-bev)))

rt-strL : ∀ {Γ Δ} F G S → rt {Γ} {Δ} (strL-tf {Γ} F G S) ≡ strL {Δ} F G S
rt-strL F Idf      S = refl
rt-strL F Kone     S = refl
rt-strL F Kzero    S = refl
rt-strL F (Kb b)   S = refl
rt-strL F (Kμ G)   S = refl
rt-strL F (G ⊕f H) S = cong₂ (λ x y → lcase (linl ∘l x) (linr ∘l y)) (rt-strL F G S) (rt-strL F H S)
rt-strL F (G ⊗f H) S = cong₂ _⊗l_ (rt-strL F G S) (rt-strL F H S)

rt-mapNu : ∀ {Γ Δ} F G S → rt {Γ} {Δ} (mapNu-tf {Γ} F G S) ≡ mapNu {Δ} F G S
rt-mapNu F Idf      S = refl
rt-mapNu F Kone     S = refl
rt-mapNu F Kzero    S = refl
rt-mapNu F (Kb b)   S = refl
rt-mapNu F (Kμ G)   S = refl
rt-mapNu F (G ⊕f H) S = cong₂ (λ x y → lcase (linl ∘l x) (linr ∘l y)) (rt-mapNu F G S) (rt-mapNu F H S)
rt-mapNu F (G ⊗f H) S = cong₂ _⊗l_ (rt-mapNu F G S) (rt-mapNu F H S)

rt-strO : ∀ {Γ Δ} F G S → rt {Γ} {Δ} (strO-tf {Γ} F G S) ≡ strO {Δ} F G S
rt-strP : ∀ {Γ Δ} F G H S b → rt {Γ} {Δ} (strP-tf {Γ} F G H S b) ≡ strP {Δ} F G H S b
rt-strO F Idf      S = refl
rt-strO F Kone     S = refl
rt-strO F Kzero    S = refl
rt-strO F (Kb b)   S = refl
rt-strO F (Kμ G)   S = refl
rt-strO F (G ⊕f H) S = cong₂ (λ x y → lcase (linl ∘l x) (linr ∘l y) ∘l ldist) (rt-strO F G S) (rt-strO F H S)
rt-strO F (G ⊗f H) S = rt-strP F G H S (hasId H)
rt-strP F G H S true  =
  cong₂ (λ o l → (lid ⊗l o) ∘l lassoc ∘l (lswap ⊗l lid) ∘l lassoc⁻ ∘l lend (l ⊗l lid)) (rt-strO F H S) (rt-strL F G S)
rt-strP F G H S false =
  cong₂ (λ o l → (o ⊗l lid) ∘l lassoc⁻ ∘l lend (lid ⊗l l)) (rt-strO F G S) (rt-strL F H S)

rt-obsT : ∀ {Γ Δ} F S → rt {Γ} {Δ} (obsT-tf {Γ} F S) ≡ obsT {Δ} F S
rt-obsT F S = cong₂ (λ m s → m ∘l s ∘l lend (bsnd bev)) (rt-mapNu F F S) (rt-strO F F S)


------------------------------------------------------------------------
-- 4. ★ ITS MEANING AT ONE TABLE IS ITS MEANING AT ANOTHER.
------------------------------------------------------------------------

tf-den : ∀ {Γ Δ} (ρ : Env Γ) (ρ′ : Env Δ) {E A B} {t : Tm Γ E A B} (w : TF t) (e : ⟦ E ⟧) (x : ⟦ A ⟧)
       → Sem.Lᶜ ρ t e x ≈ Sem.Lᶜ ρ′ (rt w) e x
tf-den ρ ρ′ tf-id e x = ≈-refl
tf-den ρ ρ′ (tf-∘ wf wg) e x = >>=-cong (tf-den ρ ρ′ wg e x) (λ y → tf-den ρ ρ′ wf e y)
tf-den ρ ρ′ (tf-⊗ wf wg) e (a , b) = >>=-cong (tf-den ρ ρ′ wf e a) (λ a′ → >>=-cong (tf-den ρ ρ′ wg e b) (λ _ → ≈-refl))
tf-den ρ ρ′ (tf-case wf wg) e (inj₁ a) = tf-den ρ ρ′ wf e a
tf-den ρ ρ′ (tf-case wf wg) e (inj₂ b) = tf-den ρ ρ′ wg e b
tf-den ρ ρ′ tf-inl e x = ≈-refl
tf-den ρ ρ′ tf-inr e x = ≈-refl
tf-den ρ ρ′ tf-lul e (tt , a) = ≈-refl
tf-den ρ ρ′ tf-lul⁻ e x = ≈-refl
tf-den ρ ρ′ tf-drop e x = ≈-refl
tf-den ρ ρ′ (tf-lend wb) e (x , a) = >>=-cong (tf-den ρ ρ′ wb (e , x) a) (λ _ → ≈-refl)
tf-den ρ ρ′ (tf-bsnd wf) (e₁ , e₂) a = tf-den ρ ρ′ wf e₂ a
tf-den ρ ρ′ tf-bcopy e x = ≈-refl
tf-den ρ ρ′ tf-bev e x = ≈-refl
tf-den ρ ρ′ tf-unf e x = ≈-refl
tf-den ρ ρ′ tf-dist e (x , inj₁ a) = ≈-refl
tf-den ρ ρ′ tf-dist e (x , inj₂ b) = ≈-refl
tf-den ρ ρ′ tf-α e ((a , b) , c) = ≈-refl
tf-den ρ ρ′ tf-α⁻ e (a , (b , c)) = ≈-refl
tf-den ρ ρ′ tf-swap e (a , b) = ≈-refl

-- ★ D512: observing at one table is observing at any other
obs-den : ∀ {Γ Δ} (ρ : Env Γ) (ρ′ : Env Δ) F S (x : ⟦ Coalg F S ⊗t S ⟧)
        → Sem.Lᶜ ρ (obsT {Γ} F S) tt x ≈ Sem.Lᶜ ρ′ (obsT {Δ} F S) tt x
obs-den {Γ} {Δ} ρ ρ′ F S x = subst (λ u → Sem.Lᶜ ρ (obsT {Γ} F S) tt x ≈ Sem.Lᶜ ρ′ u tt x) (rt-obsT {Γ} {Δ} F S) (tf-den ρ ρ′ (obsT-tf F S) tt x)
