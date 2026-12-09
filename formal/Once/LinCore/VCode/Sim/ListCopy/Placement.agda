-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.ListCopy.Placement (was `VCopyExt`, T4b) — plan 0.159 R2b (D740): the placement grown at an
-- id and the allocator's sizes at a new block, over a small import cone
-- (the copy loop's modules need these and nothing else of `VCode.Sim.Step.NodeIn`, whose
-- cone is the image's). `InjC` is `VCode.Sim.TopOperandOwned.Inj`'s formula.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.Machine.SMCore using (size-with; size-with-aux)

module Once.LinCore.VCode.Sim.ListCopy.Placement
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Values fmt bw using (Id; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (δ; δ-≢; Heap)

-- the placement one-to-one on the held ids placed off 0 (`VCode.Sim.TopOperandOwned.Inj`)
InjC : (Id → ℕ) → Heap → Set
InjC θ h = ∀ i j → 1 ≤ h i → 1 ≤ h j → 1 ≤ θ i → θ i ≡ θ j → i ≡ j

private
  extD : (Id → ℕ) → ℕ → (i : Id) → ∀ {j} → Dec (i ≡ j) → ℕ
  extD θ x i (yes _) = x
  extD θ x i (no _)  = θ i

extC : (Id → ℕ) → Id → ℕ → Id → ℕ
extC θ j x i = extD θ x i (i ≟ᵢ j)

private
  ext-yesD : ∀ θ x j (d : Dec (j ≡ j)) → extD θ x j d ≡ x
  ext-yesD θ x j (yes _) = refl
  ext-yesD θ x j (no ne) = ⊥-elim (ne refl)

  ext-noD : ∀ θ x i {j} → ¬ i ≡ j → (d : Dec (i ≡ j)) → extD θ x i d ≡ θ i
  ext-noD θ x i ne (yes e) = ⊥-elim (ne e)
  ext-noD θ x i ne (no _)  = refl

extC-yes : ∀ θ j x → extC θ j x j ≡ x
extC-yes θ j x = ext-yesD θ x j (j ≟ᵢ j)

extC-no : ∀ θ j x i → ¬ i ≡ j → extC θ j x i ≡ θ i
extC-no θ j x i ne = ext-noD θ x i ne (i ≟ᵢ j)

private
  held : ∀ (h : Heap) j c → ¬ c ≡ j → 1 ≤ h c + δ j c → 1 ≤ h c
  held h j c ne p = subst (1 ≤_) (trans (cong (h c +_) (δ-≢ (λ q → ne (sym q)))) (Data.Nat.Properties.+-identityʳ (h c))) p

  zpos : ∀ {x} → x ≡ 0 → 1 ≤ x → ⊥
  zpos refl ()

  atj : ∀ θ j x c → c ≡ j → extC θ j x c ≡ x
  atj θ j x c q = subst (λ y → extC θ j x y ≡ x) (sym q) (extC-yes θ j x)

  below : ∀ θ (h : Heap) j x → (∀ i → 1 ≤ h i → 1 ≤ θ i → θ i < x)
        → ∀ c → ¬ c ≡ j → 1 ≤ h c + δ j c → extC θ j x c ≡ x → 1 ≤ x → ⊥
  below θ h j x fr c ne p q px =
    Data.Nat.Properties.<-irrefl (trans (sym (extC-no θ j x c ne)) q)
      (fr c (held h j c ne p) (subst (1 ≤_) (sym (trans (sym (extC-no θ j x c ne)) q)) px))

  goI : ∀ θ (h : Heap) j x → InjC θ h → (∀ i → 1 ≤ h i → 1 ≤ θ i → θ i < x)
      → ∀ a b → 1 ≤ h a + δ j a → 1 ≤ h b + δ j b → 1 ≤ extC θ j x a → extC θ j x a ≡ extC θ j x b
      → Dec (a ≡ j) → Dec (b ≡ j) → a ≡ b
  goI θ h j x inj fr a b ha hb pa e (yes p) (yes q) = trans p (sym q)
  goI θ h j x inj fr a b ha hb pa e (yes p) (no q)  =
    ⊥-elim (below θ h j x fr b q hb (trans (sym e) (atj θ j x a p)) (subst (1 ≤_) (atj θ j x a p) pa))
  goI θ h j x inj fr a b ha hb pa e (no p)  (yes q) =
    ⊥-elim (below θ h j x fr a p ha (trans e (atj θ j x b q)) (subst (1 ≤_) (trans e (atj θ j x b q)) pa))
  goI θ h j x inj fr a b ha hb pa e (no p)  (no q)  =
    inj a b (held h j a p ha) (held h j b q hb) (subst (1 ≤_) (extC-no θ j x a p) pa)
        (trans (sym (extC-no θ j x a p)) (trans e (extC-no θ j x b q)))

  go0 : ∀ θ (h : Heap) j → InjC θ h
      → ∀ a b → 1 ≤ h a + δ j a → 1 ≤ h b + δ j b → 1 ≤ extC θ j 0 a → extC θ j 0 a ≡ extC θ j 0 b
      → Dec (a ≡ j) → Dec (b ≡ j) → a ≡ b
  go0 θ h j inj a b ha hb pa e (yes p) _       = ⊥-elim (zpos (atj θ j 0 a p) pa)
  go0 θ h j inj a b ha hb pa e (no p)  (yes q) = ⊥-elim (zpos (trans e (atj θ j 0 b q)) pa)
  go0 θ h j inj a b ha hb pa e (no p)  (no q)  =
    inj a b (held h j a p ha) (held h j b q hb) (subst (1 ≤_) (extC-no θ j 0 a p) pa)
        (trans (sym (extC-no θ j 0 a p)) (trans e (extC-no θ j 0 b q)))

-- ★ the grown placement one-to-one on the held ids and `j`, when the held ids lie below `x`
extC-inj : ∀ {θ : Id → ℕ} {h : Heap} j x → InjC θ h → (∀ i → 1 ≤ h i → 1 ≤ θ i → θ i < x)
         → InjC (extC θ j x) (λ i → h i + δ j i)
extC-inj {θ} {h} j x inj fr a b ha hb pa e = goI θ h j x inj fr a b ha hb pa e (a ≟ᵢ j) (b ≟ᵢ j)

-- a placement grown at `j` with no cell (0)
extC-inj0 : ∀ {θ : Id → ℕ} {h : Heap} j → InjC θ h → InjC (extC θ j 0) (λ i → h i + δ j i)
extC-inj0 {θ} {h} j inj a b ha hb pa e = go0 θ h j inj a b ha hb pa e (a ≟ᵢ j) (b ≟ᵢ j)

private
  size-selfD : ∀ n {q₀} szs (d : Dec (q₀ ≡ q₀)) → size-with-aux n {q₀} {q₀} szs d ≡ n
  size-selfD n szs (yes _) = refl
  size-selfD n szs (no ne) = ⊥-elim (ne refl)

  size-missD : ∀ n {r q₀} szs → ¬ r ≡ q₀ → (d : Dec (r ≡ q₀)) → size-with-aux n {r} {q₀} szs d ≡ szs r
  size-missD n szs ne (yes e) = ⊥-elim (ne e)
  size-missD n szs ne (no _)  = refl

-- the allocator's sizes: the new block's, every other's kept
sizeC-self : ∀ n q₀ szs → size-with n q₀ szs q₀ ≡ n
sizeC-self n q₀ szs = size-selfD n szs (q₀ Data.Nat.≟ q₀)

sizeC-miss : ∀ n q₀ szs r → ¬ r ≡ q₀ → size-with n q₀ szs r ≡ szs r
sizeC-miss n q₀ szs r ne = size-missD n szs ne (r Data.Nat.≟ q₀)
