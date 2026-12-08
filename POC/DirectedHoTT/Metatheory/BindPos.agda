-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --safe #-}
-- A recursive field's POSITION in a former's fields, on Spec field tuples:
-- read it, replace it, and a step at it is a congruence `Step`.  The
-- binder-arity split of `⟦_⟧` is confined to the four tuple primitives.
module DirectedHoTT.Metatheory.BindPos where
open import DirectedHoTT.Prelude using ( _≡_; refl; Σ; _,_; _×_; _⊎_; inj₁; inj₂; ⊥ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope
import DirectedHoTT.Spec.Bind as G
open G using ( _⋯_; ⟨⟩; _,ᶠ_ )
import DirectedHoTT.Spec.BindRed as BR

module _ {Σᴮ : G.BSig} where
  open G.BSig Σᴮ using ( Sort )
  open G.Syn Σᴮ using ( Tm; ⟦_⟧ )

  -- the position of a recursive field of sort `s` under `b` binders
  data FldIx : List (G.Field Sort) → Sort → ℕ → Set where
    fhere  : ∀ {s b fs} → FldIx (G.fld s b ∷ fs) s b
    fthere : ∀ {f fs s b} → FldIx fs s b → FldIx (f ∷ fs) s b

  -- the four tuple primitives (the only place the arity split shows)
  hdF : ∀ {s b fs Γ} → ⟦ G.fld s b ∷ fs ⟧ Γ → Tm s (Γ ⋯ b)
  hdF {b = zero}                (a ,ᶠ _) = a
  hdF {b = suc zero}            (a ,ᶠ _) = a
  hdF {b = suc (suc zero)}      (a ,ᶠ _) = a
  hdF {b = suc (suc (suc _))}   (a ,ᶠ _) = a

  setHd : ∀ {s b fs Γ} → ⟦ G.fld s b ∷ fs ⟧ Γ → Tm s (Γ ⋯ b) → ⟦ G.fld s b ∷ fs ⟧ Γ
  setHd {b = zero}              (_ ,ᶠ xs) y = y ,ᶠ xs
  setHd {b = suc zero}          (_ ,ᶠ xs) y = y ,ᶠ xs
  setHd {b = suc (suc zero)}    (_ ,ᶠ xs) y = y ,ᶠ xs
  setHd {b = suc (suc (suc _))} (_ ,ᶠ xs) y = y ,ᶠ xs

  tlF : ∀ {f fs Γ} → ⟦ f ∷ fs ⟧ Γ → ⟦ fs ⟧ Γ
  tlF {G.fld _ zero}              (_ ,ᶠ xs) = xs
  tlF {G.fld _ (suc zero)}        (_ ,ᶠ xs) = xs
  tlF {G.fld _ (suc (suc zero))}  (_ ,ᶠ xs) = xs
  tlF {G.fld _ (suc (suc (suc _)))} (_ ,ᶠ xs) = xs
  tlF {G.fnat}                    (_ ,ᶠ xs) = xs

  setTl : ∀ {f fs Γ} → ⟦ f ∷ fs ⟧ Γ → ⟦ fs ⟧ Γ → ⟦ f ∷ fs ⟧ Γ
  setTl {G.fld _ zero}              (x ,ᶠ _) ys = x ,ᶠ ys
  setTl {G.fld _ (suc zero)}        (x ,ᶠ _) ys = x ,ᶠ ys
  setTl {G.fld _ (suc (suc zero))}  (x ,ᶠ _) ys = x ,ᶠ ys
  setTl {G.fld _ (suc (suc (suc _)))} (x ,ᶠ _) ys = x ,ᶠ ys
  setTl {G.fnat}                    (x ,ᶠ _) ys = x ,ᶠ ys

  -- two tuples' heads agree
  hdEq : ∀ f {fs Γ} → ⟦ f ∷ fs ⟧ Γ → ⟦ f ∷ fs ⟧ Γ → Set
  hdEq (G.fld _ zero)                (x ,ᶠ _) (y ,ᶠ _) = x ≡ y
  hdEq (G.fld _ (suc zero))          (x ,ᶠ _) (y ,ᶠ _) = x ≡ y
  hdEq (G.fld _ (suc (suc zero)))    (x ,ᶠ _) (y ,ᶠ _) = x ≡ y
  hdEq (G.fld _ (suc (suc (suc _)))) (x ,ᶠ _) (y ,ᶠ _) = x ≡ y
  hdEq G.fnat                        (x ,ᶠ _) (y ,ᶠ _) = x ≡ y

  -- the field at a position, and the tuple with it replaced
  getF : ∀ {fs s b Γ} → FldIx fs s b → ⟦ fs ⟧ Γ → Tm s (Γ ⋯ b)
  getF fhere      xs = hdF xs
  getF (fthere i) xs = getF i (tlF xs)

  setF : ∀ {fs s b Γ} → FldIx fs s b → ⟦ fs ⟧ Γ → Tm s (Γ ⋯ b) → ⟦ fs ⟧ Γ
  setF fhere      xs y = setHd xs y
  setF (fthere i) xs y = setTl xs (setF i (tlF xs) y)

  ----------------------------------------------------------------------
  -- ★ a relation at one position: the rest of the tuple unchanged.  Over
  --   ANY relation, so a recursion through `Step` (an encoder) can carry
  --   its own result at the position
  ----------------------------------------------------------------------

  record At (R : ∀ {s Γ} → Tm s Γ → Tm s Γ → Set) (fs : List (G.Field Sort)) {Γ : Cx} (xs ys : ⟦ fs ⟧ Γ) : Set where
    constructor at
    field
      {s b} : _
      pos   : FldIx fs s b
      {y}   : Tm s (Γ ⋯ b)
      red   : R (getF pos xs) y
      eq    : ys ≡ setF pos xs y

  -- one field further in, past an unchanged head
  shift : ∀ {R : ∀ {s Γ} → Tm s Γ → Tm s Γ → Set} {f fs Γ} {xs ys : ⟦ f ∷ fs ⟧ Γ} →
          hdEq f xs ys → At R fs (tlF xs) (tlF ys) → At R (f ∷ fs) xs ys
  shift {f = G.fld _ zero}                {xs = _ ,ᶠ _} {_ ,ᶠ _} refl (at i r refl) = at (fthere i) r refl
  shift {f = G.fld _ (suc zero)}          {xs = _ ,ᶠ _} {_ ,ᶠ _} refl (at i r refl) = at (fthere i) r refl
  shift {f = G.fld _ (suc (suc zero))}    {xs = _ ,ᶠ _} {_ ,ᶠ _} refl (at i r refl) = at (fthere i) r refl
  shift {f = G.fld _ (suc (suc (suc _)))} {xs = _ ,ᶠ _} {_ ,ᶠ _} refl (at i r refl) = at (fthere i) r refl
  shift {f = G.fnat}                      {xs = _ ,ᶠ _} {_ ,ᶠ _} refl (at i r refl) = at (fthere i) r refl

  ----------------------------------------------------------------------
  -- ★ a congruence step IS a step at one position
  ----------------------------------------------------------------------

  module _ (_▷_ : ∀ {s Γ} → Tm s Γ → Tm s Γ → Set) where
    open BR.Red Σᴮ _▷_ using ( _⟶_; Step )

    -- a step at a position is a congruence step
    stepAt : ∀ {fs s b Γ} (i : FldIx fs s b) {xs : ⟦ fs ⟧ Γ} {y : Tm s (Γ ⋯ b)} → getF i xs ⟶ y → Step fs xs (setF i xs y)
    stepAt {G.fld _ zero ∷ _}              fhere {_ ,ᶠ _} r = inj₁ (r , refl)
    stepAt {G.fld _ (suc zero) ∷ _}        fhere {_ ,ᶠ _} r = inj₁ (r , refl)
    stepAt {G.fld _ (suc (suc zero)) ∷ _}  fhere {_ ,ᶠ _} r = inj₁ (r , refl)
    stepAt {G.fld _ (suc (suc (suc _))) ∷ _} fhere {_ ,ᶠ _} r = inj₁ (r , refl)
    stepAt {G.fld _ zero ∷ _}              (fthere i) {_ ,ᶠ _} r = inj₂ (refl , stepAt i r)
    stepAt {G.fld _ (suc zero) ∷ _}        (fthere i) {_ ,ᶠ _} r = inj₂ (refl , stepAt i r)
    stepAt {G.fld _ (suc (suc zero)) ∷ _}  (fthere i) {_ ,ᶠ _} r = inj₂ (refl , stepAt i r)
    stepAt {G.fld _ (suc (suc (suc _))) ∷ _} (fthere i) {_ ,ᶠ _} r = inj₂ (refl , stepAt i r)
    stepAt {G.fnat ∷ _}                    (fthere i) {_ ,ᶠ _} r = refl , stepAt i r

    -- …and every congruence step is one
    stepPos : ∀ fs {Γ} {xs ys : ⟦ fs ⟧ Γ} → Step fs xs ys → At _⟶_ fs xs ys
    stepPos (G.fld _ zero ∷ fs)              {xs = _ ,ᶠ _} (inj₁ (r , refl)) = at fhere r refl
    stepPos (G.fld _ (suc zero) ∷ fs)        {xs = _ ,ᶠ _} (inj₁ (r , refl)) = at fhere r refl
    stepPos (G.fld _ (suc (suc zero)) ∷ fs)  {xs = _ ,ᶠ _} (inj₁ (r , refl)) = at fhere r refl
    stepPos (G.fld _ (suc (suc (suc _))) ∷ fs) {xs = _ ,ᶠ _} (inj₁ (r , refl)) = at fhere r refl
    stepPos (G.fld _ zero ∷ fs)              {xs = _ ,ᶠ _} {_ ,ᶠ _} (inj₂ (refl , st)) = shift refl (stepPos fs st)
    stepPos (G.fld _ (suc zero) ∷ fs)        {xs = _ ,ᶠ _} {_ ,ᶠ _} (inj₂ (refl , st)) = shift refl (stepPos fs st)
    stepPos (G.fld _ (suc (suc zero)) ∷ fs)  {xs = _ ,ᶠ _} {_ ,ᶠ _} (inj₂ (refl , st)) = shift refl (stepPos fs st)
    stepPos (G.fld _ (suc (suc (suc k))) ∷ fs) {xs = _ ,ᶠ _} {_ ,ᶠ _} (inj₂ (refl , st)) = shift refl (stepPos fs st)
    stepPos (G.fnat ∷ fs) {xs = _ ,ᶠ _} {_ ,ᶠ _} (refl , st) = shift refl (stepPos fs st)
