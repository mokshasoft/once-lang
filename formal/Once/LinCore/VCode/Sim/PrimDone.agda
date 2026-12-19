-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.PrimDone (was `VPrimDone`, T4b) — plan 0.159 R2b (D730, D731): ★ WHICH PRIMS'
-- CODE STEPS ARE PROVED, decided over every term constructor (a catch-all
-- cannot refute the family). `VCode.Sim.Base.Assembly.prim-code` answers these by
-- `VCode.Sim.Step.PrimDone.land-done` and owes the rest (`o-prim-code`, `¬ PrimDone g`).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Data.Empty using (⊥)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Sim.PrimDone
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Tm; One; _⊗t_; _⊕t_; Gd; lid; _∘l_; _⊗l_; ρl; ρl⁻; lul; lul⁻; lassoc; lassoc⁻; lswap; dup; drop; linl; linr; lcase; lzero; ldist; lIn; lOutμ; lcata; lclo; lapp; lend; blift; bfst; bsnd; bcaseE; bout; bcopy; bapp; llam; llamω; lev; bev; llamωᶜ; levω; lunf; lout; lconst; lop; liter)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (MuLay; muLay; lay-cell; lay-null)
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV; bswap; is-inr; is-inl)

-- ★ the prims whose code step is proved: a node built in a tagged cell (D730), a sum built (D731), a literal (D732), a node taken apart (D733), a header cell: closures and an unfold (D734)
data PrimDone {Γ} : ∀ {E A B} → Tm Γ E A B → Set where
  cell-in : ∀ {F₁ E} → muLay F₁ ≡ lay-cell → PrimDone (lIn {F = F₁} {E})
  cell-out : ∀ {F₁ E} → muLay F₁ ≡ lay-cell → PrimDone (lOutμ {F = F₁} {E})
  d-inl   : ∀ {A B E} → PrimDone (linl {A = A} {B = B} {E = E})
  d-inr   : ∀ {A B E} → PrimDone (linr {A = A} {B = B} {E = E})
  d-const : ∀ {b E} {lv : Lit b} → PrimDone (lconst {E = E} lv)
  d-lam   : ∀ {g X A B E} {b : Tm Γ One (X ⊗t A) B} {γ : Gd g b} → PrimDone (llam {E = E} b γ)
  d-lamω  : ∀ {g X A B E} {b : Tm Γ X A B} {γ : Gd g b} → PrimDone (llamω {E = E} b γ)
  d-lamωᶜ : ∀ {g X A B E} {b₀ : Tm Γ One (X ⊗t A) B} {γ : Gd g b₀} → PrimDone (llamωᶜ {E = E} b₀ γ)
  d-unf   : ∀ {F S E} → PrimDone (lunf {F = F} {S} {E})
  d-op    : ∀ {s E} → PrimDone (lop s {E})
  -- Bool's braiding: one tag flipped (`vz`)
  d-bsw   : ∀ {E} → PrimDone (bswap {Γ} {E})

private
  null≢cell : lay-null ≡ lay-cell → ⊥
  null≢cell ()

  inD : ∀ {Γ F₁ E} (l : MuLay) → muLay F₁ ≡ l → Dec (PrimDone {Γ} (lIn {F = F₁} {E}))
  inD lay-cell q = yes (cell-in q)
  inD lay-null q = no (λ { (cell-in p) → null≢cell (trans (sym q) p) })

  nsw≢sw : ∀ {Γ E} {f g : Tm Γ E One (One ⊕t One)} {i j} → nsw {f = f} {g = g} ≡ sw i j → ⊥
  nsw≢sw ()

  -- the case is done exactly when it is Bool's braiding (the view `swapV`)
  caseD : ∀ {Γ E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} (s : SwapV f g) → s ≡ swapV f g → Dec (PrimDone (lcase f g))
  caseD (sw is-inr is-inl) _ = yes d-bsw
  caseD nsw q = no (λ { d-bsw → nsw≢sw q })

  outD : ∀ {Γ F₁ E} (l : MuLay) → muLay F₁ ≡ l → Dec (PrimDone {Γ} (lOutμ {F = F₁} {E}))
  outD lay-cell q = yes (cell-out q)
  outD lay-null q = no (λ { (cell-out p) → null≢cell (trans (sym q) p) })

primDone? : ∀ {Γ E A B} (g : Tm Γ E A B) → Dec (PrimDone g)
primDone? (lIn {F = F₁}) = inD (muLay F₁) refl
primDone? lid = no λ ()
primDone? (_ ∘l _) = no λ ()
primDone? (_ ⊗l _) = no λ ()
primDone? ρl = no λ ()
primDone? ρl⁻ = no λ ()
primDone? lul = no λ ()
primDone? lul⁻ = no λ ()
primDone? lassoc = no λ ()
primDone? lassoc⁻ = no λ ()
primDone? lswap = no λ ()
primDone? dup = no λ ()
primDone? drop = no λ ()
primDone? linl = yes d-inl
primDone? linr = yes d-inr
primDone? (lcase f g) = caseD (swapV f g) refl
primDone? lzero = no λ ()
primDone? ldist = no λ ()
primDone? (lOutμ {F = F₁}) = outD (muLay F₁) refl
primDone? (lcata _ _ _) = no λ ()
primDone? (lclo _ _) = no λ ()
primDone? (lapp _) = no λ ()
primDone? (lend _) = no λ ()
primDone? (blift _) = no λ ()
primDone? (bfst _) = no λ ()
primDone? (bsnd _) = no λ ()
primDone? (bcaseE _ _) = no λ ()
primDone? (bout _) = no λ ()
primDone? bcopy = no λ ()
primDone? (bapp _) = no λ ()
primDone? (llam _ _) = yes d-lam
primDone? (llamω _ _) = yes d-lamω
primDone? lev = no λ ()
primDone? bev = no λ ()
primDone? (llamωᶜ _ _) = yes d-lamωᶜ
primDone? levω = no λ ()
primDone? lunf = yes d-unf
primDone? lout = no λ ()
primDone? (lconst _) = yes d-const
primDone? (lop _) = yes d-op
primDone? (liter _ _) = no λ ()
