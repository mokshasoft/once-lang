-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.NullKeys — plan 0.159 tree T4: THE KEYS TESTED AT THE CALL (`Lowering.nullK`), a
-- null-nil list's copy and free, as a view (proofs only, not extracted):
--
--   * `null-inv`: a null-nil layout is a `Kone ⊕f G` layer's;
--   * `NullV`, `nullV`: a key `nullK` answers true at is such a list's copy or free;
--   * `NullW`, `null-w`: its widths (the tested value one word; a copy's answer as wide as its view, a free's
--     none).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (true)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Membership.Propositional using (_∈_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Compile.NullKeys (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt
  using (LF; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_; μt; One; Zero; _⊗t_; _⊕t_; Bt; Ct; Fn; Nu)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw
  using (Key; BSig; bsig; kbody1; kbodyω; kobs; kfold; kbfold; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (nullL; muLay; lay-null; lay-cell; module Lowering)

null-inv : ∀ F → muLay F ≡ lay-null → Σ LF λ G → F ≡ Kone ⊕f G
null-inv Idf ()
null-inv Kone ()
null-inv Kzero ()
null-inv (Kb b) ()
null-inv (Kμ F) ()
null-inv (F ⊗f G) ()
null-inv (Kone ⊕f G) _ = G , refl
null-inv (Idf ⊕f G) ()
null-inv (Kzero ⊕f G) ()
null-inv (Kb b ⊕f G) ()
null-inv (Kμ F ⊕f G) ()
null-inv ((F ⊕f F′) ⊕f G) ()
null-inv ((F ⊗f F′) ⊕f G) ()

data NullV : ∀ {σ} → Key σ → Set where
  nv-copy : ∀ G → NullV (kcopy (μt (Kone ⊕f G)))
  nv-free : ∀ G → NullV (kfree (μt (Kone ⊕f G)))

-- the widths of a tested key's signature
NullW : BSig → Set
NullW (bsig nothing  A B) = wsz A ≡ 1 × wsz B ≡ 0
NullW (bsig (just E) A B) = wsz E ≡ 1 × wsz B ≡ wsz E

null-w : ∀ {σ} {κ : Key σ} → NullV κ → NullW σ
null-w (nv-copy G) = refl , refl
null-w (nv-free G) = refl , refl

private
  nl : ∀ x → nullL x ≡ true → x ≡ lay-null
  nl lay-null _ = refl
  nl lay-cell ()

  nvC : ∀ F → Σ LF (λ G → F ≡ Kone ⊕f G) → NullV (kcopy (μt F))
  nvC _ (G , refl) = nv-copy G

  nvF : ∀ F → Σ LF (λ G → F ≡ Kone ⊕f G) → NullV (kfree (μt F))
  nvF _ (G , refl) = nv-free G

module NK (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (nullK)

  nullV : ∀ {σ} (κ : Key σ) → nullK κ ≡ true → NullV κ
  nullV (kcopy (μt F)) e = nvC F (null-inv F (nl (muLay F) e))
  nullV (kfree (μt F)) e = nvF F (null-inv F (nl (muLay F) e))
  nullV (kbody1 _ _ _) ()
  nullV (kbodyω _ _ _) ()
  nullV (kobs _ _ _) ()
  nullV (kfold _ _ _) ()
  nullV (kbfold _ _ _ _) ()
  nullV (ktr1 _ _ _) ()
  nullV (ktrω _ _ _) ()
  nullV (ktro _ _ _) ()
  nullV (ktrc _ _) ()
  nullV (ktrf _ _) ()
  nullV (kcopy One) ()
  nullV (kcopy Zero) ()
  nullV (kcopy (_ ⊗t _)) ()
  nullV (kcopy (_ ⊕t _)) ()
  nullV (kcopy (Bt _)) ()
  nullV (kcopy (Ct _ _)) ()
  nullV (kcopy (Fn _ _ _ _)) ()
  nullV (kcopy (Nu _)) ()
  nullV (kfree One) ()
  nullV (kfree Zero) ()
  nullV (kfree (_ ⊗t _)) ()
  nullV (kfree (_ ⊕t _)) ()
  nullV (kfree (Bt _)) ()
  nullV (kfree (Ct _ _)) ()
  nullV (kfree (Fn _ _ _ _)) ()
  nullV (kfree (Nu _)) ()
