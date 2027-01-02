-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.InjAfter — plan 0.159 arm 4 (rev): ★ THE PLACEMENT ONE-TO-ONE AFTER A RUN THAT REPLACES THE
-- TOP. A run took the top `x` to `w`, every other value held as it was; the new placement θ′ moves only `w`'s ids (the
-- rest's are none of them: each id is held once), is one-to-one on them, and puts each at a block of the old top's or
-- at or past the allocator's old counter (`nx`, past every held cell: `Sim.FreshBlock.Fresh`). Then θ′ is one-to-one on
-- the end's holds: an id of `w` at the old top's block would be the top's id held twice (`InvH.i-le1`), one at a fresh
-- block no held id's. (An owned walk relinks the top's cells, a lent one allocates: `Sim.Step.WalkSiteL`.)
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-trans; m≤n+m; +-mono-≤; <-irrefl; <-≤-trans)
import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Sim.InjAfter (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Values fmt bw using (Id; MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; Heap)
open import Once.LinCore.Image.Configurations fmt bw using (Stk; _∷ˢ_; Slots; _∥_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (OwnR; InvH; module InvH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)

private
  sw : ∀ a b c d → (a + (b + c)) + d ≡ b + ((a + (0 + c)) + d)
  sw = solve-∀

  split : ∀ b r → 1 ≤ b + r → 1 ≤ b ⊎ 1 ≤ r
  split zero    r p = inj₂ p
  split (suc b) r p = inj₁ (s≤s z≤n)

  sep′ : ∀ {c x} → c + x ≤ 1 → 1 ≤ x → c ≡ 0
  sep′ {zero}  _ _ = refl
  sep′ {suc c} (s≤s le) p = ⊥-elim (lt0 (≤-trans p (≤-trans (m≤n+m _ c) le)))
    where
      lt0 : 1 ≤ 0 → ⊥
      lt0 ()

-- ★ the end's holds one-to-one at the new placement, at any end heap that is the answer's holds and the rest's, each held at most once (a run whose end the
-- image gives as a trace played, `Sim.Land.ListCopyRebuild.End`)
inj-after′ : ∀ {Es S U′ T} (es : Slots Es) {A B} (x : MV A) (w : MV B) (os : Stk S) (r : Ret U′ T)
               {n h} {h″ : Id → ℕ} {θ θ′ : Id → ℕ} {nx : ℕ}
           → InvH (es ∥ (x ∷ˢ os)) r n h → Inj θ h → (∀ i → 1 ≤ h i → 1 ≤ θ i → θ i < nx)
           → (∀ k → h″ k ≡ cnt w k + ((own es k + (0 + held os k)) + OwnR r k)) → (∀ k → h″ k ≤ 1)
           → (∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i)
           → (∀ i j → 1 ≤ cnt w i → 1 ≤ cnt w j → 1 ≤ θ′ i → θ′ i ≡ θ′ j → i ≡ j)
           → (∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → (Σ Id λ k → 1 ≤ cnt x k × θ′ i ≡ θ k) ⊎ nx ≤ θ′ i)
           → Inj θ′ h″
inj-after′ es x w os r {h = h} {h″} {θ} {θ′} {nx} inv inj fresh hw le1″ keepW injW place i j hi hj pos e =
  go (part i hi) (part j hj)
  where
    -- the rest: every hold but the top's
    R : Id → ℕ
    R k = (own es k + (0 + held os k)) + OwnR r k
    hx : ∀ k → h k ≡ cnt x k + R k
    hx k = trans (InvH.i-exact inv k) (sw (own es k) (cnt x k) (held os k) (OwnR r k))
    part : ∀ k → 1 ≤ h″ k → 1 ≤ cnt w k ⊎ 1 ≤ R k
    part k p = split (cnt w k) (R k) (subst (1 ≤_) (hw k) p)
    -- a rest's id is none of `w`'s (each held once), so kept
    ag : ∀ k → 1 ≤ R k → θ′ k ≡ θ k
    ag k p = keepW k (sep′ (subst (_≤ 1) (hw k) (le1″ k)) p)
    -- a held rest's id was held before
    was : ∀ k → 1 ≤ R k → 1 ≤ h k
    was k p = subst (1 ≤_) (sym (hx k)) (≤-trans p (m≤n+m (R k) (cnt x k)))
    topH : ∀ k → 1 ≤ cnt x k → 1 ≤ h k
    topH k p = subst (1 ≤_) (sym (hx k)) (≤-trans p (Data.Nat.Properties.m≤m+n (cnt x k) (R k)))
    -- an id of the top's and of the rest's is held twice
    twice : ∀ k → 1 ≤ cnt x k → 1 ≤ R k → ⊥
    twice k p q = <-irrefl refl (≤-trans (subst (2 ≤_) (sym (hx k)) (+-mono-≤ p q)) (InvH.i-le1 inv k))
    -- ★ an id of `w`'s and one of the rest's at one block: none
    cross : ∀ a b → 1 ≤ cnt w a → 1 ≤ R b → 1 ≤ θ′ a → θ′ a ≡ θ′ b → ⊥
    cross a b pa rb pos′ e′ = side (place a pa pos′)
      where
        θb : θ′ b ≡ θ b
        θb = ag b rb
        side : (Σ Id λ k → 1 ≤ cnt x k × θ′ a ≡ θ k) ⊎ nx ≤ θ′ a → ⊥
        side (inj₁ (k , xk , ek)) =
          twice k xk (subst (λ z → 1 ≤ R z) (sym kb) rb)
          where
            kb : k ≡ b
            kb = inj k b (topH k xk) (was b rb) (subst (1 ≤_) ek pos′) (trans (sym ek) (trans e′ θb))
        side (inj₂ le) =
          <-irrefl refl (<-≤-trans (fresh b (was b rb) (subst (1 ≤_) (trans e′ θb) pos′)) (subst (nx ≤_) (trans e′ θb) le))
    go : 1 ≤ cnt w i ⊎ 1 ≤ R i → 1 ≤ cnt w j ⊎ 1 ≤ R j → i ≡ j
    go (inj₁ wi) (inj₁ wj) = injW i j wi wj pos e
    go (inj₂ ri) (inj₂ rj) = inj i j (was i ri) (was j rj) (subst (1 ≤_) (ag i ri) pos)
                               (trans (sym (ag i ri)) (trans e (ag j rj)))
    go (inj₁ wi) (inj₂ rj) = ⊥-elim (cross i j wi rj pos e)
    go (inj₂ ri) (inj₁ wj) = ⊥-elim (cross j i wj ri (subst (1 ≤_) e pos) (sym e))

-- ★★ the end's holds one-to-one at the new placement (an end the image's invariant holds at)
inj-after : ∀ {Es S U′ T} (es : Slots Es) {A B} (x : MV A) (w : MV B) (os : Stk S) (r : Ret U′ T)
              {n n″ h h″} {θ θ′ : Id → ℕ} {nx : ℕ}
          → InvH (es ∥ (x ∷ˢ os)) r n h → Inj θ h → (∀ i → 1 ≤ h i → 1 ≤ θ i → θ i < nx)
          → InvH (es ∥ (w ∷ˢ os)) r n″ h″
          → (∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i)
          → (∀ i j → 1 ≤ cnt w i → 1 ≤ cnt w j → 1 ≤ θ′ i → θ′ i ≡ θ′ j → i ≡ j)
          → (∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → (Σ Id λ k → 1 ≤ cnt x k × θ′ i ≡ θ k) ⊎ nx ≤ θ′ i)
          → Inj θ′ h″
inj-after es x w os r inv inj fresh inv″ =
  inj-after′ es x w os r inv inj fresh (λ k → trans (InvH.i-exact inv″ k) (sw (own es k) (cnt w k) (held os k) (OwnR r k))) (InvH.i-le1 inv″)
