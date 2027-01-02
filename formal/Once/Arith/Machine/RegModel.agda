-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Machine.RegModel — (plan 0.165, prototype) a machine's registers as a model, a function from
-- register to word, and a block of code as a map of models: from any state its registers read as `f`, the
-- block runs to one whose registers read as `g`, keeping what `Same` keeps. A write is `upd`; a block's
-- answer and the registers it keeps are then facts about `upd` chains alone (`eqR` on the registers a
-- sequence names), not about states. An arch's fixed sequences (x86's divide: its dividend registers,
-- saved and restored) are proved over it.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans)

module Once.Arith.Machine.RegModel
  {Reg S Ins : Set}
  (eqR : Reg → Reg → Bool)
  (eqR-true : ∀ {a b} → eqR a b ≡ true → a ≡ b)
  (get : S → Reg → ℕ)
  (Same : S → S → Set)
  (same-trans : ∀ {s₁ s₂ s₃} → Same s₁ s₂ → Same s₂ s₃ → Same s₁ s₃)
  (Steps : S → List Ins → S → Set)
  (steps-++ : ∀ {s₁ s₂ s₃ is js} → Steps s₁ is s₂ → Steps s₂ js s₃ → Steps s₁ (is ++ js) s₃)
  where

Model : Set
Model = Reg → ℕ

-- the model after a write of `v` to `a`
upd : Model → Reg → ℕ → Model
upd f a v r = if eqR r a then v else f r

-- the state's registers read as the model
Rel : S → Model → Set
Rel s f = ∀ r → get s r ≡ f r

-- ★ a block: from a state `f` describes to one `g` describes
Blk : List Ins → Model → Model → Set
Blk is f g = ∀ s → Rel s f → Σ S (λ s′ → Steps s is s′ × Rel s′ g × Same s s′)

blk-++ : ∀ {is js f g h} → Blk is f g → Blk js g h → Blk (is ++ js) f h
blk-++ b₁ b₂ s R =
  let r₁ = b₁ s R
      r₂ = b₂ (proj₁ r₁) (proj₁ (proj₂ (proj₂ r₁)))
  in proj₁ r₂ , steps-++ (proj₁ (proj₂ r₁)) (proj₁ (proj₂ r₂)) , proj₁ (proj₂ (proj₂ r₂))
   , same-trans (proj₂ (proj₂ (proj₂ r₁))) (proj₂ (proj₂ (proj₂ r₂)))

-- a block's models are pointwise: an equal model describes the same states
blk-≗ : ∀ {is f g g′} → (∀ r → g r ≡ g′ r) → Blk is f g → Blk is f g′
blk-≗ e b s R =
  let x = b s R
  in proj₁ x , proj₁ (proj₂ x) , (λ r → trans (proj₁ (proj₂ (proj₂ x)) r) (e r)) , proj₂ (proj₂ (proj₂ x))

-- a write's model, from the machine's read-after-write in the same `if` form
rel-upd : ∀ {s s′ f} a v → Rel s f → (∀ r → get s′ r ≡ (if eqR r a then v else get s r)) → Rel s′ (upd f a v)
rel-upd {s} {s′} {f} a v R w r = trans (w r) (cong (λ q → if eqR r a then v else q) (R r))

-- reading the model past a write
upd-miss : ∀ f a v r → eqR r a ≡ false → upd f a v r ≡ f r
upd-miss f a v r e = cong (λ b → if b then v else f r) e

upd-hit : ∀ f a v r → eqR r a ≡ true → upd f a v r ≡ v
upd-hit f a v r e = cong (λ b → if b then v else f r) e

-- a move of a register to itself writes nothing: `upd f d (f x)` is `f` where `d` is `x`
private
  self-at : ∀ (f : Model) d x r (b : Bool) → eqR r d ≡ b → eqR d x ≡ true → (if b then f x else f r) ≡ f r
  self-at f d x r false _  _ = refl
  self-at f d x r true  rd dx = cong f (trans (sym (eqR-true dx)) (sym (eqR-true rd)))

upd-self : ∀ (f : Model) d x → eqR d x ≡ true → ∀ r → f r ≡ upd f d (f x) r
upd-self f d x dx r = sym (self-at f d x r (eqR r d) refl dx)
