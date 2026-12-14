-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.KnownClosureLaws — plan 0.159 T4d G5 (D799): ★ THE β LAW OF
-- `CoreOpt.KnownClosure`, at the core's meaning. An owned call of a closure built just now means
-- its body on the environment and the argument: the closure's meaning is its body's at its grade
-- (`Lg`, D428), the call's is that function applied (`up g`), and the two agree by the grade's
-- coherence (`CoreOpt.Laws.lg-coh`): `kc-call`, per kind of closure. The rest is the monad's laws,
-- once for both kinds: the closure's `return∞` bound away (`ret-bind`), the binds re-associated
-- (`bind-assoc`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.KnownClosureLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; Lg)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; ret-bind; bind-assoc; bind-return)
open import Once.LinCore.CoreOpt.Laws fmt ans using (lg-coh)
open import Once.LinCore.CoreOpt.KnownClosure fmt

module _ {Γ : Cx} (ρ : Env Γ) where

  -- the function a closure built just now means, at its environment
  fn : ∀ {E X g A B} {c : Tm Γ E X (Fn many g A B)} → Kc c → ⟦ E ⟧ → ⟦ X ⟧ → ⟦ Fn many g A B ⟧
  fn {g = g} (kc-c b₀ γ) e z = λ a → Lg ρ g b₀ γ tt (z , a)
  fn {g = g} (kc-l t γ) e z  = λ a → Lg ρ g t γ z a
  fn (kc-b k) e z            = fn k tt z

  -- building it is returning that function
  kc-bind : ∀ {E X g A B Y} {c : Tm Γ E X (Fn many g A B)} (k : Kc c) e z (K : ⟦ Fn many g A B ⟧ → T∞ Y)
          → (Lᶜ ρ c e z >>=∞ K) ≈ K (fn k e z)
  kc-bind (kc-c b₀ γ) e z K = ret-bind
  kc-bind (kc-l t γ) e z K  = ret-bind
  kc-bind (kc-b k) e z K    = kc-bind k tt z K

  -- a value lent to a run, then dropped, leaves the run
  dropL : ∀ {E X B} e (z : ⟦ X ⟧) (M : T∞ ⟦ B ⟧)
        → ((fmap∞ (z ,_) M >>=∞ Lᶜ ρ (drop {A = X} {E = E} ⊗l lid {A = B}) e) >>=∞ Lᶜ ρ (lul {A = B} {E = E}) e) ≈ M
  dropL {E} {X} {B} e z M =
    ≈-trans (bind-assoc (fmap∞ (z ,_) M) (Lᶜ ρ (drop {A = X} {E = E} ⊗l lid {A = B}) e) (Lᶜ ρ (lul {A = B} {E = E}) e))
      (≈-trans (bind-assoc M (λ b → return∞ (z , b)) (λ w → Lᶜ ρ (drop {A = X} {E = E} ⊗l lid {A = B}) e w >>=∞ Lᶜ ρ (lul {A = B} {E = E}) e))
        (≈-trans (>>=-cong ≈-refl (λ b → ≈-trans ret-bind (≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) (≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) ret-bind))))
          bind-return))

  -- ★ the call of a closure built just now is its body as a term
  kc-call : ∀ {E X g A B} {c : Tm Γ E X (Fn many g A B)} (k : Kc c) e z a
          → Lᶜ ρ (levω {g = g} {A = A} {B = B} {E = E}) e (fn k e z , a) ≈ Lᶜ ρ (bodyTm k) e (z , a)
  kc-call {g = g} (kc-c b₀ γ) e z a = lg-coh ρ g b₀ γ tt (z , a)
  kc-call {E} {X} {g} {A} {B} (kc-l t γ) e z a = ≈-trans (lg-coh ρ g t γ z a) (≈-sym (dropL {E} {X} {B} e z (Lᶜ ρ t z a)))
  kc-call (kc-b k) e z a = kc-call k tt z a

  private
    -- the call, after the argument's run
    at : ∀ {E X g A B} {c : Tm Γ E X (Fn many g A B)} (k : Kc c) e z (R : T∞ ⟦ A ⟧)
       → (fmap∞ (fn k e z ,_) R >>=∞ Lᶜ ρ (levω {g = g} {A = A} {B = B} {E = E}) e) ≈ (fmap∞ (z ,_) R >>=∞ Lᶜ ρ (bodyTm k) e)
    at {E} {X} {g} {A} {B} k e z R =
      ≈-trans (bind-assoc R (λ a → return∞ (fn k e z , a)) (Lᶜ ρ (levω {g = g} {A = A} {B = B} {E = E}) e))
        (≈-trans (>>=-cong ≈-refl (λ a → ≈-trans ret-bind (kc-call k e z a)))
          (≈-sym (≈-trans (bind-assoc R (λ a → return∞ (z , a)) (Lᶜ ρ (bodyTm k) e)) (>>=-cong ≈-refl (λ a → ret-bind)))))

  private
    -- the closure built over `p`'s value, called on `r`'s
    base : ∀ {E S₀ S₂ X g A B} {c : Tm Γ E X (Fn many g A B)} (k : Kc c) (p : Tm Γ E S₀ X) (r : Tm Γ E S₂ A) e x₁ x₂
         → (((Lᶜ ρ p e x₁ >>=∞ Lᶜ ρ c e) >>=∞ λ f → fmap∞ (f ,_) (Lᶜ ρ r e x₂)) >>=∞ Lᶜ ρ (levω {g = g} {A = A} {B = B} {E = E}) e)
           ≈ Lᶜ ρ (bodyTm k ∘l (p ⊗l r)) e (x₁ , x₂)
    base {E} {g = g} {A} {B} {c = c} k p r e x₁ x₂ =
      ≈-trans (>>=-cong (≈-trans (bind-assoc (Lᶜ ρ p e x₁) (Lᶜ ρ c e) (λ f → fmap∞ (f ,_) (Lᶜ ρ r e x₂)))
                                 (>>=-cong ≈-refl (λ z → kc-bind k e z (λ f → fmap∞ (f ,_) (Lᶜ ρ r e x₂)))))
                        (λ _ → ≈-refl))
        (≈-trans (bind-assoc (Lᶜ ρ p e x₁) (λ z → fmap∞ (fn k e z ,_) (Lᶜ ρ r e x₂)) (Lᶜ ρ (levω {g = g} {A = A} {B = B} {E = E}) e))
          (≈-trans (>>=-cong ≈-refl (λ z → at k e z (Lᶜ ρ r e x₂)))
            (≈-sym (bind-assoc (Lᶜ ρ p e x₁) (λ z → fmap∞ (z ,_) (Lᶜ ρ r e x₂)) (Lᶜ ρ (bodyTm k) e)))))

    -- one more composite of the chain is one more step of the environment
    en-after : ∀ {E S₀ S S′ Y} (en : En {Γ} {E} S₀ S) (p : Tm Γ E S S′) (f : Tm Γ E S′ Y) e x
             → (Lᶜ ρ (enTm en) e x >>=∞ Lᶜ ρ (f ∘l p) e) ≈ (Lᶜ ρ (enTm (enAfter p en)) e x >>=∞ Lᶜ ρ f e)
    en-after en-id p f e x     = ret-bind
    en-after (en-tm t) p f e x = ≈-sym (bind-assoc (Lᶜ ρ t e x) (Lᶜ ρ p e) (Lᶜ ρ f e))

    -- the chain's call, its environment built by `en`
    go : ∀ {E S₀ S S₂ g A B} {f : Tm Γ E S (Fn many g A B)} (cs : Cs f) (en : En {Γ} {E} S₀ S) (r : Tm Γ E S₂ A) e x₁ x₂
       → (((Lᶜ ρ (enTm en) e x₁ >>=∞ Lᶜ ρ f e) >>=∞ λ h → fmap∞ (h ,_) (Lᶜ ρ r e x₂)) >>=∞ Lᶜ ρ (levω {g = g} {A = A} {B = B} {E = E}) e)
         ≈ Lᶜ ρ (bodyAt cs en r) e (x₁ , x₂)
    go (cs-0 k) en r e x₁ x₂ = base k (enTm en) r e x₁ x₂
    go (cs-∘ {f = f} cs p) en r e x₁ x₂ =
      ≈-trans (>>=-cong (>>=-cong (en-after en p f e x₁) (λ _ → ≈-refl)) (λ _ → ≈-refl)) (go cs (enAfter p en) r e x₁ x₂)

  -- ★ the rule's law: the owned call of a closure built just now is its body on what it was built from
  beta-sound : ∀ {E S g A B} {q : Tm Γ E S (Fn many g A B ⊗t A)} (b : Bq q) e x → Lᶜ ρ (levω ∘l q) e x ≈ Lᶜ ρ (betaTm b) e x
  beta-sound {E} {S} {g} {A} {B} (bq-c {f = f} cs r) e (x₁ , x₂) =
    ≈-trans (≈-sym (>>=-cong (>>=-cong (ret-bind {x = x₁} {k = Lᶜ ρ f e}) (λ _ → ≈-refl)) (λ _ → ≈-refl))) (go cs en-id r e x₁ x₂)
  beta-sound {E} {S} {g} {A} {B} (bq-s {q = q} b s) e x =
    ≈-trans (bind-assoc (Lᶜ ρ s e x) (Lᶜ ρ q e) (Lᶜ ρ (levω {g = g} {A = A} {B = B} {E = E}) e)) (>>=-cong ≈-refl (λ y → beta-sound b e y))

  -- the rule at an owned call, whatever the operand
  evK-sound : ∀ {E S g A B} (q : Tm Γ E S (Fn many g A B ⊗t A)) (m : Maybe (Bq q)) e x → Lᶜ ρ (levω ∘l q) e x ≈ Lᶜ ρ (evK q m) e x
  evK-sound q (just b) = beta-sound b
  evK-sound q nothing  = λ e x → ≈-refl
