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

open import Data.Product.Base using (_,_; proj₁; proj₂)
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
  fn : ∀ {E X Y} {c : Tm Γ E X Y} → Kc c → ⟦ E ⟧ → ⟦ X ⟧ → ⟦ Y ⟧
  fn (kc-c {g = g} b₀ γ) e z = λ a → Lg ρ g b₀ γ tt (z , a)
  fn (kc-l {g = g} t γ) e z  = λ a → Lg ρ g t γ z a

  -- building it is returning that function
  kc-bind : ∀ {E X Y Z} {c : Tm Γ E X Y} (k : Kc c) e z (K : ⟦ Y ⟧ → T∞ Z)
          → (Lᶜ ρ c e z >>=∞ K) ≈ K (fn k e z)
  kc-bind (kc-c b₀ γ) e z K = ret-bind
  kc-bind (kc-l t γ) e z K  = ret-bind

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

  -- the monad's laws, as the proofs below use them
  private
    fmap-bind : ∀ {X Y Z : Set} (h : X → Y) (m : T∞ X) (k : Y → T∞ Z) → (fmap∞ h m >>=∞ k) ≈ (m >>=∞ λ x → k (h x))
    fmap-bind h m k = ≈-trans (bind-assoc m (λ x → return∞ (h x)) k) (>>=-cong ≈-refl (λ x → ret-bind))

    bind-fmap : ∀ {X Y Z : Set} (m : T∞ X) (k : X → T∞ Y) (h : Y → Z) → (m >>=∞ λ x → fmap∞ h (k x)) ≈ fmap∞ h (m >>=∞ k)
    bind-fmap m k h = ≈-sym (bind-assoc m k (λ y → return∞ (h y)))

    fmap-ret : ∀ {X Y : Set} (h : X → Y) (x : X) → return∞ (h x) ≈ fmap∞ h (return∞ x)
    fmap-ret h x = ≈-sym ret-bind

  -- a value with its leaf's value mapped
  putF : ∀ {T Y} (X : LTy) (π : Pos T Y) → (⟦ X ⟧ → ⟦ Y ⟧) → ⟦ put π X ⟧ → ⟦ T ⟧
  putF X here h v         = h v
  putF X (pl π) h (a , b) = putF X π h a , b
  putF X (pr π) h (a , b) = a , putF X π h b

  private
    -- a composite whose tail runs mapped, its head commuting with the map
    ∘-nat : ∀ {E S U V} {X₁ X₂ : Set} (f : Tm Γ E U V) (g : Tm Γ E S U) e x (M : T∞ X₁) (N : X₁ → T∞ X₂)
            (K : X₁ → ⟦ U ⟧) (K′ : X₂ → ⟦ V ⟧)
          → Lᶜ ρ g e x ≈ fmap∞ K M → (∀ u → Lᶜ ρ f e (K u) ≈ fmap∞ K′ (N u)) → Lᶜ ρ (f ∘l g) e x ≈ fmap∞ K′ (M >>=∞ N)
    ∘-nat f g e x M N K K′ hg hf =
      ≈-trans (>>=-cong hg (λ _ → ≈-refl)) (≈-trans (fmap-bind K M (Lᶜ ρ f e)) (≈-trans (>>=-cong ≈-refl hf) (bind-fmap M N K′)))

    -- a pair whose left half runs mapped
    ⊗l-nat : ∀ {E A B C D} {X₁ : Set} (f : Tm Γ E A B) (g : Tm Γ E C D) e a b (M : T∞ X₁) (K : X₁ → ⟦ B ⟧)
           → Lᶜ ρ f e a ≈ fmap∞ K M
           → Lᶜ ρ (f ⊗l g) e (a , b) ≈ fmap∞ (λ w → K (proj₁ w) , proj₂ w) (M >>=∞ λ a′ → fmap∞ (a′ ,_) (Lᶜ ρ g e b))
    ⊗l-nat f g e a b M K hf =
      ≈-trans (>>=-cong hf (λ _ → ≈-refl))
        (≈-trans (fmap-bind K M (λ a′ → fmap∞ (a′ ,_) (Lᶜ ρ g e b)))
          (≈-trans (>>=-cong ≈-refl (λ x → ≈-sym (fmap-bind (x ,_) (Lᶜ ρ g e b) (λ w → return∞ (K (proj₁ w) , proj₂ w)))))
            (bind-fmap M (λ a′ → fmap∞ (a′ ,_) (Lᶜ ρ g e b)) (λ w → K (proj₁ w) , proj₂ w))))

    -- a pair whose right half runs mapped
    ⊗r-nat : ∀ {E A B C D} {X₂ : Set} (f : Tm Γ E A B) (g : Tm Γ E C D) e a b (M : T∞ X₂) (K : X₂ → ⟦ D ⟧)
           → Lᶜ ρ g e b ≈ fmap∞ K M
           → Lᶜ ρ (f ⊗l g) e (a , b) ≈ fmap∞ (λ w → proj₁ w , K (proj₂ w)) (Lᶜ ρ f e a >>=∞ λ a′ → fmap∞ (a′ ,_) M)
    ⊗r-nat f g e a b M K hg =
      ≈-trans (>>=-cong ≈-refl (λ a′ → ≈-trans (>>=-cong hg (λ _ → ≈-refl))
                                   (≈-trans (fmap-bind K M (λ y → return∞ (a′ , y)))
                                     (≈-sym (fmap-bind (a′ ,_) M (λ w → return∞ (proj₁ w , K (proj₂ w))))))))
        (bind-fmap (Lᶜ ρ f e a) (λ a′ → fmap∞ (a′ ,_) M) (λ w → proj₁ w , K (proj₂ w)))

  -- ★ a structural map moves its leaf, whatever is at it (naturality)
  pl-sound : ∀ {E T U Y X} {w : Tm Γ E T U} {π : Pos U Y} {π₀ : Pos T Y} (p : Pl w π π₀) (h : ⟦ X ⟧ → ⟦ Y ⟧) e v
           → Lᶜ ρ w e (putF X π₀ h v) ≈ fmap∞ (putF X π h) (Lᶜ ρ (plTm p X) e v)
  pl-sound {X = X} {π = π} pl-id h e v = fmap-ret (putF X π h) v
  pl-sound {X = X} (pl-∘ {f = f} {g} {π} {π₁} {π₀} p p′) h e v =
    ∘-nat f g e (putF X π₀ h v) (Lᶜ ρ (plTm p′ X) e v) (Lᶜ ρ (plTm p X) e) (putF X π₁ h) (putF X π h) (pl-sound p′ h e v) (λ u → pl-sound p h e u)
  pl-sound {X = X} (pl-⊗l {f = f} {π = π} {π₀} p g) h e (a , b) =
    ⊗l-nat f g e (putF X π₀ h a) b (Lᶜ ρ (plTm p X) e a) (putF X π h) (pl-sound p h e a)
  pl-sound {X = X} (pl-⊗r {g = g} {π = π} {π₀} f p) h e (a , b) =
    ⊗r-nat f g e a (putF X π₀ h b) (Lᶜ ρ (plTm p X) e b) (putF X π h) (pl-sound p h e b)
  pl-sound pl-a₁ h e v  = fmap-ret _ _
  pl-sound pl-a₂ h e v  = fmap-ret _ _
  pl-sound pl-a₃ h e v  = fmap-ret _ _
  pl-sound pl-a⁻₁ h e v = fmap-ret _ _
  pl-sound pl-a⁻₂ h e v = fmap-ret _ _
  pl-sound pl-a⁻₃ h e v = fmap-ret _ _
  pl-sound pl-sl h e v  = fmap-ret _ _
  pl-sound pl-sr h e v  = fmap-ret _ _
  pl-sound pl-ρ h e v   = fmap-ret _ _
  pl-sound pl-ρ⁻ h e v  = fmap-ret _ _
  pl-sound pl-λ h e v   = fmap-ret _ _
  pl-sound pl-λ⁻ h e v  = fmap-ret _ _
  pl-sound (pl-b p) h e v = pl-sound p h tt v

  -- the function the found closure means, at its environment
  fnD : ∀ {E S T Y} {q : Tm Γ E S T} {π : Pos T Y} (d : Fd q π) → ⟦ E ⟧ → ⟦ fdX d ⟧ → ⟦ Y ⟧
  fnD (fd-k k) e   = fn k e
  fnD (fd-f d g) e = fnD d e
  fnD (fd-g p d) e = fnD d e
  fnD (fd-l d g) e = fnD d e
  fnD (fd-r f d) e = fnD d e
  fnD (fd-b d) e   = fnD d tt

  private
    en-after : ∀ {E S₀ S S′} (p : Tm Γ E S₀ S) (r : En {Γ} {E} S S′) e x
             → Lᶜ ρ (enTm (enAfter p r)) e x ≈ (Lᶜ ρ p e x >>=∞ Lᶜ ρ (enTm r) e)
    en-after p en-id e x     = ≈-sym bind-return
    en-after p (en-tm t) e x = ≈-refl

    en-b : ∀ {E S X} (r : En {Γ} {One} S X) (e : ⟦ E ⟧) x → Lᶜ ρ (enTm (enB {E = E} r)) e x ≈ Lᶜ ρ (enTm r) tt x
    en-b en-id e x     = ≈-refl
    en-b (en-tm t) e x = ≈-refl

  -- ★ the operand is what is left of it, with the closure built at its leaf
  fd-sound : ∀ {E S T Y} {q : Tm Γ E S T} {π : Pos T Y} (d : Fd q π) e x
           → Lᶜ ρ q e x ≈ fmap∞ (putF (fdX d) π (fnD d e)) (Lᶜ ρ (enTm (fdRest d)) e x)
  fd-sound (fd-k k) e x = ≈-trans (≈-sym bind-return) (≈-trans (kc-bind k e x return∞) (fmap-ret (fn k e) x))
  fd-sound (fd-f {f = f} {π = π} d g) e x =
    ≈-trans (>>=-cong ≈-refl (λ u → fd-sound d e u))
      (≈-trans (bind-fmap (Lᶜ ρ g e x) (Lᶜ ρ (enTm (fdRest d)) e) (putF (fdX d) π (fnD d e)))
        (>>=-cong (≈-sym (en-after g (fdRest d) e x)) (λ _ → ≈-refl)))
  fd-sound (fd-g {f = f} {g} {π} {π₀} p d) e x =
    ∘-nat f g e x (Lᶜ ρ (enTm (fdRest d)) e x) (Lᶜ ρ (plTm p (fdX d)) e) (putF (fdX d) π₀ (fnD d e)) (putF (fdX d) π (fnD d e))
      (fd-sound d e x) (λ u → pl-sound p (fnD d e) e u)
  fd-sound (fd-l {f = f} {π = π} d g) e (a , b) = ⊗l-nat f g e a b (Lᶜ ρ (enTm (fdRest d)) e a) (putF (fdX d) π (fnD d e)) (fd-sound d e a)
  fd-sound (fd-r {g = g} {π = π} f d) e (a , b) = ⊗r-nat f g e a b (Lᶜ ρ (enTm (fdRest d)) e b) (putF (fdX d) π (fnD d e)) (fd-sound d e b)
  fd-sound (fd-b d) e x = ≈-trans (fd-sound d tt x) (>>=-cong (≈-sym (en-b (fdRest d) e x)) (λ _ → ≈-refl))

  -- the found closure's call is its body
  fd-call : ∀ {E S T g A B} {q : Tm Γ E S T} {π : Pos T (Fn many g A B)} (d : Fd q π) e z a
          → Lᶜ ρ (levω {g = g} {A = A} {B = B} {E = E}) e (fnD d e z , a) ≈ Lᶜ ρ (fdBody d) e (z , a)
  fd-call (fd-k k) e z a   = kc-call k e z a
  fd-call (fd-f d g) e z a = fd-call d e z a
  fd-call (fd-g p d) e z a = fd-call d e z a
  fd-call (fd-l d g) e z a = fd-call d e z a
  fd-call (fd-r f d) e z a = fd-call d e z a
  fd-call (fd-b d) e z a   = fd-call d tt z a

  private
    lv-ev : ∀ {E E′ g A B} (lv : Lv E′ E) (e : ⟦ E ⟧) w
          → Lᶜ ρ (atLv lv (levω {g = g} {A} {B} {E′})) e w ≈ Lᶜ ρ (levω {g = g} {A} {B} {E}) e w
    lv-ev lv-id e w  = ≈-refl
    lv-ev lv-one e w = ≈-refl

    lv-∘ : ∀ {E E′ S U B C} (lv : Lv E′ E) (f : Tm Γ E′ U C) (w : Tm Γ E′ B U) (q : Tm Γ E S B) e x
         → Lᶜ ρ (atLv lv (f ∘l w) ∘l q) e x ≈ Lᶜ ρ (atLv lv f ∘l (atLv lv w ∘l q)) e x
    lv-∘ lv-id f w q e x  = ≈-sym (bind-assoc (Lᶜ ρ q e x) (Lᶜ ρ w e) (Lᶜ ρ f e))
    lv-∘ lv-one f w q e x = ≈-sym (bind-assoc (Lᶜ ρ q e x) (Lᶜ ρ w tt) (Lᶜ ρ f tt))

  -- ★ the rule's law: the owned call of a closure built just now is its body on what is left of the operand
  ev-sound : ∀ {E E′ S B C} {lv : Lv E′ E} {f : Tm Γ E′ B C} {q : Tm Γ E S B} (v : Ev lv f q) e x
           → Lᶜ ρ (atLv lv f ∘l q) e x ≈ Lᶜ ρ (betaE v) e x
  ev-sound {E} {lv = lv} (ev-0 {g = g} {A} {B} d) e x =
    ≈-trans (>>=-cong (fd-sound d e x) (λ w → lv-ev lv e w))
      (≈-trans (fmap-bind (putF (fdX d) (pl {B = A} (here {Fn many g A B})) (fnD d e)) (Lᶜ ρ (enTm (fdRest d)) e x)
                          (Lᶜ ρ (levω {g = g} {A} {B} {E}) e))
        (>>=-cong ≈-refl (λ u → fd-call d e (proj₁ u) (proj₂ u))))
  ev-sound {lv = lv} (ev-∘ {f = f} {w} {q} v) e x = ≈-trans (lv-∘ lv f w q e x) (ev-sound v e x)
  ev-sound (ev-b {lv = lv-id} v) e x  = ev-sound v e x
  ev-sound (ev-b {lv = lv-one} v) e x = ev-sound v e x
