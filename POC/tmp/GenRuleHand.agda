-- SPIKE CONTROL (SPIKE-GENERIC-SYNTAX S9c): the fragment's judgment written
-- BY HAND, over the same syntax as `tmp/GenRuleFrag`, with constructors of
-- exactly the smart constructors' types. A use site checked against both
-- measures what the rules-as-data judgment costs AT THE USE SITE.

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind
open import tmp.GenRuleFrag using ( FΣ; FS; ty; tm; RTy; RTm; U; Nat; El; Π; lam; app; nzero; nsuc; natrec;
                                    Ctx; ∅; _▹_; _∋_∷_; here; there; consS; sub; module F )

module tmp.GenRuleHand (_≅_ : ∀ {s Γ} → Tm FΣ s Γ → Tm FΣ s Γ → Set) where

single : ∀ {Γ} → RTm Γ → Var (Γ ∙) → RTm Γ
single u = consS F.var u

nrs : ∀ {Γ} → Var (Γ ∙) → RTm ((Γ ∙) ∙)
nrs = consS (λ x → F.var (vs (vs x))) (nsuc (F.var (vs vz)))

infix 4 _⊢_∷_ _⊢ty_
data _⊢_∷_ : ∀ {Γ} → Ctx Γ → RTm Γ → RTy Γ → Set
data _⊢ty_ : ∀ {Γ} → Ctx Γ → RTy Γ → Set

data _⊢ty_ where
  ty-U   : ∀ {Γ} {G : Ctx Γ} → G ⊢ty U
  ty-Nat : ∀ {Γ} {G : Ctx Γ} → G ⊢ty Nat
  ty-El  : ∀ {Γ} {G : Ctx Γ} {c} → G ⊢ c ∷ U → G ⊢ty El c
  ty-Π   : ∀ {Γ} {G : Ctx Γ} {A B} → G ⊢ty A → (G ▹ A) ⊢ty B → G ⊢ty Π A B

data _⊢_∷_ where
  ⊢var    : ∀ {Γ} {G : Ctx Γ} {x A} → G ∋ x ∷ A → G ⊢ F.var x ∷ A
  ⊢lam    : ∀ {Γ} {G : Ctx Γ} {A B t} → G ⊢ty A → (G ▹ A) ⊢ t ∷ B → G ⊢ lam t ∷ Π A B
  ⊢app    : ∀ {Γ} {G : Ctx Γ} {A B t u} → G ⊢ t ∷ Π A B → G ⊢ u ∷ A → G ⊢ app t u ∷ sub (single u) B
  ⊢nzero  : ∀ {Γ} {G : Ctx Γ} → G ⊢ nzero ∷ Nat
  ⊢nsuc   : ∀ {Γ} {G : Ctx Γ} {n} → G ⊢ n ∷ Nat → G ⊢ nsuc n ∷ Nat
  ⊢natrec : ∀ {Γ} {G : Ctx Γ} {M z s n}
          → (G ▹ Nat) ⊢ty M
          → G ⊢ z ∷ sub (single nzero) M
          → ((G ▹ Nat) ▹ M) ⊢ s ∷ sub nrs M
          → G ⊢ n ∷ Nat
          → G ⊢ natrec z s n ∷ sub (single n) M
  ⊢conv   : ∀ {Γ} {G : Ctx Γ} {t A B} → G ⊢ t ∷ A → A ≅ B → G ⊢ t ∷ B

-- the rules as PATTERNS (same names as `tmp/GenRuleFrag.Typing`'s)
pattern ⊢varᵖ x    = ⊢var x
pattern ⊢convᵖ d e = ⊢conv d e
pattern ⊢nsucᵖ d   = ⊢nsuc d
pattern ⊢lamᵖ a d  = ⊢lam a d
pattern ⊢appᵖ d e  = ⊢app d e
