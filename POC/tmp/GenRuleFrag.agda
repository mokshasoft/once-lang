-- SPIKE: a fragment's typing rules as DATA (SPIKE-GENERIC-SYNTAX S9a).
--
-- `tmp/GenSynTy`'s fragment (U, Nat, El, Π; lam, app, nzero, nsuc, natrec
-- with its double binder and its motive, which is NOT a field) over the
-- real `Spec/Bind`. Each rule is a datum; the judgment is `tmp/GenRule`'s.
-- The smart constructors are typed EXACTLY as the hand-written rules, and
-- each is one line: the success criterion of S9a.

{-# OPTIONS --safe #-}
open import DirectedHoTT.Prelude using ( _≡_; refl )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind

module tmp.GenRuleFrag where

------------------------------------------------------------------------
-- The fragment's signature
------------------------------------------------------------------------

data FS : Set where
  ty tm : FS

data FC : FS → Set where
  `U `Nat `El `Π : FC ty
  `lam `app `nzero `nsuc `natrec : FC tm

ffields : ∀ {s} → FC s → List (Field FS)
ffields `U      = []
ffields `Nat    = []
ffields `El     = fld tm 0 ∷ []
ffields `Π      = fld ty 0 ∷ fld ty 1 ∷ []
ffields `lam    = fld tm 1 ∷ []
ffields `app    = fld tm 0 ∷ fld tm 0 ∷ []
ffields `nzero  = []
ffields `nsuc   = fld tm 0 ∷ []
ffields `natrec = fld tm 0 ∷ fld tm 2 ∷ fld tm 0 ∷ []

FΣ : BSig
FΣ = record { Sort = FS ; vsort = tm ; Con = FC ; fields = ffields }

fcls : FS → Maybe FS
fcls ty = nothing
fcls tm = just ty

open import tmp.GenRule FΣ ty fcls refl public
module F = Syn FΣ

RTy RTm : Cx → Set
RTy = Tm FΣ ty
RTm = Tm FΣ tm

pattern U         = F.node `U ⟨⟩
pattern Nat       = F.node `Nat ⟨⟩
pattern El c      = F.node `El (c ,ᶠ ⟨⟩)
pattern Π A B     = F.node `Π (A ,ᶠ B ,ᶠ ⟨⟩)
pattern lam t     = F.node `lam (t ,ᶠ ⟨⟩)
pattern app t u   = F.node `app (t ,ᶠ u ,ᶠ ⟨⟩)
pattern nzero     = F.node `nzero ⟨⟩
pattern nsuc n    = F.node `nsuc (n ,ᶠ ⟨⟩)
pattern natrec z s n = F.node `natrec (z ,ᶠ s ,ᶠ n ,ᶠ ⟨⟩)

------------------------------------------------------------------------
-- The rules, as data
------------------------------------------------------------------------

pattern #0 = here
pattern #1 = there here
pattern #2 = there (there here)
pattern #3 = there (there (there here))

-- Notation in which a rule reads as its inference rule. A metavariable is
-- named per rule (the node's fields first, then the rule's own); `M[ u ]`
-- substitutes its one binder; `◇ ▸ A ▸ B` is a premise's context extension.
module RuleNotation where
  ◇ : ∀ {Ψ} → Tele Ψ 0
  ◇ = []ᵗ

  infix 6 _⊢ty_ _⊢_∶_
  _⊢ty_ : ∀ {Ψ b} → Tele Ψ b → Ex Ψ ty b → Prem Ψ
  _⊢ty_ {b = b} Δ A = prem b Δ ty A tt

  _⊢_∶_ : ∀ {Ψ b} → Tele Ψ b → Ex Ψ tm b → Ex Ψ ty b → Prem Ψ
  _⊢_∶_ {b = b} Δ t A = prem b Δ tm t A

  pattern Uᵉ       = nd `U []ᶠ
  pattern Natᵉ     = nd `Nat []ᶠ
  pattern Πᵉ A B   = nd `Π (A ∷ᶠ B ∷ᶠ []ᶠ)
  pattern zeroᵉ    = nd `nzero []ᶠ
  pattern sucᵉ n   = nd `nsuc (n ∷ᶠ []ᶠ)

  -- binders of a premise's own context, innermost first
  pattern 𝑣₀ = lv vz
  pattern 𝑣₁ = lv (vs vz)

-- a judgment form with no classifier, and the schematic types of the rules
ty⁰ ty¹ : Meta
ty⁰ = mt ty 0
ty¹ = mt ty 1

module RuleDefs where
  open RuleNotation

  rules : ∀ {s} (c : FC s) → Rule c
  rules `U      = rule [] [] tt
  rules `Nat    = rule [] [] tt
  rules `El     = rule [] (◇ ⊢ c ∶ Uᵉ ∷ []) tt
    where pattern c = mvi #0
  rules `Π      = rule [] (◇ ⊢ty A ∷ ◇ ▸ A ⊢ty B ∷ []) tt
    where pattern A = mvi #0
          pattern B = mvi #1
  rules `lam    = rule (ty⁰ ∷ ty¹ ∷ [])
                    ( ◇ ⊢ty A
                    ∷ ◇ ▸ A ⊢ t ∶ B
                    ∷ [])
                    (Πᵉ A B)
    where pattern t = mvi #0
          pattern A = mvi #1
          pattern B = mvi #2
  rules `app    = rule (ty⁰ ∷ ty¹ ∷ [])
                    ( ◇ ⊢ t ∶ Πᵉ A B
                    ∷ ◇ ⊢ u ∶ A
                    ∷ [])
                    (B[ u ])
    where pattern t = mvi #0
          pattern u = mvi #1
          pattern A = mvi #2
          pattern B = mvi #3
          pattern B[_] x = mv #3 ([]ᵐ ,ᵐ x)
  rules `nzero  = rule [] [] Natᵉ
  rules `nsuc   = rule [] (◇ ⊢ n ∶ Natᵉ ∷ []) Natᵉ
    where pattern n = mvi #0
  rules `natrec = rule (ty¹ ∷ [])
                    ( ◇ ▸ Natᵉ ⊢ty M
                    ∷ ◇ ⊢ z ∶ M[ zeroᵉ ]
                    ∷ ◇ ▸ Natᵉ ▸ M ⊢ s ∶ M[ sucᵉ 𝑣₁ ]
                    ∷ ◇ ⊢ n ∶ Natᵉ
                    ∷ [])
                    (M[ n ])
    where pattern z = mvi #0
          pattern s = mvi #1
          pattern n = mvi #2
          pattern M = mvi #3
          pattern M[_] x = mv #3 ([]ᵐ ,ᵐ x)

open RuleDefs using ( rules )

------------------------------------------------------------------------
-- The judgment, and the hand-written rules as one-line smart constructors
------------------------------------------------------------------------

module Typing (_≅_ : ∀ {s Γ} → Tm FΣ s Γ → Tm FΣ s Γ → Set) where
  open Judgment _≅_ rules public hiding ( ⊢var; ⊢conv )

  infix 4 _⊢_∷_ _⊢ty_
  _⊢_∷_ : ∀ {Γ} → Ctx Γ → RTm Γ → RTy Γ → Set
  G ⊢ t ∷ A = J G tm t A
  _⊢ty_ : ∀ {Γ} → Ctx Γ → RTy Γ → Set
  G ⊢ty A = J G ty A tt

  single : ∀ {Γ} → RTm Γ → Var (Γ ∙) → RTm Γ
  single u = consS F.var u

  -- natrec's step substitution: (n, ih) ⊢ M[suc n / n]
  nrs : ∀ {Γ} → Var (Γ ∙) → RTm ((Γ ∙) ∙)
  nrs = consS (λ x → F.var (vs (vs x))) (nsuc (F.var (vs vz)))

  ty-U : ∀ {Γ} {G : Ctx Γ} → G ⊢ty U
  ty-U = ⊢node [] []ᵖ refl

  ty-Nat : ∀ {Γ} {G : Ctx Γ} → G ⊢ty Nat
  ty-Nat = ⊢node [] []ᵖ refl

  ty-El : ∀ {Γ} {G : Ctx Γ} {c} → G ⊢ c ∷ U → G ⊢ty El c
  ty-El d = ⊢node [] (d ∷ᵖ []ᵖ) refl

  ty-Π : ∀ {Γ} {G : Ctx Γ} {A B} → G ⊢ty A → (G ▹ A) ⊢ty B → G ⊢ty Π A B
  ty-Π a b = ⊢node [] (a ∷ᵖ b ∷ᵖ []ᵖ) refl

  ⊢lam : ∀ {Γ} {G : Ctx Γ} {A B t} → G ⊢ty A → (G ▹ A) ⊢ t ∷ B → G ⊢ lam t ∷ Π A B
  ⊢lam {A = A} {B} a t = ⊢node (A ∷ᵃ B ∷ᵃ []) (a ∷ᵖ t ∷ᵖ []ᵖ) refl

  ⊢app : ∀ {Γ} {G : Ctx Γ} {A B t u} → G ⊢ t ∷ Π A B → G ⊢ u ∷ A → G ⊢ app t u ∷ sub (single u) B
  ⊢app {A = A} {B} t u = ⊢node (A ∷ᵃ B ∷ᵃ []) (t ∷ᵖ u ∷ᵖ []ᵖ) refl

  ⊢nzero : ∀ {Γ} {G : Ctx Γ} → G ⊢ nzero ∷ Nat
  ⊢nzero = ⊢node [] []ᵖ refl

  ⊢nsuc : ∀ {Γ} {G : Ctx Γ} {n} → G ⊢ n ∷ Nat → G ⊢ nsuc n ∷ Nat
  ⊢nsuc n = ⊢node [] (n ∷ᵖ []ᵖ) refl

  ⊢natrec : ∀ {Γ} {G : Ctx Γ} {M z s n}
          → (G ▹ Nat) ⊢ty M
          → G ⊢ z ∷ sub (single nzero) M
          → ((G ▹ Nat) ▹ M) ⊢ s ∷ sub nrs M
          → G ⊢ n ∷ Nat
          → G ⊢ natrec z s n ∷ sub (single n) M
  ⊢natrec {M = M} m z s n = ⊢node (M ∷ᵃ []) (m ∷ᵖ z ∷ᵖ s ∷ᵖ n ∷ᵖ []ᵖ) refl

  ⊢var : ∀ {Γ} {G : Ctx Γ} {x A} → G ∋ x ∷ A → G ⊢ F.var x ∷ A
  ⊢var = J.⊢var

  ⊢conv : ∀ {Γ} {G : Ctx Γ} {t A B} → G ⊢ t ∷ A → A ≅ B → G ⊢ t ∷ B
  ⊢conv = J.⊢conv

  -- the rules as PATTERNS too (inversion at the use site, S9c)
  pattern ⊢varᵖ x    = J.⊢var x
  pattern ⊢convᵖ d e = J.⊢conv d e
  pattern ⊢nsucᵖ d   = ⊢node [] (d ∷ᵖ []ᵖ) refl
  pattern ⊢lamᵖ a d  = ⊢node (_ ∷ᵃ _ ∷ᵃ []) (a ∷ᵖ d ∷ᵖ []ᵖ) refl
  pattern ⊢appᵖ d e  = ⊢node (_ ∷ᵃ _ ∷ᵃ []) (d ∷ᵖ e ∷ᵖ []ᵖ) refl
