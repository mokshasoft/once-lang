-- SPIKE: the typing rules as DATA (SPIKE-GENERIC-SYNTAX S9a).
--
-- Over `Spec/Bind`'s generic syntax, a rule for a former is a FIRST-ORDER
-- datum (so the Knot can quote it): schematic metavariables (a sort and
-- the binders they are under), premises (a context extension, a subject,
-- a classifier) and a conclusion classifier, all as EXPRESSIONS over the
-- metavariables. The former's fields are its first metavariables.
--
-- ONE judgment interprets every rule: `⊢var`, `⊢conv`, and `⊢node`, which
-- types `node c xs` by `c`'s rule. Each sort is either classified by a
-- sort (terms by types) or not (types are just well-formed).
--
-- The interpretation is chosen so that a concrete rule reduces to the
-- hand-written premise types EXACTLY: a metavariable in its own scope is
-- the assigned term itself (no identity substitution), and an applied
-- metavariable is substituted by `consS`, so `B[u]` is `sub (consS var u) B`.

{-# OPTIONS --safe #-}
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind

module tmp.GenRule
  (Σ    : BSig)
  (tyS  : Sort Σ)                          -- the sort of types (contexts, classifiers)
  (cls  : Sort Σ → Maybe (Sort Σ))         -- what classifies a sort, if anything
  (vcls : cls (vsort Σ) ≡ just tyS)        -- variables are classified by types
  where

open Trav Σ public using ( T; ren; sub )

------------------------------------------------------------------------
-- Scopes
------------------------------------------------------------------------

-- `k` local binders then `b` more: by recursion on `b`, so that
-- `Γ ⋯ (k ⊕ b)` IS `(Γ ⋯ k) ⋯ b` for every concrete `b`
_⊕_ : ℕ → ℕ → ℕ
k ⊕ zero  = k
k ⊕ suc b = suc (k ⊕ b)

-- an expression's field is under at most TWO binders (the kernel's most:
-- natrec's step). Computed: `⊤` (filled in by η) or empty. Deeper fields
-- would need `Γ ⋯ (k ⊕ b) ≡ (Γ ⋯ k) ⋯ b` at an abstract `b`, a transport.
data ⊥ : Set where

Small : ℕ → Set
Small zero                = ⊤
Small (suc zero)          = ⊤
Small (suc (suc zero))    = ⊤
Small (suc (suc (suc b))) = ⊥

-- a local variable, and the outer ones under `k` locals
lift : ∀ {Γ} k → Var (ε ⋯ k) → Var (Γ ⋯ k)
lift zero    ()
lift (suc k) vz     = vz
lift (suc k) (vs x) = vs (lift k x)

wkN : ∀ {Γ} k → Var Γ → Var (Γ ⋯ k)
wkN zero    x = x
wkN (suc k) x = vs (wkN k x)

-- extending a substitution by one term (single substitution is `consS var`)
consS : ∀ {Δ Θ} → (Var Δ → T Θ) → T Θ → Var (Δ ∙) → T Θ
consS σ u vz     = u
consS σ u (vs x) = σ x

------------------------------------------------------------------------
-- Metavariables and their assignments
------------------------------------------------------------------------

data Meta : Set where
  mt : Sort Σ → ℕ → Meta        -- a term of a sort under `b` binders
  mn : Meta                     -- a natural

infixr 5 _++_
_++_ : List Meta → List Meta → List Meta
[]       ++ Ψ′ = Ψ′
(m ∷ Ψ)  ++ Ψ′ = m ∷ (Ψ ++ Ψ′)

data _∋ᴹ_ : List Meta → Meta → Set where
  here  : ∀ {m Ψ}   → (m ∷ Ψ) ∋ᴹ m
  there : ∀ {m m′ Ψ} → Ψ ∋ᴹ m → (m′ ∷ Ψ) ∋ᴹ m

-- a former's fields, as its first metavariables
fms : List (Field (Sort Σ)) → List Meta
fms []            = []
fms (fld s b ∷ fs) = mt s b ∷ fms fs
fms (fnat ∷ fs)    = mn ∷ fms fs

infixr 5 _∷ᵃ_ _∷ₙ_
data Asg (Γ : Cx) : List Meta → Set where
  []   : Asg Γ []
  _∷ᵃ_ : ∀ {s b Ψ} → Tm Σ s (Γ ⋯ b) → Asg Γ Ψ → Asg Γ (mt s b ∷ Ψ)
  _∷ₙ_ : ∀ {Ψ} → ℕ → Asg Γ Ψ → Asg Γ (mn ∷ Ψ)

look : ∀ {Γ Ψ s b} → Ψ ∋ᴹ mt s b → Asg Γ Ψ → Tm Σ s (Γ ⋯ b)
look here      (t ∷ᵃ θ) = t
look (there m) (t ∷ᵃ θ) = look m θ
look (there m) (n ∷ₙ θ) = look m θ

infixr 22 _++ᵃ_
_++ᵃ_ : ∀ {Γ Ψ Ψ′} → Asg Γ Ψ → Asg Γ Ψ′ → Asg Γ (Ψ ++ Ψ′)
[]       ++ᵃ θ′ = θ′
(t ∷ᵃ θ) ++ᵃ θ′ = t ∷ᵃ (θ ++ᵃ θ′)
(n ∷ₙ θ) ++ᵃ θ′ = n ∷ₙ (θ ++ᵃ θ′)

-- a node's fields ARE an assignment to its field metavariables
asgF : ∀ fs {Γ} → ⟦_⟧ Σ fs Γ → Asg Γ (fms fs)
asgF []                                ⟨⟩        = []
asgF (fld s zero ∷ fs)                 (x ,ᶠ xs) = x ∷ᵃ asgF fs xs
asgF (fld s (suc zero) ∷ fs)           (x ,ᶠ xs) = x ∷ᵃ asgF fs xs
asgF (fld s (suc (suc zero)) ∷ fs)     (x ,ᶠ xs) = x ∷ᵃ asgF fs xs
asgF (fld s (suc (suc (suc k))) ∷ fs)  (x ,ᶠ xs) = x ∷ᵃ asgF fs xs
asgF (fnat ∷ fs)                       (n ,ᶠ xs) = n ∷ₙ asgF fs xs

------------------------------------------------------------------------
-- Expressions over metavariables, at `k` local binders
------------------------------------------------------------------------

data Ex    (Ψ : List Meta) : Sort Σ → ℕ → Set
data ExF   (Ψ : List Meta) (k : ℕ) : List (Field (Sort Σ)) → Set
data MArgs (Ψ : List Meta) (k : ℕ) : ℕ → Set

data Ex Ψ where
  lv  : ∀ {k} → Var (ε ⋯ k) → Ex Ψ (vsort Σ) k                    -- a local variable
  mvi : ∀ {s k} → Ψ ∋ᴹ mt s k → Ex Ψ s k                           -- a metavariable in its own scope
  mv  : ∀ {s k j} → Ψ ∋ᴹ mt s j → MArgs Ψ k j → Ex Ψ s k          -- … with its binders substituted
  nd  : ∀ {s k} (c : Con Σ s) → ExF Ψ k (fields Σ c) → Ex Ψ s k   -- a former

infixr 5 _∷ᶠ_ _∷ⁿᶠ_
data ExF Ψ k where
  []ᶠ   : ExF Ψ k []
  _∷ᶠ_  : ∀ {s b fs} {sm : Small b} → Ex Ψ s (k ⊕ b) → ExF Ψ k fs → ExF Ψ k (fld s b ∷ fs)
  _∷ⁿᶠ_ : ∀ {fs} → ℕ → ExF Ψ k fs → ExF Ψ k (fnat ∷ fs)

infixl 5 _,ᵐ_
data MArgs Ψ k where
  []ᵐ  : MArgs Ψ k zero
  _,ᵐ_ : ∀ {j} → MArgs Ψ k j → Ex Ψ (vsort Σ) k → MArgs Ψ k (suc j)   -- the last binds `vz`

⟪_⟫  : ∀ {Ψ s k Γ} → Ex Ψ s k → Asg Γ Ψ → Tm Σ s (Γ ⋯ k)
⟪_⟫ᶠ : ∀ {Ψ k fs Γ} → ExF Ψ k fs → Asg Γ Ψ → ⟦_⟧ Σ fs (Γ ⋯ k)
msub : ∀ {Ψ k j Γ} → MArgs Ψ k j → Asg Γ Ψ → Var (Γ ⋯ j) → T (Γ ⋯ k)

⟪ lv {k = k} x ⟫ θ = var (lift k x)
⟪ mvi m ⟫      θ = look m θ
⟪ mv m as ⟫    θ = sub (msub as θ) (look m θ)
⟪ nd c es ⟫    θ = node c (⟪ es ⟫ᶠ θ)

⟪ []ᶠ ⟫ᶠ θ = ⟨⟩
⟪ _∷ᶠ_ {b = zero} e es ⟫ᶠ                θ = ⟪ e ⟫ θ ,ᶠ ⟪ es ⟫ᶠ θ
⟪ _∷ᶠ_ {b = suc zero} e es ⟫ᶠ            θ = ⟪ e ⟫ θ ,ᶠ ⟪ es ⟫ᶠ θ
⟪ _∷ᶠ_ {b = suc (suc zero)} e es ⟫ᶠ      θ = ⟪ e ⟫ θ ,ᶠ ⟪ es ⟫ᶠ θ
⟪ _∷ᶠ_ {b = suc (suc (suc b))} {sm = ()} e es ⟫ᶠ θ
⟪ n ∷ⁿᶠ es ⟫ᶠ θ = n ,ᶠ ⟪ es ⟫ᶠ θ

msub {k = k} []ᵐ θ = λ x → var (wkN k x)
msub (as ,ᵐ a)   θ = consS (msub as θ) (⟪ a ⟫ θ)

------------------------------------------------------------------------
-- Classifiers, contexts, rules
------------------------------------------------------------------------

ClM : Maybe (Sort Σ) → Cx → Set
ClM nothing  Γ = ⊤
ClM (just s) Γ = Tm Σ s Γ

ClE : Maybe (Sort Σ) → List Meta → ℕ → Set
ClE nothing  Ψ k = ⊤
ClE (just s) Ψ k = Ex Ψ s k

⟪_⟫ᶜ : ∀ {Ψ k Γ} (m : Maybe (Sort Σ)) → ClE m Ψ k → Asg Γ Ψ → ClM m (Γ ⋯ k)
⟪ nothing ⟫ᶜ e θ = tt
⟪ just s  ⟫ᶜ e θ = ⟪ e ⟫ θ

clOf : ∀ {s s′ Γ} → cls s ≡ just s′ → Tm Σ s′ Γ → ClM (cls s) Γ
clOf {Γ = Γ} e A = subst (λ m → ClM m Γ) (sym e) A

infixl 5 _▹_
data Ctx : Cx → Set where
  ∅   : Ctx ε
  _▹_ : ∀ {Γ} → Ctx Γ → Tm Σ tyS Γ → Ctx (Γ ∙)

infix 4 _∋_∷_
data _∋_∷_ : ∀ {Γ} → Ctx Γ → Var Γ → Tm Σ tyS Γ → Set where
  here  : ∀ {Γ} {G : Ctx Γ} {A}     → (G ▹ A) ∋ vz ∷ ren vs A
  there : ∀ {Γ} {G : Ctx Γ} {x A B} → G ∋ x ∷ A → (G ▹ B) ∋ vs x ∷ ren vs A

-- a premise's context extension: types at 0, 1, … locals
infixl 5 _▸_
data Tele (Ψ : List Meta) : ℕ → Set where
  []ᵗ : Tele Ψ zero
  _▸_ : ∀ {k} → Tele Ψ k → Ex Ψ tyS k → Tele Ψ (suc k)

extT : ∀ {Ψ b Γ} → Ctx Γ → Tele Ψ b → Asg Γ Ψ → Ctx (Γ ⋯ b)
extT G []ᵗ      θ = G
extT G (T ▸ A)  θ = extT G T θ ▹ ⟪ A ⟫ θ

record Prem (Ψ : List Meta) : Set where
  constructor prem
  field
    pb    : ℕ
    ptel  : Tele Ψ pb
    psort : Sort Σ
    psubj : Ex Ψ psort pb
    pcl   : ClE (cls psort) Ψ pb
open Prem public

record Rule {s : Sort Σ} (c : Con Σ s) : Set where
  constructor rule
  field
    metas : List Meta
    prems : List (Prem (fms (fields Σ c) ++ metas))
    concl : ClE (cls s) (fms (fields Σ c) ++ metas) zero
open Rule public

------------------------------------------------------------------------
-- THE judgment, for every rule signature
------------------------------------------------------------------------

module Judgment
  (_≅_ : ∀ {s Γ} → Tm Σ s Γ → Tm Σ s Γ → Set)        -- conversion (a parameter here)
  (rl  : ∀ {s} (c : Con Σ s) → Rule c)
  where

  -- conversion of classifiers; an unclassified sort has none
  Conv : (m : Maybe (Sort Σ)) {Γ : Cx} → ClM m Γ → ClM m Γ → Set
  Conv nothing  _ _ = ⊥
  Conv (just s) A B = A ≅ B

  data J     : ∀ {Γ} → Ctx Γ → (s : Sort Σ) → Tm Σ s Γ → ClM (cls s) Γ → Set
  data Prems : ∀ {Γ Ψ} → Ctx Γ → List (Prem Ψ) → Asg Γ Ψ → Set

  data J where
    ⊢var  : ∀ {Γ} {G : Ctx Γ} {x A} → G ∋ x ∷ A → J G (vsort Σ) (var x) (clOf vcls A)
    -- Every index is a VARIABLE (conversion at the classifier itself, the
    -- conclusion by an equation): a computed index is stuck on `θ`/`e`
    -- when a use site INVERTS a derivation (S9c, measured).
    ⊢conv : ∀ {s Γ} {G : Ctx Γ} {t} {A B : ClM (cls s) Γ}
          → J G s t A → Conv (cls s) A B → J G s t B
    ⊢node : ∀ {s Γ} {G : Ctx Γ} {c : Con Σ s} {xs : ⟦_⟧ Σ (fields Σ c) Γ} {C : ClM (cls s) Γ}
            (θ : Asg Γ (metas (rl c)))
          → Prems G (prems (rl c)) (asgF (fields Σ c) xs ++ᵃ θ)
          → C ≡ ⟪ cls s ⟫ᶜ (concl (rl c)) (asgF (fields Σ c) xs ++ᵃ θ)
          → J G s (node c xs) C

  infixr 5 _∷ᵖ_
  data Prems where
    []ᵖ  : ∀ {Γ Ψ} {G : Ctx Γ} {θ : Asg Γ Ψ} → Prems G [] θ
    _∷ᵖ_ : ∀ {Γ Ψ} {G : Ctx Γ} {θ : Asg Γ Ψ} {p : Prem Ψ} {qs : List (Prem Ψ)}
         → J (extT G (ptel p) θ) (psort p) (⟪ psubj p ⟫ θ) (⟪ cls (psort p) ⟫ᶜ (pcl p) θ)
         → Prems G qs θ → Prems G (p ∷ qs) θ
