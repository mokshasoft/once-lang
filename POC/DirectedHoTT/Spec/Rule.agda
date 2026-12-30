-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — ★★ THE TYPING RULES AS DATA (SPIKE-GENERIC-SYNTAX
-- S10; prototyped as `tmp/GenRule`, S9).
--
-- Over `Spec/Bind`'s generic syntax, a rule for a former is a FIRST-ORDER
-- datum (so the Knot can quote it): schematic metavariables, premises (a
-- judgment under a context extension of at most two entries, or a
-- CONDITION: an equation, a side condition, a relation) and a conclusion
-- classifier, all EXPRESSIONS over the metavariables.  The former's fields are its first metavariables.
--
-- ONE judgment interprets every rule signature: `⊢var`, `⊢conv`, and
-- `⊢node`, which types `node c xs` by one of `c`'s rules.  Every index is
-- a VARIABLE (the conclusion by an equation), so use sites can invert.
--
-- The interpretation is chosen so that a concrete rule reduces to the
-- hand-written premise types EXACTLY: a metavariable in its own scope is
-- the assigned term itself, an applied one is substituted by `consS`, and
-- a premise's context is `Γ`, `Γ ▹ A` or `(Γ ▹ A) ▹ B` (contexts are
-- `Spec/BindCtx`'s, the kernel's own).
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst; _,_; _×_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind

module DirectedHoTT.Spec.Rule
  (Σ    : BSig)
  (tyS  : Sort Σ)                          -- the sort of types (contexts, classifiers)
  (cls  : Sort Σ → Maybe (Sort Σ))         -- what classifies a sort, if anything
  (vcls : cls (vsort Σ) ≡ just tyS)        -- variables are classified by types
  -- SIDE CONDITIONS: named predicates on one term (a sort, under k binders)
  (Side  : Set)
  (sideS : Side → Sort Σ)
  (sideK : Side → ℕ)
  (⟦_⟧ˢ  : (p : Side) {Γ : Cx} → Tm Σ (sideS p) (Γ ⋯ sideK p) → Set)
  -- RELATIONS: named predicates on TWO terms, at a sort, each under its
  -- own number of binders (the graph of a partial meta-function, e.g.
  -- `pwBody`'s, which no expression can state: `Spec/Contractions`)
  (Rel   : Set)
  (relS  : Rel → Sort Σ)
  (relK₁ relK₂ : Rel → ℕ)
  (⟦_⟧ʳ  : (r : Rel) {Γ : Cx} → Tm Σ (relS r) (Γ ⋯ relK₁ r) → Tm Σ (relS r) (Γ ⋯ relK₂ r) → Set)
  where

open Trav Σ public using ( T; ren; sub; extR )
open import DirectedHoTT.Spec.BindCtx Σ tyS public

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
  -- … under `k` more binders, its own 0/1/2 kept: WEAKENED (constructor
  -- indices, so a pattern on an `Ex` never gets stuck)
  mvw⁰ : ∀ {s} k → Ψ ∋ᴹ mt s 0 → Ex Ψ s k
  mvw¹ : ∀ {s} k → Ψ ∋ᴹ mt s 1 → Ex Ψ s (suc k)
  mvw² : ∀ {s} k → Ψ ∋ᴹ mt s 2 → Ex Ψ s (suc (suc k))
  mv  : ∀ {s k j} → Ψ ∋ᴹ mt s j → MArgs Ψ k j → Ex Ψ s k          -- … with its binders substituted
  node : ∀ {s k} (c : Con Σ s) → ExF Ψ k (fields Σ c) → Ex Ψ s k   -- a former

infixr 5 _,ᶠ_ _∷ⁿᶠ_
data ExF Ψ k where
  ⟨⟩   : ExF Ψ k []
  _,ᶠ_  : ∀ {s b fs} {sm : Small b} → Ex Ψ s (k ⊕ b) → ExF Ψ k fs → ExF Ψ k (fld s b ∷ fs)
  _∷ⁿᶠ_ : ∀ {fs} → ℕ → ExF Ψ k fs → ExF Ψ k (fnat ∷ fs)

infixl 5 _,ᵐ_
data MArgs Ψ k where
  []ᵐ  : MArgs Ψ k zero
  _,ᵐ_ : ∀ {j} → MArgs Ψ k j → Ex Ψ (vsort Σ) k → MArgs Ψ k (suc j)   -- the last binds `vz`

⟪_⟫  : ∀ {Ψ s k Γ} → Ex Ψ s k → Asg Γ Ψ → Tm Σ s (Γ ⋯ k)
⟪_⟫ᶠ : ∀ {Ψ k fs Γ} → ExF Ψ k fs → Asg Γ Ψ → ⟦_⟧ Σ fs (Γ ⋯ k)
msub : ∀ {Ψ k j Γ} → MArgs Ψ k j → Asg Γ Ψ → Var (Γ ⋯ j) → T (Γ ⋯ k)

-- `k` single weakenings
wkⁿ : ∀ {s Γ} k → Tm Σ s Γ → Tm Σ s (Γ ⋯ k)
wkⁿ zero    t = t
wkⁿ (suc k) t = ren vs (wkⁿ k t)

⟪ lv {k = k} x ⟫ θ = var (lift k x)
⟪ mvi m ⟫      θ = look m θ
-- WEAKENING, the kernel's forms (renamings, never substitutions): a
-- metavariable with no binders of its own is weakened ONE BINDER AT A TIME
-- (`wkⁿ`: what context extension, `⊢wk` and `there` build, so derivations
-- need no transport, measured S10); under its own binders, by
-- `ren (extRʲ (wkN k))` (`wk2M`'s form)
⟪ mvw⁰ k m ⟫     θ = wkⁿ k (look m θ)
⟪ mvw¹ k m ⟫     θ = ren (extR (wkN k)) (look m θ)
⟪ mvw² k m ⟫     θ = ren (extR (extR (wkN k))) (look m θ)
⟪ mv m as ⟫     θ = sub (msub as θ) (look m θ)
⟪ node c es ⟫    θ = node c (⟪ es ⟫ᶠ θ)

⟪ ⟨⟩ ⟫ᶠ θ = ⟨⟩
⟪ _,ᶠ_ {b = zero} e es ⟫ᶠ                θ = ⟪ e ⟫ θ ,ᶠ ⟪ es ⟫ᶠ θ
⟪ _,ᶠ_ {b = suc zero} e es ⟫ᶠ            θ = ⟪ e ⟫ θ ,ᶠ ⟪ es ⟫ᶠ θ
⟪ _,ᶠ_ {b = suc (suc zero)} e es ⟫ᶠ      θ = ⟪ e ⟫ θ ,ᶠ ⟪ es ⟫ᶠ θ
⟪ _,ᶠ_ {b = suc (suc (suc b))} {sm = ()} e es ⟫ᶠ θ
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

-- a premise's context extension: types at 0, 1, … locals
infixl 7 _▸_
data Tele (Ψ : List Meta) : ℕ → Set where
  ◇ : Tele Ψ zero
  _▸_ : ∀ {k} → Tele Ψ k → Ex Ψ tyS k → Tele Ψ (suc k)

-- a CONDITION on the metavariables, no derivation: an EQUATION between two
-- expressions (a field's shape, `d ≐ ⌜Hom⌝ c a 𝑣₀`), a SIDE condition, or
-- a RELATION (a partial meta-function's graph, its value a metavariable)
infix 6 _≐_
data Cond (Ψ : List Meta) : Set where
  _≐_  : ∀ {s k} → Ex Ψ s k → Ex Ψ s k → Cond Ψ
  side : (p : Side) → Ex Ψ (sideS p) (sideK p) → Cond Ψ
  rel  : (r : Rel) → Ex Ψ (relS r) (relK₁ r) → Ex Ψ (relS r) (relK₂ r) → Cond Ψ

Holds : ∀ {Ψ Γ} → Cond Ψ → Asg Γ Ψ → Set
Holds (e₁ ≐ e₂)     θ = ⟪ e₁ ⟫ θ ≡ ⟪ e₂ ⟫ θ
Holds (side p e)    θ = ⟦ p ⟧ˢ (⟪ e ⟫ θ)
Holds (rel r e₁ e₂) θ = ⟦ r ⟧ʳ (⟪ e₁ ⟫ θ) (⟪ e₂ ⟫ θ)

HoldAll : ∀ {Ψ Γ} → List (Cond Ψ) → Asg Γ Ψ → Set
HoldAll []       θ = ⊤
HoldAll (c ∷ cs) θ = Holds c θ × HoldAll cs θ

-- a premise: a JUDGMENT (under a context extension), or a condition
data Prem (Ψ : List Meta) : Set where
  prem : (b : ℕ) {_ : Small b} → Tele Ψ b → (s : Sort Σ) → Ex Ψ s b → ClE (cls s) Ψ b → Prem Ψ
  cond : Cond Ψ → Prem Ψ

record Rule {s : Sort Σ} (c : Con Σ s) : Set where
  constructor rule
  field
    metas : List Meta
    prems : List (Prem (fms (fields Σ c) ++ metas))
    concl : ClE (cls s) (fms (fields Σ c) ++ metas) zero
open Rule public

------------------------------------------------------------------------
-- Rules with NAMED metavariables: `ruleΛ ms λ t A B → prems ⟹ concl`
------------------------------------------------------------------------

-- A metavariable with `j` binders is a FUNCTION of `j` arguments, as in
-- the inference rule (`M n`, `t x`). Applied to exactly its own binders it
-- IS the metavariable (`mvi`), so a rule written this way interprets to
-- the same terms, definitionally, as one written with positions.

MFun : List Meta → Sort Σ → ℕ → ℕ → Set
MFun Ψ s zero    k = Ex Ψ s k
MFun Ψ s (suc j) k = Ex Ψ (vsort Σ) k → MFun Ψ s j k

Arg : List Meta → Meta → Set
Arg Ψ (mt s j) = ∀ {k} → MFun Ψ s j k
Arg Ψ mn       = ⊤

apM : ∀ {Ψ s j k} → Ψ ∋ᴹ mt s j → MArgs Ψ k j → Ex Ψ s k
apM {j = zero}          {k = zero}          p []ᵐ                             = mvi p
apM {j = suc zero}      {k = suc zero}      p ([]ᵐ ,ᵐ lv vz)                  = mvi p
apM {j = suc (suc zero)} {k = suc (suc zero)} p ([]ᵐ ,ᵐ lv (vs vz) ,ᵐ lv vz) = mvi p
-- … under more binders, applied to its own (innermost, in order): weakened
apM {j = zero}           {k = k}             p []ᵐ                             = mvw⁰ k p
apM {j = suc zero}       {k = suc k}         p ([]ᵐ ,ᵐ lv vz)                  = mvw¹ k p
apM {j = suc (suc zero)} {k = suc (suc k)}   p ([]ᵐ ,ᵐ lv (vs vz) ,ᵐ lv vz) = mvw² k p
apM p as = mv p as

consᵐ : ∀ {Ψ k j} → Ex Ψ (vsort Σ) k → MArgs Ψ k j → MArgs Ψ k (suc j)
consᵐ u []ᵐ       = []ᵐ ,ᵐ u
consᵐ u (as ,ᵐ a) = consᵐ u as ,ᵐ a

collect : ∀ {Ψ s} j {k} → (MArgs Ψ k j → Ex Ψ s k) → MFun Ψ s j k
collect zero    f = f []ᵐ
collect (suc j) f = λ u → collect j (λ as → f (consᵐ u as))

mkArg : ∀ {Ψ m} → Ψ ∋ᴹ m → Arg Ψ m
mkArg {m = mt s j} p = collect j (apM p)
mkArg {m = mn}     p = tt

Binds : List Meta → List Meta → Set → Set
Binds Ψ []       X = X
Binds Ψ (m ∷ ms) X = Arg Ψ m → Binds Ψ ms X

inst : ∀ {Ψ X} ms → (∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) → Binds Ψ ms X → X
inst []       e f = f
inst (m ∷ ms) e f = inst ms (λ p → e (there p)) (f (mkArg (e here)))

infix 3 _⟹_
record Body (Ψ : List Meta) (m : Maybe (Sort Σ)) : Set where
  constructor _⟹_
  field
    bprems : List (Prem Ψ)
    bconcl : ClE m Ψ zero

-- the node's fields are bound first, then the rule's own metavariables `ms`
ruleΛ : ∀ {s} {c : Con Σ s} (ms : List Meta)
      → Binds (fms (fields Σ c) ++ ms) (fms (fields Σ c) ++ ms) (Body (fms (fields Σ c) ++ ms) (cls s))
      → Rule c
ruleΛ {c = c} ms f = rule ms (Body.bprems b) (Body.bconcl b)
  where b = inst (fms (fields Σ c) ++ ms) (λ p → p) f

------------------------------------------------------------------------
-- THE judgment, for every rule signature
------------------------------------------------------------------------

module Judgment
  (_≅_ : ∀ {s Γ} → Tm Σ s Γ → Tm Σ s Γ → Set)        -- conversion (a parameter here)
  (RIx : ∀ {s} → Con Σ s → Set)                       -- a former's rules (usually ⊤)
  (rl  : ∀ {s} (c : Con Σ s) → RIx c → Rule c)
  -- PRIMITIVE rules: those no expression states (a classifier read from
  -- outside the syntax, e.g. a definition's declared type)
  (Prim : (G : Ctx) (s : Sort Σ) → Tm Σ s ⌊ G ⌋ → ClM (cls s) ⌊ G ⌋ → Set)
  where

  -- conversion of classifiers; an unclassified sort has none
  Conv : (m : Maybe (Sort Σ)) {Γ : Cx} → ClM m Γ → ClM m Γ → Set
  Conv nothing  _ _ = ⊥
  Conv (just s) A B = A ≅ B

  -- The sort is IMPLICIT: a subject's sort is part of its type.  So an
  -- instance can NAME `J` with a notation (`Spec/Typing`: `_⊢_∷_`) and the
  -- judgment stays a DATATYPE at every use site.  Agda checks an
  -- application's target against the expected type BEFORE its arguments
  -- only when the target is rigid (a datatype, not a defined alias —
  -- `isRigid`, Rules/Application.hs); behind an alias the arguments were
  -- elaborated blind (Dogfood's probe: 53 GB → 7.4 GB allocated).
  data J     : (G : Ctx) {s : Sort Σ} → Tm Σ s ⌊ G ⌋ → ClM (cls s) ⌊ G ⌋ → Set
  Prems      : ∀ {Ψ} (G : Ctx) → List (Prem Ψ) → Asg ⌊ G ⌋ Ψ → Set

  data J where
    ⊢var  : ∀ {G : Ctx} {x A} → G ∋ x ∷ A → J G {vsort Σ} (var x) (clOf vcls A)
    -- Every index is a VARIABLE (conversion at the classifier itself, the
    -- conclusion by an equation): a computed index is stuck on `θ`/`e`
    -- when a use site INVERTS a derivation (S9c, measured).
    ⊢conv : ∀ {s} {G : Ctx} {t} {A B : ClM (cls s) ⌊ G ⌋}
          → J G {s} t A → Conv (cls s) A B → J G {s} t B
    ⊢prim : ∀ {s} {G : Ctx} {t C} → Prim G s t C → J G {s} t C
    ⊢node : ∀ {s} {G : Ctx} {c : Con Σ s} {xs : ⟦_⟧ Σ (fields Σ c) ⌊ G ⌋} {C : ClM (cls s) ⌊ G ⌋}
            {r : RIx c} (θ : Asg ⌊ G ⌋ (metas (rl c r)))
          → Prems G (prems (rl c r)) (asgF (fields Σ c) xs ++ᵃ θ)
          → C ≡ ⟪ cls s ⟫ᶜ (concl (rl c r)) (asgF (fields Σ c) xs ++ᵃ θ)
          → J G {s} (node c xs) C

  -- ★ A rule's premises are the ITERATED PRODUCT of its judgments,
  --   equations and side conditions: `Prems` is a FUNCTION of the premise
  --   list, not a datatype indexed by it.  Inverting a derivation then
  --   REDUCES the rule's premise list instead of unifying each premise
  --   constructor against it (`⊢tr`'s ten premises: 3.2 s → 0.6 s, S10 C,
  --   measured).  A judgment premise sits under 0, 1 or 2 context entries,
  --   each written out, so its scope IS the premise's.
  Prems G [] θ = ⊤
  Prems G (prem 0 ◇ s e c ∷ qs) θ =
    J G {s} (⟪ e ⟫ θ) (⟪ cls s ⟫ᶜ c θ) × Prems G qs θ
  Prems G (prem 1 (◇ ▸ A) s e c ∷ qs) θ =
    J (G ▹ ⟪ A ⟫ θ) {s} (⟪ e ⟫ θ) (⟪ cls s ⟫ᶜ c θ) × Prems G qs θ
  Prems G (prem 2 (◇ ▸ A ▸ B) s e c ∷ qs) θ =
    J ((G ▹ ⟪ A ⟫ θ) ▹ ⟪ B ⟫ θ) {s} (⟪ e ⟫ θ) (⟪ cls s ⟫ᶜ c θ) × Prems G qs θ
  Prems G (prem (suc (suc (suc _))) {()} _ _ _ _ ∷ qs) θ
  Prems G (cond c ∷ qs) θ = Holds c θ × Prems G qs θ

  -- the premise kinds' names, for writing and matching premise lists
  infixr 5 _∷ᵖ⁰_ _∷ᵖ¹_ _∷ᵖ²_ _∷ᵉ_ _∷ˢ_
  pattern []ᵖ = tt
  pattern _∷ᵖ⁰_ d ps = d , ps
  pattern _∷ᵖ¹_ d ps = d , ps
  pattern _∷ᵖ²_ d ps = d , ps
  pattern _∷ᵉ_ q ps = q , ps
  pattern _∷ˢ_ q ps = q , ps

------------------------------------------------------------------------
-- ★ S10 C: a syntactic lemma is ONE traversal of the derivation.
--
-- Two instances of the judgment over the same rules, whose conversions and
-- PRIMITIVE rules may differ: maps of the conversions and the primitives
-- lift to every derivation.  Four cases for every former, not one per rule.
-- (`Metatheory/SigMono`: a larger name bound; `Metatheory/SigExt`: a larger
-- definition signature.)
------------------------------------------------------------------------

module JMap
  (_≅₁_ _≅₂_ : ∀ {s Γ} → Tm Σ s Γ → Tm Σ s Γ → Set)
  (g   : ∀ {s Γ} {a b : Tm Σ s Γ} → a ≅₁ b → a ≅₂ b)
  (RIx : ∀ {s} → Con Σ s → Set)
  (rl  : ∀ {s} (c : Con Σ s) → RIx c → Rule c)
  (P Q : (G : Ctx) (s : Sort Σ) → Tm Σ s ⌊ G ⌋ → ClM (cls s) ⌊ G ⌋ → Set)
  (f   : ∀ {G s t C} → P G s t C → Q G s t C)
  where
  private
    module JP = Judgment _≅₁_ RIx rl P
    module JQ = Judgment _≅₂_ RIx rl Q

  conv : ∀ m {Γ} {A B : ClM m Γ} → JP.Conv m A B → JQ.Conv m A B
  conv nothing  ()
  conv (just s) c = g c

  jmap  : ∀ {G s t C} → JP.J G {s} t C → JQ.J G {s} t C
  jmapP : ∀ {Ψ G} {qs : List (Prem Ψ)} {θ : Asg ⌊ G ⌋ Ψ} → JP.Prems G qs θ → JQ.Prems G qs θ
  jmap (JP.⊢var x)        = JQ.⊢var x
  jmap (JP.⊢conv {s = s} d c) = JQ.⊢conv (jmap d) (conv (cls s) c)
  jmap (JP.⊢prim p)       = JQ.⊢prim (f p)
  jmap (JP.⊢node θ ps e)  = JQ.⊢node θ (jmapP ps) e
  jmapP {qs = []} _                               = tt
  jmapP {qs = prem 0 ◇ _ _ _ ∷ _}       (d , ps) = jmap d , jmapP ps
  jmapP {qs = prem 1 (◇ ▸ _) _ _ _ ∷ _}   (d , ps) = jmap d , jmapP ps
  jmapP {qs = prem 2 (◇ ▸ _ ▸ _) _ _ _ ∷ _} (d , ps) = jmap d , jmapP ps
  jmapP {qs = prem (suc (suc (suc _))) {()} _ _ _ _ ∷ _} _
  jmapP {qs = cond _ ∷ _}                (q , ps) = q , jmapP ps
