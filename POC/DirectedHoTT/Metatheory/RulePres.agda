-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- ★ S10 C: TYPING PRESERVATION, ONCE, FOR EVERY RULE.
--
-- The judgment is `Spec/Rule`'s generic one, so preservation under a
-- traversal (renaming, substitution) has FOUR cases — `⊢var`, `⊢conv`,
-- `⊢prim`, `⊢node` — for every rule signature, not one per rule.  The one
-- lemma that makes `⊢node` go through: interpreting an expression commutes
-- with a traversal (`⟪⟫-trav`), by induction on EXPRESSIONS, once.
--
-- Ported from the S9b spike (`tmp/GenRulePres`, a07210200) to the Spec's
-- rule language: unindexed contexts (`BindCtx`), premises under 0/1/2
-- binders, and the weakened metavariables `mvw⁰/¹/²`.  What a signature
-- must supply, per traversal kit (`TKit`): how a variable's image is
-- typed, that its side conditions and conversion are stable, and how its
-- primitive rules move.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst; _,_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind

module DirectedHoTT.Metatheory.RulePres
  (Σ    : BSig)
  (tyS  : Sort Σ)
  (cls  : Sort Σ → Maybe (Sort Σ))
  (vcls : cls (vsort Σ) ≡ just tyS)
  (Side  : Set)
  (sideS : Side → Sort Σ)
  (sideK : Side → ℕ)
  (⟦_⟧ˢ  : (p : Side) {Γ : Cx} → Tm Σ (sideS p) (Γ ⋯ sideK p) → Set)
  (Rel   : Set)
  (relS  : Rel → Sort Σ)
  (relK₁ relK₂ : Rel → ℕ)
  (⟦_⟧ʳ  : (r : Rel) {Γ : Cx} → Tm Σ (relS r) (Γ ⋯ relK₁ r) → Tm Σ (relS r) (Γ ⋯ relK₂ r) → Set)
  where

open import DirectedHoTT.Spec.Rule Σ tyS cls vcls Side sideS sideK ⟦_⟧ˢ Rel relS relK₁ relK₂ ⟦_⟧ʳ
open Trav Σ hiding ( T; ren; sub; extR )

-- renaming by the identity
ren-id : ∀ {s Γ} (t : Tm Σ s Γ) → ren (λ x → x) t ≡ t
ren-id t = trans (sym (sub-id (ren (λ x → x) t))) (trans (sub-ren (λ x → x) var t) (sub-id t))

-- the classifier under a traversal
travCl : (K : Kit) {Γ Δ : Cx} (m : Maybe (Sort Σ)) → Env K Γ Δ → ClM m Γ → ClM m Δ
travCl K nothing  ρ c = tt
travCl K (just s) ρ A = trav K ρ A

module Rules
  (_≅_ : ∀ {s Γ} → Tm Σ s Γ → Tm Σ s Γ → Set)
  (RIx : ∀ {s} → Con Σ s → Set)
  (rl  : ∀ {s} (c : Con Σ s) → RIx c → Rule c)
  (Prim : (G : Ctx) (s : Sort Σ) → Tm Σ s ⌊ G ⌋ → ClM (cls s) ⌊ G ⌋ → Set)
  where
  open Judgment _≅_ RIx rl Prim

  castJ : ∀ {s} {G : Ctx} {t t′ : Tm Σ s ⌊ G ⌋} {c c′ : ClM (cls s) ⌊ G ⌋}
        → t ≡ t′ → c ≡ c′ → J G {s} t c → J G {s} t′ c′
  castJ refl refl d = d

  -- A TYPED kit: how the images of variables are typed, and what the
  -- signature owes for this traversal.
  record TKit (Kt : Kit) : Set₁ where
    field
      syn    : Syntactic Kt
      _⊢ᵛ_∷_ : (D : Ctx) → Kit.V Kt ⌊ D ⌋ → Tm Σ tyS ⌊ D ⌋ → Set
      toTm⊢  : ∀ {D v A} → D ⊢ᵛ v ∷ A → J D {vsort Σ} (Kit.toTm Kt v) (clOf vcls A)
      v0⊢    : ∀ {D A} → (D ▹ A) ⊢ᵛ Kit.v0 Kt ∷ ren vs A
      wkV⊢   : ∀ {D v A B} → D ⊢ᵛ v ∷ A → (D ▹ B) ⊢ᵛ Kit.wkV Kt v ∷ ren vs A
      -- side conditions are stable (their own binders kept)
      side⊢  : (p : Side) {Γ Δ : Cx} (ρ : Env Kt Γ Δ) {t : Tm Σ (sideS p) (Γ ⋯ sideK p)}
             → ⟦ p ⟧ˢ t → ⟦ p ⟧ˢ (trav Kt (extN Kt (sideK p) ρ) t)
      -- so are the relations (each term under its own binders)
      rel⊢   : (r : Rel) {Γ Δ : Cx} (ρ : Env Kt Γ Δ)
               {t : Tm Σ (relS r) (Γ ⋯ relK₁ r)} {u : Tm Σ (relS r) (Γ ⋯ relK₂ r)}
             → ⟦ r ⟧ʳ t u → ⟦ r ⟧ʳ (trav Kt (extN Kt (relK₁ r) ρ) t) (trav Kt (extN Kt (relK₂ r) ρ) u)
      -- so is conversion
      conv⊢  : ∀ {s} {Γ Δ : Cx} (ρ : Env Kt Γ Δ) {A B : Tm Σ s Γ}
             → A ≅ B → trav Kt ρ A ≅ trav Kt ρ B
      -- and the primitive rules move along a typed environment
      prim⊢  : ∀ {G D s t C} (ρ : Env Kt ⌊ G ⌋ ⌊ D ⌋)
             → (∀ {x A} → G ∋ x ∷ A → D ⊢ᵛ ρ x ∷ trav Kt ρ A)
             → Prim G s t C → J D {s} (trav Kt ρ t) (travCl Kt (cls s) ρ C)

  module Preserve {Kt : Kit} (TK : TKit Kt) where
    open TKit TK
    open Syntactic syn
    open Kit Kt
    open SynK Kt syn

    -- a typed environment
    Env⊢ : (D G : Ctx) → Env Kt ⌊ G ⌋ ⌊ D ⌋ → Set
    Env⊢ D G ρ = ∀ {x A} → G ∋ x ∷ A → D ⊢ᵛ ρ x ∷ trav Kt ρ A

    private
      castᵛ : ∀ {D v A B} → A ≡ B → D ⊢ᵛ v ∷ A → D ⊢ᵛ v ∷ B
      castᵛ refl d = d

    ext⊢ : ∀ {D G} {ρ : Env Kt ⌊ G ⌋ ⌊ D ⌋} {A}
         → Env⊢ D G ρ → Env⊢ (D ▹ trav Kt ρ A) (G ▹ A) (ext Kt ρ)
    ext⊢ {ρ = ρ} {A = A} E here           = castᵛ (sym (trav-wk ρ A)) v0⊢
    ext⊢ {ρ = ρ} E (there {A = A′} p)     = castᵛ (sym (trav-wk ρ A′)) (wkV⊢ (E p))

    ------------------------------------------------------------------
    -- Assignments under a traversal
    ------------------------------------------------------------------

    infixl 24 _^_
    _^_ : ∀ {Γ Δ Ψ} → Asg Γ Ψ → Env Kt Γ Δ → Asg Δ Ψ
    []                   ^ ρ = []
    (_∷ᵃ_ {b = b} t θ)   ^ ρ = trav Kt (extN Kt b ρ) t ∷ᵃ (θ ^ ρ)
    (n ∷ₙ θ)             ^ ρ = n ∷ₙ (θ ^ ρ)

    look-^ : ∀ {Γ Δ Ψ s b} (ρ : Env Kt Γ Δ) (m : Ψ ∋ᴹ mt s b) (θ : Asg Γ Ψ)
           → look m (θ ^ ρ) ≡ trav Kt (extN Kt b ρ) (look m θ)
    look-^ ρ here      (t ∷ᵃ θ) = refl
    look-^ ρ (there m) (t ∷ᵃ θ) = look-^ ρ m θ
    look-^ ρ (there m) (n ∷ₙ θ) = look-^ ρ m θ

    ++-^ : ∀ {Γ Δ Ψ Ψ′} (ρ : Env Kt Γ Δ) (θ : Asg Γ Ψ) (θ′ : Asg Γ Ψ′)
         → (θ ++ᵃ θ′) ^ ρ ≡ (θ ^ ρ) ++ᵃ (θ′ ^ ρ)
    ++-^ ρ []       θ′ = refl
    ++-^ ρ (t ∷ᵃ θ) θ′ = cong (_ ∷ᵃ_) (++-^ ρ θ θ′)
    ++-^ ρ (n ∷ₙ θ) θ′ = cong (n ∷ₙ_) (++-^ ρ θ θ′)

    asgF-trav : ∀ fs {Γ Δ} (ρ : Env Kt Γ Δ) (xs : ⟦_⟧ Σ fs Γ)
              → asgF fs (travF Kt fs ρ xs) ≡ asgF fs xs ^ ρ
    asgF-trav []                               ρ ⟨⟩        = refl
    asgF-trav (fld s zero ∷ fs)                ρ (x ,ᶠ xs) = cong (_ ∷ᵃ_) (asgF-trav fs ρ xs)
    asgF-trav (fld s (suc zero) ∷ fs)          ρ (x ,ᶠ xs) = cong (_ ∷ᵃ_) (asgF-trav fs ρ xs)
    asgF-trav (fld s (suc (suc zero)) ∷ fs)    ρ (x ,ᶠ xs) = cong (_ ∷ᵃ_) (asgF-trav fs ρ xs)
    asgF-trav (fld s (suc (suc (suc k))) ∷ fs) ρ (x ,ᶠ xs) = cong (_ ∷ᵃ_) (asgF-trav fs ρ xs)
    asgF-trav (fnat ∷ fs)                      ρ (n ,ᶠ xs) = cong (n ∷ₙ_) (asgF-trav fs ρ xs)

    ------------------------------------------------------------------
    -- Weakenings commute with the traversal
    ------------------------------------------------------------------

    wkⁿ-trav : ∀ {s Γ Δ} (ρ : Env Kt Γ Δ) k (t : Tm Σ s Γ)
             → trav Kt (extN Kt k ρ) (wkⁿ k t) ≡ wkⁿ k (trav Kt ρ t)
    wkⁿ-trav ρ zero    t = refl
    wkⁿ-trav ρ (suc k) t = trans (trav-wk (extN Kt k ρ) (wkⁿ k t)) (cong (ren vs) (wkⁿ-trav ρ k t))

    -- a renaming square: the traversal after `r` is `r′` after the traversal
    ren-comm : ∀ {s Γ Γ′ Δ Δ′} (r : Var Γ → Var Γ′) (r′ : Var Δ → Var Δ′)
               (ρ₁ : Env Kt Γ Δ) (ρ₂ : Env Kt Γ′ Δ′)
             → (∀ x → toTm (ρ₂ (r x)) ≡ ren r′ (toTm (ρ₁ x)))
             → (t : Tm Σ s Γ) → trav Kt ρ₂ (ren r t) ≡ ren r′ (trav Kt ρ₁ t)
    ren-comm r r′ ρ₁ ρ₂ h t =
      trans (K-ren r ρ₂ t) (sym (ren-K ρ₁ r′ (λ x → ρ₂ (r x)) (λ x → sym (h x)) t))

    -- … and it survives a binder
    sq-ext : ∀ {Γ Γ′ Δ Δ′} {r : Var Γ → Var Γ′} {r′ : Var Δ → Var Δ′}
               {ρ₁ : Env Kt Γ Δ} {ρ₂ : Env Kt Γ′ Δ′}
           → (∀ x → toTm (ρ₂ (r x)) ≡ ren r′ (toTm (ρ₁ x)))
           → ∀ x → toTm (ext Kt ρ₂ (extR r x)) ≡ ren (extR r′) (toTm (ext Kt ρ₁ x))
    sq-ext {r′ = r′} h vz = trans toTm-v0 (sym (cong (ren (extR r′)) toTm-v0))
    sq-ext {r = r} {r′} {ρ₁} {ρ₂} h (vs y) =
      trans (toTm-wk (ρ₂ (r y)))
      (trans (cong (ren vs) (h y))
      (trans (ren-ren r′ vs (toTm (ρ₁ y)))
      (trans (sym (ren-ren vs (extR r′) (toTm (ρ₁ y))))
             (cong (ren (extR r′)) (sym (toTm-wk (ρ₁ y)))))))

    -- the base square: `k` weakenings
    sq-wk : ∀ {Γ Δ} (ρ : Env Kt Γ Δ) k (x : Var Γ)
          → toTm (extN Kt k ρ (wkN k x)) ≡ ren (wkN k) (toTm (ρ x))
    sq-wk ρ zero    x = sym (ren-id (toTm (ρ x)))
    sq-wk ρ (suc k) x =
      trans (toTm-wk (extN Kt k ρ (wkN k x)))
      (trans (cong (ren vs) (sq-wk ρ k x)) (ren-ren (wkN k) vs (toTm (ρ x))))

    ------------------------------------------------------------------
    -- ★ THE lemma: interpretation commutes with the traversal
    ------------------------------------------------------------------

    lift-ext : ∀ {Γ Δ} (ρ : Env Kt Γ Δ) k (x : Var (ε ⋯ k)) → toTm (extN Kt k ρ (lift k x)) ≡ var (lift k x)
    lift-ext ρ zero    ()
    lift-ext ρ (suc k) vz     = toTm-v0
    lift-ext ρ (suc k) (vs x) = trans (toTm-wk _) (cong (ren vs) (lift-ext ρ k x))

    wk-ext : ∀ {Γ Δ} (ρ : Env Kt Γ Δ) k (x : Var Γ)
           → toTm (extN Kt k ρ (wkN k x)) ≡ sub (λ y → var (wkN k y)) (toTm (ρ x))
    wk-ext ρ zero    x = sym (sub-id (toTm (ρ x)))
    wk-ext ρ (suc k) x =
      trans (toTm-wk _) (trans (cong (ren vs) (wk-ext ρ k x)) (ren-sub (λ y → var (wkN k y)) vs (toTm (ρ x))))

    ⟪⟫-trav  : ∀ {Ψ s k Γ Δ} (ρ : Env Kt Γ Δ) (e : Ex Ψ s k) (θ : Asg Γ Ψ)
             → trav Kt (extN Kt k ρ) (⟪ e ⟫ θ) ≡ ⟪ e ⟫ (θ ^ ρ)
    ⟪⟫ᶠ-trav : ∀ {Ψ k fs Γ Δ} (ρ : Env Kt Γ Δ) (es : ExF Ψ k fs) (θ : Asg Γ Ψ)
             → travF Kt fs (extN Kt k ρ) (⟪ es ⟫ᶠ θ) ≡ ⟪ es ⟫ᶠ (θ ^ ρ)
    msub-trav : ∀ {Ψ k j Γ Δ} (ρ : Env Kt Γ Δ) (as : MArgs Ψ k j) (θ : Asg Γ Ψ) (x : Var (Γ ⋯ j))
              → trav Kt (extN Kt k ρ) (msub as θ x) ≡ sub (msub as (θ ^ ρ)) (toTm (extN Kt j ρ x))

    ⟪⟫-trav ρ (lv {k = k} x) θ = lift-ext ρ k x
    ⟪⟫-trav ρ (mvi m)        θ = sym (look-^ ρ m θ)
    ⟪⟫-trav ρ (mvw⁰ k m)     θ =
      trans (wkⁿ-trav ρ k (look m θ)) (cong (wkⁿ k) (sym (look-^ ρ m θ)))
    ⟪⟫-trav ρ (mvw¹ k m)     θ =
      trans (ren-comm (extR (wkN k)) (extR (wkN k)) (ext Kt ρ) (ext Kt (extN Kt k ρ))
                      (sq-ext (sq-wk ρ k)) (look m θ))
            (cong (ren (extR (wkN k))) (sym (look-^ ρ m θ)))
    ⟪⟫-trav ρ (mvw² k m)     θ =
      trans (ren-comm (extR (extR (wkN k))) (extR (extR (wkN k)))
                      (ext Kt (ext Kt ρ)) (ext Kt (ext Kt (extN Kt k ρ)))
                      (sq-ext (sq-ext (sq-wk ρ k))) (look m θ))
            (cong (ren (extR (extR (wkN k)))) (sym (look-^ ρ m θ)))
    ⟪⟫-trav {k = k} ρ (mv {j = j} m as) θ =
      trans (square (msub as θ) (extN Kt k ρ) (extN Kt j ρ) (msub as (θ ^ ρ)) (msub-trav ρ as θ) (look m θ))
            (cong (sub (msub as (θ ^ ρ))) (sym (look-^ ρ m θ)))
    ⟪⟫-trav ρ (node c es) θ = cong (node c) (⟪⟫ᶠ-trav ρ es θ)

    ⟪⟫ᶠ-trav ρ ⟨⟩ θ = refl
    ⟪⟫ᶠ-trav ρ (_,ᶠ_ {b = zero} e es)          θ = cong₂ _,ᶠ_ (⟪⟫-trav ρ e θ) (⟪⟫ᶠ-trav ρ es θ)
    ⟪⟫ᶠ-trav ρ (_,ᶠ_ {b = suc zero} e es)      θ = cong₂ _,ᶠ_ (⟪⟫-trav ρ e θ) (⟪⟫ᶠ-trav ρ es θ)
    ⟪⟫ᶠ-trav ρ (_,ᶠ_ {b = suc (suc zero)} e es) θ = cong₂ _,ᶠ_ (⟪⟫-trav ρ e θ) (⟪⟫ᶠ-trav ρ es θ)
    ⟪⟫ᶠ-trav ρ (_,ᶠ_ {b = suc (suc (suc b))} {sm = ()} e es) θ
    ⟪⟫ᶠ-trav ρ (n ∷ⁿᶠ es) θ = cong (n ,ᶠ_) (⟪⟫ᶠ-trav ρ es θ)

    msub-trav {k = k} ρ []ᵐ θ x = wk-ext ρ k x
    msub-trav ρ (as ,ᵐ a) θ vz =
      trans (⟪⟫-trav ρ a θ) (sym (cong (sub (consS (msub as (θ ^ ρ)) (⟪ a ⟫ (θ ^ ρ)))) toTm-v0))
    msub-trav {j = suc j} ρ (as ,ᵐ a) θ (vs y) =
      trans (msub-trav ρ as θ y)
            (sym (trans (cong (sub (consS (msub as (θ ^ ρ)) (⟪ a ⟫ (θ ^ ρ)))) (toTm-wk (extN Kt j ρ y)))
                        (sub-ren vs (consS (msub as (θ ^ ρ)) (⟪ a ⟫ (θ ^ ρ))) (toTm (extN Kt j ρ y)))))

    ------------------------------------------------------------------
    -- Classifiers
    ------------------------------------------------------------------

    cl-trav : ∀ {Ψ k Γ Δ} (ρ : Env Kt Γ Δ) (m : Maybe (Sort Σ)) (e : ClE m Ψ k) (θ : Asg Γ Ψ)
            → travCl Kt m (extN Kt k ρ) (⟪ m ⟫ᶜ e θ) ≡ ⟪ m ⟫ᶜ e (θ ^ ρ)
    cl-trav ρ nothing  e θ = refl
    cl-trav ρ (just s) e θ = ⟪⟫-trav ρ e θ

    clOf-trav : ∀ {Γ Δ} (ρ : Env Kt Γ Δ) {m : Maybe (Sort Σ)} {s′} (e : m ≡ just s′) (A : Tm Σ s′ Γ)
              → travCl Kt m ρ (subst (λ m′ → ClM m′ Γ) (sym e) A) ≡ subst (λ m′ → ClM m′ Δ) (sym e) (trav Kt ρ A)
    clOf-trav ρ refl A = refl

    conv-trav : ∀ {Γ Δ} (m : Maybe (Sort Σ)) (ρ : Env Kt Γ Δ) {A B : ClM m Γ}
              → Conv m A B → Conv m (travCl Kt m ρ A) (travCl Kt m ρ B)
    conv-trav nothing  ρ ()
    conv-trav (just s) ρ c = conv⊢ ρ c

    -- a condition is stable (no derivation in it)
    holds⊢ : ∀ {Ψ Γ Δ} (ρ : Env Kt Γ Δ) (c : Cond Ψ) {θ : Asg Γ Ψ} → Holds c θ → Holds c (θ ^ ρ)
    holds⊢ ρ (_≐_ {k = k} e₁ e₂) {θ} eq =
      trans (sym (⟪⟫-trav ρ e₁ θ)) (trans (cong (trav Kt (extN Kt k ρ)) eq) (⟪⟫-trav ρ e₂ θ))
    holds⊢ ρ (side p e) {θ} h = subst (λ X → ⟦ p ⟧ˢ X) (⟪⟫-trav ρ e θ) (side⊢ p ρ h)
    holds⊢ ρ (rel r e₁ e₂) {θ} h =
      subst (λ X → ⟦ r ⟧ʳ X _) (⟪⟫-trav ρ e₁ θ) (subst (λ Y → ⟦ r ⟧ʳ _ Y) (⟪⟫-trav ρ e₂ θ) (rel⊢ r ρ h))

    ------------------------------------------------------------------
    -- ★ PRESERVATION: four cases, for every rule
    ------------------------------------------------------------------

    pres   : ∀ {s G D} {ρ : Env Kt ⌊ G ⌋ ⌊ D ⌋} {t c}
           → Env⊢ D G ρ → J G {s} t c → J D {s} (trav Kt ρ t) (travCl Kt (cls s) ρ c)
    prems⊢ : ∀ {Ψ G D} {ρ : Env Kt ⌊ G ⌋ ⌊ D ⌋} {qs : List (Prem Ψ)} {θ : Asg ⌊ G ⌋ Ψ}
           → Env⊢ D G ρ → Prems G qs θ → Prems D qs (θ ^ ρ)

    pres {ρ = ρ} E (⊢var {A = A} p) = castJ refl (sym (clOf-trav ρ vcls A)) (toTm⊢ (E p))
    pres {s = s} {ρ = ρ} E (⊢conv d c) = ⊢conv (pres E d) (conv-trav (cls s) ρ c)
    pres {ρ = ρ} E (⊢prim p) = prim⊢ ρ E p
    pres {s = s} {D = D} {ρ = ρ} E (⊢node {c = c} {xs} {r = r} θ ps eq) =
      ⊢node {r = r} (θ ^ ρ) (subst (Prems D (prems (rl c r))) eqA (prems⊢ E ps))
            (trans (cong (travCl Kt (cls s) ρ) eq)
                   (trans (cl-trav ρ (cls s) (concl (rl c r)) (asgF (fields Σ c) xs ++ᵃ θ))
                          (cong (⟪ cls s ⟫ᶜ (concl (rl c r))) eqA)))
      where
      eqA : (asgF (fields Σ c) xs ++ᵃ θ) ^ ρ ≡ asgF (fields Σ c) (travF Kt (fields Σ c) ρ xs) ++ᵃ (θ ^ ρ)
      eqA = trans (++-^ ρ (asgF (fields Σ c) xs) θ)
                  (cong (_++ᵃ (θ ^ ρ)) (sym (asgF-trav (fields Σ c) ρ xs)))

    prems⊢ {qs = []} E _ = tt
    prems⊢ {ρ = ρ} {qs = prem 0 ◇ s e c ∷ _} {θ} E (d , ps) =
      castJ (⟪⟫-trav ρ e θ) (cl-trav ρ (cls s) c θ) (pres E d) , prems⊢ E ps
    prems⊢ {G = G} {D = D} {ρ = ρ} {qs = prem 1 (◇ ▸ A) s e c ∷ _} {θ} E (d , ps) =
      castJ (⟪⟫-trav ρ e θ) (cl-trav ρ (cls s) c θ) (pres E₁ d) , prems⊢ E ps
      where
      E₁ : Env⊢ (D ▹ ⟪ A ⟫ (θ ^ ρ)) (G ▹ ⟪ A ⟫ θ) (ext Kt ρ)
      E₁ = subst (λ X → Env⊢ (D ▹ X) (G ▹ ⟪ A ⟫ θ) (ext Kt ρ)) (⟪⟫-trav ρ A θ) (ext⊢ E)
    prems⊢ {G = G} {D = D} {ρ = ρ} {qs = prem 2 (◇ ▸ A ▸ B) s e c ∷ _} {θ} E (d , ps) =
      castJ (⟪⟫-trav ρ e θ) (cl-trav ρ (cls s) c θ) (pres E₂ d) , prems⊢ E ps
      where
      E₁ : Env⊢ (D ▹ ⟪ A ⟫ (θ ^ ρ)) (G ▹ ⟪ A ⟫ θ) (ext Kt ρ)
      E₁ = subst (λ X → Env⊢ (D ▹ X) (G ▹ ⟪ A ⟫ θ) (ext Kt ρ)) (⟪⟫-trav ρ A θ) (ext⊢ E)
      E₂ : Env⊢ ((D ▹ ⟪ A ⟫ (θ ^ ρ)) ▹ ⟪ B ⟫ (θ ^ ρ)) ((G ▹ ⟪ A ⟫ θ) ▹ ⟪ B ⟫ θ) (ext Kt (ext Kt ρ))
      E₂ = subst (λ X → Env⊢ ((D ▹ ⟪ A ⟫ (θ ^ ρ)) ▹ X) ((G ▹ ⟪ A ⟫ θ) ▹ ⟪ B ⟫ θ) (ext Kt (ext Kt ρ)))
                 (⟪⟫-trav ρ B θ) (ext⊢ E₁)
    prems⊢ {qs = prem (suc (suc (suc _))) {()} _ _ _ _ ∷ _} E _
    prems⊢ {ρ = ρ} {qs = cond c ∷ _} E (h , ps) = holds⊢ ρ c h , prems⊢ E ps
