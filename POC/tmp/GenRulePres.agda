-- SPIKE: typing preservation ONCE, for every rule (SPIKE-GENERIC-SYNTAX S9b).
--
-- `tmp/GenSynTy.pres` has one case per typing rule. Here the rules are data
-- (`tmp/GenRule`), so `pres` has THREE cases (`⊢var`, `⊢conv`, `⊢node`),
-- for every rule signature. The one lemma that makes `⊢node` go through:
-- interpreting an expression commutes with a traversal (`⟪⟫-trav`), proved
-- by induction on EXPRESSIONS, once.

{-# OPTIONS --safe #-}
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind

module tmp.GenRulePres
  (Σ    : BSig)
  (tyS  : Sort Σ)
  (cls  : Sort Σ → Maybe (Sort Σ))
  (vcls : cls (vsort Σ) ≡ just tyS)
  (_≅_  : ∀ {s Γ} → Tm Σ s Γ → Tm Σ s Γ → Set)
  (≅-sub : ∀ {s Γ Δ} (σ : Var Γ → Trav.T Σ Δ) {A B : Tm Σ s Γ} → A ≅ B → Trav.sub Σ σ A ≅ Trav.sub Σ σ B)
  (Side  : Set)
  (sideS : Side → Sort Σ)
  (sideK : Side → ℕ)
  (⟦_⟧ˢ  : (p : Side) {Γ : Cx} → Tm Σ (sideS p) (Γ ⋯ sideK p) → Set)
  -- each side condition is stable under every traversal (its binders kept)
  (side-trav : ∀ (K : Trav.Kit Σ) (p : Side) {Γ Δ} (ρ : Trav.Env Σ K Γ Δ) {t : Tm Σ (sideS p) (Γ ⋯ sideK p)}
             → ⟦ p ⟧ˢ t → ⟦ p ⟧ˢ (Trav.trav Σ K (Trav.extN Σ K (sideK p) ρ) t))
  where

open import tmp.GenRule Σ tyS cls vcls Side sideS sideK ⟦_⟧ˢ
open Trav Σ hiding ( T; ren; sub )

module Rules (RIx : ∀ {s} → Con Σ s → Set) (rl : ∀ {s} (c : Con Σ s) → RIx c → Rule c) where
  open Judgment _≅_ RIx rl

  castJ : ∀ {s Γ} {G : Ctx Γ} {t t′ : Tm Σ s Γ} {c c′ : ClM (cls s) Γ}
        → t ≡ t′ → c ≡ c′ → J G s t c → J G s t′ c′
  castJ refl refl d = d

  record TKit (Kt : Kit) : Set₁ where
    field
      syn    : Syntactic Kt
      _⊢ᵛ_∷_ : ∀ {Δ} → Ctx Δ → Kit.V Kt Δ → Tm Σ tyS Δ → Set
      toTm⊢  : ∀ {Δ} {D : Ctx Δ} {v A}   → D ⊢ᵛ v ∷ A → J D (vsort Σ) (Kit.toTm Kt v) (clOf vcls A)
      v0⊢    : ∀ {Δ} {D : Ctx Δ} {A}     → (D ▹ A) ⊢ᵛ Kit.v0 Kt ∷ ren vs A
      wkV⊢   : ∀ {Δ} {D : Ctx Δ} {v A B} → D ⊢ᵛ v ∷ A → (D ▹ B) ⊢ᵛ Kit.wkV Kt v ∷ ren vs A

  module Preserve {Kt : Kit} (TK : TKit Kt) where
    open TKit TK
    open Syntactic syn
    open Kit Kt
    open SynK Kt syn

    _⊢ᴱ_∶_ : ∀ {Γ Δ} → Ctx Δ → Env Kt Γ Δ → Ctx Γ → Set
    D ⊢ᴱ ρ ∶ G = ∀ {x A} → G ∋ x ∷ A → D ⊢ᵛ ρ x ∷ trav Kt ρ A

    private
      castᵛ : ∀ {Δ} {D : Ctx Δ} {v A B} → A ≡ B → D ⊢ᵛ v ∷ A → D ⊢ᵛ v ∷ B
      castᵛ refl d = d

    ext⊢ : ∀ {Γ Δ} {G : Ctx Γ} {D : Ctx Δ} {ρ : Env Kt Γ Δ} {A}
         → D ⊢ᴱ ρ ∶ G → (D ▹ trav Kt ρ A) ⊢ᴱ ext Kt ρ ∶ (G ▹ A)
    ext⊢ {ρ = ρ} {A = A} E here         = castᵛ (sym (trav-wk ρ A)) v0⊢
    ext⊢ {ρ = ρ} E (there {A = A′} p)  = castᵛ (sym (trav-wk ρ A′)) (wkV⊢ (E p))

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
    -- Classifiers and telescopes
    ------------------------------------------------------------------

    travCl : ∀ {Γ Δ} (m : Maybe (Sort Σ)) → Env Kt Γ Δ → ClM m Γ → ClM m Δ
    travCl nothing  ρ c = tt
    travCl (just s) ρ A = trav Kt ρ A

    cl-trav : ∀ {Ψ k Γ Δ} (ρ : Env Kt Γ Δ) (m : Maybe (Sort Σ)) (e : ClE m Ψ k) (θ : Asg Γ Ψ)
            → travCl m (extN Kt k ρ) (⟪ m ⟫ᶜ e θ) ≡ ⟪ m ⟫ᶜ e (θ ^ ρ)
    cl-trav ρ nothing  e θ = refl
    cl-trav ρ (just s) e θ = ⟪⟫-trav ρ e θ

    clOf-trav : ∀ {Γ Δ} (ρ : Env Kt Γ Δ) {m : Maybe (Sort Σ)} {s′} (e : m ≡ just s′) (A : Tm Σ s′ Γ)
              → travCl m ρ (subst (λ m′ → ClM m′ Γ) (sym e) A) ≡ subst (λ m′ → ClM m′ Δ) (sym e) (trav Kt ρ A)
    clOf-trav ρ refl A = refl

    ext-tel : ∀ {Ψ b Γ Δ} {G : Ctx Γ} {D : Ctx Δ} {ρ : Env Kt Γ Δ} (tel : Tele Ψ b) (θ : Asg Γ Ψ)
            → D ⊢ᴱ ρ ∶ G → extT D tel (θ ^ ρ) ⊢ᴱ extN Kt b ρ ∶ extT G tel θ
    ext-tel []ᵗ θ E = E
    ext-tel {D = D} {ρ = ρ} (_▸_ {k = k} tel A) θ E =
      subst (λ X → (extT D tel (θ ^ ρ) ▹ X) ⊢ᴱ ext Kt (extN Kt k ρ) ∶ (extT _ tel θ ▹ ⟪ A ⟫ θ))
            (⟪⟫-trav ρ A θ) (ext⊢ (ext-tel tel θ E))

    ≅-trav : ∀ {s Γ Δ} (ρ : Env Kt Γ Δ) {A B : Tm Σ s Γ} → A ≅ B → trav Kt ρ A ≅ trav Kt ρ B
    ≅-trav ρ {A} {B} c =
      subst (λ X → X ≅ trav Kt ρ B) (sym (trav≡sub ρ A))
        (subst (λ Y → sub (λ x → toTm (ρ x)) A ≅ Y) (sym (trav≡sub ρ B)) (≅-sub _ c))

    conv-trav : ∀ {Γ Δ} (m : Maybe (Sort Σ)) (ρ : Env Kt Γ Δ) {A B : ClM m Γ}
              → Conv m A B → Conv m (travCl m ρ A) (travCl m ρ B)
    conv-trav nothing  ρ ()
    conv-trav (just s) ρ c = ≅-trav ρ c

    ------------------------------------------------------------------
    -- ★ PRESERVATION: three cases, for every rule
    ------------------------------------------------------------------

    pres   : ∀ {s Γ Δ} {G : Ctx Γ} {D : Ctx Δ} {ρ : Env Kt Γ Δ} {t c}
           → D ⊢ᴱ ρ ∶ G → J G s t c → J D s (trav Kt ρ t) (travCl (cls s) ρ c)
    prems⊢ : ∀ {Ψ Γ Δ} {G : Ctx Γ} {D : Ctx Δ} {ρ : Env Kt Γ Δ} {qs : List (Prem Ψ)} {θ : Asg Γ Ψ}
           → D ⊢ᴱ ρ ∶ G → Prems G qs θ → Prems D qs (θ ^ ρ)

    pres {ρ = ρ} E (⊢var {A = A} p) = castJ refl (sym (clOf-trav ρ vcls A)) (toTm⊢ (E p))
    pres {s = s} {ρ = ρ} E (⊢conv d c) = ⊢conv (pres E d) (conv-trav (cls s) ρ c)
    pres {s = s} {D = D} {ρ = ρ} E (⊢node {c = c} {xs} {r = r} θ ps eq) =
      ⊢node {r = r} (θ ^ ρ) (subst (Prems D (prems (rl c r))) eqA (prems⊢ E ps))
            (trans (cong (travCl (cls s) ρ) eq)
                   (trans (cl-trav ρ (cls s) (concl (rl c r)) (asgF (fields Σ c) xs ++ᵃ θ))
                          (cong (⟪ cls s ⟫ᶜ (concl (rl c r))) eqA)))
      where
      eqA : (asgF (fields Σ c) xs ++ᵃ θ) ^ ρ ≡ asgF (fields Σ c) (travF Kt (fields Σ c) ρ xs) ++ᵃ (θ ^ ρ)
      eqA = trans (++-^ ρ (asgF (fields Σ c) xs) θ)
                  (cong (_++ᵃ (θ ^ ρ)) (sym (asgF-trav (fields Σ c) ρ xs)))

    prems⊢ E []ᵖ = []ᵖ
    prems⊢ {ρ = ρ} {θ = θ} E (_∷ᵖ_ {b = b} {tel = tel} {s = s} {e = e} {c = c} d ps) =
      castJ (⟪⟫-trav ρ e θ) (cl-trav ρ (cls s) c θ) (pres (ext-tel tel θ E) d) ∷ᵖ prems⊢ E ps
    prems⊢ {ρ = ρ} {θ = θ} E (_∷ᵉ_ {k = k} {e₁ = e₁} {e₂ = e₂} eq ps) =
      trans (sym (⟪⟫-trav ρ e₁ θ)) (trans (cong (trav Kt (extN Kt k ρ)) eq) (⟪⟫-trav ρ e₂ θ)) ∷ᵉ prems⊢ E ps
    prems⊢ {ρ = ρ} {θ = θ} E (_∷ˢ_ {p = p} {e = e} h ps) =
      subst (λ X → ⟦ p ⟧ˢ X) (⟪⟫-trav ρ e θ) (side-trav Kt p ρ h) ∷ˢ prems⊢ E ps

  ----------------------------------------------------------------------
  -- The two instances: weakening, then substitution on it
  ----------------------------------------------------------------------

  private
    cast∋ : ∀ {Γ} {G : Ctx Γ} {x A B} → A ≡ B → G ∋ x ∷ A → G ∋ x ∷ B
    cast∋ refl p = p

  renT : TKit renK
  renT = record { syn = renS ; _⊢ᵛ_∷_ = _∋_∷_ ; toTm⊢ = ⊢var ; v0⊢ = here ; wkV⊢ = there }

  wk⊢ᴱ : ∀ {Γ} {G : Ctx Γ} {B} → Preserve._⊢ᴱ_∶_ renT (G ▹ B) vs G
  wk⊢ᴱ {A = A} p = cast∋ (ren≡ vs A) (there p)

  ⊢wk : ∀ {s Γ} {G : Ctx Γ} {B t c} → J G s t c → J (G ▹ B) s (trav renK vs t) (Preserve.travCl renT (cls s) vs c)
  ⊢wk = Preserve.pres renT wk⊢ᴱ

  -- substitution: its values are terms of the variable sort, typed by J
  private
    wkJ : ∀ {Γ} {G : Ctx Γ} {B v A}
        → J G (vsort Σ) v (clOf vcls A) → J (G ▹ B) (vsort Σ) (ren vs v) (clOf vcls (ren vs A))
    wkJ {v = v} {A} d =
      castJ (sym (ren≡ vs v))
            (trans (Preserve.clOf-trav renT vs vcls A) (cong (λ X → clOf vcls X) (sym (ren≡ vs A))))
            (⊢wk d)

  subT : TKit subK
  subT = record { syn = subS ; _⊢ᵛ_∷_ = λ D v A → J D (vsort Σ) v (clOf vcls A)
                ; toTm⊢ = λ d → d ; v0⊢ = ⊢var here ; wkV⊢ = wkJ }

  ⊢sub : ∀ {s Γ Δ} {G : Ctx Γ} {D : Ctx Δ} {σ t c}
       → Preserve._⊢ᴱ_∶_ subT D σ G → J G s t c → J D s (sub σ t) (Preserve.travCl subT (cls s) σ c)
  ⊢sub = Preserve.pres subT
