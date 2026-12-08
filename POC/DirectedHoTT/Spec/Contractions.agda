-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — ★★★ THE KERNEL'S CONTRACTIONS, AS DATA
-- (SPIKE-GENERIC-SYNTAX §7.5, E0).
--
-- Each contraction reads as its rule, in THE SAME rule language as the
-- typing rules (`Spec/Rules`): its metavariables are bound by λ (a
-- variable under binders is a FUNCTION of them), its left side is its
-- head former's fields (the head is the index of its name), its right
-- side an expression, and its premises side conditions and relations.
-- A metavariable used deeper is weakened, and one applied to other
-- binders is substituted, so the right sides call no meta-function: the
-- one partial function, `pwBody`, is a premise on its GRAPH, its value a
-- metavariable of the rule's own (`pwShift` is then that metavariable at
-- the diagonal, `B 𝑣₁ 𝑣₁`).  `Spec/ContractionsR` checks they are the
-- kernel's `_⊳_`, rule for rule, in both directions.
--
-- ★ Signature-free: δ (a reference unfolds to its body) reads the
--   definition signature, so it is primitive, as `⊢ref` is for typing.
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module DirectedHoTT.Spec.Contractions where
open import DirectedHoTT.Prelude using ( _≡_; refl; _×_; _,_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind using ( Tm; _⋯_; fields )
open import DirectedHoTT.Spec.Syntax using ( KBSig; Srt; KCon )
open Srt
open KCon
open import DirectedHoTT.Spec.Rules

------------------------------------------------------------------------
-- 1. A contraction
------------------------------------------------------------------------

record Contr {s : Srt} (c : KCon s) : Set where
  constructor contr
  field
    metas : List Meta
    lhs   : ExF metas zero (fields KBSig c)    -- the head's fields
    rhs   : Ex metas s zero
    sides : List (Prem metas)
open Contr public

-- the premises hold: a contraction has side conditions and relations,
-- never a judgement or an equation
SidesOK : ∀ {Ψ Γ} → List (Prem Ψ) → Asg Γ Ψ → Set
SidesOK []                    θ = ⊤
SidesOK (side p e ∷ ps)       θ = ⟦ p ⟧ˢ (⟪ e ⟫ θ) × SidesOK ps θ
SidesOK (rel r e₁ e₂ ∷ ps)    θ = ⟦ r ⟧ʳ (⟪ e₁ ⟫ θ) (⟪ e₂ ⟫ θ) × SidesOK ps θ
SidesOK (prem _ _ _ _ _ ∷ ps) θ = ⊥
SidesOK (_≐_ _ _ ∷ ps)        θ = ⊥

------------------------------------------------------------------------
-- 2. Notation: contractions read as rules (the formers and binders are
--    the typing rules', `RuleNotation`)
------------------------------------------------------------------------

module ContrNotation where
  open RuleNotation public

  infix 4 _⟼_ _⟼_∣_
  record CBody (Ψ : List Meta) {s : Srt} (c : KCon s) : Set where
    constructor _⟼_∣_
    field
      blhs   : ExF Ψ zero (fields KBSig c)
      brhs   : Ex Ψ s zero
      bsides : List (Prem Ψ)

  _⟼_ : ∀ {Ψ s} {c : KCon s} → ExF Ψ zero (fields KBSig c) → Ex Ψ s zero → CBody Ψ c
  l ⟼ r = l ⟼ r ∣ []

  contrΛ : ∀ {s} {c : KCon s} (ms : List Meta) → Binds ms ms (CBody ms c) → Contr c
  contrΛ ms f = contr ms (CBody.blhs b) (CBody.brhs b) (CBody.bsides b)
    where b = inst ms (λ p → p) f

  -- the side conditions
  isStkA isStkC : ∀ {Ψ} → Ex Ψ tm 0 → Prem Ψ
  isStkA e = side stkA e
  isStkC e = side stkC e

  -- `B` is the pointwise body of `C` (¹: both under one binder of `C`'s
  -- own, as `_≐¹_`)
  infix 6 _isPwBodyOf_ _isPwBodyOf¹_
  _isPwBodyOf_ : ∀ {Ψ} → Ex Ψ tm 1 → Ex Ψ tm 0 → Prem Ψ
  B isPwBodyOf C = rel (pwBodyOf 0) C B
  _isPwBodyOf¹_ : ∀ {Ψ} → Ex Ψ tm 2 → Ex Ψ tm 1 → Prem Ψ
  B isPwBodyOf¹ C = rel (pwBodyOf 1) C B

open ContrNotation

------------------------------------------------------------------------
-- 4. ★ THE CONTRACTIONS, by head
------------------------------------------------------------------------

data CIx : ∀ {s} → KCon s → Set where
  -- terms
  c-β                                         : CIx `app
  c-βfst                                      : CIx `fst
  c-βsnd                                      : CIx `snd
  c-ordtr-z c-ordtr-szz c-ordtr-ssz c-ordtr-szs c-ordtr-sss : CIx `ordtr
  c-tr-J-base c-tr-J-Σ c-tr-J-Unit c-tr-J-Id c-tr-J-IMu c-tr-J-Fin
    c-tr-taut c-tr-J-Hom c-tr-pw              : CIx `tr
  c-hrefl-pw c-hrefl-Nat-z c-hrefl-Nat-s      : CIx `hrefl
  c-ap-J                                      : CIx `ap
  c-jsub-refl                                 : CIx `jsub
  c-natrec-zero c-natrec-suc                  : CIx `natrec
  c-ι                                         : CIx `ielim
  c-dpay-ι c-dpay-σ c-dpay-ρ                  : CIx `dpay
  c-dih-ι c-dih-σ c-dih-ρ                     : CIx `dih
  c-fcase-z c-fcase-s                         : CIx `fcase
  c-psplit-β                                  : CIx `psplit
  -- types
  c-El-⌜base⌝ c-El-⌜Π⌝ c-El-⌜Σ⌝ c-El-⌜Hom⌝ c-El-⌜Id⌝ c-El-⌜Nat⌝ c-El-⌜IMu⌝
    c-El-⌜Fin⌝ c-El-⌜Unit⌝                    : CIx `El
  c-DIh-ι c-DIh-σ c-DIh-ρ                     : CIx `DIh
  c-Hom-Nat-z c-Hom-Nat-sz c-Hom-Nat-ss c-Hom-U c-Hom-Π : CIx `Hom

contraction : ∀ {s} {c : KCon s} → CIx c → Contr c
-- β, and the projections of a pair
contraction c-β    = contrΛ (tm¹ ∷ tm⁰ ∷ []) λ t u → (lam (t 𝑣₀) ,ᶠ u ,ᶠ ⟨⟩) ⟼ t u
contraction c-βfst = contrΛ (tm⁰ ∷ tm⁰ ∷ []) λ a b → (pair a b ,ᶠ ⟨⟩) ⟼ a
contraction c-βsnd = contrΛ (tm⁰ ∷ tm⁰ ∷ []) λ a b → (pair a b ,ᶠ ⟨⟩) ⟼ b
-- transport along the order, by its endpoints
contraction c-ordtr-z   = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ t u p q →
  (nzero ,ᶠ t ,ᶠ u ,ᶠ p ,ᶠ q ,ᶠ ⟨⟩) ⟼ unit
contraction c-ordtr-szz = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ a p q →
  (nsuc a ,ᶠ nzero ,ᶠ nzero ,ᶠ p ,ᶠ q ,ᶠ ⟨⟩) ⟼ p
contraction c-ordtr-ssz = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ a t p q →
  (nsuc a ,ᶠ nsuc t ,ᶠ nzero ,ᶠ p ,ᶠ q ,ᶠ ⟨⟩) ⟼ q
contraction c-ordtr-szs = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ a u p q →
  (nsuc a ,ᶠ nzero ,ᶠ nsuc u ,ᶠ p ,ᶠ q ,ᶠ ⟨⟩) ⟼ absurd (⌜Hom⌝ ⌜Nat⌝ a u) p
contraction c-ordtr-sss = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ a t u p q →
  (nsuc a ,ᶠ nsuc t ,ᶠ nsuc u ,ᶠ p ,ᶠ q ,ᶠ ⟨⟩) ⟼ ordtr a t u p q
-- J at the stable codes: transport along a reflexivity is the identity
contraction c-tr-J-base = contrΛ (tm¹ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ []) λ c a m s e →
  (⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) (m 𝑣₀) ,ᶠ hrefl ⌜base⌝ s ,ᶠ e ,ᶠ ⟨⟩) ⟼ e
contraction c-tr-J-Σ = contrΛ (tm¹ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ []) λ c a m c₁ c₂ s e →
  (⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) (m 𝑣₀) ,ᶠ hrefl (⌜Σ⌝ c₁ (c₂ 𝑣₀)) s ,ᶠ e ,ᶠ ⟨⟩) ⟼ e
contraction c-tr-J-Unit = contrΛ (tm¹ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ []) λ c a m s e →
  (⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) (m 𝑣₀) ,ᶠ hrefl ⌜Unit⌝ s ,ᶠ e ,ᶠ ⟨⟩) ⟼ e
contraction c-tr-J-Id = contrΛ (tm¹ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ c a m c₁ a₁ b₁ s e →
  (⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) (m 𝑣₀) ,ᶠ hrefl (⌜Id⌝ c₁ a₁ b₁) s ,ᶠ e ,ᶠ ⟨⟩) ⟼ e
contraction c-tr-J-IMu = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm¹ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ []) λ I D i c a m s e →
  (⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) (m 𝑣₀) ,ᶠ hrefl (⌜IMu⌝ I D i) s ,ᶠ e ,ᶠ ⟨⟩) ⟼ e
contraction c-tr-J-Fin = contrΛ (tm⁰ ∷ tm¹ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ []) λ n c a m s e →
  (⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) (m 𝑣₀) ,ᶠ hrefl (⌜Fin⌝ n) s ,ᶠ e ,ᶠ ⟨⟩) ⟼ e
-- directed univalence: transport at the tautological motive is application
contraction c-tr-taut = contrΛ (tm¹ ∷ tm⁰ ∷ []) λ f e →
  (𝑣₀ ,ᶠ lam (f 𝑣₀) ,ᶠ e ,ᶠ ⟨⟩) ⟼ app (lam (f 𝑣₀)) e
-- J along a hom over a stable code (its key is the CODE's J-ability)
contraction c-tr-J-Hom = contrΛ (tm¹ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ c a m c₁ a₁ b₁ s e →
  (⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) (m 𝑣₀) ,ᶠ hrefl (⌜Hom⌝ c₁ a₁ b₁) s ,ᶠ e ,ᶠ ⟨⟩) ⟼ e ∣ isStkA c₁ ∷ []
-- pointwise transport: the value at x is the inner transport of e·x
contraction c-tr-pw = contrΛ (tm¹ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm² ∷ []) λ c a f e B →
  (⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) 𝑣₀ ,ᶠ lam (f 𝑣₀) ,ᶠ e ,ᶠ ⟨⟩)
    ⟼ lam (tr (⌜Hom⌝ (B 𝑣₁ 𝑣₁) (app (a 𝑣₁) 𝑣₁) 𝑣₀) (f 𝑣₀) (app e 𝑣₀))
    ∣ B 𝑣₁ 𝑣₀ isPwBodyOf¹ c 𝑣₀ ∷ []
-- reflexivity at a pw-able code unfolds pointwise; at the order it computes
contraction c-hrefl-pw = contrΛ (tm⁰ ∷ tm⁰ ∷ tm¹ ∷ []) λ C s B →
  (C ,ᶠ s ,ᶠ ⟨⟩) ⟼ lam (hrefl (B 𝑣₀) (app s 𝑣₀)) ∣ B 𝑣₀ isPwBodyOf C ∷ []
contraction c-hrefl-Nat-z = contrΛ [] ((⌜Nat⌝ ,ᶠ nzero ,ᶠ ⟨⟩) ⟼ unit)
contraction c-hrefl-Nat-s = contrΛ (tm⁰ ∷ []) λ m → (⌜Nat⌝ ,ᶠ nsuc m ,ᶠ ⟨⟩) ⟼ hrefl ⌜Nat⌝ m
-- ap along a reflexivity at a stable code
contraction c-ap-J = contrΛ (tm⁰ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ []) λ cB b c₁ s →
  (cB ,ᶠ b 𝑣₀ ,ᶠ hrefl c₁ s ,ᶠ ⟨⟩) ⟼ hrefl cB (b s) ∣ isStkC c₁ ∷ []
contraction c-jsub-refl = contrΛ (tm¹ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ d c s e →
  (d 𝑣₀ ,ᶠ idrefl c s ,ᶠ e ,ᶠ ⟨⟩) ⟼ e
-- natural-number recursion: ONE simultaneous substitution in the step
contraction c-natrec-zero = contrΛ (tm⁰ ∷ tm² ∷ []) λ z s →
  (z ,ᶠ s 𝑣₁ 𝑣₀ ,ᶠ nzero ,ᶠ ⟨⟩) ⟼ z
contraction c-natrec-suc = contrΛ (tm⁰ ∷ tm² ∷ tm⁰ ∷ []) λ z s n →
  (z ,ᶠ s 𝑣₁ 𝑣₀ ,ᶠ nsuc n ,ᶠ ⟨⟩) ⟼ s n (natrec z (s 𝑣₁ 𝑣₀) n)
-- the indexed eliminator at a constructor, and its payload and hypotheses
contraction c-ι = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ D i e p →
  (D ,ᶠ i ,ᶠ e ,ᶠ con p ,ᶠ ⟨⟩) ⟼ app (app (app e i) p) (dih D e (app D i) p)
contraction c-dpay-ι = contrΛ (tm⁰ ∷ tm⁰ ∷ []) λ I D → (I ,ᶠ D ,ᶠ dι ,ᶠ ⟨⟩) ⟼ ⌜Unit⌝
contraction c-dpay-σ = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ I D S f →
  (I ,ᶠ D ,ᶠ dσ S f ,ᶠ ⟨⟩) ⟼ ⌜Σ⌝ S (dpay I D (app f 𝑣₀))
contraction c-dpay-ρ = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ I D j C →
  (I ,ᶠ D ,ᶠ dρ j C ,ᶠ ⟨⟩) ⟼ ⌜Σ⌝ (⌜IMu⌝ I D j) (dpay I D C)
contraction c-dih-ι = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ D e p → (D ,ᶠ e ,ᶠ dι ,ᶠ p ,ᶠ ⟨⟩) ⟼ unit
contraction c-dih-σ = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ D e S f p →
  (D ,ᶠ e ,ᶠ dσ S f ,ᶠ p ,ᶠ ⟨⟩) ⟼ dih D e (app f (fst p)) (snd p)
contraction c-dih-ρ = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ D e j C p →
  (D ,ᶠ e ,ᶠ dρ j C ,ᶠ p ,ᶠ ⟨⟩) ⟼ pair (ielim D j e (fst p)) (dih D e C (snd p))
-- tags and Σ-induction
contraction c-fcase-z = contrΛ (tm⁰ ∷ tm¹ ∷ []) λ a b → (fzero ,ᶠ a ,ᶠ b 𝑣₀ ,ᶠ ⟨⟩) ⟼ a
contraction c-fcase-s = contrΛ (tm⁰ ∷ tm⁰ ∷ tm¹ ∷ []) λ t a b → (fsuc t ,ᶠ a ,ᶠ b 𝑣₀ ,ᶠ ⟨⟩) ⟼ b t
contraction c-psplit-β = contrΛ (tm² ∷ tm⁰ ∷ tm⁰ ∷ []) λ b x y → (b 𝑣₁ 𝑣₀ ,ᶠ pair x y ,ᶠ ⟨⟩) ⟼ b x y
-- the codes decode
contraction c-El-⌜base⌝ = contrΛ [] ((⌜base⌝ ,ᶠ ⟨⟩) ⟼ base)
contraction c-El-⌜Π⌝    = contrΛ (tm⁰ ∷ tm¹ ∷ []) λ c d → (⌜Π⌝ c (d 𝑣₀) ,ᶠ ⟨⟩) ⟼ Π (El c) (El (d 𝑣₀))
contraction c-El-⌜Σ⌝    = contrΛ (tm⁰ ∷ tm¹ ∷ []) λ c d → (⌜Σ⌝ c (d 𝑣₀) ,ᶠ ⟨⟩) ⟼ Σ' (El c) (El (d 𝑣₀))
contraction c-El-⌜Hom⌝  = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ c a b → (⌜Hom⌝ c a b ,ᶠ ⟨⟩) ⟼ Hom (El c) a b
contraction c-El-⌜Id⌝   = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ c a b → (⌜Id⌝ c a b ,ᶠ ⟨⟩) ⟼ Id (El c) a b
contraction c-El-⌜Nat⌝  = contrΛ [] ((⌜Nat⌝ ,ᶠ ⟨⟩) ⟼ Nat)
contraction c-El-⌜IMu⌝  = contrΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ I D i → (⌜IMu⌝ I D i ,ᶠ ⟨⟩) ⟼ IMu I D i
contraction c-El-⌜Fin⌝  = contrΛ (tm⁰ ∷ []) λ n → (⌜Fin⌝ n ,ᶠ ⟨⟩) ⟼ Fin n
contraction c-El-⌜Unit⌝ = contrΛ [] ((⌜Unit⌝ ,ᶠ ⟨⟩) ⟼ Unit)
-- the hypotheses' type computes on the telescope head
contraction c-DIh-ι = contrΛ (tm⁰ ∷ ty² ∷ tm⁰ ∷ []) λ D M p → (D ,ᶠ M 𝑣₁ 𝑣₀ ,ᶠ dι ,ᶠ p ,ᶠ ⟨⟩) ⟼ Unit
contraction c-DIh-σ = contrΛ (tm⁰ ∷ ty² ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ D M S f p →
  (D ,ᶠ M 𝑣₁ 𝑣₀ ,ᶠ dσ S f ,ᶠ p ,ᶠ ⟨⟩) ⟼ DIh D (M 𝑣₁ 𝑣₀) (app f (fst p)) (snd p)
contraction c-DIh-ρ = contrΛ (tm⁰ ∷ ty² ∷ tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ D M j C p →
  (D ,ᶠ M 𝑣₁ 𝑣₀ ,ᶠ dρ j C ,ᶠ p ,ᶠ ⟨⟩) ⟼ Σ' (M j (fst p)) (DIh D (M 𝑣₁ 𝑣₀) C (snd p))
-- the order computes; homs in U and in Π are functions
contraction c-Hom-Nat-z  = contrΛ (tm⁰ ∷ []) λ n → (Nat ,ᶠ nzero ,ᶠ n ,ᶠ ⟨⟩) ⟼ Unit
contraction c-Hom-Nat-sz = contrΛ (tm⁰ ∷ []) λ m → (Nat ,ᶠ nsuc m ,ᶠ nzero ,ᶠ ⟨⟩) ⟼ base
contraction c-Hom-Nat-ss = contrΛ (tm⁰ ∷ tm⁰ ∷ []) λ m n → (Nat ,ᶠ nsuc m ,ᶠ nsuc n ,ᶠ ⟨⟩) ⟼ Hom Nat m n
contraction c-Hom-U = contrΛ (tm⁰ ∷ tm⁰ ∷ []) λ c d → (U ,ᶠ c ,ᶠ d ,ᶠ ⟨⟩) ⟼ Π (El c) (El d)
contraction c-Hom-Π = contrΛ (ty⁰ ∷ ty¹ ∷ tm⁰ ∷ tm⁰ ∷ []) λ A B f g →
  (Π A (B 𝑣₀) ,ᶠ f ,ᶠ g ,ᶠ ⟨⟩) ⟼ Π A (Hom (B 𝑣₀) (app f 𝑣₀) (app g 𝑣₀))
