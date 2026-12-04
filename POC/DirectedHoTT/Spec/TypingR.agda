-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — ★★★ THE KERNEL'S TYPING, READ FROM ITS RULES
-- (SPIKE-GENERIC-SYNTAX S10, stage A3: THE GATE).
--
-- `Spec/Rule`'s one judgment over `Spec/Rules`' rule data, at the kernel's
-- conversion, with `⊢ref` as the one primitive rule (it reads the
-- definition signature, which no rule expression states).
--
-- ★ THE GATE: every constructor of `Spec/Typing`, at EXACTLY its type
--   there (copied, binder for binder), is `⊢node θ premises refl`: the
--   rules as data ARE the kernel's rules, definitionally.  Each smart
--   constructor below takes its premises in `Spec/Typing`'s order.
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Syntax using ( Defs )
module DirectedHoTT.Spec.TypingR (𝒮 : Defs) (n : ℕ) where
open import DirectedHoTT.Prelude using ( _≡_; refl )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind using ( Tm )
open import DirectedHoTT.Spec.Syntax
  using ( KBSig; Srt; RTy; base; U; Π; Σ'; El; Hom; RTm; var; lam; app; pair; fst; snd; absurd; ordtr; ⌜base⌝; ⌜Π⌝; ⌜Σ⌝; ⌜Hom⌝; hrefl; tr; ap; Id; ⌜Id⌝; idrefl; jsub; Unit; Nat; unit; nzero; nsuc; natrec; ⌜Nat⌝; ⌜Unit⌝; subTy; subTm; renTm; εwkTy; IMu; Desc; DIh; Fin; ⌜IMu⌝; ⌜Fin⌝; con; ielim; dι; dσ; dρ; dpay; dih; fzero; fsuc; fcase; fcase0; psplit; ref; _<ˢ_ )
open Srt
open import DirectedHoTT.Spec.Variance using ( 𝔹; false; true; occTm; flat?; NoNatC )
open import DirectedHoTT.Spec.Base
  using ( Ctx; ◇; _▹_; ⌊_⌋; _∋_∷_; single; nrs; pairS; fsucS; iinst; DescF; MethTy )
open import DirectedHoTT.Spec.Reduction 𝒮 using ( _≅_; _≅ᵀ_ )
open import DirectedHoTT.Spec.Rules
  using ( kcls; RIx; rules; tr-U; tr-Hom; module Judgment; ClM; Asg; []; _∷ᵃ_ )

-- the kernel's conversion, at each sort
_≅ᴷ_ : ∀ {s Γ} → Tm KBSig s Γ → Tm KBSig s Γ → Set
_≅ᴷ_ {ty} = _≅ᵀ_
_≅ᴷ_ {tm} = _≅_

-- ★ the PRIMITIVE rule: a reference is typed by its declaration, among the
--   first n names (Ford form: every index a variable)
data Prim (G : Ctx) : (s : Srt) → Tm KBSig s ⌊ G ⌋ → ClM (kcls s) ⌊ G ⌋ → Set where
  pref : ∀ {d t A} → d <ˢ n → t ≡ ref d → A ≡ εwkTy (Defs.type 𝒮 d) → Prim G tm t A

open Judgment _≅ᴷ_ RIx rules Prim public hiding ( ⊢var; ⊢conv )

------------------------------------------------------------------------
-- The judgment forms, as `Spec/Typing` writes them
------------------------------------------------------------------------

infix 3 _⊢_∷_ _⊢ty_
_⊢_∷_ : (Γ : Ctx) → RTm ⌊ Γ ⌋ → RTy ⌊ Γ ⌋ → Set
Γ ⊢ t ∷ A = J Γ tm t A

_⊢ty_ : (Γ : Ctx) → RTy ⌊ Γ ⌋ → Set
Γ ⊢ty A = J Γ ty A tt

motCtx : (Γ : Ctx) → RTm ⌊ Γ ⌋ → RTm ⌊ Γ ⌋ → Ctx
motCtx Γ I D = (Γ ▹ El I) ▹ IMu (renTm vs I) (renTm vs D) (var vz)

------------------------------------------------------------------------
-- ★ THE GATE: `Spec/Typing`'s constructors, each at its exact type
------------------------------------------------------------------------

⊢var  : ∀ {Γ x A}     → Γ ∋ x ∷ A → Γ ⊢ var x ∷ A
⊢var x = J.⊢var x

⊢lam  : ∀ {Γ A B t}   → Γ ⊢ty A → (Γ ▹ A) ⊢ t ∷ B → Γ ⊢ lam t ∷ Π A B
⊢lam {A = A} {B} a t = ⊢node (A ∷ᵃ B ∷ᵃ []) (a ∷ᵖ⁰ t ∷ᵖ¹ []ᵖ) refl

⊢app  : ∀ {Γ A B t u} → Γ ⊢ t ∷ Π A B → Γ ⊢ u ∷ A →
                        Γ ⊢ app t u ∷ subTy (single u) B
⊢app {A = A} {B} t u = ⊢node (A ∷ᵃ B ∷ᵃ []) (t ∷ᵖ⁰ u ∷ᵖ⁰ []ᵖ) refl

⊢pair : ∀ {Γ A B a b} → (Γ ▹ A) ⊢ty B →
                        Γ ⊢ a ∷ A → Γ ⊢ b ∷ subTy (single a) B →
                        Γ ⊢ pair a b ∷ Σ' A B
⊢pair {A = A} {B} bB a b = ⊢node (A ∷ᵃ B ∷ᵃ []) (bB ∷ᵖ¹ a ∷ᵖ⁰ b ∷ᵖ⁰ []ᵖ) refl

⊢absurd : ∀ {Γ c e} → Γ ⊢ c ∷ U → Γ ⊢ e ∷ base → Γ ⊢ absurd c e ∷ El c
⊢absurd c e = ⊢node [] (c ∷ᵖ⁰ e ∷ᵖ⁰ []ᵖ) refl

⊢ordtr : ∀ {Γ a t u p q} →
         Γ ⊢ a ∷ Nat → Γ ⊢ t ∷ Nat → Γ ⊢ u ∷ Nat →
         Γ ⊢ p ∷ Hom Nat a t → Γ ⊢ q ∷ Hom Nat t u →
         Γ ⊢ ordtr a t u p q ∷ Hom Nat a u
⊢ordtr a t u p q = ⊢node [] (a ∷ᵖ⁰ t ∷ᵖ⁰ u ∷ᵖ⁰ p ∷ᵖ⁰ q ∷ᵖ⁰ []ᵖ) refl

⊢fst  : ∀ {Γ A B p}   → Γ ⊢ p ∷ Σ' A B → Γ ⊢ fst p ∷ A
⊢fst {A = A} {B} p = ⊢node (A ∷ᵃ B ∷ᵃ []) (p ∷ᵖ⁰ []ᵖ) refl

⊢snd  : ∀ {Γ A B p}   → Γ ⊢ p ∷ Σ' A B →
                        Γ ⊢ snd p ∷ subTy (single (fst p)) B
⊢snd {A = A} {B} p = ⊢node (A ∷ᵃ B ∷ᵃ []) (p ∷ᵖ⁰ []ᵖ) refl

⊢⌜base⌝ : ∀ {Γ}       → Γ ⊢ ⌜base⌝ ∷ U
⊢⌜base⌝ = ⊢node [] []ᵖ refl

⊢⌜Π⌝  : ∀ {Γ c d}     → Γ ⊢ c ∷ U → (Γ ▹ El c) ⊢ d ∷ U → Γ ⊢ ⌜Π⌝ c d ∷ U
⊢⌜Π⌝ c d = ⊢node [] (c ∷ᵖ⁰ d ∷ᵖ¹ []ᵖ) refl

⊢⌜Σ⌝  : ∀ {Γ c d}     → Γ ⊢ c ∷ U → (Γ ▹ El c) ⊢ d ∷ U → Γ ⊢ ⌜Σ⌝ c d ∷ U
⊢⌜Σ⌝ c d = ⊢node [] (c ∷ᵖ⁰ d ∷ᵖ¹ []ᵖ) refl

⊢⌜Hom⌝ : ∀ {Γ c a b}  → Γ ⊢ c ∷ U → Γ ⊢ a ∷ El c → Γ ⊢ b ∷ El c →
                        Γ ⊢ ⌜Hom⌝ c a b ∷ U
⊢⌜Hom⌝ c a b = ⊢node [] (c ∷ᵖ⁰ a ∷ᵖ⁰ b ∷ᵖ⁰ []ᵖ) refl

⊢hrefl : ∀ {Γ c t}    → Γ ⊢ c ∷ U → Γ ⊢ t ∷ El c →
                        Γ ⊢ hrefl c t ∷ Hom (El c) t t
⊢hrefl c t = ⊢node [] (c ∷ᵖ⁰ t ∷ᵖ⁰ []ᵖ) refl

⊢trU  : ∀ {Γ p e t u} →
        Γ ⊢ t ∷ U → Γ ⊢ u ∷ U →
        Γ ⊢ p ∷ Hom U t u → Γ ⊢ e ∷ El t →
        Γ ⊢ tr (var vz) p e ∷ El u
⊢trU {t = t} {u} dt du p e =
  ⊢node {r = tr-U} (t ∷ᵃ u ∷ᵃ []) (refl ∷ᵉ dt ∷ᵖ⁰ du ∷ᵖ⁰ p ∷ᵖ⁰ e ∷ᵖ⁰ []ᵖ) refl

⊢tr   : ∀ {Γ A c a p e t u} →
        (Γ ▹ A) ⊢ c ∷ U → (Γ ▹ A) ⊢ a ∷ El c →
        (Γ ▹ A) ⊢ var vz ∷ El c →
        NoNatC c →
        occTm vz c ≡ false → occTm vz a ≡ false →
        Γ ⊢ t ∷ A → Γ ⊢ u ∷ A →
        Γ ⊢ p ∷ Hom A t u →
        Γ ⊢ e ∷ El (subTm (single t) (⌜Hom⌝ c a (var vz))) →
        Γ ⊢ tr (⌜Hom⌝ c a (var vz)) p e
          ∷ El (subTm (single u) (⌜Hom⌝ c a (var vz)))
⊢tr {A = A} {c} {a} {t = t} {u} dc da dv nn oc oa dt du p e =
  ⊢node {r = tr-Hom} (A ∷ᵃ c ∷ᵃ a ∷ᵃ t ∷ᵃ u ∷ᵃ [])
    (refl ∷ᵉ dc ∷ᵖ¹ da ∷ᵖ¹ dv ∷ᵖ¹ nn ∷ˢ oc ∷ˢ oa ∷ˢ dt ∷ᵖ⁰ du ∷ᵖ⁰ p ∷ᵖ⁰ e ∷ᵖ⁰ []ᵖ) refl

⊢ap   : ∀ {Γ cA cB b p t u} →
        Γ ⊢ cA ∷ U → flat? cA ≡ true →
        Γ ⊢ cB ∷ U →
        (Γ ▹ El cA) ⊢ b ∷ El (renTm vs cB) →
        Γ ⊢ t ∷ El cA → Γ ⊢ u ∷ El cA →
        Γ ⊢ p ∷ Hom (El cA) t u →
        Γ ⊢ ap cB b p ∷ Hom (El cB) (subTm (single t) b) (subTm (single u) b)
⊢ap {cA = cA} {t = t} {u} dA fl dB b dt du p =
  ⊢node (cA ∷ᵃ t ∷ᵃ u ∷ᵃ []) (dA ∷ᵖ⁰ fl ∷ˢ dB ∷ᵖ⁰ b ∷ᵖ¹ dt ∷ᵖ⁰ du ∷ᵖ⁰ p ∷ᵖ⁰ []ᵖ) refl

⊢⌜Id⌝ : ∀ {Γ c a b}   → Γ ⊢ c ∷ U → Γ ⊢ a ∷ El c → Γ ⊢ b ∷ El c →
                        Γ ⊢ ⌜Id⌝ c a b ∷ U
⊢⌜Id⌝ c a b = ⊢node [] (c ∷ᵖ⁰ a ∷ᵖ⁰ b ∷ᵖ⁰ []ᵖ) refl

⊢⌜Nat⌝  : ∀ {Γ} → Γ ⊢ ⌜Nat⌝ {⌊ Γ ⌋} ∷ U
⊢⌜Nat⌝ = ⊢node [] []ᵖ refl

⊢⌜IMu⌝  : ∀ {Γ I D i} → Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → Γ ⊢ i ∷ El I → Γ ⊢ ⌜IMu⌝ I D i ∷ U
⊢⌜IMu⌝ I D i = ⊢node [] (I ∷ᵖ⁰ D ∷ᵖ⁰ i ∷ᵖ⁰ []ᵖ) refl

⊢⌜Fin⌝  : ∀ {Γ n} → Γ ⊢ n ∷ Nat → Γ ⊢ ⌜Fin⌝ n ∷ U
⊢⌜Fin⌝ n = ⊢node [] (n ∷ᵖ⁰ []ᵖ) refl

⊢⌜Unit⌝ : ∀ {Γ} → Γ ⊢ ⌜Unit⌝ {⌊ Γ ⌋} ∷ U
⊢⌜Unit⌝ = ⊢node [] []ᵖ refl

⊢idrefl : ∀ {Γ c t}   → Γ ⊢ c ∷ U → Γ ⊢ t ∷ El c →
                        Γ ⊢ idrefl c t ∷ Id (El c) t t
⊢idrefl c t = ⊢node [] (c ∷ᵖ⁰ t ∷ᵖ⁰ []ᵖ) refl

⊢jsub : ∀ {Γ A d t u p e} →
        (Γ ▹ A) ⊢ d ∷ U →
        Γ ⊢ t ∷ A → Γ ⊢ u ∷ A →
        Γ ⊢ p ∷ Id A t u →
        Γ ⊢ e ∷ El (subTm (single t) d) →
        Γ ⊢ jsub d p e ∷ El (subTm (single u) d)
⊢jsub {A = A} {t = t} {u} d dt du p e =
  ⊢node (A ∷ᵃ t ∷ᵃ u ∷ᵃ []) (d ∷ᵖ¹ dt ∷ᵖ⁰ du ∷ᵖ⁰ p ∷ᵖ⁰ e ∷ᵖ⁰ []ᵖ) refl

⊢unit   : ∀ {Γ}     → Γ ⊢ unit ∷ Unit
⊢unit = ⊢node [] []ᵖ refl

⊢nzero  : ∀ {Γ}     → Γ ⊢ nzero ∷ Nat
⊢nzero = ⊢node [] []ᵖ refl

⊢nsuc   : ∀ {Γ n}   → Γ ⊢ n ∷ Nat → Γ ⊢ nsuc n ∷ Nat
⊢nsuc n = ⊢node [] (n ∷ᵖ⁰ []ᵖ) refl

⊢natrec : ∀ {Γ M z s n} →
          (Γ ▹ Nat) ⊢ty M →
          Γ ⊢ z ∷ subTy (single nzero) M →
          ((Γ ▹ Nat) ▹ M) ⊢ s ∷ subTy nrs M →
          Γ ⊢ n ∷ Nat →
          Γ ⊢ natrec z s n ∷ subTy (single n) M
⊢natrec {M = M} m z s n = ⊢node (M ∷ᵃ []) (m ∷ᵖ¹ z ∷ᵖ⁰ s ∷ᵖ² n ∷ᵖ⁰ []ᵖ) refl

⊢dι   : ∀ {Γ I} → Γ ⊢ I ∷ U → Γ ⊢ dι ∷ Desc I
⊢dι {I = I} dI = ⊢node (I ∷ᵃ []) (dI ∷ᵖ⁰ []ᵖ) refl

⊢dσ   : ∀ {Γ I S f} → Γ ⊢ I ∷ U → Γ ⊢ S ∷ U →
        Γ ⊢ f ∷ Π (El S) (Desc (renTm vs I)) → Γ ⊢ dσ S f ∷ Desc I
⊢dσ {I = I} dI S f = ⊢node (I ∷ᵃ []) (dI ∷ᵖ⁰ S ∷ᵖ⁰ f ∷ᵖ⁰ []ᵖ) refl

⊢dρ   : ∀ {Γ I j C} → Γ ⊢ I ∷ U → Γ ⊢ j ∷ El I → Γ ⊢ C ∷ Desc I → Γ ⊢ dρ j C ∷ Desc I
⊢dρ {I = I} dI j C = ⊢node (I ∷ᵃ []) (dI ∷ᵖ⁰ j ∷ᵖ⁰ C ∷ᵖ⁰ []ᵖ) refl

⊢dpay : ∀ {Γ I D C} → Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → Γ ⊢ C ∷ Desc I →
        Γ ⊢ dpay I D C ∷ U
⊢dpay I D C = ⊢node [] (I ∷ᵖ⁰ D ∷ᵖ⁰ C ∷ᵖ⁰ []ᵖ) refl

⊢con  : ∀ {Γ I D i p} → Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → Γ ⊢ i ∷ El I →
        Γ ⊢ p ∷ El (dpay I D (app D i)) → Γ ⊢ con p ∷ IMu I D i
⊢con {I = I} {D} {i} dI dD di p = ⊢node (I ∷ᵃ D ∷ᵃ i ∷ᵃ []) (dI ∷ᵖ⁰ dD ∷ᵖ⁰ di ∷ᵖ⁰ p ∷ᵖ⁰ []ᵖ) refl

⊢dih  : ∀ {Γ I D M e C p} →
        Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → motCtx Γ I D ⊢ty M → Γ ⊢ e ∷ MethTy I D M →
        Γ ⊢ C ∷ Desc I → Γ ⊢ p ∷ El (dpay I D C) →
        Γ ⊢ dih D e C p ∷ DIh D M C p
⊢dih {I = I} {M = M} dI dD dM e C p =
  ⊢node (I ∷ᵃ M ∷ᵃ []) (dI ∷ᵖ⁰ dD ∷ᵖ⁰ dM ∷ᵖ² e ∷ᵖ⁰ C ∷ᵖ⁰ p ∷ᵖ⁰ []ᵖ) refl

⊢ielim : ∀ {Γ I D M e i t} →
         Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → motCtx Γ I D ⊢ty M → Γ ⊢ e ∷ MethTy I D M →
         Γ ⊢ i ∷ El I → Γ ⊢ t ∷ IMu I D i →
         Γ ⊢ ielim D i e t ∷ iinst i t M
⊢ielim {I = I} {M = M} dI dD dM e i t =
  ⊢node (I ∷ᵃ M ∷ᵃ []) (dI ∷ᵖ⁰ dD ∷ᵖ⁰ dM ∷ᵖ² e ∷ᵖ⁰ i ∷ᵖ⁰ t ∷ᵖ⁰ []ᵖ) refl

⊢fzero  : ∀ {Γ n} → Γ ⊢ n ∷ Nat → Γ ⊢ fzero ∷ Fin (nsuc n)
⊢fzero {n = n} dn = ⊢node (n ∷ᵃ []) (dn ∷ᵖ⁰ []ᵖ) refl

⊢fsuc   : ∀ {Γ n t} → Γ ⊢ t ∷ Fin n → Γ ⊢ fsuc t ∷ Fin (nsuc n)
⊢fsuc {n = n} t = ⊢node (n ∷ᵃ []) (t ∷ᵖ⁰ []ᵖ) refl

⊢fcase  : ∀ {Γ n P t a b} →
          (Γ ▹ Fin (nsuc n)) ⊢ty P → Γ ⊢ t ∷ Fin (nsuc n) →
          Γ ⊢ a ∷ subTy (single fzero) P → (Γ ▹ Fin n) ⊢ b ∷ subTy fsucS P →
          Γ ⊢ fcase t a b ∷ subTy (single t) P
⊢fcase {n = n} {P} dP t a b = ⊢node (n ∷ᵃ P ∷ᵃ []) (dP ∷ᵖ¹ t ∷ᵖ⁰ a ∷ᵖ⁰ b ∷ᵖ¹ []ᵖ) refl

⊢fcase0 : ∀ {Γ P t} → (Γ ▹ Fin nzero) ⊢ty P → Γ ⊢ t ∷ Fin nzero →
          Γ ⊢ fcase0 t ∷ subTy (single t) P
⊢fcase0 {P = P} dP t = ⊢node (P ∷ᵃ []) (dP ∷ᵖ¹ t ∷ᵖ⁰ []ᵖ) refl

⊢psplit : ∀ {Γ A B P q b} →
          Γ ⊢ty A → (Γ ▹ A) ⊢ty B → (Γ ▹ Σ' A B) ⊢ty P → Γ ⊢ q ∷ Σ' A B →
          ((Γ ▹ A) ▹ B) ⊢ b ∷ subTy pairS P →
          Γ ⊢ psplit b q ∷ subTy (single q) P
⊢psplit {A = A} {B} {P} dA dB dP q b =
  ⊢node (A ∷ᵃ B ∷ᵃ P ∷ᵃ []) (dA ∷ᵖ⁰ dB ∷ᵖ¹ dP ∷ᵖ¹ q ∷ᵖ⁰ b ∷ᵖ² []ᵖ) refl

⊢ref : ∀ {Γ d} → d <ˢ n → Γ ⊢ ref d ∷ εwkTy (Defs.type 𝒮 d)
⊢ref d = ⊢prim (pref d refl refl)

⊢conv : ∀ {Γ t A B}   → Γ ⊢ t ∷ A → A ≅ᵀ B → Γ ⊢ t ∷ B
⊢conv t e = J.⊢conv t e

ty-base : ∀ {Γ}     → Γ ⊢ty base
ty-base = ⊢node [] []ᵖ refl

ty-U    : ∀ {Γ}     → Γ ⊢ty U
ty-U = ⊢node [] []ᵖ refl

ty-Π    : ∀ {Γ A B} → Γ ⊢ty A → (Γ ▹ A) ⊢ty B → Γ ⊢ty Π A B
ty-Π A B = ⊢node [] (A ∷ᵖ⁰ B ∷ᵖ¹ []ᵖ) refl

ty-Σ    : ∀ {Γ A B} → Γ ⊢ty A → (Γ ▹ A) ⊢ty B → Γ ⊢ty Σ' A B
ty-Σ A B = ⊢node [] (A ∷ᵖ⁰ B ∷ᵖ¹ []ᵖ) refl

ty-El   : ∀ {Γ c}   → Γ ⊢ c ∷ U → Γ ⊢ty El c
ty-El c = ⊢node [] (c ∷ᵖ⁰ []ᵖ) refl

ty-Id   : ∀ {Γ A t u} → Γ ⊢ty A → Γ ⊢ t ∷ A → Γ ⊢ u ∷ A → Γ ⊢ty Id A t u
ty-Id A t u = ⊢node [] (A ∷ᵖ⁰ t ∷ᵖ⁰ u ∷ᵖ⁰ []ᵖ) refl

ty-Unit : ∀ {Γ}     → Γ ⊢ty Unit
ty-Unit = ⊢node [] []ᵖ refl

ty-Nat  : ∀ {Γ}     → Γ ⊢ty Nat
ty-Nat = ⊢node [] []ᵖ refl

ty-IMu  : ∀ {Γ I D i} → Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → Γ ⊢ i ∷ El I → Γ ⊢ty IMu I D i
ty-IMu I D i = ⊢node [] (I ∷ᵖ⁰ D ∷ᵖ⁰ i ∷ᵖ⁰ []ᵖ) refl

ty-Desc : ∀ {Γ I} → Γ ⊢ I ∷ U → Γ ⊢ty Desc I
ty-Desc I = ⊢node [] (I ∷ᵖ⁰ []ᵖ) refl

ty-DIh  : ∀ {Γ I D M C p} →
          Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → motCtx Γ I D ⊢ty M → Γ ⊢ C ∷ Desc I →
          Γ ⊢ p ∷ El (dpay I D C) → Γ ⊢ty DIh D M C p
ty-DIh {I = I} dI dD dM C p = ⊢node (I ∷ᵃ []) (dI ∷ᵖ⁰ dD ∷ᵖ⁰ dM ∷ᵖ² C ∷ᵖ⁰ p ∷ᵖ⁰ []ᵖ) refl

ty-Fin  : ∀ {Γ n} → Γ ⊢ n ∷ Nat → Γ ⊢ty Fin n
ty-Fin n = ⊢node [] (n ∷ᵖ⁰ []ᵖ) refl

ty-Hom  : ∀ {Γ A t u} → Γ ⊢ty A → Γ ⊢ t ∷ A → Γ ⊢ u ∷ A → Γ ⊢ty Hom A t u
ty-Hom A t u = ⊢node [] (A ∷ᵖ⁰ t ∷ᵖ⁰ u ∷ᵖ⁰ []ᵖ) refl
