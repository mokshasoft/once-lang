-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — ★★★ THE KERNEL'S TYPING RULES, AS DATA
-- (SPIKE-GENERIC-SYNTAX S10).
--
-- Each rule reads as its inference rule: the former's fields and the
-- rule's own schematic variables are bound by λ (a variable under binders
-- is a FUNCTION of them: `B u`, `M n`, `s 𝑣₁ 𝑣₀`); a premise is
-- `Δ ⊢ t ∶ A` or `Δ ⊢ty A` under a context extension `Δ` (`◇ ▸ A`), an
-- equation `e₁ ≐ e₂`, or a side condition.  `Spec/Rule` reads them as THE
-- judgment; `Spec/TypingR` checks they are the kernel's rules, rule for
-- rule, to the letter (every constructor of `Spec/Typing` by `refl`).
--
-- ★ Signature-free: the one rule that reads the definition signature
--   (`⊢ref`) is primitive (`Spec/TypingR`); `ref` has no rule here.
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module DirectedHoTT.Spec.Rules where
open import DirectedHoTT.Prelude using ( _≡_; refl )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Bind using ( Tm; _⋯_ )
open import DirectedHoTT.Spec.Syntax using ( KBSig; Srt; KCon )
open Srt
open KCon
open import DirectedHoTT.Spec.Variance using ( 𝔹; true; false; occTm; flat?; NoNatC )

------------------------------------------------------------------------
-- 1. The judgment forms and the side conditions
------------------------------------------------------------------------

-- terms are classified by types; types are just well-formed
kcls : Srt → Maybe Srt
kcls ty = nothing
kcls tm = just ty

data KSide : Set where
  no-Nat   : KSide        -- a motive code is not headed by ⌜Nat⌝ (⊢tr)
  vz-free  : KSide        -- the newest variable does not occur (⊢tr)
  flat     : KSide        -- a code is flat (⊢ap)

sideS : KSide → Srt
sideS _ = tm

sideK : KSide → ℕ
sideK no-Nat  = 1
sideK vz-free = 1
sideK flat    = 0

⟦_⟧ˢ : (p : KSide) {Γ : Cx} → Tm KBSig (sideS p) (Γ ⋯ sideK p) → Set
⟦ no-Nat  ⟧ˢ c = NoNatC c
⟦ vz-free ⟧ˢ c = occTm vz c ≡ false
⟦ flat    ⟧ˢ c = flat? c ≡ true

open import DirectedHoTT.Spec.Rule KBSig ty kcls refl KSide sideS sideK ⟦_⟧ˢ public

------------------------------------------------------------------------
-- 2. Notation: rules read as inference rules
------------------------------------------------------------------------

module RuleNotation where
  infix 6 _⊢ty_ _⊢_∶_
  _⊢ty_ : ∀ {Ψ b} {sm : Small b} → Tele Ψ b → Ex Ψ ty b → Prem Ψ
  _⊢ty_ {b = b} {sm} Δ A = prem b {sm} Δ ty A tt

  _⊢_∶_ : ∀ {Ψ b} {sm : Small b} → Tele Ψ b → Ex Ψ tm b → Ex Ψ ty b → Prem Ψ
  _⊢_∶_ {b = b} {sm} Δ t A = prem b {sm} Δ tm t A

  -- an equation between a field and a shape, under the field's one binder
  -- (`d 𝑣₀ ≐¹ 𝑣₀`: the field `d` is the variable itself)
  infix 6 _≐¹_
  _≐¹_ : ∀ {Ψ s} → Ex Ψ s 1 → Ex Ψ s 1 → Prem Ψ
  _≐¹_ = _≐_

  -- a premise's own binders, innermost first
  pattern 𝑣₀ = lv vz
  pattern 𝑣₁ = lv (vs vz)
  pattern 𝑣₂ = lv (vs (vs vz))

  -- the formers: the terms' names, over rule expressions (generated from
  -- `Spec/Syntax`'s synonyms; `ref` has no rule)
  pattern base = node `base ⟨⟩
  pattern U = node `U ⟨⟩
  pattern Π A B = node `Π (A ,ᶠ B ,ᶠ ⟨⟩)
  pattern Σ' A B = node `Σ' (A ,ᶠ B ,ᶠ ⟨⟩)
  pattern El t = node `El (t ,ᶠ ⟨⟩)
  pattern Hom A t u = node `Hom (A ,ᶠ t ,ᶠ u ,ᶠ ⟨⟩)
  pattern Unit = node `Unit ⟨⟩
  pattern Nat = node `Nat ⟨⟩
  pattern Id A t u = node `Id (A ,ᶠ t ,ᶠ u ,ᶠ ⟨⟩)
  pattern IMu I D i = node `IMu (I ,ᶠ D ,ᶠ i ,ᶠ ⟨⟩)
  pattern Desc I = node `Desc (I ,ᶠ ⟨⟩)
  pattern DIh D M C p = node `DIh (D ,ᶠ M ,ᶠ C ,ᶠ p ,ᶠ ⟨⟩)
  pattern Fin n = node `Fin (n ,ᶠ ⟨⟩)
  pattern lam t = node `lam (t ,ᶠ ⟨⟩)
  pattern app t u = node `app (t ,ᶠ u ,ᶠ ⟨⟩)
  pattern pair a b = node `pair (a ,ᶠ b ,ᶠ ⟨⟩)
  pattern absurd c e = node `absurd (c ,ᶠ e ,ᶠ ⟨⟩)
  pattern ordtr a t u p q = node `ordtr (a ,ᶠ t ,ᶠ u ,ᶠ p ,ᶠ q ,ᶠ ⟨⟩)
  pattern fst p = node `fst (p ,ᶠ ⟨⟩)
  pattern snd p = node `snd (p ,ᶠ ⟨⟩)
  pattern ⌜base⌝ = node `⌜base⌝ ⟨⟩
  pattern ⌜Π⌝ c d = node `⌜Π⌝ (c ,ᶠ d ,ᶠ ⟨⟩)
  pattern ⌜Σ⌝ c d = node `⌜Σ⌝ (c ,ᶠ d ,ᶠ ⟨⟩)
  pattern ⌜Hom⌝ c a b = node `⌜Hom⌝ (c ,ᶠ a ,ᶠ b ,ᶠ ⟨⟩)
  pattern hrefl c t = node `hrefl (c ,ᶠ t ,ᶠ ⟨⟩)
  pattern tr d p e = node `tr (d ,ᶠ p ,ᶠ e ,ᶠ ⟨⟩)
  pattern ap c b p = node `ap (c ,ᶠ b ,ᶠ p ,ᶠ ⟨⟩)
  pattern ⌜Id⌝ c a b = node `⌜Id⌝ (c ,ᶠ a ,ᶠ b ,ᶠ ⟨⟩)
  pattern idrefl c t = node `idrefl (c ,ᶠ t ,ᶠ ⟨⟩)
  pattern jsub d p e = node `jsub (d ,ᶠ p ,ᶠ e ,ᶠ ⟨⟩)
  pattern unit = node `unit ⟨⟩
  pattern nzero = node `nzero ⟨⟩
  pattern nsuc n = node `nsuc (n ,ᶠ ⟨⟩)
  pattern natrec z s n = node `natrec (z ,ᶠ s ,ᶠ n ,ᶠ ⟨⟩)
  pattern con p = node `con (p ,ᶠ ⟨⟩)
  pattern ielim D i e t = node `ielim (D ,ᶠ i ,ᶠ e ,ᶠ t ,ᶠ ⟨⟩)
  pattern dι = node `dι ⟨⟩
  pattern dσ S f = node `dσ (S ,ᶠ f ,ᶠ ⟨⟩)
  pattern dρ j C = node `dρ (j ,ᶠ C ,ᶠ ⟨⟩)
  pattern dpay I D C = node `dpay (I ,ᶠ D ,ᶠ C ,ᶠ ⟨⟩)
  pattern dih D e C p = node `dih (D ,ᶠ e ,ᶠ C ,ᶠ p ,ᶠ ⟨⟩)
  pattern fzero = node `fzero ⟨⟩
  pattern fsuc t = node `fsuc (t ,ᶠ ⟨⟩)
  pattern fcase t a b = node `fcase (t ,ᶠ a ,ᶠ b ,ᶠ ⟨⟩)
  pattern fcase0 t = node `fcase0 (t ,ᶠ ⟨⟩)
  pattern psplit b q = node `psplit (b ,ᶠ q ,ᶠ ⟨⟩)
  pattern ⌜Nat⌝ = node `⌜Nat⌝ ⟨⟩
  pattern ⌜IMu⌝ I D i = node `⌜IMu⌝ (I ,ᶠ D ,ᶠ i ,ᶠ ⟨⟩)
  pattern ⌜Fin⌝ n = node `⌜Fin⌝ (n ,ᶠ ⟨⟩)
  pattern ⌜Unit⌝ = node `⌜Unit⌝ ⟨⟩

  -- ★ the DERIVED classifiers, as rule expressions (`Spec/Base`'s are
  --   their readings): a schematic variable is weakened by being used deeper
  DescF : ∀ {Ψ k} → (∀ {k} → Ex Ψ tm k) → Ex Ψ ty k
  DescF I = Π (El I) (Desc I)

  -- the motive's context: index, then scrutinee
  motCtx : ∀ {Ψ} → (∀ {k} → Ex Ψ tm k) → (∀ {k} → Ex Ψ tm k) → Tele Ψ 2
  motCtx I D = ◇ ▸ El I ▸ IMu I D 𝑣₀

  -- the method: at every index, payload and hypotheses, the motive at `con`
  MethTy : ∀ {Ψ k} → (∀ {k} → Ex Ψ tm k) → (∀ {k} → Ex Ψ tm k)
         → (∀ {k} → Ex Ψ tm k → Ex Ψ tm k → Ex Ψ ty k) → Ex Ψ ty k
  MethTy I D M =
    Π (El I)
      (Π (El (dpay I D (app D 𝑣₀)))
         (Π (DIh D (M 𝑣₁ 𝑣₀) (app D 𝑣₁) 𝑣₀)
            (M 𝑣₂ (con 𝑣₁))))

ty⁰ ty¹ ty² tm⁰ tm¹ : Meta
ty⁰ = mt ty 0
ty¹ = mt ty 1
ty² = mt ty 2
tm⁰ = mt tm 0
tm¹ = mt tm 1

------------------------------------------------------------------------
-- 3. ★ THE RULES
------------------------------------------------------------------------

-- `tr` has two rules, told apart by its motive (an equation premise);
-- `ref` has none here (it is primitive)
data TrRule : Set where
  tr-U tr-Hom : TrRule

data NoRule : Set where

RIx : ∀ {s} → KCon s → Set
RIx `tr  = TrRule
RIx `ref = NoRule
RIx _    = ⊤

module RuleDefs where
  open RuleNotation

  rules : ∀ {s} (c : KCon s) → RIx c → Rule c
  ------------------------------------------------------------------ types
  rules `base   _ = ruleΛ [] ([] ⟹ tt)
  rules `U      _ = ruleΛ [] ([] ⟹ tt)
  rules `Π      _ = ruleΛ [] λ A B →
                      ◇ ⊢ty A
                    ∷ ◇ ▸ A ⊢ty B 𝑣₀
                    ∷ [] ⟹ tt
  rules `Σ'     _ = ruleΛ [] λ A B →
                      ◇ ⊢ty A
                    ∷ ◇ ▸ A ⊢ty B 𝑣₀
                    ∷ [] ⟹ tt
  rules `El     _ = ruleΛ [] λ c →
                      ◇ ⊢ c ∶ U
                    ∷ [] ⟹ tt
  rules `Hom    _ = ruleΛ [] λ A t u →
                      ◇ ⊢ty A
                    ∷ ◇ ⊢ t ∶ A
                    ∷ ◇ ⊢ u ∶ A
                    ∷ [] ⟹ tt
  rules `Id     _ = ruleΛ [] λ A t u →
                      ◇ ⊢ty A
                    ∷ ◇ ⊢ t ∶ A
                    ∷ ◇ ⊢ u ∶ A
                    ∷ [] ⟹ tt
  rules `Unit   _ = ruleΛ [] ([] ⟹ tt)
  rules `Nat    _ = ruleΛ [] ([] ⟹ tt)
  rules `IMu    _ = ruleΛ [] λ I D i →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ D ∶ DescF I
                    ∷ ◇ ⊢ i ∶ El I
                    ∷ [] ⟹ tt
  rules `Desc   _ = ruleΛ [] λ I →
                      ◇ ⊢ I ∶ U
                    ∷ [] ⟹ tt
  rules `DIh    _ = ruleΛ (tm⁰ ∷ []) λ D M C p I →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ D ∶ DescF I
                    ∷ motCtx I D ⊢ty M 𝑣₁ 𝑣₀
                    ∷ ◇ ⊢ C ∶ Desc I
                    ∷ ◇ ⊢ p ∶ El (dpay I D C)
                    ∷ [] ⟹ tt
  rules `Fin    _ = ruleΛ [] λ n →
                      ◇ ⊢ n ∶ Nat
                    ∷ [] ⟹ tt
  ------------------------------------------------------------------ terms
  rules `lam    _ = ruleΛ (ty⁰ ∷ ty¹ ∷ []) λ t A B →
                      ◇ ⊢ty A
                    ∷ ◇ ▸ A ⊢ t 𝑣₀ ∶ B 𝑣₀
                    ∷ [] ⟹ Π A (B 𝑣₀)
  rules `app    _ = ruleΛ (ty⁰ ∷ ty¹ ∷ []) λ t u A B →
                      ◇ ⊢ t ∶ Π A (B 𝑣₀)
                    ∷ ◇ ⊢ u ∶ A
                    ∷ [] ⟹ B u
  rules `pair   _ = ruleΛ (ty⁰ ∷ ty¹ ∷ []) λ a b A B →
                      ◇ ▸ A ⊢ty B 𝑣₀
                    ∷ ◇ ⊢ a ∶ A
                    ∷ ◇ ⊢ b ∶ B a
                    ∷ [] ⟹ Σ' A (B 𝑣₀)
  rules `absurd _ = ruleΛ [] λ c e →
                      ◇ ⊢ c ∶ U
                    ∷ ◇ ⊢ e ∶ base
                    ∷ [] ⟹ El c
  rules `ordtr  _ = ruleΛ [] λ a t u p q →
                      ◇ ⊢ a ∶ Nat
                    ∷ ◇ ⊢ t ∶ Nat
                    ∷ ◇ ⊢ u ∶ Nat
                    ∷ ◇ ⊢ p ∶ Hom Nat a t
                    ∷ ◇ ⊢ q ∶ Hom Nat t u
                    ∷ [] ⟹ Hom Nat a u
  rules `fst    _ = ruleΛ (ty⁰ ∷ ty¹ ∷ []) λ p A B →
                      ◇ ⊢ p ∶ Σ' A (B 𝑣₀)
                    ∷ [] ⟹ A
  rules `snd    _ = ruleΛ (ty⁰ ∷ ty¹ ∷ []) λ p A B →
                      ◇ ⊢ p ∶ Σ' A (B 𝑣₀)
                    ∷ [] ⟹ B (fst p)
  rules `⌜base⌝ _ = ruleΛ [] ([] ⟹ U)
  rules `⌜Π⌝    _ = ruleΛ [] λ c d →
                      ◇ ⊢ c ∶ U
                    ∷ ◇ ▸ El c ⊢ d 𝑣₀ ∶ U
                    ∷ [] ⟹ U
  rules `⌜Σ⌝    _ = ruleΛ [] λ c d →
                      ◇ ⊢ c ∶ U
                    ∷ ◇ ▸ El c ⊢ d 𝑣₀ ∶ U
                    ∷ [] ⟹ U
  rules `⌜Hom⌝  _ = ruleΛ [] λ c a b →
                      ◇ ⊢ c ∶ U
                    ∷ ◇ ⊢ a ∶ El c
                    ∷ ◇ ⊢ b ∶ El c
                    ∷ [] ⟹ U
  rules `hrefl  _ = ruleΛ [] λ c t →
                      ◇ ⊢ c ∶ U
                    ∷ ◇ ⊢ t ∶ El c
                    ∷ [] ⟹ Hom (El c) t t
  -- transport along a universe path: the motive is the variable itself
  rules `tr  tr-U = ruleΛ (tm⁰ ∷ tm⁰ ∷ []) λ d p e t u →
                      d 𝑣₀ ≐¹ 𝑣₀
                    ∷ ◇ ⊢ t ∶ U
                    ∷ ◇ ⊢ u ∶ U
                    ∷ ◇ ⊢ p ∶ Hom U t u
                    ∷ ◇ ⊢ e ∶ El t
                    ∷ [] ⟹ El u
  -- hom-composition: the motive is `⌜Hom⌝ c a x`, not at a ⌜Nat⌝ ambient
  rules `tr tr-Hom = ruleΛ (ty⁰ ∷ tm¹ ∷ tm¹ ∷ tm⁰ ∷ tm⁰ ∷ []) λ d p e A c a t u →
                      d 𝑣₀ ≐¹ ⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) 𝑣₀
                    ∷ ◇ ▸ A ⊢ c 𝑣₀ ∶ U
                    ∷ ◇ ▸ A ⊢ a 𝑣₀ ∶ El (c 𝑣₀)
                    ∷ ◇ ▸ A ⊢ 𝑣₀ ∶ El (c 𝑣₀)
                    ∷ side no-Nat (c 𝑣₀)
                    ∷ side vz-free (c 𝑣₀)
                    ∷ side vz-free (a 𝑣₀)
                    ∷ ◇ ⊢ t ∶ A
                    ∷ ◇ ⊢ u ∶ A
                    ∷ ◇ ⊢ p ∶ Hom A t u
                    ∷ ◇ ⊢ e ∶ El (d t)
                    ∷ [] ⟹ El (d u)
  rules `ap     _ = ruleΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ cB b p cA t u →
                      ◇ ⊢ cA ∶ U
                    ∷ side flat cA
                    ∷ ◇ ⊢ cB ∶ U
                    ∷ ◇ ▸ El cA ⊢ b 𝑣₀ ∶ El cB
                    ∷ ◇ ⊢ t ∶ El cA
                    ∷ ◇ ⊢ u ∶ El cA
                    ∷ ◇ ⊢ p ∶ Hom (El cA) t u
                    ∷ [] ⟹ Hom (El cB) (b t) (b u)
  rules `⌜Id⌝   _ = ruleΛ [] λ c a b →
                      ◇ ⊢ c ∶ U
                    ∷ ◇ ⊢ a ∶ El c
                    ∷ ◇ ⊢ b ∶ El c
                    ∷ [] ⟹ U
  rules `idrefl _ = ruleΛ [] λ c t →
                      ◇ ⊢ c ∶ U
                    ∷ ◇ ⊢ t ∶ El c
                    ∷ [] ⟹ Id (El c) t t
  rules `jsub   _ = ruleΛ (ty⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ d p e A t u →
                      ◇ ▸ A ⊢ d 𝑣₀ ∶ U
                    ∷ ◇ ⊢ t ∶ A
                    ∷ ◇ ⊢ u ∶ A
                    ∷ ◇ ⊢ p ∶ Id A t u
                    ∷ ◇ ⊢ e ∶ El (d t)
                    ∷ [] ⟹ El (d u)
  rules `⌜Nat⌝  _ = ruleΛ [] ([] ⟹ U)
  rules `⌜IMu⌝  _ = ruleΛ [] λ I D i →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ D ∶ DescF I
                    ∷ ◇ ⊢ i ∶ El I
                    ∷ [] ⟹ U
  rules `⌜Fin⌝  _ = ruleΛ [] λ n →
                      ◇ ⊢ n ∶ Nat
                    ∷ [] ⟹ U
  rules `⌜Unit⌝ _ = ruleΛ [] ([] ⟹ U)
  rules `unit   _ = ruleΛ [] ([] ⟹ Unit)
  rules `nzero  _ = ruleΛ [] ([] ⟹ Nat)
  rules `nsuc   _ = ruleΛ [] λ n →
                      ◇ ⊢ n ∶ Nat
                    ∷ [] ⟹ Nat
  rules `natrec _ = ruleΛ (ty¹ ∷ []) λ z s n M →
                      ◇ ▸ Nat ⊢ty M 𝑣₀
                    ∷ ◇ ⊢ z ∶ M nzero
                    ∷ ◇ ▸ Nat ▸ M 𝑣₀ ⊢ s 𝑣₁ 𝑣₀ ∶ M (nsuc 𝑣₁)
                    ∷ ◇ ⊢ n ∶ Nat
                    ∷ [] ⟹ M n
  -- levitated inductive families: descriptions are terms of `Desc I`
  rules `dι     _ = ruleΛ (tm⁰ ∷ []) λ I →
                      ◇ ⊢ I ∶ U
                    ∷ [] ⟹ Desc I
  rules `dσ     _ = ruleΛ (tm⁰ ∷ []) λ S f I →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ S ∶ U
                    ∷ ◇ ⊢ f ∶ Π (El S) (Desc I)
                    ∷ [] ⟹ Desc I
  rules `dρ     _ = ruleΛ (tm⁰ ∷ []) λ j C I →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ j ∶ El I
                    ∷ ◇ ⊢ C ∶ Desc I
                    ∷ [] ⟹ Desc I
  rules `dpay   _ = ruleΛ [] λ I D C →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ D ∶ DescF I
                    ∷ ◇ ⊢ C ∶ Desc I
                    ∷ [] ⟹ U
  rules `con    _ = ruleΛ (tm⁰ ∷ tm⁰ ∷ tm⁰ ∷ []) λ p I D i →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ D ∶ DescF I
                    ∷ ◇ ⊢ i ∶ El I
                    ∷ ◇ ⊢ p ∶ El (dpay I D (app D i))
                    ∷ [] ⟹ IMu I D i
  rules `dih    _ = ruleΛ (tm⁰ ∷ ty² ∷ []) λ D e C p I M →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ D ∶ DescF I
                    ∷ motCtx I D ⊢ty M 𝑣₁ 𝑣₀
                    ∷ ◇ ⊢ e ∶ MethTy I D M
                    ∷ ◇ ⊢ C ∶ Desc I
                    ∷ ◇ ⊢ p ∶ El (dpay I D C)
                    ∷ [] ⟹ DIh D (M 𝑣₁ 𝑣₀) C p
  rules `ielim  _ = ruleΛ (tm⁰ ∷ ty² ∷ []) λ D i e t I M →
                      ◇ ⊢ I ∶ U
                    ∷ ◇ ⊢ D ∶ DescF I
                    ∷ motCtx I D ⊢ty M 𝑣₁ 𝑣₀
                    ∷ ◇ ⊢ e ∶ MethTy I D M
                    ∷ ◇ ⊢ i ∶ El I
                    ∷ ◇ ⊢ t ∶ IMu I D i
                    ∷ [] ⟹ M i t
  -- tags
  rules `fzero  _ = ruleΛ (tm⁰ ∷ []) λ n →
                      ◇ ⊢ n ∶ Nat
                    ∷ [] ⟹ Fin (nsuc n)
  rules `fsuc   _ = ruleΛ (tm⁰ ∷ []) λ t n →
                      ◇ ⊢ t ∶ Fin n
                    ∷ [] ⟹ Fin (nsuc n)
  rules `fcase  _ = ruleΛ (tm⁰ ∷ ty¹ ∷ []) λ t a b n P →
                      ◇ ▸ Fin (nsuc n) ⊢ty P 𝑣₀
                    ∷ ◇ ⊢ t ∶ Fin (nsuc n)
                    ∷ ◇ ⊢ a ∶ P fzero
                    ∷ ◇ ▸ Fin n ⊢ b 𝑣₀ ∶ P (fsuc 𝑣₀)
                    ∷ [] ⟹ P t
  rules `fcase0 _ = ruleΛ (ty¹ ∷ []) λ t P →
                      ◇ ▸ Fin nzero ⊢ty P 𝑣₀
                    ∷ ◇ ⊢ t ∶ Fin nzero
                    ∷ [] ⟹ P t
  -- Σ-induction
  rules `psplit _ = ruleΛ (ty⁰ ∷ ty¹ ∷ ty¹ ∷ []) λ b q A B P →
                      ◇ ⊢ty A
                    ∷ ◇ ▸ A ⊢ty B 𝑣₀
                    ∷ ◇ ▸ Σ' A (B 𝑣₀) ⊢ty P 𝑣₀
                    ∷ ◇ ⊢ q ∶ Σ' A (B 𝑣₀)
                    ∷ ◇ ▸ A ▸ B 𝑣₀ ⊢ b 𝑣₁ 𝑣₀ ∶ P (pair 𝑣₁ 𝑣₀)
                    ∷ [] ⟹ P q
  -- a reference is typed by the definition signature: primitive
  rules `ref ()

open RuleDefs using ( rules ) public
