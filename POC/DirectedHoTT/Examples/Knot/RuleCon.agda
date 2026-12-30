-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ STAGE d3c (SPIKE-GENERIC-SYNTAX §7.4): a rule's
-- CONSTRUCTOR, once.  The payload of `rowOf R` is
--
--   the rule's own metavariables' values (one σ each, in order)
--   , premise by premise: a derivation (ρ), an `Id` proof (σ, an
--     equation), a side proof (σ)
--   , the conclusion's `Id` proof (σ, terms only)
--
-- and its typing `⊢rowPay` is one recursion over the prefix and one over
-- the premise list.  Each σ step's β is `prefix-sub`/`premsT-sub` at
-- `single a` (d2's law), so the steps chain with one cast each.  The
-- premise pieces are a PRODUCT by recursion on the premise list
-- (`PremsK`), stated at the assignment `fields ++ metas` the caller
-- means; that it is the one the prefix filled in is `fill-row`.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.RuleCon (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; Σ; _,_; _×_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Spec.Rules
  using ( Meta; mt; mn; _∋ᴹ_; here; there; Ex; _++_; fms; Rule; metas; prems; concl; Prem; prem; cond; Cond; _≐_; side; rel
        ; ClE; kcls )
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢-cast; wk-cancel-tm )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( nsucs; SI; SD )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( v₀; tag; _,ₚ_ )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( PayV )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( Tel; tι; tσ; tρ; ⌜_⌝ᵗ; TelOK; ⊢payι; ⊢payσ; ⊢payρ )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( ⌜Ty⌝ )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( JT; ⊢JT; JT-ren; CTat; ⊢ctxOf )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( w1; wkG )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( KCtx )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( KSig )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( kshape )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( OAsg; _≗ᵒ_; ⟪_⟫ᴷ; MTy; OAsg⊢ )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core

private
  variable
    Δ : Cx

------------------------------------------------------------------------
-- 1. Filling the prefix's slots, and that it fills `fields ++ metas`
------------------------------------------------------------------------

fillᵒ : ∀ {Ψ} (ms : List Meta) → (∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) → OAsg ms Δ → OAsg Ψ Δ → OAsg Ψ Δ
fillᵒ []       ιᴹ η θ = θ
fillᵒ (m ∷ ms) ιᴹ η θ = fillᵒ ms (λ x → ιᴹ (there x)) (λ x → η (there x)) (setᵒ (ιᴹ here) (η here) θ)

set-cong : ∀ {Ψ m} (y : Ψ ∋ᴹ m) {t : RTm Δ} {θ θ' : OAsg Ψ Δ} → θ ≗ᵒ θ' → setᵒ y t θ ≗ᵒ setᵒ y t θ'
set-cong here      h here      = refl
set-cong here      h (there x) = h (there x)
set-cong (there y) h here      = h here
set-cong (there y) h (there x) = set-cong y (λ z → h (there z)) x

fill-cong : ∀ {Ψ} (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (η : OAsg ms Δ) {θ θ' : OAsg Ψ Δ} →
            θ ≗ᵒ θ' → fillᵒ ms ιᴹ η θ ≗ᵒ fillᵒ ms ιᴹ η θ'
fill-cong []       ιᴹ η h = h
fill-cong (m ∷ ms) ιᴹ η h = fill-cong ms (λ x → ιᴹ (there x)) (λ x → η (there x)) (set-cong (ιᴹ here) h)

set-inr : ∀ Ψ₀ {ms m} (y : ms ∋ᴹ m) {t : RTm Δ} (θ₀ : OAsg Ψ₀ Δ) (ζ : OAsg ms Δ) →
          setᵒ (inr Ψ₀ y) t (θ₀ ++ᵒ ζ) ≗ᵒ (θ₀ ++ᵒ setᵒ y t ζ)
set-inr []       y θ₀ ζ x         = refl
set-inr (_ ∷ Ψ₀) y θ₀ ζ here      = refl
set-inr (_ ∷ Ψ₀) y θ₀ ζ (there x) = set-inr Ψ₀ y (λ z → θ₀ (there z)) ζ x

fill-inr : ∀ Ψ₀ {ms₀} (ms : List Meta) (ιₓ : ∀ {m} → ms ∋ᴹ m → ms₀ ∋ᴹ m) (η : OAsg ms Δ) (θ₀ : OAsg Ψ₀ Δ) (ζ : OAsg ms₀ Δ) →
           fillᵒ ms (λ x → inr Ψ₀ (ιₓ x)) η (θ₀ ++ᵒ ζ) ≗ᵒ (θ₀ ++ᵒ fillᵒ ms ιₓ η ζ)
fill-inr Ψ₀ []       ιₓ η θ₀ ζ x = refl
fill-inr Ψ₀ (m ∷ ms) ιₓ η θ₀ ζ x =
  trans (fill-cong ms (λ y → inr Ψ₀ (ιₓ (there y))) (λ y → η (there y)) (set-inr Ψ₀ (ιₓ here) θ₀ ζ) x)
        (fill-inr Ψ₀ ms (λ y → ιₓ (there y)) (λ y → η (there y)) θ₀ (setᵒ (ιₓ here) (η here) ζ) x)

one : ∀ {m} → RTm Δ → OAsg (m ∷ []) Δ
one t here = t

fill-all : (ms : List Meta) (η ζ : OAsg ms Δ) → fillᵒ ms (λ x → x) η ζ ≗ᵒ η
fill-all (m ∷ ms) η ζ here =
  trans (fill-cong ms (λ y → there y) (λ y → η (there y)) {θ' = one (η here) ++ᵒ (λ y → ζ (there y))} split here)
        (fill-inr (m ∷ []) ms (λ y → y) (λ y → η (there y)) (one (η here)) (λ y → ζ (there y)) here)
  where
    split : setᵒ here (η here) ζ ≗ᵒ (one (η here) ++ᵒ (λ y → ζ (there y)))
    split here      = refl
    split (there y) = refl
fill-all (m ∷ ms) η ζ (there x) =
  trans (fill-cong ms (λ y → there y) (λ y → η (there y)) {θ' = one (η here) ++ᵒ (λ y → ζ (there y))} split (there x))
        (trans (fill-inr (m ∷ []) ms (λ y → y) (λ y → η (there y)) (one (η here)) (λ y → ζ (there y)) (there x))
               (fill-all ms (λ y → η (there y)) (λ y → ζ (there y)) x))
  where
    split : setᵒ here (η here) ζ ≗ᵒ (one (η here) ++ᵒ (λ y → ζ (there y)))
    split here      = refl
    split (there y) = refl

++ᵒ-congʳ : ∀ Ψ₀ {ms} (θ₀ : OAsg Ψ₀ Δ) {η η' : OAsg ms Δ} → η ≗ᵒ η' → (θ₀ ++ᵒ η) ≗ᵒ (θ₀ ++ᵒ η')
++ᵒ-congʳ []       θ₀ h x         = h x
++ᵒ-congʳ (_ ∷ Ψ₀) θ₀ h here      = refl
++ᵒ-congʳ (_ ∷ Ψ₀) θ₀ h (there x) = ++ᵒ-congʳ Ψ₀ (λ z → θ₀ (there z)) h x

-- ★ the prefix fills exactly the rule's own metavariables
fill-row : ∀ Ψ₀ (ms : List Meta) (θ₀ : OAsg Ψ₀ Δ) (η : OAsg ms Δ) →
           fillᵒ ms (inr Ψ₀) η (θ₀ ++ᵒ dummies ms) ≗ᵒ (θ₀ ++ᵒ η)
fill-row Ψ₀ ms θ₀ η x =
  trans (fill-inr Ψ₀ ms (λ y → y) η θ₀ (dummies ms) x) (++ᵒ-congʳ Ψ₀ θ₀ (fill-all ms η (dummies ms)) x)

------------------------------------------------------------------------
-- 2. The σ steps' β (d2's law at `single a`)
------------------------------------------------------------------------

module _ {Ψ : List Meta} where

  βprems : (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) (J G X : RTm Δ) (θ : OAsg Ψ Δ) (a : RTm Δ) →
           subTm (single a) ⌜ premsT ps o C (w1 J) (w1 G) (w1 X) (θ ^ʷ) ⌝ᵗ ≡ ⌜ premsT ps o C J G X θ ⌝ᵗ
  βprems ps s C J G X θ a =
    premsT-sub (single a) ps s C (wk-cancel-tm a J) (wk-cancel-tm a G) (wk-cancel-tm a X) (λ y → wk-cancel-tm a (θ y))

  βprefix : (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero)
            (J G X : RTm Δ) (θ : OAsg Ψ Δ) {m : Meta} (y : Ψ ∋ᴹ m) (a : RTm Δ) →
            subTm (single a) ⌜ prefix ms ιᴹ ps o C (w1 J) (w1 G) (w1 X) (setᵒ y v₀ (θ ^ʷ)) ⌝ᵗ
            ≡ ⌜ prefix ms ιᴹ ps o C J G X (setᵒ y a θ) ⌝ᵗ
  βprefix ms ιᴹ ps s C J G X θ y a =
    prefix-sub (single a) ms ιᴹ ps s C (wk-cancel-tm a J) (wk-cancel-tm a G) (wk-cancel-tm a X)
               (setᵒ-sub (single a) y refl (λ z → wk-cancel-tm a (θ z)))

  -- the premise list read at two pointwise-equal assignments
  prems-≗ : (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) (J G X : RTm Δ) {θ θ' : OAsg Ψ Δ} →
            θ ≗ᵒ θ' → ⌜ premsT ps o C J G X θ ⌝ᵗ ≡ ⌜ premsT ps o C J G X θ' ⌝ᵗ
  prems-≗ ps s C J G X {θ} h =
    trans (sym (subTm-id ⌜ premsT ps s C J G X θ ⌝ᵗ))
          (premsT-sub idₛ ps s C (subTm-id J) (subTm-id G) (subTm-id X) (λ y → trans (subTm-id (θ y)) (h y)))

------------------------------------------------------------------------
-- 3. The payload
------------------------------------------------------------------------

metaTup : (ms : List Meta) → OAsg ms Δ → RTm Δ → RTm Δ
metaTup []       η w = w
metaTup (m ∷ ms) η w = pair (η here) (metaTup ms (λ x → η (there x)) w)

module _ {Ψ : List Meta} {Ξ : Ctx} (D : RTm ⌊ Ξ ⌋) where

  -- the premises' pieces, typed at the assignment the caller means
  PremsK : (ps : List (Prem Ψ)) (o : Maybe Srt) → ClE o Ψ zero → RTm ⌊ Ξ ⌋ → RTm ⌊ Ξ ⌋ → RTm ⌊ Ξ ⌋ → OAsg Ψ ⌊ Ξ ⌋ → Set
  PremsK [] nothing  C J G X θ = ⊤
  PremsK [] (just s) C J G X θ = Σ (RTm ⌊ Ξ ⌋) (λ w → Ξ ⊢ w ∷ El (⌜Id⌝ (⌜S⌝ s J) X (⟪ C ⟫ᴷ J θ)))
  PremsK (prem b T s' e A ∷ ps) s C J G X θ =
    Σ (RTm ⌊ Ξ ⌋) (λ r → Ξ ⊢ r ∷ IMu JT D (premIx b T s' e A J G θ)) × PremsK ps s C J G X θ
  PremsK (cond c ∷ ps) s C J G X θ =
    Σ (RTm ⌊ Ξ ⌋) (λ w → Ξ ⊢ w ∷ El (condCode c J θ)) × PremsK ps s C J G X θ

  payK : (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) {J G X : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} →
         PremsK ps o C J G X θ → RTm ⌊ Ξ ⌋
  payK []                   nothing  C _        = unit
  payK []                   (just _) C (w , _)  = pair w unit
  payK (prem _ _ _ _ _ ∷ ps) s C ((r , _) , pk) = pair r (payK ps s C pk)
  payK (cond _ ∷ ps)        s C ((w , _) , pk)  = pair w (payK ps s C pk)

toM : {Ξ : Ctx} (m : Meta) {J a : RTm ⌊ Ξ ⌋} → Ξ ⊢ a ∷ MTy m J → Ξ ⊢ a ∷ El (mcode m J)
toM (mt s b) da = toS s da
toM mn       da = da

-- ★ payloads at ANY closed index (a typing rule's, and a contraction's)
module _ {Ψ : List Meta} {I : ∀ {Δ} → RTm Δ} (⊢I : ∀ {Γ} → Γ ⊢ I ∷ U) {Ξ : Ctx} {D : RTm ⌊ Ξ ⌋} (dD : Ξ ⊢ D ∷ DescF I) where

  private
    castP : {w : RTm ⌊ Ξ ⌋} {T T' : RTm ⌊ Ξ ⌋} → T ≡ T' → Ξ ⊢ w ∷ El (dpay I D T) → Ξ ⊢ w ∷ El (dpay I D T')
    castP e d = ⊢-cast (cong (λ Z → El (dpay I D Z)) e) d

  -- conditions alone (a contraction's), their witnesses given
  ⊢payConds : (cs : List (Cond Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) {J G X : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} →
              Ξ ⊢ J ∷ El ⌜Nat⌝ → XOK o Ξ J X → OAsg⊢ Ξ J θ →
              (pk : PremsK D (asPrems cs) o C J G X θ) → Ξ ⊢ payK D (asPrems cs) o C pk ∷ El (dpay I D ⌜ premsT (asPrems cs) o C J G X θ ⌝ᵗ)
  ⊢payConds [] nothing  C dJ dX dθ tt = ⊢payι ⊢I dD ⊢unit
  ⊢payConds [] (just s) C {G = G} {θ = θ} dJ dX dθ (w , dw) =
    ⊢payσ ⊢I dD (okConds [] (just s) C {I = I} {G = G} {θ = θ} dJ dX dθ) dw (⊢payι ⊢I dD ⊢unit)
  ⊢payConds (c ∷ cs) o C {J} {G} {X} {θ} dJ dX dθ ((w , dw) , pk) =
    ⊢payσ ⊢I dD (okConds (c ∷ cs) o C {I = I} {G = G} {θ = θ} dJ dX dθ) dw
      (castP (sym (βprems (asPrems cs) o C J G X θ w)) (⊢payConds cs o C dJ dX dθ pk))

  -- the existential prefix, for any invariant weakening keeps, given its
  -- tail's typing and payload
  module _ (I-ren : ∀ {Δ Θ} (ρ : Ren Δ Θ) → renTm ρ (I {Δ}) ≡ I)
           (Inv : (Ξ' : Ctx) → RTm ⌊ Ξ' ⌋ → RTm ⌊ Ξ' ⌋ → RTm ⌊ Ξ' ⌋ → Set)
           (wkInv : ∀ {Ξ' B J G X} → Inv Ξ' J G X → Inv (Ξ' ▹ B) (w1 J) (w1 G) (w1 X)) where

    ⊢metaPayAt : (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) →
                 (∀ {Ξ' J G X} {θ : OAsg Ψ ⌊ Ξ' ⌋} → Ξ' ⊢ J ∷ El ⌜Nat⌝ → Inv Ξ' J G X → OAsg⊢ Ξ' J θ → TelOK Ξ' I (premsT ps o C J G X θ)) →
                 {J G X : RTm ⌊ Ξ ⌋} {θ θ' : OAsg Ψ ⌊ Ξ ⌋} (η : OAsg ms ⌊ Ξ ⌋) →
                 Ξ ⊢ J ∷ El ⌜Nat⌝ → Inv Ξ J G X → OAsg⊢ Ξ J θ → OAsg⊢ Ξ J η → fillᵒ ms ιᴹ η θ ≗ᵒ θ' →
                 {w : RTm ⌊ Ξ ⌋} → Ξ ⊢ w ∷ El (dpay I D ⌜ premsT ps o C J G X θ' ⌝ᵗ) →
                 Ξ ⊢ metaTup ms η w ∷ El (dpay I D ⌜ prefix ms ιᴹ ps o C J G X θ ⌝ᵗ)
    ⊢metaPayAt [] ιᴹ ps o C tl {J} {G} {X} η dJ dI dθ dη h dw = castP (sym (prems-≗ ps o C J G X h)) dw
    ⊢metaPayAt (m ∷ ms) ιᴹ ps o C tl {J} {G} {X} {θ} η dJ dI dθ dη h dw =
      ⊢payσ ⊢I dD (okPrefixAt I-ren Inv wkInv (m ∷ ms) ιᴹ ps o C tl {θ = θ} dJ dI dθ) (toM m (dη here))
        (castP (sym (βprefix ms (λ x → ιᴹ (there x)) ps o C J G X θ (ιᴹ here) (η here)))
          (⊢metaPayAt ms (λ x → ιᴹ (there x)) ps o C tl (λ x → η (there x)) dJ dI
                      (⊢setᵒ dJ (ιᴹ here) (dη here) dθ) (λ x → dη (there x)) h dw))

module _ {Ψ : List Meta} {Ξ : Ctx} {D : RTm ⌊ Ξ ⌋} (dD : Ξ ⊢ D ∷ DescF JT) where

  private
    castP : {w : RTm ⌊ Ξ ⌋} {T T' : RTm ⌊ Ξ ⌋} → T ≡ T' → Ξ ⊢ w ∷ El (dpay JT D T) → Ξ ⊢ w ∷ El (dpay JT D T')
    castP e d = ⊢-cast (cong (λ Z → El (dpay JT D Z)) e) d

  ⊢payK : (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) {J G X : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} →
          Ξ ⊢ J ∷ El ⌜Nat⌝ → Ξ ⊢ G ∷ KCtx J → XOK o Ξ J X → OAsg⊢ Ξ J θ →
          (pk : PremsK D ps o C J G X θ) → Ξ ⊢ payK D ps o C pk ∷ El (dpay JT D ⌜ premsT ps o C J G X θ ⌝ᵗ)
  ⊢payK [] nothing  C dJ dG dX dθ tt = ⊢payι ⊢JT dD ⊢unit
  ⊢payK [] (just s) C {θ = θ} dJ dG dX dθ (w , dw) =
    ⊢payσ ⊢JT dD (okPrems [] (just s) C dJ dG dX dθ) dw (⊢payι ⊢JT dD ⊢unit)
  ⊢payK (pr@(prem _ _ _ _ _) ∷ ps) s C {θ = θ} dJ dG dX dθ ((r , dr) , pk) =
    ⊢payρ ⊢JT dD (okPrems (pr ∷ ps) s C {θ = θ} dJ dG dX dθ) dr (⊢payK ps s C dJ dG dX dθ pk)
  ⊢payK (cond c ∷ ps) s C {J} {G} {X} {θ} dJ dG dX dθ ((w , dw) , pk) =
    ⊢payσ ⊢JT dD (okPrems (cond c ∷ ps) s C {θ = θ} dJ dG dX dθ) dw
      (castP (sym (βprems ps s C J G X θ w)) (⊢payK ps s C dJ dG dX dθ pk))

  ⊢metaPay : (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero)
             {J G X : RTm ⌊ Ξ ⌋} {θ θ' : OAsg Ψ ⌊ Ξ ⌋} (η : OAsg ms ⌊ Ξ ⌋) →
             Ξ ⊢ J ∷ El ⌜Nat⌝ → Ξ ⊢ G ∷ KCtx J → XOK o Ξ J X → OAsg⊢ Ξ J θ → OAsg⊢ Ξ J η →
             fillᵒ ms ιᴹ η θ ≗ᵒ θ' → OAsg⊢ Ξ J θ' → (pk : PremsK D ps o C J G X θ') →
             Ξ ⊢ metaTup ms η (payK D ps o C pk) ∷ El (dpay JT D ⌜ prefix ms ιᴹ ps o C J G X θ ⌝ᵗ)
  ⊢metaPay ms ιᴹ ps o C η dJ dG dX dθ dη h dθ' pk =
    ⊢metaPayAt ⊢JT dD JT-ren (λ Ξ' J G X → (Ξ' ⊢ G ∷ KCtx J) × XOK o Ξ' J X) (λ { (dG , dX) → wkG dG , ⊢X^ʷ o dX })
               ms ιᴹ ps o C (λ { dJ (dG , dX) dθ → okPrems ps o C dJ dG dX dθ }) η dJ (dG , dX) dθ dη h
               (⊢payK ps o C dJ dG dX dθ' pk)

------------------------------------------------------------------------
-- 4. ★ THE ROW'S PAYLOAD, every rule
------------------------------------------------------------------------

rowPay : ∀ {s} {c : KCon s} (R : Rule c) {Ξ : Ctx} (D : RTm ⌊ Ξ ⌋) (j p cl : RTm ⌊ Ξ ⌋) (η : OAsg (metas R) ⌊ Ξ ⌋) →
         PremsK D (prems R) (kcls s) (concl R) j (fst cl) (snd cl) (fieldsᵒ (kfields c) p ++ᵒ η) → RTm ⌊ Ξ ⌋
rowPay {s} R D j p cl η pk = metaTup (metas R) η (payK D (prems R) (kcls s) (concl R) pk)

⊢rowPay : ∀ {s} {c : KCon s} (R : Rule c) {Ξ : Ctx} {D : RTm ⌊ Ξ ⌋} → Ξ ⊢ D ∷ DescF JT →
          {q j p cl : RTm ⌊ Ξ ⌋} → Ξ ⊢ j ∷ El ⌜Nat⌝ →
          Ξ ⊢ p ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ cl ∷ El (CTat ((tag (srtK s)) ,ₚ j)) →
          (η : OAsg (metas R) ⌊ Ξ ⌋) → OAsg⊢ Ξ j η →
          (pk : PremsK D (prems R) (kcls s) (concl R) j (fst cl) (snd cl) (fieldsᵒ (kfields c) p ++ᵒ η)) →
          Ξ ⊢ rowPay R D j p cl η pk ∷ El (dpay JT D ⌜ rowOf R q j p cl ⌝ᵗ)
⊢rowPay {s} {c} R dD {q} {j} {p} {cl} dj dp dc η dη pk =
  ⊢metaPay dD (metas R) (inr (fms (kfields c))) (prems R) (kcls s) (concl R) η dj (⊢ctxOf dc) (xok s dc)
    (⊢++ᵒ dj {θ = fieldsᵒ (kfields c) p} (⊢fieldsᵒ dj (kfields c) dp) (⊢dummies dj (metas R))) dη
    (fill-row (fms (kfields c)) (metas R) (fieldsᵒ (kfields c) p) η)
    (⊢++ᵒ dj {θ = fieldsᵒ (kfields c) p} (⊢fieldsᵒ dj (kfields c) dp) dη) pk
