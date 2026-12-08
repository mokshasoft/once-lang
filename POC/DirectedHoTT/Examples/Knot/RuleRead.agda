-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ STAGE d1 (SPIKE-GENERIC-SYNTAX §7.4): the OBJECT
-- READING of a rule expression (`Spec/Rule`'s `Ex`), at depth `J + k`.
--
--   node c es   ↦  conₗ (kix c) (the fields' readings)
--   mvi m       ↦  the assigned object term
--   mvw⁰ k m    ↦  k single weakenings (`wk`, the Spec's `wkⁿ`)
--   mvw¹/² k m  ↦  `trav` by `LIFT` of `WKᵏ` (its own binders kept)
--   mv m as     ↦  `trav` by a `CONS` chain over `WKᵏ` (the Spec's `msub`)
--   lv x        ↦  the variable node at `x`
--
-- Its law (`⟪⟫ᴷ-sub`) and its typing (`⊢⟪⟫ᴷ`) are each ONE recursion on
-- expressions: no clause per former.  Rows (d2) are built from these.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.RuleRead (𝒮 : Defs) (wf : WfK 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢wk; ⊢-cast )
import DirectedHoTT.Spec.Bind as G
open G using ( _⋯_ )
open import DirectedHoTT.Spec.Rules
  using ( Meta; mt; mn; _∋ᴹ_; Ex; ExF; MArgs; lv; mvi; mvw⁰; mvw¹; mvw²; mv; node; op; ⟨⟩; _,ᶠ_; _∷ⁿᶠ_; []ᵐ; _,ᵐ_; _⊕_ )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( nsucs; nsucs-sub; tag-sub; SD; ⊢nsucs; Args; a[]; a-rec; a-nat; ⊢conSyn )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( conₗ; v₀; Lt; lt-z; lt-s )
open import DirectedHoTT.Lib.NatNum 𝒮 (Defs.size 𝒮) using ( num; num-sub; ⊢num )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( KSig; KOK; SD-sub; K )
open import DirectedHoTT.Examples.Knot.Sub 𝒮 wf using ( CONS; IDS; vnode; subKit; trav; ⊢trav; ⊢vnode; fromSK; Env; ⊢CONS· )
open import DirectedHoTT.Examples.Knot.SubEnv 𝒮 wf using ( trav-sub )
open import DirectedHoTT.Examples.Knot.Ren 𝒮 wf using ( wk; wk-sub; ⊢wkS )
import DirectedHoTT.Lib.NatCode 𝒮 (Defs.size 𝒮) as ᴵNatCode
open ᴵNatCode using ( toI; fromI; ⊢isuc )
open import DirectedHoTT.Lib.SynTrav 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( module Trav; Vat )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix; kshape; shOf; KPos; kpos; kg )

private
  variable
    Δ Θ : Cx

------------------------------------------------------------------------
-- The object pieces
------------------------------------------------------------------------

open Trav KOK subKit using ( LIFT; ⊢LIFT· )

-- an object assignment: each metavariable's object term
OAsg : List Meta → Cx → Set
OAsg Ψ Δ = ∀ {m} → Ψ ∋ᴹ m → RTm Δ

_^ᵒ_ : ∀ {Ψ} → OAsg Ψ Δ → Sub Δ Θ → OAsg Ψ Θ
(θ ^ᵒ σ) m = subTm σ (θ m)

-- a local variable, as a Fin code
finK : ∀ {k} → Var (ε ⋯ k) → RTm Δ
finK {k = zero} ()
finK {k = suc k} vz     = fzero
finK {k = suc k} (vs x) = fsuc (finK x)

fsucs : ℕ → RTm Δ → RTm Δ
fsucs zero    x = x
fsucs (suc k) x = fsuc (fsucs k x)

-- `vs^k` : Env d (d + k)
WKN : ℕ → RTm Δ
WKN k = lam (vnode (fsucs k v₀))

-- `k` single weakenings (the Spec's `wkⁿ`)
wks : ℕ → ℕ → RTm Δ → RTm Δ → RTm Δ
wks zero    s J t = t
wks (suc k) s J t = wk s (nsucs k J) (wks k s J t)

LIFTᵒ : RTm Δ → RTm Δ → RTm Δ → RTm Δ
LIFTᵒ e d f = app (app (app LIFT e) d) f

CONSᵒ : RTm Δ → RTm Δ → RTm Δ → RTm Δ → RTm Δ
CONSᵒ e d u f = app (app (app (app CONS e) d) u) f

------------------------------------------------------------------------
-- ★ THE OBJECT READING of a rule expression, at depth `J + k`
------------------------------------------------------------------------

⟪_⟫ᴷ  : ∀ {Ψ s k} → Ex Ψ s k → RTm Δ → OAsg Ψ Δ → RTm Δ
⟪_⟫ᴷᶠ : ∀ {Ψ k fs} → ExF Ψ k fs → RTm Δ → OAsg Ψ Δ → RTm Δ
envK  : ∀ {Ψ k j} → MArgs Ψ k j → RTm Δ → OAsg Ψ Δ → RTm Δ

⟪ lv x ⟫ᴷ            J θ = vnode (finK x)
⟪ mvi m ⟫ᴷ           J θ = θ m
⟪ mvw⁰ {s} k m ⟫ᴷ    J θ = wks k (srtK s) J (θ m)
⟪ mvw¹ {s} k m ⟫ᴷ    J θ = trav (srtK s) (nsuc J) (θ m) (nsuc (nsucs k J)) (LIFTᵒ (nsucs k J) J (WKN k))
⟪ mvw² {s} k m ⟫ᴷ    J θ =
  trav (srtK s) (nsuc (nsuc J)) (θ m) (nsuc (nsuc (nsucs k J)))
       (LIFTᵒ (nsuc (nsucs k J)) (nsuc J) (LIFTᵒ (nsucs k J) J (WKN k)))
⟪ mv {s} {k} {j} m as ⟫ᴷ J θ = trav (srtK s) (nsucs j J) (θ m) (nsucs k J) (envK as J θ)
⟪ node c es ⟫ᴷ       J θ = conₗ (kix c) (⟪ es ⟫ᴷᶠ J θ)
⟪ op () e ⟫ᴷ         J θ

⟪ ⟨⟩ ⟫ᴷᶠ       J θ = unit
⟪ e ,ᶠ es ⟫ᴷᶠ  J θ = pair (⟪ e ⟫ᴷ J θ) (⟪ es ⟫ᴷᶠ J θ)
⟪ n ∷ⁿᶠ es ⟫ᴷᶠ J θ = pair (num n) (⟪ es ⟫ᴷᶠ J θ)

envK {k = k} []ᵐ                 J θ = WKN k
envK {k = k} (_,ᵐ_ {j = j} as a) J θ = CONSᵒ (nsucs k J) (nsucs j J) (⟪ a ⟫ᴷ J θ) (envK as J θ)

------------------------------------------------------------------------
-- ★ THE LAW: the object reading commutes with substitution, ONCE
------------------------------------------------------------------------

private
  opaque
    unfolding SD
    CONS-sub : (σ : Sub Δ Θ) → subTm σ (CONS {Δ}) ≡ CONS
    CONS-sub σ = refl
    LIFT-sub : (σ : Sub Δ Θ) → subTm σ (LIFT {Δ}) ≡ LIFT
    LIFT-sub σ = refl


finK-sub : ∀ {k} (σ : Sub Δ Θ) (x : Var (ε ⋯ k)) → subTm σ (finK {Δ} x) ≡ finK x
finK-sub {k = zero} σ ()
finK-sub {k = suc k} σ vz     = refl
finK-sub {k = suc k} σ (vs x) = cong fsuc (finK-sub σ x)

fsucs-sub : (σ : Sub Δ Θ) (k : ℕ) (x : RTm Δ) → subTm σ (fsucs k x) ≡ fsucs k (subTm σ x)
fsucs-sub σ zero    x = refl
fsucs-sub σ (suc k) x = cong fsuc (fsucs-sub σ k x)

WKN-sub : (σ : Sub Δ Θ) (k : ℕ) → subTm σ (WKN {Δ} k) ≡ WKN k
WKN-sub σ k = cong (λ x → lam (vnode x)) (fsucs-sub (extS σ) k v₀)

wks-sub : (σ : Sub Δ Θ) (k s : ℕ) (J t : RTm Δ) → subTm σ (wks k s J t) ≡ wks k s (subTm σ J) (subTm σ t)
wks-sub σ zero    s J t = refl
wks-sub σ (suc k) s J t =
  trans (wk-sub σ s (nsucs k J) (wks k s J t)) (cong₂ (wk s) (nsucs-sub σ k J) (wks-sub σ k s J t))

LIFTᵒ-sub : (σ : Sub Δ Θ) (e d f : RTm Δ) → subTm σ (LIFTᵒ e d f) ≡ LIFTᵒ (subTm σ e) (subTm σ d) (subTm σ f)
LIFTᵒ-sub σ e d f = cong (λ L → app (app (app L (subTm σ e)) (subTm σ d)) (subTm σ f)) (LIFT-sub σ)

CONSᵒ-sub : (σ : Sub Δ Θ) (e d u f : RTm Δ) → subTm σ (CONSᵒ e d u f) ≡ CONSᵒ (subTm σ e) (subTm σ d) (subTm σ u) (subTm σ f)
CONSᵒ-sub σ e d u f = cong (λ C → app (app (app (app C (subTm σ e)) (subTm σ d)) (subTm σ u)) (subTm σ f)) (CONS-sub σ)

⟪⟫ᴷ-sub  : ∀ {Ψ s k} (σ : Sub Δ Θ) (e : Ex Ψ s k) (J : RTm Δ) (θ : OAsg Ψ Δ) →
           subTm σ (⟪ e ⟫ᴷ J θ) ≡ ⟪ e ⟫ᴷ (subTm σ J) (θ ^ᵒ σ)
⟪⟫ᴷᶠ-sub : ∀ {Ψ k fs} (σ : Sub Δ Θ) (es : ExF Ψ k fs) (J : RTm Δ) (θ : OAsg Ψ Δ) →
           subTm σ (⟪ es ⟫ᴷᶠ J θ) ≡ ⟪ es ⟫ᴷᶠ (subTm σ J) (θ ^ᵒ σ)
envK-sub : ∀ {Ψ k j} (σ : Sub Δ Θ) (as : MArgs Ψ k j) (J : RTm Δ) (θ : OAsg Ψ Δ) →
           subTm σ (envK as J θ) ≡ envK as (subTm σ J) (θ ^ᵒ σ)

⟪⟫ᴷ-sub σ (lv x) J θ = cong vnode (finK-sub σ x)
⟪⟫ᴷ-sub σ (mvi m) J θ = refl
⟪⟫ᴷ-sub σ (mvw⁰ {s} k m) J θ = wks-sub σ k (srtK s) J (θ m)
⟪⟫ᴷ-sub σ (mvw¹ {s} k m) J θ =
  trans (trav-sub σ (srtK s) (nsuc J) (θ m) (nsuc (nsucs k J)) (LIFTᵒ (nsucs k J) J (WKN k)))
        (cong₂ (λ e f → trav (srtK s) (nsuc (subTm σ J)) (subTm σ (θ m)) (nsuc e) f) (nsucs-sub σ k J)
               (trans (LIFTᵒ-sub σ (nsucs k J) J (WKN k)) (cong₂ (λ e f → LIFTᵒ e (subTm σ J) f) (nsucs-sub σ k J) (WKN-sub σ k))))
⟪⟫ᴷ-sub σ (mvw² {s} k m) J θ =
  trans (trav-sub σ (srtK s) (nsuc (nsuc J)) (θ m) (nsuc (nsuc (nsucs k J)))
                  (LIFTᵒ (nsuc (nsucs k J)) (nsuc J) (LIFTᵒ (nsucs k J) J (WKN k))))
        (cong₂ (λ e f → trav (srtK s) (nsuc (nsuc (subTm σ J))) (subTm σ (θ m)) (nsuc (nsuc e)) f) (nsucs-sub σ k J)
               (trans (LIFTᵒ-sub σ (nsuc (nsucs k J)) (nsuc J) (LIFTᵒ (nsucs k J) J (WKN k)))
                      (cong₂ (λ e f → LIFTᵒ (nsuc e) (nsuc (subTm σ J)) f) (nsucs-sub σ k J)
                             (trans (LIFTᵒ-sub σ (nsucs k J) J (WKN k))
                                    (cong₂ (λ e f → LIFTᵒ e (subTm σ J) f) (nsucs-sub σ k J) (WKN-sub σ k))))))
⟪⟫ᴷ-sub σ (mv {s} {k} {j} m as) J θ =
  trans (trav-sub σ (srtK s) (nsucs j J) (θ m) (nsucs k J) (envK as J θ))
        (cong₃ (λ d e f → trav (srtK s) d (subTm σ (θ m)) e f) (nsucs-sub σ j J) (nsucs-sub σ k J) (envK-sub σ as J θ))
⟪⟫ᴷ-sub σ (node c es) J θ =
  cong₂ (λ t p → con (pair t p)) (tag-sub σ (kix c)) (⟪⟫ᴷᶠ-sub σ es J θ)
⟪⟫ᴷ-sub σ (op () e) J θ

⟪⟫ᴷᶠ-sub σ ⟨⟩ J θ = refl
⟪⟫ᴷᶠ-sub σ (e ,ᶠ es) J θ = cong₂ pair (⟪⟫ᴷ-sub σ e J θ) (⟪⟫ᴷᶠ-sub σ es J θ)
⟪⟫ᴷᶠ-sub σ (n ∷ⁿᶠ es) J θ = cong₂ pair (num-sub σ n) (⟪⟫ᴷᶠ-sub σ es J θ)

envK-sub {k = k} σ []ᵐ J θ = WKN-sub σ k
envK-sub {k = k} σ (_,ᵐ_ {j = j} as a) J θ =
  trans (CONSᵒ-sub σ (nsucs k J) (nsucs j J) (⟪ a ⟫ᴷ J θ) (envK as J θ))
        (cong₄ CONSᵒ (nsucs-sub σ k J) (nsucs-sub σ j J) (⟪⟫ᴷ-sub σ a J θ) (envK-sub σ as J θ))

-- the reading depends on an assignment only through its values
_≗ᵒ_ : ∀ {Ψ} → OAsg Ψ Δ → OAsg Ψ Δ → Set
_≗ᵒ_ {Ψ = Ψ} θ θ' = ∀ {m} (x : Ψ ∋ᴹ m) → θ x ≡ θ' x

⟪⟫ᴷ-cong  : ∀ {Ψ s k} (e : Ex Ψ s k) (J : RTm Δ) {θ θ' : OAsg Ψ Δ} → θ ≗ᵒ θ' → ⟪ e ⟫ᴷ J θ ≡ ⟪ e ⟫ᴷ J θ'
⟪⟫ᴷᶠ-cong : ∀ {Ψ k fs} (es : ExF Ψ k fs) (J : RTm Δ) {θ θ' : OAsg Ψ Δ} → θ ≗ᵒ θ' → ⟪ es ⟫ᴷᶠ J θ ≡ ⟪ es ⟫ᴷᶠ J θ'
envK-cong : ∀ {Ψ k j} (as : MArgs Ψ k j) (J : RTm Δ) {θ θ' : OAsg Ψ Δ} → θ ≗ᵒ θ' → envK as J θ ≡ envK as J θ'

⟪⟫ᴷ-cong (lv x) J h = refl
⟪⟫ᴷ-cong (mvi m) J h = h m
⟪⟫ᴷ-cong (mvw⁰ {s} k m) J h = cong (wks k (srtK s) J) (h m)
⟪⟫ᴷ-cong (mvw¹ {s} k m) J h =
  cong (λ t → trav (srtK s) (nsuc J) t (nsuc (nsucs k J)) (LIFTᵒ (nsucs k J) J (WKN k))) (h m)
⟪⟫ᴷ-cong (mvw² {s} k m) J h =
  cong (λ t → trav (srtK s) (nsuc (nsuc J)) t (nsuc (nsuc (nsucs k J)))
                   (LIFTᵒ (nsuc (nsucs k J)) (nsuc J) (LIFTᵒ (nsucs k J) J (WKN k)))) (h m)
⟪⟫ᴷ-cong (mv {s} {k} {j} m as) J h =
  cong₂ (λ t f → trav (srtK s) (nsucs j J) t (nsucs k J) f) (h m) (envK-cong as J h)
⟪⟫ᴷ-cong (node c es) J h = cong (conₗ (kix c)) (⟪⟫ᴷᶠ-cong es J h)
⟪⟫ᴷ-cong (op () e) J h

⟪⟫ᴷᶠ-cong ⟨⟩ J h = refl
⟪⟫ᴷᶠ-cong (e ,ᶠ es) J h = cong₂ pair (⟪⟫ᴷ-cong e J h) (⟪⟫ᴷᶠ-cong es J h)
⟪⟫ᴷᶠ-cong (n ∷ⁿᶠ es) J h = cong (pair (num n)) (⟪⟫ᴷᶠ-cong es J h)

envK-cong []ᵐ J h = refl
envK-cong {k = k} (_,ᵐ_ {j = j} as a) J h =
  cong₂ (CONSᵒ (nsucs k J) (nsucs j J)) (⟪⟫ᴷ-cong a J h) (envK-cong as J h)

-- the law, with the substituted assignment given pointwise
⟪⟫ᴷ-sub' : ∀ {Ψ s k} (σ : Sub Δ Θ) (e : Ex Ψ s k) (J : RTm Δ) (θ : OAsg Ψ Δ) {θ' : OAsg Ψ Θ} →
           (θ ^ᵒ σ) ≗ᵒ θ' → subTm σ (⟪ e ⟫ᴷ J θ) ≡ ⟪ e ⟫ᴷ (subTm σ J) θ'
⟪⟫ᴷ-sub' σ e J θ h = trans (⟪⟫ᴷ-sub σ e J θ) (⟪⟫ᴷ-cong e (subTm σ J) h)

------------------------------------------------------------------------
-- ★ THE TYPING: the reading of a well-sorted expression is a Knot term
--   at its depth, ONCE (no clause per former)
------------------------------------------------------------------------

ltK : (s : Srt) → Lt (srtK s) 2
ltK ty = lt-z
ltK tm = lt-s lt-z

-- what an object assignment's entries are
MTy : Meta → RTm Δ → RTy Δ
MTy (mt s b) J = K (srtK s) (nsucs b J)
MTy mn       J = El ⌜Nat⌝

OAsg⊢ : ∀ {Ψ} (Ξ : Ctx) → RTm ⌊ Ξ ⌋ → OAsg Ψ ⌊ Ξ ⌋ → Set
OAsg⊢ {Ψ} Ξ J θ = ∀ {m} (x : Ψ ∋ᴹ m) → Ξ ⊢ θ x ∷ MTy m J

nsucs-ren : (ρ : Ren Δ Θ) (k : ℕ) (t : RTm Δ) → renTm ρ (nsucs k t) ≡ nsucs k (renTm ρ t)
nsucs-ren ρ zero    t = refl
nsucs-ren ρ (suc k) t = cong nsuc (nsucs-ren ρ k t)

nsucs-⊕ : (k b : ℕ) (J : RTm Δ) → nsucs (k ⊕ b) J ≡ nsucs b (nsucs k J)
nsucs-⊕ k zero    J = refl
nsucs-⊕ k (suc b) J = cong nsuc (nsucs-⊕ k b J)

module _ {Ξ : Ctx} {J : RTm ⌊ Ξ ⌋} (dJ : Ξ ⊢ J ∷ El ⌜Nat⌝) where

  ⊢finK : ∀ {k} (x : Var (ε ⋯ k)) → Ξ ⊢ finK x ∷ Fin (nsucs k J)
  ⊢finK {k = zero} ()
  ⊢finK {k = suc k} vz     = ⊢fzero (fromI (⊢nsucs k dJ))
  ⊢finK {k = suc k} (vs x) = ⊢fsuc (⊢finK x)

  ⊢fsucs : {Θ : Ctx} {n x : RTm ⌊ Θ ⌋} (k : ℕ) → Θ ⊢ x ∷ Fin n → Θ ⊢ fsucs k x ∷ Fin (nsucs k n)
  ⊢fsucs zero    dx = dx
  ⊢fsucs (suc k) dx = ⊢fsuc (⊢fsucs k dx)

  ⊢WKN : (k : ℕ) → Ξ ⊢ WKN k ∷ Env J (nsucs k J)
  ⊢WKN k =
    ⊢lam (ty-Fin (fromI dJ))
      (⊢-cast (cong (Vat _) (sym (nsucs-ren vs k J)))
        (fromSK (⊢vnode (⊢nsucs k (⊢wk dJ)) (⊢fsucs k (⊢var here)))))

  ⊢wks : (k : ℕ) (s : Srt) {t : RTm ⌊ Ξ ⌋} → Ξ ⊢ t ∷ K (srtK s) J → Ξ ⊢ wks k (srtK s) J t ∷ K (srtK s) (nsucs k J)
  ⊢wks zero    s dt = dt
  ⊢wks (suc k) s dt = ⊢wkS (ltK s) (⊢nsucs k dJ) (⊢wks k s dt)

  module _ {Ψ : List Meta} {θ : OAsg Ψ ⌊ Ξ ⌋} (dθ : OAsg⊢ Ξ J θ) where

    ⊢⟪⟫ᴷ  : ∀ {s k} (e : Ex Ψ s k) → Ξ ⊢ ⟪ e ⟫ᴷ J θ ∷ K (srtK s) (nsucs k J)
    ⊢⟪⟫ᴷᶠ : ∀ {k fs} (es : ExF Ψ k fs) → Args Ξ 2 KSig (nsucs k J) (shOf fs) (⟪ es ⟫ᴷᶠ J θ)
    ⊢envK : ∀ {k j} (as : MArgs Ψ k j) → Ξ ⊢ envK as J θ ∷ Env (nsucs j J) (nsucs k J)

    ⊢⟪⟫ᴷ {k = k} (lv x) = ⊢vnode (⊢nsucs k dJ) (⊢finK x)
    ⊢⟪⟫ᴷ (mvi m) = dθ m
    ⊢⟪⟫ᴷ (mvw⁰ {s} k m) = ⊢wks k s (dθ m)
    ⊢⟪⟫ᴷ (mvw¹ {s} k m) =
      ⊢trav (ltK s) (⊢isuc dJ) (dθ m) (⊢isuc (⊢nsucs k dJ)) (⊢LIFT· (⊢nsucs k dJ) dJ (⊢WKN k))
    ⊢⟪⟫ᴷ (mvw² {s} k m) =
      ⊢trav (ltK s) (⊢isuc (⊢isuc dJ)) (dθ m) (⊢isuc (⊢isuc (⊢nsucs k dJ)))
            (⊢LIFT· (⊢isuc (⊢nsucs k dJ)) (⊢isuc dJ) (⊢LIFT· (⊢nsucs k dJ) dJ (⊢WKN k)))
    ⊢⟪⟫ᴷ (mv {s} {k} {j} m as) = ⊢trav (ltK s) (⊢nsucs j dJ) (dθ m) (⊢nsucs k dJ) (⊢envK as)
    ⊢⟪⟫ᴷ {s} {k} (node c es) = ⊢conSyn KOK (kg s) (KPos.pos (kpos c)) (⊢nsucs k dJ) (⊢⟪⟫ᴷᶠ es)
    ⊢⟪⟫ᴷ (op () e)

    ⊢⟪⟫ᴷᶠ ⟨⟩ = a[]
    ⊢⟪⟫ᴷᶠ {k} (_,ᶠ_ {s} {b} e es) = a-rec (⊢-cast (cong (K (srtK s)) (nsucs-⊕ k b J)) (⊢⟪⟫ᴷ e)) (⊢⟪⟫ᴷᶠ es)
    ⊢⟪⟫ᴷᶠ (n ∷ⁿᶠ es) = a-nat (toI (⊢num n)) (⊢⟪⟫ᴷᶠ es)

    ⊢envK {k} []ᵐ = ⊢WKN k
    ⊢envK {k} (_,ᵐ_ {j = j} as a) = ⊢CONS· (⊢nsucs k dJ) (⊢nsucs j dJ) (fromSK (⊢⟪⟫ᴷ a)) (⊢envK as)
