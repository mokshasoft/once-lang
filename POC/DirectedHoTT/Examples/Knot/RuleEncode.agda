-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ STAGE d4 (SPIKE-GENERIC-SYNTAX §7.4): the typing
-- family's CONSTRUCTORS, once.  A rule's row is `rowOf (rules c r)` at its
-- position in the former's row (`nthRule`), the former's row is the
-- table's at its tag (`rowAt`), and its payload is `rowPay` (d3c):
--
--   conRule   every rule of every former
--   convCon   a term former's conversion row (after its rules)
--   con⊢var / conv⊢var   the variable's two rows (not a rule)
--
-- `ref`'s rows are `RefCon`'s.  No definition per rule.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.RuleEncode (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst; Σ; _,_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Spec.Rules using ( RIx; rules; metas; prems; concl; kcls )
open import DirectedHoTT.Spec.Reduction 𝒮 using ( βfst; βsnd )
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( red→≅ᵀ; ⟶ᵀ*-El )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( conₗ; tag; lt-z; lt-s; v₀; v₁; v₂; v₃; _,ₚ_; nth-z; nth-s )
  renaming ( [] to []ᶜ; _∷_ to _∷ᶜ_ )
open import DirectedHoTT.Lib.SynFib 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( ⊢conRowₖ; Row )
open import DirectedHoTT.Lib.SynRed 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( mono-by; σₗ; _∷ʳ_; []ʳ )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( PayV )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( SI; SD; ⊢SK→IMu; atᵍ; atʰ; a-v )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( KSig; K; ⊢kix; sh-kvar; ok-kvar; kvar )
open import DirectedHoTT.Examples.Knot.Ctors 𝒮 wf using ( ⊢kvar )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( KCtx )
open import DirectedHoTT.Examples.Knot.Lookup 𝒮 wf using ( rows )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( JT; ⊢JT; CTat; ixJ; ⊢ixJ; tmIx; ⊢tmIx; ⊢cTm; ⊢payK )
open import DirectedHoTT.Examples.Knot.Judge 𝒮 wf core using ( D⊢; ⊢D⊢; fibK )
open import DirectedHoTT.Examples.Knot.JudgeConv 𝒮 wf core using ( TCVat; ⊢payTCVat; ⌜∋⌝; ⌜∋⌝-sub )
open import DirectedHoTT.Examples.Knot.Conv 𝒮 wf core using ( ⌜≅ᵀ⌝ )
open import DirectedHoTT.Examples.Knot.QSig 𝒮 wf using ( ⌜TSig⌝; sigT )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix; kshape; KPos; kpos; kg )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( OAsg; OAsg⊢; ltK )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( fieldsᵒ; _++ᵒ_ )
open import DirectedHoTT.Examples.Knot.RuleCon 𝒮 wf core using ( PremsK; rowPay; ⊢rowPay )
open import DirectedHoTT.Examples.Knot.JudgeRows 𝒮 wf core
  using ( T⊢var; okT⊢var; varCs; allVar; ruleCs; ruleAll; allR; len; memIx; memR; nthRule; nthTail; rowAt; RowLaw; rowLaw )

-- the variable's lookup premise, read at the fibre's sources
∋R : {Δ : Cx} {j g x f : RTm Δ} → ⌜∋⌝ j (fst (g ,ₚ x)) (fst (f ,ₚ unit)) (snd (g ,ₚ x)) ⟶* ⌜∋⌝ j g f x
∋R {j = j} {g} {x} {f} =
  mono-by {n = 4} {as = j ∷ᶜ fst (g ,ₚ x) ∷ᶜ fst (f ,ₚ unit) ∷ᶜ snd (g ,ₚ x) ∷ᶜ []ᶜ} {as' = j ∷ᶜ g ∷ᶜ f ∷ᶜ x ∷ᶜ []ᶜ}
    (⌜∋⌝ v₀ v₁ v₂ v₃)
    (⌜∋⌝-sub (σₗ (j ∷ᶜ fst (g ,ₚ x) ∷ᶜ fst (f ,ₚ unit) ∷ᶜ snd (g ,ₚ x) ∷ᶜ []ᶜ)) v₀ v₁ v₂ v₃)
    (⌜∋⌝-sub (σₗ (j ∷ᶜ g ∷ᶜ f ∷ᶜ x ∷ᶜ []ᶜ)) v₀ v₁ v₂ v₃)
    (done ∷ʳ step (βfst g x) done ∷ʳ step (βfst f unit) done ∷ʳ step (βsnd g x) done ∷ʳ []ʳ)

-- the fibre at a former with a rule IS its rules' row (the lookup law)
fibC : {Δ : Cx} {q j : RTm Δ} → ∀ {s} (c : KCon s) → RowLaw c → {p cl : RTm Δ} →
       app (D⊢ q) (ixJ ((tag (srtK s)) ,ₚ j) (conₗ (kix c) p) cl) ⟶* rows (ruleCs c (allR c) q j p cl)
fibC {q = q} {j} {s} c e {p} {cl} =
  subst (λ R → app (D⊢ q) (ixJ ((tag (srtK s)) ,ₚ j) (conₗ (kix c) p) cl) ⟶* R) (rowLaw e q j p cl)
    (fibK {s = srtK s} {k = kix c} {q = q} {j = j} {p = p} {c = cl} (kg s) (KPos.pos (kpos c)))

module _ {Ξ : Ctx} {q j : RTm ⌊ Ξ ⌋} (dq : Ξ ⊢ q ∷ El ⌜TSig⌝) (dj : Ξ ⊢ j ∷ El ⌜Nat⌝) where

  ------------------------------------------------------------------------
  -- ★ every rule's constructor
  ------------------------------------------------------------------------

  conRule : ∀ {s} (c : KCon s) (r : RIx c) {p cl : RTm ⌊ Ξ ⌋} →
            Ξ ⊢ p ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ cl ∷ El (CTat ((tag (srtK s)) ,ₚ j)) →
            Ξ ⊢ conₗ (kix c) p ∷ K (srtK s) j →
            (η : OAsg (metas (rules c r)) ⌊ Ξ ⌋) → OAsg⊢ Ξ j η →
            (pk : PremsK (D⊢ q) (prems (rules c r)) (kcls s) (concl (rules c r)) j (fst cl) (snd cl) (fieldsᵒ (kfields c) p ++ᵒ η)) →
            Ξ ⊢ conₗ (memIx (memR c r)) (rowPay (rules c r) (D⊢ q) j p cl η pk)
              ∷ IMu JT (D⊢ q) (ixJ ((tag (srtK s)) ,ₚ j) (conₗ (kix c) p) cl)
  conRule {s} c r {p} {cl} dp dc dt η dη pk =
    ⊢conRowₖ (nthRule c (memR c r) q j p cl) ⊢JT (⊢D⊢ dq) (⊢ixJ (⊢kix (ltK s) dj) (⊢SK→IMu {sg = KSig} dt) dc)
      (fibC c (rowAt c r)) (ruleAll c (allR c) dq dj dp dc) (⊢rowPay (rules c r) (⊢D⊢ dq) {q = q} dj dp dc η dη pk)

  ------------------------------------------------------------------------
  -- ★ a term former's conversion row
  ------------------------------------------------------------------------

  convCon : (c : KCon tm) → RowLaw c → {p g A B d e : RTm ⌊ Ξ ⌋} →
            Ξ ⊢ p ∷ PayV (kshape c) ((tag 1) ,ₚ j) (SI 2) (SD KSig) → Ξ ⊢ g ∷ KCtx j →
            Ξ ⊢ conₗ (kix c) p ∷ K 1 j → Ξ ⊢ A ∷ K 0 j → Ξ ⊢ B ∷ K 0 j →
            Ξ ⊢ d ∷ IMu JT (D⊢ q) (tmIx j g (conₗ (kix c) p) A) → Ξ ⊢ e ∷ El (⌜≅ᵀ⌝ (sigT q) j A B) →
            Ξ ⊢ conₗ (len (allR c)) (pair A (d ,ₚ e ,ₚ unit)) ∷ IMu JT (D⊢ q) (tmIx j g (conₗ (kix c) p) B)
  convCon c eR {p} {g} {A} {B} dp dg dt dA dB dd de =
    ⊢conRowₖ (nthTail c (allR c) q j p (g ,ₚ B)) ⊢JT (⊢D⊢ dq) (⊢tmIx dj dg dt dB)
      (fibC c eR) (ruleAll c (allR c) dq dj dp (⊢cTm dj dg dB))
      (⊢payTCVat (⊢D⊢ dq) {k = kix c} dq dj dg dt dA dB dd de)

  ------------------------------------------------------------------------
  -- the variable's rows
  ------------------------------------------------------------------------

  private
    dpV : {f : RTm ⌊ Ξ ⌋} → Ξ ⊢ f ∷ Fin j → Ξ ⊢ f ,ₚ unit ∷ PayV sh-kvar ((tag 1) ,ₚ j) (SI 2) (SD KSig)
    dpV df = ⊢payK (lt-s lt-z) ok-kvar dj (a-v df)

    fibV : {f cl : RTm ⌊ Ξ ⌋} → app (D⊢ q) (ixJ ((tag 1) ,ₚ j) (kvar f) cl) ⟶* rows (varCs q j (f ,ₚ unit) cl)
    fibV {f} {cl} = fibK {s = 1} {k = 0} {q = q} {j = j} {p = f ,ₚ unit} {c = cl} (atᵍ 1) (atʰ 0)

  con⊢var : {g x f e : RTm ⌊ Ξ ⌋} → Ξ ⊢ g ∷ KCtx j → Ξ ⊢ x ∷ K 0 j → Ξ ⊢ f ∷ Fin j → Ξ ⊢ e ∷ El (⌜∋⌝ j g f x) →
            Ξ ⊢ conₗ 0 (e ,ₚ unit) ∷ IMu JT (D⊢ q) (tmIx j g (kvar f) x)
  con⊢var {g} {x} {f} {e} dg dx df de =
    ⊢conRowₖ nth-z ⊢JT (⊢D⊢ dq) (⊢tmIx dj dg (⊢kvar dj df) dx) fibV (allVar dq dj (dpV df) dc)
      (⊢payσ ⊢JT (⊢D⊢ dq) (okT⊢var {q = q} dj (dpV df) dc) (⊢conv de (csymᵀ (red→≅ᵀ (⟶ᵀ*-El ∋R))))
        (⊢payι ⊢JT (⊢D⊢ dq) ⊢unit))
    where dc = ⊢cTm dj dg dx

  conv⊢var : {g f A B d e : RTm ⌊ Ξ ⌋} → Ξ ⊢ g ∷ KCtx j → Ξ ⊢ f ∷ Fin j → Ξ ⊢ A ∷ K 0 j → Ξ ⊢ B ∷ K 0 j →
             Ξ ⊢ d ∷ IMu JT (D⊢ q) (tmIx j g (kvar f) A) → Ξ ⊢ e ∷ El (⌜≅ᵀ⌝ (sigT q) j A B) →
             Ξ ⊢ conₗ 1 (pair A (d ,ₚ e ,ₚ unit)) ∷ IMu JT (D⊢ q) (tmIx j g (kvar f) B)
  conv⊢var {g} {f} dg df dA dB dd de =
    ⊢conRowₖ (nth-s nth-z) ⊢JT (⊢D⊢ dq) (⊢tmIx dj dg (⊢kvar dj df) dB) fibV (allVar dq dj (dpV df) (⊢cTm dj dg dB))
      (⊢payTCVat (⊢D⊢ dq) {k = 0} dq dj dg (⊢kvar dj df) dA dB dd de)
