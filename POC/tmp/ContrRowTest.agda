{-# OPTIONS --safe #-}
-- tmp — E2 prototype test: the compiled rows ARE the generated ones (refl)
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module tmp.ContrRowTest (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where

open import DirectedHoTT.Prelude using ( _≡_; refl )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Rules using ( KCon )
open import DirectedHoTT.Spec.Contractions using ( CIx; module CIx; contraction )
open CIx
open import DirectedHoTT.Lib.SynFib 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Row )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( _∷_; [] )
open import DirectedHoTT.Examples.Knot.RedRowsTm 𝒮 wf core using ( comp⟶ )
open import DirectedHoTT.Examples.Knot.RedRowsTy 𝒮 wf core using ( comp⟶ᵀ )
open import tmp.ContrRow 𝒮 wf core using ( contrRow )

private variable Δ : Cx

R = λ {s} {c : KCon s} (x : CIx c) {Δ} → Row.R (contrRow (contraction x)) {Δ}

fst-row : (q j p c : RTm Δ) → (R c-βfst q j p c ∷ []) ≡ comp⟶ KCon.`fst q j p c
fst-row q j p c = refl

ordtr-rows : (q j p c : RTm Δ) →
  (R c-ordtr-z q j p c ∷ R c-ordtr-szz q j p c ∷ R c-ordtr-ssz q j p c ∷ R c-ordtr-szs q j p c ∷ R c-ordtr-sss q j p c ∷ [])
  ≡ comp⟶ KCon.`ordtr q j p c
ordtr-rows q j p c = refl

El-rows : (q j p c : RTm Δ) →
  (R c-El-⌜base⌝ q j p c ∷ R c-El-⌜Π⌝ q j p c ∷ R c-El-⌜Σ⌝ q j p c ∷ R c-El-⌜Hom⌝ q j p c ∷ R c-El-⌜Id⌝ q j p c ∷
   R c-El-⌜Nat⌝ q j p c ∷ R c-El-⌜IMu⌝ q j p c ∷ R c-El-⌜Fin⌝ q j p c ∷ R c-El-⌜Unit⌝ q j p c ∷ [])
  ≡ comp⟶ᵀ KCon.`El q j p c
El-rows q j p c = refl

Hom-rows : (q j p c : RTm Δ) →
  (R c-Hom-Nat-z q j p c ∷ R c-Hom-Nat-sz q j p c ∷ R c-Hom-Nat-ss q j p c ∷ R c-Hom-U q j p c ∷ R c-Hom-Π q j p c ∷ [])
  ≡ comp⟶ᵀ KCon.`Hom q j p c
Hom-rows q j p c = refl
