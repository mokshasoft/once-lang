-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.BudgetApex — a machine whose fuelled runs show, at every
-- round budget, what the meaning's budgeted run shows has the meaning's trace
-- (plan 0.119 D5).
--
-- The meaning is a run that need not stop (`T∞`); the backend relates the
-- binary to it one budget at a time (`Once.Denotation.Approx`), and where the
-- budget cuts the run, the machine has taken (all but one of) a step per
-- silent step. `Once.Adequacy.FuelTrace` turns that into `⊑ᵗ` (D374: the
-- binary may end `exhausted` where the meaning goes on); this module only
-- lines the two machines up — the binary's, and the trace
-- machine of the meaning (`TraceTr.δ∞`), whose fuelled run IS the budgeted run
-- (`TraceTr.approx-run`). The budget is read one higher to absorb the step.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.Adequacy.BudgetApex (tn : TargetNum) where

open import Data.List.Base using ([]; _++_; map)
open import Data.List.Properties using (map-++)
open import Data.Maybe.Base using (nothing; just)
open import Function.Base using (case_of_)
import Data.Nat.Properties
open import Data.Nat using (ℕ; suc; _≤_; s≤s)
open import Data.Nat.Properties using (≤-pred; ≤-trans)
open import Data.Product.Base using (Σ-syntax; ∃-syntax; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans; sym; cong)

open import Once.IR.Semantics.Trace using (Interp; run)
open import Once.IR.Semantics.Iterative using (T∞)
open T∞ using (force)
open import Once.Spec.Trace using (_⊑ᵗ⟨_⟩_; exhausted)
open import Once.Denotation.Approx using (approx)
open import Once.Denotation.TraceTr tn using (δ∞; trT∞; obsAp; approx-run)
open import Once.Adequacy.MachineTrace using (Step; module Machine)
open import Once.Adequacy.FuelTrace using (Obs; module Fuel; module Agree)
import Once.IR.Semantics.Event as Ev

private
  toEvent = Ev.toEvent (TargetNum.float-format tn)
open import Once.IR.Semantics.Out using (Out)
import Once.IR.Semantics.Out as Out

------------------------------------------------------------------------
-- Up to running out (D374; plan 0.123 A.4): at every round budget the
-- machine's run shows what the meaning's budgeted run shows, or it ENDED
-- `exhausted` after calls the meaning's run makes first. The machine follows
-- the meaning's trace up to running out.
------------------------------------------------------------------------

-- The machine's run ran out after a prefix of the meaning's calls.
RanOutOf : Obs → Obs → Set
RanOutOf o₁ o₂ = proj₂ o₁ ≡ just exhausted × ∃[ rest ] (proj₁ o₁ ++ rest ≡ proj₁ o₂)

BudgetFact⊑ : ∀ {S : Set} (δ : S → Step S) (c₀ : S) (ι : Interp) {X : Set} (m : T∞ X) → Set
BudgetFact⊑ δ c₀ ι m =
  ∀ k → Σ[ j ∈ ℕ ] k ≤ j ×
        Σ[ M ∈ ℕ ] ((Fuel.runN δ M c₀ ≡ obsAp (run ι [] (approx j m)))
                     ⊎ RanOutOf (Fuel.runN δ M c₀) (obsAp (run ι [] (approx j m))))
                  × (proj₂ (Fuel.runN δ M c₀) ≡ nothing → k ≤ suc M)

budget-apex-⊑ : ∀ {S : Set} (δ : S → Step S) (c₀ : S) (ι : Interp) {X : Set} (m : T∞ X)
              → BudgetFact⊑ δ c₀ ι m
              → Machine.trace δ c₀ ⊑ᵗ⟨ _≡_ ⟩ trT∞ ι [] m
budget-apex-⊑ δ c₀ ι {X} m fact = Agree.agree-⊑ δ (δ∞ ι {X}) ag
  where
    ≤-pred′ : ∀ {a b} → suc a ≤ b → a ≤ b
    ≤-pred′ {b = suc b} (s≤s p) = Data.Nat.Properties.m≤n⇒m≤1+n p
    rel′ : ∀ {j M n} → Fuel.runN (δ∞ ι {X}) n ([] , force m) ≡ obsAp (run ι [] (approx j m))
         → (Fuel.runN δ M c₀ ≡ obsAp (run ι [] (approx j m)))
           ⊎ RanOutOf (Fuel.runN δ M c₀) (obsAp (run ι [] (approx j m)))
         → (Fuel.runN δ M c₀ ≡ Fuel.runN (δ∞ ι {X}) n ([] , force m))
           ⊎ Agree.RanOutAt δ (δ∞ ι {X}) (Fuel.runN δ M c₀) (Fuel.runN (δ∞ ι {X}) n ([] , force m))
    rel′ eN (inj₁ eM)                = inj₁ (trans eM (sym eN))
    rel′ eN (inj₂ (ex , rest , req)) = inj₂ (ex , rest , trans req (sym (cong proj₁ eN)))

    ag : Agree.BudgetSub δ (δ∞ ι {X}) c₀ ([] , force m)
    ag k = case fact (suc k) of λ where
      (j , kj , M , rel , cM) → case approx-run ι j [] m of λ where
        (n , eN , cN) → M , n , rel′ {j} {M} {n} eN rel , (λ c → ≤-pred (cM c))
                      , (λ c → ≤-pred′ (≤-trans kj (cN (trans (sym (cong proj₂ eN)) c))))

-- THE FACT AT A BUDGET, from a run that agrees with the flat run or ran out
-- after a prefix of its calls (the engine's `AgreeAt`, spelled out): the
-- machine's fuelled run is the concrete run read as the Spec's calls, and the
-- flat run so read is the meaning's budgeted run. One proof for every arch.
budget-fact-of : ∀ {S : Set} (δ : S → Step S) (c₀ : S) (ι : Interp) {X : Set} (m : T∞ X) (j k M c : ℕ)
               → (conc flatO : Out)
               → Fuel.runN δ M c₀ ≡ (map toEvent (proj₁ conc) , proj₂ conc)
               → (map toEvent (proj₁ flatO) , proj₂ flatO) ≡ obsAp (run ι [] (approx j m))
               → (proj₂ (obsAp (run ι [] (approx j m))) ≡ nothing → k ≤ c)
               → ((conc ≡ flatO × c ≤ suc M) ⊎ Out.RanOutOf conc flatO)
               → Σ[ M′ ∈ ℕ ] ((Fuel.runN δ M′ c₀ ≡ obsAp (run ι [] (approx j m)))
                              ⊎ RanOutOf (Fuel.runN δ M′ c₀) (obsAp (run ι [] (approx j m))))
                           × (proj₂ (Fuel.runN δ M′ c₀) ≡ nothing → k ≤ suc M′)
budget-fact-of δ c₀ ι m j k M c conc flatO eR eF cut (inj₁ (eq , b)) =
  M , inj₁ E , λ nc → ≤-trans (cut (trans (sym (cong proj₂ E)) nc)) b
  where E = trans eR (trans (cong (λ o → map toEvent (proj₁ o) , proj₂ o) eq) eF)
budget-fact-of δ c₀ ι m j k M c conc flatO eR eF cut (inj₂ (ex , rest , req)) =
  M , inj₂ ( trans (cong proj₂ eR) ex
           , map toEvent rest
           , trans (cong (λ o → proj₁ o ++ map toEvent rest) eR)
               (trans (sym (map-++ toEvent (proj₁ conc) rest))
                 (trans (cong (map toEvent) req) (cong proj₁ eF))) )
    , λ nc → absurd (trans (sym nc) (trans (cong proj₂ eR) ex))
  where absurd : ∀ {A : Set} → nothing ≡ just exhausted → A
        absurd ()
