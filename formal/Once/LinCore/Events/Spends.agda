-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Events.Spends (was `Spends`, T4b) — plan 0.146 B1.5 (D449): WHAT A RUN SPENDS of a
-- budget of loop rounds, as master's `approx` counts it: a loop's continuing
-- round (`again`) spends a unit; continuing with none left is the run's cut
-- (`r-exh`, and only there); everything else spends nothing. By recursion on
-- the run (as `Machine.Plain`): `Spends r k l`, from `k` to `l` left. The
-- evaluator (`Events.Total.exec`) builds it beside each run; the budgeted soundness
-- reads it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤)
open import Data.Product.Base using (Σ; _×_)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; +-monoʳ-≤; +-assoc; +-suc; n≤1+n; m≤m+n)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Events.Spends
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (_⊕t_; _⊗t_; μt; Kone; Kb; Idf; _⊕f_; _⊗f_; shapeF; Blk; Defs; LF∙; Sig; Tm; liter; sdom; toF; ⌜_⌝; module Blk; module Defs; module Sig; module Tm)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.CoreOpt.Rewrite fmt using (WalkV; wv-L; wv-N; wv-no; walkV)
open import Once.LinCore.Events.Semantics fmt ans bw using (r-move; OpPath; Outcome; Run; RunMap; RunMapB; r-bcata; b-id; b-inl; b-inr; b-pair; b-one; b-b; b-μ; Why; again; done; ds; er; exhausted; fm-gives; fm-stop; gives; go-on; halted; m-b; m-id; m-inl; m-inr; m-one; m-pair; m-μ; r-cata; r-cata-reuse; r-cut; r-exh; r-iter; r-lend; r-op; r-opend; r-tmp; r-∘; r-⊗; stop; stopped; Γ; module OpPath; module Outcome; module Run; module RunMap; module Why; r-leaf; r-view; r-call)
open import Once.LinCore.Core.Values fmt bw using (MV; Trace; module MV; mmu; minl; minr; mpair)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (_,_)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain; PlainM; PlainMB; FoldOK)

open import Once.LinCore.Events.RunEliminator fmt ans bw using (RunAlg; foldRun; foldMap; foldMapB)

-- ★ D508: three facts that gather their sub-runs' (`Events.RunEliminator`)

-- a run that met no call the world left unanswered (an op's path cut): what a
-- linked program's runs are (no in-place rebuild either: the lowering's runs)
uncutAlg : RunAlg Set
uncutAlg = record { unit = ⊤ ; _⊕_ = _×_ ; cataC = λ w F P → P ; reuseC = ⊥
                  ; iterC = λ P → P ; cutC = λ P → P ; opendC = λ _ → ⊥ }

UnCut : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} → Run ds f e v n o t → Set
UnCut = foldRun uncutAlg

UnCutM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
       → RunMap ds F alg e G x n o t → Set
UnCutM = foldMap uncutAlg

UnCutMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
        → RunMapB ds F p alg e G x n o t → Set
UnCutMB = foldMapB uncutAlg

-- a run's loop entries (each round started), as the image takes them (`Image.Simulation.loops`, D449)
roundsAlg : RunAlg ℕ
roundsAlg = record { unit = 0 ; _⊕_ = _+_ ; cataC = λ w F k → k ; reuseC = 0
                   ; iterC = suc ; cutC = λ k → k ; opendC = λ _ → 0 }

rounds : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} → Run ds f e v n o t → ℕ
rounds = foldRun roundsAlg

roundsM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
        → RunMap ds F alg e G x n o t → ℕ
roundsM = foldMap roundsAlg

roundsMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
         → RunMapB ds F p alg e G x n o t → ℕ
roundsMB = foldMapB roundsAlg

-- a run whose cut ops are all P's (D450: the program's)
module _ (P : Sig → Set) where
  cutsAlg : RunAlg Set
  cutsAlg = record { unit = ⊤ ; _⊕_ = _×_ ; cataC = λ w F Q → Q ; reuseC = ⊤
                   ; iterC = λ Q → Q ; cutC = λ Q → Q ; opendC = P }

  CutsIn : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} → Run ds f e v n o t → Set
  CutsIn = foldRun cutsAlg

  CutsInM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
          → RunMap ds F alg e G x n o t → Set
  CutsInM = foldMap cutsAlg

  CutsInMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
           → RunMapB ds F p alg e G x n o t → Set
  CutsInMB = foldMapB cutsAlg

-- ★ (AccLoop) a walk's round spends its list's node: the next state's list is the node's tail (a list of
-- words, `Syntax.k-roundL`; a counter, `k-roundN`); at nil there is no next round
TailL : ∀ {b S} → MV (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t S) → MV (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t S) → Set
TailL (mpair (mmu i (minl _)) _)           _            = ⊥
TailL (mpair (mmu i (minr (mpair h t))) _) (mpair l′ _) = l′ ≡ t

TailN : ∀ {S} → MV (μt (Kone ⊕f Idf) ⊗t S) → MV (μt (Kone ⊕f Idf) ⊗t S) → Set
TailN (mpair (mmu i (minl _)) _) _            = ⊥
TailN (mpair (mmu i (minr t)) _) (mpair l′ _) = l′ ≡ t

-- ★ the budget, given why an op's path may be cut (`Cut`: the evaluator's world gave no answer, D450)
module Budget (Cut : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {t} → OpPath (opF s (toF (sdom s) (er x))) t (inj₂ exhausted) → Set) where
  mutual
    Spends : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} → Run ds f e v n o t → ℕ → ℕ → Set
    Spends (r-∘ rg (go-on rf))             k l = Σ ℕ λ m → Spends rg k m × Spends rf m l
    Spends (r-∘ rg stopped)                k l = Spends rg k l
    Spends (r-⊗ rf (go-on (fm-gives rg)))  k l = Σ ℕ λ m → Spends rf k m × Spends rg m l
    Spends (r-⊗ rf (go-on (fm-stop rg)))   k l = Σ ℕ λ m → Spends rf k m × Spends rg m l
    Spends (r-⊗ rf stopped)                k l = Spends rf k l
    Spends (r-view _ r)                    k l = Spends r k l
    Spends (r-call _ r)                    k l = Spends r k l
    Spends (r-cata {F = F} w rm (go-on ra))    k l = FoldOK w F × Σ ℕ λ m → SpendsM rm k m × Spends ra m l
    Spends (r-cata {F = F} w rm stopped)       k l = FoldOK w F × SpendsM rm k l
    Spends (r-cata-reuse rm th)            k l = ⊥
    Spends (r-bcata rm (go-on ra))         k l = Σ ℕ λ m → SpendsMB rm k m × Spends ra m l
    Spends (r-bcata rm stopped)            k l = SpendsMB rm k l
    Spends (r-lend (fm-gives r))           k l = Spends r k l
    Spends (r-lend (fm-stop r))            k l = Spends r k l
    Spends (r-iter r (go-on done))         k l = Spends r k l
    Spends (r-iter {a = a} r (go-on (again rn))) k l = Σ ℕ λ m → Spends r k m × Again a rn m l
    Spends (r-iter r stopped)              k l = Spends r k l
    -- a cut is a loop continuing with no round left, or an op the world did not answer (`Cut`)
    Spends r-exh                           k l = ⊥
    Spends (r-cut r q)                     k l = ⊥
    Spends (r-tmp r w p)                   k l = Spends r k l
    Spends (r-opend {s = s} {x = x} {w = exhausted} p) k l = Cut {s = s} {x = x} p × (l ≡ k)
    -- every other rule has no sub-run: it spends nothing
    {-# CATCHALL #-}
    Spends _                               k l = l ≡ k

    -- a loop's continuing round, from state `a` to the loop again at `a′`: at a walk
    -- (`CoreOpt.Rewrite.WalkV`) the budget is its list — the round spent the list's node (`a′`'s list is its
    -- tail) and nothing else, as its meaning takes no silent step between rounds (`Meaning.walkIterL`,
    -- AccLoop decision (a)); at any other loop a unit, or (none left) the cut
    Again : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e a′ n o t}
          → MV A → Run ds (liter f φ) e a′ n o t → ℕ → ℕ → Set
    Again {φ = φ} {a′ = a′} a rn k l = AgainV (walkV φ) a a′ rn k l

    AgainV : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e n o t}
           → WalkV φ → (a a′ : MV A) → Run ds (liter f φ) e a′ n o t → ℕ → ℕ → Set
    AgainV (wv-L _ _) a a′ rn k l₀ = TailL a a′ × Spends rn k l₀
    AgainV (wv-N _ _) a a′ rn k l₀ = TailN a a′ × Spends rn k l₀
    AgainV wv-no      _ _ rn    (suc m) l = Spends rn m l
    AgainV wv-no      _ _ r-exh zero    l = l ≡ zero
    {-# CATCHALL #-}
    AgainV wv-no      _ _ _     zero    l = ⊥

    SpendsM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
            → RunMap ds F alg e G x n o t → ℕ → ℕ → Set
    SpendsM (m-id r)                           k l = Spends r k l
    SpendsM (m-inl (fm-gives r))               k l = SpendsM r k l
    SpendsM (m-inl (fm-stop r))                k l = SpendsM r k l
    SpendsM (m-inr (fm-gives r))               k l = SpendsM r k l
    SpendsM (m-inr (fm-stop r))                k l = SpendsM r k l
    SpendsM (m-pair r (go-on (fm-gives r′)))   k l = Σ ℕ λ m → SpendsM r k m × SpendsM r′ m l
    SpendsM (m-pair r (go-on (fm-stop r′)))    k l = Σ ℕ λ m → SpendsM r k m × SpendsM r′ m l
    SpendsM (m-pair r stopped)                 k l = SpendsM r k l
    {-# CATCHALL #-}
    SpendsM _                                  k l = l ≡ k

    SpendsMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
             → RunMapB ds F p alg e G x n o t → ℕ → ℕ → Set
    SpendsMB (b-id r)                           k l = Spends r k l
    SpendsMB (b-inl (fm-gives r))               k l = SpendsMB r k l
    SpendsMB (b-inl (fm-stop r))                k l = SpendsMB r k l
    SpendsMB (b-inr (fm-gives r))               k l = SpendsMB r k l
    SpendsMB (b-inr (fm-stop r))                k l = SpendsMB r k l
    SpendsMB (b-pair r (go-on (fm-gives r′)))   k l = Σ ℕ λ m → SpendsMB r k m × SpendsMB r′ m l
    SpendsMB (b-pair r (go-on (fm-stop r′)))    k l = Σ ℕ λ m → SpendsMB r k m × SpendsMB r′ m l
    SpendsMB (b-pair r stopped)                 k l = SpendsMB r k l
    SpendsMB b-one                              k l = l ≡ k
    SpendsMB b-b                                k l = l ≡ k
    SpendsMB b-μ                                k l = l ≡ k

  -- ★ a run that spends as the budget says is the lowering's: every fold plain (`Machine.Plain`)
  mutual
    spends-plain : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} (r : Run ds f e v n o t) {k l} → Spends r k l → UnCut r → Plain r
    spends-plain (r-∘ rg (go-on rf)) (m , s₁ , s₂) (u₁ , u₂) = spends-plain rg s₁ u₁ , spends-plain rf s₂ u₂
    spends-plain (r-∘ rg stopped) s u = spends-plain rg s u
    spends-plain (r-⊗ rf (go-on (fm-gives rg))) (m , s₁ , s₂) (u₁ , u₂) = spends-plain rf s₁ u₁ , spends-plain rg s₂ u₂
    spends-plain (r-⊗ rf (go-on (fm-stop rg))) (m , s₁ , s₂) (u₁ , u₂) = spends-plain rf s₁ u₁ , spends-plain rg s₂ u₂
    spends-plain (r-⊗ rf stopped) s u = spends-plain rf s u
    spends-plain (r-view _ r) s u = spends-plain r s u
    spends-plain (r-call _ r) s u = spends-plain r s u
    spends-plain (r-cata w rm (go-on ra)) (ok , m , s₁ , s₂) (u₁ , u₂) = ok , spends-plainM rm s₁ u₁ , spends-plain ra s₂ u₂
    spends-plain (r-cata w rm stopped) (ok , s) u = ok , spends-plainM rm s u
    spends-plain (r-cata-reuse rm th) () u
    spends-plain (r-bcata rm (go-on ra)) (m , s₁ , s₂) (u₁ , u₂) = spends-plainMB rm s₁ u₁ , spends-plain ra s₂ u₂
    spends-plain (r-bcata rm stopped) s u = spends-plainMB rm s u
    spends-plain (r-lend (fm-gives r)) s u = spends-plain r s u
    spends-plain (r-lend (fm-stop r)) s u = spends-plain r s u
    spends-plain (r-iter r (go-on done)) s u = spends-plain r s u
    spends-plain (r-iter {φ = φ} {a = a} r (go-on (again {a = a′} rn))) (m , s₁ , s₂) (u₁ , u₂) = spends-plain r s₁ u₁ , plainA (walkV φ) a a′ rn s₂ u₂
    spends-plain (r-iter r stopped) s u = spends-plain r s u
    spends-plain r-exh () u
    spends-plain (r-cut r q) () u
    spends-plain (r-tmp r w p) s u = spends-plain r s u
    spends-plain (r-move _) s u = tt
    spends-plain (r-leaf _) s u = tt
    spends-plain (r-op p) s u = tt

    spends-plain (r-opend {w = halted} p) s u = tt
    spends-plain (r-opend {w = exhausted} p) s ()

    plainA : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e n o t} (w : WalkV φ) (a a′ : MV A) (rn : Run ds (liter f φ) e a′ n o t)
           → ∀ {m l} → AgainV w a a′ rn m l → UnCut rn → Plain rn
    plainA (wv-L _ _) _ _ rn (_ , s) u = spends-plain rn s u
    plainA (wv-N _ _) _ _ rn (_ , s) u = spends-plain rn s u
    plainA wv-no      _ _ rn {suc m}       s u = spends-plain rn s u
    plainA wv-no      _ _ r-exh {zero}     s u = tt
    plainA wv-no      _ _ (r-iter _ _) {zero} () u
    plainA wv-no      _ _ (r-cut _ _) {zero}  () u
    plainA wv-no      _ _ (r-tmp _ _ _) {zero} () u

    spends-plainM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
                    (rm : RunMap ds F alg e G x n o t) {k l} → SpendsM rm k l → UnCutM rm → PlainM rm
    spends-plainM (m-id r) s u = spends-plain r s u
    spends-plainM (m-inl (fm-gives r)) s u = spends-plainM r s u
    spends-plainM (m-inl (fm-stop r)) s u = spends-plainM r s u
    spends-plainM (m-inr (fm-gives r)) s u = spends-plainM r s u
    spends-plainM (m-inr (fm-stop r)) s u = spends-plainM r s u
    spends-plainM (m-pair r (go-on (fm-gives r′))) (m , s₁ , s₂) (u₁ , u₂) = spends-plainM r s₁ u₁ , spends-plainM r′ s₂ u₂
    spends-plainM (m-pair r (go-on (fm-stop r′))) (m , s₁ , s₂) (u₁ , u₂) = spends-plainM r s₁ u₁ , spends-plainM r′ s₂ u₂
    spends-plainM (m-pair r stopped) s u = spends-plainM r s u
    spends-plainM m-one s u = tt
    spends-plainM m-b s u = tt
    spends-plainM m-μ s u = tt

    spends-plainMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
                    (rm : RunMapB ds F p alg e G x n o t) {k l} → SpendsMB rm k l → UnCutMB rm → PlainMB rm
    spends-plainMB (b-id r) s u = spends-plain r s u
    spends-plainMB (b-inl (fm-gives r)) s u = spends-plainMB r s u
    spends-plainMB (b-inl (fm-stop r)) s u = spends-plainMB r s u
    spends-plainMB (b-inr (fm-gives r)) s u = spends-plainMB r s u
    spends-plainMB (b-inr (fm-stop r)) s u = spends-plainMB r s u
    spends-plainMB (b-pair r (go-on (fm-gives r′))) (m , s₁ , s₂) (u₁ , u₂) = spends-plainMB r s₁ u₁ , spends-plainMB r′ s₂ u₂
    spends-plainMB (b-pair r (go-on (fm-stop r′))) (m , s₁ , s₂) (u₁ , u₂) = spends-plainMB r s₁ u₁ , spends-plainMB r′ s₂ u₂
    spends-plainMB (b-pair r stopped) s u = spends-plainMB r s u
    spends-plainMB b-one s u = tt
    spends-plainMB b-b s u = tt
    spends-plainMB b-μ s u = tt

  -- ★ a run cut only at P's ops, where no P op can be cut, met no cut (D450)
  module _ {P : Sig → Set} (no-cut : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {t} {p : OpPath (opF s (toF (sdom s) (er x))) t (inj₂ exhausted)} → Cut {s = s} {x = x} p → P s → ⊥) where
    mutual
        spends-uncut : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} (r : Run ds f e v n o t) {k l} → Spends r k l → CutsIn P r → UnCut r
        spends-uncut (r-∘ rg (go-on rf)) (m , s₁ , s₂) (u₁ , u₂) = spends-uncut rg s₁ u₁ , spends-uncut rf s₂ u₂
        spends-uncut (r-∘ rg stopped) s u = spends-uncut rg s u
        spends-uncut (r-⊗ rf (go-on (fm-gives rg))) (m , s₁ , s₂) (u₁ , u₂) = spends-uncut rf s₁ u₁ , spends-uncut rg s₂ u₂
        spends-uncut (r-⊗ rf (go-on (fm-stop rg))) (m , s₁ , s₂) (u₁ , u₂) = spends-uncut rf s₁ u₁ , spends-uncut rg s₂ u₂
        spends-uncut (r-⊗ rf stopped) s u = spends-uncut rf s u
        spends-uncut (r-view _ r) s u = spends-uncut r s u
        spends-uncut (r-call _ r) s u = spends-uncut r s u
        spends-uncut (r-cata w rm (go-on ra)) (_ , m , s₁ , s₂) (u₁ , u₂) = spends-uncutM rm s₁ u₁ , spends-uncut ra s₂ u₂
        spends-uncut (r-cata w rm stopped) (_ , s) u = spends-uncutM rm s u
        spends-uncut (r-cata-reuse rm th) () u
        spends-uncut (r-bcata rm (go-on ra)) (m , s₁ , s₂) (u₁ , u₂) = spends-uncutMB rm s₁ u₁ , spends-uncut ra s₂ u₂
        spends-uncut (r-bcata rm stopped) s u = spends-uncutMB rm s u
        spends-uncut (r-lend (fm-gives r)) s u = spends-uncut r s u
        spends-uncut (r-lend (fm-stop r)) s u = spends-uncut r s u
        spends-uncut (r-iter r (go-on done)) s u = spends-uncut r s u
        spends-uncut (r-iter {φ = φ} {a = a} r (go-on (again {a = a′} rn))) (m , s₁ , s₂) (u₁ , u₂) = spends-uncut r s₁ u₁ , uncutA (walkV φ) a a′ rn s₂ u₂
        spends-uncut (r-iter r stopped) s u = spends-uncut r s u
        spends-uncut r-exh () u
        spends-uncut (r-cut r q) () u
        spends-uncut (r-tmp r w p) s u = spends-uncut r s u
        spends-uncut (r-move _) s u = tt
        spends-uncut (r-leaf _) s u = tt
        spends-uncut (r-op p) s u = tt
        spends-uncut (r-opend {w = halted} p) s u = tt
        spends-uncut (r-opend {s = s} {x = x} {w = exhausted} p) (c , _) m = no-cut {s = s} {x = x} {p = p} c m

        uncutA : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e n o t} (w : WalkV φ) (a a′ : MV A) (rn : Run ds (liter f φ) e a′ n o t)
               → ∀ {m l} → AgainV w a a′ rn m l → CutsIn P rn → UnCut rn
        uncutA (wv-L _ _) _ _ rn (_ , s) u = spends-uncut rn s u
        uncutA (wv-N _ _) _ _ rn (_ , s) u = spends-uncut rn s u
        uncutA wv-no      _ _ rn {suc m}       s u = spends-uncut rn s u
        uncutA wv-no      _ _ r-exh {zero}     s u = tt
        uncutA wv-no      _ _ (r-iter _ _) {zero} () u
        uncutA wv-no      _ _ (r-cut _ _) {zero}  () u
        uncutA wv-no      _ _ (r-tmp _ _ _) {zero} () u
    
        spends-uncutM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
                        (rm : RunMap ds F alg e G x n o t) {k l} → SpendsM rm k l → CutsInM P rm → UnCutM rm
        spends-uncutM (m-id r) s u = spends-uncut r s u
        spends-uncutM (m-inl (fm-gives r)) s u = spends-uncutM r s u
        spends-uncutM (m-inl (fm-stop r)) s u = spends-uncutM r s u
        spends-uncutM (m-inr (fm-gives r)) s u = spends-uncutM r s u
        spends-uncutM (m-inr (fm-stop r)) s u = spends-uncutM r s u
        spends-uncutM (m-pair r (go-on (fm-gives r′))) (m , s₁ , s₂) (u₁ , u₂) = spends-uncutM r s₁ u₁ , spends-uncutM r′ s₂ u₂
        spends-uncutM (m-pair r (go-on (fm-stop r′))) (m , s₁ , s₂) (u₁ , u₂) = spends-uncutM r s₁ u₁ , spends-uncutM r′ s₂ u₂
        spends-uncutM (m-pair r stopped) s u = spends-uncutM r s u
        spends-uncutM m-one s u = tt
        spends-uncutM m-b s u = tt
        spends-uncutM m-μ s u = tt

        spends-uncutMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
                        (rm : RunMapB ds F p alg e G x n o t) {k l} → SpendsMB rm k l → CutsInMB P rm → UnCutMB rm
        spends-uncutMB (b-id r) s u = spends-uncut r s u
        spends-uncutMB (b-inl (fm-gives r)) s u = spends-uncutMB r s u
        spends-uncutMB (b-inl (fm-stop r)) s u = spends-uncutMB r s u
        spends-uncutMB (b-inr (fm-gives r)) s u = spends-uncutMB r s u
        spends-uncutMB (b-inr (fm-stop r)) s u = spends-uncutMB r s u
        spends-uncutMB (b-pair r (go-on (fm-gives r′))) (m , s₁ , s₂) (u₁ , u₂) = spends-uncutMB r s₁ u₁ , spends-uncutMB r′ s₂ u₂
        spends-uncutMB (b-pair r (go-on (fm-stop r′))) (m , s₁ , s₂) (u₁ , u₂) = spends-uncutMB r s₁ u₁ , spends-uncutMB r′ s₂ u₂
        spends-uncutMB (b-pair r stopped) s u = spends-uncutMB r s u
        spends-uncutMB b-one s u = tt
        spends-uncutMB b-b s u = tt
        spends-uncutMB b-μ s u = tt

  -- ★ what a run spends is at most the rounds it starts (the first round of a loop is free; every
  -- other spends a unit): `k ≤ rounds r + l`
  private
    seq : ∀ {k m l a b} → k ≤ a + m → m ≤ b + l → k ≤ (a + b) + l
    seq {a = a} {b} h₁ h₂ = ≤-trans h₁ (≤-trans (+-monoʳ-≤ a h₂) (≤-reflexive (sym (+-assoc a b _))))

    same : ∀ {k l} → l ≡ k → k ≤ 0 + l
    same refl = ≤-refl

    up1 : ∀ {k l a} → k ≤ a + l → k ≤ suc a + l
    up1 h = ≤-trans h (n≤1+n _)

  mutual
    spent-rounds : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} (r : Run ds f e v n o t) {k l}
                 → Spends r k l → k ≤ rounds r + l
    spent-rounds (r-∘ rg (go-on rf)) (m , s₁ , s₂) = seq (spent-rounds rg s₁) (spent-rounds rf s₂)
    spent-rounds (r-∘ rg stopped) s = spent-rounds rg s
    spent-rounds (r-⊗ rf (go-on (fm-gives rg))) (m , s₁ , s₂) = seq (spent-rounds rf s₁) (spent-rounds rg s₂)
    spent-rounds (r-⊗ rf (go-on (fm-stop rg))) (m , s₁ , s₂) = seq (spent-rounds rf s₁) (spent-rounds rg s₂)
    spent-rounds (r-⊗ rf stopped) s = spent-rounds rf s
    spent-rounds (r-view _ r) s = spent-rounds r s
    spent-rounds (r-call _ r) s = spent-rounds r s
    spent-rounds (r-cata w rm (go-on ra)) (_ , m , s₁ , s₂) = seq (spent-roundsM rm s₁) (spent-rounds ra s₂)
    spent-rounds (r-cata w rm stopped) (_ , s) = spent-roundsM rm s
    spent-rounds (r-cata-reuse rm th) ()
    spent-rounds (r-bcata rm (go-on ra)) (m , s₁ , s₂) = seq (spent-roundsMB rm s₁) (spent-rounds ra s₂)
    spent-rounds (r-bcata rm stopped) s = spent-roundsMB rm s
    spent-rounds (r-lend (fm-gives r)) s = spent-rounds r s
    spent-rounds (r-lend (fm-stop r)) s = spent-rounds r s
    spent-rounds (r-iter r (go-on done)) s = up1 {a = rounds r} (spent-rounds r s)
    spent-rounds (r-iter {φ = φ} {a = a} r (go-on (again {a = a′} rn))) {l = l} (m , s₁ , s₂) =
      ≤-trans (spent-rounds r s₁)
        (≤-trans (+-monoʳ-≤ (rounds r) (roundsA (walkV φ) a a′ rn s₂))
          (≤-reflexive (trans (+-suc (rounds r) (rounds rn + l)) (cong suc (sym (+-assoc (rounds r) (rounds rn) l))))))
    spent-rounds (r-iter r stopped) s = up1 {a = rounds r} (spent-rounds r s)
    spent-rounds r-exh ()
    spent-rounds (r-cut r q) ()
    spent-rounds (r-tmp r w p) s = spent-rounds r s
    spent-rounds (r-move _) s = same s
    spent-rounds (r-leaf _) s = same s
    spent-rounds (r-op p) s = same s
    spent-rounds (r-opend {w = halted} p) s = same s

    spent-rounds (r-opend {w = exhausted} p) (_ , s) = same s

    -- a continuing round's budget: at most a unit more than its loop's rounds and what is left
    roundsA : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e n o t} (w : WalkV φ) (a a′ : MV A) (rn : Run ds (liter f φ) e a′ n o t)
            → ∀ {m l} → AgainV w a a′ rn m l → m ≤ suc (rounds rn + l)
    roundsA (wv-L _ _) _ _ rn (_ , s) = ≤-trans (spent-rounds rn s) (n≤1+n _)
    roundsA (wv-N _ _) _ _ rn (_ , s) = ≤-trans (spent-rounds rn s) (n≤1+n _)
    roundsA wv-no      _ _ rn {suc m}       s = s≤s (spent-rounds rn s)
    roundsA wv-no      _ _ r-exh {zero}     s = z≤n
    roundsA wv-no      _ _ (r-iter _ _) {zero} ()
    roundsA wv-no      _ _ (r-cut _ _) {zero}  ()
    roundsA wv-no      _ _ (r-tmp _ _ _) {zero} ()

    spent-roundsM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
                    (rm : RunMap ds F alg e G x n o t) {k l} → SpendsM rm k l → k ≤ roundsM rm + l
    spent-roundsM (m-id r) s = spent-rounds r s
    spent-roundsM (m-inl (fm-gives r)) s = spent-roundsM r s
    spent-roundsM (m-inl (fm-stop r)) s = spent-roundsM r s
    spent-roundsM (m-inr (fm-gives r)) s = spent-roundsM r s
    spent-roundsM (m-inr (fm-stop r)) s = spent-roundsM r s
    spent-roundsM (m-pair r (go-on (fm-gives r′))) (m , s₁ , s₂) = seq (spent-roundsM r s₁) (spent-roundsM r′ s₂)
    spent-roundsM (m-pair r (go-on (fm-stop r′))) (m , s₁ , s₂) = seq (spent-roundsM r s₁) (spent-roundsM r′ s₂)
    spent-roundsM (m-pair r stopped) s = spent-roundsM r s
    spent-roundsM m-one s = same s
    spent-roundsM m-b s = same s
    spent-roundsM m-μ s = same s

    spent-roundsMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
                    (rm : RunMapB ds F p alg e G x n o t) {k l} → SpendsMB rm k l → k ≤ roundsMB rm + l
    spent-roundsMB (b-id r) s = spent-rounds r s
    spent-roundsMB (b-inl (fm-gives r)) s = spent-roundsMB r s
    spent-roundsMB (b-inl (fm-stop r)) s = spent-roundsMB r s
    spent-roundsMB (b-inr (fm-gives r)) s = spent-roundsMB r s
    spent-roundsMB (b-inr (fm-stop r)) s = spent-roundsMB r s
    spent-roundsMB (b-pair r (go-on (fm-gives r′))) (m , s₁ , s₂) = seq (spent-roundsMB r s₁) (spent-roundsMB r′ s₂)
    spent-roundsMB (b-pair r (go-on (fm-stop r′))) (m , s₁ , s₂) = seq (spent-roundsMB r s₁) (spent-roundsMB r′ s₂)
    spent-roundsMB (b-pair r stopped) s = spent-roundsMB r s
    spent-roundsMB b-one s = same s
    spent-roundsMB b-b s = same s
    spent-roundsMB b-μ s = same s

  -- ★ a run the budget cut (meeting no unanswered call) has spent it all
  ExhW : Why → Set
  ExhW exhausted = ⊤
  ExhW halted    = ⊥

  Exh : ∀ {B} → Outcome B → Set
  Exh (gives _ _) = ⊥
  Exh (stop w)    = ExhW w

  mutual
    cut-zero : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} (r : Run ds f e v n o t) {k l}
             → Spends r k l → UnCut r → Exh o → l ≡ 0
    cut-zero (r-∘ rg (go-on rf)) (m , s₁ , s₂) (u₁ , u₂) e = cut-zero rf s₂ u₂ e
    cut-zero (r-∘ rg stopped) s u e = cut-zero rg s u e
    cut-zero (r-⊗ rf (go-on (fm-gives rg))) s u ()
    cut-zero (r-⊗ rf (go-on (fm-stop rg))) (m , s₁ , s₂) (u₁ , u₂) e = cut-zero rg s₂ u₂ e
    cut-zero (r-⊗ rf stopped) s u e = cut-zero rf s u e
    cut-zero (r-view _ r) s u e = cut-zero r s u e
    cut-zero (r-call _ r) s u e = cut-zero r s u e
    cut-zero (r-cata w rm (go-on ra)) (_ , m , s₁ , s₂) (u₁ , u₂) e = cut-zero ra s₂ u₂ e
    cut-zero (r-cata w rm stopped) (_ , s) u e = cut-zeroM rm s u e
    cut-zero (r-cata-reuse rm th) () u e
    cut-zero (r-bcata rm (go-on ra)) (m , s₁ , s₂) (u₁ , u₂) e = cut-zero ra s₂ u₂ e
    cut-zero (r-bcata rm stopped) s u e = cut-zeroMB rm s u e
    cut-zero (r-lend (fm-gives r)) s u ()
    cut-zero (r-lend (fm-stop r)) s u e = cut-zero r s u e
    cut-zero (r-iter r (go-on done)) s u ()
    cut-zero (r-iter {φ = φ} {a = a} r (go-on (again {a = a′} rn))) (m , s₁ , s₂) (u₁ , u₂) e = cutA (walkV φ) a a′ rn s₂ u₂ e
    cut-zero (r-iter r stopped) s u e = cut-zero r s u e
    cut-zero r-exh () u e
    cut-zero (r-cut r q) () u e
    cut-zero (r-tmp r w p) s u e = cut-zero r s u e
    cut-zero (r-move _) s u ()
    cut-zero (r-leaf _) s u ()
    cut-zero (r-op p) s u ()
    cut-zero (r-opend {w = halted} p) s u ()
    cut-zero (r-opend {w = exhausted} p) s () e

    cutA : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A (B ⊕t A)} {φ : Blk f} {e n o t} (w : WalkV φ) (a a′ : MV A) (rn : Run ds (liter f φ) e a′ n o t)
         → ∀ {m l} → AgainV w a a′ rn m l → UnCut rn → Exh o → l ≡ 0
    cutA (wv-L _ _) _ _ rn (_ , s) u e = cut-zero rn s u e
    cutA (wv-N _ _) _ _ rn (_ , s) u e = cut-zero rn s u e
    cutA wv-no      _ _ rn {suc m}       s u e = cut-zero rn s u e
    cutA wv-no      _ _ r-exh {zero}     s u e = s
    cutA wv-no      _ _ (r-iter _ _) {zero} () u e
    cutA wv-no      _ _ (r-cut _ _) {zero}  () u e
    cutA wv-no      _ _ (r-tmp _ _ _) {zero} () u e

    cut-zeroM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
                (rm : RunMap ds F alg e G x n o t) {k l} → SpendsM rm k l → UnCutM rm → Exh o → l ≡ 0
    cut-zeroM (m-id r) s u e = cut-zero r s u e
    cut-zeroM (m-inl (fm-gives r)) s u ()
    cut-zeroM (m-inl (fm-stop r)) s u e = cut-zeroM r s u e
    cut-zeroM (m-inr (fm-gives r)) s u ()
    cut-zeroM (m-inr (fm-stop r)) s u e = cut-zeroM r s u e
    cut-zeroM (m-pair r (go-on (fm-gives r′))) s u ()
    cut-zeroM (m-pair r (go-on (fm-stop r′))) (m , s₁ , s₂) (u₁ , u₂) e = cut-zeroM r′ s₂ u₂ e
    cut-zeroM (m-pair r stopped) s u e = cut-zeroM r s u e
    cut-zeroM m-one s u ()
    cut-zeroM m-b s u ()
    cut-zeroM m-μ s u ()

    cut-zeroMB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
                (rm : RunMapB ds F p alg e G x n o t) {k l} → SpendsMB rm k l → UnCutMB rm → Exh o → l ≡ 0
    cut-zeroMB (b-id r) s u e = cut-zero r s u e
    cut-zeroMB (b-inl (fm-gives r)) s u ()
    cut-zeroMB (b-inl (fm-stop r)) s u e = cut-zeroMB r s u e
    cut-zeroMB (b-inr (fm-gives r)) s u ()
    cut-zeroMB (b-inr (fm-stop r)) s u e = cut-zeroMB r s u e
    cut-zeroMB (b-pair r (go-on (fm-gives r′))) s u ()
    cut-zeroMB (b-pair r (go-on (fm-stop r′))) (m , s₁ , s₂) (u₁ , u₂) e = cut-zeroMB r′ s₂ u₂ e
    cut-zeroMB (b-pair r stopped) s u e = cut-zeroMB r s u e
    cut-zeroMB b-one s u ()
    cut-zeroMB b-b s u ()
    cut-zeroMB b-μ s u ()
