-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Events.RunEliminator (was `RunFold`, T4b) — ★ D508 step 5: THE ELIMINATOR over runs, for the
-- facts that only gather what the sub-runs give.
--
-- A run is a tree of sub-runs; a fact such as "every fold is the lowering's"
-- (`Plain`), "no op was cut" (`Events.Spends.UnCut`), "every cut op is the program's"
-- (`Events.Spends.CutsIn`) or "how many loop rounds" (`Events.Spends.rounds`) combines its
-- sub-runs' the same way at every rule, and differs only at a fold (what it adds
-- for its schedule), at a reuse, a loop's round, a cut and an op the world left
-- unanswered. `RunAlg` names exactly those; `foldRun` walks the run once. So a
-- new run rule is a clause here, not a clause in each fact.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Events.RunEliminator
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Defs; LF; LF∙; Sig; Tm; μt; _⊗t_; shapeF)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; RunMap; RunMapB; b-id; b-inl; b-inr; b-pair; b-one; b-b; b-μ; r-bcata; When; again; done; exhausted; halted; fm-gives; fm-stop; go-on; m-id; m-inl; m-inr; m-pair; m-one; m-b; m-μ; r-move; r-leaf; r-view; r-call; r-cata; r-cata-reuse; r-cut; r-exh; r-iter; r-lend; r-op; r-opend; r-tmp; r-∘; r-⊗; stopped)

-- what a gathering fact does where it is more than its sub-runs' together
record RunAlg {a} (C : Set a) : Set a where
  field
    unit   : C                    -- no sub-run
    _⊕_    : C → C → C            -- two sub-runs, one after the other
    cataC  : When → LF → C → C    -- a fold of a layer, on what its positions and algebra gave
    reuseC : C                    -- a fold that rebuilds in place (A8)
    iterC  : C → C                -- a loop's round, on what the round (and the rest) gave
    cutC   : C → C                -- a run cut by the memory, on the uncut run's
    opendC : Sig → C              -- an op the world left unanswered

module _ {a} {C : Set a} (Al : RunAlg C) where
  open RunAlg Al

  mutual
    foldRun : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} → Run ds f e v n o t → C
    foldRun (r-move _)                     = unit
    foldRun (r-leaf _)                     = unit
    foldRun (r-view _ r)                   = foldRun r
    foldRun (r-call _ r)                   = foldRun r
    foldRun (r-∘ rg (go-on rf))            = foldRun rg ⊕ foldRun rf
    foldRun (r-∘ rg stopped)               = foldRun rg
    foldRun (r-⊗ rf (go-on (fm-gives rg))) = foldRun rf ⊕ foldRun rg
    foldRun (r-⊗ rf (go-on (fm-stop rg)))  = foldRun rf ⊕ foldRun rg
    foldRun (r-⊗ rf stopped)               = foldRun rf
    foldRun (r-cata {F = F} w rm (go-on ra)) = cataC w F (foldMap rm ⊕ foldRun ra)
    foldRun (r-cata {F = F} w rm stopped)  = cataC w F (foldMap rm)
    foldRun (r-cata-reuse rm th)           = reuseC
    -- ★ D520: a lent fold frees and allocates nothing of its own: its sub-runs' together
    foldRun (r-bcata rm (go-on ra))        = foldMapB rm ⊕ foldRun ra
    foldRun (r-bcata rm stopped)           = foldMapB rm
    foldRun (r-lend (fm-gives r))          = foldRun r
    foldRun (r-lend (fm-stop r))           = foldRun r
    foldRun (r-op _)                       = unit
    foldRun (r-opend {w = halted} _)       = unit
    foldRun (r-opend {s = s} {w = exhausted} _) = opendC s
    foldRun (r-iter r (go-on done))        = iterC (foldRun r)
    foldRun (r-iter r (go-on (again rn)))  = iterC (foldRun r ⊕ foldRun rn)
    foldRun (r-iter r stopped)             = iterC (foldRun r)
    foldRun r-exh                          = unit
    foldRun (r-cut r q)                    = cutC (foldRun r)
    foldRun (r-tmp r w p)                  = foldRun r

    foldMap : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
            → RunMap ds F alg e G x n o t → C
    foldMap (m-id r)                         = foldRun r
    foldMap (m-inl (fm-gives r))             = foldMap r
    foldMap (m-inl (fm-stop r))              = foldMap r
    foldMap (m-inr (fm-gives r))             = foldMap r
    foldMap (m-inr (fm-stop r))              = foldMap r
    foldMap (m-pair r (go-on (fm-gives r′))) = foldMap r ⊕ foldMap r′
    foldMap (m-pair r (go-on (fm-stop r′)))  = foldMap r ⊕ foldMap r′
    foldMap (m-pair r stopped)               = foldMap r
    foldMap m-one                            = unit
    foldMap m-b                              = unit
    foldMap m-μ                              = unit

    foldMapB : ∀ {Γ} {ds : Defs Γ} {E A F p} {alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A} {e : MV E} {G x n o t}
             → RunMapB ds F p alg e G x n o t → C
    foldMapB (b-id r)                         = foldRun r
    foldMapB (b-inl (fm-gives r))             = foldMapB r
    foldMapB (b-inl (fm-stop r))              = foldMapB r
    foldMapB (b-inr (fm-gives r))             = foldMapB r
    foldMapB (b-inr (fm-stop r))              = foldMapB r
    foldMapB (b-pair r (go-on (fm-gives r′))) = foldMapB r ⊕ foldMapB r′
    foldMapB (b-pair r (go-on (fm-stop r′)))  = foldMapB r ⊕ foldMapB r′
    foldMapB (b-pair r stopped)               = foldMapB r
    foldMapB b-one                            = unit
    foldMapB b-b                              = unit
    foldMapB b-μ                              = unit
