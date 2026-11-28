-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Plain — THE RUNS THE IMAGE'S LOWERING FOLLOWS (D508: out of
-- A16's retired model machine, where it was stated).
--
-- Every fold is the one the lowering chose for its layer: the plain fold
-- (`r-cata`) where the image's block is the old one, the late-free rule
-- (`r-cata-late`, D507) where it is the loop. A fold that rebuilds in place (A8,
-- `r-cata-reuse`) is the compiler's other choice, which this lowering does not
-- make. Stated of the run, not the term: a closure's body comes from the data
-- (D428 part 3), and its run is part of the run.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Agda.Builtin.Equality using (_≡_)
open import Agda.Builtin.Sigma using (Σ)
open import Data.Product using (_×_)
open import Data.Unit using (⊤)
open import Data.Empty using (⊥)
open import Data.Maybe using (nothing; just)
open import Data.Nat using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.Plain
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (Defs; LF; LF∙; LoopL; Tm; foldPick)
open import Once.LinCore.Events fmt ans bw using (Run; RunMap; again; done; exhausted; fm-gives; fm-stop; go-on; m-id; m-inl; m-inr; m-pair; r-app; r-bapp; r-bev; r-bevᶜ; r-case₁; r-case₂; r-caseE₁; r-caseE₂; r-cata; r-cata-late; r-cata-reuse; r-cut; r-ev; r-evω; r-evωᶜ; r-fst; r-iter; r-lend; r-lift; r-nout; r-opend; r-out; r-snd; r-tmp; r-∘; r-⊗; stopped)
open import Once.LinCore.Values fmt bw using (MV)

-- the fold the image's block chose for a layer
CataOK : LF → Set
CataOK F = foldPick F ≡ nothing

LateOK : LF → Set
LateOK F = Σ (LoopL F) λ l → foldPick F ≡ just l

mutual
  Plain : ∀ {Γ} {ds : Defs Γ} {E A B} {f : Tm Γ E A B} {e v n o t} → Run ds f e v n o t → Set
  Plain (r-∘ rg (go-on rf))             = Plain rg × Plain rf
  Plain (r-∘ rg stopped)                = Plain rg
  Plain (r-⊗ rf (go-on (fm-gives rg)))  = Plain rf × Plain rg
  Plain (r-⊗ rf (go-on (fm-stop rg)))   = Plain rf × Plain rg
  Plain (r-⊗ rf stopped)                = Plain rf
  Plain (r-case₁ r)                     = Plain r
  Plain (r-case₂ r)                     = Plain r
  Plain (r-app q r)                     = Plain r
  Plain (r-cata {F = F} rm (go-on ra))  = CataOK F × PlainM rm × Plain ra
  Plain (r-cata {F = F} rm stopped)     = CataOK F × PlainM rm
  Plain (r-cata-reuse rm th)            = ⊥
  Plain (r-cata-late {F = F} rm (go-on ra)) = LateOK F × PlainM rm × Plain ra
  Plain (r-cata-late {F = F} rm stopped)    = LateOK F × PlainM rm
  Plain (r-lend (fm-gives r))           = Plain r
  Plain (r-lend (fm-stop r))            = Plain r
  Plain (r-lift r)                      = Plain r
  Plain (r-fst r)                       = Plain r
  Plain (r-snd r)                       = Plain r
  Plain (r-caseE₁ r)                    = Plain r
  Plain (r-caseE₂ r)                    = Plain r
  Plain (r-out r)                       = Plain r
  Plain (r-bapp q r)                    = Plain r
  Plain (r-ev r)                        = Plain r
  Plain (r-bev r)                       = Plain r
  Plain (r-bevᶜ r)                      = Plain r
  Plain (r-evωᶜ r)                      = Plain r
  Plain (r-evω r)                       = Plain r
  Plain (r-nout r)                      = Plain r
  Plain (r-iter r (go-on done))         = Plain r
  Plain (r-iter r (go-on (again rn)))   = Plain r × Plain rn
  Plain (r-iter r stopped)              = Plain r
  -- D449: a cut is the budget's, at a loop (`r-exh`); a cut anywhere (`r-cut`) is not the lowering's
  Plain (r-cut r q)                     = ⊥
  Plain (r-tmp r w p)                   = Plain r
  -- (D448) a call the world left unanswered: not the lowering's run (a linked program's)
  Plain (r-opend {w = exhausted} p)     = ⊥
  -- every other rule has no sub-run, or none that holds a fold
  {-# CATCHALL #-}
  Plain _                               = ⊤

  PlainM : ∀ {Γ} {ds : Defs Γ} {E A F} {alg : Tm Γ E (LF∙ F A) A} {e : MV E} {G x n o t}
         → RunMap ds F alg e G x n o t → Set
  PlainM (m-id r)                           = Plain r
  PlainM (m-inl (fm-gives r))               = PlainM r
  PlainM (m-inl (fm-stop r))                = PlainM r
  PlainM (m-inr (fm-gives r))               = PlainM r
  PlainM (m-inr (fm-stop r))                = PlainM r
  PlainM (m-pair r (go-on (fm-gives r′)))   = PlainM r × PlainM r′
  PlainM (m-pair r (go-on (fm-stop r′)))    = PlainM r × PlainM r′
  PlainM (m-pair r stopped)                 = PlainM r
  -- the constant positions: no sub-run
  {-# CATCHALL #-}
  PlainM _                                  = ⊤
