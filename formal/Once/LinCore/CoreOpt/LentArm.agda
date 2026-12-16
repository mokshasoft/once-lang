-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.LentArm — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §3.3): ★ THE
-- LENT FOLD'S ALGEBRA SEEN THROUGH, GATED. A lent fold (`foldRd`, D522 (c)) calls a closure that
-- sits in its environment, so its key holds only `bsnd bev`. Where the closure is visible, the
-- composite `foldRd` builds and `CoreOpt.Lifted` keeps,
--
--   (drop ⊗l lid) ∘l (lend (lcata F (borrows p) alg) ∘l (ρl⁻ ∘l blift q))
--
-- with `known? q ≡ just (X , k , p′)`, the CANDIDATE is the same fold with the algebra's lent calls
-- replaced by the known closures' bodies (`sub (k⊗ kid k) alg`) over the producer `p′` (the
-- closures' environment in place of the closures). The step repeats while the producer is known
-- (a closure whose environment holds closures; a fuel of `Normalise.cap`, each step replacing a
-- closure by its environment). The rewrite is kept only when `foldVerdict` reads the final
-- candidate as an arm, the very call `blockFun` makes on its key: elsewhere the term stays as it
-- was, so no emitted byte changes where no arm fires. Its law: `CoreOpt.LentArmLaws`.
--
-- A pass over the definitions AFTER `CoreOpt.Lifted` (plan 0.159 T3b, S6b's route), so the gate
-- reads the same `Defs` that the image's key carries; this module is the rewrite at one composite.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.LentArm (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Data.Bool
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (KEnv; kid; k⊗; sub)
open import Once.LinCore.CoreOpt.Lifted fmt using (Known; known?)
open import Once.LinCore.CoreOpt.Normalise fmt using (cap)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (Verdict; forward-monoid; general; store-map; foldVerdict)

-- a lent fold's algebra, over an environment `X` lent beside the node's layer
LAlg : Cx → LF → LTy → LTy → Set
LAlg Γ F X R = Tm Γ (LF∙ F (μt F) ⊗t X) (LF∙ (shapeF F) R) R

-- ★ the composite: the producer's value lent to the fold, then dropped
lentC : ∀ {Γ F S X R} (at : SrcPath) (p : lentOn ≡ Data.Bool.true) → LAlg Γ F X R → Tm Γ One S X
      → Tm Γ (μt F) S (One ⊗t R)
lentC {F = F} a p alg q = (drop ⊗l lid) ∘l (lend (lcata F {at = a} (borrows p) alg) ∘l (ρl⁻ ∘l blift q))

-- a candidate: an algebra over the environment its producer makes
record Cand (Γ : Cx) (F : LF) (S R : LTy) : Set where
  constructor cand
  field
    {X}  : LTy
    alg  : LAlg Γ F X R
    prod : Tm Γ One S X

-- the substitution's outcome over the producer of the closures' environment
stepS : ∀ {Γ F S X′ R} → Tm Γ One S X′ → Maybe (LAlg Γ F X′ R) → Maybe (Cand Γ F S R)
stepS p′ (just alg′) = just (cand alg′ p′)
stepS p′ nothing     = nothing

-- one step, from what `known?` read of the producer
stepK : ∀ {Γ F S X R} → LAlg Γ F X R → Maybe (Known Γ One S X) → Maybe (Cand Γ F S R)
stepK alg (just (X′ , k , p′)) = stepS p′ (sub (k⊗ kid k) alg)
stepK alg nothing = nothing

step : ∀ {Γ F S R} → Cand Γ F S R → Maybe (Cand Γ F S R)
step (cand alg q) = stepK alg (known? q)

-- the steps repeated while one is taken (at most `n`)
mutual
  steps : ∀ {Γ F S R} → ℕ → Cand Γ F S R → Cand Γ F S R
  steps zero    c = c
  steps (suc n) c = again n c (step c)

  again : ∀ {Γ F S R} → ℕ → Cand Γ F S R → Maybe (Cand Γ F S R) → Cand Γ F S R
  again n c (just c′) = steps n c′
  again n c nothing   = c

-- the candidate's composite
candC : ∀ {Γ F S R} (at : SrcPath) (p : lentOn ≡ Data.Bool.true) → Cand Γ F S R → Tm Γ (μt F) S (One ⊗t R)
candC a p (cand alg q) = lentC a p alg q

-- the gate: the candidate where the verdict is an arm, else the composite unchanged
pickL : ∀ {Γ E A B} → Verdict → Tm Γ E A B → Tm Γ E A B → Tm Γ E A B
pickL (forward-monoid m) old new = new
pickL (general r)        old new = new   -- (plan 0.159 T5 PROTOTYPE) a general lent fold calls its known arms, not the closure
pickL (store-map m)      old new = new

-- the final candidate's verdict, as `blockFun` asks it of the candidate's key
candVerdict : ∀ {Γ F S R} (ds : Defs Γ) (p : lentOn ≡ Data.Bool.true) → Cand Γ F S R → Verdict
candVerdict {F = F} ds p (cand alg q) = foldVerdict ds F (borrows p) alg

-- ★ THE REWRITE AT ONE COMPOSITE
lentAt : ∀ {Γ F S X R} (ds : Defs Γ) (at : SrcPath) (p : lentOn ≡ Data.Bool.true) → LAlg Γ F X R → Tm Γ One S X
       → Tm Γ (μt F) S (One ⊗t R)
lentAt ds a p alg q = pickL (candVerdict ds p (steps cap (cand alg q))) (lentC a p alg q) (candC a p (steps cap (cand alg q)))
