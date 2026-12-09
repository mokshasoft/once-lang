-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Events.RunBisimilar (was `RunBisim`, T4b) — plan 0.146 B1.5 (D448): BISIMILAR COMPUTATIONS SHOW
-- THE SAME. Two computations of no information (`⊤`) related by `_≈[_]_`
-- have, at every budget, the same run against an interpretation from any
-- history: the same calls with the same answers, the same end. What lets the
-- flat theorem speak of master's meaning (`evalᴰ`) through the bridge.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (zero; suc)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (_⊎_)
open import Data.Unit.Base using (⊤)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; T; CallOp; Interp; run; run-call; callAnswer; callEvent; consE)
open import Once.IR.Semantics.Iterative using (T∞)
open import Once.Denotation.Approx using (approx; approxBlock)

module Once.LinCore.Events.RunBisimilar (fmt : TargetNum) (ans : FFIAnswers) where

open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈[_]_; BlR; ≈retR; ≈stepR; ≈callR; ≈haltR; module _≈[_]_)
open _≈[_]_ using (blockR)
open import Once.LinCore.Core.Syntax fmt using (block)

module _ (ι : Interp) where
  private
    -- a call node runs alike when its continuations do
    call-cong : ∀ {X : Set} h (o : CallOp) a {K K′ : _ → T X} (mb : Maybe _)
              → (∀ b → run ι (h ++ callEvent o a ∷ []) (K b) ≡ run ι (h ++ callEvent o a ∷ []) (K′ b))
              → run-call ι h o a K mb ≡ run-call ι h o a K′ mb
    call-cong h o a (just b) e = cong (consE (callEvent o a)) (e b)
    call-cong h o a nothing  e = refl

  mutual
    -- ★ a block, at a budget
    blk-run : ∀ r {R : ⊤ → ⊤ → Set} {b b′ : T (⊤ ⊎ T∞ ⊤)} → BlR R b b′
            → ∀ h → run ι h (approxBlock r b) ≡ run ι h (approxBlock r b′)
    blk-run r       (≈retR _)  h = refl
    blk-run zero    (≈stepR q) h = refl
    blk-run (suc r) (≈stepR q) h = run-≈ r q h
    blk-run r       (≈callR {s = o} {x = a} f) h =
      call-cong h o a (callAnswer ι h o a) (λ b → blk-run r (f b) (h ++ callEvent o a ∷ []))
    blk-run r       ≈haltR     h = refl

    -- ★ a computation, at a budget
    run-≈ : ∀ r {R : ⊤ → ⊤ → Set} {m m′ : T∞ ⊤} → m ≈[ R ] m′ → ∀ h → run ι h (approx r m) ≡ run ι h (approx r m′)
    run-≈ r q h = blk-run r (blockR q) h
