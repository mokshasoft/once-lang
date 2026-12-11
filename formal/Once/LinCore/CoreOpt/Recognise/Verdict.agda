-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Verdict — plan 0.159 T3b S2 (D768; docs/design/t3b/design.md §2.1,
-- §2.3, §4.3): THE CHOICE of a fold's block, one value that the code and `--report` both read.
--
-- `foldVerdict ds F w alg` is a fold's verdict: `forward-monoid` (its block is an arm, a forward
-- loop: `VCode.Compile.Lower.sumFoldFun`) or `general REASON` (the image's own code, `lowBlock`).
-- `VCode.Compile.Lower.blockFun` cases on it (through `verdictOf`, there), and `Compile.Report`
-- prints it, so the report is the codegen's own choice, not a second recogniser beside it.
--
-- S2 keeps today's choice: an owned fold's verdict is `CoreOpt.Rewrite.sumFold?`'s (an `Int` list
-- folded by a constant and `+`), a lent fold's is `general` (no lent arm until S6b). The reason a
-- fold is general is the first of `sumFold?`'s checks that fails, in its order (`sumWhy`); S5's
-- monoid recogniser (`Recognise.Monoid`) replaces both with the checks of design §4.3. No arch
-- argument: the verdict, and so the report, is the same on every arch (§4.2).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Verdict (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (_×_; _,_)
open import Data.Integer using (ℤ; +_)
open import Data.Nat using (zero; suc)
import Data.Integer.Show
open import Data.String using (String; _++_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (sumFold?; isIntList; isInt; constOf)
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var)

------------------------------------------------------------------------
-- 1. Verdicts
------------------------------------------------------------------------

-- why a fold's block is the general code: one fixed string each (`showReason`)
data Reason : Set where
  not-int-list     : Reason   -- the layer is not an `Int` list's
  result-not-int   : Reason   -- the result is not the head's type (`Int`)
  alg-unreadable   : Reason   -- the normaliser does not follow the algebra (`CoreOpt.Normalise`), or not within its cap
  nil-not-constant : Reason   -- the nil layer's result is not a literal
  not-add          : Reason   -- the cons layer's result is not an add of the head and the folded tail
  lent-no-arm      : Reason   -- a lent fold: no lent arm yet (S6b)

-- ★ a fold's verdict. `forward-monoid` carries what the arm's code is built from: today the sum's
-- nil constant, its add and the add's operand order (`sumFold?`'s result)
data Verdict : Set where
  forward-monoid : ℤ × Sig × Bool → Verdict
  general        : Reason → Verdict

------------------------------------------------------------------------
-- 2. Today's choice (S2)
------------------------------------------------------------------------

private
  -- the first failing check, else the rest's
  unless : Bool → Reason → Reason → Reason
  unless true  r rest = rest
  unless false r rest = r

  nilWhy : Maybe SV → Reason → Reason
  nilWhy nothing  rest = alg-unreadable
  nilWhy (just v) rest = constWhy (constOf (just v)) rest
    where
      constWhy : Maybe ℤ → Reason → Reason
      constWhy (just _) rest = rest
      constWhy nothing  rest = nil-not-constant

  -- (when every check passed `sumFold?` accepted the fold and its reason is never read; `not-add`)
  consWhy : Maybe SV → Reason
  consWhy nothing  = alg-unreadable
  consWhy (just _) = not-add

-- ★ why `sumFold?` rejects a fold: its checks in its order (the layer, the result type, the nil
-- layer read and constant, the cons layer read and an add)
sumWhy : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ F A) A → Reason
sumWhy {E = E} {A = A} ds F alg =
  unless (isIntList F) not-int-list
    (unless (isInt A) result-not-int
      (nilWhy (normal ds alg (envOf E) (sv-inl sv-unit))
        (consWhy (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))))))

-- what `sumFold?` read, as a verdict (its reason when it read nothing)
sumVerdict : Maybe (ℤ × Sig × Bool) → Reason → Verdict
sumVerdict (just r) why = forward-monoid r
sumVerdict nothing  why = general why

-- ★★ THE CHOICE: an owned fold by `sumFold?`, a lent fold general. (`ds`: the table the normaliser finds a
-- label's body in)
foldVerdict : ∀ {Γ E E′ I A} → Defs Γ → (F : LF) → (w : Hold F E E′ I) → Tm Γ (algE w) (LF∙ (algF w) A) A → Verdict
foldVerdict ds F owns        alg = sumVerdict (sumFold? ds F alg) (sumWhy ds F alg)
foldVerdict ds F (borrows p) alg = general lent-no-arm

-- the verdict is an arm exactly when `sumFold?` read one (what the arm proofs are stated over)
verdict-sum : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) {r}
            → foldVerdict ds F owns alg ≡ forward-monoid r → sumFold? ds F alg ≡ just r
verdict-sum ds F alg q = go (sumFold? ds F alg) q
  where
    go : ∀ m {r} → sumVerdict m (sumWhy ds F alg) ≡ forward-monoid r → m ≡ just r
    go (just r) refl = refl
    go nothing  ()

------------------------------------------------------------------------
-- 3. Printing (design §2.3: one fixed string per reason; nothing internal)
------------------------------------------------------------------------

showReason : Reason → String
showReason not-int-list     = "not a list of Int"
showReason result-not-int   = "result not the head's type"
showReason alg-unreadable   = "algebra not readable"
showReason nil-not-constant = "nil not a constant"
showReason not-add          = "not an add of the head and the tail"
showReason lent-no-arm      = "lent fold: no lent arm"

-- `forward-monoid(OP[, nil=C])`: the op as the surface writes it; `nil` only when it is not the
-- unit (0)
showVerdict : Verdict → String
showVerdict (forward-monoid (c , s , h)) = "forward-monoid(+" ++ nilPart c ++ ")"
  where
    nilPart : ℤ → String
    nilPart (+_ zero) = ""
    {-# CATCHALL #-}
    nilPart c         = ", nil=" ++ Data.Integer.Show.show c
showVerdict (general r) = "general(" ++ showReason r ++ ")"
