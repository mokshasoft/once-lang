-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Verdict — plan 0.159 T3b S2 (D768; docs/design/t3b/design.md §2.1,
-- §2.3, §4.3): THE CHOICE of a fold's block, one value that the code and `--report` both read.
--
-- `foldVerdict ds F w alg` is a fold's verdict: `forward-monoid` (its block is an arm, a forward
-- loop: `VCode.Compile.Lower.monoidFoldFun`) or `general REASON` (the image's own code, `lowBlock`).
-- `VCode.Compile.Lower.blockFun` cases on it (through `verdictOf`, there), and `Compile.Report`
-- prints it, so the report is the codegen's own choice, not a second recogniser beside it.
--
-- An owned fold's verdict is the monoid recogniser's (S5: `CoreOpt.Recognise.Monoid.monoidFold?`,
-- its reason `monoidWhy`); a lent fold's is `lentRead`'s (S6b: a list of `Unit + Unit` read as the case
-- form; otherwise `general`, reason `lent-no-arm`). No arch argument: the verdict, and so the report, is
-- the same on every arch (§4.2).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Verdict (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Integer using (ℤ; +_)
open import Data.Nat using (zero)
open import Data.Bool.Base using (Bool; true; false)
import Data.Integer.Show
open import Data.String using (String; _++_)
import Data.String
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Spec.Name using (CanonicalName)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; blockV)
open import Once.Arith.Machine.IR using (MArithIR; alit; aflit; ainput; aadd; asub; amul; adiv; amod; aneg; ai2f; acmp; afcmp)
open import Once.Arith.Type using (NumType; NInt; NFloat)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-head; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?; monoidWhy; Reason; not-word-list; result-not-head;
  alg-unreadable; nil-not-constant; tail-unused; tail-twice; not-op; op-not-monoid; case-not-arm; lent-no-arm)

------------------------------------------------------------------------
-- 1. Verdicts, and the choice
------------------------------------------------------------------------

-- ★ a fold's verdict. `forward-monoid` carries what the arm's code is built from
data Verdict : Set where
  forward-monoid : MonoidFold → Verdict
  general        : Reason → Verdict

-- what `monoidFold?` read, as a verdict (its reason when it read nothing)
monoidVerdict : Maybe MonoidFold → Reason → Verdict
monoidVerdict (just m) why = forward-monoid m
monoidVerdict nothing  why = general why

-- ★ T3b S6b (D768): a lent fold's reading. The lent algebra's functor is `shapeF F` (a nested datum's
-- position read as `Unit`, D520), so the arm's layout is decided on `F` itself: a list of `Unit + Unit`
-- (`BListV`, where `shapeF F` is `F`), its algebra read by `monoidFold?` as the owned one's. The case form
-- only (`caseOnly`): the op form's lent loop (`VCode.Compile.Lower.LentOpCode`) is staged until its proof.
data BListV : LF → Set where
  is-blist : BListV (Kone ⊕f ((Kone ⊕f Kone) ⊗f Idf))

blist? : (F : LF) → Maybe (BListV F)
blist? (Kone ⊕f ((Kone ⊕f Kone) ⊗f Idf)) = just is-blist
{-# CATCHALL #-}
blist? _ = nothing

caseOnly : Maybe MonoidFold → Maybe MonoidFold
caseOnly (just (mcase c z))         = just (mcase c z)
caseOnly (just (mfold c g s hFirst)) = nothing
caseOnly nothing                    = nothing

lentVia : ∀ {Γ E A} (ds : Defs Γ) {F} → Maybe (BListV F) → Tm Γ E (LF∙ (shapeF F) A) A → Maybe MonoidFold
lentVia ds (just is-blist) alg = caseOnly (monoidFold? ds (Kone ⊕f ((Kone ⊕f Kone) ⊗f Idf)) alg)
lentVia ds nothing         alg = nothing

lentRead : ∀ {Γ E A} (ds : Defs Γ) (F : LF) → Tm Γ E (LF∙ (shapeF F) A) A → Maybe MonoidFold
lentRead ds F alg = lentVia ds (blist? F) alg

-- ★★ THE CHOICE: an owned fold by `monoidFold?`, a lent fold by `lentRead`. (`ds`: the table the
-- normaliser finds a label's body in)
foldVerdict : ∀ {Γ E E′ I A} → Defs Γ → (F : LF) → (w : Hold F E E′ I) → Tm Γ (algE w) (LF∙ (algF w) A) A → Verdict
foldVerdict ds F owns        alg = monoidVerdict (monoidFold? ds F alg) (monoidWhy ds F alg)
foldVerdict ds F (borrows p) alg = monoidVerdict (lentRead ds F alg) lent-no-arm

-- the verdict is an arm exactly when `monoidFold?` read one (what the arm proofs are stated over)
verdict-monoid : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) {m}
               → foldVerdict ds F owns alg ≡ forward-monoid m → monoidFold? ds F alg ≡ just m
verdict-monoid ds F alg q = go (monoidFold? ds F alg) q
  where
    go : ∀ r {m} → monoidVerdict r (monoidWhy ds F alg) ≡ forward-monoid m → r ≡ just m
    go (just m) refl = refl
    go nothing  ()

-- a lent fold's verdict is an arm exactly when `lentRead` read one
verdict-lent : ∀ {Γ E A} (ds : Defs Γ) F (p : lentOn ≡ true) (alg : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) {m}
             → foldVerdict ds F (borrows p) alg ≡ forward-monoid m → lentRead ds F alg ≡ just m
verdict-lent ds F p alg q = go (lentRead ds F alg) q
  where
    go : ∀ r {m} → monoidVerdict r lent-no-arm ≡ forward-monoid m → r ≡ just m
    go (just m) refl = refl
    go nothing  ()

------------------------------------------------------------------------
-- 2. Printing (design §2.3: one fixed string per reason; nothing internal)
------------------------------------------------------------------------

private
  typeS : NumType → String
  typeS NInt   = "Int"
  typeS NFloat = "Float"

  -- an operator of a number type, as the surface writes it (a `Float`'s ends in a dot)
  operS : NumType → String → String
  operS NInt   o = "Int " ++ o
  operS NFloat o = "Float " ++ o ++ "."

  -- a block's operator: its body's root
  rootS : ∀ {sh n} → MArithIR sh n → String
  rootS {n = n} (alit _)      = typeS n ++ " literal"
  rootS {n = n} (aflit _)     = typeS n ++ " literal"
  rootS {n = n} (ainput _)    = typeS n ++ " input"
  rootS {n = n} (aadd _ _)    = operS n "+"
  rootS {n = n} (asub _ _)    = operS n "-"
  rootS {n = n} (amul _ _)    = operS n "*"
  rootS {n = n} (adiv _ _)    = operS n "/"
  rootS {n = n} (amod _ _)    = operS n "%"
  rootS {n = n} (aneg _)      = operS n "-"
  rootS         (ai2f _)      = "Int to Float"
  rootS         (acmp _ _ _)  = "Int comparison"
  rootS         (afcmp _ _ _) = "Float comparison"

  -- an op: its block's operator, or its name
  opS : ∀ {A B} → CanonicalName → SigOpSem A B → String
  opS c (blockV e _ _) = rootS e
  {-# CATCHALL #-}
  opS c _ = Data.String.intersperse "." (CanonicalName.parts c)

showReason : Reason → String
showReason not-word-list     = "not a list of words"
showReason result-not-head   = "result not the head's type"
showReason alg-unreadable    = "algebra not readable"
showReason nil-not-constant  = "nil not a constant"
showReason tail-unused       = "tail unused"
showReason tail-twice        = "tail used twice"
showReason not-op            = "not an op of the head and the tail"
showReason (op-not-monoid s) = "op not a monoid: " ++ opS (SigOpInfo.name (Sig.info s)) (SigOpInfo.sem (Sig.info s))
showReason case-not-arm      = "case arm not the tail or its own head"
showReason lent-no-arm       = "lent fold: no lent arm"

-- `forward-monoid(OP[, g=const K][, nil=C])`: the op as the surface writes it; `g` when the cons
-- layer reads no head; `nil` only when it is not the unit (0)
showVerdict : Verdict → String
showVerdict (forward-monoid (mfold c g s h)) = "forward-monoid(+" ++ genPart g ++ nilPart c ++ ")"
  where
    genPart : Gen → String
    genPart g-head    = ""
    genPart (g-lit k) = ", g=const " ++ Data.Integer.Show.show k

    nilPart : ℤ → String
    nilPart (+_ zero) = ""
    {-# CATCHALL #-}
    nilPart c         = ", nil=" ++ Data.Integer.Show.show c
-- (S6a) the case form: `forward-monoid(and|or[, nil=T], zero=Z)`, the tags by `Bool`'s names (`inl` false)
showVerdict (forward-monoid (mcase c z)) = "forward-monoid(" ++ opName z ++ nilT z c ++ ", zero=" ++ tagName z ++ ")"
  where
    tagName : Bool → String
    tagName false = "false"
    tagName true  = "true"

    opName : Bool → String
    opName false = "and"
    opName true  = "or"

    -- the nil's tag, when it is not the unit (the tag other than the zero)
    nilT : Bool → Bool → String
    nilT false true  = ""
    nilT true  false = ""
    nilT false false = ", nil=false"
    nilT true  true  = ", nil=true"
showVerdict (general r) = "general(" ++ showReason r ++ ")"
