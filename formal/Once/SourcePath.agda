{-# OPTIONS --safe #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.SourcePath — where a node came from (plan 0.159 T3b, D764 (1) as amended by D768;
-- docs/design/t3b/design.md §1).
--
-- A source path is a definition's name and the steps from that definition's root to the node, over
-- the CHECKED, INLINED tree (`Surface.Syntax.Expr` after `Inline.Defs`): the first tree every later
-- pass shares, and the inliner is the one walk that visits every definition on `--vcode`. A step is
-- a former of that tree and the child taken (`coerce` and `closed` are no step: the checker and the
-- inliner insert them). It is an implicit FIELD `{at}` of each former `--report` names (now the
-- checked `cata` and the core `lcata`), omitted in every pattern: no proof reads it, the emitted code
-- cannot depend on it. The checker writes `unplaced`; the inliner writes the path; every pass copies
-- it. Place and content stay apart: a block's name is its content's, the path is only a report key.
------------------------------------------------------------------------

module Once.SourcePath where

open import Data.List using (List; []; _∷_; foldr)
open import Data.Nat using (ℕ)
open import Data.Nat.Show using (show)
open import Data.String using (String; _++_)

-- the checked tree's formers that have children (`f-`: `let`, `case` are keywords)
data Former : Set where
  f-lam f-app f-effApp f-pair f-fst f-snd f-inl f-inr f-case f-absurd f-let f-num : Former
  f-liftMorphism f-morphApp f-comp f-copair f-fork f-curry f-cata f-ana f-loop : Former

record Step : Set where
  constructor step
  field
    former : Former
    child  : ℕ

-- the definition, then the steps from its root, the LAST step first (a walk conses as it descends)
record SrcPath : Set where
  constructor at
  field
    def    : String
    rsteps : List Step

-- no path known (the checker's output, a fold a pass makes with no source)
unplaced : SrcPath
unplaced = at "?" []

-- one step down
_▸_ : SrcPath → Step → SrcPath
at d ss ▸ s = at d (s ∷ ss)

infixl 5 _▸_

showFormer : Former → String
showFormer f-lam          = "lam"
showFormer f-app          = "app"
showFormer f-effApp       = "effApp"
showFormer f-pair         = "pair"
showFormer f-fst          = "fst"
showFormer f-snd          = "snd"
showFormer f-inl          = "inl"
showFormer f-inr          = "inr"
showFormer f-case         = "case"
showFormer f-absurd       = "absurd"
showFormer f-let          = "let"
showFormer f-num          = "num"
showFormer f-liftMorphism = "liftMorphism"
showFormer f-morphApp     = "morphApp"
showFormer f-comp         = "comp"
showFormer f-copair       = "copair"
showFormer f-fork         = "fork"
showFormer f-curry        = "curry"
showFormer f-cata         = "cata"
showFormer f-ana          = "ana"
showFormer f-loop         = "loop"

-- `def/former.child/…`, root first (`unplaced` prints `?`: no definition has that name)
showPath : SrcPath → String
showPath (at d ss) = d ++ foldr (λ s r → r ++ "/" ++ showFormer (Step.former s) ++ "." ++ show (Step.child s)) "" ss
