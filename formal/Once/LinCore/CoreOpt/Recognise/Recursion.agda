-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Recursion — plan 0.159 C9 (the user, 2026-12-16), unproved: A TREE'S FOLD TO WORDS BY
-- A STRAIGHT EXPRESSION.
--
-- The layer is `Recognise.Tree`'s: `Unit +` a product of words and at least two recursive fields, numbered from 0 in
-- their order, `n` of them. The answer is one word or a product of words, `w` of them. The algebra's normal form
-- (`CoreOpt.Normalise`) is read at symbols: `v0 … v(n-1)` the node's fields (a recursive one is not met), and from
-- `n` on the children's answers, the `k`-th recursive field's word `j` at `n + k*w + j`. Read: every word of the
-- answer, at nil and at a node, is pure operations over those symbols and constants, with no test and no cell built.
--
-- Such a fold needs every child's answer at the node, so it goes down and comes back up. `VCode.Compile.Lower` lays it
-- out as the hand's recursion (bench/cata/hand/tree-general.s at CHAIN), which needs the expression as it is: what can
-- be computed before the last child is folded is, so that little waits on the stack.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Recursion (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
open import Data.Nat using (ℕ; suc; _+_; _*_; _<ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt
  using (normal; envOf; pureSig; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf; layIn; kidsOf; has)

-- ★ what is read: the answer's words at nil, and at a node
record Recursion : Set where
  constructor recursion
  field
    width : ℕ            -- the answer's words
    nils  : List SV
    nodes : List SV

-- an answer's words (a product of words alone)
widthOf : LTy → Maybe ℕ
widthOf (Bt b)   = just 1
widthOf (A ⊗t B) = widthOf A >>= λ a → widthOf B >>= λ b → just (a + b)
{-# CATCHALL #-}
widthOf A        = nothing

-- an answer as a value of symbols, from number `i`
answer : LTy → ℕ → SV × ℕ
answer (A ⊗t B) i = both (answer A i)
  where
    both : SV × ℕ → SV × ℕ
    both (a , m) = sv-pair a (proj₁ (answer B m)) , proj₂ (answer B m)
{-# CATCHALL #-}
answer A        i = sv-var i , suc i

-- an answer's words, from a value of it
wordsOf : LTy → SV → Maybe (List SV)
wordsOf (A ⊗t B) (sv-pair a b) = wordsOf A a >>= λ as → wordsOf B b >>= λ bs → just (as ++ bs)
wordsOf (Bt b)   v             = just (v ∷ [])
{-# CATCHALL #-}
wordsOf A        v             = nothing

-- the layer as a value of symbols: field `i` on, the answers from number `a` on
module Layer (A : LTy) where

  layer : LF → ℕ → ℕ → SV × ℕ × ℕ
  layer Idf      i a = proj₁ (answer A a) , suc i , proj₂ (answer A a)
  layer (Kb b)   i a = sv-var i , suc i , a
  layer (G ⊗f H) i a = both (layer G i a)
    where
      both : SV × ℕ × ℕ → SV × ℕ × ℕ
      both (u , j , b) = sv-pair u (proj₁ (layer H j b)) , proj₂ (layer H j b)
  {-# CATCHALL #-}
  layer G        i a = sv-unit , i , a

-- pure operations over the node's words and the children's answers
straight : ℕ → SV → Bool
straight m (sv-var i)    = i <ᵇ m
straight m (sv-lit v)    = true
straight m (sv-pair a b) = straight m a ∧ straight m b
straight m (sv-op s a)   = pureSig s ∧ straight m a
{-# CATCHALL #-}
straight m v             = false

------------------------------------------------------------------------
-- ★ The reader
------------------------------------------------------------------------

recursion? : ∀ {Γ E X A} → Defs Γ → LF → Tm Γ E X A → Maybe Recursion
recursion? {E = E} {A = A} ds F alg =
  layerOf F >>= λ G → widthOf A >>= λ w →
  normal ds alg (envOf E) (sv-inl sv-unit) >>= λ z →
  normal ds alg (envOf E) (sv-inr (proj₁ (Layer.layer A G 0 (proj₂ (layIn G 0))))) >>= λ c →
  wordsOf A z >>= λ zs → wordsOf A c >>= λ cs → read G w zs cs
  where
    read : LF → ℕ → List SV → List SV → Maybe Recursion
    read G w zs cs =
      let ks = kidsOf G 0 ; n = proj₂ (layIn G 0)
      in if all (straight 0) zs ∧ all (straight (n + length ks * w)) cs then just (recursion w zs cs) else nothing
