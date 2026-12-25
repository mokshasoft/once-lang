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
import Data.Maybe
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _<ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Normalise fmt
  using (normal; envOf; pureSig; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-cond; sv-hidden; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-app)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf; layIn; kidsOf; has)

-- (how a node's answer is given: its words as they are (`rets`), or one word picked by a test (`pick`: the node's
-- words the two sides, the test's inl's `a` and its inr's `b`, then the test `c`, last so that its code ends where it
-- is branched on; height's `max(l, r) + k`, plan 0.159 option (b)))
data Answer : Set where
  rets pick : Answer

-- ★ what is read: the answer's words at nil, and at a node
record Recursion : Set where
  constructor recursion
  field
    width : ℕ            -- the answer's words
    nils  : List SV
    nodes : List SV
    given : Answer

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

-- (one word, a test's two sides: each part straight; the sides, then the test)
pickParts : ℕ → ℕ → List SV → Maybe (SV × SV × SV)
pickParts m 1 (sv-cond c a b ∷ []) = if straight m c ∧ straight m a ∧ straight m b then just (a , b , c) else nothing
{-# CATCHALL #-}
pickParts m w cs = nothing

picked : ℕ → ℕ → List SV → List SV → Maybe Recursion
picked m w zs cs = Data.Maybe.map (λ t → recursion 1 zs (proj₁ t ∷ proj₁ (proj₂ t) ∷ proj₂ (proj₂ t) ∷ []) pick) (pickParts m w cs)

-- (a pick's parts are the one word's test's)
pick-cs : ∀ m w cs {a b c} → pickParts m w cs ≡ just (a , b , c) → cs ≡ sv-cond c a b ∷ []
pick-cs m (suc zero) (sv-cond c a b ∷ []) q = ifC (straight m c ∧ straight m a ∧ straight m b) q
  where
    ifC : ∀ t {a′ b′ c′} → (if t then just (a , b , c) else nothing) ≡ just (a′ , b′ , c′) → sv-cond c a b ∷ [] ≡ sv-cond c′ a′ b′ ∷ []
    ifC true  refl = refl
    ifC false ()
pick-cs m zero cs ()
pick-cs m (suc (suc w)) cs ()
pick-cs m (suc zero) [] ()
pick-cs m (suc zero) (sv-cond _ _ _ ∷ _ ∷ _) ()
pick-cs m (suc zero) (sv-unit ∷ _) ()
pick-cs m (suc zero) ((sv-pair _ _) ∷ _) ()
pick-cs m (suc zero) ((sv-inl _) ∷ _) ()
pick-cs m (suc zero) ((sv-inr _) ∷ _) ()
pick-cs m (suc zero) ((sv-var _) ∷ _) ()
pick-cs m (suc zero) (sv-hidden ∷ _) ()
pick-cs m (suc zero) ((sv-lit _) ∷ _) ()
pick-cs m (suc zero) ((sv-op _ _) ∷ _) ()
pick-cs m (suc zero) ((sv-lam1 _ _ _) ∷ _) ()
pick-cs m (suc zero) ((sv-lamω _ _ _) ∷ _) ()
pick-cs m (suc zero) ((sv-lamωᶜ _ _ _) ∷ _) ()
pick-cs m (suc zero) ((sv-ct _) ∷ _) ()
pick-cs m (suc zero) ((sv-in _) ∷ _) ()
pick-cs m (suc zero) ((sv-app _ _) ∷ _) ()

-- (what it reads is a pick)
picked-pick : ∀ m w zs cs {r} → picked m w zs cs ≡ just r → Recursion.given r ≡ pick
picked-pick m w zs cs {r} q = at (pickParts m w cs) q
  where
    at : ∀ t → Data.Maybe.map (λ t → recursion 1 zs (proj₁ t ∷ proj₁ (proj₂ t) ∷ proj₂ (proj₂ t) ∷ []) pick) t ≡ just r
       → Recursion.given r ≡ pick
    at (just _) refl = refl
    at nothing  ()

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
      in if all (straight 0) zs ∧ all (straight (n + length ks * w)) cs then just (recursion w zs cs rets)
         else (if all (straight 0) zs then picked (n + length ks * w) w zs cs else nothing)
