-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Recognise.Tree — plan 0.159 C5 (the user, 2026-12-16), unproved: A TREE'S FOLD THAT IS A WALK.
--
-- The layer is `Unit +` a product of words and at least two recursive fields. Its fields are numbered from 0 in their
-- order, and the algebra's normal form (`CoreOpt.Normalise`) is read at the symbols `v0 v1 …` (a recursive field's the
-- fold's result there, a word's the word). Read:
--
--   * A SUM (`tsum`): each child's result added once, with terms of the node's own words; nil 0. Addition is a
--     commutative monoid, so the terms may be added in any order the nodes are met in: the walk goes down, nothing is
--     left to do on the way up.
--   * A HEIGHT (`thgt`): the greater of two children's results, plus a constant `k ≥ 0`; nil a constant. Adding `k`
--     goes over `max`, so the result is the greatest constant-plus-depth met on the way down.
--   * A NODE WRITTEN (`tnode`): nil nil, a node a node of the same layer: each child's result put once, anywhere among
--     the recursive fields, every other field an expression of the node's own words; and it may be under a test of the
--     node's own words whose other side is nil (the node is cut, its children's results dropped). A map, a mirror, a
--     prune, and all of them at once. What is written of a node reads nothing of its children, so it is written on the
--     way down.
--
-- A sum's and a height's result is an `Int`. What is read is code over names (`SV`), which `VCode.Compile.Lower` lays
-- out as the loop (bench/cata/hand/, at CHAIN: tree-common.s `sumT`/`sumB`, tree-height.s, tree-map.s, tree-mirror.s,
-- tree-prune.s). Owned and borrowed alike.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Recognise.Tree (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; _∧_; not; if_then_else_)
open import Data.Bool.ListAction using (any; all)
open import Data.Integer using (ℤ; +_)
open import Data.List using (List; []; _∷_; _++_; filterᵇ; length)
open import Data.Maybe using (Maybe; just; nothing; _<∣>_; _>>=_)
open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c; cmp-of)
open import Once.Arith.CmpOp using (CmpOp; c-lt; c-le; c-gt; c-ge)
open import Once.LinCore.Core.FlatTypes using (int; float)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Normalise fmt
  using (normal; envOf; pureSig; SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-in; sv-cond)

-- ★ what a fold is read as
data TreeFold : Set where
  -- the sum of two accumulators `v0`, `v1`; the node's terms, over its fields' numbers
  tsum : (add : SV) → (terms : List SV) → TreeFold
  -- nil's constant; the depth `v0` a level down; whether the depth `v1` is greater than the greatest so far `v0`
  thgt : (nilC : ℤ) → (down : SV) → (greater : SV) → TreeFold
  -- the test under which the node is kept, if any (and whether at its inr); the fields written, in order
  tnode : (keep : Maybe (SV × Bool)) → (fields : List SV) → TreeFold

------------------------------------------------------------------------
-- The layer's fields
------------------------------------------------------------------------

-- the fields as a value of symbols, from number `n`; the next number
layIn : LF → ℕ → SV × ℕ
layIn Idf      n = sv-var n , suc n
layIn (Kb b)   n = sv-var n , suc n
layIn (G ⊗f H) n = both (layIn G n)
  where
    both : SV × ℕ → SV × ℕ
    both (a , m) = sv-pair a (proj₁ (layIn H m)) , proj₂ (layIn H m)
{-# CATCHALL #-}
layIn G        n = sv-unit , n

-- the recursive fields' numbers
kidsOf : LF → ℕ → List ℕ
kidsOf Idf      n = n ∷ []
kidsOf (G ⊗f H) n = kidsOf G n ++ kidsOf H (proj₂ (layIn G n))
{-# CATCHALL #-}
kidsOf G        n = []

-- a product of words and recursive fields alone
flatL : LF → Bool
flatL Idf      = true
flatL Kone     = true
flatL (Kb b)   = true
flatL (G ⊗f H) = flatL G ∧ flatL H
{-# CATCHALL #-}
flatL G        = false

layerOf : LF → Maybe LF
layerOf (Kone ⊕f G) = if flatL G ∧ (1 <ᵇ length (kidsOf G 0)) then just G else nothing
{-# CATCHALL #-}
layerOf F           = nothing

------------------------------------------------------------------------
-- A sum
------------------------------------------------------------------------

has : List ℕ → ℕ → Bool
has ks n = any (n ≡ᵇ_) ks

-- a pure expression of the node's own words (of `n` fields, not the children `ks`)
own : List ℕ → ℕ → SV → Bool
own ks n (sv-var i)    = (i <ᵇ n) ∧ not (has ks i)
own ks n (sv-lit v)    = true
own ks n sv-unit       = true
own ks n (sv-pair a b) = own ks n a ∧ own ks n b
own ks n (sv-op s a)   = pureSig s ∧ own ks n a
{-# CATCHALL #-}
own ks n v             = false

-- what is added, in order
addends : SV → List SV
addends v@(sv-op s (sv-pair a b)) = if isAdd s then addends a ++ addends b else v ∷ []
{-# CATCHALL #-}
addends v                         = v ∷ []

-- an add's operation
addOf : SV → Maybe Sig
addOf (sv-op s (sv-pair a b)) = if isAdd s then just s else nothing
{-# CATCHALL #-}
addOf v                       = nothing

isKid : List ℕ → SV → Bool
isKid ks (sv-var i) = has ks i
{-# CATCHALL #-}
isKid ks v          = false

isVar : ℕ → SV → Bool
isVar k (sv-var i) = k ≡ᵇ i
{-# CATCHALL #-}
isVar k v          = false

isZero : SV → Bool
isZero (sv-lit {int} (+ zero)) = true
{-# CATCHALL #-}
isZero v                       = false

-- each child once, the rest the node's own
sumOf : List ℕ → ℕ → SV → SV → Maybe TreeFold
sumOf ks n z c = addOf c >>= λ s → at s (addends c)
  where
    single : List SV → ℕ → Bool
    single vs k = length (filterᵇ (isVar k) vs) ≡ᵇ 1
    at : Sig → List SV → Maybe TreeFold
    at s vs = terms (filterᵇ (λ v → not (isKid ks v)) vs)
      where
        terms : List SV → Maybe TreeFold
        terms es = if isZero z ∧ all (single vs) ks ∧ all (own ks n) es
                   then just (tsum (sv-op s (sv-pair (sv-var 1) (sv-var 0))) es) else nothing

------------------------------------------------------------------------
-- A height
------------------------------------------------------------------------

-- a child's result plus a literal not negative: the child, the op, the literal
plusK : SV → Maybe (ℕ × Sig × ℕ)
plusK (sv-op s (sv-pair (sv-var i) (sv-lit {int} (+ k)))) = if isAdd s then just (i , s , k) else nothing
plusK (sv-op s (sv-pair (sv-lit {int} (+ k)) (sv-var i))) = if isAdd s then just (i , s , k) else nothing
{-# CATCHALL #-}
plusK v = nothing

-- whether a comparison true says its second operand is the greater (or its first), or equal
data Up : Set where
  second first : Up

upOf : CmpOp → Maybe Up
upOf c-lt = just second
upOf c-le = just second
upOf c-gt = just first
upOf c-ge = just first
{-# CATCHALL #-}
upOf o    = nothing

-- the integer comparison a sigop is
intCmp : ∀ {A} → Maybe (CmpAt A) → Maybe CmpOp
intCmp (just (int-c o)) = just o
{-# CATCHALL #-}
intCmp _                = nothing

cmpOf : Sig → Maybe CmpOp
cmpOf s = intCmp (cmp-of (SigOpInfo.sem (Sig.info s)))

constOf : SV → Maybe ℤ
constOf (sv-lit {int} z) = just z
{-# CATCHALL #-}
constOf v                = nothing

-- two children `a`, `b` compared by `s`: the sides at false (`x`) and true (`y`) the lesser's and the greater's, each
-- with the same constant
module Height where

  hgt : ℤ → Sig → ℕ → ℕ → Up → ℕ × Sig × ℕ → ℕ × Sig × ℕ → Maybe TreeFold
  hgt z s a b u (i , t , k) (j , _ , k′) = side u
    where
      is : Bool → SV → Maybe TreeFold
      is true  g = just (thgt z (sv-op t (sv-pair (sv-var 0) (sv-lit {int} (+ k)))) g)
      is false g = nothing
      side : Up → Maybe TreeFold
      side second = is ((i ≡ᵇ a) ∧ (j ≡ᵇ b) ∧ (k ≡ᵇ k′)) (sv-op s (sv-pair (sv-var 0) (sv-var 1)))
      side first  = is ((i ≡ᵇ b) ∧ (j ≡ᵇ a) ∧ (k ≡ᵇ k′)) (sv-op s (sv-pair (sv-var 1) (sv-var 0)))

  -- the two children all there are
  two : List ℕ → ℕ → ℕ → Bool
  two ks a b = (length ks ≡ᵇ 2) ∧ has ks a ∧ has ks b ∧ not (a ≡ᵇ b)

  hgtOf : List ℕ → SV → SV → Maybe TreeFold
  hgtOf ks z (sv-cond (sv-op s (sv-pair (sv-var a) (sv-var b))) x y) =
    if two ks a b
    then (constOf z >>= λ z′ → cmpOf s >>= λ o → upOf o >>= λ u → plusK x >>= λ p → plusK y >>= λ q → hgt z′ s a b u p q)
    else nothing
  {-# CATCHALL #-}
  hgtOf ks z v = nothing

------------------------------------------------------------------------
-- A node written
------------------------------------------------------------------------

-- the same layer (`flatL`'s)
sameL : LF → LF → Bool
sameL Idf      Idf      = true
sameL Kone     Kone     = true
sameL (Kb int) (Kb int) = true
sameL (Kb float) (Kb float) = true
sameL (G ⊗f H) (I ⊗f J) = sameL G I ∧ sameL H J
{-# CATCHALL #-}
sameL G        H        = false

isTree : LF → LTy → Bool
isTree G (μt (Kone ⊕f H)) = sameL G H
{-# CATCHALL #-}
isTree G A                = false

-- a layer's fields, from a value of it
fieldsOf : LF → SV → Maybe (List SV)
fieldsOf Idf      v             = just (v ∷ [])
fieldsOf (Kb b)   v             = just (v ∷ [])
fieldsOf Kone     v             = just []
fieldsOf (G ⊗f H) (sv-pair a b) = fieldsOf G a >>= λ as → fieldsOf H b >>= λ bs → just (as ++ bs)
{-# CATCHALL #-}
fieldsOf G        v             = nothing

isNil : SV → Bool
isNil (sv-in (sv-inl v)) = true
{-# CATCHALL #-}
isNil v                  = false

module Node (G : LF) (n : ℕ) where

  ks : List ℕ
  ks = kidsOf G 0

  -- field `i` on: a child where the layer has one, the node's own words elsewhere
  placed : ℕ → List SV → Bool
  placed i []       = true
  placed i (v ∷ vs) = (if has ks i then isKid ks v else own ks n v) ∧ placed (suc i) vs

  kept : Maybe (SV × Bool) → SV → Maybe TreeFold
  kept t (sv-in (sv-inr y)) = fieldsOf G y >>= λ fs →
    if placed 0 fs ∧ all (λ k → length (filterᵇ (isVar k) fs) ≡ᵇ 1) ks then just (tnode t fs) else nothing
  {-# CATCHALL #-}
  kept t v = nothing

  node : SV → Maybe TreeFold
  node (sv-cond t x y) =
    if own ks n t then (if isNil y then kept (just (t , false)) x else if isNil x then kept (just (t , true)) y else nothing)
    else nothing
  {-# CATCHALL #-}
  node v = kept nothing v

  nodeOf : SV → SV → Maybe TreeFold
  nodeOf z c = if isNil z then node c else nothing

------------------------------------------------------------------------
-- ★ The reader (the algebra's input type is open: a borrowed fold's layer is written otherwise, its fields are the same)
------------------------------------------------------------------------

isInt : LTy → Bool
isInt (Bt int) = true
{-# CATCHALL #-}
isInt A        = false

treeFold? : ∀ {Γ E X A} → Defs Γ → LF → Tm Γ E X A → Maybe TreeFold
treeFold? {E = E} {A = A} ds F alg = layerOf F >>= λ G → read G (layIn G 0)
  where
    read : LF → SV × ℕ → Maybe TreeFold
    read G (x , n) = if isInt A then at walk else if isTree G A then at (Node.nodeOf G n) else nothing
      where
        walk : SV → SV → Maybe TreeFold
        walk z c = sumOf (kidsOf G 0) n z c <∣> Height.hgtOf (kidsOf G 0) z c
        at : (SV → SV → Maybe TreeFold) → Maybe TreeFold
        at k = normal ds alg (envOf E) (sv-inl sv-unit) >>= λ z → normal ds alg (envOf E) (sv-inr x) >>= λ c → k z c
