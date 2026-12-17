-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.EntryTest — plan 0.159 C14, unproved: A FUNCTION'S FIRST TEST MADE WHERE IT CALLS ITSELF.
--
-- A function that begins by testing a parameter for null, and there answers with constants, is a recursion over a
-- null-ended type (a fold, a copy, a free). Where it calls itself the test is made first: null, the answer is at hand and
-- no call is made. Half the children of a binary tree are null.
--
--     rs := f as ; c     =>     brt aᵢ N C ;  C: rs′ := f as ; jmp J rs′ ;  N: zs := constants ; jmp J zs ;  J(rs): c
--
-- (Each side has names of its own and the answer is the join's parameter: a name is defined in one place, so a constant
-- may still be made again by name.)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Compile.EntryTest (fmt : TargetNum) where

open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_; length; map; upTo; zipWith)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.FreeFunctions fmt using (eqName)
open import Once.LinCore.VCode.Compile.Simplify fmt using (maxF)

nth : ∀ {A : Set} → List A → ℕ → Maybe A
nth []       n       = nothing
nth (x ∷ xs) zero    = just x
nth (x ∷ xs) (suc n) = nth xs n

-- where a name is among the parameters
index : ℕ → List ℕ → Maybe ℕ
index v []       = nothing
index v (p ∷ ps) = if v ≡ᵇ p then just 0 else Data.Maybe.map suc (index v ps)

-- a constant, its definition at any name
Const : Set
Const = ℕ → VIns ℕ

-- an answer of constants alone
constants : List (ℕ × Const) → VCode ℕ → Maybe (List Const)
constants ks (vlit d v ⨾ c) = constants ((d , λ n → vlit n v) ∷ ks) c
constants ks (vtag d t ⨾ c) = constants ((d , λ n → vtag n t) ∷ ks) c
constants ks (ret xs)       = all xs
  where
    look : List (ℕ × Const) → ℕ → Maybe Const
    look []             x = nothing
    look ((d , k) ∷ ks) x = if x ≡ᵇ d then just k else look ks x
    all : List ℕ → Maybe (List Const)
    all []       = just []
    all (x ∷ xs) = look ks x Data.Maybe.>>= λ k → Data.Maybe.map (k ∷_) (all xs)
{-# CATCHALL #-}
constants ks c              = nothing

-- the test: which argument, and the answer where it is null
test : VFun ℕ → Maybe (ℕ × List Const)
test f = at (VFun.entry f)
  where
    at : VCode ℕ → Maybe (ℕ × List Const)
    at (brt t l₀ [] l₁ a₁) =
      index t (VFun.params f) Data.Maybe.>>= λ i →
      nth (VFun.blocks f) l₀ Data.Maybe.>>= λ b →
      Data.Maybe.map (i ,_) (constants [] (VBlock.body b))
    {-# CATCHALL #-}
    at c                   = nothing

module Calls (self : CanonicalName → Bool) (i : ℕ) (zs : List Const) where

  -- a code and the blocks it needs, which are placed from label `l` on; names from `n` on are free
  Out : Set
  Out = VCode ℕ × List (VBlock ℕ) × ℕ

  code  : ℕ → ℕ → VCode ℕ → Out
  callK : ℕ → ℕ → CanonicalName → List ℕ → List ℕ → VCode ℕ → Maybe ℕ → Out

  code l n (vcall g as rs ⨾ c) = callK l n g as rs c (if self g ∧ (length rs ≡ᵇ length zs) then nth as i else nothing)
  {-# CATCHALL #-}
  code l n (j ⨾ c)             = j ⨾ proj₁ (code l n c) , proj₂ (code l n c)
  {-# CATCHALL #-}
  code l n c                   = c , [] , n

  callK l n g as rs c nothing  = vcall g as rs ⨾ proj₁ (code l n c) , proj₂ (code l n c)
  callK l n g as rs c (just a) =
      brt a (suc l) [] l []
    , vblock [] (vcall g as ds ⨾ jmp (2 + l) ds)
      ∷ vblock [] (Data.List.foldr (λ k c → k ⨾ c) (jmp (2 + l) es) (zipWith (λ z e → z e) zs es))
      ∷ vblock rs (proj₁ rest) ∷ proj₁ (proj₂ rest)
    , proj₂ (proj₂ rest)
    where
      w : ℕ
      w = length rs
      ds es : List ℕ
      ds = map (n +_) (upTo w)
      es = map (λ k → n + w + k) (upTo w)
      rest : Out
      rest = code (3 + l) (n + w + w) c

  -- the blocks, each with its code changed, then the new ones
  blocks : ℕ → ℕ → List (VBlock ℕ) → List (VBlock ℕ) × List (VBlock ℕ)
  blocks l n []       = [] , []
  blocks l n (b ∷ bs) = vblock (VBlock.params b) (proj₁ o) ∷ proj₁ r , proj₁ (proj₂ o) ++ proj₂ r
    where
      o : Out
      o = code l n (VBlock.body b)
      r : List (VBlock ℕ) × List (VBlock ℕ)
      r = blocks (l + length (proj₁ (proj₂ o))) (proj₂ (proj₂ o)) bs

testF : VFun ℕ → VFun ℕ
testF f = at (test f)
  where
    at : Maybe (ℕ × List Const) → VFun ℕ
    at nothing         = f
    at (just (i , zs)) = vfun (VFun.name f) (VFun.frame f) (VFun.params f) (VFun.entry f) (proj₁ r ++ proj₂ r) (VFun.retw f)
      where
        r : List (VBlock ℕ) × List (VBlock ℕ)
        r = Calls.blocks (λ g → eqName (VFun.name f) (e-fn g)) i zs (length (VFun.blocks f)) (suc (maxF f)) (VFun.blocks f)
