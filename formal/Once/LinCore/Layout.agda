-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Layout — plan 0.146 B1.4b, part 2: the image's words (D435).
--
-- * A value is words: a flat value its `Spec.ABI` words (`wsz`: `Unit` none,
--   a scalar one, a pair its two in order, a sum its tag and its payload
--   padded to the larger side); a tagged closure its environment's; a μ
--   node, a closure, a ν one word, the address of its cell.
-- * A block's frame (D434: one per call, at the block's closed shape) has two
--   regions at fixed offsets. The ENVIRONMENT's: each slot a buffer holding
--   the words of what it sees (a view's are a copy: it reads, never owns; a
--   lend's are the lent pair's), stacked upward from slot 0. The OPERAND
--   STACK's, above it, growing DOWNWARD from the frame's top, so the top
--   element is at the lowest offset and a pair on the stack is its two
--   components in place.
-- * Each region is sized by the most its block's code reaches (`peak`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Relation.Unary.Any as Any
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Layout
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.IR.Semantics.Trace using (T)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Core.Values fmt bw using (wsz)

------------------------------------------------------------------------
-- 1. WORDS.
------------------------------------------------------------------------

-- a value's words (D435; `Spec.ABI.words` on the flat types): `Core.Values.wsz` (D471)

-- a stack's words
ws : List LTy → ℕ
ws []       = 0
ws (A ∷ As) = wsz A + ws As

-- ★ D520: an environment entry's offset (the entries below it, in words)
eoff : ∀ {T Es} → T ∈ Es → ℕ
eoff (Any.here {xs = Es} _) = ws Es
eoff (Any.there q)          = eoff q

-- a shape's: its environment's, its operand stack's
envW : Sh → ℕ
envW (Es ∣ S) = ws Es

opW : Sh → ℕ
opW (Es ∣ S) = ws S

------------------------------------------------------------------------
-- 2. THE MOST A CODE REACHES: each region's size.
------------------------------------------------------------------------

infixr 6 _⊔²_
_⊔²_ : ℕ × ℕ → ℕ × ℕ → ℕ × ℕ
(a , b) ⊔² (c , d) = a ⊔ c , b ⊔ d

at : Sh → ℕ × ℕ
at sh = envW sh , opW sh

peakI : ∀ {sh sh′} → Insᴵ sh sh′ → ℕ × ℕ
peakC : ∀ {sh T} → Codeᴵ sh T → ℕ × ℕ

peakI (loop c) = peakC c
-- a swap keeps its top element below the stack while it moves the next
peakI (swap {A = A} {B} {S}) = 0 , wsz A + ws (A ∷ B ∷ S)
-- (D505: the exchange keeps the node's old words below the stack while it moves the new ones in)
peakI (xchg {F = F} {L} {S} e) = 0 , wsz L + ws (μt F ∷ L ∷ S)
-- (D513: the list copy's scratch below the stack: its node buffer and four slots)
peakI (lcopy {F = F} {S} l) = 0 , (4 + wsz (LF∙ F (μt F))) + ws S
peakI (prim ds {S = S} (lswap {A = A} {B = B})) = 0 , wsz A + ws ((A ⊗t B) ∷ S)
-- (D492: `ldist` is a swap of `X` and the sum's tag)
peakI (prim ds {S = S} (ldist {X = X} {A = A} {B = B})) = 0 , wsz X + ws ((X ⊗t (A ⊕t B)) ∷ S)
{-# CATCHALL #-}
peakI _        = 0 , 0

peakC {sh} end           = at sh
peakC {sh} (i ⨾ c)       = at sh ⊔² peakI i ⊔² peakC c
peakC {sh} (case c₁ c₂)  = at sh ⊔² peakC c₁ ⊔² peakC c₂
peakC {sh} (ecase c₁ c₂) = at sh ⊔² peakC c₁ ⊔² peakC c₂
peakC {sh} halted        = at sh

------------------------------------------------------------------------
-- 3. OFFSETS in a frame whose environment region holds `EP` words and whose
-- operand region `OP`.
------------------------------------------------------------------------

record Frame : Set where
  constructor frame
  field
    EP OP : ℕ
open Frame

-- the frame's slots: both regions
budget : Frame → ℕ
budget φ = EP φ + OP φ

-- a block's frame: the most its code reaches
frameOf : ∀ {sh T} → Codeᴵ sh T → Frame
frameOf c = frame (proj₁ (peakC c)) (proj₂ (peakC c))

-- the top environment slot's first word: the words of the slots below it
envAt : List LTy → ℕ
envAt Es = ws Es

-- the top operand's first word: the region's top, less the stack's words
opAt : Frame → List LTy → ℕ
opAt φ S = budget φ ∸ ws S
