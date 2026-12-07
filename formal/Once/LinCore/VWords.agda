-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VWords — plan 0.159 R2b (D669): ★ A VALUE'S WORDS ON THE
-- VCODE MACHINE, AT VLOWER'S CELL LAYOUT (D621, D633). `Words.VW` is the
-- slot path's layout: every μ node a cell of its layer's words, tag first.
-- VLower lays a μ type out by `muLay`:
--
--   * `lay-cell` (any layer but `1 + G`): as `VW`, a cell of the layer's
--     words, its tag first (`vmuC`);
--   * `lay-null` (`1 + G`, a list, a counter, a tree): the nil node is the
--     word of the tag 0, no cell (`vnil`); a cons node is a cell of its
--     payload's words alone, no tag, its LAST word first (`cellOrd`, the
--     list's link at the allocator's `free-link`) (`vcons`).
--
-- Products, sums, bases, cell types, closures and ν cells are `VW`'s.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Machine.SMCore using (StoredValue; SV-Tag)

module Once.LinCore.VWords
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Values fmt bw
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Image fmt bw using (okey; kobs)
open import Once.LinCore.Layout fmt bw
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VLower fmt bw using (MuLay; lay-cell; lay-null; muLay)

-- ★ D633: a null-nil cell's words: the payload's last word first, then the rest (`VLower.cellOrd` on words)
lastW : ∀ {X : Set} → X → List X → X
lastW x []       = x
lastW x (y ∷ ys) = lastW y ys

initW : ∀ {X : Set} → X → List X → List X
initW x []       = []
initW x (y ∷ ys) = x ∷ initW y ys

ordW : ∀ {X : Set} → List X → List X
ordW []       = []
ordW (x ∷ xs) = lastW x xs ∷ initW x xs

module VRelW {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At; CodeOf; CodeOfC; CodeOfF; Word1)

  -- ★ a value's words at VLower's layout, its cells in the heap
  data VV (rd : HeapLocation → Maybe W) : ∀ {A} → MV A → List W → Set where
    vone  : VV rd mone []
    vpair : ∀ {A B} {a : MV A} {b : MV B} {wa wb} → VV rd a wa → VV rd b wb → VV rd (mpair a b) (wa ++ wb)
    vinl  : ∀ {A B} {a : MV A} {wa pad} → VV rd a wa → length (wa ++ pad) ≡ wsz A ⊔ wsz B
          → VV rd (minl {B = B} a) (SV-Tag 0 ∷ wa ++ pad)
    vinr  : ∀ {A B} {b : MV B} {wb pad} → VV rd b wb → length (wb ++ pad) ≡ wsz A ⊔ wsz B
          → VV rd (minr {A = A} b) (SV-Tag 1 ∷ wb ++ pad)
    vbase : ∀ {b} {x : ⟦ b ⟧b} → VV rd (mbase x) (wordOf x ∷ [])
    -- a tagged cell (`lay-cell`)
    vmuC  : ∀ {F i} {v : MV (LF∙ F (μt F))} {wv} → muLay F ≡ lay-cell → VV rd v wv → At rd i 0 wv
          → VV rd (mmu i v) (cellPtr i ∷ [])
    -- ★ the null node (`lay-null`): the tag 0, no cell
    vnil  : ∀ {G i} → VV rd (mmu {F = Kone ⊕f G} i (minl mone)) (SV-Tag 0 ∷ [])
    -- ★ a cons node (`lay-null`): a cell of the payload's words, its last first
    vcons : ∀ {G i} {p : MV (LF∙ G (μt (Kone ⊕f G)))} {wp} → VV rd p wp → At rd i 0 (ordW wp)
          → VV rd (mmu {F = Kone ⊕f G} i (minr p)) (cellPtr i ∷ [])
    vct   : ∀ {l X} {x : MV X} {w} → VV rd x w → VV rd (mct {l = l} x) w
    vfn   : ∀ {k g X A B i} {lam : Lam k g X A B} {x : MV X} {wx wb wc wf wo}
          → Word1 lam wb → CodeOfC X wc → CodeOfF X wf → CodeOf (okey lam) wo → VV rd x wx
          → At rd i 0 (cellPtr i ∷ wb ∷ wc ∷ wf ∷ wo ∷ wx)
          → VV rd (mfn i lam x) (cellPtr i ∷ [])
    vnu   : ∀ {F S i} {p : MV (Coalg F S ⊗t S)} {wp wo wc wf wo′}
          → CodeOf (_ , kobs ε F S) wo → CodeOfC (cty (F , S)) wc → CodeOfF (cty (F , S)) wf
          → CodeOf (_ , kobs ε F S) wo′ → VV rd p wp
          → At rd i 0 (cellPtr i ∷ wo ∷ wc ∷ wf ∷ wo′ ∷ wp)
          → VV rd (mnu i p) (cellPtr i ∷ [])

  -- a value's words are its type's
  vv-len : ∀ {rd A} {v : MV A} {ws} → VV rd v ws → length ws ≡ wsz A
  vv-len vone            = refl
  vv-len (vpair {wa = wa} {wb} p q) = trans (length-++ wa) (cong₂ _+_ (vv-len p) (vv-len q))
  vv-len (vinl p e)      = cong suc e
  vv-len (vinr p e)      = cong suc e
  vv-len vbase           = refl
  vv-len (vmuC _ p c)    = refl
  vv-len vnil            = refl
  vv-len (vcons p c)     = refl
  vv-len (vct p)         = vv-len p
  vv-len (vfn _ _ _ _ p c) = refl
  vv-len (vnu _ _ _ _ p c) = refl
