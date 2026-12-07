-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VSumSeg — plan 0.159 R2b (D659 O2/O4, D669): ★ A LIST'S
-- WORDS ARE A SEGMENT. A core list value (`μ (1 + b × X)`) whose words at
-- VLower's layout are `VV rd v ws` is one word heading `VSumLoop.LSeg` of
-- its heads' words (`heads v`) through its cons nodes' cells (`ids v`):
-- what the arm's call (`VSumCall.Call.callRun`) takes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
import Data.List
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VSumSeg
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt
open import Once.LinCore.Keys fmt bw using (Univ; cty)
open import Once.LinCore.Values fmt bw
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode fmt using (VFun)
open import Once.LinCore.VWords fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VLower fmt bw using (lay-null; cellW)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Once.LinCore.VSumLoop fmt ans bw using (module L)

-- the core's list type (D621: `lay-null`)
IL : Base → LTy
IL b = μt (Kone ⊕f (Kb b ⊗f Idf))

-- a list's cons nodes, first to last
ids : ∀ {b} → MV (IL b) → List Id
ids (mmu i (minl mone))                 = []
ids (mmu i (minr (mpair (mbase h) t)))  = i ∷ ids t

module S {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf
  open L {FS} U ncty wordOf ldConst fr P using (LSeg)

  -- a list's heads' words, first to last
  heads : ∀ {b} → MV (IL b) → List W
  heads (mmu i (minl mone))                = []
  heads (mmu i (minr (mpair (mbase h) t))) = wordOf h ∷ heads t

  -- ★ a list's words: one word, heading the segment of its heads through its cons cells (placed: D672)
  vv-lseg : ∀ {θ rd al b} {v : MV (IL b)} {ws} → VV (θ , rd , al) v ws
          → Σ W λ x → ws ≡ x ∷ [] × LSeg rd x (heads v) (Data.List.map (place θ) (ids v))
  vv-lseg (vmuC () _ _ _)
  vv-lseg vnil = _ , refl , refl
  vv-lseg {θ} {rd} (vcons {i = i} (vpair (vbase {x = h}) pt) at _) = go (vv-lseg pt) at
    where
      go : ∀ {wt} → Σ W (λ x → wt ≡ x ∷ [] × LSeg rd x (heads _) (Data.List.map (place θ) (ids _))) → At rd (place θ i) 0 (ordW (wordOf h ∷ wt))
         → Σ W λ x → cellPtr (place θ i) ∷ [] ≡ x ∷ [] × LSeg rd x (wordOf h ∷ heads _) (place θ i ∷ Data.List.map (place θ) (ids _))
      go (x′ , refl , ls) (rl , rh , _) = cellPtr (place θ i) , refl , refl , rh , x′ , rl , ls

  -- ★ D690: a list's cons cells are live blocks of the cons width (the null nil has none)
  vv-live : ∀ {θ rd al b} {v : MV (IL b)} {ws} → VV (θ , rd , al) v ws
          → All (λ i → LiveB al (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) (IL b))))) (ids v)
  vv-live (vmuC () _ _ _)
  vv-live vnil = []
  vv-live (vcons (vpair vbase pt) _ lb) = lb ∷ vv-live pt
