-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.ChainVV — plan 0.159 arm 4 (rev) B2: ★ A LIST'S WORDS FROM ITS CHAIN OF CELLS.
-- The converse of `Arm.Monoid.Segment.vv-lseg`: a list whose heads' segment runs through cells placed where θ puts its
-- cons ids, its nil placed at 0, its cells live, has the segment's first word as its words (`lseg-vv`). The owned
-- reversing walk's heap (`Arm.Walk.LoopReuse.relinkH`) holds the walked segment reversed onto the accumulator's
-- (`relink-seg`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Unit.Base using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; module MemOps)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Relation.Unary.Any using (here; there)

module Once.LinCore.VCode.Arm.Walk.ChainVV
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Core.Syntax fmt using (LF∙; μt)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial; MV; mone; mpair; minl; minr; mbase; mmu; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; lay-null; cellW)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (IL; ids; module S)
open import Once.LinCore.VCode.Arm.Walk.CorePush fmt ans bw using (revOnto)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (nilId)
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.LoopReuse

module CV {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open MemOps {FS} using (writeHeapMem)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vnil; vcons; vpair; vbase; place; LiveB)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (wh-hit; wh-miss)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LSeg; serials)
  open S {FS} U ncty wordOf ldConst fr P using (heads)
  open Once.LinCore.VCode.Arm.Walk.LoopReuse.WR fmt ans bw {FS} U ncty wordOf ldConst fr P using (relinkH; lastP; lseg-wr; all-ser)

  -- the cons cell's width
  wCell : Base → ℕ
  wCell b = cellW lay-null (wsz (LF∙ (LIST b) (IL b)))

  -- ★ a list's words from its segment
  lseg-vv : ∀ {θ rd al b} (u : MV (IL b)) {x} → LSeg rd x (heads u) (map (place θ) (ids u)) → θ (nilId u) ≡ 0
          → All (λ i → LiveB al (θ i) (wCell b)) (ids u) → VV (θ , rd , al) u (x ∷ [])
  lseg-vv (mmu i (minl mone)) refl z [] = vnil z
  lseg-vv (mmu i (minr (mpair (mbase h) t))) (refl , hh , n , hn , s) z (lb ∷ lbs) =
    vcons (vpair vbase (lseg-vv t s z lbs)) (hn , hh , tt) lb

  -- ★★ the walked segment relinked: reversed onto the accumulator's chain
  relink-seg : ∀ (H : HeapLocation → Maybe W) {x} hs is y {hsA isA}
             → LSeg H x hs is → Unique (serials is) → LSeg H y hsA isA
             → All (λ j → All (λ k → ¬ serial j ≡ serial k) isA) is
             → LSeg (relinkH H is y) (lastP y is) (revOnto hs hsA) (revOnto is isA)
  relink-seg H []       []       y refl _        sA _        = sA
  relink-seg H (h ∷ hs) (i ∷ is) y {hsA} {isA} (refl , hh , n , hn , s) (u ∷ us) sA (d ∷ ds) =
    relink-seg H₁ hs is (cellPtr i) (lseg-wr H i y hs is (all-ser {i} is u) s) us
      (refl , hh₁ , y , wh-hit H (cellLoc i cellLink) y , lseg-wr H i y hsA isA d sA)
      (apart is (all-ser {i} is u) ds)
    where
      H₁ = writeHeapMem H (cellLoc i cellLink) y
      hh₁ : H₁ (cellLoc i 1) ≡ just h
      hh₁ = trans (wh-miss H (cellLoc i cellLink) y (cellLoc i 1) (λ e → no10 (cong HeapLocation.heap-offset e))) hh
        where
          no10 : ¬ 0 ≡ 1
          no10 ()
      apart : ∀ js → All (λ j → ¬ serial i ≡ serial j) js → All (λ j → All (λ k → ¬ serial j ≡ serial k) isA) js
            → All (λ j → All (λ k → ¬ serial j ≡ serial k) (i ∷ isA)) js
      apart []       []       []         = []
      apart (j ∷ js) (q ∷ qs) (dj ∷ djs) = ((λ e → q (sym e)) ∷ dj) ∷ apart js qs djs
  relink-seg H []       (_ ∷ _)  y () _ _ _
  relink-seg H (_ ∷ _)  []       y () _ _ _

  -- a segment over a heap read the same
  lseg-ext : ∀ {H H′ : HeapLocation → Maybe W} → (∀ l → H′ l ≡ H l) → ∀ {x} hs is → LSeg H x hs is → LSeg H′ x hs is
  lseg-ext e []       []       s = s
  lseg-ext e (h ∷ hs) (i ∷ is) (px , hh , n , hn , s) = px , trans (e _) hh , n , trans (e _) hn , lseg-ext e hs is s
  lseg-ext e []       (_ ∷ _)  ()
  lseg-ext e (_ ∷ _)  []       ()

  -- ★ the relinking writes the walked cells' links alone
  relink-miss : ∀ (H : HeapLocation → Maybe W) is y hl → All (λ b → ¬ ref-of {FS} hl ≡ b) (serials is) → relinkH H is y hl ≡ H hl
  relink-miss H []       y hl []       = refl
  relink-miss H (i ∷ is) y hl (d ∷ ds) =
    trans (relink-miss (writeHeapMem H (cellLoc i cellLink) y) is (cellPtr i) hl ds)
          (wh-miss H (cellLoc i cellLink) y hl (λ e → d (sym (cong (ref-of {FS}) e))))

  -- a placed list's blocks
  ser-in : ∀ (θ : Id → ℕ) l {b} → b ∈ serials (map (place θ) l) → Σ Id λ k → k ∈ l × b ≡ θ k
  ser-in θ (k ∷ l) (here e)  = k , here refl , e
  ser-in θ (k ∷ l) (there m) = let (k′ , m′ , e) = ser-in θ l m in k′ , there m′ , e

  all-at : ∀ (θ : Id → ℕ) {P : ℕ → Set} l → All (λ i → P (θ i)) l → All P (serials (map (place θ) l))
  all-at θ []      []       = []
  all-at θ (k ∷ l) (p ∷ ps) = p ∷ all-at θ l ps

  -- the placed list, from its blocks
  place-ser : ∀ (θ : Id → ℕ) l → map (λ b → (0 , b)) (serials (map (place θ) l)) ≡ map (place θ) l
  place-ser θ []      = refl
  place-ser θ (k ∷ l) = cong (place θ k ∷_) (place-ser θ l)

  place-map : ∀ (θ : Id → ℕ) l → map (place θ) l ≡ map (λ b → (0 , b)) (map θ l)
  place-map θ []      = refl
  place-map θ (k ∷ l) = cong (place θ k ∷_) (place-map θ l)
