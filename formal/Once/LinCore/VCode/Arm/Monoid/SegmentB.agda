-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.SegmentB — plan 0.159 T3b S6a (D768): ★ A LIST OF `Unit + Unit`'S
-- WORDS ARE A SEGMENT OF TAGS. `Arm.Monoid.Segment` for `μ (1 + (1 + 1) × X)` (`BLIST`): the list's
-- word heads `Arm.Monoid.Loop.LSeg` of its heads' tag words (`map tagW (tags v)`) through its cons
-- nodes' cells (`idsB v`), live, of the cons width, distinct: what the drain arm's call
-- (`Arm.Monoid.DrainCall.DC.Call.callRun`) takes. And a tag's value is its one word (`vv-tag`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_; map)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Data.Bool.Base using (Bool; true; false)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.Monoid.SegmentB
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (lay-null; cellW)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (BLIST; BOOL)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (tags; tagMV)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (module S)
open import Once.LinCore.VCode.Arm.Monoid.Drain fmt ans bw using (module D)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.All
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m)
open import Data.Empty using (⊥)

-- the list's type
BL : LTy
BL = μt BLIST

-- a list's cons nodes, first to last
idsB : MV BL → List Id
idsB (mmu i (minl mone))      = []
idsB (mmu i (minr (mpair h t))) = i ∷ idsB t

-- a cons node
consB : Id → MV BOOL → MV BL → MV BL
consB j h t = mmu j (minr (mpair h t))

-- the cons cell's width
wB : ℕ
wB = cellW lay-null (wsz (LF∙ BLIST BL))

module SB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf
  open L {FS} U ncty wordOf ldConst fr P using (LSeg; Cells; serials)
  open S {FS} U ncty wordOf ldConst fr P using (map-uniq)
  open D {FS} U ncty wordOf ldConst fr P using (tagW)

  -- ★ a tag's value is its one word
  vv-tag : ∀ {R} t → VV R (tagMV t) (tagW t ∷ [])
  vv-tag false = vinl {pad = []} vone refl
  vv-tag true  = vinr {pad = []} vone refl

  -- ★ a list's words: one word, heading the segment of its tags through its cons cells
  vv-lseg : ∀ {θ rd al} {v : MV BL} {ws} → VV (θ , rd , al) v ws
          → Σ W λ x → ws ≡ x ∷ [] × LSeg rd x (map tagW (tags v)) (map (place θ) (idsB v))
  vv-lseg (vmuC () _ _ _)
  vv-lseg (vnil _) = _ , refl , refl
  vv-lseg {θ} {rd} (vcons {i = i} (vpair (vinl {pad = []} vone refl) pt) at _) = go (vv-lseg pt) at
    where
      go : ∀ {wt} → Σ W (λ x → wt ≡ x ∷ [] × LSeg rd x (map tagW (tags _)) (map (place θ) (idsB _))) → At rd (place θ i) 0 (ordW (tagW false ∷ wt))
         → Σ W λ x → cellPtr (place θ i) ∷ [] ≡ x ∷ [] × LSeg rd x (tagW false ∷ map tagW (tags _)) (place θ i ∷ map (place θ) (idsB _))
      go (x′ , refl , ls) (rl , rh , _) = cellPtr (place θ i) , refl , refl , rh , x′ , rl , ls
  vv-lseg {θ} {rd} (vcons {i = i} (vpair (vinr {pad = []} vone refl) pt) at _) = go (vv-lseg pt) at
    where
      go : ∀ {wt} → Σ W (λ x → wt ≡ x ∷ [] × LSeg rd x (map tagW (tags _)) (map (place θ) (idsB _))) → At rd (place θ i) 0 (ordW (tagW true ∷ wt))
         → Σ W λ x → cellPtr (place θ i) ∷ [] ≡ x ∷ [] × LSeg rd x (tagW true ∷ map tagW (tags _)) (place θ i ∷ map (place θ) (idsB _))
      go (x′ , refl , ls) (rl , rh , _) = cellPtr (place θ i) , refl , refl , rh , x′ , rl , ls

  -- a list's cons cells are live blocks of the cons width
  vv-live : ∀ {θ rd al} {v : MV BL} {ws} → VV (θ , rd , al) v ws → All (λ i → LiveB al (θ i) wB) (idsB v)
  vv-live (vmuC () _ _ _)
  vv-live (vnil _) = []
  vv-live (vcons (vpair _ pt) _ lb) = lb ∷ vv-live pt

  private
    no2 : 1 Data.Nat.≤ 0 → ⊥
    no2 ()

  -- each cons node's id is counted in the list
  ids-cnt : ∀ (v : MV BL) {i} → i ∈ idsB v → 1 Data.Nat.≤ cnt v i
  ids-cnt (mmu i (minl mone)) ()
  ids-cnt (mmu j (minr (mpair (minl mone) t))) (here refl) = ≤-trans (≤-reflexive (sym (δ-same j))) (m≤m+n (δ j j) (cnt t j))
  ids-cnt (mmu j (minr (mpair (minr mone) t))) (here refl) = ≤-trans (≤-reflexive (sym (δ-same j))) (m≤m+n (δ j j) (cnt t j))
  ids-cnt (mmu j (minr (mpair (minl mone) t))) {i} (there m) = ≤-trans (ids-cnt t m) (m≤n+m (cnt t i) (δ j i))
  ids-cnt (mmu j (minr (mpair (minr mone) t))) {i} (there m) = ≤-trans (ids-cnt t m) (m≤n+m (cnt t i) (δ j i))

  -- the tail's counts are at most the list's
  cnt-tail : ∀ j (h : MV BOOL) (t : MV BL) i → cnt t i Data.Nat.≤ cnt (consB j h t) i
  cnt-tail j (minl mone) t i = m≤n+m (cnt t i) (δ j i)
  cnt-tail j (minr mone) t i = m≤n+m (cnt t i) (δ j i)

  -- the node's own count, in the list's
  cnt-here : ∀ j (h : MV BOOL) (t : MV BL) → Data.Nat.suc (cnt t j) ≡ cnt (consB j h t) j
  cnt-here j (minl mone) t = Relation.Binary.PropositionalEquality.cong (Data.Nat._+ cnt t j) (sym (δ-same j))
  cnt-here j (minr mone) t = Relation.Binary.PropositionalEquality.cong (Data.Nat._+ cnt t j) (sym (δ-same j))

  -- a list held at most once has distinct nodes
  ids-uniq : ∀ (v : MV BL) → (∀ i → cnt v i Data.Nat.≤ 1) → Unique (idsB v)
  ids-uniq (mmu i (minl mone)) le = []
  ids-uniq (mmu j (minr (mpair h t))) le =
    Data.List.Relation.Unary.All.tabulate (λ {x} m → two x m) ∷ ids-uniq t (λ i → ≤-trans (cnt-tail j h t i) (le i))
    where
      two : ∀ x → x ∈ idsB t → j ≡ x → ⊥
      two x m refl = no2 (≤-trans (ids-cnt t m) (Data.Nat.Properties.≤-pred (subst (Data.Nat._≤ 1) (sym (cnt-here j h t)) (le j))))

  -- ★★ the list's cells, as the arm's call takes them
  cells-of : ∀ {θ rd al} {v : MV BL} {ws} (Lv : Id → ℕ) → (∀ i j → 1 Data.Nat.≤ Lv i → 1 Data.Nat.≤ Lv j → 1 Data.Nat.≤ θ i → θ i ≡ θ j → i ≡ j)
           → (∀ i → cnt v i Data.Nat.≤ Lv i) → (∀ i → Lv i Data.Nat.≤ 1) → VV (θ , rd , al) v ws
           → Cells wB al (map (place θ) (idsB v))
  cells-of {θ} {al = al} {v} Lv inj cv l1 vv = record
    { c-live  = lv (idsB v) (vv-live vv)
    ; c-pos   = Data.Nat.s≤s Data.Nat.z≤n
    ; c-uniq  = map-uniq θ Lv inj (idsB v) (Data.List.Relation.Unary.All.tabulate (λ {x} m → ≤-trans (ids-cnt v m) (cv x)))
                  (ps (idsB v) (vv-live vv)) (ids-uniq v (λ i → ≤-trans (cv i) (l1 i)))
    ; c-below = bl (idsB v) (vv-live vv) }
    where
      lv : ∀ is → All (λ i → LiveB al (θ i) wB) is
         → All (λ x → (AllocState.block-size al x ≡ wB) × (AllocState.freed al x ≡ false)) (serials (map (place θ) is))
      lv [] [] = []
      lv (i ∷ is) ((f , sz , _) ∷ a) = (sz , f) ∷ lv is a
      bl : ∀ is → All (λ i → LiveB al (θ i) wB) is → All (λ x → x Data.Nat.< AllocState.next-heap-ref al) (serials (map (place θ) is))
      bl [] [] = []
      bl (i ∷ is) ((_ , _ , b′ , _) ∷ a) = b′ ∷ bl is a
      ps : ∀ is → All (λ i → LiveB al (θ i) wB) is → All (λ i → 1 Data.Nat.≤ θ i) is
      ps [] [] = []
      ps (i ∷ is) ((_ , _ , _ , o) ∷ a) = o ∷ ps is a
