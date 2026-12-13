-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Segment (was `ListSum.Segment`, `VSumSeg`, T4b) — plan 0.159 R2b (D659 O2/O4, D669): ★ A LIST'S
-- WORDS ARE A SEGMENT. A core list value (`μ (1 + b × X)`) whose words at
-- VLower's layout are `VV rd v ws` is one word heading `VCode.Arm.Monoid.Loop.LSeg` of
-- its heads' words (`heads v`) through its cons nodes' cells (`ids v`):
-- what the arm's call (`VCode.Arm.Monoid.Function.Call.callRun`) takes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
import Data.List
open import Data.Product.Base using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Bool.Base using (false)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.Monoid.Segment
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (lay-null; cellW)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L)
import Once.LinCore.VCode.Sim.FreeKeepsWords
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Unary.All
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality using (sym)
open import Once.LinCore.CoreOpt.Recognise.Entry using (g-lit)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (nels)

-- the core's list type (D621: `lay-null`)
IL : Base → LTy
IL b = μt (Kone ⊕f (Kb b ⊗f Idf))

-- a list's cons nodes, first to last
ids : ∀ {b} → MV (IL b) → List Id
ids (mmu i (minl mone))                 = []
ids (mmu i (minr (mpair (mbase h) t)))  = i ∷ ids t

-- (D798) the core's counter type, and its successor nodes, first to last
NV : LTy
NV = μt (Kone ⊕f Idf)

nids : MV NV → List Id
nids (mmu i (minl mone)) = []
nids (mmu i (minr t))    = i ∷ nids t

module S {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf
  open L {FS} U ncty wordOf ldConst fr P using (LSeg; LSegG; Cells; serials; Freed; module Freed)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)

  -- a list's heads' words, first to last
  heads : ∀ {b} → MV (IL b) → List W
  heads (mmu i (minl mone))                = []
  heads (mmu i (minr (mpair (mbase h) t))) = wordOf h ∷ heads t

  -- ★ a list's words: one word, heading the segment of its heads through its cons cells (placed: D672)
  vv-lseg : ∀ {θ rd al b} {v : MV (IL b)} {ws} → VV (θ , rd , al) v ws
          → Σ W λ x → ws ≡ x ∷ [] × LSeg rd x (heads v) (Data.List.map (place θ) (ids v))
  vv-lseg (vmuC () _ _ _)
  vv-lseg (vnil _) = _ , refl , refl
  vv-lseg {θ} {rd} (vcons {i = i} (vpair (vbase {x = h}) pt) at _) = go (vv-lseg pt) at
    where
      go : ∀ {wt} → Σ W (λ x → wt ≡ x ∷ [] × LSeg rd x (heads _) (Data.List.map (place θ) (ids _))) → At rd (place θ i) 0 (ordW (wordOf h ∷ wt))
         → Σ W λ x → cellPtr (place θ i) ∷ [] ≡ x ∷ [] × LSeg rd x (wordOf h ∷ heads _) (place θ i ∷ Data.List.map (place θ) (ids _))
      go (x′ , refl , ls) (rl , rh , _) = cellPtr (place θ i) , refl , refl , rh , x′ , rl , ls

  -- ★ (D798) A COUNTER'S WORDS: one word, heading the segment of its operands' words through its successor
  -- cells, as a literal operand reads it (`LSegG (g-lit k)`: the links; a counter cell has no head)
  vv-nseg : ∀ {θ rd al k} {v : MV NV} {ws} → VV (θ , rd , al) v ws
          → Σ W λ x → ws ≡ x ∷ [] × LSegG (g-lit k) rd x (Data.List.map (wordOf {int}) (nels k v)) (Data.List.map (place θ) (nids v))
  vv-nseg (vmuC () _ _ _)
  vv-nseg (vnil _) = _ , refl , refl
  vv-nseg {θ} {rd} {k = k} (vcons {i = i} pt at _) = go (vv-nseg pt) at
    where
      go : ∀ {wt} → Σ W (λ x → wt ≡ x ∷ [] × LSegG (g-lit k) rd x (Data.List.map (wordOf {int}) (nels k _)) (Data.List.map (place θ) (nids _)))
         → At rd (place θ i) 0 (ordW wt)
         → Σ W λ x → cellPtr (place θ i) ∷ [] ≡ x ∷ []
             × LSegG (g-lit k) rd x (wordOf {int} (lit {int} k) ∷ Data.List.map (wordOf {int}) (nels k _)) (place θ i ∷ Data.List.map (place θ) (nids _))
      go (x′ , refl , ls) (rl , _) = cellPtr (place θ i) , refl , refl , tt , x′ , rl , ls

  -- ★ D690: a list's cons cells are live blocks of the cons width (the null nil has none)
  vv-live : ∀ {θ rd al b} {v : MV (IL b)} {ws} → VV (θ , rd , al) v ws
          → All (λ i → LiveB al (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) (IL b))))) (ids v)
  vv-live (vmuC () _ _ _)
  vv-live (vnil _) = []
  vv-live (vcons (vpair vbase pt) _ lb) = lb ∷ vv-live pt

  ----------------------------------------------------------------------
  -- ★ D691: THE CELLS THE ARM FREES (`VCode.Arm.Monoid.Loop.Cells`): live, of the cons width (`vv-live`), below the
  -- counter, distinct: the image holds each id at most once (`i-le1`) and θ is injective on what it holds
  ----------------------------------------------------------------------

  private
    no2 : 1 Data.Nat.≤ 0 → ⊥
    no2 ()

  -- each cons node's id is counted in the list
  ids-cnt : ∀ {b} (v : MV (IL b)) {i} → i ∈ ids v → 1 Data.Nat.≤ cnt v i
  ids-cnt (mmu i (minl mone)) ()
  ids-cnt (mmu j (minr (mpair (mbase h) t))) (here refl) = ≤-trans (≤-reflexive (sym (δ-same j))) (m≤m+n (δ j j) (cnt t j))
  ids-cnt (mmu j (minr (mpair (mbase h) t))) {i} (there m) = ≤-trans (ids-cnt t m) (m≤n+m (cnt t i) (δ j i))

  -- a list held at most once has distinct nodes
  ids-uniq : ∀ {b} (v : MV (IL b)) → (∀ i → cnt v i Data.Nat.≤ 1) → Unique (ids v)
  ids-uniq (mmu i (minl mone)) le = []
  ids-uniq (mmu j (minr (mpair (mbase h) t))) le =
    Data.List.Relation.Unary.All.tabulate (λ {x} m → two x m) ∷ ids-uniq t (λ i → ≤-trans (m≤n+m (cnt t i) (δ j i)) (le i))
    where
      two : ∀ x → x ∈ ids t → j ≡ x → ⊥
      two x m refl = no2 (≤-trans (ids-cnt t m) (Data.Nat.Properties.≤-pred (subst (λ z → z Data.Nat.+ cnt t j Data.Nat.≤ 1) (δ-same j) (le j))))

  -- distinct held ids, injectively placed, are distinct blocks
  map-uniq : ∀ (θ : Id → ℕ) (Lv : Id → ℕ) → (∀ i j → 1 Data.Nat.≤ Lv i → 1 Data.Nat.≤ Lv j → 1 Data.Nat.≤ θ i → θ i ≡ θ j → i ≡ j)
           → ∀ is → All (λ i → 1 Data.Nat.≤ Lv i) is → All (λ i → 1 Data.Nat.≤ θ i) is → Unique is → Unique (serials (Data.List.map (place θ) is))
  map-uniq θ Lv inj [] _ _ [] = []
  map-uniq θ Lv inj (i ∷ is) (li ∷ ls) (pi ∷ ps) (ni ∷ u) = go is ls ni ∷ map-uniq θ Lv inj is ls ps u
    where
      go : ∀ js → All (λ j → 1 Data.Nat.≤ Lv j) js → All (λ j → ¬ i ≡ j) js → All (λ y → ¬ θ i ≡ y) (serials (Data.List.map (place θ) js))
      go [] [] [] = []
      go (j ∷ js) (lj ∷ ls′) (n ∷ ns) = (λ e → n (inj i j li lj pi e)) ∷ go js ls′ ns

  -- ★★ the list's cells, as the arm's call takes them
  cells-of : ∀ {θ rd al b} {v : MV (IL b)} {ws} (Lv : Id → ℕ) → (∀ i j → 1 Data.Nat.≤ Lv i → 1 Data.Nat.≤ Lv j → 1 Data.Nat.≤ θ i → θ i ≡ θ j → i ≡ j)
           → (∀ i → cnt v i Data.Nat.≤ Lv i) → (∀ i → Lv i Data.Nat.≤ 1) → VV (θ , rd , al) v ws
           → Cells (cellW lay-null (wsz (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) (IL b)))) al (Data.List.map (place θ) (ids v))
  cells-of {θ} {al = al} {b} {v} Lv inj cv l1 vv = record
    { c-live  = lv (ids v) (vv-live vv)
    ; c-pos   = Data.Nat.s≤s Data.Nat.z≤n
    ; c-uniq  = map-uniq θ Lv inj (ids v) (Data.List.Relation.Unary.All.tabulate (λ {x} m → ≤-trans (ids-cnt v m) (cv x)))
                  (ps (ids v) (vv-live vv)) (ids-uniq v (λ i → ≤-trans (cv i) (l1 i)))
    ; c-below = bl (ids v) (vv-live vv) }
    where
      k = cellW lay-null (wsz (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) (IL b)))
      lv : ∀ is → All (λ i → LiveB al (θ i) k) is
         → All (λ x → (AllocState.block-size al x ≡ k) × (AllocState.freed al x ≡ false)) (serials (Data.List.map (place θ) is))
      lv [] [] = []
      lv (i ∷ is) ((f , sz , _) ∷ a) = (sz , f) ∷ lv is a
      bl : ∀ is → All (λ i → LiveB al (θ i) k) is → All (λ x → x Data.Nat.< AllocState.next-heap-ref al) (serials (Data.List.map (place θ) is))
      bl [] [] = []
      bl (i ∷ is) ((_ , _ , b′ , _) ∷ a) = b′ ∷ bl is a
      ps : ∀ is → All (λ i → LiveB al (θ i) k) is → All (λ i → 1 Data.Nat.≤ θ i) is
      ps [] [] = []
      ps (i ∷ is) ((_ , _ , _ , o) ∷ a) = o ∷ ps is a

  -- ★ D692: the arm's frees as a frame (`VCode.Sim.FreeKeepsWords.Frm`): the heap and the allocator kept off the cells
  freed-frm : ∀ {m₀ m is} → Freed m₀ m is
            → Frm (LocState.heapMem (Mem.loc m₀)) (LocState.heapMem (Mem.loc m)) (Mem.alloc m₀) (Mem.alloc m) (serials is)
  freed-frm FD = record
    { h-miss = Freed.f-miss FD
    ; a-size = λ x → Relation.Binary.PropositionalEquality.cong (λ a → AllocState.block-size a x) (Freed.f-al FD)
    ; a-next = Relation.Binary.PropositionalEquality.cong AllocState.next-heap-ref (Freed.f-al FD)
    ; a-free = λ x nl → Relation.Binary.PropositionalEquality.trans
                          (Relation.Binary.PropositionalEquality.cong (λ a → AllocState.freed a x) (Freed.f-al FD)) (Freed.f-M-miss FD x nl) }
