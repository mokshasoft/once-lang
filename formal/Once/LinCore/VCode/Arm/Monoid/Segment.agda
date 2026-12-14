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

  -- a list's ids' occurrences: what a held value's counts bound (D798: the cells' argument once, over the ids)
  occ : Id → List Id → ℕ
  occ i []       = 0
  occ i (j ∷ js) = δ j i Data.Nat.+ occ i js

  private
    no2 : 1 Data.Nat.≤ 0 → ⊥
    no2 ()

  -- an id in the list occurs
  occ-in : ∀ is {i} → i ∈ is → 1 Data.Nat.≤ occ i is
  occ-in (j ∷ js) (here refl) = ≤-trans (≤-reflexive (sym (δ-same j))) (m≤m+n (δ j j) (occ j js))
  occ-in (j ∷ js) {i} (there m) = ≤-trans (occ-in js m) (m≤n+m (occ i js) (δ j i))

  private
    occ-two : ∀ j js x → x ∈ js → (∀ i → occ i (j ∷ js) Data.Nat.≤ 1) → j ≡ x → ⊥
    occ-two j js x m le refl = no2 (≤-trans (occ-in js m) (Data.Nat.Properties.≤-pred (subst (λ z → z Data.Nat.+ occ j js Data.Nat.≤ 1) (δ-same j) (le j))))

  -- ids occurring at most once are distinct
  occ-uniq : ∀ is → (∀ i → occ i is Data.Nat.≤ 1) → Unique is
  occ-uniq []       le = []
  occ-uniq (j ∷ js) le =
    Data.List.Relation.Unary.All.tabulate (λ {x} m → occ-two j js x m le) ∷ occ-uniq js (λ i → ≤-trans (m≤n+m (occ i js) (δ j i)) (le i))

  -- each node of a list occurs as often as the list holds it, at most
  occ-ids : ∀ {b} (v : MV (IL b)) i → occ i (ids v) Data.Nat.≤ cnt v i
  occ-ids (mmu j (minl mone))                x = Data.Nat.z≤n
  occ-ids (mmu j (minr (mpair (mbase h) t))) x = Data.Nat.Properties.+-monoʳ-≤ (δ j x) (occ-ids t x)

  -- each cons node's id is counted in the list
  ids-cnt : ∀ {b} (v : MV (IL b)) {i} → i ∈ ids v → 1 Data.Nat.≤ cnt v i
  ids-cnt v {i} m = ≤-trans (occ-in (ids v) m) (occ-ids v i)

  -- distinct held ids, injectively placed, are distinct blocks
  map-uniq : ∀ (θ : Id → ℕ) (Lv : Id → ℕ) → (∀ i j → 1 Data.Nat.≤ Lv i → 1 Data.Nat.≤ Lv j → 1 Data.Nat.≤ θ i → θ i ≡ θ j → i ≡ j)
           → ∀ is → All (λ i → 1 Data.Nat.≤ Lv i) is → All (λ i → 1 Data.Nat.≤ θ i) is → Unique is → Unique (serials (Data.List.map (place θ) is))
  map-uniq θ Lv inj [] _ _ [] = []
  map-uniq θ Lv inj (i ∷ is) (li ∷ ls) (pi ∷ ps) (ni ∷ u) = go is ls ni ∷ map-uniq θ Lv inj is ls ps u
    where
      go : ∀ js → All (λ j → 1 Data.Nat.≤ Lv j) js → All (λ j → ¬ i ≡ j) js → All (λ y → ¬ θ i ≡ y) (serials (Data.List.map (place θ) js))
      go [] [] [] = []
      go (j ∷ js) (lj ∷ ls′) (n ∷ ns) = (λ e → n (inj i j li lj pi e)) ∷ go js ls′ ns

  private
    live-at : ∀ (θ : Id → ℕ) al k is → All (λ i → LiveB al (θ i) k) is
            → All (λ x → (AllocState.block-size al x ≡ k) × (AllocState.freed al x ≡ false)) (serials (Data.List.map (place θ) is))
    live-at θ al k [] [] = []
    live-at θ al k (i ∷ is) ((f , sz , _) ∷ a) = (sz , f) ∷ live-at θ al k is a

    below-at : ∀ (θ : Id → ℕ) al k is → All (λ i → LiveB al (θ i) k) is → All (λ x → x Data.Nat.< AllocState.next-heap-ref al) (serials (Data.List.map (place θ) is))
    below-at θ al k [] [] = []
    below-at θ al k (i ∷ is) ((_ , _ , b′ , _) ∷ a) = b′ ∷ below-at θ al k is a

    pos-at : ∀ (θ : Id → ℕ) al k is → All (λ i → LiveB al (θ i) k) is → All (λ i → 1 Data.Nat.≤ θ i) is
    pos-at θ al k [] [] = []
    pos-at θ al k (i ∷ is) ((_ , _ , _ , o) ∷ a) = o ∷ pos-at θ al k is a

  -- ★★ (D798) THE CELLS THE ARM FREES, of any value whose nodes are `is`: live blocks of the width `k`,
  -- held at most as often as the heap holds them (`Lv`, at most once), so distinct, and below the counter
  cells-at : ∀ {θ al} (k : ℕ) → 1 Data.Nat.≤ k → (Lv : Id → ℕ) → (∀ i j → 1 Data.Nat.≤ Lv i → 1 Data.Nat.≤ Lv j → 1 Data.Nat.≤ θ i → θ i ≡ θ j → i ≡ j)
           → ∀ is → All (λ i → LiveB al (θ i) k) is → (∀ i → occ i is Data.Nat.≤ Lv i) → (∀ i → Lv i Data.Nat.≤ 1)
           → Cells k al (Data.List.map (place θ) is)
  cells-at {θ} {al} k kp Lv inj is lv oc l1 = record
    { c-live  = live-at θ al k is lv
    ; c-pos   = kp
    ; c-uniq  = map-uniq θ Lv inj is (Data.List.Relation.Unary.All.tabulate (λ {x} m → ≤-trans (occ-in is m) (oc x)))
                  (pos-at θ al k is lv) (occ-uniq is (λ i → ≤-trans (oc i) (l1 i)))
    ; c-below = below-at θ al k is lv }

  -- ★★ the list's cells, as the arm's call takes them
  cells-of : ∀ {θ rd al b} {v : MV (IL b)} {ws} (Lv : Id → ℕ) → (∀ i j → 1 Data.Nat.≤ Lv i → 1 Data.Nat.≤ Lv j → 1 Data.Nat.≤ θ i → θ i ≡ θ j → i ≡ j)
           → (∀ i → cnt v i Data.Nat.≤ Lv i) → (∀ i → Lv i Data.Nat.≤ 1) → VV (θ , rd , al) v ws
           → Cells (cellW lay-null (wsz (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) (IL b)))) al (Data.List.map (place θ) (ids v))
  cells-of {b = b} {v} Lv inj cv l1 vv =
    cells-at (cellW lay-null (wsz (LF∙ (Kone ⊕f (Kb b ⊗f Idf)) (IL b)))) (Data.Nat.s≤s Data.Nat.z≤n) Lv inj (ids v) (vv-live vv) (λ i → ≤-trans (occ-ids v i) (cv i)) l1

  -- (D798) a counter's successor cells are live blocks of its cell width
  vv-nlive : ∀ {θ rd al} {v : MV NV} {ws} → VV (θ , rd , al) v ws
           → All (λ i → LiveB al (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f Idf) NV)))) (nids v)
  vv-nlive (vmuC () _ _ _)
  vv-nlive (vnil _) = []
  vv-nlive (vcons pt _ lb) = lb ∷ vv-nlive pt

  occ-nids : ∀ (v : MV NV) i → occ i (nids v) Data.Nat.≤ cnt v i
  occ-nids (mmu j (minl mone)) x = Data.Nat.z≤n
  occ-nids (mmu j (minr t))    x = Data.Nat.Properties.+-monoʳ-≤ (δ j x) (occ-nids t x)

  nids-cnt : ∀ (v : MV NV) {i} → i ∈ nids v → 1 Data.Nat.≤ cnt v i
  nids-cnt v {i} m = ≤-trans (occ-in (nids v) m) (occ-nids v i)

  -- ★★ (D798) the counter's cells, as the arm's call takes them
  ncells-of : ∀ {θ rd al} {v : MV NV} {ws} (Lv : Id → ℕ) → (∀ i j → 1 Data.Nat.≤ Lv i → 1 Data.Nat.≤ Lv j → 1 Data.Nat.≤ θ i → θ i ≡ θ j → i ≡ j)
            → (∀ i → cnt v i Data.Nat.≤ Lv i) → (∀ i → Lv i Data.Nat.≤ 1) → VV (θ , rd , al) v ws
            → Cells (cellW lay-null (wsz (LF∙ (Kone ⊕f Idf) NV))) al (Data.List.map (place θ) (nids v))
  ncells-of {v = v} Lv inj cv l1 vv =
    cells-at (cellW lay-null (wsz (LF∙ (Kone ⊕f Idf) NV))) (Data.Nat.s≤s Data.Nat.z≤n) Lv inj (nids v) (vv-nlive vv) (λ i → ≤-trans (occ-nids v i) (cv i)) l1

  -- ★ D692: the arm's frees as a frame (`VCode.Sim.FreeKeepsWords.Frm`): the heap and the allocator kept off the cells
  freed-frm : ∀ {m₀ m is} → Freed m₀ m is
            → Frm (LocState.heapMem (Mem.loc m₀)) (LocState.heapMem (Mem.loc m)) (Mem.alloc m₀) (Mem.alloc m) (serials is)
  freed-frm FD = record
    { h-miss = Freed.f-miss FD
    ; a-size = λ x → Relation.Binary.PropositionalEquality.cong (λ a → AllocState.block-size a x) (Freed.f-al FD)
    ; a-next = Relation.Binary.PropositionalEquality.cong AllocState.next-heap-ref (Freed.f-al FD)
    ; a-free = λ x nl → Relation.Binary.PropositionalEquality.trans
                          (Relation.Binary.PropositionalEquality.cong (λ a → AllocState.freed a x) (Freed.f-al FD)) (Freed.f-M-miss FD x nl) }
