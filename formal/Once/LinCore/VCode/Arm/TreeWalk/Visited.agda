-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Visited — plan 0.159, the other tree walks W7: ★ WHAT THE OWNED WALK LEAVES BEHIND IT.
-- A tree's cells, in pre-order (`cs`, as `Recursion.Cells.TC.tids`), a node's its children's (`KC.csL-kids`). The
-- nodes met so far (`V`, the last met first): their links a chain from the last met to the first (`Chain`, the
-- allocator's `AllocExpandChain.Lnk`), the heap the walk began at elsewhere (`HpV`), the link register the last met
-- (`LW`); a node met is linked on (`chain-cons`, `hpV-cons`). The cells apart (`Unique` of their blocks), through the
-- walk's reorderings (`uniq-↭`, `Data.List.Relation.Binary.Permutation.Propositional`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; map; foldr)
import Data.List.Properties
import Data.List.Membership.Propositional.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭⇒↭ₛ; ↭-refl; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional
import Data.List.Relation.Binary.Permutation.Propositional.Properties
import Data.List.Relation.Binary.Permutation.Setoid.Properties
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
import Relation.Binary.PropositionalEquality.Properties
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue)
open import Once.Memory.HeapAddress using (HeapLocation; heap-loc; mkHeapRef)

module Once.LinCore.VCode.Arm.TreeWalk.Visited (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Bt; Kone; _⊕f_; LTy)
open import Once.LinCore.Core.FlatTypes using (int)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mpair)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (module NVG)
import Once.CCC.Codegen.AllocExpandChain

-- ★ a tree's cells, in pre-order
module TCs {G : LF} (fG : Flat G) where
  T : LTy
  T = μt (Kone ⊕f G)

  cs : MV T → List Id
  csL : ∀ {H} → Flat H → MV (LF∙ H T) → List Id
  cs (mmu i (minl _)) = []
  cs (mmu i (minr pv)) = i ∷ csL fG pv
  csL f-id v = cs v
  csL f-one _ = []
  csL f-b _ = []
  csL (f-pair fa fb) (mpair u w) = csL fa u ++ csL fb w

  css : List (MV T × ℕ) → List Id
  css = foldr (λ vn k → cs (proj₁ vn) ++ k) []

  css-++ : ∀ as bs → css (as ++ bs) ≡ css as ++ css bs
  css-++ []       bs = refl
  css-++ (a ∷ as) bs = trans (cong (cs (proj₁ a) ++_) (css-++ as bs)) (sym (Data.List.Properties.++-assoc (cs (proj₁ a)) (css as) (css bs)))

  -- (the children permuted: their cells permuted)
  css-↭ : ∀ {as bs} → as ↭ bs → css as ↭ css bs
  css-↭ Data.List.Relation.Binary.Permutation.Propositional.refl = ↭-refl
  css-↭ (Data.List.Relation.Binary.Permutation.Propositional.prep a p) = Data.List.Relation.Binary.Permutation.Propositional.Properties.++⁺ˡ (cs (proj₁ a)) (css-↭ p)
  css-↭ (Data.List.Relation.Binary.Permutation.Propositional.swap {as} {bs} a b p) =
    ↭-trans (Data.List.Relation.Binary.Permutation.Propositional.Properties.++⁺ˡ (cs (proj₁ a)) (Data.List.Relation.Binary.Permutation.Propositional.Properties.++⁺ˡ (cs (proj₁ b)) (css-↭ p)))
            (↭-trans (↭-reflexive (sym (Data.List.Properties.++-assoc (cs (proj₁ a)) (cs (proj₁ b)) (css bs))))
                     (↭-trans (Data.List.Relation.Binary.Permutation.Propositional.Properties.++⁺ʳ (css bs) (Data.List.Relation.Binary.Permutation.Propositional.Properties.++-comm (cs (proj₁ a)) (cs (proj₁ b))))
                              (↭-reflexive (Data.List.Properties.++-assoc (cs (proj₁ b)) (cs (proj₁ a)) (css bs)))))
  css-↭ (Data.List.Relation.Binary.Permutation.Propositional.trans p q) = ↭-trans (css-↭ p) (css-↭ q)

-- ★ a node's cells: its children's (`NodeVal.NVG.kidsN`, at any answers and counters)
module KC {G : LF} {E : LTy} (fG : Flat G) (ansF : MV E → MV (μt (Kone ⊕f G)) → ℕ → MV (Bt int))
          (cntF : MV E → MV (μt (Kone ⊕f G)) → ℕ → ℕ) (e : MV E) where
  open TCs fG using (T; cs; csL; css; css-++)
  open NVG fG ansF cntF e using (mapN; kidsN)

  csL-kids : ∀ {H} (fH : Flat H) (u : MV (LF∙ H T)) k → csL fH u ≡ css (kidsN fH u k)
  csL-kids f-id v k = sym (Data.List.Properties.++-identityʳ (cs v))
  csL-kids f-one u k = refl
  csL-kids f-b u k = refl
  csL-kids (f-pair fa fb) (mpair u w) k =
    trans (cong₂ _++_ (csL-kids fa u k) (csL-kids fb w (mapN fa u k))) (sym (css-++ (kidsN fa u k) (kidsN fb w (mapN fa u k))))

-- ★ the cells apart, through reorderings
uniq-↭ : ∀ {xs ys : List ℕ} → Unique xs → xs ↭ ys → Unique ys
uniq-↭ u p = Data.List.Relation.Binary.Permutation.Setoid.Properties.Unique-resp-↭ (Relation.Binary.PropositionalEquality.Properties.setoid ℕ) (↭⇒↭ₛ p) u

uniq-l : ∀ {X : Set} (xs ys : List X) → Unique (xs ++ ys) → Unique xs
uniq-l []       ys u = Data.List.Relation.Unary.AllPairs.[]
uniq-l (x ∷ xs) ys (a Data.List.Relation.Unary.AllPairs.∷ u) =
  Data.List.Relation.Unary.All.Properties.++⁻ˡ xs a Data.List.Relation.Unary.AllPairs.∷ uniq-l xs ys u

-- the head apart from the rest
uniq-hd : ∀ {X : Set} {x : X} {xs} → Unique (x ∷ xs) → All (λ y → ¬ x ≡ y) xs
uniq-hd (a Data.List.Relation.Unary.AllPairs.∷ _) = a

-- the two parts apart, the second unique
sep : ∀ {X : Set} (xs : List X) {ys : List X} {a b} → Unique (xs ++ ys) → a ∈ xs → b ∈ ys → ¬ a ≡ b
sep (y ∷ xs) (px Data.List.Relation.Unary.AllPairs.∷ u) (here refl) bm =
  Data.List.Relation.Unary.All.lookup px (Data.List.Membership.Propositional.Properties.∈-++⁺ʳ xs bm)
sep (y ∷ xs) (px Data.List.Relation.Unary.AllPairs.∷ u) (there am) bm = sep xs u am bm

uniqR : ∀ {X : Set} (xs : List X) {ys} → Unique (xs ++ ys) → Unique ys
uniqR []        u = u
uniqR (y ∷ xs) (_ Data.List.Relation.Unary.AllPairs.∷ u) = uniqR xs u

module VS {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk; lnk-frame)

  -- the first met: the chain's end
  lastV : Id → List Id → Id
  lastV i []       = i
  lastV i (j ∷ js) = lastV j js

  lastV-++ : ∀ i (ws vs : List Id) → lastV i (ws ++ (vs ++ [])) ≡ lastV i (ws ++ vs)
  lastV-++ i ws vs = cong (lastV i) (cong (ws ++_) (Data.List.Properties.++-identityʳ vs))

  -- ★ the met nodes' links: each to the one met before it
  Chain : (Id → ℕ) → (HeapLocation → Maybe W) → List Id → Set
  Chain θ h []      = ⊤
  Chain θ h (i ∷ V) = Lnk h (θ i) (map θ V) (θ (lastV i V))

  -- the heap the walk began at, off the met nodes' links
  HpV : (Id → ℕ) → (HeapLocation → Maybe W) → List Id → (HeapLocation → Maybe W) → Set
  HpV θ hp₀ V h = ∀ hl → All (λ b → ¬ hl ≡ heap-loc (mkHeapRef b) 0) (map θ V) → h hl ≡ hp₀ hl

  -- the link register: the last met (before the first, a word)
  LW : (Id → ℕ) → List Id → Maybe W → Set
  LW θ []      mw = Σ W λ w → mw ≡ just w
  LW θ (i ∷ V) mw = mw ≡ just (cellPtr (0 , θ i))

  lw-of : ∀ θ V {mw} → LW θ V mw → Σ W λ w → mw ≡ just w
  lw-of θ []      l = l
  lw-of θ (i ∷ V) l = cellPtr (0 , θ i) , l

  -- what the new node's link holds: the last met
  LinkTo : (Id → ℕ) → (HeapLocation → Maybe W) → Id → List Id → Set
  LinkTo θ h i []      = ⊤
  LinkTo θ h i (j ∷ V) = h (heap-loc (mkHeapRef (θ i)) 0) ≡ just (cellPtr (0 , θ j))

  -- ★ a node met, linked on
  chain-cons : ∀ θ (h h′ : HeapLocation → Maybe W) i V → Chain θ h V
             → (∀ b → b ∈ map θ V → h′ (heap-loc (mkHeapRef b) 0) ≡ h (heap-loc (mkHeapRef b) 0))
             → LinkTo θ h′ i V → Chain θ h′ (i ∷ V)
  chain-cons θ h h′ i []      c ag lt = refl
  chain-cons θ h h′ i (j ∷ V) c ag lt = lt , lnk-frame h h′ (θ j) (map θ V) (θ (lastV j V)) ag c

  -- …the heap the walk began at, off its link too
  hpV-cons : ∀ θ hp₀ (h h′ : HeapLocation → Maybe W) i V → HpV θ hp₀ V h
           → (∀ hl → ¬ heap-loc (mkHeapRef (θ i)) 0 ≡ hl → h′ hl ≡ h hl) → HpV θ hp₀ (i ∷ V) h′
  hpV-cons θ hp₀ h h′ i V hv o hl (n Data.List.Relation.Unary.All.∷ ns) = trans (o hl (λ q → n (sym q))) (hv hl ns)

  -- the first met, last: the chain's end
  lastV-end : ∀ w ws i → lastV w (ws ++ i ∷ []) ≡ i
  lastV-end w []       i = refl
  lastV-end w (v ∷ ws) i = lastV-end v ws i

  -- ★ the chain the walk leaves, from the last met (the link register's) to the first (`i`)
  ends : ∀ θ {h : HeapLocation → Maybe W} {mw} ws i → LW θ (ws ++ i ∷ []) mw → Chain θ h (ws ++ i ∷ [])
       → Σ Id λ b → Σ (List Id) λ is → (b ∷ is ≡ ws ++ i ∷ []) × (mw ≡ just (cellPtr (0 , θ b))) × Lnk h (θ b) (map θ is) (θ i)
  ends θ []       i lw ch = i , [] , refl , lw , refl
  ends θ {h} (w ∷ ws) i lw ch = w , ws ++ i ∷ [] , refl , lw , subst (Lnk h (θ w) (map θ (ws ++ i ∷ []))) (cong θ (lastV-end w ws i)) ch
