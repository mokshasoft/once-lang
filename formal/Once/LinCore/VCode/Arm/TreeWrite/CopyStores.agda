-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyStores — plan 0.159, the other tree walks, map B41: ★ WHAT A RUN OF STORES
-- LEAVES, for the lent copy's cell (`CopyNode`). Stores to the locations of distinct fields, of an injective placing:
-- a location none of them stores to keeps its word (`WL.miss-in`), a field's its store's (`WL.wr-hit`); any function
-- that is that run of stores by its two equations is one (`CopyWord.CR.Copy.wrC`). A child's word in its parent's
-- copy: the one its position's write left (`KA.ka-at`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.All
import Data.List.Membership.Propositional.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_×_; _,_; proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)
open import Relation.Nullary using (¬_)
import Relation.Nullary
import Data.Empty
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation; _≟HL_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; module MemOps)

module Once.LinCore.VCode.Arm.TreeWrite.CopyStores (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth)
import Once.LinCore.VCode.Arm.TreeWalk.Pushes

module WL {FS : FrameSemantics} (loc : ℕ → HeapLocation) (inj : ∀ {a b} → loc a ≡ loc b → a ≡ b)
          (wr : (HeapLocation → Maybe (StoredValue FS)) → List (ℕ × StoredValue FS) → HeapLocation → Maybe (StoredValue FS))
          (wr[] : ∀ hp l → wr hp [] l ≡ hp l)
          (wr∷ : ∀ hp j w ws l → wr hp ((j , w) ∷ ws) l ≡ wr (MemOps.writeHeapMem {FS} hp (loc j) w) ws l) where
  Heap = HeapLocation → Maybe (StoredValue FS)

  wh-hit : ∀ (H : Heap) hl y → MemOps.writeHeapMem {FS} H hl y hl ≡ just y
  wh-hit H hl y = hit (hl ≟HL hl)
    where
      hit : (d : Relation.Nullary.Dec (hl ≡ hl)) → MemOps.writeHeapMem-aux {FS} d (H hl) y ≡ just y
      hit (Relation.Nullary.yes _) = refl
      hit (Relation.Nullary.no ne) = Data.Empty.⊥-elim (ne refl)

  wh-miss : ∀ (H : Heap) hl y hl′ → ¬ hl ≡ hl′ → MemOps.writeHeapMem {FS} H hl y hl′ ≡ H hl′
  wh-miss H hl y hl′ ne = miss (hl ≟HL hl′)
    where
      miss : (d : Relation.Nullary.Dec (hl ≡ hl′)) → MemOps.writeHeapMem-aux {FS} d (H hl′) y ≡ H hl′
      miss (Relation.Nullary.yes e) = Data.Empty.⊥-elim (ne e)
      miss (Relation.Nullary.no _)  = refl

  -- ★ a location none of the stores stores to: its word
  miss-in : ∀ (hp : Heap) ws l → (∀ {j w} → (j , w) ∈ ws → ¬ loc j ≡ l) → wr hp ws l ≡ hp l
  miss-in hp []             l d = wr[] hp l
  miss-in hp ((j , w) ∷ ws) l d =
    trans (wr∷ hp j w ws l)
      (trans (miss-in (MemOps.writeHeapMem {FS} hp (loc j) w) ws l (λ m → d (there m)))
             (wh-miss hp (loc j) w l (d (here refl))))

  -- ★ a field's location, of stores to distinct fields: its store's word
  wr-hit : ∀ (hp : Heap) ws {j w} → Unique (map proj₁ ws) → (j , w) ∈ ws → wr hp ws (loc j) ≡ just w
  wr-hit hp ((j , w) ∷ ws) (u Data.List.Relation.Unary.AllPairs.∷ _) (here refl) =
    trans (wr∷ hp j w ws (loc j))
      (trans (miss-in (MemOps.writeHeapMem {FS} hp (loc j) w) ws (loc j)
                (λ {j′} m q → Data.List.Relation.Unary.All.lookup u (Data.List.Membership.Propositional.Properties.∈-map⁺ proj₁ m) (sym′ (inj q))))
             (wh-hit hp (loc j) w))
    where
      sym′ : ∀ {a b : ℕ} → a ≡ b → b ≡ a
      sym′ refl = refl
  wr-hit hp ((j₀ , w₀) ∷ ws) (_ Data.List.Relation.Unary.AllPairs.∷ u) (there m) =
    trans (wr∷ hp j₀ w₀ ws _) (wr-hit (MemOps.writeHeapMem {FS} hp (loc j₀) w₀) ws u m)

module KA {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc)
  open Lowering U ncty using (cellOff)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; KidsAt; ka∷)

  -- ★ a child's word in its parent's copy: the one its position's write left
  ka-at : ∀ {h ci φ wC qs′ ks c q v n} → KidsAt h ci φ wC qs′ ks → nth qs′ c ≡ just q → nth ks c ≡ just (v , n)
        → h (cellLoc ci (cellOff wC q)) ≡ just (treeW φ v)
  ka-at {c = zero}  (ka∷ hq _) refl refl = hq
  ka-at {c = suc c} (ka∷ _ k)  nq   nk   = ka-at {c = c} k nq nk
