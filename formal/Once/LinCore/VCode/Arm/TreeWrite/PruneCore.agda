-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneCore — plan 0.159, the other tree walks, lent prune L6: ★ A PRUNE AT ITS
-- CORE. A prune's cover (`CoverPrune.CP.CovP`, owned or lent) and a core run (`CopyCore.MapCore` at the kept form, its
-- value at a node of the cover's node form `nodeC`) give the core's value at a node one side's (`SPL`:
-- `PruneSplit.split`), the node kept where its side is the kept one (`keep`), then of the kept form (`nmK`), the test's
-- tag at the machine's symbols (`tagOf`, `CopyCore.CA.tr-at`). The owned prune's core is the owned run
-- (`PruneMeaning.PMI`), the lent prune's the lent run (`MapRunFactsB.MRFB`). The answer at the walked names' ids
-- against the walked tree's (`RelabP.RP.Ids` at `PruneNil.cutP`: `tids-sub`, `nids-sub`, `cnt-sub`, `occ-split`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _xor_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Relation.Binary.Permutation.Propositional
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneCore (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; δd; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-inr; sv-in)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; NodeMt; module CA)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (AtTag; tag-inl; tag-inr; Split; Kept; Cut; split; side; keptOf)
import Once.LinCore.VCode.Arm.Recursion.CoreRun
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.Shape
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.PruneNil
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.Walk.Assign

private
  xn-t : ∀ a b → not (a xor b) ≡ true → a ≡ b
  xn-t false false _ = refl
  xn-t false true  ()
  xn-t true  false ()
  xn-t true  true  _ = refl

  -- (a name counted in a list is in it, and back)
  occ-in′ : ∀ is {i} → i ∈ is → 1 ≤ Once.LinCore.VCode.Arm.Walk.Assign.occ fmt ans bw i is
  occ-in′ (j ∷ js) (here refl) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym (δ-same j))) (Data.Nat.Properties.m≤m+n (δ j j) _)
  occ-in′ (j ∷ js) {i} (there m) = Data.Nat.Properties.≤-trans (occ-in′ js m) (Data.Nat.Properties.m≤n+m _ (δ j i))

  occ-∈′ : ∀ is {i} → 1 ≤ Once.LinCore.VCode.Arm.Walk.Assign.occ fmt ans bw i is → i ∈ is
  occ-∈′ [] ()
  occ-∈′ (j ∷ js) {i} c = h (j ≟ᵢ i) c
    where
      h : (d : Relation.Nullary.Dec (j ≡ i)) → 1 ≤ δd d + Once.LinCore.VCode.Arm.Walk.Assign.occ fmt ans bw i js → i ∈ j ∷ js
      h (Relation.Nullary.yes e) _ = here (sym e)
      h (Relation.Nullary.no _)  c′ = there (occ-∈′ js c′)

-- ★ the answer's ids against the walked tree's, at a prune's cover (its cut a nil at the leftmost nil)
module PN {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x : ℕ} {owned : Bool}
          (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x owned) where
  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (fG; kE)
  C = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP
  T : LTy
  T = μt (Kone ⊕f G)
  open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (src; mvs; permK)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL fmt ans bw fG using (cutP)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL.At fmt ans bw fG {FS} U ncty wordOf ldConst fr P
    (Once.LinCore.VCode.Arm.TreeWrite.PruneNil.kids-hasK fmt ans bw fG 0 (sym kE)) using (nil-in)
  open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (nids; cnt-tree)
  open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.P fmt ans bw {FS} U ncty wordOf ldConst fr P fG src using (tidsL-layF; nidsL-layF)
  open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids)
  open Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)

  -- the names: the answer's among the walked tree's
  module IT = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.Ids fmt ans bw fG src cutP tids (λ i xs → i ∷ xs) (λ i p → cong (i ∷_) (tidsL-layF fG p))
                (λ i q → Data.List.Relation.Binary.Permutation.Propositional.prep i q) mvs permK using (module Sub)
  module IN = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.Ids fmt ans bw fG src cutP nids (λ i xs → xs) (λ i p → nidsL-layF fG p) (λ i q → q) mvs permK using (module Sub)

  t-mono : ∀ (i : Id) {xs ys : List Id} → (∀ {j} → j ∈ xs → j ∈ ys) → ∀ {j} → j ∈ i ∷ xs → j ∈ i ∷ ys
  t-mono i f (here q)  = here q
  t-mono i f (there m) = there (f m)

  tids-sub : ∀ v d {j} → j ∈ tids (Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cutP v d) → j ∈ tids v
  tids-sub = IT.Sub.F-relabP⊆ t-mono (λ i p ())

  nids-sub : ∀ v d {j} → j ∈ nids (Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cutP v d) → j ∈ nids v
  nids-sub = IN.Sub.F-relabP⊆ (λ i f m → f m) (λ { i p (here refl) → nil-in (mmu i (minr p)) })

  -- (a counted name: a node's or a nil's)
  occ-split : ∀ (w : MV T) j → 1 ≤ cnt w j → j ∈ tids w ⊎ j ∈ nids w
  occ-split w j c = by (occ j (tids w)) refl
    where
      by : ∀ k → occ j (tids w) ≡ k → j ∈ tids w ⊎ j ∈ nids w
      by Data.Nat.zero q = inj₂ (occ-∈′ (nids w)
                                   (subst (1 ≤_) (trans (cnt-tree w j) (cong (_+ occ j (nids w)) q)) c))
      by (Data.Nat.suc k) q = inj₁ (occ-∈′ (tids w) (subst (1 ≤_) (sym q) (Data.Nat.s≤s Data.Nat.z≤n)))

  cnt-sub : ∀ v d j → 1 ≤ cnt (Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cutP v d) j → 1 ≤ cnt v j
  cnt-sub v d j c = by (occ-split _ j c)
    where
      by : _ → 1 ≤ cnt v j
      by (inj₁ m) = subst (1 ≤_) (sym (cnt-tree v j))
                      (Data.Nat.Properties.≤-trans (occ-in′ (tids v) (tids-sub v d m)) (Data.Nat.Properties.m≤m+n _ _))
      by (inj₂ m) = subst (1 ≤_) (sym (cnt-tree v j))
                      (Data.Nat.Properties.≤-trans (occ-in′ (nids v) (nids-sub v d m)) (Data.Nat.Properties.m≤n+m _ _))

-- ★★ a prune at a core: the core's value at a node one side's, kept on the kept side
module PCR (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x : ℕ} {owned : Bool}
           (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x owned)
           {E′} {e : MV E′}
           (M : MapCore (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP) e
                        (CR.CovR.c (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP)))
           (nA : NotFn (μt (Kone ⊕f G)))
           (nodeC : ∀ i pv nv → Mt (σT (layInT (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP) 0 (MapCore.yOf M pv nv)))
                                   (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.c CP) (μt (Kone ⊕f G))
                                   (MapCore.run M (mmu i (minr pv)) nv)) where
  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (fG; t; inr; y; o; cE; oN; tOwn)
  C = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP
  T : LTy
  T = μt (Kone ⊕f G)
  module CAp = CA U ncty C M nA (Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL.cutP fmt ans bw fG)
  open CAp using (LS; tr-at)

  σAt : MV (LF∙ G T) → ℕ → _
  σAt pv nv = σT (layInT fG 0 (MapCore.yOf M pv nv))

  -- ★ the core's value at a node: one side's
  SPL : ∀ i pv nv → Split (σAt pv nv) {G} inr t (sv-in (sv-inr y)) (MapCore.run M (mmu i (minr pv)) nv)
  SPL i pv nv = split inr oN (subst (λ c → Mt (σAt pv nv) c T (MapCore.run M (mmu i (minr pv)) nv)) cE (nodeC i pv nv))

  -- ★ a node kept: its side the kept one, then of the kept form
  keep : Id → MV (LF∙ G T) → ℕ → Bool
  keep i pv nv = not (side (SPL i pv nv) xor inr)

  nmK : ∀ i pv nv → keep i pv nv ≡ true → NodeMt M i pv nv
  nmK i pv nv k = keptOf (SPL i pv nv) (xn-t (side (SPL i pv nv)) inr k)

  -- the test's tag at the machine's symbols
  tr-tag : ∀ pv nv {b} → AtTag (σAt pv nv) t b → AtTag (Once.LinCore.VCode.Arm.Recursion.CoreRun.σS fmt ans bw (SM.LayerSem.syms LS pv nv)) t b
  tr-tag pv nv (tag-inl m) = tag-inl (Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-own fmt ans bw tOwn (λ {k} {A} {d} q r → tr-at pv nv {k} {A} {d} q r) m)
  tr-tag pv nv (tag-inr m) = tag-inr (Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-own fmt ans bw tOwn (λ {k} {A} {d} q r → tr-at pv nv {k} {A} {d} q r) m)

  tagOf : ∀ pv nv {w} (s : Split (σAt pv nv) {G} inr t (sv-in (sv-inr y)) w) → AtTag (Once.LinCore.VCode.Arm.Recursion.CoreRun.σS fmt ans bw (SM.LayerSem.syms LS pv nv)) t (side s)
  tagOf pv nv (Kept a _) = tr-tag pv nv a
  tagOf pv nv (Cut a _)  = tr-tag pv nv a
