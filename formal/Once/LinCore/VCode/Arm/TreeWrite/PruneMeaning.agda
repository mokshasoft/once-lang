-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning — plan 0.159, the other tree walks, prune B P3d: ★★ WHAT THE OWNED
-- PRUNE'S NODE MEANS (`PruneMean.PM.Mean.PMeaning`), from the core's run. At a node the core's value is its form's
-- (`CoverPrune.CovP.cE`: the test, the kept node on the `inr` side, a nil on the other), so it is one side's
-- (`PruneSplit.split`): kept, the map's node at the kept form (`MapMeaning.MM`'s `KMt`: its writes the core's values,
-- `OkAt.wok`; its written cell the answer's node, `MapNode.Cell′`); cut, a nil. The side the test's tag
-- (`m-tst`, the core's symbols the machine's: `MM.tr-atS`). The answer at the walked names (`MM.ansOfC` at
-- `PruneNil.cutP`): a cut node a nil at the leftmost nil under it, placed at 0 (`nil-z`); its names the walked tree's
-- (`RelabP.RP.Ids.Sub`, the cut's nil one of the tree's: `nil-in`). Its word: the node's own where kept, null where cut.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _xor_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Membership.Propositional.Properties
import Data.List.Relation.Binary.Permutation.Propositional
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.SourcePath using (SrcPath)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; δd; _≟ᵢ_)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er; δ; δ-same)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; sv-inl; sv-inr; sv-unit; sv-in)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (module MapRun)
import Once.LinCore.VCode.Arm.Recursion.CoreRun
import Once.LinCore.VCode.Arm.TreeWalk.CoverSum
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (AtTag; tag-inl; tag-inr; Split; Kept; Cut; split)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (layerSem)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.TreeWrite.MapMeaning
import Once.LinCore.VCode.Arm.TreeWrite.MapNode
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.PruneNil
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Arm.TreeWrite.Shape
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.Walk.Assign
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Data.Empty

private
  -- the side's word: kept where the side is the kept one
  xnor-t : ∀ b → not (b xor b) ≡ true
  xnor-t false = refl
  xnor-t true  = refl

  xnor-f : ∀ a b → ¬ a ≡ b → not (a xor b) ≡ false
  xnor-f false false n = Data.Empty.⊥-elim (n refl)
  xnor-f false true  _ = refl
  xnor-f true  false _ = refl
  xnor-f true  true  n = Data.Empty.⊥-elim (n refl)

  not-≢ : ∀ b → ¬ not b ≡ b
  not-≢ false ()
  not-≢ true  ()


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


module PMI {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ))
           {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ) {owned : Bool}
           (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x owned)
           (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (fG; kids; nilS; nodeT; t; inr; y; o; cE; oN; tOwn; kE)
  C = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC)
  open Lowering U ncty using (module TreeWrite; module TreeNames)
  open TreeWrite x (Once.LinCore.VCode.Arm.TreeWalk.CoverSum.wCT fmt ans bw G) (CR.CovR.p C) (CR.CovR.qs C) (CR.CovR.fs C) using (changed)
  open Once.LinCore.VCode.Arm.TreeWrite.MapMeaning.MM fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e
    using (T; wC; σAt; KMt; tr-atS; mapCode; ansOfC; bnd-ch; kidB; module At)
  open Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts.MRF fmt ans bw ds′ pa alg nA fG kids nilS nodeT e using (cntM)
  open MapRun ds′ pa alg nA fG kids nilS nodeT e using (map-run; map-node-mt)
  open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (src; mvs; permK)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL fmt ans bw fG using (nilId; cutP)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneNil.NL.At fmt ans bw fG {FS} U ncty wordOf ldConst fr P
    (Once.LinCore.VCode.Arm.TreeWrite.PruneNil.kids-hasK fmt ans bw fG 0 (sym kE)) using (nil-z; nil-in)
  open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (nids; cnt-tree)
  open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.P fmt ans bw {FS} U ncty wordOf ldConst fr P fG src using (tidsL-layF; nidsL-layF)
  open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids)
  open Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)

  LS = layerSem fG cntM e

  -- ★ the core's value at a node: one side's
  SPL : ∀ i pv nv → Split (σAt pv nv) {G} inr t (sv-in (sv-inr y)) (RecOutW.w (map-run (mmu i (minr pv)) nv))
  SPL i pv nv = split inr oN (subst (λ c → Mt (σAt pv nv) c T (RecOutW.w (map-run (mmu i (minr pv)) nv))) cE (map-node-mt i pv nv))

  side : ∀ {σ w} → Split σ {G} inr t (sv-in (sv-inr y)) w → Bool
  side (Kept _ _) = inr
  side (Cut _ _)  = not inr

  keptOf : ∀ {σ w} (s : Split σ {G} inr t (sv-in (sv-inr y)) w) → side s ≡ inr → Mt σ (sv-in (sv-inr y)) T w
  keptOf (Kept _ m) _ = m
  keptOf (Cut _ _)  q = Data.Empty.⊥-elim (not-≢ inr q)

  cutOf : ∀ {σ w} (s : Split σ {G} inr t (sv-in (sv-inr y)) w) → ¬ side s ≡ inr → Σ Id λ j → w ≡ mmu j (minl mone)
  cutOf (Kept _ _) n = Data.Empty.⊥-elim (n refl)
  cutOf (Cut _ q)  _ = _ , q

  -- the test's tag at the machine's symbols
  tr-tag : ∀ pv nv {b} → AtTag (σAt pv nv) t b → AtTag (Once.LinCore.VCode.Arm.Recursion.CoreRun.σS fmt ans bw (SM.LayerSem.syms LS pv nv)) t b
  tr-tag pv nv (tag-inl m) = tag-inl (Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-own fmt ans bw {σAt pv nv} {Once.LinCore.VCode.Arm.Recursion.CoreRun.σS fmt ans bw (SM.LayerSem.syms LS pv nv)} tOwn (λ {k} {A} {d} o q → tr-atS pv nv {k} {A} {d} o q) m)
  tr-tag pv nv (tag-inr m) = tag-inr (Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-own fmt ans bw {σAt pv nv} {Once.LinCore.VCode.Arm.Recursion.CoreRun.σS fmt ans bw (SM.LayerSem.syms LS pv nv)} tOwn (λ {k} {A} {d} o q → tr-atS pv nv {k} {A} {d} o q) m)

  tagOf : ∀ pv nv {w} (s : Split (σAt pv nv) {G} inr t (sv-in (sv-inr y)) w) → AtTag (Once.LinCore.VCode.Arm.Recursion.CoreRun.σS fmt ans bw (SM.LayerSem.syms LS pv nv)) t (side s)
  tagOf pv nv (Kept a _) = tr-tag pv nv a
  tagOf pv nv (Cut a _)  = tr-tag pv nv a

  -- ★ the answer at the walked names: a cut node a nil at its leftmost nil
  ansOf : MV T × ℕ → MV T
  ansOf = ansOfC cutP

  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)

  -- ★ the answer's word: kept, the node's own; cut, null (at the walked tree's names only)
  pickAt : (Id → ℕ) → MV T → Bool → W
  pickAt θ v b = Data.Bool.Base.if not (b xor inr) then treeW θ v else Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.null fmt ans bw {FS} U ncty wordOf ldConst fr P

  ansWAt : (Id → ℕ) → MV T × ℕ → W
  ansWAt θ (mmu i (minl a) , n) = treeW θ (mmu i (minl a))
  ansWAt θ (mmu i (minr pv) , n) = pickAt θ (mmu i (minr pv)) (side (SPL i pv n))

  module Loop (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
              (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
              (popL waitL : ℕ) (nodeC : VCode ℕ) (wcode : List (VIns ℕ)) (c₀ c″ : ℕ)
              (goE : TreeWrite.goW x wC (CR.CovR.p C) (CR.CovR.qs C) (CR.CovR.fs C) changed c₀ ≡ just (wcode , c″))
              (flc : TreeNames.flds x + proj₂ (layIn G 0) ≤ c₀)
              (plW : all (λ w → Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P (proj₂ w)) changed ≡ true)
              {frm : ℕ} {bl : List (VBlock ℕ)} {st}
              (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    Cd = mapCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    module AA = At lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc plW {frm} {bl} {st} θ hp₀ al₀

    -- ★ the answer's word: the node's own where kept, null where cut
    ansW : MV T × ℕ → W
    ansW = ansWAt θ

    -- the names: the answer's among the walked tree's
    module IT = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.Ids fmt ans bw fG src cutP tids (λ i xs → i ∷ xs) (λ i p → cong (i ∷_) (tidsL-layF fG p))
                  (λ i q → Data.List.Relation.Binary.Permutation.Propositional.prep i q) mvs permK
    module IN = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.Ids fmt ans bw fG src cutP nids (λ i xs → xs) (λ i p → nidsL-layF fG p) (λ i q → q) mvs permK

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

    -- ★★ what the prune's node means
    meaning : Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning fmt ans bw {FS} U ncty wordOf ldConst fr P Cd frm bl st θ hp₀ al₀ t inr θ
                ansOf ansW (TV θ hp₀ al₀)
    meaning = record
      { m-sd    = λ i pv nv _ → side (SPL i pv nv)
      ; m-tst   = λ i pv nv _ → tagOf pv nv (SPL i pv nv)
      ; m-ok    = λ {i} {pv} vvp at nv _ sk → AA.OkAt.wok vvp at nv (keptOf (SPL i pv nv) sk) changed (λ m → m)
      ; m-bnd   = bnd-ch
      ; m-kB    = kidB
      ; w-nil   = λ j nv → refl
      ; w-kept  = λ i pv nv _ sk → cong (λ b → Data.Bool.Base.if b then treeW θ (mmu i (minr pv)) else _) (trans (cong (λ b → not (b xor inr)) sk) (xnor-t inr))
      ; w-cut   = λ i pv nv _ sc → cong (λ b → Data.Bool.Base.if b then treeW θ (mmu i (minr pv)) else _) (xnor-f (side (SPL i pv nv)) inr sc)
      ; m-nil   = λ { j nv h a (vnil q) → vnil q }
      ; m-cut   = λ i pv nv gd sc h a →
                    let (j , we) = cutOf (SPL i pv nv) sc
                    in subst (λ w → VV (θ , h , a) (Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cutP (mmu i (minr pv)) (er w))
                                       (Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.null fmt ans bw {FS} U ncty wordOf ldConst fr P ∷ []))
                             (sym we) (vnil (nil-z (mmu i (minr pv)) gd))
      ; m-node  = λ {i} {pv} vvp at nv gd sk h a lb hEw kidSlot kidsV →
                    Once.LinCore.VCode.Arm.TreeWrite.MapNode.MN.AtN.NodeW.Cell′.res fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e
                      lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc plW {frm} {bl} {st} θ hp₀ al₀
                      vvp at nv h (keptOf (SPL i pv nv) sk) cutP a lb ansW hEw kidSlot kidsV
      ; m-kids  = λ i pv nv gd → AA.kidsTV i pv nv gd
      ; m-cells = λ { (v , n′) tv j c1 t1 →
                      Data.List.Membership.Propositional.Properties.∈-map⁺ θ
                        (subst (j ∈_) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v))
                          (Once.LinCore.VCode.Arm.Recursion.KidCells.KC.cnt-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG tv j
                            (cnt-sub v _ j c1) t1)) }
      }
