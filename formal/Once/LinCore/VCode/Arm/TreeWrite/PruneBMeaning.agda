-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning — plan 0.159, the other tree walks, lent prune L6: ★ WHAT THE LENT
-- PRUNE'S COPY MEANS (`CopySetup.CSU.Loop.CMeaning`, `CopyMeaning.CM` at the prune). At any core (`M`, its value at a
-- node the cover's node form `nodeC`; the lent prune's the lent run, `MapRunFactsB.MRFB.core`), a kept node's core
-- value the map's node form (`nmK`: `PruneCore.PCR.nmK` at the test's kept side); the answer at the walked names a cut node's leftmost nil
-- (`CopyCore.CA` at `PruneNil.NL.cutP`). At subtrees related and with their cells apart (`Good`): a nil's answer its
-- nil, a cut node's the nil at its leftmost nil, placed at 0 (`PruneNil.NL.At.nil-z`); a kept node's the cell
-- `CopyNode` proves, two children of one tree one answer word (`CopySetup.CSU.Loop.ansW-ident`); a node's answer's
-- cells its kept nodes (`kinA`: the core's answer at a child the child's, `CopyCore.CA.CoreAt.kidAt`), its nils placed
-- at 0 (`PruneNil.NL.At.nids-z`), so no cell of the answer.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s)
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; not; _xor_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Data.List.Relation.Unary.Any using (here; there)
import Data.List.Membership.Propositional.Properties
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
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneBMeaning (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mpair)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; uniq-l; uniqR)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; NodeMt; module CA)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyMeaning fmt ans bw using (module CM)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyNode fmt ans bw using (module CN)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneNil fmt ans bw using (module NL; kids-hasK)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.PruneBCode
import Once.LinCore.VCode.Arm.TreeWrite.PruneCore
open import Once.LinCore.VCode.Arm.TreeWrite.PruneSplit fmt ans bw using (side; cutOf)
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr

private
  xn-f : ∀ a b → not (a xor b) ≡ false → ¬ a ≡ b
  xn-f false false () _
  xn-f false true  _ ()
  xn-f true  false _ ()
  xn-f true  true  () _

  utl : ∀ {X : Set} {x : X} {xs} → Unique (x ∷ xs) → Unique xs
  utl (_ Data.List.Relation.Unary.AllPairs.∷ u) = u

  one≰0 : 1 ≤ 0 → Data.Empty.⊥
  one≰0 ()

module PBM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ))
           {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} (x : ℕ)
           (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x false)
           (nA : NotFn (μt (Kone ⊕f G))) {E′} {e : MV E′}
           (M : MapCore (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP) e
                        (CR.CovR.c (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP)))
           (nodeC : ∀ i pv nv → Mt (σT (layInT (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP) 0 (MapCore.yOf M pv nv)))
                                   (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.c CP) (μt (Kone ⊕f G))
                                   (MapCore.run M (mmu i (minr pv)) nv)) where
  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (fG; inr; kE)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC using (C; keep; module PMm)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneCore.PN fmt ans bw {FS} U ncty wordOf ldConst fr P CP using (nids-sub; occ-split)
  open CR.CovR C using (p; qs; fs)
  open Lowering U ncty using (module TreeWrite)
  open TreeWrite x (wCT G) p qs fs using (words)
  open NL fG using (cutP; nilId)
  open NL.At fG {FS} U ncty wordOf ldConst fr P (kids-hasK fG 0 (sym kE)) using (nids-z; nil-z)
  open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (src)
  open TCs fG using (cs; csL; css)
  open SlotsOf {G} using (sk; slots)
  open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC; place)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
  open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids)
  open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (nids)

  T = μt (Kone ⊕f G)

  -- ★ a kept node's core value: the map's node form, the test's kept side
  nmK : ∀ i pv nv → keep i pv nv ≡ true → NodeMt M i pv nv
  nmK = PMm.nmK

  module CAp = PMm.CAp
  open CAp using (ansOf; LS)

  -- (a layer's cell names: a child slot's)
  csL-slot : ∀ {H} (fH : Flat H) (z : MV (LF∙ H T)) {j} → j ∈ csL fH z → Σ ℕ λ k → Σ (MV T) λ r → (nth (slots fH z) k ≡ just (sk r)) × (j ∈ cs r)
  csL-slot f-id z m = 0 , z , refl , m
  csL-slot (f-pair fa fb) (mpair a b) {j} m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ (csL fa a) m)
    where
      by : j ∈ csL fa a ⊎ j ∈ csL fb b → Σ ℕ λ k → Σ (MV T) λ r → (nth (slots fa a ++ slots fb b) k ≡ just (sk r)) × (j ∈ cs r)
      by (inj₁ ma) = let (k , r , q , jm) = csL-slot fa a ma in k , r , nth-++ˡ (slots fa a) (slots fb b) q , jm
      by (inj₂ mb) = let (k , r , q , jm) = csL-slot fb b mb in length (slots fa a) + k , r , trans (nth-++ʳ (slots fa a) (slots fb b) k) q , jm

  -- (a list's cells apart: each tree's)
  uniq-css : ∀ K → Unique (css K) → All (λ kv → Unique (cs (proj₁ kv))) K
  uniq-css []      u = []
  uniq-css (k ∷ K) u = uniq-l (cs (proj₁ k)) (css K) u ∷ uniq-css K (uniqR (cs (proj₁ k)) u)

  -- ★ at the prune's blocks
  module At (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
            (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
            (j₀ : ℕ) (ps : List ℕ)
            (plWB : all (λ w → Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P (proj₂ w)) words ≡ true)
            (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
            (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
    module AG = CM.At {FS} U ncty wordOf ldConst fr P C M nA cutP lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.A fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j₀ ps) plWB (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.SC fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j₀ ps st) θ hp₀ al₀ using (module LP; module Mean; module OkAt)
    open AG.LP using (module NodeAt)
    open CSU.Loop {FS} U ncty wordOf ldConst fr P (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.SC fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j₀ ps st) θ hp₀ al₀ using (KIn; kin-here; kin-kid; CMeaning; ansW-ident; szs-mem)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)

    -- ★ a subtree related, its cells apart
    Good : MV T × ℕ → Set
    Good vn = TV θ hp₀ al₀ vn × Unique (cs (proj₁ vn))

    module Mean (φ : Id → ℕ) (alF : AllocState {FS}) (φ0 : ∀ j → θ j ≡ 0 → φ j ≡ 0) (φ1 : ∀ j → 1 ≤ φ j → 1 ≤ θ j) where
      open AG.Mean φ alF φ0 φ1 nmK using (MNodeC; module MNodeC)

      -- ★ the answer's cells: the kept nodes'
      kinA : ∀ f vn → SM.sz fG (proj₁ vn) ≤ f → ∀ {j} → j ∈ cs (ansOf vn) → KIn j vn
      kinA f       (mmu i (minl _) , nv)  le      ()
      kinA zero    (mmu i (minr pv) , nv) ()      m
      kinA (suc f) (mmu i (minr pv) , nv) (s≤s le) {j} m = by (keep i pv nv) refl
        where
          by : ∀ b → keep i pv nv ≡ b → KIn j (mmu i (minr pv) , nv)
          by false k = noCut (cutOf (PMm.SPL i pv nv) (xn-f (side (PMm.SPL i pv nv)) inr k))
            where
              none : j ∈ [] → KIn j (mmu i (minr pv) , nv)
              none ()
              noCut : (Σ Id λ j′ → MapCore.run M (mmu i (minr pv)) nv ≡ mmu j′ (minl mone)) → KIn j (mmu i (minr pv) , nv)
              noCut (j′ , we) = none (subst (λ w → j ∈ cs (CAp.RPm.relabP (mmu i (minr pv)) (er w))) we m)
          by true k = at (subst (λ w → j ∈ cs (CAp.RPm.relabP (mmu i (minr pv)) (er w))) (CoreAt.wEq) m)
            where
              module CoreAt = CAp.CoreAt i pv nv (nmK i pv nv k) using (kidAt; pv′; wEq; module KidAt)
              bound : ∀ {kv} → kv ∈ SM.LayerSem.kidsN LS pv nv → SM.sz fG (proj₁ kv) ≤ f
              bound km = Data.Nat.Properties.≤-trans (szs-mem (SM.LayerSem.kidsN LS pv nv) km) (subst (_≤ f) (SM.LayerSem.sz-kids LS pv nv) le)
              at : j ∈ i ∷ csL fG CoreAt.pv′ → KIn j (mmu i (minr pv) , nv)
              at (here refl) = kin-here k
              at (there m′)  =
                let (k₁ , r , q , jm) = csL-slot fG CoreAt.pv′ m′
                    K = CoreAt.kidAt k₁ r q
                in kin-kid k (CoreAt.KidAt.km K)
                     (kinA f (CoreAt.KidAt.v K , CoreAt.KidAt.n′ K) (bound (CoreAt.KidAt.km K)) (subst (λ z → j ∈ cs z) (CoreAt.KidAt.rE K) jm))

      -- ★ a cut node's answer: the nil at its leftmost nil, placed at 0
      cutAns : ∀ i pv nv h → keep i pv nv ≡ false → TV θ hp₀ al₀ (mmu i (minr pv) , nv)
             → VV (φ , h , alF) (ansOf (mmu i (minr pv) , nv)) (treeW φ (mmu i (minl mone)) ∷ [])
      cutAns i pv nv h k tv = by (cutOf (PMm.SPL i pv nv) (xn-f (side (PMm.SPL i pv nv)) inr k))
        where
          by : (Σ Id λ j′ → MapCore.run M (mmu i (minr pv)) nv ≡ mmu j′ (minl mone))
             → VV (φ , h , alF) (ansOf (mmu i (minr pv) , nv)) (treeW φ (mmu i (minl mone)) ∷ [])
          by (j′ , we) = subst (λ w → VV (φ , h , alF) (CAp.RPm.relabP (mmu i (minr pv)) (er w)) (treeW φ (mmu i (minl mone)) ∷ []))
                               (sym we) (vnil (φ0 _ (nil-z (mmu i (minr pv)) tv)))

      -- ★ the answer's cells: copies, none a nil
      cells : ∀ vn → Good vn → ∀ j → 1 ≤ cnt (ansOf vn) j → 1 ≤ φ j → KIn j vn
      cells (v , n) (tv , _) j c1 t1 = by (occ-split (ansOf (v , n)) j c1)
        where
          by : j ∈ tids (ansOf (v , n)) ⊎ j ∈ nids (ansOf (v , n)) → KIn j (v , n)
          by (inj₁ jt) = kinA (SM.sz fG v) (v , n) Data.Nat.Properties.≤-refl
                           (subst (j ∈_) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG (ansOf (v , n)))) jt)
          by (inj₂ jn) = Data.Empty.⊥-elim (one≰0 (subst (1 ≤_) (φ0 j (nids-z v tv (nids-sub v _ jn))) t1))

      -- ★★ what the prune's copy means
      meaning : (csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.LayerSem.kidsN LS pv nv)) → MNodeC → CMeaning φ ansOf Good alF
      meaning csK mnode = record
        { mc-ok    = λ {i} {pv} vvp at nv c kk → AG.OkAt.cwok vvp at nv c (nmK i pv nv kk) words (λ m → m)
        ; mc-nil   = λ { j nv h (vnil q , _) → vnil (φ0 j q) }
        ; mc-cut   = λ i pv nv h k gd → cutAns i pv nv h k (proj₁ gd)
        ; mc-node  = λ {i} {pv} vvp at nv h H₀ kk gd he KW as live →
                       MNodeC.node-vv mnode vvp at nv h H₀ kk (proj₁ gd) he KW as
                         (λ m m′ eq → ansW-ident φ m m′ (subst Unique (csK pv nv) (utl (proj₂ gd))) eq) live
        ; mc-kids  = λ { i pv nv kk (vcons vvp at lb , u) →
                           Data.List.Relation.Unary.All.zip
                             ( proj₂ (NodeAt.ND.kids-at vvp at nv (place θ i) p qs (CR.CovR.kE C) (SM.LayerSem.kids-len LS pv nv))
                             , uniq-css (SM.LayerSem.kidsN LS pv nv) (subst Unique (csK pv nv) (utl u)) )
                       ; i pv nv kk (vmuC () _ _ _ , u) }
        ; mc-cells = cells
        }

      -- ★★ ... its kept nodes' cells the lent copy's (`CopyNode.CN.At′`), at the prune's own blocks
      meaningN : (csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.LayerSem.kidsN LS pv nv)) → CMeaning φ ansOf Good alF
      meaningN csK = meaning csK (CN.At′.mnode {FS} U ncty wordOf ldConst fr P C M nA cutP lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.A fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j₀ ps) plWB
                                    (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.SC fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j₀ ps st) θ hp₀ al₀ φ alF φ0 φ1 nmK)
