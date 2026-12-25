-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.FnRunMapB — plan 0.159, the other tree walks, map B49: ★★ THE LENT TREE MAP'S RUN AT
-- ITS NAME (`Sim.Step.TreeCall.TCall.TreeFnRunB`), `FnRunMap`'s form at fresh cells (`Arm.ListMap.FnRunMapB`'s). The
-- walked view's ids may repeat, so the copy walks the view at the answer's names (`v° = relab w (er v)`, read at
-- `θ ∘ ρ`, `ρ` the answer's ids to the view's: `RenTree.ρOf`, `ren ρ v° ≡ v`), its core the lent run at the view's
-- subtree (`MapRunFactsB.MRFB.core`); the call (`CopyFn.CF.Fn.CL.callRun`) leaves the answer at the copies' blocks, in
-- the order they are allocated (`CopyOrder.CO.Ord.φOf`), the allocator bumped a cell a node, the heap as it was off the
-- fresh blocks (`WalkSiteL.ListEnd`). The walked tree is only read.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length; upTo)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (true; false)
open import Data.Bool.ListAction using (all)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.FnRunMapB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; One; Defs; LTm; Tm; LF∙; μt; Kone; _⊕f_; shapeF; borrows; lentOn; _⊗t_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz; mpair; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vcall; _⨾_; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB fmt ans bw using (module CNB)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRunB fmt ans bw using (module MapRunB)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns)
open import Once.LinCore.VCode.Arm.TreeWrite.Relab fmt ans bw using (module RL)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (ρOf; ρ-map2; ρ-off; occ-++; occ-all; in-occ; module RN; module RT)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRunFactsB fmt ans bw using (module MRFB)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng; rng-in)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCallEnd fmt ans bw using (module CCE)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOrder fmt ans bw using (module CO)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyMeaning fmt ans bw using (module CM)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyNode fmt ans bw using (module CN)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (module MapCore)
import Once.LinCore.VCode.Arm.TreeWrite.CopyCore
import Once.LinCore.VCode.Arm.TreeWrite.CoverRead
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.CopyFn
import Once.LinCore.VCode.Arm.TreeWrite.CopyCode
import Once.LinCore.VCode.Arm.TreeWrite.MapAgreeB
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWalk.Visited
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.Words
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.Step.TreeCall
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords

private
  one≰0 : 1 ≤ 0 → ⊥
  one≰0 ()

  -- (a layer of no children where the node has more than one)
  no-kids : ∀ k → k ≡ 0 → (1 <ᵇ k) ≡ true → ⊥
  no-kids .0 refl ()

module FRMB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
            (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
            (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
            (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (module TreeWrite)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅; susp; stepsS; vstate)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; sets-miss)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vpair)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd; OldOrNew; nxt)
  open Once.LinCore.VCode.Sim.Step.TreeCall.TCall fmt ans bw {FS} ds f ldConst fr wordOf Pv using (TreeFnRunB)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (bump; bumpN; next-bumpN; freed-bumpN; size-old)
  open CCE {FS} U ncty wordOf ldConst fr Pv using (Res; module Res; bumpN-slots; bumpN-marks)

  -- (the allocator bumped: its saved frames as they were)
  bumpN-saved : ∀ w k a → AllocState.saved-frames (bumpN w k a) ≡ AllocState.saved-frames a
  bumpN-saved w zero    a = refl
  bumpN-saved w (suc k) a = bumpN-saved w k (bump w a)

  -- (the allocator bumped: grown, every old block as it was)
  grow-bump : ∀ w k al₀ al → al ≡ bumpN w k al₀ → Grow al₀ al
  grow-bump w k al₀ .(bumpN w k al₀) refl = record
    { g-next = subst (AllocState.next-heap-ref al₀ ≤_) (sym (next-bumpN w k al₀)) (Data.Nat.Properties.m≤m+n _ k)
    ; g-size = λ y lt → size-old w k al₀ y lt
    ; g-free = λ y _ → freed-bumpN w k al₀ y }

  -- ★ the answer's placement φ, from the copies' order's facts: the walk's ids at the copies' blocks, every other id
  -- where the caller has it
  module Place {G : LF} (fG : Flat G) (θ θ° φ : Id → ℕ) (v° w : MV (μt (Kone ⊕f G))) (nx k : ℕ) {hp al ws}
               (tv : VV (θ° , hp , al) v° ws)
               (CNT : ∀ i → cnt v° i ≡ cnt w i) (U1 : ∀ i → cnt w i ≤ 1)
               (ρθ : ∀ i → cnt w i ≡ 0 → θ° i ≡ θ i)
               (φoff : ∀ i → occ i (TCs.cs fG v°) ≡ 0 → φ i ≡ θ° i)
               (φin : ∀ i → 1 ≤ occ i (TCs.cs fG v°) → φ i ∈ rng nx k)
               (φinj : ∀ i i′ → 1 ≤ occ i (TCs.cs fG v°) → 1 ≤ occ i′ (TCs.cs fG v°) → φ i ≡ φ i′ → i ≡ i′) where
    open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (tids; vv-tlive)
    open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (nids; cnt-tree)
    open TCs fG using (cs)

    CS : cs v° ≡ tids v°
    CS = Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG v°

    occ-le : ∀ i → occ i (cs v°) ≤ cnt v° i
    occ-le i = subst (_≤ cnt v° i) (cong (occ i) (sym CS))
                 (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (occ i (tids v°)) (occ i (nids v°))) (Data.Nat.Properties.≤-reflexive (sym (cnt-tree v° i))))

    U1° : ∀ i → occ i (cs v°) ≤ 1
    U1° i = Data.Nat.Properties.≤-trans (occ-le i) (subst (_≤ 1) (sym (CNT i)) (U1 i))

    -- (a node's copy: its block at least one)
    pos : ∀ i → 1 ≤ occ i (cs v°) → 1 ≤ θ° i
    pos i o = proj₂ (proj₂ (proj₂ (occ-all (cs v°) (subst (All _) (sym CS) (vv-tlive tv)) i o)))

    φ0 : ∀ i → θ° i ≡ 0 → φ i ≡ 0
    φ0 i z = by (occ i (cs v°)) refl
      where
        by : ∀ m → occ i (cs v°) ≡ m → φ i ≡ 0
        by zero    o = trans (φoff i o) z
        by (suc m) o = ⊥-elim (one≰0 (subst (1 ≤_) z (pos i (subst (1 ≤_) (sym o) (s≤s z≤n)))))

    φ1 : ∀ i → 1 ≤ φ i → 1 ≤ θ° i
    φ1 i q = by (occ i (cs v°)) refl
      where
        by : ∀ m → occ i (cs v°) ≡ m → 1 ≤ θ° i
        by zero    o = subst (1 ≤_) (φoff i o) q
        by (suc m) o = pos i (subst (1 ≤_) (sym o) (s≤s z≤n))

    occ-pos : ∀ i → 1 ≤ cnt w i → 1 ≤ φ i → 1 ≤ occ i (cs v°)
    occ-pos i hi q = by (occ i (cs v°)) refl
      where
        by : ∀ m → occ i (cs v°) ≡ m → 1 ≤ occ i (cs v°)
        by zero    o = ⊥-elim (one≰0 (subst (1 ≤_) o (subst (λ l → 1 ≤ occ i l) (sym CS)
                         (in-occ (tids v°)
                           (Once.LinCore.VCode.Arm.Recursion.KidCells.KC.cnt-tids fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG tv i
                             (subst (1 ≤_) (sym (CNT i)) hi) (subst (1 ≤_) (φoff i o) q))))))
        by (suc m) o = subst (1 ≤_) (sym o) (s≤s z≤n)

    keep : ∀ i → cnt w i ≡ 0 → φ i ≡ θ i
    keep i z = trans (φoff i (Data.Nat.Properties.n≤0⇒n≡0 (subst (occ i (cs v°) ≤_) (trans (CNT i) z) (occ-le i)))) (ρθ i z)

    injW : ∀ i i′ → 1 ≤ cnt w i → 1 ≤ cnt w i′ → 1 ≤ φ i → φ i ≡ φ i′ → i ≡ i′
    injW i i′ hi hj q e′ = φinj i i′ (occ-pos i hi q) (occ-pos i′ hj (subst (1 ≤_) e′ q)) e′

    plc : ∀ i → 1 ≤ cnt w i → 1 ≤ φ i → OldOrNew θ mone nx (φ i)
    plc i hi q = inj₂ (proj₁ (rng-in nx k (φin i (occ-pos i hi q))))

  -- ★ the lent tree map's core run: the lent walk's (`CoreRunB.MapRunB.map-runB`), at the pair
  orunTB : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
         → CNB.CovNB U ncty ds′ G alg (wsz E) → NotFn (μt (Kone ⊕f G))
         → ∀ ev u n → RecOutW ds′ pa (borrows {Kone ⊕f G} {E} p) alg ev u n
  orunTB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} C nA (mpair v e) mone n =
    MapRunB.map-runB ds′ pa {p} alg nA (CNB.CovNB.fG C) (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e v n

  -- ★★ THE LENT TREE MAP'S RUN at its name
  module Lent (lok : LitOK) (oV : OpC) where

    fnRunMapB : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
                  (C : CNB.CovNB U ncty ds′ G alg (wsz E)) (nA : NotFn (μt (Kone ⊕f G))) (j : ℕ)
                  (plW : all (λ w → plainE (proj₂ w)) (TreeWrite.words (wsz E) (wCT G) (CNB.CovNB.p C) (CNB.CovNB.qs C) (CNB.CovNB.fs C)) ≡ true)
              → findFn Pv (e-fn (nameOf j))
                ≡ just (TreeWrite.copyFun (wsz E) (wCT G) (CNB.CovNB.p C) (CNB.CovNB.qs C) (CNB.CovNB.fs C) j (wsz E ∷ upTo (wsz E))
                                          (CNB.CovNB.is C , CNB.CovNB.fr C))
              → TreeFnRunB ds′ pa p alg (orunTB C nA) (nameOf j)
    fnRunMapB {ds′ = ds′} {E} {G} {pa} {p} {alg} C nA j plW fF
              frm₀ bl₀ cK st₀ e₀ m₀ as c .(wl ++ we) θ (mpair v e) n eg (vpair {wa = wl} {we} vT vE) CT U1 hm =
      End.res CALL
      where
        fG = CNB.CovNB.fG C
        xN = wsz E
        ps = xN ∷ upTo xN
        wC = wCT G
        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        nx = AllocState.next-heap-ref al₀
        stF = susp frm₀ bl₀ e₀ cK (c ∷ []) ∷ st₀
        open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (Ag; nids; cnt-tree; ag-len)
        open RT {FS} U ncty wordOf ldConst fr Pv fG using (vv-renρ; ag-sym; ag-nlen; ren-relab; relab-back)
        open RN fG using (ren; ren-id)
        open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (tids; vv-tlive)
        open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} using (treeW; kid-word)
        open TCs fG using (cs; csL; css)
        open SM fG using (sz)

        -- ★ the core's answer, of the view's shape
        w = RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e v n)
        AG0 : Ag v (er w)
        AG0 = subst (λ u → Ag v (er (RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e u n)))) (ren-id v)
                (Once.LinCore.VCode.Arm.TreeWrite.MapAgreeB.MAB.run-ag fmt ans bw {FS} U ncty wordOf ldConst fr Pv C nA e (λ i → i) v n)
        AGw : Ag w (er v)
        AGw = ag-sym v w AG0

        -- ★ the answer's names to the view's
        ρ = ρOf (tids w ++ nids w) (tids v ++ nids v)
        ole : ∀ i → occ i (tids w ++ nids w) ≤ 1
        ole i = subst (_≤ 1) (trans (cnt-tree w i) (sym (occ-++ i (tids w) (nids w)))) (U1 i)
        M2 = ρ-map2 (tids w) (nids w) (tids v) (nids v) ole (ag-len v w AG0) (ag-nlen v w AG0)

        -- ★ the copy's walk: the view at the answer's names
        v° = RL.relab fG w (er v)
        REN : ren ρ v° ≡ v
        REN = ren-relab ρ v w AGw (proj₁ M2) (proj₂ M2)
        θ° : Id → ℕ
        θ° i = θ (ρ i)
        vT° : VV (θ° , hp₀ , al₀) v° wl
        vT° = vv-renρ ρ v° (subst (λ u → VV (θ , hp₀ , al₀) u wl) (sym REN) vT)
        KW : wl ≡ treeW θ° v° ∷ []
        KW = kid-word vT°
        TV° : VV (θ° , hp₀ , al₀) v° (treeW θ° v° ∷ [])
        TV° = subst (VV (θ° , hp₀ , al₀) v°) KW vT°

        -- ★ the core at the view's subtrees, its answer at the walk the core's
        module RB = MRFB ds′ pa {p} alg nA fG (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e ρ
        open Once.LinCore.VCode.Arm.TreeWrite.CopyCore.CA fmt ans bw U ncty (Once.LinCore.VCode.Arm.TreeWrite.CoverRead.CR.ofNB fmt ans bw U ncty C) RB.core nA
          using (ansOf; LS)
        ANS : ansOf (v° , n) ≡ w
        ANS = trans (cong (λ u → RL.relab fG v° (er (RecOutW.w (MapRunB.map-runB ds′ pa {p} alg nA fG (CNB.CovNB.nilS C) (CNB.CovNB.nodeT C) e u n)))) REN)
                    (relab-back w (er v))

        -- ★ the function at its call
        module CFm = Once.LinCore.VCode.Arm.TreeWrite.CopyFn.CF fmt ans bw {FS} U ncty wordOf ldConst fr Pv C RB.core nA
        module FN = CFm.Fn lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps fF

        -- ★ the copies' order: φ
        k = sz v°
        csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv)
        csK pv nv = Once.LinCore.VCode.Arm.TreeWalk.Visited.KC.csL-kids fmt ans bw fG noAns (MapCore.cnt RB.core) e fG pv nv
        kc : ∀ pv nv → ¬ (SM.LayerSem.kidsN LS pv nv ≡ [])
        kc pv nv z = no-kids (length (kidsOf G 0)) (trans (SM.LayerSem.kids-len LS pv nv) (cong length z)) (CNB.CovNB.kids C)
        module OR = CO.Ord {FS} U ncty wordOf ldConst fr Pv (FN.SC stF) θ° hp₀ al₀ csK kc
        φ = OR.φOf θ° nx (v° , n)

        CNT : ∀ i → cnt v° i ≡ cnt w i
        CNT i = RL.cnt-relab fG w (er v) i
        open Place fG θ θ° φ v° w nx k TV° CNT U1
               (λ i z → cong θ (ρ-off (tids w ++ nids w) (tids v ++ nids v) i (trans (occ-++ i (tids w) (nids w)) (trans (sym (cnt-tree w i)) z))))
               (OR.φ-off θ° nx (v° , n)) (OR.φ-in θ° nx (v° , n)) (OR.φ-inj θ° nx (v° , n))
          using (U1°; φ0; φ1; keep; injW; plc)

        -- ★ what the copy's writes mean
        alF = bumpN wC k al₀
        MN = CN.At′.mnode {FS} U ncty wordOf ldConst fr Pv C RB.core nA lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) CFm.K.popL CFm.K.takeL CFm.K.endL plW
               (FN.SC stF) θ° hp₀ al₀ φ alF φ0 φ1
        Mn = CM.At.Mean.meaning {FS} U ncty wordOf ldConst fr Pv C RB.core nA lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) CFm.K.popL CFm.K.takeL CFm.K.endL plW
               (FN.SC stF) θ° hp₀ al₀ φ alF φ0 φ1 MN

        -- ★ the call's words: the view's tree's the parameter `xN`'s
        UP : All (λ d → ¬ xN ≡ d) (upTo xN)
        UP = Data.List.Relation.Unary.All.map (λ lt e′ → Data.Nat.Properties.<-irrefl (sym e′) lt) (Data.List.Relation.Unary.All.Properties.all-upTo xN)
        EX : sets ∅ ps (wl ++ we) xN ≡ just (treeW θ° v°)
        EX = trans (cong (λ ws → sets ∅ ps (ws ++ we) xN) KW) (trans (sets-miss (set ∅ xN (treeW θ° v°)) (upTo xN) we xN UP) (set-hit ∅ xN (treeW θ° v°)))

        IN : FN.CL.In frm₀ bl₀ cK st₀ e₀ m₀ as c θ° (v° , n)
        IN = record { aw = wl ++ we ; eg = eg ; ex = EX ; tv = TV° ; hm = hm ; c1 = proj₁ CT ; cf = proj₂ CT }

        CALL = FN.CL.callRun frm₀ bl₀ cK st₀ e₀ m₀ as c θ° (v° , n) IN φ ansOf (Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF.TV fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG LS θ° hp₀ al₀)
                 Mn TV° (OR.aoT θ° nx (v° , n) U1°) csK

        -- ★ the end, over the call's result
        module End (R : Res frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as c (treeW φ v°) wC k (λ h → VV (φ , h , alF) (ansOf (v° , n)) (treeW φ v° ∷ []))) where
          mF = Res.m′ R
          H′ = LocState.heapMem (Mem.loc mF)
          AL : Mem.alloc mF ≡ alF
          AL = Res.al R

          VVw : VV (φ , H′ , Mem.alloc mF) w (treeW φ v° ∷ [])
          VVw = subst (λ al → VV (φ , H′ , al) w (treeW φ v° ∷ [])) (sym AL) (subst (λ u → VV (φ , H′ , alF) u (treeW φ v° ∷ [])) ANS (Res.got R))

          -- the frame: the copies written, the allocator bumped a cell a node
          FM : Frm hp₀ H′ (Mem.alloc mF) (Mem.alloc mF) (rng nx k)
          FM = record { h-miss = λ hl d → Res.off R hl (Data.List.Relation.Unary.All.Properties.All¬⇒¬Any d)
                      ; a-size = λ y → refl ; a-next = refl ; a-free = λ y _ → refl }
          GR : Grow al₀ (Mem.alloc mF)
          GR = grow-bump wC k al₀ (Mem.alloc mF) AL

          LE : ListEnd m₀ mF θ mone n w (treeW φ v°)
          LE = record { θ′ = φ ; al₁ = Mem.alloc mF ; L = rng nx k ; vv = VVw
                      ; keepθ = keep ; injW = injW ; plc = plc ; gr = GR ; fm = FM
                      ; wrt = Data.List.Relation.Unary.All.tabulate (λ m → inj₂ (proj₁ (rng-in nx k m)))
                      ; hlt = Res.hlt R ; log = Res.log R
                      ; slots = trans (cong AllocState.frame-slots AL) (bumpN-slots wC k al₀)
                      ; saved = trans (cong savedOf AL) (cong₂ _,_ (bumpN-saved wC k al₀) (bumpN-marks wC k al₀))
                      ; kfree′ = λ y _ → trans (cong (λ al → AllocState.freed al y) AL) (freed-bumpN wC k al₀ y) }

          res : Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                  ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
                  × ListEnd m₀ m′ θ mone n w wR
                  × Tr N (vstate frm₀ bl₀ (vcall (nameOf j) as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
          res = Res.N R , Res.m′ R , treeW φ v° , Res.run R , LE , Res.tr R
