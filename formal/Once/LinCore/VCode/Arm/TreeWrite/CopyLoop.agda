-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyLoop — plan 0.159, the other tree walks, map B37: ★★ THE LENT COPY'S LOOP, by
-- fuel, as the owned map's (`LoopMap.LR`): a tree's run, from the branch on it with its hole in `h` (`run-tree`): a nil
-- tree's word into the hole (`tree-nil`); a node's fresh cell into the hole, then its block and its children's runs
-- (`tree-node`, `CopyBody.CB.Run.At′.node-body`). The pending trees' runs, from the pop (`run-list`): a hole popped, the
-- tree it holds taken, its run, the rest's (`CopyItem.CI.Run.Lp′.LB.res`). Each run writes its holes and its fresh blocks only
-- (`CopyOut.CO.Run.At.Out.off`), so the holes still to fill keep their trees and the answers made keep theirs.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
import Data.Unit.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.Unique.Propositional
import Data.List.Membership.Propositional.Properties
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.TreeWrite.CopyLoop (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF∙)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng; rng-in)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOut fmt ans bw using (module CO)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyBody fmt ans bw using (module CB)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyItem fmt ans bw using (module CI)
import Once.LinCore.VCode.Machine.AddrCell
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWrite.PushFacts
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.Monoid.Loop

module CL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open VRelW {FS} U wordOf using (VV; place; LiveB; vcons; vmuC)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
  open Once.LinCore.VCode.Machine.AddrCell.AC fmt ans bw {FS} U ncty wordOf ldConst fr P using (addrPtr)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (wh-hit; wh-miss)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P using (bumpN; bumpN-+; next-bumpN; size-old)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; module Loop)
  open Lowering U ncty using (module TreeNames)

  module Run {C : CCode} {frm : ℕ} {bl : List (VBlock ℕ)} {st : List Susp} (S : CSetup C frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS}) where
    open CCode C
    open CSetup S
    open Loop S θ hp₀ al₀
    open CO.Run {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀
    open BK using (headC; popT; Hole; module Hole; head-run; module HOut; fill-run; module FOut)
    open TK using (take-run; module TOut)
    open SM fG using (sz; szL; szs)
    open SlotsOf {G} using (T)
    open TCs fG using (csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (steps-∘)
    open Once.LinCore.VCode.Arm.TreeWrite.PushFacts.PF fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (Nd)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; hpOf; Pend; stkH)
    open TreeNames x using (acc; d)
    open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
    open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept)

    open CI.Run {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀ using (tr-∘; st-∘; x≢acc; below; ao-φ; module Lp′)

    -- ★ a node's relation read once, in a small context (the split of `VV` costs with the context)
    record NodeV (i : Id) (pv : MV (LF∙ G T)) : Set where
      field
        wp  : List W
        vvp : VV (θ , hp₀ , al₀) pv wp
        at  : At hp₀ (place θ i) 0 (ordW wp)
        ilt : θ i < AllocState.next-heap-ref al₀

    tv-node : ∀ {i pv} → VV (θ , hp₀ , al₀) (mmu i (minr pv)) (cellPtr (place θ i) ∷ []) → NodeV i pv
    tv-node (vcons vvp at lb) = record { wp = _ ; vvp = vvp ; at = at ; ilt = proj₁ (proj₂ (proj₂ lb)) }
    tv-node (vmuC () _ _ _)

    module Lp {B : LTy} (φ : Id → ℕ) (ansOf : MV T × ℕ → MV B) (Good : MV T × ℕ → Set) (alF : AllocState {FS})
              (Mn : CMeaning φ ansOf Good alF) (csK : ∀ pv nv → csL fG pv ≡ css (SM.LayerSem.kidsN LS pv nv))
              (M : ℕ → Bool) (N₀ NF : ℕ)
              (oldIn : AllocState.next-heap-ref al₀ ≤ N₀) (frz : ∀ b → N₀ ≤ b → M b ≡ false)
              (aF : ∀ b → N₀ ≤ b → b < NF → LiveB alF b wC) (vr : At.VRun φ ansOf Good alF Mn csK M N₀ NF) where
      open CMeaning Mn
      open Range φ
      open At φ ansOf Good alF Mn csK M N₀ NF
      open CB.Run {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀ using (module At′)
      open At′ φ ansOf Good alF Mn csK M N₀ NF oldIn frz aF using (node-body)

      open Lp′ φ ansOf Good alF Mn csK M N₀ NF using (not-old; list-nil; LIn; module LB)

      -- (a run on from a block after a prefix keeping the heap; an answer's reading weakened)
      out-pre : ∀ {cd cd′ e e′ m m′ a rs Hs k Q} n → stepsS P n (vstate frm bl cd e m st) ≡ vstate frm bl cd′ e′ m′ st
              → Tr n (vstate frm bl cd e m st) → Kept m m′ → Out cd′ e′ m′ a rs Hs k Q → Out cd e m a rs Hs k Q
      out-pre {cd} {cd′} {e} {e′} {m} {m′} n R T kp O = record
        { N = n + Out.N O ; e′ = Out.e′ O ; m′ = Out.m′ O
        ; run = st-∘ n (Out.N O) (vstate frm bl cd e m st) (vstate frm bl cd′ e′ m′ st) _ R (Out.run O)
        ; off = λ hl nh nr → trans (Out.off O hl nh nr) (Kept.k-heap kp hl) ; got = Out.got O ; stk = Out.stk O
        ; log = trans (Out.log O) (Kept.k-log kp)
        ; tr = tr-∘ n (Out.N O) (vstate frm bl cd e m st) (vstate frm bl cd′ e′ m′ st) R T (Out.tr O) }

      out-q : ∀ {cd e m a rs Hs k} {Q Q′ : Heap → Set} → (∀ {h} → Q h → Q′ h) → Out cd e m a rs Hs k Q → Out cd e m a rs Hs k Q′
      out-q f O = record { N = Out.N O ; e′ = Out.e′ O ; m′ = Out.m′ O ; run = Out.run O ; off = Out.off O ; got = f (Out.got O)
                         ; stk = Out.stk O ; log = Out.log O ; tr = Out.tr O }

      -- (a cut node allocates nothing)
      cut-0 : ∀ {N i pv nv K} → AOT φ N (mmu i (minr pv) , nv) K → keep i pv nv ≡ false → K ≡ 0
      cut-0 (ao-cut _)            _  = refl
      cut-0 (ao-node k _ _ _ _)   kc = Data.Empty.⊥-elim (f≢t (trans (sym kc) k))
        where
          f≢t : false ≡ true → Data.Empty.⊥
          f≢t ()

      -- ★ a nil tree: its word into the hole
      tree-nil : ∀ j nv → Good (mmu j (minl mone) , nv) → ∀ (a : AllocState {FS}) (e₀ : Env) m rs i k → Hole a M i k
               → e₀ d ≡ just (addrPtr i k) → e₀ x ≡ just (treeW θ (mmu j (minl mone))) → Stk a M rs m
               → Out popC e₀ m a rs (cellLoc i k ∷ []) 0
                     (λ h → (h (cellLoc i k) ≡ just (treeW φ (mmu j (minl mone)))) × AnsV h (mmu j (minl mone) , nv))
      tree-nil j nv gd a e₀ m rs i k H eh ex St = record
        { N = 1 ; e′ = e₀ ; m′ = FOut.m′ F ; run = FOut.run F
        ; off = λ hl nh _ → trans (FOut.heap F hl) (wh-miss (hpOf m) (cellLoc i k) (treeW θ (mmu j (minl mone))) hl (λ e → nh (here (sym e))))
        ; got = trans (FOut.heap F (cellLoc i k)) (wh-hit (hpOf m) (cellLoc i k) (treeW θ (mmu j (minl mone)))) , mc-nil j nv (hpOf (FOut.m′ F)) gd
        ; stk = FOut.stk F ; log = FOut.log F
        ; tr = tr-step {0} {vstate frm bl popC e₀ m st} (λ _ → Data.Unit.Base.tt) tr-0 }
        where
          F = fill-run e₀ m St i k eh ex H

      -- ★ a cut node: the null into the hole, its answer a nil
      tree-cut : ∀ i pv nv → keep i pv nv ≡ false → Good (mmu i (minr pv) , nv) → ∀ (a : AllocState {FS}) (e₀ : Env) m rs j k → Hole a M j k
               → e₀ d ≡ just (addrPtr j k) → e₀ x ≡ just (treeW θ (mmu i (minl mone))) → Stk a M rs m
               → Out popC e₀ m a rs (cellLoc j k ∷ []) 0
                     (λ h → (h (cellLoc j k) ≡ just (ansW φ (mmu i (minr pv) , nv))) × AnsV h (mmu i (minr pv) , nv))
      tree-cut i pv nv kc gd a e₀ m rs j k H eh ex St = record
        { N = 1 ; e′ = e₀ ; m′ = FOut.m′ F ; run = FOut.run F
        ; off = λ hl nh _ → trans (FOut.heap F hl) (wh-miss (hpOf m) (cellLoc j k) (treeW θ (mmu i (minl mone))) hl (λ e → nh (here (sym e))))
        ; got = trans (FOut.heap F (cellLoc j k)) (trans (wh-hit (hpOf m) (cellLoc j k) (treeW θ (mmu i (minl mone)))) (cong just (sym (ansW-cut φ kc))))
              , subst (λ w → VV (φ , hpOf (FOut.m′ F) , alF) (ansOf (mmu i (minr pv) , nv)) (w ∷ [])) (sym (ansW-cut φ kc)) (mc-cut i pv nv (hpOf (FOut.m′ F)) kc gd)
        ; stk = FOut.stk F ; log = FOut.log F
        ; tr = tr-step {0} {vstate frm bl popC e₀ m st} (λ _ → Data.Unit.Base.tt) tr-0 }
        where
          F = fill-run e₀ m St j k eh ex H

      -- ★ a kept node: its fresh cell into the hole, then its block and its children's runs
      tree-kept : ∀ f i (pv : MV (LF∙ G T)) nv {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : At hp₀ (place θ i) 0 (ordW wp))
                → θ i < AllocState.next-heap-ref al₀ → szL fG pv ≤ f → Good (mmu i (minr pv) , nv) → keep i pv nv ≡ true → ∀ (a : AllocState {FS}) K
                → AOT φ (AllocState.next-heap-ref a) (mmu i (minr pv) , nv) K → N₀ ≤ AllocState.next-heap-ref a
                → AllocState.next-heap-ref a + K ≤ NF
                → ∀ (e₀ : Env) m rs j k → Hole a M j k → N₀ ≤ serial j → e₀ d ≡ just (addrPtr j k) → e₀ x ≡ just (cellPtr (place θ i))
                → HaveAt vvp at nv e₀ → Agr m → Stk a M rs m → RT f → (∀ L → RL f L)
                → Out headC e₀ m a rs (cellLoc j k ∷ []) K
                      (λ h → (h (cellLoc j k) ≡ just (cellPtr (place φ i))) × AnsV h (mmu i (minr pv) , nv))
      tree-kept f i pv nv vvp at ilt le gd kk a K A n0 nf e₀ m rs j k H lo eh ex fa ag St rt rl = mk 3 (HOut.run HO) (HOut.tr HO)
        where
          φi : φ i ≡ AllocState.next-heap-ref a
          φi = ao-φ A kk
          c′ : W
          c′ = cellPtr (0 , AllocState.next-heap-ref a)
          HO = head-run b2 e₀ m St j k eh H
          accl : acc < TreeNames.flds x
          accl = Data.Nat.Properties.+-monoˡ-< x {4} {6} (Data.Nat.Properties.<-trans (Data.Nat.Properties.n<1+n 4) (Data.Nat.Properties.n<1+n 5))
          -- (the head writes the copy's name only: the fields in registers kept)
          fa′ : HaveAt vvp at nv (HOut.e′ HO)
          fa′ km = trans (HOut.keep HO _ (λ q → Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.<-≤-trans accl (Data.Nat.Properties.m≤m+n _ _)))) (fa km)
          AG : Agr (HOut.m′ HO)
          AG hl lt = trans (HOut.heap HO hl) (trans (wh-miss (hpOf m) (cellLoc j k) c′ hl (λ e → not-old j k lt lo (sym e))) (ag hl lt))
          NB : Out nodeB (HOut.e′ HO) (HOut.m′ HO) a rs [] K (λ h → AnsV h (mmu i (minr pv) , nv))
          NB = node-body f i pv nv vvp at ilt le gd kk a K A n0 nf (HOut.e′ HO) (HOut.m′ HO) rs
                 (trans (HOut.keep HO x x≢acc) ex) (trans (HOut.mE HO) (cong (λ n → just (cellPtr (0 , n))) (sym φi))) fa′ AG (HOut.stk HO) rt rl
          HOLE : hpOf (Out.m′ NB) (cellLoc j k) ≡ just (cellPtr (place φ i))
          HOLE = trans (Out.off NB (cellLoc j k) (λ ()) (below (Hole.old H)))
                   (trans (HOut.heap HO (cellLoc j k)) (trans (wh-hit (hpOf m) (cellLoc j k) c′) (cong (λ n → just (cellPtr (0 , n))) (sym φi))))
          OFF : ∀ hl → ¬ hl ∈ (cellLoc j k ∷ []) → ¬ ref-of {FS} hl ∈ rng (AllocState.next-heap-ref a) K
              → hpOf (Out.m′ NB) hl ≡ hpOf m hl
          OFF hl nh nr = trans (Out.off NB hl (λ ()) nr) (trans (HOut.heap HO hl) (wh-miss (hpOf m) (cellLoc j k) c′ hl (λ e → nh (here (sym e)))))
          GOT : AnsV (hpOf (Out.m′ NB)) (mmu i (minr pv) , nv)
          GOT = Out.got NB
          STK : Stk (bumpN wC K a) M rs (Out.m′ NB)
          STK = Out.stk NB
          LOG : LocState.ev-log (Mem.loc (Out.m′ NB)) ≡ LocState.ev-log (Mem.loc m)
          LOG = trans (Out.log NB) (HOut.log HO)
          σ₀ σ₁ σ₂ : VState
          σ₀ = vstate frm bl headC e₀ m st
          σ₁ = vstate frm bl nodeB (HOut.e′ HO) (HOut.m′ HO) st
          σ₂ = vstate frm bl popT (Out.e′ NB) (Out.m′ NB) st
          -- (the head's count a variable here: the runs' copies of the machine met at it, not at its literal)
          mk : ∀ n → stepsS P n σ₀ ≡ σ₁ → Tr n σ₀
             → Out headC e₀ m a rs (cellLoc j k ∷ []) K
                   (λ h → (h (cellLoc j k) ≡ just (cellPtr (place φ i))) × AnsV h (mmu i (minr pv) , nv))
          mk n R T = record
            { N = n + Out.N NB ; e′ = Out.e′ NB ; m′ = Out.m′ NB ; run = st-∘ n (Out.N NB) σ₀ σ₁ σ₂ R (Out.run NB)
            ; off = OFF ; got = HOLE , GOT ; stk = STK ; log = LOG ; tr = tr-∘ n (Out.N NB) σ₀ σ₁ R T (Out.tr NB) }

      -- ★ a node: its visit, then on as it is kept or cut
      module Node (f : ℕ) (i : Id) (pv : MV (LF∙ G T)) (nv : ℕ) (tv : TV θ hp₀ al₀ (mmu i (minr pv) , nv)) (le : szL fG pv ≤ f)
                  (gd : Good (mmu i (minr pv) , nv)) (a : AllocState {FS}) (K : ℕ) (A : AOT φ (AllocState.next-heap-ref a) (mmu i (minr pv) , nv) K)
                  (n0 : N₀ ≤ AllocState.next-heap-ref a) (nf : AllocState.next-heap-ref a + K ≤ NF) (e₀ : Env) (m : Mem) (rs : List W) (j : Id) (k : ℕ)
                  (H : Hole a M j k) (lo : N₀ ≤ serial j) (eh : e₀ d ≡ just (addrPtr j k)) (ex : e₀ x ≡ just (cellPtr (place θ i)))
                  (ag : Agr m) (St : Stk a M rs m) (rt : RT f) (rl : ∀ L → RL f L) where
        ResT : Set
        ResT = Out visitC e₀ m a rs (cellLoc j k ∷ []) K
                 (λ h → (h (cellLoc j k) ≡ just (ansW φ (mmu i (minr pv) , nv))) × AnsV h (mmu i (minr pv) , nv))
        -- (the node's cell below the fresh blocks: as the walk began)
        nodeI : ∀ k → hpOf m (cellLoc (place θ i) k) ≡ hp₀ (cellLoc (place θ i) k)
        nodeI k = ag _ (Data.Nat.Properties.<-≤-trans (NodeV.ilt (tv-node tv)) oldIn)
        VO = vr i pv nv (NodeV.vvp (tv-node tv)) (NodeV.at (tv-node tv)) gd e₀ m ex nodeI (Stk.hlt St)
        e′ = VOutAt.e′ VO
        m′ = VOutAt.m′ VO
        nV = tv-node tv
        St′ : Stk a M rs m′
        St′ = stk-same St (Kept.k-al (VOutAt.kept VO)) (VOutAt.stk VO) (Kept.k-hlt (VOutAt.kept VO))
        ag′ : Agr m′
        ag′ hl lt = trans (Kept.k-heap (VOutAt.kept VO) hl) (ag hl lt)
        eh′ : e′ d ≡ just (addrPtr j k)
        eh′ = trans (VOutAt.dE VO) eh
        RN : ∀ {b} → keep i pv nv ≡ b → stepsS P (VOutAt.N VO) (vstate frm bl visitC e₀ m st) ≡ vstate frm bl (if b then headC else popC) e′ m′ st
        RN q = subst (λ b → stepsS P (VOutAt.N VO) (vstate frm bl visitC e₀ m st) ≡ vstate frm bl (if b then headC else popC) e′ m′ st) q (VOutAt.run VO)
        by : ∀ b → keep i pv nv ≡ b → ResT
        by true  kk = out-pre (VOutAt.N VO) (RN kk) (VOutAt.tr VO) (VOutAt.kept VO)
                        (out-q (λ { (hc , av) → trans hc (cong just (sym (ansW-keep φ kk))) , av })
                          (tree-kept f i pv nv {NodeV.wp nV} (NodeV.vvp nV) (NodeV.at nV) (NodeV.ilt nV) le gd kk a K A n0 nf e′ m′ rs j k H lo eh′
                             (trans (VOutAt.xE VO) (cong just (ansW-keep θ kk))) (VOutAt.fa VO) ag′ St′ rt rl))
        by false kc = out-pre (VOutAt.N VO) (RN kc) (VOutAt.tr VO) (VOutAt.kept VO)
                        (subst (λ K′ → Out popC e′ m′ a rs (cellLoc j k ∷ []) K′
                                         (λ h → (h (cellLoc j k) ≡ just (ansW φ (mmu i (minr pv) , nv))) × AnsV h (mmu i (minr pv) , nv)))
                               (sym (cut-0 A kc))
                               (tree-cut i pv nv kc gd a e′ m′ rs j k H eh′ (trans (VOutAt.xE VO) (cong just (ansW-cut θ kc))) St′))
        res : ResT
        res = by (keep i pv nv) refl

      -- ★★ THE LOOP: by fuel, the cases' bodies above (the recursion only here)
      run-tree : ∀ f → RT f
      run-list : ∀ f L → RL f L

      run-tree f (mmu j (minl mone) , nv) le tv gd a _ ao-nil n0 nf e₀ m rs i k H lo eh ex ag St = tree-nil j nv gd a e₀ m rs i k H eh ex St
      run-tree zero    (mmu i (minr pv) , nv) () tv
      run-tree (suc f) (mmu i (minr pv) , nv) (s≤s le) tv gd a K A n0 nf e₀ m rs j k H lo eh ex ag St =
        Node.res f i pv nv tv le gd a K A n0 nf e₀ m rs j k H lo eh ex ag St (run-tree f) (run-list f)

      run-list f [] a rs le tvs gds nds K AO n0 nf UQ e₀ m HIs ag St = list-nil a rs z≤n tvs gds nds K AO n0 nf UQ e₀ m HIs ag St
      run-list f (((mmu j (minl mone) , nv) , hl) ∷ L) a rs le tvs gds (() ∷ nds)
      run-list f (((mmu j (minr pv) , nv) , hl) ∷ L) a rs le (tv ∷ tvs) (gd ∷ gds) (nd ∷ nds) _ (ao∷ {K₁ = K₁} {K₂} A AL) n0 nf
               (hn Data.List.Relation.Unary.AllPairs.∷ UQ) e₀ m (HI ∷ HIs) ag St =
        LB.res (record { f = f ; j = j ; pv = pv ; nv = nv ; hl = hl ; L = L ; a = a ; rs = rs ; le = le ; tv = tv ; tvs = tvs ; gd = gd ; gds = gds
                       ; nds = nds ; K₁ = K₁ ; K₂ = K₂ ; A = A ; AL = AL ; n0 = n0 ; nf = nf ; hn = hn ; UQ = UQ ; e₀ = e₀ ; m = m ; HI = HI ; HIs = HIs ; ag = ag ; St = St
                       ; rt = run-tree f ; rl = run-list f L })
