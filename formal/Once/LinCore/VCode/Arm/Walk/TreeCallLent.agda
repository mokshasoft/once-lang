-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.TreeCallLent — plan 0.159, FLATTEN B F3(d): ★★ THE LENT TREE ACCUMULATOR WALK'S CALL
-- (`Lowering.AccWalkCode.fn`'s tree case, borrowed). The entry tests the tree: a nil goes to the end block (`vfits`,
-- `ret acc`); a node goes to block 0, which pushes the null marker (`vtag t 0`, `vpush t`) and enters the node block.
-- There the loop runs (`Walk.TreeBody.TB.Lent`: `Walk.TreeLoop`'s loop at the lent take), then the marker is popped (its tag test true) and the
-- end block runs. The body's run concludes the lent rev's facts (`Walk.CallReuse.CR.CallL.callRunL`'s): the heap
-- gains the fresh cells of the tree's words right to left (`pushH`), the allocator is bumped a cell each (`alK`),
-- the accumulator is the last cell. The call around it is `CR.Wrap.wrap`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; SV-Tag)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Arm.Walk.TreeCallLent (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (_⊗f_; Kb; Idf)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vld; vst; vmov; vbumpt; vpush; vpop; vtag; vfits;
  brt; jmp; ret; vcall; _⨾_; module Step; module Machine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.Walk.CallReuse
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Walk.TreeTake
import Once.LinCore.VCode.Arm.Walk.TreeBody
import Once.LinCore.VCode.Trace.Residue

module TC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; pushM; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM; fits-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same; stk-push)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; steps-∘; pop-runH)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {Idf ⊗f (Kb int ⊗f Idf)} using (treeW; tag-tree)
  open Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Wrap; alK-leave)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (hd; pushH; lastF; alK; alK-slots; alK-marks)
  open Once.LinCore.VCode.Arm.Walk.TreeTake.TT fmt ans bw {FS} U ncty wordOf ldConst fr P using (T; cellLink; wordsT; pushH-cong; same-push; tr-then; tr-∘; C8)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0)
  open Once.LinCore.VCode.Arm.Walk.TreeBody.TB fmt ans bw {FS} U ncty wordOf ldConst fr P using (BOut; module BOut; module Body; module Lent)

  -- ★★ THE CALL OF THE LENT TREE ACCUMULATOR WALK
  module CallT (F : VFun ℕ) (g : CanonicalName) (x t m h acc : ℕ)
               (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
               (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t) (d-xt : ¬ x ≡ t)
               (fF : findFn P (e-fn g) ≡ just F)
               (eF : VFun.entry F ≡ brt x 4 [] 0 [])
               (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vtag t 0 ⨾ vpush t ⨾ jmp 1 [])))
               (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 [])))
               (b2 : blockAt (VFun.blocks F) 2 ≡ just (vblock [] (vpop x ⨾ brt x 4 [] 3 [])))
               (b3 : blockAt (VFun.blocks F) 3 ≡ just (vblock [] (vbumpt m 2 ⨾ vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m
                                                                ⨾ vld t x hd ⨾ vmov x t ⨾ brt x 2 [] 1 [])))
               (b4 : blockAt (VFun.blocks F) 4 ≡ just (vblock [] (vfits ⨾ ret (acc ∷ [])))) where
    open Wrap F g acc fF using (wrap)

    callRunT : ∀ (θ : Id → ℕ) frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws (v : MV T) {wsv y}
             → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws x ≡ just (treeW θ v) → sets ∅ (VFun.params F) ws acc ≡ just y
             → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v wsv
             → (∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false)
             → LocState.halted (Mem.loc m₀) ≡ false
             → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                 ≡ vstate frm₀ bl₀ cK (set e₀ r (lastF (AllocState.next-heap-ref (Mem.alloc m₀)) y (wordsT v))) m′ st₀
                 × (∀ l → LocState.heapMem (Mem.loc m′) l ≡ pushH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) y (wordsT v) l)
                 × Mem.alloc m′ ≡ alK (wordsT v) (Mem.alloc m₀) × LocState.halted (Mem.loc m′) ≡ false
                 × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
                 × Tr N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
    callRunT θ frm₀ bl₀ cK st₀ e₀ m₀ as r ws v {wsv} {y} eg ex ea vv fz hm =
      suc (BOut.N B + 1) , mem (Mem.loc (BOut.m′ B)) (FlatMachine.leave-frame {FS} (Mem.alloc (BOut.m′ B))) , proj₁ WR , HP
      , trans (cong (FlatMachine.leave-frame {FS}) AL) (alK-leave (wordsT v) (Mem.alloc mE) refl) , BOut.hlt B , BOut.log B , proj₂ WR
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        open Lent (fr F) (VFun.blocks F) stF x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt b0 b1 b2 b3 b4 using (takeL; sepL; fb-nil; al-lent)
        open Body (fr F) (VFun.blocks F) stF x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt b0 b1 b2 b4 _ C8 b3 (λ _ → []) (λ _ _ ()) takeL
               (λ _ _ → Data.Unit.Base.⊤) sepL using (body; FBt)
        B : BOut (fr F) (VFun.blocks F) stF x acc (FBt θ m₀ v) eP mE y (wordsT v)
        B = body θ m₀ v vv Data.Unit.Base.tt eP ex ea fz hm
        AL : Mem.alloc (BOut.m′ B) ≡ alK (wordsT v) (Mem.alloc mE)
        AL = al-lent θ m₀ v B
        HP : ∀ l → LocState.heapMem (Mem.loc (BOut.m′ B)) l ≡ pushH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) y (wordsT v) l
        HP l = BOut.heap B l (subst (Data.List.Relation.Unary.All.All _) (sym (fb-nil θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀) v)) Data.List.Relation.Unary.All.[])
        WR = wrap frm₀ bl₀ cK st₀ e₀ m₀ as r ws eg hm (BOut.N B) (BOut.e′ B) (BOut.m′ B)
               (trans (cong (λ cd → stepsS P (BOut.N B) (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) (BOut.run B)) (BOut.accE B) (BOut.hlt B)
               (trans (cong AllocState.frame-slots AL) (alK-slots (wordsT v) (Mem.alloc mE)))
               (trans (cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) AL) (cong (FlatMachine.by-call {FS}) (alK-marks (wordsT v) (Mem.alloc mE))))
               (subst (λ cd → Tr (BOut.N B) (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (BOut.tr B))
