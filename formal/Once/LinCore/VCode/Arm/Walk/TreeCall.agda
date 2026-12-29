-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.TreeCall — plan 0.159, FLATTEN B F3(d): ★★ THE TREE ACCUMULATOR WALK'S CALL
-- (`Lowering.AccWalkCode.fn`'s tree case). The entry tests the tree: a nil goes to the end block (`vfits`, `ret acc`);
-- a node goes to block 0, which pushes the null marker (`vtag t 0`, `vpush t`) and enters the node block. There the
-- loop runs (`Walk.TreeBody.TB.Body`: `Walk.TreeLoop`'s loop at a take), then the marker is popped (its tag test true)
-- and the end block runs. The call (`CallG`, over any body: `CR.Wrap.wrap` around it) concludes the heap gaining the
-- fresh cells of the tree's words right to left (`pushH`) off the blocks the body frees, the allocator bumped a cell
-- each (`alK`) with its marks moved only there, the accumulator the last cell. The lent call (`CallT`, the lent rev's
-- facts: `Walk.CallReuse.CR.CallL.callRunL`'s) frees nothing; the owned call (`CallO`) frees the tree's nodes.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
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
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Arm.Walk.TreeCall (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (_⊗f_; Kb; Idf)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vld; vst; vmov; vbumpt; vpush; vpop; vtag; vfits; vfreec;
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
import Once.LinCore.VCode.Arm.Walk.TreeLoop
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
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (hd; pushH; lastF; alK; alK-slots; alK-marks; alK-upd)
  open Once.LinCore.VCode.Arm.Walk.TreeTake.TT fmt ans bw {FS} U ncty wordOf ldConst fr P using (T; cellLink; wordsT; C8)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0)
  open Once.LinCore.VCode.Arm.Walk.TreeBody.TB fmt ans bw {FS} U ncty wordOf ldConst fr P using (BOut; module BOut; module Body; module Lent; module Owned; STo)
  open Once.LinCore.VCode.Arm.Walk.TreeLoop.TL fmt ans bw {FS} U ncty wordOf ldConst fr P using (wT)

  -- (the frame left, the marks moved by the body kept)
  alK-leaveF : ∀ hs a (M′ : ℕ → Data.Bool.Base.Bool) {f b fs} → AllocState.saved-frames a ≡ (f , b) ∷ fs
             → FlatMachine.leave-frame {FS} (record (alK hs a) { freed = M′ }) ≡ record (alK hs (FlatMachine.leave-frame-aux {FS} ((f , b) ∷ fs) a)) { freed = M′ }
  alK-leaveF []       a M′ e = cong (λ s → FlatMachine.leave-frame-aux {FS} s (record a { freed = M′ })) e
  alK-leaveF (h ∷ hs) a M′ e = alK-leaveF hs _ M′ e

  -- ★★ THE CALL OF THE TREE ACCUMULATOR WALK, over a body: its frees `FBc` and the separation `Spc` it needs
  module CallG (F : VFun ℕ) (g : CanonicalName) (x acc : ℕ) (fF : findFn P (e-fn g) ≡ just F) (eF : VFun.entry F ≡ brt x 4 [] 0 [])
               (FBc : List Susp → (Id → ℕ) → Mem → MV T → List ℕ) (Spc : (Id → ℕ) → MV T → Set)
               (bodyc : ∀ st (θ : Id → ℕ) (m₀ : Mem) (v : MV T) {wsv} → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v wsv → Spc θ v
                      → ∀ (eP : Env) {y} → eP x ≡ just (treeW θ v) → eP acc ≡ just y
                      → (∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false)
                      → LocState.halted (Mem.loc m₀) ≡ false
                      → BOut (fr F) (VFun.blocks F) st x acc (FBc st θ m₀ v) eP (enterM (fr F) m₀) y (wordsT v)) where
    open Wrap F g acc fF using (wrap)

    record COut (θ : Id → ℕ) frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r (y : W) (v : MV T) : Set where
      field
        N   : ℕ
        m′  : Mem
        run : stepsS P N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                ≡ vstate frm₀ bl₀ cK (set e₀ r (lastF (AllocState.next-heap-ref (Mem.alloc m₀)) y (wordsT v))) m′ st₀
        heap : ∀ l → All (λ b → ¬ ref-of {FS} l ≡ b) (FBc (susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀) θ m₀ v)
             → LocState.heapMem (Mem.loc m′) l ≡ pushH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) y (wordsT v) l
        M′   : ℕ → Data.Bool.Base.Bool
        mOff : ∀ b → All (λ b′ → ¬ b ≡ b′) (FBc (susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀) θ m₀ v) → M′ b ≡ AllocState.freed (Mem.alloc m₀) b
        mNo  : FBc (susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀) θ m₀ v ≡ [] → M′ ≡ AllocState.freed (Mem.alloc m₀)
        al   : Mem.alloc m′ ≡ record (alK (wordsT v) (Mem.alloc m₀)) { freed = M′ }
        hlt  : LocState.halted (Mem.loc m′) ≡ false
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        tr   : Tr N (vstate frm₀ bl₀ (vcall g as (r ∷ []) ⨾ cK) e₀ m₀ st₀)

    callRunG₀ : ∀ (θ : Id → ℕ) frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws (v : MV T) {wsv y}
             → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws x ≡ just (treeW θ v) → sets ∅ (VFun.params F) ws acc ≡ just y
             → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v wsv → Spc θ v
             → (∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false)
             → LocState.halted (Mem.loc m₀) ≡ false
             → COut θ frm₀ bl₀ cK st₀ e₀ m₀ as r y v
    callRunG₀ θ frm₀ bl₀ cK st₀ e₀ m₀ as r ws v {wsv} {y} eg ex ea vv sp fz hm = record
      { N = suc (BOut.N B + 1) ; m′ = mem (Mem.loc (BOut.m′ B)) (FlatMachine.leave-frame {FS} (Mem.alloc (BOut.m′ B))) ; run = proj₁ WR
      ; heap = BOut.heap B ; M′ = BOut.M′ B ; mOff = BOut.mOff B ; mNo = BOut.mNo B
      ; al = trans (cong (FlatMachine.leave-frame {FS}) (BOut.al B)) (alK-leaveF (wordsT v) (Mem.alloc mE) (BOut.M′ B) refl)
      ; hlt = BOut.hlt B ; log = BOut.log B ; tr = proj₂ WR }
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        B : BOut (fr F) (VFun.blocks F) stF x acc (FBc stF θ m₀ v) eP mE y (wordsT v)
        B = bodyc stF θ m₀ v vv sp eP ex ea fz hm
        WR = wrap frm₀ bl₀ cK st₀ e₀ m₀ as r ws eg hm (BOut.N B) (BOut.e′ B) (BOut.m′ B)
               (trans (cong (λ cd → stepsS P (BOut.N B) (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) (BOut.run B)) (BOut.accE B) (BOut.hlt B)
               (trans (cong AllocState.frame-slots (BOut.al B)) (alK-slots (wordsT v) (Mem.alloc mE)))
               (trans (cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (BOut.al B)) (cong (FlatMachine.by-call {FS}) (alK-marks (wordsT v) (Mem.alloc mE))))
               (subst (λ cd → Tr (BOut.N B) (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (BOut.tr B))

    -- (opaque: a caller reads the fields, never the body's construction)
    opaque
      callRunG : ∀ (θ : Id → ℕ) frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws (v : MV T) {wsv y}
               → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws x ≡ just (treeW θ v) → sets ∅ (VFun.params F) ws acc ≡ just y
               → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v wsv → Spc θ v
               → (∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false)
               → LocState.halted (Mem.loc m₀) ≡ false
               → COut θ frm₀ bl₀ cK st₀ e₀ m₀ as r y v
      callRunG = callRunG₀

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
    FBL : List Susp → (Id → ℕ) → Mem → MV T → List ℕ
    FBL st = Lent.BL.FBt (fr F) (VFun.blocks F) st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt b0 b1 b2 b3 b4

    open CallG F g x acc fF eF FBL (λ _ _ → Data.Unit.Base.⊤)
      (λ st → Lent.BL.body (fr F) (VFun.blocks F) st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt b0 b1 b2 b3 b4)
      using (COut; module COut; callRunG)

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
      COut.N O , COut.m′ O , COut.run O , HP
      , trans (COut.al O) (trans (cong (λ M′ → record (alK (wordsT v) (Mem.alloc m₀)) { freed = M′ }) (COut.mNo O FB0)) (alK-upd (wordsT v) (Mem.alloc m₀)))
      , COut.hlt O , COut.log O , COut.tr O
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        O = callRunG θ frm₀ bl₀ cK st₀ e₀ m₀ as r ws v eg ex ea vv Data.Unit.Base.tt fz hm
        FB0 : FBL stF θ m₀ v ≡ []
        FB0 = Lent.fb-nil (fr F) (VFun.blocks F) stF x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt b0 b1 b2 b3 b4
                θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀) v
        HP : ∀ l → LocState.heapMem (Mem.loc (COut.m′ O)) l ≡ pushH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) y (wordsT v) l
        HP l = COut.heap O l (subst (All _) (sym FB0) Data.List.Relation.Unary.All.[])

  -- ★★ THE CALL OF THE OWNED TREE ACCUMULATOR WALK: each node freed when taken; the tree's cells apart
  module CallO (F : VFun ℕ) (g : CanonicalName) (x t m h acc : ℕ)
               (d-xm : ¬ x ≡ m) (d-mh : ¬ m ≡ h) (d-ah : ¬ acc ≡ h) (d-am : ¬ acc ≡ m) (d-xa : ¬ x ≡ acc) (d-xh : ¬ x ≡ h)
               (d-ax : ¬ acc ≡ x) (d-at : ¬ acc ≡ t) (d-xt : ¬ x ≡ t) (pw : 0 Data.Nat.< wT)
               (fF : findFn P (e-fn g) ≡ just F)
               (eF : VFun.entry F ≡ brt x 4 [] 0 [])
               (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vtag t 0 ⨾ vpush t ⨾ jmp 1 [])))
               (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (vpush x ⨾ vld x x cellLink ⨾ brt x 2 [] 1 [])))
               (b2 : blockAt (VFun.blocks F) 2 ≡ just (vblock [] (vpop x ⨾ brt x 4 [] 3 [])))
               (b3 : blockAt (VFun.blocks F) 3 ≡ just (vblock [] (vbumpt m 2 ⨾ vld h x 2 ⨾ vst m hd h ⨾ vst m cellLink acc ⨾ vmov acc m
                                                                ⨾ vld t x hd ⨾ vfreec x x wT ⨾ vmov x t ⨾ brt x 2 [] 1 [])))
               (b4 : blockAt (VFun.blocks F) 4 ≡ just (vblock [] (vfits ⨾ ret (acc ∷ [])))) where
    FBO : List Susp → (Id → ℕ) → Mem → MV T → List ℕ
    FBO st = Owned.BO.FBt (fr F) (VFun.blocks F) st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt pw b0 b1 b2 b3 b4

    SpO : (Id → ℕ) → MV T → Set
    SpO = Owned.SpO (fr F) (VFun.blocks F) [] x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt pw b0 b1 b2 b3 b4

    -- a block the walk frees, one of the tree's cells
    fb-inO : ∀ st θ (m₀ : Mem) v b → b ∈ FBO st θ m₀ v → b ∈ STo θ v
    fb-inO st θ m₀ v b = Owned.fb-in (fr F) (VFun.blocks F) st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt pw b0 b1 b2 b3 b4
                           θ (LocState.heapMem (Mem.loc m₀)) (Mem.alloc m₀) v b

    module CGO = CallG F g x acc fF eF FBO SpO
      (λ st → Owned.BO.body (fr F) (VFun.blocks F) st x t m h acc d-xm d-mh d-ah d-am d-xa d-xh d-ax d-at d-xt pw b0 b1 b2 b3 b4)
