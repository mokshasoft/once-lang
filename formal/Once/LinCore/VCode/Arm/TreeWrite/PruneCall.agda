-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneCall — plan 0.159, the other tree walks, prune B P3f: ★★ THE OWNED PRUNE'S
-- CALL (`Lowering.TreeWrite.Prune.pruneFun`), from the caller's `vcall` to its next code. At nil the tree's word
-- returned (`ret x`); at a node the root tested before the loop (`PruneBody.PB.Run.TK.At′` at the root's names): kept,
-- its word kept in `m`, the null stop pushed, the node's run (`PruneKept.PK.Run.At.Node`, no hole) and the stop popped;
-- cut, `m` null, the tree freed in line (`PruneCutCase.PC.Run.FreeAt.Free`) and the stop popped; `ret m`. The heap as it
-- was off the tree's blocks, the marks moved only there (a cut tree's blocks freed), the answer related there.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; SV-Tag)
import Once.CCC.Machine.Flat
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.PruneCall (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vld; vmov; vtag; vpush; vpop; brt; jmp; ret; _⨾_; vcall; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag; cellW; lay-null)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Arm.TreeWrite.Waits
import Once.LinCore.VCode.Arm.TreeWrite.LoopMap
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.CallReuse
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Data.List.Relation.Unary.All


import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.PruneCallSetup
import Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning
import Once.LinCore.VCode.Arm.TreeWrite.PruneRoot
import Once.LinCore.VCode.Arm.Recursion.Expr
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Data.Bool.ListAction using (all)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune fmt ans bw using (module CP)

module PCl {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open VRelW {FS} U wordOf using (VV; place; LiveB)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (vv-frame)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; popM; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Wrap)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; mov-step; jmp-step; brt-step; jump-eq)
  open Lowering U ncty using (cellOff; module TreeNames)
  open CP U ncty using (CovP; module CovP)

  -- ★ the call's result: the caller's next code with the answer's word bound, the heap as it was off the tree's blocks,
  -- the marks moved only there, `Q` of the heap and the marks, the allocator as it was but its marks
  record Res (frm₀ : ℕ) (bl₀ : List (VBlock ℕ)) (cK : VCode ℕ) (st₀ : List Susp) (e₀ : Env) (m₀ : Mem) (g : CanonicalName)
             (as : List ℕ) (r₀ : ℕ) (xw : W) (Bs : List ℕ) (Q : (HeapLocation → Maybe W) → (ℕ → Bool) → Set) : Set where
    field
      N   : ℕ
      m′  : Mem
      run : stepsS P N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀) ≡ vstate frm₀ bl₀ cK (set e₀ r₀ xw) m′ st₀
      M′  : ℕ → Bool
      mM  : ∀ y → ¬ y ∈ Bs → M′ y ≡ AllocState.freed (Mem.alloc m₀) y
      off : ∀ hl → ¬ ref-of {FS} hl ∈ Bs → LocState.heapMem (Mem.loc m′) hl ≡ LocState.heapMem (Mem.loc m₀) hl
      got : Q (LocState.heapMem (Mem.loc m′)) M′
      al  : Mem.alloc m′ ≡ record (Mem.alloc m₀) { freed = M′ }
      hlt : LocState.halted (Mem.loc m′) ≡ false
      log : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
      tr  : Tr N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀)

  -- ★ the frame's end, at a variable count (a numeral's `stepsS` would run the machine in conversion)
  module End (F : VFun ℕ) (g : CanonicalName) (fF : findFn P (e-fn g) ≡ just F) (rg : ℕ) where
    module WA = Wrap F g rg fF
    finish : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ ws {xw Bs} {Q : (HeapLocation → Maybe W) → (ℕ → Bool) → Set}
           → gets e₀ as ≡ just ws → LocState.halted (Mem.loc m₀) ≡ false
           → ∀ N₁ e′ m′ (M′ : ℕ → Bool) → stepsS P N₁ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀))
                          ≡ vstate (fr F) (VFun.blocks F) (ret (rg ∷ [])) e′ m′ (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀)
           → e′ rg ≡ just xw → LocState.halted (Mem.loc m′) ≡ false → Mem.alloc m′ ≡ record (Mem.alloc (enterM (fr F) m₀)) { freed = M′ }
           → (∀ y → ¬ y ∈ Bs → M′ y ≡ AllocState.freed (Mem.alloc m₀) y)
           → (∀ hl → ¬ ref-of {FS} hl ∈ Bs → LocState.heapMem (Mem.loc m′) hl ≡ LocState.heapMem (Mem.loc m₀) hl)
           → Q (LocState.heapMem (Mem.loc m′)) M′ → LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
           → Tr N₁ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀))
           → Res frm₀ bl₀ cK st₀ e₀ m₀ g as r₀ xw Bs Q
    finish frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm N₁ e′ m′ M′ RN EA HL AL MM OF GT LG TR = record
      { N = suc (N₁ + 1) ; m′ = mem (Mem.loc m′) (Once.CCC.Machine.Flat.FlatMachine.leave-frame {FS} (Mem.alloc m′)) ; run = proj₁ WRp
      ; M′ = M′ ; mM = MM ; off = OF ; got = GT
      ; al = cong (Once.CCC.Machine.Flat.FlatMachine.leave-frame {FS}) AL
      ; hlt = HL ; log = LG ; tr = proj₂ WRp }
      where
        WRp = WA.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm N₁ e′ m′ RN EA HL
                (cong AllocState.frame-slots AL) (cong (λ a → Once.CCC.Machine.Flat.FlatMachine.by-call {FS} (AllocState.marks a)) AL) TR

  -- ★★ THE CALL, at the prune's function
  module Run {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
             (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x true)
             (nA : NotFn (μt (Kone ⊕f G))) (e : MV E)
             (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
             (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
             (j : ℕ) (ps : List ℕ) (fF : findFn P (e-fn (nameOf j)) ≡ just (Once.LinCore.VCode.Arm.TreeWrite.PruneCallSetup.PCS.At.F fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x CP nA e lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps))
             (plW : all (λ w → Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P (proj₂ w))
                        (Lowering.TreeWrite.changed U ncty x (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP)) ≡ true)
             (tpl : Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P (CovP.t CP) ≡ true)
             (offP : cellOff (wCT G) (CovP.p CP) ≡ suc (CovP.p CP)) where
    open Once.LinCore.VCode.Arm.TreeWrite.PruneCallSetup.PCS fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x CP nA e using (module At)
    open At lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps using (F; bl; module A)
    open TreeNames x using (t; l; r; flds; acc)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (steps-∘)
    open SlotsOf {G} using (T)
    open TCs (CovP.fG CP) using (cs)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning.PMI fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x CP nA e using (ansOf; ansWAt)
    m : ℕ
    m = acc
    h : ℕ
    h = Lowering.TreeWrite.h U ncty x (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP)
    module E = End F (nameOf j) fF m
    module WR = Wrap F (nameOf j) x fF

    -- ★ a nil root: its word returned
    nilRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ ws (θ : Id → ℕ) i₀
           → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws x ≡ just (treeW θ (mmu i₀ (minl mone))) → LocState.halted (Mem.loc m₀) ≡ false
           → ∀ {Q : (HeapLocation → Maybe W) → (ℕ → Bool) → Set} → Q (LocState.heapMem (Mem.loc m₀)) (AllocState.freed (Mem.alloc m₀))
           → Res frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as r₀ (treeW θ (mmu i₀ (minl mone))) [] Q
    nilRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws θ i₀ eg ex hm q = record
      { N = suc (1 + 1) ; m′ = mem (Mem.loc mE) (Once.CCC.Machine.Flat.FlatMachine.leave-frame {FS} (Mem.alloc mE)) ; run = proj₁ WRp
      ; M′ = AllocState.freed (Mem.alloc m₀) ; mM = λ _ _ → refl ; off = λ _ _ → refl ; got = q ; al = refl ; hlt = hm ; log = refl ; tr = proj₂ WRp }
      where
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σE σR : VState
        σE = vstate (fr F) bl (VFun.entry F) eP mE stF
        σR = vstate (fr F) bl (ret (x ∷ [])) eP mE stF
        B : stepS P σE ≡ σR
        B = trans (brt-step (fr F) bl stF x A.nullL [] 0 [] eP mE ex (Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL.tag-tree fmt ans bw {FS} U ncty wordOf ldConst fr P {G} θ (mmu i₀ (minl mone))) hm)
                  (jump-eq (vstate (fr F) bl (VFun.entry F) eP mE stF) A.nullL [] (A.MB.bn {FS} ldConst fr) refl)
        WRp = WR.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm 1 eP mE (step+ 0 σE σR B refl) ex hm refl refl
               (tr-step (λ _ → tt) (subst (Tr 0) (sym B) (λ _ ())))

    -- (the names apart)
    m≢h : ¬ m ≡ h
    m≢h q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n m)
    null : W
    null = SV-Tag nullTag

    -- ★★ A NODE ROOT: the entry on to the root block, the root's run (`PruneRoot`), the stop popped, `ret m`
    module NodeCall (frm₀ : ℕ) (bl₀ : List (VBlock ℕ)) (cK : VCode ℕ) (st₀ : List Susp) (e₀ : Env) (m₀ : Mem) (as : List ℕ) (r₀ : ℕ)
                    (ws : List W) (θ : Id → ℕ) (eg : gets e₀ as ≡ just ws) (hm : LocState.halted (Mem.loc m₀) ≡ false) where
      stF : List Susp
      stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
      eP : Env
      eP = sets ∅ (VFun.params F) ws
      mE : Mem
      mE = enterM (fr F) m₀
      a₀ : AllocState {FS}
      a₀ = Mem.alloc mE
      open Once.LinCore.VCode.Arm.TreeWrite.PruneRoot.PRt.Run.At fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x CP nA e lok
             (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps plW tpl offP frm₀ bl₀ cK st₀ e₀ m₀ r₀ eP θ using (ROut; module ROut)

      -- (the root's run, opaque: its cases are never unfolded here)
      opaque
        rootO : ∀ i (pv : MV (LF∙ G T)) nv wp (vvp : VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) pv wp)
                  (at : Rel.At {FS} U wordOf (LocState.heapMem (Mem.loc m₀)) (place θ i) 0 (ordW wp))
                  (lb : LiveB (Mem.alloc m₀) (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))))
              → eP x ≡ just (cellPtr (place θ i))
              → Unique (map θ (cs (mmu i (minr pv)))) → Data.List.Relation.Unary.All.All (λ b → AllocState.freed (Mem.alloc m₀) b ≡ false) (map θ (cs (mmu i (minr pv))))
              → ROut A.rootC eP mE (mmu i (minr pv) , nv)
        rootO i pv nv wp vvp at lb ex U0 mf =
          Once.LinCore.VCode.Arm.TreeWrite.PruneRoot.PRt.Run.At.Root.rootRun fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x CP nA e lok
            (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps plW tpl offP frm₀ bl₀ cK st₀ e₀ m₀ r₀ eP θ i pv nv ex hm wp vvp at lb U0 mf

      nodeRun : ∀ i (pv : MV (LF∙ G T)) nv wp (vvp : VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) pv wp)
                  (at : Rel.At {FS} U wordOf (LocState.heapMem (Mem.loc m₀)) (place θ i) 0 (ordW wp))
                  (lb : LiveB (Mem.alloc m₀) (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))))
              → eP x ≡ just (cellPtr (place θ i))
              → Unique (map θ (cs (mmu i (minr pv)))) → Data.List.Relation.Unary.All.All (λ b → AllocState.freed (Mem.alloc m₀) b ≡ false) (map θ (cs (mmu i (minr pv))))
              → Res frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as r₀ (ansWAt θ (mmu i (minr pv) , nv)) (map θ (cs (mmu i (minr pv))))
                    (λ hp M′ → VV (θ , hp , record (Mem.alloc m₀) { freed = M′ }) (ansOf (mmu i (minr pv) , nv)) (ansWAt θ (mmu i (minr pv) , nv) ∷ []))
      nodeRun i pv nv wp vvp at lb ex U0 mf = fin NN RUN TRb
        where
          v : MV T
          v = mmu i (minr pv)
          O : ROut A.rootC eP mE (v , nv)
          O = rootO i pv nv wp vvp at lb ex U0 mf
          σE σ0 σ5 σ6 : VState
          σE = vstate (fr F) bl (VFun.entry F) eP mE stF
          σ0 = vstate (fr F) bl A.rootC eP mE stF
          σ5 = vstate (fr F) bl (vpop h ⨾ brt h A.endL [] A.takeL []) (ROut.e′ O) (ROut.m′ O) stF
          σ6 = vstate (fr F) bl (ret (m ∷ [])) (set (ROut.e′ O) h null) (popM (ROut.m′ O)) stF
          B : stepS P σE ≡ σ0
          B = trans (brt-step (fr F) bl stF x A.nullL [] 0 [] eP mE ex (Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL.tag-tree fmt ans bw {FS} U ncty wordOf ldConst fr P {G} θ v) hm)
                    (jump-eq σE 0 [] (A.MB.b0 {FS} ldConst fr) refl)
          PR = Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL.pop-runH fmt ans bw {FS} U ncty wordOf ldConst fr P {G} (fr F) bl stF h A.endL A.takeL
                 (ret (m ∷ [])) (vld x h 0 ⨾ jmp 1 []) (A.MB.be {FS} ldConst fr) (A.MB.bt {FS} ldConst fr) (ROut.e′ O) (ROut.m′ O)
                 {a₀} {ROut.M′ O} {null} {[]} {true} (ROut.stk O) refl
          S₉ = proj₁ (proj₂ PR)
          SM₉ = proj₁ (proj₂ (proj₂ PR))
          NN : ℕ
          NN = 1 + (ROut.N O + 2)
          RUN : stepsS P NN σE ≡ σ6
          RUN = step+ (ROut.N O + 2) σE σ0 B (steps-∘ (ROut.N O) 2 σ0 σ5 σ6 (ROut.run O) (proj₁ PR))
          TRb : Tr NN σE
          TRb = tr-step (λ _ → tt) (subst (Tr (ROut.N O + 2)) (sym B)
                  (tr-+ {ROut.N O} {2} {σ0} (ROut.tr O) (subst (Tr 2) (sym (ROut.run O)) (proj₂ (proj₂ (proj₂ PR))))))
          fin : ∀ N₁ → stepsS P N₁ σE ≡ σ6 → Tr N₁ σE
              → Res frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as r₀ (ansWAt θ (v , nv)) (map θ (cs v))
                    (λ hp M′ → VV (θ , hp , record (Mem.alloc m₀) { freed = M′ }) (ansOf (v , nv)) (ansWAt θ (v , nv) ∷ []))
          fin N₁ RN TR =
            E.finish frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm N₁ (set (ROut.e′ O) h null) (popM (ROut.m′ O)) (ROut.M′ O) RN
              (trans (set-miss (ROut.e′ O) h null m m≢h) (ROut.em O)) (Stk.hlt S₉) (Stk.al S₉) (ROut.mM O)
              (λ hl nr → trans (Same.s-heap SM₉ hl) (ROut.off O hl nr))
              (vv-frame {θ} (record { h-miss = λ hl _ → Same.s-heap SM₉ hl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl })
                (λ _ _ _ → Data.List.Relation.Unary.All.[]) (ROut.got O))
              (trans (Same.s-log SM₉) (ROut.log O)) TR
