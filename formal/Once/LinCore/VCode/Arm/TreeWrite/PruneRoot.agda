-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneRoot — plan 0.159, the other tree walks, prune B P3f: ★★ THE PRUNE'S ROOT, from
-- its block to the pop of the stop. The root's word kept in `m`, the null stop pushed, the root tested at names of its
-- own (`PruneBody.PB.Run.TK.At′`): kept, the node's run (`PruneKept.PK.Run.At.Node`: no hole, its word stays in `m`);
-- cut, `m` null and the tree freed in line (`PruneCutCase.PC.Run.FreeAt.Free`). Either way `m` holds the answer's word,
-- the answer related at the heap and the marks the run leaves (`ROut`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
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

module Once.LinCore.VCode.Arm.TreeWrite.PruneRoot (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vld; vmov; vtag; vpush; vpop; brt; jmp; ret; _⨾_; vcall; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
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
import Once.LinCore.VCode.Arm.Recursion.Expr
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Data.Bool.ListAction using (all)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune fmt ans bw using (module CP)

import Once.LinCore.VCode.Arm.TreeWrite.PruneBody
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.TreeWrite.PruneKept
import Once.LinCore.VCode.Arm.TreeWrite.PruneLoop
import Once.LinCore.VCode.Arm.TreeWrite.PruneCutCase
import Once.LinCore.VCode.Arm.TreeWrite.PruneOut
import Once.LinCore.VCode.Arm.TreeWrite.PruneMean
import Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts
import Once.LinCore.VCode.Arm.TreeWrite.MapSem
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.Recursion.Cells
import Data.Bool.Properties
import Data.Empty
open import Relation.Nullary using (Dec; yes; no)
open import Data.List.Relation.Unary.All using (All)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module KC)

module PRt {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open VRelW {FS} U wordOf using (VV; place)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; popM; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; mov-step; jmp-step; brt-step; jump-eq; Kept; module Kept)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘)
  open Lowering U ncty using (cellOff; seqI; readsF; module TreeNames)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)
  open CP U ncty using (CovP; module CovP)

  module Run {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
             (CP : CovP ds′ G alg x) (nA : NotFn (μt (Kone ⊕f G))) (e : MV E)
             (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
             (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
             (j : ℕ) (ps : List ℕ)
             (plW : all (λ w → Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P (proj₂ w))
                        (Lowering.TreeWrite.changed U ncty x (wCT G) (CovP.p CP) (CovP.qs CP) (CovP.fs CP)) ≡ true)
             (tpl : Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P (CovP.t CP) ≡ true)
             (offP : cellOff (wCT G) (CovP.p CP) ≡ suc (CovP.p CP)) where
    module S0 = Once.LinCore.VCode.Arm.TreeWrite.PruneCallSetup.PCS fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x CP nA e
    open S0.At lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps using (F; bl; Cd; nodeC; module A; module WS)
    open CovP CP using (fG; kids; nilS; nodeT; inr; p; qs; fs; kE; rs; rg; fr₁; rsE)
    open Lowering.TreeWrite U ncty x (wCT G) p qs fs using (way; loads)
    tst = CovP.t CP
    open TreeNames x using (t; l; r; flds; acc)
    open SlotsOf {G} using (T)
    open TCs fG using (cs; csL; css)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts.MRF fmt ans bw ds′ pa alg nA fG kids nilS nodeT e using (cntM)
    module MI = Once.LinCore.VCode.Arm.TreeWrite.PruneMeaning.PMI fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x CP nA e
    LS = Once.LinCore.VCode.Arm.TreeWrite.MapSem.layerSem fmt ans bw fG cntM e
    open SM.LayerSem LS using (kidsN; syms; kids-len)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    m h : ℕ
    m = acc
    h = Lowering.TreeWrite.h U ncty x (wCT G) p qs fs
    null : W
    null = SV-Tag nullTag

    -- (the names apart)
    m<flds : m < flds
    m<flds = Data.Nat.Properties.+-monoˡ-< x {4} {6} (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
    x<flds : x < flds
    x<flds = Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {5})
    m≢x : ¬ m ≡ x
    m≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))
    t≢x : ¬ t ≡ x
    t≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {2}))
    t≢m : ¬ t ≡ m
    t≢m q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n t)
    m≢h : ¬ m ≡ h
    m≢h q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n m)
    m≢l : ¬ m ≡ l
    m≢l q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.+-monoˡ-< x {1} {4} (s≤s (s≤s z≤n)))
    m≢r : ¬ m ≡ r
    m≢r q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.+-monoˡ-< x {2} {4} (s≤s (s≤s (s≤s z≤n))))

    -- ★ at a call
    module At (frm₀ : ℕ) (bl₀ : List (VBlock ℕ)) (cK : VCode ℕ) (st₀ : List Susp) (e₀ : Env) (m₀ : Mem) (r₀ : ℕ) (eP : Env) (θ : Id → ℕ) where
      stF : List Susp
      stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
      hp₀ = LocState.heapMem (Mem.loc m₀)
      al₀ = Mem.alloc m₀
      mE = enterM (fr F) m₀
      a₀ = Mem.alloc mE
      M₀ = AllocState.freed a₀
      S = WS.setup stF tpl offP
      csK : ∀ pv nv → csL fG pv ≡ css (kidsN pv nv)
      csK pv nv = KC.csL-kids fG (Once.LinCore.VCode.Arm.TreeWrite.MapSem.noAns fmt ans bw) cntM e fG pv nv
      open MI.Loop lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) A.popL 3 nodeC S0.wcode (CovP.fr₂ CP) S0.u S0.goE S0.flc plW {fr F} {bl} {stF} θ hp₀ al₀
        using (meaning; ansW)
      Good = TV θ hp₀ al₀
      Mn = meaning
      open Once.LinCore.VCode.Arm.TreeWrite.PruneMean.PM.Mean.PMeaning Mn using (m-sd; m-tst; w-kept; w-cut; m-cut)
      open Once.LinCore.VCode.Arm.TreeWrite.PruneOut.PO.Run.At fmt ans bw {FS} U ncty wordOf ldConst fr P Cd (fr F) bl stF S θ hp₀ al₀
                    θ MI.ansOf ansW Good Mn a₀ (λ _ → refl) csK using (AnsV)
      open Once.LinCore.VCode.Arm.TreeWrite.PruneOut.PO.Run fmt ans bw {FS} U ncty wordOf ldConst fr P Cd (fr F) bl stF S θ hp₀ al₀ using (popC)
      open Once.LinCore.VCode.Arm.TreeWrite.PruneOut.PO.Run.At fmt ans bw {FS} U ncty wordOf ldConst fr P Cd (fr F) bl stF S θ hp₀ al₀
                    θ MI.ansOf ansW Good Mn a₀ (λ _ → refl) csK using (Out; module Out)
      open LM.Loop {FS} U ncty wordOf ldConst fr P Cd (fr F) bl stF θ hp₀ al₀ using (module NodeAt)
      open Once.LinCore.VCode.Arm.TreeWrite.PruneBody.PB.Run fmt ans bw {FS} U ncty wordOf ldConst fr P Cd (fr F) bl stF S θ hp₀ al₀ using (module TK)
      open Once.LinCore.VCode.Arm.TreeWrite.PruneLoop.PL.Run.At fmt ans bw {FS} U ncty wordOf ldConst fr P Cd (fr F) bl stF S θ hp₀ al₀
                    θ MI.ansOf ansW Good Mn a₀ (λ _ → refl) csK refl using (run-tree; run-list)
      open Once.LinCore.VCode.Arm.TreeWrite.PruneKept.PK.Run.At fmt ans bw {FS} U ncty wordOf ldConst fr P Cd (fr F) bl stF S θ hp₀ al₀
                    θ MI.ansOf ansW Good Mn a₀ (λ _ → refl) csK using (module Node)

      -- ★ the root's run, to the pop of the stop: `m` the answer's word
      record ROut (cd : VCode ℕ) (e₃ : Env) (m₃ : Mem) (vn : MV T × ℕ) : Set where
        field
          N   : ℕ
          e′  : Env
          m′  : Mem
          run : stepsS P N (vstate (fr F) bl cd e₃ m₃ stF) ≡ vstate (fr F) bl popC e′ m′ stF
          M′  : ℕ → Bool
          mM  : ∀ y → ¬ y ∈ map θ (cs (proj₁ vn)) → M′ y ≡ M₀ y
          off : ∀ hl → ¬ ref-of {FS} hl ∈ map θ (cs (proj₁ vn)) → LocState.heapMem (Mem.loc m′) hl ≡ hp₀ hl
          got : AnsV (LocState.heapMem (Mem.loc m′)) M′ vn
          em  : e′ m ≡ just (ansW vn)
          stk : Stk a₀ M′ (null ∷ []) m′
          log : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
          tr  : Tr N (vstate (fr F) bl cd e₃ m₃ stF)

      -- (the root block's code: the stop, then the root's test)
      rest : VCode ℕ
      rest = seqI (loads (readsF tst []) ++ rs) (way inr rg 2 A.rcutL)
      rootE : rest ≡ ldsC x flds (wCT G) (readsF tst []) (seqI rs (way inr rg 2 A.rcutL))
      rootE = trans (S0.IP.seqI-++ (loads (readsF tst [])) rs (way inr rg 2 A.rcutL)) (S0.IP.loads-eq (readsF tst []) (seqI rs (way inr rg 2 A.rcutL)))

      -- ★ a node root: its word into `m`, the stop pushed; the state the test begins at
      module Root (i : Id) (pv : MV (LF∙ G T)) (nv : ℕ) (ex : eP x ≡ just (cellPtr (place θ i))) (hm : LocState.halted (Mem.loc m₀) ≡ false) where
        v : MV T
        v = mmu i (minr pv)
        xw : W
        xw = cellPtr (place θ i)
        e₁ e₂ : Env
        e₁ = set eP m xw
        e₂ = set e₁ t null
        m₂ m₃ : Mem
        m₂ = tagM mE nullTag
        m₃ = pushM null m₂
        S₃ : Stk a₀ M₀ (null ∷ []) m₃
        S₃ = stk-push null (record { al = refl ; sf = tt ; hlt = hm })
        ex₂ : e₂ x ≡ just xw
        ex₂ = trans (set-miss e₁ t _ x (λ q → t≢x (sym q))) (trans (set-miss eP m xw x (λ q → m≢x (sym q))) ex)
        σ0 σ1 σ2 σ3 : VState
        σ0 = vstate (fr F) bl A.rootC eP mE stF
        σ1 = vstate (fr F) bl (vtag t nullTag ⨾ vpush t ⨾ rest) e₁ mE stF
        σ2 = vstate (fr F) bl (vpush t ⨾ rest) e₂ m₂ stF
        σ3 = vstate (fr F) bl (ldsC x flds (wCT G) (readsF tst []) (seqI rs (way inr rg 2 A.rcutL))) e₂ m₃ stF
        L1 : stepS P σ0 ≡ σ1
        L1 = mov-step (fr F) bl (vtag t nullTag ⨾ vpush t ⨾ rest) stF m x eP mE ex hm
        L2 : stepS P σ1 ≡ σ2
        L2 = tag-step (fr F) bl (vpush t ⨾ rest) stF t nullTag e₁ mE hm
        L3 : stepS P σ2 ≡ σ3
        L3 = trans (push-step (fr F) bl rest stF t e₂ m₂ (set-hit e₁ t _) hm) (cong (λ c → vstate (fr F) bl c e₂ m₃ stF) rootE)
        R3 : stepsS P 3 σ0 ≡ σ3
        R3 = step+ 2 σ0 σ1 L1 (step+ 1 σ1 σ2 L2 (step+ 0 σ2 σ3 L3 refl))
        T3 : Tr 3 σ0
        T3 = tr-step (λ _ → tt) (subst (Tr 2) (sym L1) (tr-step (λ _ → tt) (subst (Tr 1) (sym L2) (tr-step (λ _ → tt) (subst (Tr 0) (sym L3) tr-0)))))
