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
import Once.LinCore.VCode.Arm.Recursion.Expr
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Data.Bool.ListAction using (all)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune fmt ans bw using (module CP)

import Once.LinCore.VCode.Arm.TreeWrite.PruneBody
import Once.LinCore.VCode.Arm.TreeWrite.PruneSetup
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
  open VRelW {FS} U wordOf using (VV; vcons; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; popM; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; mov-step; jmp-step; brt-step; jump-eq; Kept; module Kept; Freed; module Freed)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Lowering U ncty using (cellOff; seqI; readsF; module TreeNames)
  open Once.LinCore.VCode.Arm.TreeWalk.Loads.LD fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldsC)
  open CP U ncty using (CovP; module CovP)

  module Run {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
             (CP : CovP ds′ G alg x true) (nA : NotFn (μt (Kone ⊕f G))) (e : MV E)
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
    open SM fG using (szL)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (steps-∘)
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
      module Root (i : Id) (pv : MV (LF∙ G T)) (nv : ℕ) (ex : eP x ≡ just (cellPtr (place θ i))) (hm : LocState.halted (Mem.loc m₀) ≡ false)
                  (wp : List W) (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (place θ i) 0 (ordW wp))
                  (lb : LiveB al₀ (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)))) where
        v : MV T
        v = mmu i (minr pv)
        xw : W
        xw = cellPtr (place θ i)
        e₁ e₂ : Env
        e₁ = set eP m xw
        e₂ = set e₁ t null
        m₂ mP : Mem
        m₂ = tagM mE nullTag
        mP = pushM null m₂
        S₃ : Stk a₀ M₀ (null ∷ []) mP
        S₃ = stk-push null (record { al = refl ; sf = tt ; hlt = hm })
        ex₂ : e₂ x ≡ just xw
        ex₂ = trans (set-miss e₁ t _ x (λ q → t≢x (sym q))) (trans (set-miss eP m xw x (λ q → m≢x (sym q))) ex)
        σ0 σ1 σ2 σ3 : VState
        σ0 = vstate (fr F) bl A.rootC eP mE stF
        σ1 = vstate (fr F) bl (vtag t nullTag ⨾ vpush t ⨾ rest) e₁ mE stF
        σ2 = vstate (fr F) bl (vpush t ⨾ rest) e₂ m₂ stF
        σ3 = vstate (fr F) bl (ldsC x flds (wCT G) (readsF tst []) (seqI rs (way inr rg 2 A.rcutL))) e₂ mP stF
        L1 : stepS P σ0 ≡ σ1
        L1 = mov-step (fr F) bl (vtag t nullTag ⨾ vpush t ⨾ rest) stF m x eP mE ex hm
        L2 : stepS P σ1 ≡ σ2
        L2 = tag-step (fr F) bl (vpush t ⨾ rest) stF t nullTag e₁ mE hm
        L3 : stepS P σ2 ≡ σ3
        L3 = trans (push-step (fr F) bl rest stF t e₂ m₂ (set-hit e₁ t _) hm) (cong (λ c → vstate (fr F) bl c e₂ mP stF) rootE)
        R3 : stepsS P 3 σ0 ≡ σ3
        R3 = step+ 2 σ0 σ1 L1 (step+ 1 σ1 σ2 L2 (step+ 0 σ2 σ3 L3 refl))
        T3 : Tr 3 σ0
        T3 = tr-step (λ _ → tt) (subst (Tr 2) (sym L1) (tr-step (λ _ → tt) (subst (Tr 1) (sym L2) (tr-step (λ _ → tt) (subst (Tr 0) (sym L3) tr-0)))))
        gd : Good (v , nv)
        gd = vcons vvp at lb
        -- (the root's test at its own names, on to the node block or to the root's cut block)
        open NodeAt vvp at nv using (module ND)
        open TK (place θ i) ND.H (syms pv nv) ND.sym-ok using (module At′)
        open At′ rs rg (flds + wCT G) fr₁ rsE S0.rflc A.rcutL (A.MB.brc {FS} ldConst fr) using (go-keep; go-cut)

        -- ★ kept: the root's test on to the node block, the node's run (no hole), `m` still its word
        module KeptR (sdk : m-sd i pv nv gd ≡ inr) (kp : MV T × ℕ) (kq : List (MV T × ℕ)) (kN : kidsN pv nv ≡ kp ∷ kq)
                    (U0 : Unique (map θ (cs v))) (mf : All (λ b → M₀ b ≡ false) (map θ (cs v))) where
          T₁ = go-keep inr (m-tst i pv nv gd) sdk e₂ mP ex₂ ND.hO (Stk.hlt S₃)
          N₁ : ℕ
          N₁ = proj₁ T₁
          e₄ : Env
          e₄ = proj₁ (proj₂ T₁)
          m₄ : Mem
          m₄ = proj₁ (proj₂ (proj₂ T₁))
          σ4 : VState
          σ4 = vstate (fr F) bl nodeC e₄ m₄ stF
          R₁ : stepsS P N₁ σ3 ≡ σ4
          R₁ = proj₁ (proj₂ (proj₂ (proj₂ T₁)))
          K₁ : ∀ y → y < flds → e₄ y ≡ e₂ y
          K₁ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T₁))))
          G₁ : ∀ {j} → j ∈ readsF tst [] → e₄ (flds + j) ≡ just (ND.H j)
          G₁ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T₁)))))
          KP₁ : Kept mP m₄
          KP₁ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T₁))))))
          SK₁ : ∀ f j → LocState.stackMem (Mem.loc m₄) f j ≡ LocState.stackMem (Mem.loc mP) f j
          SK₁ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T₁)))))))
          TR₁ : Tr N₁ σ3
          TR₁ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T₁)))))))
          ND : Out nodeC e₄ m₄ M₀ (null ∷ []) [] (cs v) (λ hp M′ → AnsV hp M′ (v , nv))
          ND = Node.res (record
                 { f = szL fG pv ; i = i ; pv = pv ; nv = nv ; wp = wp ; vvp = vvp ; at = at ; lb = lb ; le = Data.Nat.Properties.≤-refl
                 ; gd = gd ; sdk = sdk ; kp = kp ; kq = kq ; kN = kN ; m = mP ; M = M₀ ; rs = null ∷ [] ; U0 = U0 ; ag = λ _ _ → refl ; mf = mf
                 ; e₁ = e₄ ; m₁ = m₄ ; heap₁ = Kept.k-heap KP₁
                 ; St₁ = stk-same S₃ (Kept.k-al KP₁) SK₁ (Kept.k-hlt KP₁)
                 ; xE₁ = trans (K₁ x x<flds) ex₂ ; got₁ = G₁ ; rt = run-tree (szL fG pv) ; rl = run-list (szL fG pv) })
          σ5 : VState
          σ5 = vstate (fr F) bl popC (Out.e′ ND) (Out.m′ ND) stF
          NR : ℕ
          NR = 3 + (N₁ + Out.N ND)
          RUN : stepsS P NR σ0 ≡ σ5
          RUN = steps-∘ 3 (N₁ + Out.N ND) σ0 σ3 σ5 R3 (steps-∘ N₁ (Out.N ND) σ3 σ4 σ5 R₁ (Out.run ND))
          OFF : ∀ hl → ¬ ref-of {FS} hl ∈ map θ (cs v) → LocState.heapMem (Mem.loc (Out.m′ ND)) hl ≡ hp₀ hl
          OFF hl nr = trans (Out.off ND hl (λ ()) nr) (Kept.k-heap KP₁ hl)
          EM : Out.e′ ND m ≡ just (ansW (v , nv))
          EM = trans (Out.keepE ND m m<flds (λ q → t≢m (sym q)) m≢x m≢h m≢l m≢r)
                 (trans (K₁ m m<flds) (trans (set-miss e₁ t null m (λ q → t≢m (sym q)))
                   (trans (set-hit eP m xw) (cong just (sym (w-kept i pv nv gd sdk))))))
          LOG : LocState.ev-log (Mem.loc (Out.m′ ND)) ≡ LocState.ev-log (Mem.loc m₀)
          LOG = trans (Out.log ND) (Kept.k-log KP₁)
          TRR : Tr NR σ0
          TRR = tr-+ {3} {N₁ + Out.N ND} {σ0} T3 (subst (Tr (N₁ + Out.N ND)) (sym R3)
                  (tr-+ {N₁} {Out.N ND} {σ3} TR₁ (subst (Tr (Out.N ND)) (sym R₁) (Out.tr ND))))
          MM : ∀ y → ¬ y ∈ map θ (cs v) → Out.M′ ND y ≡ M₀ y
          MM = Out.mM ND
          GOT : AnsV (LocState.heapMem (Mem.loc (Out.m′ ND))) (Out.M′ ND) (v , nv)
          GOT = Out.got ND
          STK : Stk a₀ (Out.M′ ND) (null ∷ []) (Out.m′ ND)
          STK = Out.stk ND
          -- (the result at a variable count: no step computed in conversion)
          fin : ∀ N′ → stepsS P N′ σ0 ≡ σ5 → Tr N′ σ0 → ROut A.rootC eP mE (v , nv)
          fin N′ RN TR = record
            { N = N′ ; e′ = Out.e′ ND ; m′ = Out.m′ ND ; run = RN ; M′ = Out.M′ ND ; mM = MM ; off = OFF ; got = GOT
            ; em = EM ; stk = STK ; log = LOG ; tr = TR }
          res : ROut A.rootC eP mE (v , nv)
          res = fin NR RUN TRR

        -- ★ cut: the root's test on to the root's cut block, `m` null, the tree freed in line
        module CutR (sdc : ¬ m-sd i pv nv gd ≡ inr)
                    (U0 : Unique (map θ (cs v))) (mf : All (λ b → M₀ b ≡ false) (map θ (cs v))) where
          cutC : VCode ℕ
          cutC = vtag m nullTag ⨾ jmp A.freeL []
          T₁ = go-cut inr (m-tst i pv nv gd) (Data.Bool.Properties.¬-not sdc) e₂ mP ex₂ ND.hO (Stk.hlt S₃)
          N₁ : ℕ
          N₁ = proj₁ T₁
          e₄ : Env
          e₄ = proj₁ (proj₂ T₁)
          m₄ : Mem
          m₄ = proj₁ (proj₂ (proj₂ T₁))
          σ4 : VState
          σ4 = vstate (fr F) bl cutC e₄ m₄ stF
          R₁ : stepsS P N₁ σ3 ≡ σ4
          R₁ = proj₁ (proj₂ (proj₂ (proj₂ T₁)))
          K₁ : ∀ y → y < flds → e₄ y ≡ e₂ y
          K₁ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T₁))))
          KP₁ : Kept mP m₄
          KP₁ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T₁))))))
          SK₁ : ∀ f j → LocState.stackMem (Mem.loc m₄) f j ≡ LocState.stackMem (Mem.loc mP) f j
          SK₁ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T₁)))))))
          TR₁ : Tr N₁ σ3
          TR₁ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T₁)))))))
          -- (the cut block: `m` null, the jump to the free)
          e₅ : Env
          e₅ = set e₄ m null
          m₅ : Mem
          m₅ = tagM m₄ nullTag
          S₄ : Stk a₀ M₀ (null ∷ []) m₄
          S₄ = stk-same S₃ (Kept.k-al KP₁) SK₁ (Kept.k-hlt KP₁)
          S₅ : Stk a₀ M₀ (null ∷ []) m₅
          S₅ = stk-same S₄ refl (λ _ _ → refl) (Stk.hlt S₄)
          -- (the free, in line, from the free's block to the pop)
          open Once.LinCore.VCode.Arm.TreeWrite.PruneCutCase.PC.Run.FreeAt.Free fmt ans bw {FS} U ncty wordOf ldConst fr P Cd (fr F) bl stF S θ hp₀ al₀
                 a₀ (λ _ → refl) refl (record
            { i = i ; pv = pv ; nv = nv ; wp = wp ; vvp = vvp ; at = at ; lb = lb ; U0 = U0 ; M = M₀ ; mf = mf ; rs = null ∷ []
            ; e₂ = e₅ ; m₂ = m₅ ; al₂ = Stk.al S₅ ; h₂-tree = λ hl _ → Kept.k-heap KP₁ hl
            ; ex₂ = trans (set-miss e₄ m null x (λ q → m≢x (sym q))) (trans (K₁ x x<flds) ex₂)
            ; St₂ = S₅ }) using (apartT; FZ; fd; NF; RUNF; TRF; σ₂; σ₄; e₃; m₃; keep₃; stk₃)
          σ5 : VState
          σ5 = vstate (fr F) bl (jmp A.freeL []) e₅ m₅ stF
          L5 : stepS P σ4 ≡ σ5
          L5 = tag-step (fr F) bl (jmp A.freeL []) stF m nullTag e₄ m₄ (Stk.hlt S₄)
          J : stepS P σ5 ≡ σ₂
          J = jmp-step (fr F) bl stF A.freeL [] e₅ m₅ (Once.LinCore.VCode.Arm.TreeWrite.PruneSetup.PS.PSetup.f0 S) refl (Stk.hlt S₅)
          R2 : stepsS P 2 σ4 ≡ σ₂
          R2 = step+ 1 σ4 σ5 L5 (step+ 0 σ5 σ₂ J refl)
          T2 : Tr 2 σ4
          T2 = tr-step (λ _ → tt) (subst (Tr 1) (sym L5) (tr-step (λ _ → tt) (subst (Tr 0) (sym J) tr-0)))
          NR : ℕ
          NR = 3 + (N₁ + (2 + NF))
          RUN : stepsS P NR σ0 ≡ σ₄
          RUN = steps-∘ 3 (N₁ + (2 + NF)) σ0 σ3 σ₄ R3 (steps-∘ N₁ (2 + NF) σ3 σ4 σ₄ R₁ (steps-∘ 2 NF σ4 σ₂ σ₄ R2 RUNF))
          TRR : Tr NR σ0
          TRR = tr-+ {3} {N₁ + (2 + NF)} {σ0} T3 (subst (Tr (N₁ + (2 + NF))) (sym R3)
                  (tr-+ {N₁} {2 + NF} {σ3} TR₁ (subst (Tr (2 + NF)) (sym R₁)
                    (tr-+ {2} {NF} {σ4} T2 (subst (Tr NF) (sym R2) TRF)))))
          MM : ∀ y → ¬ y ∈ map θ (cs v) → Freed.f-M fd y ≡ M₀ y
          MM y ny = trans (Freed.f-M-miss fd y (apartT y ny)) (FZ y)
          OFF : ∀ hl → ¬ ref-of {FS} hl ∈ map θ (cs v) → LocState.heapMem (Mem.loc m₃) hl ≡ hp₀ hl
          OFF hl nr = trans (Freed.f-miss fd hl (apartT (ref-of {FS} hl) nr)) (Kept.k-heap KP₁ hl)
          GOT : AnsV (LocState.heapMem (Mem.loc m₃)) (Freed.f-M fd) (v , nv)
          GOT = subst (λ w → VV (θ , LocState.heapMem (Mem.loc m₃) , record al₀ { freed = Freed.f-M fd }) (MI.ansOf (v , nv)) (w ∷ []))
                  (sym (w-cut i pv nv gd sdc)) (m-cut i pv nv gd sdc (LocState.heapMem (Mem.loc m₃)) (record al₀ { freed = Freed.f-M fd }))
          EM : e₃ m ≡ just (ansW (v , nv))
          EM = trans (keep₃ m m≢x m≢l m≢r) (trans (set-hit e₄ m null) (cong just (sym (w-cut i pv nv gd sdc))))
          STK : Stk a₀ (Freed.f-M fd) (null ∷ []) m₃
          STK = stk₃
          LOG : LocState.ev-log (Mem.loc m₃) ≡ LocState.ev-log (Mem.loc m₀)
          LOG = trans (Freed.f-log fd) (Kept.k-log KP₁)
          fin : ∀ N′ → stepsS P N′ σ0 ≡ σ₄ → Tr N′ σ0 → ROut A.rootC eP mE (v , nv)
          fin N′ RN TR = record
            { N = N′ ; e′ = e₃ ; m′ = m₃ ; run = RN ; M′ = Freed.f-M fd ; mM = MM ; off = OFF ; got = GOT
            ; em = EM ; stk = STK ; log = LOG ; tr = TR }
          res : ROut A.rootC eP mE (v , nv)
          res = fin NR RUN TRR

        -- ★★ A NODE ROOT'S RUN: by the test's side (kept, its children one at least: `kE`)
        sideR : Unique (map θ (cs v)) → All (λ b → M₀ b ≡ false) (map θ (cs v)) → Dec (m-sd i pv nv gd ≡ inr)
              → ∀ ks′ → kidsN pv nv ≡ ks′ → ROut A.rootC eP mE (v , nv)
        sideR U0 mf (no sdc) _ _ = CutR.res sdc U0 mf
        sideR U0 mf (yes sdk) [] kN =
          Data.Empty.⊥-elim (Data.Nat.Properties.0≢1+n (trans (sym (cong Data.List.length kN)) (trans (sym (kids-len pv nv)) (sym (cong Data.List.length kE)))))
        sideR U0 mf (yes sdk) (kp ∷ kq) kN = KeptR.res sdk kp kq kN U0 mf

        rootRun : Unique (map θ (cs v)) → All (λ b → M₀ b ≡ false) (map θ (cs v)) → ROut A.rootC eP mE (v , nv)
        rootRun U0 mf = sideR U0 mf (Data.Bool.Properties._≟_ (m-sd i pv nv gd) inr) (kidsN pv nv) refl
