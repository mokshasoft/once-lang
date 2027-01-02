-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneBVisit — plan 0.159, the other tree walks, lent prune L3: ★ THE LENT PRUNE'S
-- VISIT (`CopyOut.CO.Run.At.VRun` at `PruneBCode.PBC.At.Cd`). A node's test (block 1, `PruneWay.WY.way-run` at the
-- kept side `inr`), on to the copy's head where the node is kept, else to the cut block (`cutL`: the null into `x`,
-- on to the pop). The node's cell read as the walk began (`NodeFacts`' words), the fields the test loaded in their
-- registers (`HaveAt`: the node block's copy reads them there).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_; not; _xor_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneBVisit (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minr)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; vtag; jmp; brt; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.PruneWay fmt ans bw using (lab₀; lab₁; module WY)
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.PruneBCode
import Once.LinCore.VCode.Arm.TreeWrite.CopyOut
import Once.LinCore.VCode.Arm.TreeWalk.Loads
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

module PBV {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ))
           {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} (x : ℕ)
           (CP : Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP fmt ans bw U ncty ds′ G alg x false)
           (nA : NotFn (μt (Kone ⊕f G))) {E′} {e : MV E′}
           (M : MapCore (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP) e
                        (CR.CovR.c (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.ofP fmt ans bw U ncty CP)))
           (nodeC : ∀ i pv nv → Mt (σT (layInT (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.fG CP) 0 (MapCore.yOf M pv nv)))
                                   (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.c CP) (μt (Kone ⊕f G))
                                   (MapCore.run M (mmu i (minr pv)) nv))
           (lok : Once.LinCore.VCode.Machine.LoadCell.L.LitOK fmt ans bw {FS} U ncty wordOf ldConst fr P)
           (oV : Once.LinCore.VCode.Arm.Recursion.Expr.EX.OpC fmt ans bw {FS} U ncty wordOf ldConst fr P)
           (j : ℕ) (ps : List ℕ) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
           (tpl : Once.LinCore.VCode.Arm.Recursion.Expr.EX.plainE fmt ans bw {FS} U ncty wordOf ldConst fr P
                    (Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP.t CP) ≡ true)
           (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM; steps-+)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (jmp-step; Kept; module Kept; kept-trans)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (seqI-++)
  open Lowering U ncty using (readsF; seqI; svCE; envF; module TreeNames)
  open TreeNames x using (d; flds)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; module Loop)

  open Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP.CovP CP using (inr; p; qs; fs; ts; g; fr₁; tsE; rs; rg; rsE; tOwn)
  open Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC using (tst; wC; up₁; testC; keep; module PB; module PMm; module RDc)
  -- (the prune's code by its path, not a module copy: the caller's VRun names the same terms)
  F : VFun ℕ
  F = Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.F fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps
  Cd : CCode
  Cd = Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.Cd fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps
  afterL : ℕ
  afterL = Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.K.afterL fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps

  S : CSetup Cd (fr F) (VFun.blocks F) st
  S = Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.SC fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps st

  frm : ℕ
  frm = fr F

  bl : List (VBlock ℕ)
  bl = VFun.blocks F

  open Loop S θ hp₀ al₀ using (module NodeAt; ansW; ansW-keep; ansW-cut; CMeaning)

  -- (the node's register below the fields')
  xlt : x < flds
  xlt = Data.Nat.Properties.m<n+m x {6} (Data.Nat.s≤s Data.Nat.z≤n)
  dlt : d < flds
  dlt = Data.Nat.Properties.n<1+n d

  -- (the test's names after the node's fields)
  tflc : flds + proj₂ (layIn G 0) ≤ fr₁
  tflc = Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (cong (flds +_) RDc.nE)) up₁

  -- (a tag literal keeps the machine)
  kept-tag : ∀ m t → LocState.halted (Mem.loc m) ≡ false → Kept m (tagM m t)
  kept-tag m t h = record { k-heap = λ _ → refl ; k-al = refl ; k-hlt = h ; k-log = refl ; k-flt = refl ; k-lft = refl }

  -- ★ a test's code: its loads, its code, its branch
  way-eq : ∀ b g′ lk lc → Lowering.TreeWrite.way U ncty x wC p qs fs b g′ lk lc ≡ brt g′ (lab₀ b lk lc) [] (lab₁ b lk lc) []
  way-eq true  g′ lk lc = refl
  way-eq false g′ lk lc = refl

  R₀ : List ℕ
  R₀ = readsF tst []

  code-eq : ∀ ts′ g′ lk lc → PB.test ts′ g′ lk lc ≡ Once.LinCore.VCode.Arm.TreeWalk.Loads.LD.ldsC fmt ans bw {FS} U ncty wordOf ldConst fr P x flds wC R₀
                                                       (seqI ts′ (brt g′ (lab₀ inr lk lc) [] (lab₁ inr lk lc) []))
  code-eq ts′ g′ lk lc =
    trans (seqI-++ (Lowering.TreeWrite.loads U ncty x wC p qs fs R₀) ts′ _)
      (trans (cong (λ k → seqI (Lowering.TreeWrite.loads U ncty x wC p qs fs R₀) (seqI ts′ k)) (way-eq inr g′ lk lc))
             (Once.LinCore.VCode.Arm.TreeWalk.Loads.LD.InPlace.loads-eq fmt ans bw {FS} U ncty wordOf ldConst fr P x wC p qs fs R₀ _))

  -- the cut blocks: a node's null to the pop, the root's returned
  bc : blockAt bl PB.cutL ≡ just (vblock [] (vtag x nullTag ⨾ jmp PB.W.popL []))
  bc = trans (cong (blockAt bl) (sym (Data.Nat.Properties.+-comm (suc afterL) 1))) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.bmore fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps st 1)

  brc : blockAt bl PB.rcutL ≡ just (vblock [] (vtag x nullTag ⨾ ret (x ∷ [])))
  brc = trans (cong (blockAt bl) (sym (Data.Nat.Properties.+-comm (suc afterL) 2))) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.bmore fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps st 2)

  -- (the root's test's names after the node's fields)
  rflc : flds + proj₂ (layIn G 0) ≤ flds + wC
  rflc = Data.Nat.Properties.≤-reflexive (cong (flds +_) RDc.nE)

  module V {B : LTy} (φ : Id → ℕ) (ansOf : MV (SlotsOf.T {G}) × ℕ → MV B) (Good : MV (SlotsOf.T {G}) × ℕ → Set)
           (alF : AllocState {FS}) (Mn : CMeaning φ ansOf Good alF)
           (csK : ∀ pv nv → TCs.csL (CCode.fG Cd) (CCode.fG Cd) pv ≡ TCs.css (CCode.fG Cd) (SM.LayerSem.kidsN (CCode.LS Cd) pv nv))
           (Mk : ℕ → Bool) (N₀ NF : ℕ) where
    open Once.LinCore.VCode.Arm.TreeWrite.CopyOut.CO.Run.At fmt ans bw {FS} U ncty wordOf ldConst fr P S θ hp₀ al₀ φ ansOf Good alF Mn csK Mk N₀ NF using (VRun; VRunAt; VOutAt; module VOutAt)

    -- ★★ A TEST'S RUN at a node: on to the kept block `Bk`, or the cut block's null and then `k`
    wayRun : ∀ ts′ g′ c {c′} → svCE tst (envF flds) c ≡ just (ts′ , g′ ∷ [] , c′) → flds + proj₂ (layIn G 0) ≤ c
           → ∀ lk lc {Bk} k → blockAt bl lk ≡ just (vblock [] Bk) → blockAt bl lc ≡ just (vblock [] (vtag x nullTag ⨾ k))
           → VRunAt (PB.test ts′ g′ lk lc) Bk k
    wayRun ts′ g′ c {c′} tE tfl lk lc {Bk} k bk bc′ i pv nv vvp at gd e₀ m ex nodeI hm = fin (keep i pv nv) refl T
      where
        module ND = NodeAt.ND vvp at nv (VRelW.place {FS} U wordOf θ i)
        module Wy = WY {FS} U ncty wordOf ldConst fr P lok (λ {s} {x = x′} {y₀} → oV {s} {x′} {y₀}) frm bl st x flds wC
                      (proj₂ (layIn G 0)) (kidsOf G 0)
                      (VRelW.place {FS} U wordOf θ i) ND.H xlt using (way-run; module TS)
        cutB = vtag x nullTag ⨾ k
        T = Wy.way-run (SM.LayerSem.syms (CCode.LS Cd) pv nv) ND.sym-ok tst inr (PMm.tagOf pv nv (PMm.SPL i pv nv)) tOwn tpl
              c tE tfl lk lc bk bc′ e₀ m ex (λ {k} ow → trans (nodeI _) (ND.hO ow)) hm

        cd = PB.test ts′ g′ lk lc
        σ₀ = vstate frm bl cd e₀ m st
        CE = code-eq ts′ g′ lk lc

        fin : ∀ b → keep i pv nv ≡ b → Wy.TS.TOut R₀ ts′ g′ (lab₀ inr lk lc) (lab₁ inr lk lc) (if b then Bk else cutB) e₀ m c c′
            → VOutAt vvp at nv e₀ m cd Bk k
        fin true kk O = record
          { N = Wy.TS.TOut.N O ; e′ = Wy.TS.TOut.e′ O ; m′ = Wy.TS.TOut.m′ O
          ; run = trans (cong (λ c → stepsS P (Wy.TS.TOut.N O) (vstate frm bl c e₀ m st)) CE)
                    (trans (Wy.TS.TOut.run O) (cong (λ b → vstate frm bl (if b then Bk else k) (Wy.TS.TOut.e′ O) (Wy.TS.TOut.m′ O) st) (sym kk)))
          ; dE = Wy.TS.TOut.keepE O d dlt
          ; xE = trans (Wy.TS.TOut.keepE O x xlt) (trans ex (cong just (sym (ansW-keep θ kk))))
          ; fa = λ km → Wy.TS.TOut.got O km
          ; kept = Wy.TS.TOut.kept O ; stk = Wy.TS.TOut.stk O
          ; tr = subst (λ c → Tr (Wy.TS.TOut.N O) (vstate frm bl c e₀ m st)) (sym CE) (Wy.TS.TOut.tr O) }
        fin false kc O = record
          { N = Wy.TS.TOut.N O + 1 ; e′ = e₂ ; m′ = m₂
          ; run = trans (steps-+ (Wy.TS.TOut.N O) 1 σ₀) (trans (cong (stepsS P 1) R₁) L₁′)
          ; dE = trans (set-miss e₁ x _ d (λ q → Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x {5} (Data.Nat.s≤s Data.Nat.z≤n)))) (Wy.TS.TOut.keepE O d dlt)
          ; xE = trans (set-hit e₁ x _) (cong just (sym (ansW-cut θ kc)))
          ; fa = λ {q} km → trans (set-miss e₁ x _ (flds + q) (λ eq → Data.Nat.Properties.<-irrefl (sym eq) (Data.Nat.Properties.<-≤-trans xlt (Data.Nat.Properties.m≤m+n flds q)))) (Wy.TS.TOut.got O km)
          ; kept = kept-trans (Wy.TS.TOut.kept O) (kept-tag m₁ nullTag h₁)
          ; stk = λ f q → Wy.TS.TOut.stk O f q
          ; tr = tr-+ {Wy.TS.TOut.N O} {1} {σ₀} T₀ (subst (Tr 1) (sym R₁) T₁) }
          where
            e₁ = Wy.TS.TOut.e′ O
            m₁ = Wy.TS.TOut.m′ O
            e₂ = set e₁ x _
            m₂ = tagM m₁ nullTag
            h₁ : LocState.halted (Mem.loc m₁) ≡ false
            h₁ = Kept.k-hlt (Wy.TS.TOut.kept O)
            R₁ : stepsS P (Wy.TS.TOut.N O) σ₀ ≡ vstate frm bl cutB e₁ m₁ st
            R₁ = trans (cong (λ c → stepsS P (Wy.TS.TOut.N O) (vstate frm bl c e₀ m st)) CE) (Wy.TS.TOut.run O)
            L₁ = tag-step frm bl k st x nullTag e₁ m₁ h₁
            L₁′ : stepsS P 1 (vstate frm bl cutB e₁ m₁ st) ≡ vstate frm bl (if keep i pv nv then Bk else k) e₂ m₂ st
            L₁′ = trans L₁ (cong (λ b → vstate frm bl (if b then Bk else k) e₂ m₂ st) (sym kc))
            T₀ : Tr (Wy.TS.TOut.N O) σ₀
            T₀ = subst (λ c → Tr (Wy.TS.TOut.N O) (vstate frm bl c e₀ m st)) (sym CE) (Wy.TS.TOut.tr O)
            T₁ : Tr 1 (vstate frm bl cutB e₁ m₁ st)
            T₁ = tr-step (λ _ → tt) tr-0

    -- (a cut run's jump on to its block)
    jmpOn : ∀ {i} {pv : MV (LF∙ G (μt (Kone ⊕f G)))} {wp} {vvp} {at} {nv} {e₀ : Env} {m} {cd kC} l {cC}
          → blockAt bl l ≡ just (vblock [] cC) → VOutAt {i} {pv} {wp} vvp at nv e₀ m cd kC (jmp l []) → VOutAt vvp at nv e₀ m cd kC cC
    jmpOn {i} {pv} {wp} {vvp} {at} {nv} {e₀} {m} {cd} {kC} l {cC} bl′ O = by (keep i pv nv) refl
      where
        RN : ∀ {b} → keep i pv nv ≡ b → stepsS P (VOutAt.N O) (vstate frm bl cd e₀ m st) ≡ vstate frm bl (if b then kC else jmp l []) (VOutAt.e′ O) (VOutAt.m′ O) st
        RN q = subst (λ b → stepsS P (VOutAt.N O) (vstate frm bl cd e₀ m st) ≡ vstate frm bl (if b then kC else jmp l []) (VOutAt.e′ O) (VOutAt.m′ O) st) q (VOutAt.run O)
        by : ∀ b → keep i pv nv ≡ b → VOutAt {i} {pv} {wp} vvp at nv e₀ m cd kC cC
        by true kk = record
          { N = VOutAt.N O ; e′ = VOutAt.e′ O ; m′ = VOutAt.m′ O
          ; run = trans (RN kk) (cong (λ b → vstate frm bl (if b then kC else cC) (VOutAt.e′ O) (VOutAt.m′ O) st) (sym kk))
          ; dE = VOutAt.dE O ; xE = VOutAt.xE O ; fa = VOutAt.fa O ; kept = VOutAt.kept O ; stk = VOutAt.stk O ; tr = VOutAt.tr O }
        by false kc = record
          { N = VOutAt.N O + 1 ; e′ = VOutAt.e′ O ; m′ = VOutAt.m′ O
          ; run = trans (steps-+ (VOutAt.N O) 1 (vstate frm bl cd e₀ m st)) (trans (cong (stepsS P 1) (RN kc))
                    (trans (jmp-step frm bl st l [] (VOutAt.e′ O) (VOutAt.m′ O) bl′ refl (Kept.k-hlt (VOutAt.kept O)))
                           (cong (λ b → vstate frm bl (if b then kC else cC) (VOutAt.e′ O) (VOutAt.m′ O) st) (sym kc))))
          ; dE = VOutAt.dE O ; xE = VOutAt.xE O ; fa = VOutAt.fa O ; kept = VOutAt.kept O ; stk = VOutAt.stk O
          ; tr = tr-+ {VOutAt.N O} {1} {vstate frm bl cd e₀ m st} (VOutAt.tr O) (subst (Tr 1) (sym (RN kc)) (tr-step (λ _ → tt) tr-0)) }

    -- ★★ THE VISIT: the test, then the head (kept) or the null and the pop (cut)
    visit : VRun
    visit i pv nv vvp at gd e₀ m ex nodeI hm =
      jmpOn PB.W.popL (CSetup.bp S) (wayRun ts g fr₁ tsE tflc 2 PB.cutL (jmp PB.W.popL []) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.bh fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps st) bc i pv nv vvp at gd e₀ m ex nodeI hm)

    -- ★★ THE ROOT'S RUN: its test, then the start block (kept) or the null returned (cut)
    root : VRunAt (PB.test rs rg 0 PB.rcutL) _ (ret (x ∷ []))
    root = wayRun rs rg (flds + wC) rsE rflc 0 PB.rcutL (ret (x ∷ [])) (Once.LinCore.VCode.Arm.TreeWrite.PruneBCode.PBC.At.B.b0 fmt ans bw {FS} U ncty wordOf ldConst fr P x CP nA M nodeC lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) j ps st) brc
