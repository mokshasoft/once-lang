-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.FnRunMapB — plan 0.159 arm 6 (the lent list-map) B: ★★ THE LENT MAP'S RUN AT ITS NAME
-- (`Sim.Step.ListCall.LC.ListFnRunB`), `Arm.ListMap.FnRunMap`'s form at `Arm.Walk.FnRunRevB`'s fresh cells. Where the
-- lent cover read the map (`Arm.ListMap.CoverB.CovMB`) and its name finds the destination-passing loop
-- (`CoverB.CMB.freshFun`): the call runs the loop (`Arm.ListMap.CallFresh.MCF.Call.callRun`, its step
-- `Arm.ListMap.StepRunB.MSB.WordB.stepF`) over the pairs the core's fold computes (`Arm.ListMap.CoreRunB.InductionB.
-- foldMB`, `Arm.ListMap.Pairs.mapR-pairs`); the answer is the fresh cells, written forward (`LoopFresh.MF.fwdH`), placed
-- at a placement of its own (`Arm.Walk.Assign.assign`: the answer's ids at the fresh blocks in order, its nil at 0).
-- The walked list is only read.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length; upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; module MemOps)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Label using (e-fn)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.ListMap.FnRunMapB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; borrows; lentOn; _⊗t_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; wsz; serial; _≟ᵢ_; mpair; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vblock; vld; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellLink)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (assign; sel; sel-yes; sel-δ; occ; assign-map; assign-off; assign-in; assign-inj;
  nilId; occ-le1; nil-off; held-nil; off-held; ids-length)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids)
open import Once.LinCore.VCode.Arm.ListMap.CoreRunB fmt ans bw using (module InductionB)
open import Once.LinCore.VCode.Arm.ListMap.Pairs fmt ans bw using (mapR-pairs)
open import Once.LinCore.VCode.Arm.ListMap.Cover fmt bw using (MapRead; module MapRead)
import Once.LinCore.VCode.Arm.ListMap.CoverB
import Once.LinCore.VCode.Arm.ListMap.CallFresh
import Once.LinCore.VCode.Arm.ListMap.LoopFresh
import Once.LinCore.VCode.Arm.ListMap.StepRunB
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Walk.FnRun
import Once.LinCore.VCode.Arm.Walk.ChainVV
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.Step.ListCall
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords

module FMB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (named; seqI)
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open MemOps {FS} using (writeHeapMem)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; sets-miss)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LSeg; nilW; serials)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg; vv-live)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place; LiveB; vpair)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd; OldOrNew; nxt)
  open Once.LinCore.VCode.Sim.Step.ListCall.LC fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListFnRunB)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Arm.Walk.ChainVV.CV fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (wCell; lseg-vv; lseg-ext; place-map)
  open Once.LinCore.VCode.Arm.Walk.FnRun.FN fmt ans bw {FS} ds f ldConst fr wordOf Pv using (heads-elems)
  open Once.LinCore.VCode.Arm.Walk.CoverFacts.CF fmt ans bw {FS} U ncty ldConst using (dist; lift; x0)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (fresh; freshs; alK; fresh-length; fresh-place; fresh-above; fresh-below; fresh-uniq;
           alK-next; alK-freed; alK-size; alK-fresh; alK-slots; alK-savedOf)
  open Once.LinCore.VCode.Arm.ListMap.LoopFresh.MF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (fwdH; nextW; fwd-seg)
  open Once.LinCore.VCode.Arm.ListMap.CallFresh.MCF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ansW)
  open Once.LinCore.VCode.Arm.ListMap.CoverB.CMB fmt bw U ncty using (CovMB; module CovMB; freshFun; stepB)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; seqI-++; OpC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK; wh-miss)

  -- ★ the lent map's core run: the fold's (`InductionB.foldMB`), at the lent pair
  orunMB : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b₂ E} {pa : SrcPath} {p : lentOn ≡ true}
             {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
         → MapRead ds′ alg → ∀ ev v n → RecOutW ds′ pa (borrows {LIST b₁} {E} p) alg ev v n
  orunMB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} R (mpair vl e) mone n =
    InductionB.MOutB.ro (InductionB.foldMB ds′ pa {p} alg tt (MapRead.nilA R) (MapRead.consA R) e vl n)

  private
    ∷-inj : ∀ {A : Set} {a b : A} → a ∷ [] ≡ b ∷ [] → a ≡ b
    ∷-inj refl = refl

    one≰0 : 1 ≤ 0 → ⊥
    one≰0 ()

    map-∘ : ∀ {A B C : Set} (g : B → C) (h : A → B) (xs : List A) → map g (map h xs) ≡ map (λ a → g (h a)) xs
    map-∘ g h []       = refl
    map-∘ g h (x ∷ xs) = cong (g (h x) ∷_) (map-∘ g h xs)

    len-map : ∀ {A B : Set} (h : A → B) (xs : List A) → length (map h xs) ≡ length xs
    len-map h []       = refl
    len-map h (x ∷ xs) = cong suc (len-map h xs)

  -- the fresh cells' writes are at their blocks alone
  fwd-off : ∀ (H : HeapLocation → Maybe W) nx gs hl → All (λ b → ¬ ref-of {FS} hl ≡ b) (serials (freshs nx gs)) → fwdH H nx gs hl ≡ H hl
  fwd-off H nx []       hl Data.List.Relation.Unary.All.[] = refl
  fwd-off H nx (g ∷ gs) hl (d Data.List.Relation.Unary.All.∷ ds′) =
    trans (fwd-off (writeHeapMem (writeHeapMem H (cellLoc (fresh nx) 1) g) (cellLoc (fresh nx) cellLink) (nextW nx gs)) (suc nx) gs hl ds′)
      (trans (wh-miss (writeHeapMem H (cellLoc (fresh nx) 1) g) (cellLoc (fresh nx) cellLink) (nextW nx gs) hl (λ e → d (sym (cong (ref-of {FS}) e))))
             (wh-miss H (cellLoc (fresh nx) 1) g hl (λ e → d (sym (cong (ref-of {FS}) e)))))

  -- the answer's segment: the fresh cells, or the walked list's nil where it is empty
  ans-seg : ∀ (H₀ H : HeapLocation → Maybe W) nx {X : Set} (hw gw : X → W) (ps : List X) {xw is}
          → LSeg H₀ xw (map hw ps) is → LSeg (fwdH H nx (map gw ps)) (ansW nx ps xw) (map gw ps) (freshs nx (map gw ps))
  ans-seg H₀ H nx hw gw []       {is = []}    e  = e
  ans-seg H₀ H nx hw gw []       {is = _ ∷ _} ()
  ans-seg H₀ H nx hw gw (q ∷ ps) _            = fwd-seg H nx (gw q) (map gw ps)

  -- ★★ THE LENT MAP'S RUN at its name
  module Lent (lok : LitOK) (oV : OpC) where

    fnRunMapB : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b₂ E} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
                  (j : ℕ) (C : CovMB ds′ alg) (pl : plainE (MapRead.h (CovMB.R C)) ≡ true)
              → findFn Pv (e-fn (nameOf j))
                ≡ just (named j (freshFun j (wsz E) (wsz E ∷ upTo (wsz E)) (stepB (wsz E) (CovMB.is C) (CovMB.v C)) (CovMB.fr′ C)))
              → ListFnRunB ds′ pa p alg (orunMB (CovMB.R C)) (nameOf j)
    fnRunMapB {ds′ = ds′} {b₁} {b₂} {E} {pa} {p} {alg} j C pl fF
              frm₀ bl₀ cK st₀ e₀ m₀ as c .(wl ++ we) θ (mpair vl e) n eg (vpair {wa = wl} {we} vL vE) CT U1 hm =
      N , mF , wR , RUN , LE , TR
      where
        R = CovMB.R C
        isC = CovMB.is C
        vC = CovMB.v C
        frC = CovMB.fr′ C
        h = MapRead.h R
        xN = wsz E
        fl = 6 + xN
        ps = xN ∷ upTo xN
        MO = InductionB.foldMB ds′ pa {p} alg tt (MapRead.nilA R) (MapRead.consA R) e vl n
        w = RecOutW.w (InductionB.MOutB.ro MO)
        PR = mapR-pairs (MapRead.hOwn R) (InductionB.MOutB.mr MO)
        prs = proj₁ PR
        P1 : map proj₁ prs ≡ elems vl
        P1 = proj₁ (proj₂ PR)
        P2 : elems w ≡ map proj₂ prs
        P2 = proj₁ (proj₂ (proj₂ PR))
        rdm = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        nx = AllocState.next-heap-ref al₀

        -- the names apart: the node, the answer, the fresh cell, its link, the head's field
        pt : suc xN ≡ xN + 1
        pt = sym (Data.Nat.Properties.+-comm xN 1)
        pm : 2 + xN ≡ xN + 2
        pm = sym (Data.Nat.Properties.+-comm xN 2)
        pq : 3 + xN ≡ xN + 3
        pq = sym (Data.Nat.Properties.+-comm xN 3)
        d-rx : ¬ suc xN ≡ xN
        d-rx = dist xN pt (x0 xN) (λ ())
        d-mx : ¬ 2 + xN ≡ xN
        d-mx = dist xN pm (x0 xN) (λ ())
        d-tx : ¬ 3 + xN ≡ xN
        d-tx = dist xN pq (x0 xN) (λ ())
        d-rm : ¬ suc xN ≡ 2 + xN
        d-rm = dist xN pt pm (λ ())
        d-rt : ¬ suc xN ≡ 3 + xN
        d-rt = dist xN pt pq (λ ())
        d-mt : ¬ 2 + xN ≡ 3 + xN
        d-mt = dist xN pm pq (λ ())
        flc : fl + 0 < fl + 2
        flc = Data.Nat.Properties.+-monoʳ-< fl (s≤s z≤n)
        xlt : xN < fl + 2
        xlt = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (suc xN) 5) (Data.Nat.Properties.m≤m+n fl 2)
        rlt : suc xN < fl + 2
        rlt = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (2 + xN) 4) (Data.Nat.Properties.m≤m+n fl 2)
        mlt : 2 + xN < fl + 2
        mlt = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (3 + xN) 3) (Data.Nat.Properties.m≤m+n fl 2)
        xnf : ¬ xN ≡ fl + 0
        xnf = dist xN (x0 xN) (lift 6 xN 0) (λ ())
        rnf : ¬ suc xN ≡ fl + 0
        rnf = dist xN pt (lift 6 xN 0) (λ ())
        mnf : ¬ 2 + xN ≡ fl + 0
        mnf = dist xN pm (lift 6 xN 0) (λ ())

        -- the step: `h`'s code between the element's load and its store into the fresh cell
        module WD = Once.LinCore.VCode.Arm.ListMap.StepRunB.MSB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module WordB)
        module W0 = WD.WordB lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) 0 [] [] xN (suc xN) (2 + xN) (3 + xN) 2 fl (fl + 2) d-rx d-mx d-tx d-rm d-rt d-mt (s≤s (s≤s z≤n))
                      {b₁} {b₂} h isC vC frC (CovMB.hC C) pl flc xlt rlt mlt xnf rnf mnf using (Ok; gw; hw; stepC)
        F = named j (freshFun j xN ps (stepB xN isC vC) frC)
        stepW : ∀ frm bl st → _
        stepW frm bl st = WD.WordB.stepF lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st xN (suc xN) (2 + xN) (3 + xN) 2 fl (fl + 2) d-rx d-mx d-tx d-rm d-rt d-mt (s≤s (s≤s z≤n))
                            {b₁} {b₂} h isC vC frC (CovMB.hC C) pl flc xlt rlt mlt xnf rnf mnf
        module CL = Once.LinCore.VCode.Arm.ListMap.CallFresh.MCF.Call fmt ans bw {FS} U ncty wordOf ldConst fr Pv
                      F (nameOf j) xN (suc xN) (2 + xN) (3 + xN) W0.stepC d-rx d-mx d-tx d-rm d-rt d-mt W0.hw W0.gw W0.Ok
                      stepW
                      fF refl refl refl
                      (cong (λ cd → just (vblock [] (vld (fl + 0) xN 1 ⨾ cd))) (seqI-++ (isC ++ vst (2 + xN) 1 vC ∷ []) _ _))
                      refl refl using (callRun; module Res)

        -- the list's segment, below the counter
        isL = map (place θ) (ids vl)
        LS = vv-lseg vL
        xw = proj₁ LS
        WL : wl ≡ xw ∷ []
        WL = proj₁ (proj₂ LS)
        SG : LSeg rdm xw (heads vl) isL
        SG = proj₂ (proj₂ LS)
        BL : All (λ k → serial k < nx) isL
        BL = Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.map (λ lv → proj₁ (proj₂ (proj₂ lv))) (vv-live vL))
        HV : heads vl ≡ map (λ q → wordOf (proj₁ q)) prs
        HV = trans (heads-elems vl) (trans (cong (map wordOf) (sym P1)) (map-∘ wordOf proj₁ prs))
        SGp : LSeg rdm xw (map (λ q → wordOf (proj₁ q)) prs) isL
        SGp = subst (λ hs → LSeg rdm xw hs isL) HV SG

        -- the call's words: the list's the parameter `xN`'s
        UP : All (λ d → ¬ xN ≡ d) (upTo xN)
        UP = Data.List.Relation.Unary.All.map (λ lt e′ → Data.Nat.Properties.<-irrefl (sym e′) lt) (Data.List.Relation.Unary.All.Properties.all-upTo xN)
        EX : sets ∅ ps (wl ++ we) xN ≡ just xw
        EX = trans (cong (λ ws → sets ∅ ps (ws ++ we) xN) WL) (trans (sets-miss (set ∅ xN xw) (upTo xN) we xN UP) (set-hit ∅ xN xw))

        CALL = CL.callRun frm₀ bl₀ cK st₀ e₀ m₀ as c (wl ++ we) prs isL {xw} eg EX SGp BL (proj₂ CT) (proj₂ (proj₂ (proj₂ PR))) hm
        N = CL.Res.N CALL
        mF = CL.Res.m′ CALL
        RUN = CL.Res.run CALL
        HP = CL.Res.hp CALL
        AL : Mem.alloc mF ≡ alK (map W0.gw prs) al₀
        AL = CL.Res.al CALL
        TR = CL.Res.tr CALL
        gs = map W0.gw prs
        wR = ansW nx prs xw

        -- ★ the answer's placement: its cells at the fresh blocks, in order; its nil at 0
        Fb = serials (freshs nx gs)
        dθ : Id → ℕ
        dθ i = sel (nilId w ≟ᵢ i) 0 (θ i)
        θ′ = assign (ids w) Fb dθ

        LEN : length (ids w) ≡ length Fb
        LEN = trans (ids-length w) (trans (cong length P2) (trans (len-map proj₂ prs)
                (trans (sym (len-map W0.gw prs)) (sym (fresh-length nx gs)))))
        MAP : map θ′ (ids w) ≡ Fb
        MAP = assign-map (ids w) Fb dθ (occ-le1 w U1) LEN

        z0 : θ′ (nilId w) ≡ 0
        z0 = trans (assign-off (ids w) Fb dθ (nilId w) (nil-off w U1)) (sel-yes refl (nilId w ≟ᵢ nilId w) 0 (θ (nilId w)))
        occ-pos : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → 1 ≤ occ i (ids w)
        occ-pos i hh q = by (occ i (ids w)) refl
          where
            by : ∀ k → occ i (ids w) ≡ k → 1 ≤ occ i (ids w)
            by zero    o = ⊥-elim (one≰0 (subst (1 ≤_) (trans (assign-off (ids w) Fb dθ i o) (sel-yes (held-nil w i hh o) (nilId w ≟ᵢ i) 0 (θ i))) q))
            by (suc k) o = subst (1 ≤_) (sym o) (s≤s z≤n)
        keep : ∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i
        keep i z = trans (assign-off (ids w) Fb dθ i (proj₁ (off-held w i z))) (sel-δ (nilId w ≟ᵢ i) (proj₂ (off-held w i z)) 0 (θ i))
        injW : ∀ i j′ → 1 ≤ cnt w i → 1 ≤ cnt w j′ → 1 ≤ θ′ i → θ′ i ≡ θ′ j′ → i ≡ j′
        injW i j′ hi hj q e′ = assign-inj (ids w) Fb dθ LEN (fresh-uniq nx gs) i j′ (occ-pos i hi q) (occ-pos j′ hj (subst (1 ≤_) e′ q)) e′
        plc : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → OldOrNew θ mone (nxt m₀) (θ′ i)
        plc i hh q = inj₂ (Data.List.Relation.Unary.All.lookup (fresh-above nx gs) (assign-in (ids w) Fb dθ i LEN (occ-pos i hh q)))

        -- ★ the answer's words: the fresh cells, their heads the images
        HW : heads w ≡ gs
        HW = trans (heads-elems w) (trans (cong (map wordOf) P2) (map-∘ wordOf proj₂ prs))
        PW : map (place θ′) (ids w) ≡ freshs nx gs
        PW = trans (place-map θ′ (ids w)) (trans (cong (map (λ b′ → (0 , b′))) MAP) (fresh-place nx gs))
        H′ = LocState.heapMem (Mem.loc mF)
        LS′ : LSeg H′ wR (heads w) (map (place θ′) (ids w))
        LS′ = subst (λ hs → LSeg H′ wR hs (map (place θ′) (ids w))) (sym HW)
                (subst (LSeg H′ wR gs) (sym PW) (lseg-ext HP gs (freshs nx gs) (ans-seg rdm rdm nx W0.hw W0.gw prs SGp)))

        alF = alK gs al₀
        liveF : All (λ b′ → LiveB alF b′ (wCell b₂)) Fb
        liveF = Data.List.Relation.Unary.All.tabulate λ {x} mx →
                  trans (alK-freed gs al₀ x) (proj₂ CT x (Data.List.Relation.Unary.All.lookup (fresh-above nx gs) mx))
                , Data.List.Relation.Unary.All.lookup (alK-fresh gs al₀) mx
                , subst (x Data.Nat.<_) (sym (alK-next gs al₀)) (Data.List.Relation.Unary.All.lookup (fresh-below nx gs) mx)
                , Data.Nat.Properties.≤-trans (proj₁ CT) (Data.List.Relation.Unary.All.lookup (fresh-above nx gs) mx)
        LVall : All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b₂)) Fb
        LVall = Data.List.Relation.Unary.All.map (λ {x} → subst (λ al → LiveB al x (wCell b₂)) (sym AL)) liveF
        LVw : All (λ i → LiveB (Mem.alloc mF) (θ′ i) (wCell b₂)) (ids w)
        LVw = Data.List.Relation.Unary.All.Properties.map⁻ (subst (All (λ b′ → LiveB (Mem.alloc mF) b′ (wCell b₂))) (sym MAP) LVall)

        -- the frame: the fresh cells written, the allocator bumped a cell an element
        FM : Frm rdm H′ (Mem.alloc mF) (Mem.alloc mF) Fb
        FM = record { h-miss = λ hl d → trans (HP hl) (fwd-off rdm nx gs hl d)
                    ; a-size = λ x → refl ; a-next = refl ; a-free = λ x _ → refl }
        GR : Grow al₀ (Mem.alloc mF)
        GR = record { g-next = subst (nx ≤_) (sym (trans (cong AllocState.next-heap-ref AL) (alK-next gs al₀))) (Data.Nat.Properties.m≤n+m nx (length gs))
                    ; g-size = λ x lt → trans (cong (λ al → AllocState.block-size al x) AL) (alK-size gs al₀ x lt)
                    ; g-free = λ x _ → trans (cong (λ al → AllocState.freed al x) AL) (alK-freed gs al₀ x) }

        LE : ListEnd m₀ mF θ mone n w wR
        LE = record { θ′ = θ′ ; al₁ = Mem.alloc mF ; L = Fb ; vv = lseg-vv w LS′ z0 LVw
                    ; keepθ = keep ; injW = injW ; plc = plc ; gr = GR
                    ; fm = FM ; wrt = Data.List.Relation.Unary.All.map inj₂ (fresh-above nx gs) ; hlt = CL.Res.hlt CALL ; log = CL.Res.log CALL
                    ; slots = trans (cong AllocState.frame-slots AL) (alK-slots gs al₀)
                    ; saved = trans (cong savedOf AL) (alK-savedOf gs al₀)
                    ; kfree′ = λ x _ → trans (cong (λ al → AllocState.freed al x) AL) (alK-freed gs al₀ x) }
