-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.NodeOwn — plan 0.159, the other tree walks W6: ★ THE OWNED WALK'S NODE BLOCK RUN.
-- Block 1 of the owned tree sum (`Lowering.TreeSumCode own = true`): as the lent one's (`NodeLent.NL.Node.node-lent`),
-- the node's terms, its waiting children's pushes, then its link (`Lowering.linkK`): the node met before (`l`) stored
-- at the node's link word, the node now the one met before, then the first child loaded (its word not the link's: the
-- first child is not the layer's last field) and the branch (`node-own`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Unit.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)

module Once.LinCore.VCode.Arm.TreeWalk.NodeOwn (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Sig; LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vst; vmov; brt; vpushz; vpop; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellLink)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (Vals)
open import Once.LinCore.VCode.Arm.TreeWalk.TermsRun fmt ans bw using (accT; module TS)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Sunk

module NO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; jumpS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; ld-step; ldM; st-step; stM; inb; wh-hit; wh-miss)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept; brt-step; jump-eq; step+; mov-step)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same; enterN)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; isNil; pushK; stkW; pzC; KidsAt; PzOut; module PzOut; pushes-run)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+; tr-step; res-at)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (load-ok)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr P using (resL)
  open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (kept-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-∘)
  open TS {FS} U ncty wordOf ldConst fr P using (module Out)
  open Lowering U ncty using (module TreeSumCode; module TreeNames; module TreeRead; cellOff; noLeaf)

  -- (entered frames keep the blocks' sizes)
  size-enterN : ∀ k (a : AllocState {FS}) y → AllocState.block-size (enterN k a) y ≡ AllocState.block-size a y
  size-enterN Data.Nat.zero a y = refl
  size-enterN (suc k) a y = size-enterN k a y

  module Node (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (x wC p : ℕ) (qs : List ℕ)
              -- the carried part (the sum's accumulator, `TermsRun.TS.Out.AccH`; none, a walk with no terms), kept off it
              -- (kept by the walk's own writes: the node's word and the link)
              (Ac : ⟦ int ⟧b → Env → Set) (ac-x : ∀ {A} e w → Ac A e → Ac A (set e x w)) (ac-l : ∀ {A} e w → Ac A e → Ac A (set e (TreeNames.l x) w))
              -- (the walk's base label: 0 for a function's walk, the prune's free its `freeL`)
              (b : ℕ) where
    open TreeNames x using (acc; flds; l)
    module R = TreeRead true x wC p qs [] noLeaf (acc ∷ []) using (module D′)
    module RD = R.D′ b using (headL; inLines; nextC; popL)

    -- the walk's node and pop labels
    hL pL : ℕ
    hL = RD.headL
    pL = RD.popL
    open Out frm bl st x using (TsOut; module TsOut)

    -- the node block's tail: the waiting children's pushes, then the link, the first child's load and the branch
    stepO : VCode ℕ
    stepO = vst x cellLink l ⨾ vmov l x ⨾ vld x x (cellOff wC p) ⨾ brt x pL [] hL []

    tail-eq : ∀ qs′ → RD.inLines wC qs′ ≡ pzC x wC qs′ stepO
    tail-eq []        = refl
    tail-eq (q ∷ qs′) = cong (vpushz x (cellOff wC q) ⨾_) (tail-eq qs′)

    -- ★ what the owned node block's run gives: the lent one's, the node linked to the one met before (`lw`)
    record NOut (cd : VCode ℕ) (e₀ : Env) (m₀ : Mem) (popC nodeC : VCode ℕ) (vp : MV T) (θ : Id → ℕ) (ts : List ⟦ int ⟧b) (A : ⟦ int ⟧b)
                (a₀ : AllocState {FS}) (M : ℕ → Bool) (rs : List W) (ci : Id) (lw : W) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        run  : stepsS P N (vstate frm bl cd e₀ m₀ st) ≡ vstate frm bl (if isNil vp then popC else nodeC) e′ m′ st
        xE   : e′ x ≡ just (treeW θ vp)
        accE : Ac (accT ts A) e′
        lE   : e′ l ≡ just (cellPtr ci)
        keepE : ∀ y → y < flds → ¬ y ≡ acc → ¬ y ≡ x → ¬ y ≡ l → e′ y ≡ e₀ y
        stk  : Stk a₀ M rs m′
        hpW  : LocState.heapMem (Mem.loc m′) (cellLoc ci cellLink) ≡ just lw
        hpO  : ∀ hl → ¬ cellLoc ci cellLink ≡ hl → LocState.heapMem (Mem.loc m′) hl ≡ LocState.heapMem (Mem.loc m₀) hl
        log  : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        tr   : Tr N (vstate frm bl cd e₀ m₀ st)

    -- (the names apart)
    x≢acc : ¬ x ≡ acc
    x≢acc q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    l≢acc : ¬ l ≡ acc
    l≢acc q = Data.Nat.Properties.<-irrefl q (s≤s (s≤s (Data.Nat.Properties.m≤n+m x 2)))

    l≢x : ¬ l ≡ x
    l≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.n<1+n x)

    xlt : x < flds
    xlt = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n<1+n x) (Data.Nat.Properties.m≤n+m (suc x) 5)

    llt : l < flds
    llt = s≤s (s≤s (Data.Nat.Properties.m≤n+m x 4))

    -- ★★ THE OWNED NODE BLOCK'S RUN
    -- (over the node's terms' run `O1`: the sum's `TermsRun.terms-run`, a walk with no terms `terms-nil`)
    node-own : ∀ (ci : Id) {cd : VCode ℕ}
             → ∀ (popC nodeC : VCode ℕ) → blockAt bl hL ≡ just (vblock [] nodeC) → blockAt bl pL ≡ just (vblock [] popC)
             → ∀ (e₀ : Env) m {ts A} θ {a₀ M} pend base kidsQ vp {lw} → TsOut cd RD.nextC e₀ m (Ac (accT ts A))
             → e₀ x ≡ just (cellPtr ci) → e₀ l ≡ just lw
             → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs kidsQ
             → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC p)) ≡ just (treeW θ vp)
             → cellOff wC p ≡ suc p
             → M (serial ci) ≡ false → 0 < AllocState.block-size a₀ (serial ci)
             → Stk a₀ M (stkW θ pend ++ base) m
             → NOut cd e₀ m popC nodeC vp θ ts A a₀ M (stkW θ (pushK kidsQ pend) ++ base) ci lw
    node-own ci {cd} popC nodeC b1 b2 e₀ m {ts} {A} θ {a₀} {M} pend base kidsQ vp {lw}
             O1 ex el KA hp offP fr0 bs0 S = record
      { N = NN ; e′ = e₅ ; m′ = m₅ ; run = RUN ; xE = XE ; accE = ACC ; lE = LE ; keepE = KEEP ; stk = STK
      ; hpW = HPW ; hpO = HPO ; log = LOG ; tr = TR }
      where
        e₁ : Env
        e₁ = TsOut.e′ O1
        m₁ : Mem
        m₁ = TsOut.m′ O1
        K1 : Kept m m₁
        K1 = TsOut.kept O1
        ex₁ : e₁ x ≡ just (cellPtr ci)
        ex₁ = trans (TsOut.keepE O1 x xlt x≢acc) ex
        el₁ : e₁ l ≡ just lw
        el₁ = trans (TsOut.keepE O1 l llt l≢acc) el
        S1 : Stk a₀ M (stkW θ pend ++ base) m₁
        S1 = stk-same S (Kept.k-al K1) (TsOut.stk O1) (Kept.k-hlt K1)
        ka : ∀ {qs′ ks′} → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs′ ks′ → KidsAt (LocState.heapMem (Mem.loc m₁)) ci θ wC qs′ ks′
        ka Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.ka[] = Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.ka[]
        ka (Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.ka∷ h K) = Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.ka∷ (trans (Kept.k-heap K1 _) h) (ka K)
        O2 : PzOut frm bl st x wC qs stepO e₁ m₁ a₀ M θ kidsQ pend base
        O2 = pushes-run frm bl st x wC ci θ qs kidsQ stepO e₁ pend base m₁ ex₁ (ka KA) S1
        m₂ : Mem
        m₂ = PzOut.m′ O2
        w : W
        w = treeW θ vp
        hm₂ : LocState.halted (Mem.loc m₂) ≡ false
        hm₂ = Stk.hlt (PzOut.stk O2)
        AL2 = Stk.al (PzOut.stk O2)
        IB = inb (Mem.alloc m₂) ci cellLink (trans (cong (λ a → AllocState.freed a (serial ci)) AL2) fr0)
                 (subst (λ a → 0 < AllocState.block-size a (serial ci)) (sym AL2) (subst (0 <_) (sym (size-enterN (Data.List.length (stkW θ (pushK kidsQ pend) ++ base)) a₀ (serial ci))) bs0))
        -- the link stored, the node the one met before
        m₃ : Mem
        m₃ = stM m₂ (cellPtr ci) lw (cellLoc ci cellLink)
        e₄ : Env
        e₄ = set e₁ l (cellPtr ci)
        ex₄ : e₄ x ≡ just (cellPtr ci)
        ex₄ = trans (set-miss e₁ l (cellPtr ci) x (λ q → l≢x (sym q))) ex₁
        off≢ : ¬ cellLoc ci cellLink ≡ cellLoc ci (cellOff wC p)
        off≢ q = Data.Nat.Properties.<⇒≢ (s≤s z≤n) (trans (cong HeapLocation.heap-offset q) offP)
        hp₃ : LocState.heapMem (Mem.loc m₃) (cellLoc ci (cellOff wC p)) ≡ just w
        hp₃ = trans (wh-miss (LocState.heapMem (Mem.loc m₂)) (cellLoc ci cellLink) lw (cellLoc ci (cellOff wC p)) off≢)
                    (trans (Same.s-heap (PzOut.same O2) _) (trans (Kept.k-heap K1 _) hp))
        e₅ : Env
        e₅ = set e₄ x w
        m₅ : Mem
        m₅ = ldM m₃ (cellPtr ci) w
        σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ : VState
        σ₀ = vstate frm bl cd e₀ m st
        σ₁ = vstate frm bl (pzC x wC qs stepO) e₁ m₁ st
        σ₂ = vstate frm bl stepO e₁ m₂ st
        σ₃ = vstate frm bl (vmov l x ⨾ vld x x (cellOff wC p) ⨾ brt x pL [] hL []) e₁ m₃ st
        σ₄ = vstate frm bl (vld x x (cellOff wC p) ⨾ brt x pL [] hL []) e₄ m₃ st
        σ₅ = vstate frm bl (brt x pL [] hL []) e₅ m₅ st
        σ₆ = vstate frm bl (if isNil vp then popC else nodeC) e₅ m₅ st
        L3 : stepS P σ₂ ≡ σ₃
        L3 = st-step frm bl (vmov l x ⨾ vld x x (cellOff wC p) ⨾ brt x pL [] hL []) st x cellLink l ci e₁ m₂ ex₁ el₁ IB hm₂
        L4 : stepS P σ₃ ≡ σ₄
        L4 = mov-step frm bl (vld x x (cellOff wC p) ⨾ brt x pL [] hL []) st l x e₁ m₃ ex₁ hm₂
        L5 : stepS P σ₄ ≡ σ₅
        L5 = ld-step frm bl (brt x pL [] hL []) st x x (cellOff wC p) ci e₄ m₃ ex₄ hp₃ hm₂
        jmp-if : ∀ b → (if b then jumpS σ₅ pL [] else jumpS σ₅ hL []) ≡ vstate frm bl (if b then popC else nodeC) e₅ m₅ st
        jmp-if true  = jump-eq σ₅ pL [] b2 refl
        jmp-if false = jump-eq σ₅ hL [] b1 refl
        L6 : stepS P σ₅ ≡ σ₆
        L6 = trans (brt-step frm bl st x pL [] hL [] e₅ m₅ (set-hit e₄ x w) (tag-tree θ vp) hm₂) (jmp-if (isNil vp))
        R1 : stepsS P (TsOut.N O1) σ₀ ≡ σ₁
        R1 = trans (TsOut.run O1) (cong (λ cd₀ → vstate frm bl cd₀ e₁ m₁ st) (tail-eq qs))
        R3 : stepsS P 4 σ₂ ≡ σ₆
        R3 = step+ 3 σ₂ σ₃ L3 (step+ 2 σ₃ σ₄ L4 (step+ 1 σ₄ σ₅ L5 (step+ 0 σ₅ σ₆ L6 refl)))
        T3 : Tr 4 σ₂
        T3 = tr-step (λ _ → Data.Unit.Base.tt) (subst (Tr 3) (sym L3)
               (tr-step (λ _ → Data.Unit.Base.tt) (subst (Tr 2) (sym L4)
                 (tr-step (λ _ → res-at σ₄ refl (resL {e₄} {m₃} {x} {cellOff wC p} (brt x pL [] hL []) (load-ok e₄ m₃ x ci (cellOff wC p) ex₄ hp₃)))
                   (subst (Tr 1) (sym L5) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ())))))))
        NN : ℕ
        NN = TsOut.N O1 + (PzOut.N O2 + 4)
        RUN : stepsS P NN σ₀ ≡ σ₆
        RUN = steps-∘ (TsOut.N O1) (PzOut.N O2 + 4) σ₀ σ₁ σ₆ R1 (steps-∘ (PzOut.N O2) 4 σ₁ σ₂ σ₆ (PzOut.run O2) R3)
        XE : e₅ x ≡ just (treeW θ vp)
        XE = set-hit e₄ x w
        ACC : Ac (accT ts A) e₅
        ACC = ac-x e₄ w (ac-l e₁ (cellPtr ci) (TsOut.hold O1))
        LE : e₅ l ≡ just (cellPtr ci)
        LE = trans (set-miss e₄ x w l l≢x) (set-hit e₁ l (cellPtr ci))
        KEEP : ∀ y → y < flds → ¬ y ≡ acc → ¬ y ≡ x → ¬ y ≡ l → e₅ y ≡ e₀ y
        KEEP y lt na nx nl = trans (set-miss e₄ x w y nx) (trans (set-miss e₁ l (cellPtr ci) y nl) (TsOut.keepE O1 y lt na))
        STK : Stk a₀ M (stkW θ (pushK kidsQ pend) ++ base) m₅
        STK = stk-same (PzOut.stk O2) refl (λ _ _ → refl) hm₂
        HPW : LocState.heapMem (Mem.loc m₅) (cellLoc ci cellLink) ≡ just lw
        HPW = wh-hit (LocState.heapMem (Mem.loc m₂)) (cellLoc ci cellLink) lw
        HPO : ∀ hl → ¬ cellLoc ci cellLink ≡ hl → LocState.heapMem (Mem.loc m₅) hl ≡ LocState.heapMem (Mem.loc m) hl
        HPO hl ne = trans (wh-miss (LocState.heapMem (Mem.loc m₂)) (cellLoc ci cellLink) lw hl ne)
                          (trans (Same.s-heap (PzOut.same O2) hl) (Kept.k-heap K1 hl))
        LOG : LocState.ev-log (Mem.loc m₅) ≡ LocState.ev-log (Mem.loc m)
        LOG = trans (Same.s-log (PzOut.same O2)) (Kept.k-log K1)
        TR : Tr NN σ₀
        TR = tr-+ (TsOut.tr O1) (subst (Tr (PzOut.N O2 + 4)) (sym R1) (tr-+ (PzOut.tr O2) (subst (Tr 4) (sym (PzOut.run O2)) T3)))
