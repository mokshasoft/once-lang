-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.NodeLent — plan 0.159, the other tree walks W6: ★ THE LENT WALK'S NODE BLOCK RUN.
-- Block 1 of the lent tree sum (`Lowering.TreeSumCode own = false`): the node's terms added into the sum
-- (`TermsRun.terms-run`), its waiting children pushed (`Pushes.pushes-run`), the first child loaded into `x`, the
-- branch: to the pop block where the child is nil, back to the node block where it is a node (`node-lent`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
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
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Arm.TreeWalk.NodeLent (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Sig; LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; brt; vpushz; vpop; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.TreeWalk.Value fmt ans bw using (Vals)
open import Once.LinCore.VCode.Arm.TreeWalk.TermsRun fmt ans bw using (accT; module TS)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.TermRun
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Sunk

module NL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets; popM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; jumpS; blockAt)
  open FlatMachine {FS} using (tag-test)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; ld-step; ldM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; module Kept; brt-step; jump-eq; step+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; Same; module Same; same-trans; stk-pop; out-pop; same-pop; pop-step)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (stk-same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW; isNil; pushK; stkW; pzC; KidsAt; PzOut; module PzOut; pushes-run)
  open Once.LinCore.VCode.Arm.TreeWalk.TermRun.TM fmt ans bw {FS} U ncty wordOf ldConst fr P using (OwnF)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+; tr-step; steps-+; res-at)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (load-ok)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr P using (resL)
  open TS {FS} U ncty wordOf ldConst fr P using (module Terms; module Out)
  open Lowering U ncty using (module TreeSumCode; module TreeNames; module TreeRead; cellOff; noLeaf)

  -- the tag test of a tree's word: whether it is nil
  tag-tree : ∀ θ (v : MV T) → tag-test (just (treeW θ v)) ≡ just (isNil v)
  tag-tree θ (mmu i (minl _)) = refl
  tag-tree θ (mmu i (minr _)) = refl

  -- two runs, one after the other (over state variables: no machine step unfolded to compare them)
  steps-∘ : ∀ a b (σ τ υ : VState) → stepsS P a σ ≡ τ → stepsS P b τ ≡ υ → stepsS P (a + b) σ ≡ υ
  steps-∘ a b σ τ υ p q = trans (steps-+ a b σ) (trans (cong (stepsS P b) p) q)

  kept-same : ∀ {m m′} → Kept m m′ → Same m m′
  kept-same K = record { s-heap = Kept.k-heap K ; s-log = Kept.k-log K }

  -- ★ THE POP BLOCK (`vpop x ⨾ brt x 3 [] 1 []`): the top word into `x`, to the end block at the null, to the node
  -- block at a node
  -- (the pop block at any head label `hL`: a walk at a base label, `TreeRead.D′`)
  pop-runH : ∀ frm bl st x (endL hL : ℕ) (endC nodeC : VCode ℕ) → blockAt bl endL ≡ just (vblock [] endC) → blockAt bl hL ≡ just (vblock [] nodeC)
          → ∀ (e : Env) m {a₀ M w rs z} → Stk a₀ M (w ∷ rs) m → tag-test (just w) ≡ just z
          → (stepsS P 2 (vstate frm bl (vpop x ⨾ brt x endL [] hL []) e m st) ≡ vstate frm bl (if z then endC else nodeC) (set e x w) (popM m) st)
            × Stk a₀ M rs (popM m) × Same m (popM m) × Tr 2 (vstate frm bl (vpop x ⨾ brt x endL [] hL []) e m st)
  pop-runH frm bl st x endL hL endC nodeC b3 b1 e m {a₀} {M} {w} {rs} {z} S tz =
    step+ 1 σ₀ σ₁ L (step+ 0 σ₁ σ₂ (trans (brt-step frm bl st x endL [] hL [] e₁ m₁ (set-hit e x w) tz (Stk.hlt S₁)) (jmp z)) refl)
    , S₁ , same-pop m S
    , tr-step (λ _ → Data.Unit.Base.tt) (subst (Tr 1) (sym L) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ())))
    where
      m₁ : Mem
      m₁ = popM m
      e₁ : Env
      e₁ = set e x w
      S₁ : Stk a₀ M rs m₁
      S₁ = stk-pop m S
      σ₀ σ₁ σ₂ : VState
      σ₀ = vstate frm bl (vpop x ⨾ brt x endL [] hL []) e m st
      σ₁ = vstate frm bl (brt x endL [] hL []) e₁ m₁ st
      σ₂ = vstate frm bl (if z then endC else nodeC) e₁ m₁ st
      L : stepS P σ₀ ≡ σ₁
      L = trans (pop-step frm bl (brt x endL [] hL []) st x e m (Stk.hlt S)) (cong (λ v → vstate frm bl (brt x endL [] hL []) (set e x v) m₁ st) (out-pop m S))
      jmp : ∀ b → (if b then jumpS σ₁ endL [] else jumpS σ₁ hL []) ≡ vstate frm bl (if b then endC else nodeC) e₁ m₁ st
      jmp true  = jump-eq σ₁ endL [] b3 refl
      jmp false = jump-eq σ₁ hL [] b1 refl

  pop-runL : ∀ frm bl st x (endL : ℕ) (endC nodeC : VCode ℕ) → blockAt bl endL ≡ just (vblock [] endC) → blockAt bl 1 ≡ just (vblock [] nodeC)
          → ∀ (e : Env) m {a₀ M w rs z} → Stk a₀ M (w ∷ rs) m → tag-test (just w) ≡ just z
          → (stepsS P 2 (vstate frm bl (vpop x ⨾ brt x endL [] 1 []) e m st) ≡ vstate frm bl (if z then endC else nodeC) (set e x w) (popM m) st)
            × Stk a₀ M rs (popM m) × Same m (popM m) × Tr 2 (vstate frm bl (vpop x ⨾ brt x endL [] 1 []) e m st)
  pop-runL frm bl st x endL = pop-runH frm bl st x endL 1

  pop-run : ∀ frm bl st x (endC nodeC : VCode ℕ) → blockAt bl 3 ≡ just (vblock [] endC) → blockAt bl 1 ≡ just (vblock [] nodeC)
          → ∀ (e : Env) m {a₀ M w rs z} → Stk a₀ M (w ∷ rs) m → tag-test (just w) ≡ just z
          → (stepsS P 2 (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st) ≡ vstate frm bl (if z then endC else nodeC) (set e x w) (popM m) st)
            × Stk a₀ M rs (popM m) × Same m (popM m) × Tr 2 (vstate frm bl (vpop x ⨾ brt x 3 [] 1 []) e m st)
  pop-run frm bl st x = pop-runL frm bl st x 3

  module Node (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp)
              (x wC p : ℕ) (qs : List ℕ) (add : Sig) (addA : isAdd add ≡ true) (n : ℕ) (ks : List ℕ) where
    open TreeNames x using (acc; flds)
    module R = TreeRead false x wC p qs [] noLeaf (acc ∷ [])
    open TreeSumCode false x wC p qs add using (terms)

    -- the node block's tail: the waiting children's pushes, then the first child's load and the branch
    stepL : VCode ℕ
    stepL = vld x x (cellOff wC p) ⨾ brt x 2 [] 1 []

    tail-eq : ∀ qs′ → R.D.inLines wC qs′ ≡ pzC x wC qs′ stepL
    tail-eq []        = refl
    tail-eq (q ∷ qs′) = cong (vpushz x (cellOff wC q) ⨾_) (tail-eq qs′)

    -- ★ what the node block's run gives
    record NOut (cd : VCode ℕ) (e₀ : Env) (m₀ : Mem) (popC nodeC : VCode ℕ) (vp : MV T) (θ : Id → ℕ) (ts : List ⟦ int ⟧b) (A : ⟦ int ⟧b)
                (a₀ : AllocState {FS}) (M : ℕ → Bool) (rs : List W) : Set where
      field
        N    : ℕ
        e′   : Env
        m′   : Mem
        run  : stepsS P N (vstate frm bl cd e₀ m₀ st) ≡ vstate frm bl (if isNil vp then popC else nodeC) e′ m′ st
        xE   : e′ x ≡ just (treeW θ vp)
        accE : e′ acc ≡ just (wordOf {int} (accT ts A))
        keepE : ∀ y → y < flds → ¬ y ≡ acc → ¬ y ≡ x → e′ y ≡ e₀ y
        stk  : Stk a₀ M rs m′
        same : Same m₀ m′
        tr   : Tr N (vstate frm bl cd e₀ m₀ st)

    -- (x is not the sum)
    x≢acc : ¬ x ≡ acc
    x≢acc q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    xlt : x < flds
    xlt = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n<1+n x) (Data.Nat.Properties.m≤n+m (suc x) 5)

    -- ★★ THE NODE BLOCK'S RUN
    node-lent : ∀ (ci : Id) (H : ℕ → W) (ss : Syms) (sym-ok : ∀ {k b h} → (k , (b , h)) ∈ ss → OwnF ks n k → H k ≡ wordOf {b} h)
              → ∀ es {ts} → Vals (σS ss) es ts → all (own ks n) es ≡ true → all plainE es ≡ true
              → ∀ c {cd c″} → terms es c (λ _ → R.D.nextC) ≡ just (cd , c″) → flds + n ≤ c
              → ∀ (popC nodeC : VCode ℕ) → blockAt bl 1 ≡ just (vblock [] nodeC) → blockAt bl 2 ≡ just (vblock [] popC)
              → ∀ (e₀ : Env) m {A} θ {a₀ M} pend base kidsQ vp → e₀ x ≡ just (cellPtr ci) → e₀ acc ≡ just (wordOf {int} A)
              → (∀ {j} → OwnF ks n j → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j)) ≡ just (H j))
              → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs kidsQ
              → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC p)) ≡ just (treeW θ vp)
              → Stk a₀ M (stkW θ pend ++ base) m
              → NOut cd e₀ m popC nodeC vp θ ts A a₀ M (stkW θ (pushK kidsQ pend) ++ base)
    node-lent ci H ss sym-ok es {ts} V ow pl c {cd} {c″} tcE flc popC nodeC b1 b2 e₀ m {A} θ {a₀} {M} pend base kidsQ vp ex ea hO KA hp S = record
      { N = NN ; e′ = e₃ ; m′ = m₃ ; run = RUN ; xE = XE ; accE = ACC ; keepE = KEEP ; stk = STK ; same = SAME ; tr = TR }
      where
        open Terms lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) frm bl st false x wC p qs add addA n ks ci H using (terms-run)
        open Out frm bl st x using (TsOut; module TsOut; AccH)
        O1 : TsOut cd R.D.nextC e₀ m (AccH (accT ts A))
        O1 = terms-run ss sym-ok es V ow pl c (λ _ → R.D.nextC) tcE flc e₀ m ex ea hO (Stk.hlt S)
        e₁ : Env
        e₁ = TsOut.e′ O1
        m₁ : Mem
        m₁ = TsOut.m′ O1
        K1 : Kept m m₁
        K1 = TsOut.kept O1
        ex₁ : e₁ x ≡ just (cellPtr ci)
        ex₁ = trans (TsOut.keepE O1 x xlt x≢acc) ex
        S1 : Stk a₀ M (stkW θ pend ++ base) m₁
        S1 = stk-same S (Kept.k-al K1) (TsOut.stk O1) (Kept.k-hlt K1)
        ka : ∀ {qs′ ks′} → KidsAt (LocState.heapMem (Mem.loc m)) ci θ wC qs′ ks′ → KidsAt (LocState.heapMem (Mem.loc m₁)) ci θ wC qs′ ks′
        ka Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.ka[] = Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.ka[]
        ka (Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.ka∷ h K) = Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.ka∷ (trans (Kept.k-heap K1 _) h) (ka K)
        O2 : PzOut frm bl st x wC qs stepL e₁ m₁ a₀ M θ kidsQ pend base
        O2 = pushes-run frm bl st x wC ci θ qs kidsQ stepL e₁ pend base m₁ ex₁ (ka KA) S1
        m₂ : Mem
        m₂ = PzOut.m′ O2
        w : W
        w = treeW θ vp
        hp₂ : LocState.heapMem (Mem.loc m₂) (cellLoc ci (cellOff wC p)) ≡ just w
        hp₂ = trans (Same.s-heap (PzOut.same O2) _) (trans (Kept.k-heap K1 _) hp)
        hm₂ : LocState.halted (Mem.loc m₂) ≡ false
        hm₂ = Stk.hlt (PzOut.stk O2)
        σ₂ : VState
        σ₂ = vstate frm bl stepL e₁ m₂ st
        e₃ : Env
        e₃ = set e₁ x w
        m₃ : Mem
        m₃ = ldM m₂ (cellPtr ci) w
        hm₃ : LocState.halted (Mem.loc m₃) ≡ false
        hm₃ = hm₂
        σ₃ : VState
        σ₃ = vstate frm bl (brt x 2 [] 1 []) e₃ m₃ st
        L3 : stepS P σ₂ ≡ σ₃
        L3 = ld-step frm bl (brt x 2 [] 1 []) st x x (cellOff wC p) ci e₁ m₂ ex₁ hp₂ hm₂
        jmp-if : ∀ b → (if b then jumpS σ₃ 2 [] else jumpS σ₃ 1 []) ≡ vstate frm bl (if b then popC else nodeC) e₃ m₃ st
        jmp-if true  = jump-eq σ₃ 2 [] b2 refl
        jmp-if false = jump-eq σ₃ 1 [] b1 refl
        σ₀ : VState
        σ₀ = vstate frm bl cd e₀ m st
        σ₁ : VState
        σ₁ = vstate frm bl (pzC x wC qs stepL) e₁ m₁ st
        R1 : stepsS P (TsOut.N O1) σ₀ ≡ σ₁
        R1 = trans (TsOut.run O1) (cong (λ cd₀ → vstate frm bl cd₀ e₁ m₁ st) (tail-eq qs))
        σ₄ : VState
        σ₄ = vstate frm bl (if isNil vp then popC else nodeC) e₃ m₃ st
        R3 : stepsS P 2 σ₂ ≡ σ₄
        R3 = step+ 1 σ₂ σ₃ L3 (step+ 0 σ₃ σ₄ (trans (brt-step frm bl st x 2 [] 1 [] e₃ m₃ (set-hit e₁ x w) (tag-tree θ vp) hm₃) (jmp-if (isNil vp))) refl)
        T3 : Tr 2 σ₂
        T3 = tr-step (λ _ → res-at σ₂ refl (resL {e₁} {m₂} {x} {cellOff wC p} (brt x 2 [] 1 []) (load-ok e₁ m₂ x ci (cellOff wC p) ex₁ hp₂)))
                     (subst (Tr 1) (sym L3) (tr-step (λ _ → Data.Unit.Base.tt) (λ _ ())))
        NN : ℕ
        NN = TsOut.N O1 + (PzOut.N O2 + 2)
        RUN : stepsS P NN σ₀ ≡ σ₄
        RUN = steps-∘ (TsOut.N O1) (PzOut.N O2 + 2) σ₀ σ₁ σ₄ R1 (steps-∘ (PzOut.N O2) 2 σ₁ σ₂ σ₄ (PzOut.run O2) R3)
        XE : e₃ x ≡ just (treeW θ vp)
        XE = set-hit e₁ x w
        ACC : e₃ acc ≡ just (wordOf {int} (accT ts A))
        ACC = trans (set-miss e₁ x w acc (λ q → x≢acc (sym q))) (TsOut.hold O1)
        KEEP : ∀ y → y < flds → ¬ y ≡ acc → ¬ y ≡ x → e₃ y ≡ e₀ y
        KEEP y lt na nx = trans (set-miss e₁ x w y nx) (TsOut.keepE O1 y lt na)
        STK : Stk a₀ M (stkW θ (pushK kidsQ pend) ++ base) m₃
        STK = stk-same (PzOut.stk O2) refl (λ _ _ → refl) hm₃
        SAME : Same m m₃
        SAME = same-trans (kept-same K1) (same-trans (PzOut.same O2) (record { s-heap = λ _ → refl ; s-log = refl }))
        TR : Tr NN σ₀
        TR = tr-+ (TsOut.tr O1) (subst (Tr (PzOut.N O2 + 2)) (sym R1) (tr-+ (PzOut.tr O2) (subst (Tr 2) (sym (PzOut.run O2)) T3)))
