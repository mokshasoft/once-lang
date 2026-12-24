-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FnLent — plan 0.159, the other tree walks W6: ★★ THE LENT TREE SUM'S BODY RUN.
-- The lent tree sum's function (`CoverSum.CS.sumF false`), from its entry at a tree related at a fixed reader, to its
-- `ret (acc ∷ [])` with the tree's answer's word at `acc`, nothing freed (`Call.TWC.BodyRun`): the sum set to 0; at nil
-- the return; at a node the null pushed under the walk (block 0), the walk (`LoopLent.run-tree`), the null popped
-- (`NodeLent.pop-run`) and the return. The sum is the answer exactly: both are words in range (`NodeSum.ans-normed`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Integer.Base using (+_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; SV-Tag)

module Once.LinCore.VCode.Arm.TreeWalk.FnLent (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Bt; Kone; _⊕f_; Sig; lit)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vlit; vtag; vpush; vpop; jmp; brt; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (kidIdx; kidAdds; module CS)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (SumInv; module SumInv; module WS)
open import Once.LinCore.VCode.Arm.Monoid.WordOp (TargetNum.int-bits fmt) using (wordMonoid; norm-norm)
open import Once.Spec.Word using (module Width)
open Width (TargetNum.int-bits fmt) using (Word; _⊕_; norm)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWalk.LoopLent
import Once.LinCore.VCode.Arm.TreeWalk.LoopSum
import Once.LinCore.VCode.Arm.TreeWalk.Call
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

private
  module M = CommutativeMonoid (wordMonoid plus)

  -- two words in range, the same in range: the same
  exact : ∀ {a b : Word} → norm a ≡ a → norm b ≡ b → norm a ≡ norm b → a ≡ b
  exact na nb e = trans (sym na) (trans e nb)

module FL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; lit-step; tag-step; outM; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Freed; brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; module Stk; stk-push; Same; module Same; same-trans)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.TreeWalk.Call.TWC fmt ans bw {FS} U ncty wordOf ldConst fr P using (BodyRun)
  open Lowering U ncty using (module TreeSumCode; module TreeNames)
  open CS U ncty using (sumF)

  module Fn (lok : LitOK) (oV : OpC) {Γ} (ds : Defs Γ) {E : LTy} {G : LF} (pa : SrcPath)
            (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)) (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true)
            {z c : SV} (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
            (nodeT : normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c) (e : MV E)
            {s : Sig} {es : List SV} (SI : SumInv (kidsOf G 0) (proj₂ (layIn G 0)) z c s es)
            (kidV : kidIdx (kidAdds (kidsOf G 0) c) ≡ just (kidsOf G 0)) (addA : isAdd s ≡ true) (plE : all plainE es ≡ true)
            (x wC p : ℕ) (qs : List ℕ) (kE : p ∷ qs ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
            (wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC) (nodeC : VCode ℕ) {c″ : ℕ}
            (tcE : TreeSumCode.terms false x wC p qs s es (TreeNames.flds x + wC) (λ _ → TreeSumCode.D.nextC false x wC p qs s)
                   ≡ just (nodeC , c″))
            (j : ℕ) (ps : List ℕ) (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS})
            (st : List Susp) (a₀ : AllocState {FS}) (M₀ : ℕ → Bool) where
    open TreeNames x using (acc; t)
    open WS ds pa alg fG kids nilS nodeT e using (T; ansF; ansW; ans-normed; nil-zero)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; isNil)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (tag-tree; steps-∘; pop-run)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG ansF (WS.cntF ds pa alg fG kids nilS nodeT e) e using (TV)

    F : VFun ℕ
    F = sumF false x wC p qs s j ps nodeC c″

    frm : ℕ
    frm = fr F

    bl : List (VBlock ℕ)
    bl = VFun.blocks F

    endC : VCode ℕ
    endC = ret (acc ∷ [])

    b0 : blockAt bl 0 ≡ just (vblock [] (vtag t nullTag ⨾ vpush t ⨾ jmp 1 []))
    b0 = refl
    b1 : blockAt bl 1 ≡ just (vblock [] nodeC)
    b1 = refl
    b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 3 [] 1 []))
    b2 = refl
    b3 : blockAt bl 3 ≡ just (vblock [] endC)
    b3 = refl
    b4 : blockAt bl 4 ≡ just (vblock [] endC)
    b4 = refl

    open Once.LinCore.VCode.Arm.TreeWalk.LoopLent.LL.Loop fmt ans bw {FS} U ncty wordOf ldConst fr P lok (λ {s′} {x′} {y₀} → oV {s′} {x′} {y₀})
           ds pa alg fG kids nilS nodeT e SI kidV addA plE x wC p qs kE nE wlen frm bl st nodeC endC tcE b1 b2 b3 θ hp₀ al₀ a₀ M₀
           using (run-tree; Out; module Out; HpE; popC)

    -- (x is not the sum)
    acc≢x : ¬ acc ≡ x
    acc≢x q = Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {3}))

    t≢acc : ¬ t ≡ acc
    t≢acc q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.n<1+n t)

    -- the sum's start: the literal 0
    A₀ : Word
    A₀ = lit {int} (+ 0)

    -- (the sum's start is the unit; over a variable, so no answer is computed to see it)
    id0 : ∀ a → norm (a ⊕ A₀) ≡ norm a
    id0 a = M.identityʳ a

    -- (a run and its trace met at the body's spelling of its start: over state variables, so no step is computed)
    run-at : ∀ {N : ℕ} (σ σ′ τ : VState) → σ ≡ σ′ → stepsS P N σ′ ≡ τ → stepsS P N σ ≡ τ
    run-at σ σ′ τ refl r = r

    tr-at : ∀ {N : ℕ} (σ σ′ : VState) → σ ≡ σ′ → Tr N σ′ → Tr N σ
    tr-at σ σ′ refl r = r

    -- ★★ THE BODY'S RUN
    lent-body : ∀ (vn : MV T × ℕ) → TV θ hp₀ al₀ vn → ∀ (eP : Env) mE → eP x ≡ just (treeW θ (proj₁ vn))
              → HpE mE → Stk a₀ M₀ [] mE → Mem.alloc mE ≡ record a₀ { freed = M₀ }
              → BodyRun F acc st eP mE (wordOf {int} (er (ansF e (proj₁ vn) (proj₂ vn)))) []
    lent-body (mmu i (minl mone) , n) tv eP mE ex hp S alE =
      2 , e₁ , m₁ , run-at {2} (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st) σ₀ (vstate frm bl endC e₁ m₁ st) refl R , trans (set-hit eP acc (wordOf {int} A₀)) (cong (λ a → just (wordOf {int} a)) (sym (nil-zero (SumInv.zero0 SI) i n)))
      , record { f-miss = λ _ _ → refl ; f-hit = λ _ () ; f-M = M₀ ; f-al = trans alE (cong (λ a → record a { freed = M₀ }) (sym alE))
               ; f-M-miss = λ y _ → cong (λ a → AllocState.freed a y) (sym alE) ; f-hlt = Stk.hlt S ; f-log = refl }
      , tr-at {2} (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st) σ₀ refl (tr-step (λ _ → tt) (subst (Tr 1) (sym L1) (tr-step (λ _ → tt) tr-0)))
      where
        e₁ : Env
        e₁ = set eP acc (wordOf {int} A₀)
        m₁ : Mem
        m₁ = outM mE (wordOf {int} A₀)
        σ₀ σ₁ : VState
        σ₀ = vstate frm bl (VFun.entry F) eP mE st
        σ₁ = vstate frm bl (brt x 4 [] 0 []) e₁ m₁ st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = lit-step frm bl (brt x 4 [] 0 []) st acc (+ 0) eP mE (Stk.hlt S) (lok (+ 0) mE (Stk.hlt S))
        R : stepsS P 2 σ₀ ≡ vstate frm bl endC e₁ m₁ st
        R = step+ 1 σ₀ σ₁ L1 (step+ 0 σ₁ _ (trans (brt-step frm bl st x 4 [] 0 [] e₁ m₁ (trans (set-miss eP acc _ x (λ q → acc≢x (sym q))) ex)
                                                        (tag-tree θ (mmu i (minl mone))) (Stk.hlt S))
                                                 (jump-eq σ₁ 4 [] b4 refl)) refl)
    lent-body (mmu i (minr pv) , n) tv eP mE ex hp S alE =
      NN , e₉ , m₉ , run-at {NN} (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st) σ₀ σ₇ refl RUN , ACC
      , record { f-miss = λ l _ → trans (Same.s-heap (proj₁ (proj₂ (proj₂ PR))) l) (trans (Out.hpE O l) (sym (hp l))) ; f-hit = λ _ () ; f-M = M₀
               ; f-al = trans (Stk.al S₉) (cong (λ a → record a { freed = M₀ }) (sym alE))
               ; f-M-miss = λ y _ → cong (λ a → AllocState.freed a y) (sym alE) ; f-hlt = Stk.hlt S₉
               ; f-log = trans (Same.s-log (proj₁ (proj₂ (proj₂ PR)))) (Same.s-log (Out.same O)) }
      , tr-at {NN} (vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE st) σ₀ refl TR
      where
        v : MV T
        v = mmu i (minr pv)
        e₁ : Env
        e₁ = set eP acc (wordOf {int} A₀)
        m₁ : Mem
        m₁ = outM mE (wordOf {int} A₀)
        e₃ : Env
        e₃ = set e₁ t (SV-Tag nullTag)
        m₃ : Mem
        m₃ = tagM m₁ nullTag
        m₄ : Mem
        m₄ = pushM (SV-Tag nullTag) m₃
        S₃ : Stk a₀ M₀ [] m₃
        S₃ = record { al = Stk.al S ; sf = tt ; hlt = Stk.hlt S }
        S₄ : Stk a₀ M₀ (SV-Tag nullTag ∷ []) m₄
        S₄ = stk-push (SV-Tag nullTag) S₃
        ex₃ : e₃ x ≡ just (treeW θ v)
        ex₃ = trans (set-miss e₁ t _ x (λ q → Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.m<n+m x (Data.Nat.Properties.0<1+n {2}))))
                    (trans (set-miss eP acc _ x (λ q → acc≢x (sym q))) ex)
        ea₃ : e₃ acc ≡ just (wordOf {int} A₀)
        ea₃ = trans (set-miss e₁ t _ acc (λ q → t≢acc (sym q))) (set-hit eP acc (wordOf {int} A₀))
        O : Out nodeC e₃ m₄ A₀ (ansW (v , n)) (SV-Tag nullTag ∷ [])
        O = run-tree (Once.LinCore.VCode.Arm.TreeWalk.LoopSum.LS.sz fmt ans bw {FS} U ncty wordOf ldConst fr P ds pa alg fG kids nilS nodeT e (SumInv.zero0 SI) v) (v , n) Data.Nat.Properties.≤-refl tv e₃ m₄ A₀ (SV-Tag nullTag ∷ []) ex₃ ea₃ (norm-norm 0) hp S₄
        PR = pop-run frm bl st x endC nodeC b3 b1 (Out.e′ O) (Out.m′ O) {a₀} {M₀} {SV-Tag nullTag} {[]} {true} (Out.stk O) refl
        e₉ : Env
        e₉ = set (Out.e′ O) x (SV-Tag nullTag)
        m₉ : Mem
        m₉ = popM (Out.m′ O)
        S₉ : Stk a₀ M₀ [] m₉
        S₉ = proj₁ (proj₂ PR)
        σ₀ σ₁ σ₂ σ₃ σ₄ σ₅ σ₆ : VState
        σ₀ = vstate frm bl (VFun.entry F) eP mE st
        σ₁ = vstate frm bl (brt x 4 [] 0 []) e₁ m₁ st
        σ₂ = vstate frm bl (vtag t nullTag ⨾ vpush t ⨾ jmp 1 []) e₁ m₁ st
        σ₃ = vstate frm bl (vpush t ⨾ jmp 1 []) e₃ m₃ st
        σ₄ = vstate frm bl (jmp 1 []) e₃ m₄ st
        σ₅ = vstate frm bl nodeC e₃ m₄ st
        σ₆ = vstate frm bl popC (Out.e′ O) (Out.m′ O) st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = lit-step frm bl (brt x 4 [] 0 []) st acc (+ 0) eP mE (Stk.hlt S) (lok (+ 0) mE (Stk.hlt S))
        L2 : stepS P σ₁ ≡ σ₂
        L2 = trans (brt-step frm bl st x 4 [] 0 [] e₁ m₁ (trans (set-miss eP acc _ x (λ q → acc≢x (sym q))) ex) (tag-tree θ v) (Stk.hlt S))
                   (jump-eq σ₁ 0 [] b0 refl)
        L3 : stepS P σ₂ ≡ σ₃
        L3 = tag-step frm bl (vpush t ⨾ jmp 1 []) st t nullTag e₁ m₁ (Stk.hlt S)
        L4 : stepS P σ₃ ≡ σ₄
        L4 = push-step frm bl (jmp 1 []) st t e₃ m₃ (set-hit e₁ t (SV-Tag nullTag)) (Stk.hlt S)
        L5 : stepS P σ₄ ≡ σ₅
        L5 = jmp-step frm bl st 1 [] e₃ m₄ b1 refl (Stk.hlt S₄)
        R5 : stepsS P 5 σ₀ ≡ σ₅
        R5 = step+ 4 σ₀ σ₁ L1 (step+ 3 σ₁ σ₂ L2 (step+ 2 σ₂ σ₃ L3 (step+ 1 σ₃ σ₄ L4 (step+ 0 σ₄ σ₅ L5 refl))))
        T5 : Tr 5 σ₀
        T5 = tr-step (λ _ → tt) (subst (Tr 4) (sym L1) (tr-step (λ _ → tt) (subst (Tr 3) (sym L2) (tr-step (λ _ → tt)
               (subst (Tr 2) (sym L3) (tr-step (λ _ → tt) (subst (Tr 1) (sym L4) (tr-step (λ _ → tt) tr-0))))))))
        NN : ℕ
        NN = 5 + (Out.N O + 2)
        σ₇ : VState
        σ₇ = vstate frm bl endC e₉ m₉ st
        RUN : stepsS P NN σ₀ ≡ σ₇
        RUN = steps-∘ 5 (Out.N O + 2) σ₀ σ₅ σ₇ R5 (steps-∘ (Out.N O) 2 σ₅ σ₆ σ₇ (Out.run O) (proj₁ PR))
        TR : Tr NN σ₀
        TR = tr-+ {5} {Out.N O + 2} {σ₀} T5 (subst (Tr (Out.N O + 2)) (sym R5)
               (tr-+ {Out.N O} {2} {σ₅} (Out.tr O) (subst (Tr 2) (sym (Out.run O)) (proj₂ (proj₂ (proj₂ PR))))))
        -- ★ the sum is the answer, exactly
        VAL : Out.A′ O ≡ er (ansF e v n)
        VAL = exact (Out.nrm O) (ans-normed SI v n) (M.trans (Out.val O) (id0 (ansW (v , n))))
        ACC : e₉ acc ≡ just (wordOf {int} (er (ansF e v n)))
        ACC = trans (set-miss (Out.e′ O) x _ acc acc≢x) (trans (Out.accE O) (cong (λ a → just (wordOf {int} a)) VAL))
