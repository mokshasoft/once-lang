-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FnOwn — plan 0.159, the other tree walks W7: ★★ THE OWNED TREE SUM'S BODY, run end to
-- end: the sum's start, the root's word kept under the walk's stop (`vpush x ⨾ vtag l null ⨾ vpush l`, block 0), the
-- walk (`LoopOwn.LO.Loop.run-tree`: each node met linked to the one before), the stop popped, the root's word popped into
-- `r`, the chain from the last met (`l`) to the root freed (`vfreec l r wC`, `Free.FR.freeLnk`), the sum returned: the
-- tree's cells freed, every other word as the call found it (`ChainFree.CF.freed-walk`). As `FnLent.FL.Fn.lent-body`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Integer.Base using (+_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-sym; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Relation.Nullary using (¬_)
open import Algebra.Bundles using (CommutativeMonoid)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; SV-Tag)

module Once.LinCore.VCode.Arm.TreeWalk.FnOwn (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Bt; Kone; _⊕f_; Sig; lit)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; wsz; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vlit; vtag; vpush; vpop; vfreec; jmp; brt; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (module CS)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (own)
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
import Once.LinCore.VCode.Arm.TreeWalk.LoopOwn
import Once.LinCore.VCode.Arm.TreeWalk.FnWalk
import Once.LinCore.VCode.Arm.TreeWalk.TermsRun
import Once.LinCore.VCode.Arm.TreeWalk.Free
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.CCC.Codegen.AllocExpandChain
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; module VS)
import Once.LinCore.VCode.Arm.TreeWalk.Call
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Trace.Residue

private
  module M = CommutativeMonoid (wordMonoid plus)

  -- two words in range, the same in range: the same
  exact : ∀ {a b : Word} → norm a ≡ a → norm b ≡ b → norm a ≡ norm b → a ≡ b
  exact na nb e = trans (sym na) (trans e nb)

module FO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; popM; pushM; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (place)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; lit-step; tag-step; outM; tagM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Freed; Cells; module Cells; brt-step; jump-eq; jmp-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; OpC)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (Stk; module Stk; stk-push; stk-pop; out-pop; pop-step; same-pop; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step; stk-same)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.TreeWalk.Call.TWC fmt ans bw {FS} U ncty wordOf ldConst fr P using (BodyRun)
  open Once.LinCore.VCode.Arm.TreeWalk.Free.FR fmt ans bw {FS} U ncty wordOf ldConst fr P using (freeLnk)
  open Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF fmt ans bw {FS} U ncty wordOf ldConst fr P using (ser-map; cs-tids; cells-↭; freed-walk)
  open VS {FS} U wordOf using (LW; Chain; ends)
  open Once.CCC.Codegen.AllocExpandChain {FS} using (Lnk; lnk-frame)
  open Lowering U ncty using (module TreeSumCode; module TreeNames; cellOff)
  open CS U ncty using (sumF)

  open Once.LinCore.VCode.Arm.TreeWalk.FnWalk.FW fmt ans bw {FS} U ncty wordOf ldConst fr P using (EntryRun; module Walk)

  -- ★★ THE OWNED TREE SUM'S BODY: the owned walk at the accumulator, its terms added in, its entry the literal 0
  module Fn (lok : LitOK) (oV : OpC) {G : LF} (fG : Flat G) {s : Sig} {es : List SV} (SS : SM.SumSem fG es)
            (owns : all (own (kidsOf G 0) (proj₂ (layIn G 0))) es ≡ true) (addA : isAdd s ≡ true) (plE : all plainE es ≡ true)
            (x wC p : ℕ) (qs : List ℕ) (kE : p ∷ qs ≡ kidsOf G 0) (nE : proj₂ (layIn G 0) ≡ wC)
            (wlen : wsz (LF∙ G (μt (Kone ⊕f G))) ≡ wC) (offP : cellOff wC p ≡ suc p) (nodeC : VCode ℕ) {c″ : ℕ}
            (tcE : TreeSumCode.terms true x wC p qs s es (TreeNames.flds x + wC) (λ _ → TreeSumCode.D.nextC true x wC p qs s)
                   ≡ just (nodeC , c″))
            (j : ℕ) (ps : List ℕ) (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe W) (al₀ : AllocState {FS})
            (st : List Susp) (a₀ : AllocState {FS}) (M₀ : ℕ → Bool)
            (live : ∀ y → AllocState.freed al₀ y ≡ false → M₀ y ≡ false)
            (size : ∀ y → AllocState.block-size a₀ y ≡ AllocState.block-size al₀ y)
            (csK : ∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.SumSem.kidsN SS pv nv)) where
    open TreeNames x using (acc; t; l; r)
    open SlotsOf {G} using (T)
    open SM.SumSem SS using (ansW)
    open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG (SM.layerOf fG SS) using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)

    F : VFun ℕ
    F = sumF true x wC p qs s j ps nodeC c″

    frm : ℕ
    frm = fr F

    bl : List (VBlock ℕ)
    bl = VFun.blocks F

    endC : VCode ℕ
    endC = vpop r ⨾ vfreec l r wC ⨾ ret (acc ∷ [])

    b0 : blockAt bl 0 ≡ just (vblock [] (vpush x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp 1 []))
    b0 = refl
    b1 : blockAt bl 1 ≡ just (vblock [] nodeC)
    b1 = refl
    b2 : blockAt bl 2 ≡ just (vblock [] (vpop x ⨾ brt x 3 [] 1 []))
    b2 = refl
    b3 : blockAt bl 3 ≡ just (vblock [] endC)
    b3 = refl
    b4 : blockAt bl 4 ≡ just (vblock [] (ret (acc ∷ [])))
    b4 = refl

    -- the sum's carried part, the accumulator, kept off it; its node's terms' run
    open Once.LinCore.VCode.Arm.TreeWalk.TermsRun.TS.Out fmt ans bw {FS} U ncty wordOf ldConst fr P frm bl st x using (AccH)

    acc-set : ∀ {A} e y w → ¬ y ≡ acc → AccH A e → AccH A (set e y w)
    acc-set e y w ne h = trans (set-miss e y w acc (λ q → ne (sym q))) h

    sum-terms : Once.LinCore.VCode.Arm.TreeWalk.LoopOwn.LO.TsRun fmt ans bw {FS} U ncty wordOf ldConst fr P {G} es x wC p qs frm bl st nodeC AccH 0
    sum-terms ci H ss sym-ok {ts} V e₀ m {A} ex ea hO hm =
      Once.LinCore.VCode.Arm.TreeWalk.TermsRun.TS.Terms.terms-run fmt ans bw {FS} U ncty wordOf ldConst fr P lok (λ {s′} {x′} {y₀} → oV {s′} {x′} {y₀})
        frm bl st true x wC p qs s addA (proj₂ (layIn G 0)) (kidsOf G 0) ci H ss sym-ok es {ts} V owns plE (TreeNames.flds x + wC)
        (λ _ → TreeSumCode.D.nextC true x wC p qs s) tcE
        (subst (λ k → TreeNames.flds x + k Data.Nat.≤ TreeNames.flds x + wC) (sym nE) Data.Nat.Properties.≤-refl) e₀ m {A} ex ea hO hm

    A₀ : Word
    A₀ = lit {int} (+ 0)

    -- the sum's entry: the literal 0 into the accumulator
    sum-entry : EntryRun F st x a₀ M₀ AccH A₀
    sum-entry eP mE S =
      1 , set eP acc (wordOf {int} A₀) , outM mE (wordOf {int} A₀) , step+ 0 σ₀ σ₁ L1 refl , tr-step {σ = σ₀} (λ _ → tt) tr-0
      , (λ y ne → set-miss eP acc _ y ne) , set-hit eP acc (wordOf {int} A₀) , record { al = Stk.al S ; sf = tt ; hlt = Stk.hlt S }
      , (λ _ → refl) , refl , refl
      where
        σ₀ σ₁ : VState
        σ₀ = vstate frm bl (VFun.entry F) eP mE st
        σ₁ = vstate frm bl (brt x 4 [] 0 []) (set eP acc (wordOf {int} A₀)) (outM mE (wordOf {int} A₀)) st
        L1 : stepS P σ₀ ≡ σ₁
        L1 = lit-step frm bl (brt x 4 [] 0 []) st acc (+ 0) eP mE (Stk.hlt S) (lok (+ 0) mE (Stk.hlt S))

    open Walk fG SS x wC p qs kE nE wlen offP F nodeC (acc ∷ []) b0 b1 b2 b3 b4 θ hp₀ al₀ st a₀ M₀ live size csK AccH acc-set sum-terms sum-entry
      using (walk-body)

    own-body : ∀ (vn : MV T × ℕ) → TV θ hp₀ al₀ vn → ∀ (eP : Env) mE → eP x ≡ just (treeW θ (proj₁ vn))
             → (∀ hl → LocState.heapMem (Mem.loc mE) hl ≡ hp₀ hl) → Stk a₀ M₀ [] mE → Mem.alloc mE ≡ record a₀ { freed = M₀ }
             → Cells wC (Mem.alloc mE) (map (place θ) (tids (proj₁ vn)))
             → BodyRun F acc st eP mE (wordOf {int} (ansW vn)) (map (place θ) (tids (proj₁ vn)))
    own-body = walk-body
