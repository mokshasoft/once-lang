-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.Ops — plan 0.159, the other tree walks W7: ★ A COVERED TREE SUM'S FUNCTION WRITES
-- ONLY THE UNIVERSE'S OPS (`Image.Ops.OpIn`), owned or lent, `Arm.ListMap.Ops.LO.map-arm`'s form: what
-- `Passes.OpsKept` narrows `Image.ProgramOps.ArmOps` by. Where the cover reads the key (`CoverSum.CS.CovT`) the key's
-- block is the tree sum's function (`BlockWalk.BW.block-walk`, `CoverSum.CS.block-walkB`); its one op-writing piece is
-- the node's terms' code (`TreeSumCode.terms`): each term's code (`svCE`, `RO.svCE-ok`) and the add. The terms are the
-- node's normal form's addends (`NodeSum.SumInv.esE`), the add its operation (`SumInv.addE`): ops of the algebra's code
-- (`AddInUniverse.nf-ops`), the add a machine op as it stands (`Add.AD.add-cmp`). No recursion is formed (its gate
-- shut), so nothing follows it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
open import Data.List using (List; []; _∷_; _++_; upTo; filterᵇ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; filter⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; map; is-just; is-nothing)
import Data.Maybe.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; if_then_else_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int)

module Once.LinCore.VCode.Arm.TreeWalk.Ops (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_; _⊗t_; shapeF; lentOn; One; Sig)
open import Once.LinCore.CoreOpt.Normalise fmt
  using (SV; normal; envOf; cap; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ;
         sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; addends; addOf; isKid; treeFold?; tsum)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; allK; module In)
open import Once.LinCore.Image.Machine fmt bw using (kfold; kbfold; bsig)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; walkOn; genOf; verdictOf; recOn; recGate)
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.EveryInstruction
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; _⨾_; vop)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (module CS; tf-sum; wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.NodeSum fmt ans bw using (SumInv; module SumInv; sum-inv)
import Once.LinCore.VCode.Arm.TreeWalk.BlockWalk
import Once.LinCore.VCode.Arm.TreeWalk.Add
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.VCode.Arm.Monoid.AddInUniverse
import Once.LinCore.VCode.Arm.Walk.Ops

module TO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Lowering U ncty using (blockFun; recMore; recFns; recFns-off; seqI; svCE; envF; readsF; module TreeSumCode; module TreeNames)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO fmt bw {FS} U ncty using (OpsV; OkM; svCE-ok)
  open Once.LinCore.VCode.Arm.Monoid.AddInUniverse.S fmt bw U kin using (OkV; RunOK; nf-ops; envOf-ok; ok-unit; ok-pair; ok-inr; ok-var)
  open Once.LinCore.VCode.Arm.Walk.Ops.WO fmt ans bw {FS} U ncty kin ldConst using (ok-opsV; seqI-ok)
  open Once.LinCore.VCode.Arm.TreeWalk.Add.AD fmt ans bw {FS} ldConst using (add-cmp)
  open CS U ncty using (CovT; module CovT; sumF; block-walkB)
  open Once.LinCore.VCode.Arm.TreeWalk.BlockWalk.BW fmt ans bw U ncty using (block-walk)
  open In U using (AIn)
  open Once.LinCore.VCode.Image.Ops fmt bw {FS} using (OpIn)
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)

  OI : VIns ℕ → Set
  OI = OpIn U

  private
    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  e = refl
    ∧-l false ()

    okv-of : ∀ {B} (m : Maybe (ℕ × SV)) {z} → RunOK m B → map proj₂ m ≡ just z → OkV z B
    okv-of nothing        o ()
    okv-of (just (_ , y)) o refl = o

  -- a flat layer's fields, read as variables: values of any type at their places
  lay-ok : ∀ {G X} → Flat G → ∀ n → OkV (proj₁ (layIn G n)) (LF∙ G X)
  lay-ok f-id n = ok-var
  lay-ok f-one n = ok-unit
  lay-ok f-b n = ok-var
  lay-ok (f-pair {A} fa fb) n = ok-pair (lay-ok fa n) (lay-ok fb (proj₂ (layIn A n)))

  lay-okS : ∀ {G X} → Flat G → ∀ n → OkV (proj₁ (layIn G n)) (LF∙ (shapeF G) X)
  lay-okS f-id n = ok-var
  lay-okS f-one n = ok-unit
  lay-okS f-b n = ok-var
  lay-okS (f-pair {A} fa fb) n = ok-pair (lay-okS fa n) (lay-okS fb (proj₂ (layIn A n)))

  -- ★ an add tree's addends: each of the universe's ops where the tree is
  addends-ok : ∀ v → OpsV v → All OpsV (addends v)
  addends-ok (sv-op s (sv-pair a b)) (m , oa , ob) = by (isAdd s) refl
    where
      by : ∀ t → isAdd s ≡ t → All OpsV (if t then addends a ++ addends b else sv-op s (sv-pair a b) ∷ [])
      by true  _ = ++⁺ (addends-ok a oa) (addends-ok b ob)
      by false _ = (m , oa , ob) ∷ []
  addends-ok sv-unit o = o ∷ []
  addends-ok (sv-pair _ _) o = o ∷ []
  addends-ok (sv-inl _) o = o ∷ []
  addends-ok (sv-inr _) o = o ∷ []
  addends-ok (sv-var _) o = o ∷ []
  addends-ok sv-hidden o = o ∷ []
  addends-ok (sv-lit _) o = o ∷ []
  addends-ok (sv-lam1 _ _ _) o = o ∷ []
  addends-ok (sv-lamω _ _ _) o = o ∷ []
  addends-ok (sv-lamωᶜ _ _ _) o = o ∷ []
  addends-ok (sv-ct _) o = o ∷ []
  addends-ok (sv-in _) o = o ∷ []
  addends-ok (sv-cond _ _ _) o = o ∷ []
  addends-ok (sv-app _ _) o = o ∷ []
  addends-ok (sv-op _ sv-unit) o = o ∷ []
  addends-ok (sv-op _ (sv-inl _)) o = o ∷ []
  addends-ok (sv-op _ (sv-inr _)) o = o ∷ []
  addends-ok (sv-op _ (sv-var _)) o = o ∷ []
  addends-ok (sv-op _ sv-hidden) o = o ∷ []
  addends-ok (sv-op _ (sv-lit _)) o = o ∷ []
  addends-ok (sv-op _ (sv-lam1 _ _ _)) o = o ∷ []
  addends-ok (sv-op _ (sv-lamω _ _ _)) o = o ∷ []
  addends-ok (sv-op _ (sv-lamωᶜ _ _ _)) o = o ∷ []
  addends-ok (sv-op _ (sv-ct _)) o = o ∷ []
  addends-ok (sv-op _ (sv-in _)) o = o ∷ []
  addends-ok (sv-op _ (sv-cond _ _ _)) o = o ∷ []
  addends-ok (sv-op _ (sv-app _ _)) o = o ∷ []
  addends-ok (sv-op _ (sv-op _ _)) o = o ∷ []

  -- ★ the add an add tree is read by: an add, of the universe's ops where the tree is
  addOf-ok : ∀ v {s} → OpsV v → addOf v ≡ just s → isAdd s ≡ true × s ∈ Univ.ops U
  addOf-ok (sv-op s (sv-pair a b)) {s′} (m , _) e = by (isAdd s) refl e
    where
      by : ∀ t → isAdd s ≡ t → (if t then just s else nothing) ≡ just s′ → isAdd s′ ≡ true × s′ ∈ Univ.ops U
      by true  q refl = q , m
      by false q ()
  addOf-ok sv-unit o ()
  addOf-ok (sv-pair _ _) o ()
  addOf-ok (sv-inl _) o ()
  addOf-ok (sv-inr _) o ()
  addOf-ok (sv-var _) o ()
  addOf-ok sv-hidden o ()
  addOf-ok (sv-lit _) o ()
  addOf-ok (sv-lam1 _ _ _) o ()
  addOf-ok (sv-lamω _ _ _) o ()
  addOf-ok (sv-lamωᶜ _ _ _) o ()
  addOf-ok (sv-ct _) o ()
  addOf-ok (sv-in _) o ()
  addOf-ok (sv-cond _ _ _) o ()
  addOf-ok (sv-app _ _) o ()
  addOf-ok (sv-op _ sv-unit) o ()
  addOf-ok (sv-op _ (sv-inl _)) o ()
  addOf-ok (sv-op _ (sv-inr _)) o ()
  addOf-ok (sv-op _ (sv-var _)) o ()
  addOf-ok (sv-op _ sv-hidden) o ()
  addOf-ok (sv-op _ (sv-lit _)) o ()
  addOf-ok (sv-op _ (sv-lam1 _ _ _)) o ()
  addOf-ok (sv-op _ (sv-lamω _ _ _)) o ()
  addOf-ok (sv-op _ (sv-lamωᶜ _ _ _)) o ()
  addOf-ok (sv-op _ (sv-ct _)) o ()
  addOf-ok (sv-op _ (sv-in _)) o ()
  addOf-ok (sv-op _ (sv-cond _ _ _)) o ()
  addOf-ok (sv-op _ (sv-app _ _)) o ()
  addOf-ok (sv-op _ (sv-op _ _)) o ()

  -- the add as the machine's op: its own signature (no comparison)
  add-in : ∀ s → isAdd s ≡ true → s ∈ Univ.ops U → Σ Sig λ s′ → s′ ∈ Univ.ops U × s ≡ opSig s′ (cmpOf s′)
  add-in s a m = s , m , sym (cong (opSig s) (add-cmp s a))

  -- the walk's next node: its waiting children pushed in line, then the step down (`TreeDown.inLines`)
  lines-ok : ∀ own x wC p qs s rs → AllC OI (TreeSumCode.D.D.inLines own x wC p qs s wC rs)
  lines-ok true  x wC p qs s []       = _
  lines-ok false x wC p qs s []       = _
  lines-ok true  x wC p qs s (r ∷ rs) = tt , lines-ok true x wC p qs s rs
  lines-ok false x wC p qs s (r ∷ rs) = tt , lines-ok false x wC p qs s rs

  -- ★★ the node's terms' code, then `k`: the universe's ops, where each term's are and `k`'s
  module Terms (own : Bool) (x wC p : ℕ) (qs : List ℕ) (s : Sig)
               (AO : Σ Sig λ s′ → s′ ∈ Univ.ops U × s ≡ opSig s′ (cmpOf s′)) where
    open TreeSumCode own x wC p qs s using (terms; termAt; loads)

    lds : ∀ is k → AllC OI k → AllC OI (loads is k)
    lds []       k o = o
    lds (i ∷ is) k o = tt , lds is k o

    terms-ok : ∀ es fr (k : ℕ → VCode ℕ) → (∀ f → AllC OI (k f)) → All OpsV es
             → ∀ {c f′} → terms es fr k ≡ just (c , f′) → AllC OI c
    terms-ok []       fr k kok _          refl = kok fr
    terms-ok (e ∷ es) fr k kok (oe ∷ oes) {c} {f′} q = at (svCE e (envF (TreeNames.flds x)) fr) (svCE-ok e oe (envF (TreeNames.flds x)) fr) q
      where
        at : ∀ m → OkM m → termAt e es k m ≡ just (c , f′) → AllC OI c
        at (just (is , (v ∷ []) , fr₁)) om q′ = bm (terms es fr₁ k) refl q′
          where
            bm : ∀ r → terms es fr₁ k ≡ r
               → map (λ q → loads (readsF e []) (seqI is (vop s (v ∷ TreeNames.acc x ∷ []) (TreeNames.acc x ∷ []) ⨾ proj₁ q)) , proj₂ q) r
                 ≡ just (c , f′) → AllC OI c
            bm (just (c₁ , f₁)) e₁ refl = lds (readsF e []) _ (seqI-ok is _ om (AO , terms-ok es fr₁ k kok oes e₁))
            bm nothing          _  ()
        at nothing                      _  ()
        at (just (is , [] , fr₁))       _  ()
        at (just (is , v ∷ w ∷ vs , fr₁)) _ ()

  -- ★★ a covered owned walk's block function, and what follows it, hold only the universe's ops
  walk-arm : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int)}
           → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (C : CovT ds′ G alg (wsz E) true)
           → AIn (bsig (just E) (μt (Kone ⊕f G)) (Bt int) , kfold {at = pa} ds′ (Kone ⊕f G) alg)
           → ∀ j ev → AllF OI (blockFun j (kfold {at = pa} ds′ (Kone ⊕f G) alg) ev)
                      × All (AllF OI) (recMore j (recFns j (kfold {at = pa} ds′ (Kone ⊕f G) alg)))
  walk-arm {ds′ = ds′} {E} {G} {pa} {alg} w C a j ev =
      subst (AllF OI) (sym (block-walk j {ds′ = ds′} {E} {G} {pa} {alg} ev C w)) (_ , (_ ∷ tcOK ∷ _ ∷ _ ∷ _ ∷ []))
    , subst (λ m → All (AllF OI) (recMore j m)) (sym (recFns-off j (kfold {at = pa} ds′ (Kone ⊕f G) alg) off)) []
    where
      SI = sum-inv (kidsOf G 0) (proj₂ (layIn G 0)) (CovT.z C) (CovT.c C) (CovT.sumE C)
      OC : OpsV (CovT.c C)
      OC = ok-opsV (okv-of _ (nf-ops cap ds′ alg a cap (envOf-ok E) (ok-inr (lay-ok (CovT.fG C) 0))) (CovT.nodeT C))
      AA = addOf-ok (CovT.c C) OC (SumInv.addE SI)
      ES : All OpsV (CovT.es C)
      ES = subst (All OpsV) (sym (SumInv.esE SI)) (filter⁺ _ (addends-ok (CovT.c C) OC))
      tcOK : AllC OI (CovT.tc C)
      tcOK = Terms.terms-ok true (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) (add-in (CovT.s C) (proj₁ AA) (proj₂ AA))
               (CovT.es C) _ (λ _ → TreeSumCode.D.nextC true (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C))
               (λ _ → lines-ok true (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) (CovT.qs C)) ES (CovT.tcE C)
      TF : treeFold? ds′ (Kone ⊕f G) alg ≡ just (tsum (CovT.s C) (CovT.es C))
      TF = tf-sum {E = E} {G = G} {ds = ds′} {alg = alg} (CovT.fG C) (CovT.kids C) (CovT.nilS C) (CovT.nodeT C) (CovT.sumE C)
      shut : recGate ds′ (Kone ⊕f G) alg ≡ false
      shut = cong (λ t → is-nothing t ∧ (is-nothing (listWrite? ds′ (Kone ⊕f G) alg) ∧ is-just (recursion? ds′ (Kone ⊕f G) alg))) TF
      off : recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ false
      off = cong₂ _∧_ (∧-l (genOf (verdictOf (kfold {at = pa} ds′ (Kone ⊕f G) alg))) w) shut

  -- ★★ …and a covered lent walk's
  walk-armB : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
                {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int)}
            → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (C : CovT ds′ G alg (wsz E) false)
            → AIn (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (Bt int) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg)
            → ∀ j ev → AllF OI (blockFun j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ev)
                       × All (AllF OI) (recMore j (recFns j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg)))
  walk-armB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C a j ev =
      subst (AllF OI) (sym (block-walkB j {ds′ = ds′} {E} {G} {pa} {p} {alg} ev C w)) (_ , (_ ∷ tcOK ∷ _ ∷ _ ∷ _ ∷ []))
    , subst (λ m → All (AllF OI) (recMore j m)) (sym (recFns-off j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) off)) []
    where
      SI = sum-inv (kidsOf G 0) (proj₂ (layIn G 0)) (CovT.z C) (CovT.c C) (CovT.sumE C)
      OC : OpsV (CovT.c C)
      OC = ok-opsV (okv-of _ (nf-ops cap ds′ alg a cap (envOf-ok (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (ok-inr (lay-okS (CovT.fG C) 0)))
                     (CovT.nodeT C))
      AA = addOf-ok (CovT.c C) OC (SumInv.addE SI)
      ES : All OpsV (CovT.es C)
      ES = subst (All OpsV) (sym (SumInv.esE SI)) (filter⁺ _ (addends-ok (CovT.c C) OC))
      tcOK : AllC OI (CovT.tc C)
      tcOK = Terms.terms-ok false (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) (add-in (CovT.s C) (proj₁ AA) (proj₂ AA))
               (CovT.es C) _ (λ _ → TreeSumCode.D.nextC false (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C))
               (λ _ → lines-ok false (wsz E) (wCT G) (CovT.p C) (CovT.qs C) (CovT.s C) (CovT.qs C)) ES (CovT.tcE C)
      TF : treeFold? ds′ (Kone ⊕f G) alg ≡ just (tsum (CovT.s C) (CovT.es C))
      TF = tf-sum {E = LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E} {G = G} {ds = ds′} {alg = alg} (CovT.fG C) (CovT.kids C) (CovT.nilS C) (CovT.nodeT C) (CovT.sumE C)
      shut : recGate ds′ (Kone ⊕f G) alg ≡ false
      shut = cong (λ t → is-nothing t ∧ (is-nothing (listWrite? ds′ (Kone ⊕f G) alg) ∧ is-just (recursion? ds′ (Kone ⊕f G) alg))) TF
      off : recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ false
      off = cong₂ _∧_ (∧-l (genOf (verdictOf (kbfold {at = pa} ds′ (Kone ⊕f G) p alg))) w) shut
