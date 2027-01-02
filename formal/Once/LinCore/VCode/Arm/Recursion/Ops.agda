-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Ops — plan 0.159 arm 2 B (L2, R5): ★ THE TREE RECURSION'S FUNCTIONS WRITE ONLY
-- THE UNIVERSE'S OPS (`Image.Ops.OpIn`), owned or lent.
--
-- `Lowering.TreeRecCode` writes an op only where it writes a normal form's code (`svCE`, by `opCode`, as the lowering
-- writes a `lop`). Every other instruction is a load, a move, a keep or a pop, a call or a test, none of them an op.
-- The forms it writes are its `nils` and `nodes`, or what it makes of them:
-- - the cuts (`cut`, `cutK`: a subterm, or a variable for it);
-- - a null child's answer folded (`nilOf`: `subK` puts a `nils` word in, `fold0` keeps an op or drops it);
-- - the fields last (`fieldsLast`).
-- None of these adds an op. So where every op in `nils` and `nodes` is the universe's (`OpsV`), so is every op of
-- the fold's function and of the node function (`fold-ops`, `node-ops`, `fns-ops`).
--
-- The forms are the recursion's normal forms (`Recognise.Recursion.recursion?`), whose ops are the algebra's code's
-- (`AddInUniverse.nf-ops`, at the layer's symbols: `lay-in`, `lay-inS` for the lent fold's `shapeF`): `rec-ops`,
-- `tree-ops`. A rec key's block function (`recWrap`) and the functions after it (`recMore`): `rec-arm`, which
-- `Passes.OpsKept` gives `Image.ProgramOps.ArmOps`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
import Data.Nat.Base
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.List.Base using (List; []; _∷_; _++_; map; length)
import Data.List.Base
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base; int)
open import Data.Integer.Base using (+_)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Ops (fmt : TargetNum) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)

open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave; vop; vlit)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-op; sv-pair; sv-lit; sv-var; sv-unit; sv-inl; sv-inr; sv-hidden; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; st)
open import Once.LinCore.VCode.Image.Ops fmt bw {FS} using (OpIn)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)
import Once.LinCore.VCode.Syntax
import Once.CCC.Label
import Once.LinCore.Lower
import Relation.Nullary.Decidable.Core
import Data.Maybe.Properties
import Relation.Binary.PropositionalEquality.Core
import Once.LinCore.VCode.Arm.Monoid.AddInUniverse
open import Once.LinCore.Image.Universe fmt bw using (allK; module In)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; compᴵ)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.Core.Syntax fmt using (LTy; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu; μt; Bt; LF; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_; LF∙; Defs; Tm; shapeF)
open import Once.LinCore.Image.Machine fmt bw using (Key; kfold; kbfold; kbody1; kbodyω; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (Verdict; forward-monoid; general; store-map)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.CoreOpt.Normalise fmt using (normal; envOf; cap)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Recursion; recursion; recursion?; wordsOf; answer; module Layer; widthOf; straight;
  Answer; rets; pick; picked; pickParts; pick-cs)
import Data.Bool.ListAction
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.Core.Values
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf; layIn; kidsOf; flatL; treeFold?)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul)

module RO (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (svCE; svOp; svC2; svCL; svCat; svVar; svOpC; opCode; seqI)

  ------------------------------------------------------------------------
  -- 1. A normal form whose every op is the universe's, and its code
  ------------------------------------------------------------------------

  OpsV : SV → Set
  OpsV (sv-op s a)   = s ∈ Univ.ops U × OpsV a
  OpsV (sv-pair a b) = OpsV a × OpsV b
  -- (a test's: its parts', each read apart by a pick, plan 0.159 height (b))
  OpsV (sv-cond c a b) = OpsV c × OpsV a × OpsV b
  {-# CATCHALL #-}
  OpsV v             = ⊤

  -- a code's instructions, where there is code
  OkM : Maybe (List (VIns ℕ) × List ℕ × ℕ) → Set
  OkM nothing            = ⊤
  OkM (just (is , _ , _)) = All (OpIn U) is

  opCode-ok : ∀ s → s ∈ Univ.ops U → ∀ c → cmpOf s ≡ c → ∀ ns n → All (OpIn U) (proj₁ (opCode s ns n c))
  opCode-ok s p nothing  e ns n = (s , p , sym (cong (opSig s) e)) ∷ []
  opCode-ok s p (just o) e ns n = (s , p , sym (cong (opSig s) e)) ∷ tt ∷ []

  svCat-ok : ∀ is as m → All (OpIn U) is → OkM m → OkM (svCat is as m)
  svCat-ok is as (just (js , bs , fr)) oi oj = ++⁺ oi oj
  svCat-ok is as nothing               oi oj = tt

  svCE-ok : ∀ e → OpsV e → ∀ en fr → OkM (svCE e en fr)
  svCL-ok : ∀ s a → OpsV a → ∀ en fr → OkM (svCL s a en fr)
  svOp-ok : ∀ s → s ∈ Univ.ops U → ∀ m → OkM m → OkM (svOp s m)

  svVar-ok : ∀ m fr → OkM (svVar m fr)
  svVar-ok (just x) fr = []
  svVar-ok nothing  fr = tt

  svCE-ok (sv-var n)    o en fr = svVar-ok (en n) fr
  svCE-ok (sv-lit v)    o en fr = tt ∷ []
  svCE-ok sv-unit       o en fr = []
  svCE-ok (sv-pair a b) (oa , ob) en fr = c2 (svCE a en fr) (svCE-ok a oa en fr)
    where
      c2 : ∀ m → OkM m → OkM (svC2 m b en)
      c2 (just (is , as , fr′)) oi = svCat-ok is as (svCE b en fr′) oi (svCE-ok b ob en fr′)
      c2 nothing                oi = tt
  svCE-ok (sv-op s a)   (os , oa) en fr = svOp-ok s os (svCL s a en fr) (svCL-ok s a oa en fr)
  svCE-ok (sv-inl _)        o en fr = tt
  svCE-ok (sv-inr _)        o en fr = tt
  svCE-ok sv-hidden         o en fr = tt
  svCE-ok (sv-lam1 _ _ _)   o en fr = tt
  svCE-ok (sv-lamω _ _ _)   o en fr = tt
  svCE-ok (sv-lamωᶜ _ _ _)  o en fr = tt
  svCE-ok (sv-ct _)         o en fr = tt
  svCE-ok (sv-in _)         o en fr = tt
  svCE-ok (sv-cond _ _ _)   o en fr = tt
  svCE-ok (sv-app _ _)      o en fr = tt


  svCL-ok s (sv-pair (sv-lit l) b) (ol , ob) en fr = by (isAdd s ∨ isMul s)
    where
      by : ∀ c → OkM (if c then svC2 (svCE b en fr) (sv-lit l) en else svC2 (svCE (sv-lit l) en fr) b en)
      c2l : ∀ m → OkM m → OkM (svC2 m (sv-lit l) en)
      c2l (just (is , as , fr′)) oi = svCat-ok is as (svCE (sv-lit l) en fr′) oi (tt ∷ [])
      c2l nothing                oi = tt
      by true  = c2l (svCE b en fr) (svCE-ok b ob en fr)
      by false = svCat-ok (vlit fr l ∷ []) (fr ∷ []) (svCE b en (suc fr)) (tt ∷ []) (svCE-ok b ob en (suc fr))
  svCL-ok s e@(sv-pair sv-unit b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-pair a0 a1) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-inl a0) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-inr a0) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-var a0) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair sv-hidden b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-op a0 a1) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-lam1 a0 a1 a2) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-lamω a0 a1 a2) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-lamωᶜ a0 a1 a2) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-ct a0) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-in a0) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-cond a0 a1 a2) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-pair (sv-app a0 a1) b) o en fr = svCE-ok e o en fr
  svCL-ok s e@sv-unit o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-inl a0) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-inr a0) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-var a0) o en fr = svCE-ok e o en fr
  svCL-ok s e@sv-hidden o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-op a0 a1) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-lam1 a0 a1 a2) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-lamω a0 a1 a2) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-lamωᶜ a0 a1 a2) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-ct a0) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-in a0) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-cond a0 a1 a2) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-app a0 a1) o en fr = svCE-ok e o en fr
  svCL-ok s e@(sv-lit a0) o en fr = svCE-ok e o en fr

  svOp-ok s p (just (is , as , fr)) oi = ++⁺ oi (opCode-ok s p (cmpOf s) refl as fr)
  svOp-ok s p nothing               oi = tt

  ------------------------------------------------------------------------
  -- 2. What the tree recursion makes of its forms keeps their ops the universe's
  ------------------------------------------------------------------------

  if-ok : ∀ {X : Set} {P : X → Set} c {a b} → P a → P b → P (if c then a else b)
  if-ok true  pa pb = pa
  if-ok false pa pb = pb

  all-++ : ∀ {xs ys : List SV} → All OpsV xs → All OpsV ys → All OpsV (xs ++ ys)
  all-++ = ++⁺

  -- a function, where there is one; the functions, where there are
  FunOK : Maybe (VFun ℕ) → Set
  FunOK nothing  = ⊤
  FunOK (just f) = AllF (OpIn U) f

  FunsOK : Maybe (List (VFun ℕ)) → Set
  FunsOK nothing   = ⊤
  FunsOK (just fs) = All (AllF (OpIn U)) fs

  module T (own : Bool) (x wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV) (tl : Answer) (on : All OpsV nils) where
    open Lowering U ncty using (module TreeRecCode; module TreeRecFun)
    module TR = TreeRecCode own x wC w ks g nils nodes using (Join; Kids; Sides; ans; aₗ; brtOn; b₀; const; cut; cutIn; cutK; cutLeaf; cutX; cutXIn; cuts; cutsAt; cutsK; cutsX; early; earlyK; env; fieldV; fieldsLast; fold0; foldFun; foldOp; freshL; heldIx; hold; holdAt; idxV; joinC; joinK; joinL; joinN; joinP; joinR; joinT; joinW; keeps; lastBy; lastJ; lastL; lastP; lastT; moves; moves′; newOf; nextL; nilOf; nilW; ofK; oneW; pops; popsTo; preL; room; sideW; sidesOf; sidesP; sinkL; split; subK; swapF; sym; wanted?; wordV; words; zero?)
    module TRF = TreeRecFun own x wC w ks g nils nodes tl using (fns; fromKid; lastKid; nodeFun; preJ)

    private
      hd-ok : ∀ j {zs : List SV} → All OpsV zs → OpsV (Data.Maybe.Base.fromMaybe (sv-lit {int} (+ 0)) (Data.List.Base.head (Data.List.Base.drop j zs)))
      hd-ok zero    {[]}     []        = tt
      hd-ok (suc j) {[]}     []        = tt
      hd-ok zero    {z ∷ zs} (oz ∷ os) = oz
      hd-ok (suc j) {z ∷ zs} (oz ∷ os) = hd-ok j os

    nilW-ok : ∀ j → OpsV (TR.nilW j)
    nilW-ok j = hd-ok j on

    subK-ok : ∀ k e → OpsV e → OpsV (TR.subK k e)
    subK-ok k (sv-var v)    o         = if-ok {P = OpsV} (TR.ofK k v) (nilW-ok (v Data.Nat.Base.∸ (wC + k Data.Nat.Base.* w))) tt
    subK-ok k (sv-pair a b) (oa , ob) = subK-ok k a oa , subK-ok k b ob
    subK-ok k (sv-op s a)   (os , oa) = os , subK-ok k a oa
    subK-ok k e@sv-unit o = o
    subK-ok k e@(sv-inl _) o = o
    subK-ok k e@(sv-inr _) o = o
    subK-ok k e@sv-hidden o = o
    subK-ok k e@(sv-lit _) o = o
    subK-ok k e@(sv-lam1 _ _ _) o = o
    subK-ok k e@(sv-lamω _ _ _) o = o
    subK-ok k e@(sv-lamωᶜ _ _ _) o = o
    subK-ok k e@(sv-ct _) o = o
    subK-ok k e@(sv-in _) o = o
    subK-ok k e@(sv-cond _ _ _) o = o
    subK-ok k e@(sv-app _ _) o = o

    foldOp-ok : ∀ s → s ∈ Univ.ops U → ∀ a → OpsV a → OpsV (TR.foldOp s a)
    foldOp-ok s os (sv-pair a b) (oa , ob) =
      if-ok {P = OpsV} (isAdd s ∧ TR.zero? a) ob (if-ok {P = OpsV} (isAdd s ∧ TR.zero? b) oa (if-ok {P = OpsV} (isMul s ∧ (TR.zero? a ∨ TR.zero? b)) tt (os , oa , ob)))
    foldOp-ok s os e@sv-unit o = os , o
    foldOp-ok s os e@(sv-inl _) o = os , o
    foldOp-ok s os e@(sv-inr _) o = os , o
    foldOp-ok s os e@(sv-var _) o = os , o
    foldOp-ok s os e@sv-hidden o = os , o
    foldOp-ok s os e@(sv-lit _) o = os , o
    foldOp-ok s os e@(sv-op _ _) o = os , o
    foldOp-ok s os e@(sv-lam1 _ _ _) o = os , o
    foldOp-ok s os e@(sv-lamω _ _ _) o = os , o
    foldOp-ok s os e@(sv-lamωᶜ _ _ _) o = os , o
    foldOp-ok s os e@(sv-ct _) o = os , o
    foldOp-ok s os e@(sv-in _) o = os , o
    foldOp-ok s os e@(sv-cond _ _ _) o = os , o
    foldOp-ok s os e@(sv-app _ _) o = os , o

    fold0-ok : ∀ e → OpsV e → OpsV (TR.fold0 e)
    fold0-ok (sv-op s a)   (os , oa) = foldOp-ok s os (TR.fold0 a) (fold0-ok a oa)
    fold0-ok (sv-pair a b) (oa , ob) = fold0-ok a oa , fold0-ok b ob
    fold0-ok e@sv-unit o = o
    fold0-ok e@(sv-inl _) o = o
    fold0-ok e@(sv-inr _) o = o
    fold0-ok e@(sv-var _) o = o
    fold0-ok e@sv-hidden o = o
    fold0-ok e@(sv-lit _) o = o
    fold0-ok e@(sv-lam1 _ _ _) o = o
    fold0-ok e@(sv-lamω _ _ _) o = o
    fold0-ok e@(sv-lamωᶜ _ _ _) o = o
    fold0-ok e@(sv-ct _) o = o
    fold0-ok e@(sv-in _) o = o
    fold0-ok e@(sv-cond _ _ _) o = o
    fold0-ok e@(sv-app _ _) o = o

    nilOf-ok : ∀ k e → OpsV e → OpsV (TR.nilOf k e)
    nilOf-ok k e o = fold0-ok (TR.subK k e) (subK-ok k e o)

    swapF-ok : ∀ s → s ∈ Univ.ops U → ∀ a b → OpsV a → OpsV b → OpsV (TR.swapF s a b)
    swapF-ok s os a b oa ob = if-ok {P = OpsV} ((isAdd s ∨ isMul s) ∧ TR.fieldV a ∧ not (TR.fieldV b)) (os , ob , oa) (os , oa , ob)

    fieldsLast-ok : ∀ e → OpsV e → OpsV (TR.fieldsLast e)
    fieldsLast-ok (sv-op s (sv-pair a b)) (os , oa , ob) = swapF-ok s os (TR.fieldsLast a) (TR.fieldsLast b) (fieldsLast-ok a oa) (fieldsLast-ok b ob)
    fieldsLast-ok (sv-op s a@sv-unit) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-inl _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-inr _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-var _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@sv-hidden) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-lit _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-op _ _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-lam1 _ _ _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-lamω _ _ _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-lamωᶜ _ _ _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-ct _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-in _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-cond _ _ _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-op s a@(sv-app _ _)) (os , oa) = os , fieldsLast-ok a oa
    fieldsLast-ok (sv-pair a b) (oa , ob) = fieldsLast-ok a oa , fieldsLast-ok b ob
    fieldsLast-ok e@sv-unit o = o
    fieldsLast-ok e@(sv-inl _) o = o
    fieldsLast-ok e@(sv-inr _) o = o
    fieldsLast-ok e@(sv-var _) o = o
    fieldsLast-ok e@sv-hidden o = o
    fieldsLast-ok e@(sv-lit _) o = o
    fieldsLast-ok e@(sv-lam1 _ _ _) o = o
    fieldsLast-ok e@(sv-lamω _ _ _) o = o
    fieldsLast-ok e@(sv-lamωᶜ _ _ _) o = o
    fieldsLast-ok e@(sv-ct _) o = o
    fieldsLast-ok e@(sv-in _) o = o
    fieldsLast-ok e@(sv-cond _ _ _) o = o
    fieldsLast-ok e@(sv-app _ _) o = o

    -- a cut: its form and the words it holds
    CutOK : SV × List SV → Set
    CutOK (e , hs) = OpsV e × All OpsV hs

    holdAt-ok : ∀ v hs m → OpsV v → All OpsV hs → CutOK (TR.holdAt v hs m)
    holdAt-ok v hs (just k) ov oh = tt , oh
    holdAt-ok v hs nothing  ov oh = tt , ++⁺ oh (ov ∷ [])

    hold-ok : ∀ v hs → OpsV v → All OpsV hs → CutOK (TR.hold v hs)
    hold-ok v hs ov oh = holdAt-ok v hs (TR.heldIx v 0 hs) ov oh

    cut-ok : ∀ b e hs → OpsV e → All OpsV hs → CutOK (TR.cut b e hs)
    cut-ok b (sv-var i) hs o oh = if-ok {P = CutOK} (i Data.Nat.Base.<ᵇ TR.aₗ) (hold-ok (sv-var i) hs tt oh) (tt , oh)
    cut-ok b (sv-pair p q) hs (op , oq) oh =
      let cp = cut-ok b p hs op oh
          cq = cut-ok b q (proj₂ (TR.cut b p hs)) oq (proj₂ cp)
      in (proj₁ cp , proj₁ cq) , proj₂ cq
    cut-ok b (sv-op s a) hs (os , oa) oh =
      if-ok {P = CutOK} (TR.const a) ((os , oa) , oh)
        (if-ok {P = CutOK} (b ∧ TR.early a) (hold-ok (sv-op s a) hs (os , oa) oh)
          ((os , proj₁ (cut-ok b a hs oa oh)) , proj₂ (cut-ok b a hs oa oh)))
    cut-ok b e@sv-unit hs o oh = o , oh
    cut-ok b e@(sv-inl _) hs o oh = o , oh
    cut-ok b e@(sv-inr _) hs o oh = o , oh
    cut-ok b e@sv-hidden hs o oh = o , oh
    cut-ok b e@(sv-lit _) hs o oh = o , oh
    cut-ok b e@(sv-lam1 _ _ _) hs o oh = o , oh
    cut-ok b e@(sv-lamω _ _ _) hs o oh = o , oh
    cut-ok b e@(sv-lamωᶜ _ _ _) hs o oh = o , oh
    cut-ok b e@(sv-ct _) hs o oh = o , oh
    cut-ok b e@(sv-in _) hs o oh = o , oh
    cut-ok b e@(sv-cond _ _ _) hs o oh = o , oh
    cut-ok b e@(sv-app _ _) hs o oh = o , oh

    cuts-ok : ∀ b es hs → All OpsV es → All OpsV hs → All OpsV (proj₁ (TR.cuts b es hs)) × All OpsV (proj₂ (TR.cuts b es hs))
    cuts-ok b []       hs []        oh = [] , oh
    cuts-ok b (e ∷ es) hs (oe ∷ os) oh =
      let ce = cut-ok b e hs oe oh
          cs = cuts-ok b es (proj₂ (TR.cut b e hs)) os (proj₂ ce)
      in (proj₁ ce ∷ proj₁ cs) , proj₂ cs

    module _ (od : All OpsV nodes) where
      split-ok : All OpsV (proj₁ TR.split) × All OpsV (proj₂ TR.split)
      split-ok =
        if-ok {P = λ p → All OpsV (proj₁ p) × All OpsV (proj₂ p)}
          (length (proj₂ (TR.cuts false nodes [])) Data.Nat.Base.<ᵇ length (proj₂ (TR.cuts true nodes [])))
          (cuts-ok false nodes [] od []) (cuts-ok true nodes [] od [])

    -- the cuts at a child (`cutK`), its held words appended
    cutK-ok : ∀ hb k bs e cs → OpsV e → All OpsV cs → CutOK (TR.cutK hb k bs e cs)
    cutIn-ok : ∀ hb k bs e cs → OpsV e → All OpsV cs → CutOK (TR.cutIn hb k bs e cs)
    cutK-ok hb k bs e cs oe oc =
      if-ok {P = CutOK} (not (TR.cutsAt hb k e)) (oe , oc)
        (if-ok {P = CutOK} (TR.wordV (TR.nilOf k e)) (tt , ++⁺ oc (oe ∷ [])) (cutIn-ok hb k bs e cs oe oc))
    cutIn-ok hb k bs (sv-pair a b) cs (oa , ob) oc =
      let ca = cutK-ok hb k bs a cs oa oc
          cb = cutK-ok hb k bs b (proj₂ (TR.cutK hb k bs a cs)) ob (proj₂ ca)
      in (proj₁ ca , proj₁ cb) , proj₂ cb
    cutIn-ok hb k bs (sv-op s a) cs (os , oa) oc =
      let ca = cutK-ok hb k bs a cs oa oc in (os , proj₁ ca) , proj₂ ca
    cutIn-ok hb k bs e@sv-unit cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-inl _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-inr _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-var _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@sv-hidden cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-lit _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-lam1 _ _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-lamω _ _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-lamωᶜ _ _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-ct _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-in _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-cond _ _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutIn-ok hb k bs e@(sv-app _ _) cs o oc = tt , ++⁺ oc (o ∷ [])

    cutsK-ok : ∀ hb k bs es cs → All OpsV es → All OpsV cs → All OpsV (proj₁ (TR.cutsK hb k bs es cs)) × All OpsV (proj₂ (TR.cutsK hb k bs es cs))
    cutsK-ok hb k bs []       cs []        oc = [] , oc
    cutsK-ok hb k bs (e ∷ es) cs (oe ∷ os) oc =
      let ce = cutK-ok hb k bs e cs oe oc
          cs′ = cutsK-ok hb k bs es (proj₂ (TR.cutK hb k bs e cs)) os (proj₂ ce)
      in (proj₁ ce ∷ proj₁ cs′) , proj₂ cs′

    -- (`pick`'s cuts: only a word the join carries, a word cut twice one name)
    cutLeaf-ok : ∀ bs e cs → OpsV e → All OpsV cs → CutOK (TR.cutLeaf bs e cs)
    cutLeaf-ok bs (sv-var v) cs o oc = by (TR.idxV v 0 cs)
      where
        by : ∀ m → CutOK (Data.Maybe.Base.maybe′ (λ j → sv-var (bs + j) , cs) (sv-var (bs + length cs) , cs ++ sv-var v ∷ []) m)
        by (just j) = tt , oc
        by nothing  = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@sv-unit cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-inl _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-inr _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@sv-hidden cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-lit _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-lam1 _ _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-lamω _ _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-lamωᶜ _ _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-ct _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-in _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-cond _ _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-app _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-pair _ _) cs o oc = tt , ++⁺ oc (o ∷ [])
    cutLeaf-ok bs e@(sv-op _ _) cs o oc = tt , ++⁺ oc (o ∷ [])

    cutX-ok : ∀ k bs e cs → OpsV e → All OpsV cs → CutOK (TR.cutX k bs e cs)
    cutXIn-ok : ∀ k bs e cs → OpsV e → All OpsV cs → CutOK (TR.cutXIn k bs e cs)
    cutX-ok k bs e cs oe oc = if-ok {P = CutOK} (not (TR.cutsAt true k e)) (oe , oc) (cutXIn-ok k bs e cs oe oc)
    cutXIn-ok k bs (sv-pair a b) cs (oa , ob) oc =
      let ca = cutX-ok k bs a cs oa oc
          cb = cutX-ok k bs b (proj₂ (TR.cutX k bs a cs)) ob (proj₂ ca)
      in (proj₁ ca , proj₁ cb) , proj₂ cb
    cutXIn-ok k bs (sv-op s a) cs (os , oa) oc =
      let ca = cutX-ok k bs a cs oa oc in (os , proj₁ ca) , proj₂ ca
    cutXIn-ok k bs e@sv-unit cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-inl _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-inr _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@sv-hidden cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-lit _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-lam1 _ _ _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-lamω _ _ _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-lamωᶜ _ _ _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-ct _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-in _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-cond _ _ _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-app _ _) cs o oc = cutLeaf-ok bs e cs o oc
    cutXIn-ok k bs e@(sv-var _) cs o oc = cutLeaf-ok bs e cs o oc

    cutsX-ok : ∀ k bs es cs → All OpsV es → All OpsV cs → All OpsV (proj₁ (TR.cutsX k bs es cs)) × All OpsV (proj₂ (TR.cutsX k bs es cs))
    cutsX-ok k bs []       cs []        oc = [] , oc
    cutsX-ok k bs (e ∷ es) cs (oe ∷ os) oc =
      let ce = cutX-ok k bs e cs oe oc
          cs′ = cutsX-ok k bs es (proj₂ (TR.cutX k bs e cs)) os (proj₂ ce)
      in (proj₁ ce ∷ proj₁ cs′) , proj₂ cs′

    ------------------------------------------------------------------------
    -- 3. The code: only the normal forms' code holds an op
    ------------------------------------------------------------------------

    private
      OI : VIns ℕ → Set
      OI = OpIn U

      CI : VCode ℕ → Set
      CI = AllC OI

      filt-ok : ∀ (q : VIns ℕ → Bool) {xs} → All OI xs → All OI (Data.List.Base.filterᵇ q xs)
      filt-ok q o = Data.List.Relation.Unary.All.Properties.filter⁺ (λ y → Relation.Nullary.Decidable.Core.T? (q y)) o

      sinkL-ok : ∀ ls is → All OI ls → All OI is → All OI (TR.sinkL ls is)
      sinkL-ok ls []       ol []        = ol
      sinkL-ok ls (i ∷ is) ol (oi ∷ os) =
        ++⁺ (filt-ok (TR.wanted? i) ol) (oi ∷ sinkL-ok (Data.List.Base.filterᵇ (λ l → not (TR.wanted? i l)) ls) is (filt-ok (λ l → not (TR.wanted? i l)) ol) os)

      lds-ok : ∀ fb ns → All OI (map (λ i → Once.LinCore.VCode.Syntax.vld (fb + i) x (Lowering.cellOff U ncty wC i)) ns)
      lds-ok fb []       = []
      lds-ok fb (n ∷ ns) = tt ∷ lds-ok fb ns

      moves-ok : ∀ ds ss → All OI (TR.moves ds ss)
      moves-ok []       ss       = []
      moves-ok (d ∷ ds) []       = []
      moves-ok (d ∷ ds) (s′ ∷ ss) = tt ∷ moves-ok ds ss

      seqI-ok : ∀ is c → All OI is → CI c → CI (seqI is c)
      seqI-ok []       c []        oc = oc
      seqI-ok (i ∷ is) c (oi ∷ os) oc = oi , seqI-ok is c os oc

      keeps-ok : ∀ ns c → CI c → CI (TR.keeps ns c)
      keeps-ok []       c oc = oc
      keeps-ok (n ∷ ns) c oc = tt , keeps-ok ns c oc

      pops′ : ∀ ns c → CI c → CI (Data.List.Base.foldr (λ n k → Once.LinCore.VCode.Syntax.vpop n ⨾ k) c ns)
      pops′ []       c oc = oc
      pops′ (n ∷ ns) c oc = tt , pops′ ns c oc

      pops-ok : ∀ ns c → CI c → CI (TR.pops ns c)
      pops-ok ns c oc = pops′ (Data.List.Base.reverse ns) c oc

      popsTo-ok : ∀ ns fs c → CI c → CI (TR.popsTo ns fs c)
      popsTo-ok ns fs c oc = pops-ok fs (seqI (TR.moves ns fs) c) (seqI-ok (TR.moves ns fs) c (moves-ok ns fs) oc)

    -- a normal form's words
    words-ok : ∀ fb hs have es fr → All OpsV es → OkM (TR.words fb hs have es fr)
    oneW-ok : ∀ fb hs have e es m → OkM m → All OpsV es → OkM (TR.oneW fb hs have e es m)
    words-ok fb hs have []       fr []        = []
    words-ok fb hs have (e ∷ es) fr (oe ∷ os) = oneW-ok fb hs have e es (svCE e (TR.env fb hs) fr) (svCE-ok e oe (TR.env fb hs) fr) os
    oneW-ok fb hs have e es (just (is , (v ∷ []) , fr′)) oi os =
      by (TR.words fb hs (have ++ TR.newOf have e) es fr′) (words-ok fb hs (have ++ TR.newOf have e) es fr′ os)
      where
        by : ∀ m → OkM m → OkM (Data.Maybe.Base.map (λ q → TR.sinkL (map (λ i → Once.LinCore.VCode.Syntax.vld (fb + i) x (Lowering.cellOff U ncty wC i)) (TR.newOf have e)) is ++ proj₁ q , v ∷ proj₁ (proj₂ q) , proj₂ (proj₂ q)) m)
        by (just q) oq = ++⁺ (sinkL-ok _ is (lds-ok fb (TR.newOf have e)) oi) oq
        by nothing  oq = tt
    oneW-ok fb hs have e es nothing                         oi os = tt
    oneW-ok fb hs have e es (just (is , [] , fr′))           oi os = tt
    oneW-ok fb hs have e es (just (is , (v ∷ u ∷ vs) , fr′)) oi os = tt

    -- a join's three codes
    JoinOK : TR.Join → Set
    JoinOK nothing                       = ⊤
    JoinOK (just (cc , nc , rc , rn , fr)) = All OI cc × All OI nc × All OI rc

    private
      mv′-ok : ∀ ds ss → All OI (TR.moves′ ds ss)
      mv′-ok ds ss =
        moves-ok (map proj₁ (Data.List.Base.filterᵇ (λ p → not (proj₁ p Data.Nat.Base.≡ᵇ proj₂ p)) (Data.List.Base.zip ds ss)))
                 (map proj₂ (Data.List.Base.filterᵇ (λ p → not (proj₁ p Data.Nat.Base.≡ᵇ proj₂ p)) (Data.List.Base.zip ds ss)))

      map-ok : ∀ (h : SV → SV) → (∀ e → OpsV e → OpsV (h e)) → ∀ {es} → All OpsV es → All OpsV (map h es)
      map-ok h hk []        = []
      map-ok h hk (oe ∷ os) = hk _ oe ∷ map-ok h hk os

    joinW-ok : ∀ hsN rs fr j → All OI (proj₁ j) → All OI (proj₁ (proj₂ j)) → All OpsV rs → JoinOK (TR.joinW hsN rs fr j)
    joinW-ok hsN rs fr j oc on′ or = by (TR.words TR.sym (hsN ++ proj₂ (proj₂ j)) [] rs fr) (words-ok TR.sym (hsN ++ proj₂ (proj₂ j)) [] rs fr or)
      where
        by : ∀ m → OkM m → JoinOK (Data.Maybe.Base.map (TR.joinR j) m)
        by (just r) o = oc , on′ , o
        by nothing  o = tt

    joinC-ok : ∀ k hsC hsN p fr → All OpsV (proj₁ p) → All OpsV (proj₂ p) → JoinOK (TR.joinC k hsC hsN p fr)
    joinC-ok k hsC hsN (rs , cs) fr or oc =
      byC (TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr) (words-ok TR.sym hsC [] (map TR.fieldsLast cs) fr (map-ok TR.fieldsLast fieldsLast-ok oc))
      where
        byN : ∀ c → OkM (just c) → ∀ m → OkM m
            → JoinOK (m Data.Maybe.Base.>>= λ n → TR.joinW hsN rs (proj₂ (proj₂ n)) (TR.joinT c n (TR.joinN hsN (proj₁ (proj₂ c)) (proj₁ (proj₂ n)))))
        byN c ocd (just n) ond =
          joinW-ok hsN rs (proj₂ (proj₂ n)) (TR.joinT c n (TR.joinN hsN (proj₁ (proj₂ c)) (proj₁ (proj₂ n))))
            (++⁺ ocd (mv′-ok (TR.joinN hsN (proj₁ (proj₂ c)) (proj₁ (proj₂ n))) (proj₁ (proj₂ c))))
            (++⁺ ond (mv′-ok (TR.joinN hsN (proj₁ (proj₂ c)) (proj₁ (proj₂ n))) (proj₁ (proj₂ n)))) or
        byN c ocd nothing ond = tt
        byC : ∀ m → OkM m
            → JoinOK (m Data.Maybe.Base.>>= λ c → TR.words (proj₂ (proj₂ c)) hsN [] (map (TR.nilOf k) cs) (proj₂ (proj₂ c) + wC) Data.Maybe.Base.>>= λ n →
                      TR.joinW hsN rs (proj₂ (proj₂ n)) (TR.joinT c n (TR.joinN hsN (proj₁ (proj₂ c)) (proj₁ (proj₂ n)))))
        byC (just c) ocd = byN c ocd (TR.words (proj₂ (proj₂ c)) hsN [] (map (TR.nilOf k) cs) (proj₂ (proj₂ c) + wC))
                             (words-ok (proj₂ (proj₂ c)) hsN [] (map (TR.nilOf k) cs) (proj₂ (proj₂ c) + wC) (map-ok (TR.nilOf k) (nilOf-ok k) oc))
        byC nothing  ocd = tt

    joinK-ok : ∀ hb k hsC hsN es fr → All OpsV es → JoinOK (TR.joinK hb k hsC hsN es fr)
    joinK-ok hb k hsC hsN es fr oe =
      let c = cutsK-ok hb k (TR.b₀ + length hsN) es [] oe [] in
      joinC-ok k hsC hsN (TR.cutsK hb k (TR.b₀ + length hsN) es []) fr (proj₁ c) (proj₂ c)

    -- the children's code: the entry and the blocks
    KidsOK : TR.Kids → Set
    KidsOK nothing             = ⊤
    KidsOK (just (c , bs , n)) = CI c × All CI bs

    lastT-ok : ∀ k i t → CI (TR.lastT k i t)
    lastT-ok k i t = if-ok {P = CI} own (tt , tt , tt) (tt , tt)

    lastL-ok : ∀ i c → CI c → CI (TR.lastL i c)
    lastL-ok i c oc = if-ok {P = CI} own oc (tt , oc)

    lastJ-ok : ∀ k i hs hs′ j → JoinOK j → KidsOK (TR.lastJ k i hs hs′ j)
    lastJ-ok k i hs hs′ (just (cc , nc , rc , rn , fr)) (occ , onc , orc) =
      lastT-ok k i fr
      , keeps-ok hs _ (lastL-ok i _ (tt , pops-ok hs′ _ (seqI-ok cc _ occ tt)))
        ∷ seqI-ok nc _ onc tt ∷ seqI-ok rc _ orc tt ∷ []
    lastJ-ok k i hs hs′ nothing o = tt

    -- (`pick`: the test's join, then its sides, each a block returning its word)
    SideOK : Maybe (VCode ℕ × ℕ) → Set
    SideOK nothing        = ⊤
    SideOK (just (c , _)) = CI c

    SidesOK : TR.Sides → Set
    SidesOK nothing                  = ⊤
    SidesOK (just (J , A , B , fr)) = JoinOK (just J) × CI A × CI B

    sideW-ok : ∀ ns e fr → OpsV e → SideOK (TR.sideW ns e fr)
    sideW-ok ns e fr oe = by (TR.words TR.sym ns [] (e ∷ []) fr) (words-ok TR.sym ns [] (e ∷ []) fr (oe ∷ []))
      where
        by : ∀ m → OkM m → SideOK (Data.Maybe.Base.map (λ w → seqI (proj₁ w) (ret (proj₁ (proj₂ w))) , proj₂ (proj₂ w)) m)
        by (just w) o = seqI-ok (proj₁ w) _ o tt
        by nothing  o = tt

    sidesOf-ok : ∀ ns a b j → JoinOK j → OpsV a → OpsV b → SidesOK (TR.sidesOf ns a b j)
    sidesOf-ok ns a b nothing  oj oa ob = tt
    sidesOf-ok ns a b (just J) oj oa ob = byA (TR.sideW ns a (suc (proj₂ (proj₂ (proj₂ (proj₂ J)))))) (sideW-ok ns a _ oa)
      where
        byB : ∀ A → CI (proj₁ A) → ∀ m → SideOK m
            → SidesOK (m Data.Maybe.Base.>>= λ B → just (J , proj₁ A , proj₁ B , proj₂ B))
        byB A oA (just B) oB = oj , oA , oB
        byB A oA nothing  oB = tt
        byA : ∀ m → SideOK m
            → SidesOK (m Data.Maybe.Base.>>= λ A → TR.sideW ns b (proj₂ A) Data.Maybe.Base.>>= λ B → just (J , proj₁ A , proj₁ B , proj₂ B))
        byA (just A) oA = byB A oA (TR.sideW ns b (proj₂ A)) (sideW-ok ns b (proj₂ A) ob)
        byA nothing  oA = tt

    joinP-ok : ∀ k hsC hsN p fr → All OpsV (proj₁ p) → All OpsV (proj₂ p) → SidesOK (TR.joinP k hsC hsN p fr)
    joinP-ok k hsC hsN ([] , cs)                    fr or oc = tt
    joinP-ok k hsC hsN (a ∷ [] , cs)                fr or oc = tt
    joinP-ok k hsC hsN (a ∷ b ∷ [] , cs)            fr or oc = tt
    joinP-ok k hsC hsN (a ∷ b ∷ c ∷ d ∷ r , cs)     fr or oc = tt
    joinP-ok k hsC hsN (a ∷ b ∷ c ∷ [] , cs) fr (oa ∷ ob ∷ ot ∷ []) oc =
      byC (TR.words TR.sym hsC [] (map TR.fieldsLast cs) fr) (words-ok TR.sym hsC [] (map TR.fieldsLast cs) fr (map-ok TR.fieldsLast fieldsLast-ok oc))
      where
        byN : ∀ cw → OkM (just cw) → ∀ m → OkM m
            → SidesOK (m Data.Maybe.Base.>>= λ n → TR.sidesP hsN a b c (proj₂ (proj₂ n)) (TR.joinT cw n (TR.joinN hsN (proj₁ (proj₂ cw)) (proj₁ (proj₂ n)))))
        byN cw ocd (just n) ond =
          sidesOf-ok (hsN ++ proj₂ (proj₂ (TR.joinT cw n (TR.joinN hsN (proj₁ (proj₂ cw)) (proj₁ (proj₂ n)))))) a b
            (TR.joinW hsN (c ∷ []) (proj₂ (proj₂ n)) (TR.joinT cw n (TR.joinN hsN (proj₁ (proj₂ cw)) (proj₁ (proj₂ n)))))
            (joinW-ok hsN (c ∷ []) (proj₂ (proj₂ n)) (TR.joinT cw n (TR.joinN hsN (proj₁ (proj₂ cw)) (proj₁ (proj₂ n))))
              (++⁺ ocd (mv′-ok (TR.joinN hsN (proj₁ (proj₂ cw)) (proj₁ (proj₂ n))) (proj₁ (proj₂ cw))))
              (++⁺ ond (mv′-ok (TR.joinN hsN (proj₁ (proj₂ cw)) (proj₁ (proj₂ n))) (proj₁ (proj₂ n)))) (ot ∷ []))
            oa ob
        byN cw ocd nothing ond = tt
        byC : ∀ m → OkM m
            → SidesOK (m Data.Maybe.Base.>>= λ cw → TR.words (proj₂ (proj₂ cw)) hsN [] (map (TR.nilOf k) cs) (proj₂ (proj₂ cw) + wC) Data.Maybe.Base.>>= λ n →
                       TR.sidesP hsN a b c (proj₂ (proj₂ n)) (TR.joinT cw n (TR.joinN hsN (proj₁ (proj₂ cw)) (proj₁ (proj₂ n)))))
        byC (just cw) ocd = byN cw ocd (TR.words (proj₂ (proj₂ cw)) hsN [] (map (TR.nilOf k) cs) (proj₂ (proj₂ cw) + wC))
                              (words-ok (proj₂ (proj₂ cw)) hsN [] (map (TR.nilOf k) cs) (proj₂ (proj₂ cw) + wC) (map-ok (TR.nilOf k) (nilOf-ok k) oc))
        byC nothing   ocd = tt

    brtOn-ok : ∀ k rn → CI (TR.brtOn k rn)
    brtOn-ok k (c ∷ _) = tt
    brtOn-ok k []      = tt

    lastP-ok : ∀ k i hs hs′ s → SidesOK s → KidsOK (TR.lastP k i hs hs′ s)
    lastP-ok k i hs hs′ (just ((cc , nc , rc , rn , fr) , A , B , fr′)) ((occ , onc , orc) , oA , oB) =
      lastT-ok k i fr
      , keeps-ok hs _ (lastL-ok i _ (tt , pops-ok hs′ _ (seqI-ok cc _ occ tt)))
        ∷ seqI-ok nc _ onc tt ∷ seqI-ok rc _ orc (brtOn-ok k rn) ∷ oA ∷ oB ∷ []
    lastP-ok k i hs hs′ nothing o = tt

    preL-ok : ∀ k i before (j : List (VIns ℕ) × List (VIns ℕ) × List (VIns ℕ) × List ℕ × ℕ) → JoinOK (just j) → ∀ m → KidsOK m
            → KidsOK (TR.preL k i before j m)
    preL-ok k i before (cc , nc , rc , rn , fr) (occ , onc , orc) (just (lc , lbs , fr′)) (olc , olbs) =
      (tt , tt)
      , keeps-ok (x ∷ before) _ (tt , tt , popsTo-ok (x ∷ before) (TR.freshL (suc fr′) (suc (length before))) (seqI cc (jmp (TR.joinL k nc) [])) (seqI-ok cc _ occ tt))
        ∷ seqI-ok nc _ onc tt ∷ seqI-ok rc lc orc olc ∷ olbs
    preL-ok k i before j oj nothing om = tt

    earlyK-ok : ∀ k i before (z : List (VIns ℕ) × List ℕ × ℕ) → All OI (proj₁ z) → ∀ m → KidsOK m → KidsOK (TR.earlyK k i before z m)
    earlyK-ok k i before z oz (just (rc , rbs , fr)) (orc , orbs) =
      (tt , tt)
      , keeps-ok (x ∷ before) _ (tt , tt , popsTo-ok (x ∷ before) (TR.freshL (suc fr) (suc (length before))) (jmp (TR.nextL k) []) tt)
        ∷ seqI-ok (proj₁ z ++ TR.moves (TR.ans k) (proj₁ (proj₂ z))) _ (++⁺ oz (moves-ok (TR.ans k) (proj₁ (proj₂ z)))) tt
        ∷ orc ∷ orbs
    earlyK-ok k i before z oz nothing om = tt

    module _ (od : All OpsV nodes) where
      lastBy-ok : ∀ t k i hs fr → KidsOK (TR.lastBy t k i hs fr)
      lastBy-ok rets k i hs fr =
        lastJ-ok k i hs (TR.freshL fr (length hs)) _
          (joinK-ok true k (TR.freshL fr (length hs)) hs (proj₁ TR.split) (fr + length hs) (proj₁ (split-ok od)))
      lastBy-ok pick k i hs fr =
        let c = cutsX-ok k (TR.b₀ + length hs) (proj₁ TR.split) [] (proj₁ (split-ok od)) [] in
        lastP-ok k i hs (TR.freshL fr (length hs)) _
          (joinP-ok k (TR.freshL fr (length hs)) hs (TR.cutsX k (TR.b₀ + length hs) (proj₁ TR.split) []) (fr + length hs) (proj₁ c) (proj₂ c))

      lastKid-ok : ∀ k i hs fr → KidsOK (TRF.lastKid k i hs fr)
      lastKid-ok k i hs fr = lastBy-ok tl k i hs fr

      preJ-ok : ∀ k i l before j → JoinOK j → KidsOK (TRF.preJ k i l before j)
      preJ-ok k i l before (just j) oj =
        preL-ok k i before j oj _ (lastKid-ok (suc k) l (proj₁ (proj₂ (proj₂ (proj₂ j)))) (proj₂ (proj₂ (proj₂ (proj₂ j)))))
      preJ-ok k i l before nothing  oj = tt

      fromKid-ok : ∀ k ks′ before fr → KidsOK (TRF.fromKid k ks′ before fr)
      fromKid-ok k []        before fr = tt
      fromKid-ok k (i ∷ [])  before fr =
        by (TR.words TR.sym [] [] (proj₂ TR.split) fr) (words-ok TR.sym [] [] (proj₂ TR.split) fr (proj₂ (split-ok od)))
        where
          byL : ∀ (p : List (VIns ℕ) × List ℕ × ℕ) → All OI (proj₁ p) → ∀ m → KidsOK m
              → KidsOK (Data.Maybe.Base.map (λ l → seqI (proj₁ p) (proj₁ l) , proj₂ l) m)
          byL p op (just (c , bs , n)) (oc , obs) = seqI-ok (proj₁ p) c op oc , obs
          byL p op nothing             om         = tt
          by : ∀ m → OkM m → KidsOK (m Data.Maybe.Base.>>= λ p → Data.Maybe.Base.map (λ l → seqI (proj₁ p) (proj₁ l) , proj₂ l) (TRF.lastKid k i (proj₁ (proj₂ p)) (proj₂ (proj₂ p))))
          by (just p) op = byL p op (TRF.lastKid k i (proj₁ (proj₂ p)) (proj₂ (proj₂ p))) (lastKid-ok k i (proj₁ (proj₂ p)) (proj₂ (proj₂ p)))
          by nothing  op = tt
      fromKid-ok k (i ∷ l ∷ []) before fr =
        preJ-ok k i l before (TR.joinK false k [] [] (proj₂ TR.split) fr) (joinK-ok false k [] [] (proj₂ TR.split) fr (proj₂ (split-ok od)))
      fromKid-ok k (i ∷ t@(j ∷ l ∷ ls)) before fr =
        by (TR.words TR.sym [] [] nils fr) (words-ok TR.sym [] [] nils fr on) (λ fr′ → fromKid-ok (suc k) t (before ++ TR.ans k) fr′)
        where
          by : ∀ m → OkM m → (∀ fr′ → KidsOK (TRF.fromKid (suc k) t (before ++ TR.ans k) fr′))
             → KidsOK (m Data.Maybe.Base.>>= λ z → TR.earlyK k i before z (TRF.fromKid (suc k) t (before ++ TR.ans k) (proj₂ (proj₂ z))))
          by (just z) oz ih = earlyK-ok k i before z oz _ (ih (proj₂ (proj₂ z)))
          by nothing  oz ih = tt


      -- ★ the node function
      node-ops : FunOK TRF.nodeFun
      node-ops = by (TRF.fromKid 0 ks [] (TR.sym + TR.b₀)) (fromKid-ok 0 ks [] (TR.sym + TR.b₀))
        where
          by : ∀ m → KidsOK m
             → FunOK (Data.Maybe.Base.map (λ r → Lowering.mkFun U ncty (Once.CCC.Label.e-fn g) (x ∷ [])
                        (Once.LinCore.VCode.Syntax.vroom (TR.room (length (proj₂ TR.split))) ⨾ proj₁ r
                        , st (proj₂ (proj₂ r)) (map (Once.LinCore.VCode.Syntax.vblock []) (proj₁ (proj₂ r))))) m)
          by (just (c , bs , n)) (oc , obs) = (tt , oc) , Data.List.Relation.Unary.All.Properties.map⁺ obs
          by nothing             o          = tt

      -- ★ the fold's own function
      fold-ops : ∀ j ps → FunOK (TR.foldFun j ps)
      fold-ops j ps = by (TR.words TR.sym [] [] nils (TR.sym + TR.b₀)) (words-ok TR.sym [] [] nils (TR.sym + TR.b₀) on)
        where
          by : ∀ m → OkM m
             → FunOK (Data.Maybe.Base.map (λ z → Lowering.mkFun U ncty (Once.CCC.Label.e-fn (Once.LinCore.Lower.nameOf fmt bw j)) ps
                        (Once.LinCore.VCode.Syntax.brt x 1 [] 0 []
                        , st (proj₂ (proj₂ z))
                            (Once.LinCore.VCode.Syntax.vblock [] (Once.LinCore.VCode.Syntax.vcall g (x ∷ []) (TR.ans 0) ⨾ ret (TR.ans 0))
                             ∷ Once.LinCore.VCode.Syntax.vblock [] (seqI (proj₁ z) (ret (proj₁ (proj₂ z)))) ∷ []))) m)
          by (just z) oz = tt , ((tt , tt) ∷ seqI-ok (proj₁ z) _ oz tt ∷ [])
          by nothing  oz = tt

      -- ★★ both

      fns-ops : ∀ j ps → FunsOK (TRF.fns j ps)
      fns-ops j ps = by (TR.foldFun j ps) (fold-ops j ps)
        where
          byN : ∀ o → AllF OI o → ∀ m → FunOK m → FunsOK (Data.Maybe.Base.map (λ i → o ∷ i ∷ []) m)
          byN o oo (just i) oi = oo ∷ oi ∷ []
          byN o oo nothing  oi = tt
          by : ∀ m → FunOK m → FunsOK (m Data.Maybe.Base.>>= λ o → Data.Maybe.Base.map (λ i → o ∷ i ∷ []) TRF.nodeFun)
          by (just o) oo = byN o oo TRF.nodeFun node-ops
          by nothing  oo = tt

  ------------------------------------------------------------------------
  -- 4. The source: the recursion's normal forms hold only the universe's ops
  ------------------------------------------------------------------------

  module Src (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) where
    open Once.LinCore.VCode.Arm.Monoid.AddInUniverse.S fmt bw U kin
      using (OkV; RunOK; nf-ops; envOf-ok; ok-unit; ok-pair; ok-inl; ok-inr; ok-var; ok-hidden; ok-app; ok-lit; ok-op;
             ok-lam1; ok-lamω; ok-lamωᶜ; ok-ct; ok-in; ok-cond)
    open In U using (CIn)

    ok-ops : ∀ {v B} → OkV v B → OpsV v
    ok-ops ok-unit             = tt
    ok-ops (ok-pair a b)       = ok-ops a , ok-ops b
    ok-ops (ok-inl _)          = tt
    ok-ops (ok-inr _)          = tt
    ok-ops ok-var              = tt
    ok-ops ok-hidden           = tt
    ok-ops (ok-app _)          = tt
    ok-ops ok-lit              = tt
    ok-ops (ok-op _ m a)       = m , ok-ops a
    ok-ops (ok-lam1 _ _)       = tt
    ok-ops (ok-lamω _ _ _)     = tt
    ok-ops (ok-lamωᶜ _ _ _)    = tt
    ok-ops (ok-ct _)           = tt
    ok-ops (ok-in _)           = tt
    ok-ops (ok-cond oc oa ob)  = ok-ops oc , ok-ops oa , ok-ops ob

    MP : ∀ {X : Set} → (X → Set) → Maybe X → Set
    MP P nothing  = ⊤
    MP P (just x) = P x

    bind-ok : ∀ {X Y : Set} {Q : Y → Set} (m : Maybe X) (k : X → Maybe Y) → (∀ x → m ≡ just x → MP Q (k x)) → MP Q (m Data.Maybe.Base.>>= k)
    bind-ok nothing  k h = tt
    bind-ok (just x) k h = h x refl

    bind-inv : ∀ {X Y : Set} (m : Maybe X) (k : X → Maybe Y) {y} → (m Data.Maybe.Base.>>= k) ≡ just y → Σ X λ x → m ≡ just x × k x ≡ just y
    bind-inv (just x) k e = x , refl , e
    bind-inv nothing  k ()

    nrm-ok : ∀ {B} (m : Maybe (ℕ × SV)) {z} → RunOK m B → Data.Maybe.Base.map proj₂ m ≡ just z → OpsV z
    nrm-ok nothing        o ()
    nrm-ok (just (_ , y)) o refl = ok-ops o

    -- an answer's words
    words-ops : ∀ A v {vs} → OpsV v → wordsOf A v ≡ just vs → All OpsV vs
    words-ops (A ⊗t B) (sv-pair a b) (oa , ob) e =
      let i1 = bind-inv (wordsOf A a) _ e
          i2 = bind-inv (wordsOf B b) _ (proj₂ (proj₂ i1))
      in Relation.Binary.PropositionalEquality.Core.subst (All OpsV) (Data.Maybe.Properties.just-injective (proj₂ (proj₂ i2)))
           (++⁺ (words-ops A a oa (proj₁ (proj₂ i1))) (words-ops B b ob (proj₁ (proj₂ i2))))
    words-ops (Bt b) v o refl = o ∷ []
    words-ops (A ⊗t B) sv-unit o ()
    words-ops (A ⊗t B) (sv-inl _) o ()
    words-ops (A ⊗t B) (sv-inr _) o ()
    words-ops (A ⊗t B) (sv-var _) o ()
    words-ops (A ⊗t B) sv-hidden o ()
    words-ops (A ⊗t B) (sv-lit _) o ()
    words-ops (A ⊗t B) (sv-op _ _) o ()
    words-ops (A ⊗t B) (sv-lam1 _ _ _) o ()
    words-ops (A ⊗t B) (sv-lamω _ _ _) o ()
    words-ops (A ⊗t B) (sv-lamωᶜ _ _ _) o ()
    words-ops (A ⊗t B) (sv-ct _) o ()
    words-ops (A ⊗t B) (sv-in _) o ()
    words-ops (A ⊗t B) (sv-cond _ _ _) o ()
    words-ops (A ⊗t B) (sv-app _ _) o ()
    words-ops One v o ()
    words-ops Zero v o ()
    words-ops (A ⊕t B) v o ()
    words-ops (Ct l A) v o ()
    words-ops (Fn q g A B) v o ()
    words-ops (Nu F) v o ()
    words-ops (μt F) v o ()

    -- the layer's symbols are values of its type
    answer-ok : ∀ A a → OkV (proj₁ (answer A a)) A
    answer-ok (A ⊗t B) a = ok-pair (answer-ok A a) (answer-ok B (proj₂ (answer A a)))
    answer-ok One a = ok-var
    answer-ok Zero a = ok-var
    answer-ok (Ct l A) a = ok-var
    answer-ok (Fn q g A B) a = ok-var
    answer-ok (Nu F) a = ok-var
    answer-ok (μt F) a = ok-var
    answer-ok (Bt b) a = ok-var
    answer-ok (A ⊕t B) a = ok-var

    ∧-l : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
    ∧-l {true}  e = refl
    ∧-l {false} ()

    ∧-r : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
    ∧-r true  e = e
    ∧-r false ()

    layer-ok : ∀ A G i a → flatL G ≡ true → OkV (proj₁ (Layer.layer A G i a)) (LF∙ G A)
    layer-ok A Idf      i a e = answer-ok A a
    layer-ok A Kone     i a e = ok-unit
    layer-ok A (Kb b)   i a e = ok-var
    layer-ok A (G ⊗f H) i a e =
      ok-pair (layer-ok A G i a (∧-l e))
              (layer-ok A H (proj₁ (proj₂ (Layer.layer A G i a))) (proj₂ (proj₂ (Layer.layer A G i a))) (∧-r (flatL G) e))
    layer-ok A Kzero    i a ()
    layer-ok A (Kμ G)   i a ()
    layer-ok A (G ⊕f H) i a ()

    lay-if : ∀ {G′ G : LF} b c → (if b ∧ c then just G′ else nothing) ≡ just G → b ≡ true × G′ ≡ G
    lay-if true  true  refl = refl , refl
    lay-if true  false ()
    lay-if false c     ()

    LayIn : LTy → LTy → LF → Set
    LayIn A X G = OkV (sv-inl sv-unit) X × OkV (sv-inr (proj₁ (Layer.layer A G 0 (proj₂ (layIn G 0))))) X

    lay-fin : ∀ {A} G′ {G} → flatL G′ ≡ true × G′ ≡ G → LayIn A (LF∙ (Kone ⊕f G′) A) G
    lay-fin {A} G′ (f , refl) = ok-inl ok-unit , ok-inr (layer-ok A G′ 0 (proj₂ (layIn G′ 0)) f)

    lay-in : ∀ {A} F {G} → layerOf F ≡ just G → LayIn A (LF∙ F A) G
    lay-in (Kone ⊕f G′) e = lay-fin G′ (lay-if (flatL G′) (1 Data.Nat.Base.<ᵇ length (kidsOf G′ 0)) e)
    lay-in Idf ()
    lay-in Kone ()
    lay-in Kzero ()
    lay-in (Kb b) ()
    lay-in (Kμ H) ()
    lay-in (Idf ⊕f G) ()
    lay-in (Kzero ⊕f G) ()
    lay-in (Kb b ⊕f G) ()
    lay-in (Kμ H ⊕f G) ()
    lay-in ((H ⊕f H′) ⊕f G) ()
    lay-in ((H ⊗f H′) ⊕f G) ()
    lay-in (G ⊗f H) ()

    -- a flat layer is its own shape (the lent fold's algebra reads the layer at `shapeF`)
    flat-shape : ∀ G → flatL G ≡ true → shapeF G ≡ G
    flat-shape Idf      e = refl
    flat-shape Kone     e = refl
    flat-shape (Kb b)   e = refl
    flat-shape (G ⊗f H) e = cong₂ _⊗f_ (flat-shape G (∧-l e)) (flat-shape H (∧-r (flatL G) e))
    flat-shape Kzero    ()
    flat-shape (Kμ G)   ()
    flat-shape (G ⊕f H) ()

    lay-finS : ∀ {A} G′ {G} → flatL G′ ≡ true × G′ ≡ G → LayIn A (LF∙ (shapeF (Kone ⊕f G′)) A) G
    lay-finS {A} G′ (f , refl) =
      Relation.Binary.PropositionalEquality.Core.subst (λ H → LayIn A (One ⊕t LF∙ H A) G′) (sym (flat-shape G′ f)) (lay-fin G′ (f , refl))

    lay-inS : ∀ {A} F {G} → layerOf F ≡ just G → LayIn A (LF∙ (shapeF F) A) G
    lay-inS (Kone ⊕f G′) e = lay-finS G′ (lay-if (flatL G′) (1 Data.Nat.Base.<ᵇ length (kidsOf G′ 0)) e)
    lay-inS Idf ()
    lay-inS Kone ()
    lay-inS Kzero ()
    lay-inS (Kb b) ()
    lay-inS (Kμ H) ()
    lay-inS (Idf ⊕f G) ()
    lay-inS (Kzero ⊕f G) ()
    lay-inS (Kb b ⊕f G) ()
    lay-inS (Kμ H ⊕f G) ()
    lay-inS ((H ⊕f H′) ⊕f G) ()
    lay-inS ((H ⊗f H′) ⊕f G) ()
    lay-inS (G ⊗f H) ()

    -- ★ the recursion's normal forms
    RQ : Recursion → Set
    RQ r = All OpsV (Recursion.nils r) × All OpsV (Recursion.nodes r)

    -- (a pick's words: the test's parts)
    picked-ops : ∀ m w zs cs → All OpsV zs → All OpsV cs → MP RQ (picked m w zs cs)
    picked-ops m w zs cs oz oc = by (pickParts m w cs) refl
      where
        parts : ∀ {a b c} → All OpsV (sv-cond c a b ∷ []) → All OpsV (a ∷ b ∷ c ∷ [])
        parts ((oc′ , oa , ob) ∷ []) = oa ∷ ob ∷ oc′ ∷ []
        by : ∀ t → pickParts m w cs ≡ t
           → MP RQ (Data.Maybe.Base.map (λ t → recursion 1 zs (proj₁ t ∷ proj₁ (proj₂ t) ∷ proj₂ (proj₂ t) ∷ []) pick) t)
        by (just (a , b , c)) e = oz , parts (Relation.Binary.PropositionalEquality.Core.subst (All OpsV) (pick-cs m w cs e) oc)
        by nothing            e = tt

    rec-ops : ∀ {Γ E X A} (ds : Defs Γ) F (alg : Tm Γ E X A) {Es S T} {k : Codeᴵ (E ∷ Es ∣ A ∷ S) T}
            → (∀ {G} → layerOf F ≡ just G → LayIn A X G) → CIn (compᴵ ds alg k) → MP RQ (recursion? ds F alg)
    rec-ops {E = E} {A = A} ds F alg li c =
      bind-ok (layerOf F) _ λ G eG →
      bind-ok (widthOf A) _ λ w _ →
      bind-ok (normal ds alg (envOf E) (sv-inl sv-unit)) _ λ z ez →
      bind-ok (normal ds alg (envOf E) (sv-inr (proj₁ (Layer.layer A G 0 (proj₂ (layIn G 0)))))) _ λ cc ec →
      bind-ok (wordsOf A z) _ λ zs ezs →
      bind-ok (wordsOf A cc) _ λ cs ecs →
      let ZS = words-ops A z (nrm-ok _ (nf-ops cap ds alg c cap (envOf-ok E) (proj₁ (li eG))) ez) ezs
          CS = words-ops A cc (nrm-ok _ (nf-ops cap ds alg c cap (envOf-ok E) (proj₂ (li eG))) ec) ecs
      in if-ok {P = MP RQ} (Data.Bool.ListAction.all (straight 0) zs ∧ Data.Bool.ListAction.all (straight (proj₂ (layIn G 0) + length (kidsOf G 0) Data.Nat.Base.* w)) cs)
           (ZS , CS)
           (if-ok {P = MP RQ} (Data.Bool.ListAction.all (straight 0) zs) (picked-ops (proj₂ (layIn G 0) + length (kidsOf G 0) Data.Nat.Base.* w) w zs cs ZS CS) tt)

    -- ★★ the tree recursion's functions hold only the universe's ops
    treeAt-ops : ∀ own j x ps F w zs cs tl wC m → All OpsV zs → All OpsV cs → FunsOK (Lowering.treeAt U ncty own j x ps F w zs cs tl wC m)
    treeAt-ops own j x ps F w zs cs tl wC (just (p , qs)) oz oc =
      if-ok {P = FunsOK} (Lowering.treeFields U ncty F Data.Nat.Base.≡ᵇ wC)
        (T.fns-ops own x wC w (p ∷ Data.List.Base.reverse qs) (Once.LinCore.Lower.nameR fmt bw j) zs cs tl oz oc j ps) tt
    treeAt-ops own j x ps F w zs cs tl wC nothing oz oc = tt

    tree-ops : ∀ own j x ps F m → MP RQ m → FunsOK (Lowering.treeRecursion U ncty own j x ps F m)
    tree-ops own j x ps F (just (recursion w zs cs tl)) (oz , oc) = treeAt-ops own j x ps F w zs cs tl (Once.LinCore.VCode.Compile.Lower.cellW fmt bw (Once.LinCore.VCode.Compile.Lower.muLay fmt bw F) (Once.LinCore.Core.Values.wsz fmt bw (LF∙ F (μt F)))) (Once.LinCore.VCode.Compile.Lower.treeOf fmt bw F) oz oc
    tree-ops own j x ps F nothing o = tt

    ------------------------------------------------------------------------
    -- 5. ★★ The rec key: its block's function and the recursion's own hold only the universe's ops
    ------------------------------------------------------------------------

    private
      OI′ : VIns ℕ → Set
      OI′ = OpIn U

    -- the wrapper in the block's place: the recursion's first function, else the block's own
    wrap-ops : ∀ j m d → FunsOK m → AllF OI′ d → AllF OI′ (Lowering.recWrap U ncty j m d)
    wrap-ops j (just (w ∷ ws)) d (ow ∷ _) od = ow
    wrap-ops j (just [])       d o        od = od
    wrap-ops j nothing         d o        od = od

    -- the functions after it, renamed
    more-ops : ∀ j m → FunsOK m → All (AllF OI′) (Lowering.recMore U ncty j m)
    more-ops j (just (_ ∷ gs)) (_ ∷ og) = Data.List.Relation.Unary.All.Properties.map⁺ og
    more-ops j (just [])       o        = []
    more-ops j nothing         o        = []

    rec-more : ∀ j b → b ≡ true → ∀ m → FunsOK m → All (AllF OI′) (Lowering.recMore U ncty j (if b then m else nothing))
    rec-more j true refl m o = more-ops j m o

    -- the recursion's form: its gate, then the tree recursion
    form-ops : ∀ own j x ps {Γ E X A} (ds : Defs Γ) F (alg : Tm Γ E X A) {Es S T} {k : Codeᴵ (E ∷ Es ∣ A ∷ S) T}
             → (∀ {G} → layerOf F ≡ just G → LayIn A X G) → CIn (compᴵ ds alg k) → FunsOK (Lowering.recForm U ncty own j x ps ds F A alg)
    form-ops own j x ps ds F alg li c =
      if-ok {P = FunsOK} (Once.LinCore.VCode.Compile.Lower.recGate fmt bw ds F alg) (tree-ops own j x ps F (recursion? ds F alg) (rec-ops ds F alg li c)) tt

    -- (plan 0.159 arm 5 B0) the recursion takes no written list: the list write's gate is shut where its is open
    gate-shut : ∀ {X : Set} t (m : Maybe X) r → t ∧ (Data.Maybe.Base.is-nothing m ∧ r) ≡ true
              → t ∧ Data.Maybe.Base.is-just m ≡ false
    gate-shut false m        r ()
    gate-shut true  (just x) r ()
    gate-shut true  nothing  r e = refl

    -- (the other tree walks B0) the recursion's gate shuts a walk's
    walk-shut : ∀ {X : Set} (m : Maybe X) r → Data.Maybe.Base.is-nothing m ∧ r ≡ true → Data.Maybe.Base.is-just m ≡ false
    walk-shut (just x) r ()
    walk-shut nothing  r e = refl

    -- a verdict a recursion's gate passed is `general`
    gen-arm : ∀ (P : Maybe Verdict → Set) v → Once.LinCore.VCode.Compile.Lower.genOf fmt bw v ≡ true → (∀ g → P (just (general g))) → P v
    gen-arm P (just (general g))        e h = h g
    gen-arm P (just (forward-monoid _)) () h
    gen-arm P (just (store-map _))      () h
    gen-arm P nothing                   () h

    -- ★★ a rec key (`recOn`), its algebra's code the universe's (`In.AIn`): its block's function (`blockFun`, the
    -- wrapper) and the functions after it (`recMore`), the block's own code where no recursion is formed
    rec-arm : ∀ {σ} (κ : Key σ) → Once.LinCore.VCode.Compile.Lower.recOn fmt bw κ ≡ true → In.AIn U (σ , κ)
            → (∀ j ev → AllF OI′ (Lowering.lowBlock U ncty j κ ev))
            → ∀ j ev → AllF OI′ (Lowering.blockFun U ncty j κ ev) × All (AllF OI′) (Lowering.recMore U ncty j (Lowering.recFns U ncty j κ))
    rec-arm κ@(kfold ds F {E} {A} alg) r a low j ev =
      gen-arm (λ v → AllF OI′ (Lowering.armOr U ncty ds j F alg ev v)) (Once.LinCore.VCode.Compile.Lower.verdictOf fmt bw κ) (∧-l r)
        (λ g → wrap-ops j _ _ (form-ops true j (wsz E) (Data.List.Base.upTo (wsz E) ++ wsz E ∷ []) ds F alg (lay-in F) a)
                 (Relation.Binary.PropositionalEquality.Core.subst (λ w → AllF OI′ (Lowering.listOr U ncty j w (Lowering.listOr U ncty j (Lowering.listArm? U ncty ds j F alg) (Lowering.lowBlock U ncty j κ ev))))
                    (sym (Lowering.walkArm-off U ncty ds j F alg (walk-shut (treeFold? ds F alg) _ (∧-r (Once.LinCore.VCode.Compile.Lower.genOf fmt bw (Once.LinCore.VCode.Compile.Lower.verdictOf fmt bw κ)) r))))
                 (Relation.Binary.PropositionalEquality.Core.subst (λ l → AllF OI′ (Lowering.listOr U ncty j l (Lowering.lowBlock U ncty j κ ev)))
                    (sym (Lowering.listArm-off U ncty ds j F alg
                       (gate-shut _ (listWrite? ds F alg) _
                          (∧-r (Once.LinCore.VCode.Compile.Lower.genOf fmt bw (Once.LinCore.VCode.Compile.Lower.verdictOf fmt bw κ)) r))))
                    (low j ev))))
      , rec-more j (Once.LinCore.VCode.Compile.Lower.genOf fmt bw (Once.LinCore.VCode.Compile.Lower.verdictOf fmt bw κ)) (∧-l r) _
          (form-ops true j (wsz E) (Data.List.Base.upTo (wsz E) ++ wsz E ∷ []) ds F alg (lay-in F) a)
    rec-arm κ@(kbfold ds F {E} {A} p alg) r a low j ev =
      gen-arm (λ v → AllF OI′ (Lowering.lentArmOr U ncty ds j F p alg ev v)) (Once.LinCore.VCode.Compile.Lower.verdictOf fmt bw κ) (∧-l r)
        (λ g → wrap-ops j _ _ (form-ops false j (wsz E) (wsz E ∷ Data.List.Base.upTo (wsz E)) ds F alg (lay-inS F) a)
                 (Relation.Binary.PropositionalEquality.Core.subst (λ w → AllF OI′ (Lowering.listOr U ncty j w (Lowering.listOr U ncty j (Lowering.lentListArm? U ncty ds j F alg) (Lowering.lowBlock U ncty j κ ev))))
                    (sym (Lowering.lentWalkArm-off U ncty ds j F alg (walk-shut (treeFold? ds F alg) _ (∧-r (Once.LinCore.VCode.Compile.Lower.genOf fmt bw (Once.LinCore.VCode.Compile.Lower.verdictOf fmt bw κ)) r))))
                 (Relation.Binary.PropositionalEquality.Core.subst (λ l → AllF OI′ (Lowering.listOr U ncty j l (Lowering.lowBlock U ncty j κ ev)))
                    (sym (Lowering.lentListArm-off U ncty ds j F alg
                       (gate-shut _ (listWrite? ds F alg) _
                          (∧-r (Once.LinCore.VCode.Compile.Lower.genOf fmt bw (Once.LinCore.VCode.Compile.Lower.verdictOf fmt bw κ)) r))))
                    (low j ev))))
      , rec-more j (Once.LinCore.VCode.Compile.Lower.genOf fmt bw (Once.LinCore.VCode.Compile.Lower.verdictOf fmt bw κ)) (∧-l r) _
          (form-ops false j (wsz E) (wsz E ∷ Data.List.Base.upTo (wsz E)) ds F alg (lay-inS F) a)
    rec-arm (kbody1 _ _ _) () a low j ev
    rec-arm (kbodyω _ _ _) () a low j ev
    rec-arm (kobs _ _ _) () a low j ev
    rec-arm (kcopy _) () a low j ev
    rec-arm (kfree _) () a low j ev
    rec-arm (ktr1 _ _ _) () a low j ev
    rec-arm (ktrω _ _ _) () a low j ev
    rec-arm (ktro _ _ _) () a low j ev
    rec-arm (ktrc _ _) () a low j ev
    rec-arm (ktrf _ _) () a low j ev
