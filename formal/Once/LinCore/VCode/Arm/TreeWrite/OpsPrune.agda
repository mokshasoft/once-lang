-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.OpsPrune — plan 0.159, the other tree walks: ★ A COVERED TREE PRUNE'S FUNCTION, OWNED OR
-- LENT, WRITES ONLY THE UNIVERSE'S OPS (`Image.Ops.OpIn`): what `Passes.OpsKept` narrows `Image.ProgramOps.ArmOps` by,
-- over the map's pieces (`Ops.TWO.Code`, `OpsB.TWOB.CodeB`). Where the cover reads the key (`CoverPrune.CP.CovP`) the key's
-- block is the prune's function (`block-prune`, `block-pruneB`); its op-writing pieces are the kept node's words, as the
-- map's, and the test's code, the root's and the loop's (`svCE-ok`): both the algebra's normal form's (the node `cond t k o`,
-- whose ops are the algebra's code's). The cut tree's in-line free writes none (`TreeWalk.FreeOps`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; nothing; is-just; is-nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.OpsPrune (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; One; LF; LTy; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; cap; sv-in; sv-inr)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; fieldsOf; treeFold?)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; allK; module In)
open import Once.LinCore.Image.Machine fmt bw using (Key; kfold; kbfold; bsig)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; walkOn; genOf; verdictOf; recOn; recGate)
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.EveryInstruction
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; module VBlock; vblock)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune fmt ans bw using (condOf; module CP)
open import Once.LinCore.VCode.Arm.TreeWrite.Ops fmt ans bw using (module TWO)
open import Once.LinCore.VCode.Arm.TreeWrite.OpsB fmt ans bw using (module TWOB)
import Once.LinCore.VCode.Arm.TreeWalk.FreeOps
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.VCode.Arm.Monoid.AddInUniverse

module TWP {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) where
  open Lowering U ncty using (blockFun; recMore; recFns; recFns-off; seqI; svCE; envF; readsF; module TreeWrite; module TreeNames)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO fmt bw {FS} U ncty using (OpsV; OkM; svCE-ok)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO.Src fmt bw {FS} U ncty kin using (ok-ops)
  open Once.LinCore.VCode.Arm.Monoid.AddInUniverse.S fmt bw U kin using (OkV; nf-ops; envOf-ok; ok-in; ok-inr; ok-cond)
  open TWO {FS} U ncty kin using (OI; ∧-l; okv-of; allC-seqI; fields-ok; lay-ok; module Code)
  open TWOB {FS} U ncty kin using (lay-okS; module CodeB)
  open Once.LinCore.VCode.Arm.TreeWalk.FreeOps.FO fmt bw {FS} U ncty using (lines-ok)
  open CP U ncty using (CovP; module CovP; tf-prune; block-prune; block-pruneB)
  open In U using (AIn)
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)

  private
    -- a test's node: its test's and its kept node's ops the node's
    parts : ∀ {t k o A} inr → OkV (condOf inr t k o) A → OpsV t × OkV k A
    parts false (ok-cond ot ok oo) = ok-ops ot , ok
    parts true  (ok-cond ot oo ok) = ok-ops ot , ok

  -- ★ the prune's code at a layer: the test's, and the blocks around the kept node's words `is`
  module CodeP (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (FO : All OpsV fs) (t : SV) (OT : OpsV t) (inr : Bool) where
    open TreeWrite x wC p qs fs using (loads; way; off; module Prune; module PruneB)
    open TreeNames x using (flds)
    open Code x wC p qs fs FO using (lds; childK-ok)
    open CodeB x wC p qs fs FO using (push-ok)
    module P = Prune t inr
    module PB = PruneB t inr

    way-ok : ∀ i g k c → AllC OI (way i g k c)
    way-ok true  g k c = _
    way-ok false g k c = _

    -- the test's code, its words loaded first
    test-ok : ∀ n {ts g f} → svCE t (envF flds) n ≡ just (ts , g ∷ [] , f) → ∀ k c → AllC OI (seqI (loads (readsF t []) ++ ts) (way inr g k c))
    test-ok n {ts} {g} e k c = allC-seqI (loads (readsF t []) ++ ts) (way inr g k c) (++⁺ (lds (readsF t [])) (subst OkM e (svCE-ok t OT (envF flds) n)))
                                         (way-ok inr g k c)

    -- the owned walk's waiting children: each pushed as its link's address
    waits-ok : ∀ u n rs → AllC OI (P.D.Apart.waits u u (TreeWrite.childK x wC p qs fs u) (TreeWrite.pushAddr x wC p qs fs x) n rs)
    waits-ok u n []       = _ , childK-ok x p _ _
    waits-ok u n (r ∷ rs) = childK-ok u r _ _

    wblocks-ok : ∀ u n rs → All (AllC OI) (P.D.Apart.blocks u u (TreeWrite.childK x wC p qs fs u) (TreeWrite.pushAddr x wC p qs fs x) n rs)
    wblocks-ok u n []       = []
    wblocks-ok u n (r ∷ rs) = push-ok x (off r) _ _ ∷ waits-ok u (2 + n) rs ∷ wblocks-ok u (2 + n) rs

    -- code in blocks without parameters
    bodies : ∀ {cs : List (VCode ℕ)} → All (AllC OI) cs
           → All (λ b → AllC OI (VBlock.body b)) (Data.List.map (vblock []) cs)
    bodies []       = []
    bodies (o ∷ os) = o ∷ bodies os

    -- ★ the owned prune's function
    fun-ok : ∀ j ps {rs rg f₁ ts g f₂ is fr} → svCE t (envF flds) (flds + wC) ≡ just (rs , rg ∷ [] , f₁) → svCE t (envF flds) f₁ ≡ just (ts , g ∷ [] , f₂)
           → All OI is → AllF OI (P.pruneFun j ps rs rg ts g (is , fr))
    fun-ok j ps {f₁ = f₁} {is = is} {fr} re te io =
      _ , ++⁺ ( (_ , _ , _ , test-ok (flds + wC) re _ _)
              ∷ test-ok f₁ te _ _
              ∷ allC-seqI is (P.D.nextC fr) io (waits-ok fr (P.D.waitL fr) qs)
              ∷ ++⁺ (bodies (wblocks-ok fr (P.D.waitL fr) qs)) (_ ∷ _ ∷ _ ∷ []))
              (_ ∷ _ ∷ _ ∷ _ ∷ lines-ok x wC p qs P.freeL qs ∷ _ ∷ _ ∷ [])

    -- ★ the lent prune's function
    funB-ok : ∀ j ps {rs rg f₁ ts g f₂ is fr} → svCE t (envF flds) (flds + wC) ≡ just (rs , rg ∷ [] , f₁) → svCE t (envF flds) f₁ ≡ just (ts , g ∷ [] , f₂)
            → All OI is → AllF OI (PB.pruneBFun j ps rs rg ts g (is , fr))
    funB-ok j ps {f₁ = f₁} {is = is} re te io =
      _ , ++⁺ ( _
              ∷ test-ok f₁ te _ _
              ∷ _
              ∷ allC-seqI is PB.W.nextC io (CodeB.waits-ok x wC p qs fs FO 2 PB.W.waitL qs)
              ∷ ++⁺ (CodeB.wblocks-ok x wC p qs fs FO 2 PB.W.waitL qs) (_ ∷ _ ∷ _ ∷ []))
              (_ ∷ test-ok (flds + wC) re _ _ ∷ _ ∷ _ ∷ [])

  -- ★ the ops of a covered prune's test and fields, its node's the universe's
  ops-of : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x own} (C : CovP ds′ G alg x own)
         → OkV (CovP.c C) (μt (Kone ⊕f G)) → OpsV (CovP.t C) × All OpsV (CovP.fs C)
  ops-of {G = G} C oc = proj₁ pk , fields-ok (CovP.fG C) (oy (proj₂ pk)) (CovP.fsE C)
    where
      pk : OpsV (CovP.t C) × OkV (sv-in (sv-inr (CovP.y C))) (μt (Kone ⊕f G))
      pk = parts (CovP.inr C) (subst (λ c → OkV c (μt (Kone ⊕f G))) (CovP.cE C) oc)
      oy : OkV (sv-in (sv-inr (CovP.y C))) (μt (Kone ⊕f G)) → OkV (CovP.y C) (LF∙ G (μt (Kone ⊕f G)))
      oy (ok-in (ok-inr o)) = o

  private
    -- a covered prune's key forms no recursion (its tree walk is read)
    shut : ∀ {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x own} → CovP ds′ G alg x own → recGate ds′ (Kone ⊕f G) alg ≡ false
    shut {ds′ = ds′} {G = G} {alg} C =
      cong (λ t → is-nothing t ∧ (is-nothing (listWrite? ds′ (Kone ⊕f G) alg) ∧ is-just (recursion? ds′ (Kone ⊕f G) alg))) (tf-prune C)

  -- ★★ a covered owned tree prune's block function, and what follows it, hold only the universe's ops
  prune-arm : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
            → walkOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ true → (C : CovP ds′ G alg (wsz E) true)
            → AIn (bsig (just E) (μt (Kone ⊕f G)) (μt (Kone ⊕f G)) , kfold {at = pa} ds′ (Kone ⊕f G) alg)
            → ∀ j ev → AllF OI (blockFun j (kfold {at = pa} ds′ (Kone ⊕f G) alg) ev)
                       × All (AllF OI) (recMore j (recFns j (kfold {at = pa} ds′ (Kone ⊕f G) alg)))
  prune-arm {ds′ = ds′} {E} {G} {pa} {alg} w C a j ev =
      subst (AllF OI) (sym (block-prune j {ds′ = ds′} {E} {G} {pa} {alg} ev C w))
            (CodeP.fun-ok (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (proj₂ os) (CovP.t C) (proj₁ os) (CovP.inr C) j (upTo (wsz E) ++ wsz E ∷ []) (CovP.rsE C) (CovP.tsE C)
               (Code.inPlace-ok (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (proj₂ os) (readsF (CovP.t C) []) (CovP.fr₂ C) (CovP.isE C)))
    , subst (λ m → All (AllF OI) (recMore j m)) (sym (recFns-off j (kfold {at = pa} ds′ (Kone ⊕f G) alg) off)) []
    where
      os : OpsV (CovP.t C) × All OpsV (CovP.fs C)
      os = ops-of C (okv-of _ (nf-ops cap ds′ alg a cap (envOf-ok E) (ok-inr (lay-ok (CovP.fG C) 0))) (CovP.nodeT C))
      off : recOn (kfold {at = pa} ds′ (Kone ⊕f G) alg) ≡ false
      off = cong₂ _∧_ (∧-l (genOf (verdictOf (kfold {at = pa} ds′ (Kone ⊕f G) alg))) w) (shut C)

  -- ★★ …and a covered lent one's
  prune-armB : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
                 {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
             → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (C : CovP ds′ G alg (wsz E) false)
             → AIn (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (μt (Kone ⊕f G)) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg)
             → ∀ j ev → AllF OI (blockFun j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ev)
                        × All (AllF OI) (recMore j (recFns j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg)))
  prune-armB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C a j ev =
      subst (AllF OI) (sym (block-pruneB j {ds′ = ds′} {E} {G} {pa} {p} {alg} ev C w))
            (CodeP.funB-ok (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (proj₂ os) (CovP.t C) (proj₁ os) (CovP.inr C) j (wsz E ∷ upTo (wsz E)) {fr = CovP.fr C} (CovP.rsE C) (CovP.tsE C)
               (CodeB.into-ok (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (proj₂ os) (readsF (CovP.t C) []) _ (CovP.fr₂ C)
                  (CodeB.words-ok (wsz E) (wCT G) (CovP.p C) (CovP.qs C) (CovP.fs C) (proj₂ os)) (CovP.isE C)))
    , subst (λ m → All (AllF OI) (recMore j m)) (sym (recFns-off j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) off)) []
    where
      os : OpsV (CovP.t C) × All OpsV (CovP.fs C)
      os = ops-of C (okv-of _ (nf-ops cap ds′ alg a cap (envOf-ok (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (ok-inr (lay-okS (CovP.fG C) 0))) (CovP.nodeT C))
      off : recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ false
      off = cong₂ _∧_ (∧-l (genOf (verdictOf (kbfold {at = pa} ds′ (Kone ⊕f G) p alg))) w) (shut C)
