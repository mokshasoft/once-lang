-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.OpsB — plan 0.159, the other tree walks, map B51: ★ A COVERED LENT TREE MAP'S
-- FUNCTION WRITES ONLY THE UNIVERSE'S OPS (`Image.Ops.OpIn`), `Ops.TWO.map-arm`'s form for the copy: where the lent
-- cover reads the key (`CoverB.CNB.CovNB`) the key's block is the copy's function (`CNB.block-mapB`); its one
-- op-writing piece is the node block's writes into the copy (`TreeWrite.intoCopy`): each own word's code (`svCE`,
-- `RO.svCE-ok`), the word a field of the node's normal form, whose ops are the algebra's code's
-- (`AddInUniverse.nf-ops`). The walk's own blocks write none. No recursion is formed (its gate shut).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; upTo; filterᵇ; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; map; is-just; is-nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.OpsB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; One; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; envOf; cap; sv-in; sv-inr)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; treeFold?; tnode)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Recognise.ListWrite fmt using (listWrite?)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; allK; module In)
open import Once.LinCore.Image.Machine fmt bw using (kbfold; bsig)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; walkOn; genOf; verdictOf; recOn; recGate)
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.EveryInstruction
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; VBlock; module VBlock; vblock; _⨾_; vld; vst)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.Cover fmt ans bw using (tf-node)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB fmt ans bw using (module CNB)
open import Once.LinCore.VCode.Arm.TreeWrite.Ops fmt ans bw using (module TWO)
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.VCode.Arm.Monoid.AddInUniverse

module TWOB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
            (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) where
  open Lowering U ncty using (blockFun; recMore; recFns; recFns-off; seqI; svCE; envF; readsF; module TreeWrite; module TreeNames)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO fmt bw {FS} U ncty using (OpsV; OkM; svCE-ok)
  open Once.LinCore.VCode.Arm.Monoid.AddInUniverse.S fmt bw U kin using (OkV; RunOK; nf-ops; envOf-ok; ok-in; ok-inr; ok-var; ok-unit; ok-pair)
  open TWO {FS} U ncty kin using (OI; fields-ok; lay-ok; module Code)
  open CNB U ncty using (CovNB; module CovNB; block-mapB)
  open In U using (AIn)
  open Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)

  private
    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  e = refl
    ∧-l false ()

    okv-of : ∀ {B} (m : Maybe (ℕ × SV)) {z} → RunOK m B → map proj₂ m ≡ just z → OkV z B
    okv-of nothing        o ()
    okv-of (just (_ , y)) o refl = o

    -- (a lent layer's fields, read as variables at its shape)
    lay-okS : ∀ {G X} → Flat G → ∀ n → OkV (proj₁ (layIn G n)) (LF∙ (shapeF G) X)
    lay-okS f-id n = ok-var
    lay-okS f-one n = ok-unit
    lay-okS f-b n = ok-var
    lay-okS (f-pair {A} fa fb) n = ok-pair (lay-okS fa n) (lay-okS fb (proj₂ (layIn A n)))

    allC-seqI : (is : List (VIns ℕ)) (k : VCode ℕ) → All OI is → AllC OI k → AllC OI (seqI is k)
    allC-seqI []       k ps ok = ok
    allC-seqI (i ∷ is) k (p ∷ ps) ok = p , allC-seqI is k ps ok

  -- ★★ the copy's code at a layer: its writes into the copy, and its blocks, the universe's ops where the fields' are
  module CodeB (x wC p : ℕ) (qs : List ℕ) (fs : List SV) (FO : All OpsV fs) where
    open TreeWrite x wC p qs fs using (words; kid; put; intoCopy; loads; missing; module CopyD; copyFun; pushAt; pushAddr; off; src; m)
    open TreeNames x using (flds; t)

    -- (a waiting child's load into the copy)
    ldW : ℕ → VCode ℕ → VCode ℕ
    ldW q k = vld t x (off (src q)) ⨾ vst m (off q) t ⨾ k
    module W = CopyD 1

    words-ok : All (λ w → OpsV (proj₂ w)) words
    words-ok = Code.words-ok x wC p qs fs FO (filterᵇ (λ i → not (kid i)) (upTo (length fs)))

    lds : ∀ is → All OI (loads is)
    lds []       = []
    lds (i ∷ is) = _ ∷ lds is

    into-ok : ∀ have ws fr → All (λ w → OpsV (proj₂ w)) ws → ∀ {c f′} → intoCopy have ws fr ≡ just (c , f′) → All OI c
    into-ok have []             fr _          refl = []
    into-ok have ((i , e) ∷ ws) fr (oe ∷ oes) {c} {f′} q = at (svCE e (envF flds) fr) (svCE-ok e oe (envF flds) fr) q
      where
        at : ∀ mm → OkM mm → map (λ q → loads (missing have (readsF e [])) ++ proj₁ q , proj₂ q) (put m i mm (intoCopy (have ++ readsF e []) ws))
                               ≡ just (c , f′) → All OI c
        at (just (is , (v ∷ []) , fr₁)) om q′ = bm (intoCopy (have ++ readsF e []) ws fr₁) refl q′
          where
            bm : ∀ r → intoCopy (have ++ readsF e []) ws fr₁ ≡ r
               → map (λ q → loads (missing have (readsF e [])) ++ proj₁ q , proj₂ q) (map (λ q → is ++ vst m (off i) v ∷ proj₁ q , proj₂ q) r) ≡ just (c , f′)
               → All OI c
            bm (just (c₁ , f₁)) e₁ refl = ++⁺ (lds (missing have (readsF e []))) (++⁺ om (_ ∷ into-ok (have ++ readsF e []) ws fr₁ oes e₁))
            bm nothing          _  ()
        at nothing                        _ ()
        at (just (is , [] , fr₁))         _ ()
        at (just (is , v ∷ w ∷ vs , fr₁)) _ ()

    -- the walk's blocks: no op
    push-ok : ∀ c o k → AllC OI k → AllC OI (pushAt c o k)
    push-ok c zero    k ok = _ , ok
    push-ok c (suc o) k ok = _ , _ , ok

    waits-ok : ∀ n rs → AllC OI (W.Apart.waits t ldW (pushAddr m) n rs)
    waits-ok n []       = _
    waits-ok n (r ∷ rs) = _

    wblocks-ok : ∀ n rs → All (λ b → AllC OI (VBlock.body b)) (Data.List.map (vblock []) (W.Apart.blocks t ldW (pushAddr m) n rs))
    wblocks-ok n []       = []
    wblocks-ok n (r ∷ rs) = push-ok m (off r) _ _ ∷ waits-ok (2 + n) rs ∷ wblocks-ok (2 + n) rs

    fun-ok : ∀ j ps is fr → All OI is → AllF OI (copyFun j ps (is , fr))
    fun-ok j ps is fr io =
      _ , ++⁺ (++⁺ (_ ∷ _ ∷ allC-seqI is W.nextC io (waits-ok W.waitL qs) ∷ wblocks-ok W.waitL qs) (_ ∷ _ ∷ _ ∷ [])) (_ ∷ [])

  -- ★★ a covered lent tree map's block function, and what follows it, hold only the universe's ops
  map-armB : ∀ {Γ′} {ds′ : Defs Γ′} {E G} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))}
           → walkOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ true → (C : CovNB ds′ G alg (wsz E))
           → AIn (bsig (just (μt (Kone ⊕f G) ⊗t E)) One (μt (Kone ⊕f G)) , kbfold {at = pa} ds′ (Kone ⊕f G) p alg)
           → ∀ j ev → AllF OI (blockFun j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ev)
                      × All (AllF OI) (recMore j (recFns j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg)))
  map-armB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C a j ev =
      subst (AllF OI) (sym (block-mapB j {ds′ = ds′} {E} {G} {pa} {p} {alg} ev C w))
            (CodeB.fun-ok (wsz E) (wCT G) (CovNB.p C) (CovNB.qs C) (CovNB.fs C) FO j (wsz E ∷ upTo (wsz E)) (CovNB.is C) (CovNB.fr C)
               (CodeB.into-ok (wsz E) (wCT G) (CovNB.p C) (CovNB.qs C) (CovNB.fs C) FO [] _ _
                  (CodeB.words-ok (wsz E) (wCT G) (CovNB.p C) (CovNB.qs C) (CovNB.fs C) FO) (CovNB.cpE C)))
    , subst (λ m → All (AllF OI) (recMore j m)) (sym (recFns-off j (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) off)) []
    where
      OC : OkV (CovNB.c C) (μt (Kone ⊕f G))
      OC = okv-of _ (nf-ops cap ds′ alg a cap (envOf-ok (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (ok-inr (lay-okS (CovNB.fG C) 0))) (CovNB.nodeT C)
      oy : OkV (sv-in (sv-inr (CovNB.y C))) (μt (Kone ⊕f G)) → OkV (CovNB.y C) (LF∙ G (μt (Kone ⊕f G)))
      oy (ok-in (ok-inr o)) = o
      FO : All OpsV (CovNB.fs C)
      FO = fields-ok (CovNB.fG C) (oy (subst (λ c → OkV c (μt (Kone ⊕f G))) (CovNB.cE C) OC)) (CovNB.fsE C)
      TF : treeFold? ds′ (Kone ⊕f G) alg ≡ just (tnode nothing (CovNB.fs C))
      TF = tf-node {E = LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E} {G = G} {ds = ds′} {alg = alg} (CovNB.fG C) (CovNB.kids C) (CovNB.nilS C) (CovNB.nodeT C) (CovNB.sl C) (CovNB.nodeE C)
      shut : recGate ds′ (Kone ⊕f G) alg ≡ false
      shut = cong (λ t → is-nothing t ∧ (is-nothing (listWrite? ds′ (Kone ⊕f G) alg) ∧ is-just (recursion? ds′ (Kone ⊕f G) alg))) TF
      off : recOn (kbfold {at = pa} ds′ (Kone ⊕f G) p alg) ≡ false
      off = cong₂ _∧_ (∧-l (genOf (verdictOf (kbfold {at = pa} ds′ (Kone ⊕f G) p alg))) w) shut
