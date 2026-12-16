-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Owed.Function (was `VFnOwed`, T4b) — plan 0.159 (D724): ★ A KEY NO SUM FOLD'S FINDS ITS
-- BLOCK'S OWN LOWERING. `VCode.Sim.Base.Assembly.BB.Owed.o-fn` at the lowering's program
-- (`Prog`, `VCode.Lowering.FindFunction.FB.Prog` over this module's copies: each block's function and trampolines, D743): a
-- key no recognised sum fold's (`NotSum`) nor another arm's (`NotArm`) is lowered by `blockFun` as the
-- image's code (`lowBlock`), which is the related root's function
-- (`VCode.Sim.Relation.R.rootFun (r-blk p)`), so its index's name finds it (`find-prog`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _<_; s≤s; z≤n)
open import Data.List.Relation.Unary.Any using (here; there)
import Data.Nat
open import Data.Integer.Base using (ℤ)
open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Sim.Owed.Function
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Zero; Defs; LTm; Tm; LF∙; Sig; _⊗t_; _⊕t_; Ct; Fn; Nu; μt; Bt; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (MonoidFold; mfold; mcase; monoidFold?)
open import Once.LinCore.Image.Machine fmt bw using (Key; BSig; bsig; blockᴵ; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; allK; univ; module In; module ProgramW)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; module ProgramV; cellW; muLay; treeOf)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (MonoidInv; monoid-inv; monoid-case; monoid-nat; monoidFold-inv)
open import Once.LinCore.VCode.Sim.Base.WhichCall fmt ans bw using (SumKey; NotSum; NotArm; store-key; tree-key; sk; ck; sn; lk; lo; ln)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead; lentBack; lent?; store-map; storeOr; monoidVerdict)
open import Once.LinCore.CoreOpt.Recognise.Store fmt using (StoreMap; storeFold?)
open import Once.LinCore.CoreOpt.Recognise.LentInversion fmt using (LentInv; lent-case; lent-op; lent-nat; lentRead-inv)
open import Once.LinCore.LabelsI fmt ans bw using (nameOf-inj)
import Once.LinCore.VCode.Lowering.FindFunction
import Once.LinCore.VCode.Sim.Relation

-- ★ D749: the program over the evidence is `vprog`, at a VARIABLE universe equation `eV` (the evidence
-- stuck at `subst … eV`: nothing evaluated). At `refl` (`F.Prog≡vprog`) it is checked by comparing this
-- module's copies only; stated at `refl` directly, both sides are reduced into the evidence (D700)
module GV {Γ} (ds : Defs Γ) (f : LTm Γ One One) (V : Univ) (eV : univ ds f ≡ V) where
  open ProgramW ds f V eV using (U; blocks-all)
  open ProgramV ds f V eV using (funsOf; vprog)

  prog≡ : funsOf (allK U) blocks-all 0 ≡ vprog
  prog≡ = refl

module F {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-all; blocks-in)
  open Lowering U ncty using (blockFun; armOr; lentArmOr; treeFreeOr; lowBlock)
  open In U using (CIn; lookupA)
  open ProgramV ds f (univ ds f) refl using (funsOf; mainV; vprog)
  open Once.LinCore.VCode.Lowering.FindFunction.FB fmt ans bw ds f {FS} ldConst fr using (skip1; find-block0; block-sum; block-lent)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (rootFun; r-blk)

  private
    -- a fold the recogniser reads is a sum fold's key
    sumKey : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) {c g s hf}
           → monoidFold? ds′ F alg ≡ just (mfold c g s hf) → MonoidInv ds′ F alg (mfold c g s hf) → SumKey (kfold {at = pa} ds′ F alg)
    sumKey ds′ F alg q (monoid-inv _) = sk q
    sumKey ds′ F alg q (monoid-nat _) = sn q

    -- (S6a) a fold read as the case form is one too
    caseKey : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) {c z}
            → monoidFold? ds′ F alg ≡ just (mcase c z) → MonoidInv ds′ F alg (mcase c z) → SumKey (kfold {at = pa} ds′ F alg)
    caseKey ds′ F alg q (monoid-case _) = ck q

    -- neither: the monoid recogniser and the store recogniser read nothing, the block is the image's code
    foldLow : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) (e : CIn _) {w}
            → NotSum (kfold {at = pa} ds′ F alg) → (m : Maybe MonoidFold) → monoidFold? ds′ F alg ≡ m
            → (s : Maybe StoreMap) → (∀ {x} → storeOr s (monoidVerdict m w) ≡ store-map x → ⊥)
            → armOr ds′ j F {pa = pa} alg e (just (storeOr s (monoidVerdict m w))) ≡ lowBlock j (kfold {at = pa} ds′ F alg) e
    foldLow j ds′ F alg e ns nothing          q nothing  na = refl
    foldLow j ds′ F alg e ns nothing          q (just x) na = ⊥-elim (na refl)
    foldLow j ds′ F alg e ns (just (mfold c g s hf)) q _ na = ⊥-elim (ns (sumKey ds′ F alg q (monoidFold-inv ds′ F alg q)))
    foldLow j ds′ F alg e ns (just (mcase c z))      q _ na = ⊥-elim (ns (caseKey ds′ F alg q (monoidFold-inv ds′ F alg q)))

    -- (S6b) a lent fold read as an arm is a sum fold's key
    lentKey : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.Base.true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A) {r}
            → lentRead ds′ F alg ≡ just r → LentInv ds′ F alg r → SumKey (kbfold {at = pa} ds′ F p alg)
    lentKey ds′ F p alg q (lent-case _ _) = lk q
    lentKey ds′ F p alg q (lent-op _ _)   = lo q
    lentKey ds′ F p alg q (lent-nat _ _)  = ln q

    -- neither: `lentRead` and `lentBack` read nothing, the block is the image's code
    lentLow : ∀ j {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.Base.true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
              (e : CIn (blockᴵ (kbfold {at = pa} ds′ F p alg))) {w}
            → NotSum (kbfold {at = pa} ds′ F p alg) → (m : Maybe MonoidFold) → lentRead ds′ F alg ≡ m
            → (s : Maybe StoreMap) → (∀ {x} → storeOr s (monoidVerdict m w) ≡ store-map x → ⊥)
            → lentArmOr ds′ j F {pa = pa} p alg e (just (storeOr s (monoidVerdict m w))) ≡ lowBlock j (kbfold {at = pa} ds′ F p alg) e
    lentLow j ds′ F p alg e ns nothing  q nothing  na = refl
    lentLow j ds′ F p alg e ns nothing  q (just x) na = ⊥-elim (na refl)
    lentLow j ds′ F p alg e ns (just r) q _        na = ⊥-elim (ns (lentKey ds′ F p alg q (lentRead-inv ds′ F alg q)))

    -- a type's free that is no tree's loop
    freeLow : ∀ j T (e : CIn (blockᴵ (kfree T))) → NotArm (kfree T) → blockFun j (kfree T) e ≡ lowBlock j (kfree T) e
    freeLow j (μt F) e na = go (treeOf F) refl
      where
        go : ∀ m → treeOf F ≡ m → treeFreeOr j F m (lowBlock j (kfree (μt F)) e) ≡ lowBlock j (kfree (μt F)) e
        go nothing   q = refl
        go (just pq) q = ⊥-elim (na (tree-key q))
    freeLow j One          e na = refl
    freeLow j Zero         e na = refl
    freeLow j (A ⊗t B)     e na = refl
    freeLow j (A ⊕t B)     e na = refl
    freeLow j (Ct l X)     e na = refl
    freeLow j (Fn m g A B) e na = refl
    freeLow j (Nu F)       e na = refl
    freeLow j (Bt b)       e na = refl

  -- ★ a key no sum fold's nor another arm's: its block function is its block's own lowering
  block-low : ∀ j {σ} (κ : Key σ) (e : CIn _) → NotSum κ → NotArm κ → blockFun j κ e ≡ lowBlock j κ e
  block-low j (kfold ds′ F alg) e ns na = foldLow j ds′ F alg e ns (monoidFold? ds′ F alg) refl (storeFold? ds′ F alg) (λ q → na (store-key (cong just q)))
  block-low j (kbody1 _ _ _)   e ns na = refl
  block-low j (kbodyω _ _ _)   e ns na = refl
  block-low j (kbfold ds′ F p alg) e ns na = lentLow j ds′ F p alg e ns (lentRead ds′ F alg) refl (lentBack ds′ (lent? F) alg) (λ q → na (store-key (cong just q)))
  block-low j (kobs _ _ _)     e ns na = refl
  block-low j (kcopy _)        e ns na = refl
  block-low j (kfree T)        e ns na = freeLow j T e na
  block-low j (ktr1 _ _ _)     e ns na = refl
  block-low j (ktrω _ _ _)     e ns na = refl
  block-low j (ktro _ _ _)     e ns na = refl
  block-low j (ktrc _ _)       e ns na = refl
  block-low j (ktrf _ _)       e ns na = refl

  -- the sealed evidence lookup is the program's (`Image.Universe.ProgramW.blocks-in` is opaque)
  opaque
    unfolding blocks-in
    blocks-in≡ : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) → lookupA blocks-all p ≡ blocks-in p
    blocks-in≡ p = refl

  -- the related root's function, unfolded
  root≡ : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) → lowBlock (idx p) κ (blocks-in p) ≡ rootFun (r-blk p)
  root≡ p = refl

  -- ★ the lowering's program, as the compiler emits it (`ProgramV.vprog`: main is the image's start body,
  -- never found by a call; D743), over this module's copies (D700: a block's evidence spelled in two module
  -- copies is compared by evaluating the universe's evidence)
  Prog : List (VFun ℕ)
  Prog = funsOf (allK U) blocks-all 0

  -- ★ D749: it is the compiler's `ProgramV.vprog` (`GV.prog≡` at `refl`)
  Prog≡vprog : Prog ≡ vprog
  Prog≡vprog = GV.prog≡ ds f (univ ds f) refl

  private
    e-fn-inj : ∀ {a b} → e-fn a ≡ e-fn b → a ≡ b
    e-fn-inj refl = refl

    idx< : ∀ {A : Set} {x : A} {xs} (p : x ∈ xs) → idx p < length xs
    idx< (here _)  = s≤s z≤n
    idx< (there p) = s≤s (idx< p)

  -- ★★ a block's name finds its function in it (`VCode.Lowering.FindFunction.FB.find-prog`, at this module's copies)
  find-prog : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U)
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx p)))
              ≡ just (blockFun (idx p) κ (lookupA blocks-all p))
  find-prog p = find-block0 (allK U) blocks-all p

  -- ★★ D724 `o-fn` at `Pv = Prog`: a key no sum fold's finds its root's function
  o-fn-proof : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) → NotSum κ → NotArm κ
             → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p))
  o-fn-proof {κ = κ} p ns na =
    trans (find-prog p)
      (cong just (trans (block-low (idx p) κ (lookupA blocks-all p) ns na)
                   (trans (cong (lowBlock (idx p) κ) (blocks-in≡ p)) (root≡ p))))

  -- ★ the recognised fold's (`VCode.Sim.Base.Assembly.BB`'s `fP`) at the same `Prog` (`VCode.Lowering.FindFunction.FB.find-fold` at this module's copies)
  find-fold : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A) (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
            → monoidFold? ds′ F alg ≡ just r
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx p)))
              ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                        (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)
  find-fold ds′ F alg p q = trans (find-prog p) (cong just (block-sum (idx p) ds′ F alg (lookupA blocks-all p) q))

  -- ★ (T3b S6b) a lent fold read as an arm: its name finds the lent arm (`FindFunction.FB.block-lent`)
  find-lent : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.Base.true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
              (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f)) {r}
            → lentRead ds′ F alg ≡ just r
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx q)))
              ≡ just (Lowering.lentFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (wsz E) r)
  find-lent ds′ F p alg q e = trans (find-prog q) (cong just (block-lent (idx q) ds′ F p alg (lookupA blocks-all q) e))
