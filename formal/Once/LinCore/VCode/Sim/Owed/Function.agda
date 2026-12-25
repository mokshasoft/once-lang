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
open import Once.LinCore.Lower fmt bw using (nameOf; idx; nameA)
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
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Lowering.BlockChoice
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Arm.Recursion.Form
import Once.LinCore.VCode.Arm.ListMap.Cover
import Once.LinCore.VCode.Arm.ListMap.CoverB
import Once.LinCore.VCode.Arm.TreeWalk.Cover
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (treeFold?)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
import Data.Bool.Base
import Data.List.Base
open import Once.LinCore.VCode.Compile.Lower fmt bw using (recOn; genOf; verdictOf; listOn; walkOn)
open import Once.LinCore.Lower fmt bw using (nameR)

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
  open Lowering U ncty using (blockFun; lowBlock; accFn₀; accNamed)
  open In U using (CIn; lookupA)
  open ProgramV ds f (univ ds f) refl using (funsOf; mainV; vprog)
  open Once.LinCore.VCode.Lowering.FindFunction.FB fmt ans bw ds f {FS} ldConst fr using (skip1; find-block0; find-acc)
  open Once.LinCore.VCode.Lowering.BlockChoice.Choice fmt ans bw U ncty using (block-sum; block-lent; block-low)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (rootFun; r-blk)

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

  -- ★ (plan 0.159 route 1) the same at ANY universe equation, its `vprog` the original's (`Compile.Lower.ProgramV`):
  -- a user at another spelling of the universe (`Passes.Compiled.prog-vp`) instantiates it, comparing `eV`'s `refl`
  -- only — the program is never compared across two spellings of `univ` (D700)
  Prog-at : ∀ V (eV : univ ds f ≡ V) → Prog ≡ Once.LinCore.VCode.Compile.Lower.ProgramV.vprog fmt bw ds f V eV
  Prog-at .(univ ds f) refl = Prog≡vprog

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

  -- ★ (plan 0.159 arm 3 B) a key's accumulator entry, where it has one: its name finds the walk
  -- (`Lowering.FindFunction.FB.find-acc` at this module's copies)
  find-accP : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)
  find-accP p q = find-acc (allK U) blocks-all 0 p q

  -- ★ (T3b S6b) a lent fold read as an arm: its name finds the lent arm (`FindFunction.FB.block-lent`)
  find-lent : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.Base.true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
              (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f)) {r}
            → lentRead ds′ F alg ≡ just r
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx q)))
              ≡ just (Lowering.lentFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (wsz E) r)
  find-lent ds′ F p alg q e = trans (find-prog q) (cong just (block-lent (idx q) ds′ F p alg (lookupA blocks-all q) e))

  -- ★ (plan 0.159 arm 2 B) a tree recursion's block, where the recursion gives code `o ∷ g′`: its name finds the
  -- wrapper of `o` (`Arm.Recursion.Form.FM.block-rec`). The block itself is not in the statement: a user states it at
  -- its own spelling of the universe without comparing the lowering across two (D700)
  find-rec : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
               (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f))
           → recOn (kfold {at = pa} ds′ F alg) ≡ Data.Bool.Base.true → ∀ {o g′}
           → Lowering.recForm (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) Data.Bool.Base.true (idx p) (wsz E)
               (Data.List.Base.upTo (wsz E) Data.List.Base.++ wsz E Data.List.Base.∷ Data.List.Base.[]) ds′ F A alg
             ≡ just (o Data.List.Base.∷ g′ Data.List.Base.∷ Data.List.Base.[])
           → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx p)))
             ≡ just (Lowering.recWrap (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (just (o Data.List.Base.∷ g′ Data.List.Base.∷ Data.List.Base.[])) o)
  find-rec ds′ F {pa = pa} alg p e q =
    trans (find-prog p)
      (cong just (trans (Once.LinCore.VCode.Arm.Recursion.Form.FM.block-rec fmt bw U ncty (idx p) ds′ F alg (lookupA blocks-all p) e)
                        (cong (λ m → Lowering.recWrap U ncty (idx p) m (lowBlock (idx p) (kfold {at = pa} ds′ F alg) (lookupA blocks-all p))) q)))

  -- ★ (L1) a lent tree recursion's block, where the recursion gives code `o ∷ g′`: its name finds the wrapper of `o`
  -- (`Arm.Recursion.Form.FM.block-recB`)
  find-recB : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.Base.true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
                (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f))
            → recOn (kbfold {at = pa} ds′ F p alg) ≡ Data.Bool.Base.true → ∀ {o g′}
            → Lowering.recForm (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) Data.Bool.Base.false (idx q) (wsz E)
                (wsz E Data.List.Base.∷ Data.List.Base.upTo (wsz E)) ds′ F A alg
              ≡ just (o Data.List.Base.∷ g′ Data.List.Base.∷ Data.List.Base.[])
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx q)))
              ≡ just (Lowering.recWrap (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (just (o Data.List.Base.∷ g′ Data.List.Base.∷ Data.List.Base.[])) o)
  find-recB ds′ F {pa = pa} p alg q e r =
    trans (find-prog q)
      (cong just (trans (Once.LinCore.VCode.Arm.Recursion.Form.FM.block-recB fmt bw U ncty (idx q) ds′ F p alg (lookupA blocks-all q) e)
                        (cong (λ m → Lowering.recWrap U ncty (idx q) m (lowBlock (idx q) (kbfold {at = pa} ds′ F p alg) (lookupA blocks-all q))) r)))

  -- ★ (L1) …and its own name finds its second function `g′`
  find-moreB : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ Data.Bool.Base.true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
                 (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f))
             → recOn (kbfold {at = pa} ds′ F p alg) ≡ Data.Bool.Base.true → ∀ {o g′}
             → Lowering.recForm (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) Data.Bool.Base.false (idx q) (wsz E)
                 (wsz E Data.List.Base.∷ Data.List.Base.upTo (wsz E)) ds′ F A alg
               ≡ just (o Data.List.Base.∷ g′ Data.List.Base.∷ Data.List.Base.[])
             → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameR (idx q)))
               ≡ just (Lowering.recNamed (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) g′)
  find-moreB ds′ F {E} {A} {pa} p alg q e {o} {g′} r =
    Once.LinCore.VCode.Lowering.FindFunction.FB.find-rec fmt ans bw ds f {FS} ldConst fr (allK U) blocks-all 0 q
      (Relation.Binary.PropositionalEquality.Core.subst
         (λ b → (Data.Bool.Base.if b then Lowering.recForm U ncty Data.Bool.Base.false (idx q) (wsz E)
                   (wsz E Data.List.Base.∷ Data.List.Base.upTo (wsz E)) ds′ F A alg else nothing)
                ≡ just (o Data.List.Base.∷ g′ Data.List.Base.∷ Data.List.Base.[]))
         (Relation.Binary.PropositionalEquality.Core.sym (∧-l (genOf (verdictOf (kbfold {at = pa} ds′ F p alg))) e)) r)
    where
      ∧-l : ∀ a {b} → a Data.Bool.Base.∧ b ≡ Data.Bool.Base.true → a ≡ Data.Bool.Base.true
      ∧-l Data.Bool.Base.true  _ = refl
      ∧-l Data.Bool.Base.false ()

  -- ★ (plan 0.159, the owned list-map B2) a covered map's key (`Arm.ListMap.Cover.CM.CovM`, its list write on): its name
  -- finds the in-place loop (`Arm.ListMap.Cover.CM.block-map`), stated at the canonical spelling (`find-rec`'s form: the
  -- block is not in the statement, D700)
  find-map : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath}
               {alg : Tm Γ′ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
               (p : (bsig (just E) (μt (LIST b₁)) (μt (LIST b₂)) , kfold {at = pa} ds′ (LIST b₁) alg) ∈ allK (univ ds f))
           → listOn (kfold {at = pa} ds′ (LIST b₁) alg) ≡ Data.Bool.Base.true
           → (C : Once.LinCore.VCode.Arm.ListMap.Cover.CM.CovM fmt bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) ds′ alg)
           → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx p)))
             ≡ just (Lowering.named (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p)
                       (Once.LinCore.VCode.Arm.ListMap.Cover.CM.inPlace fmt bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (Data.List.Base.upTo (wsz E) Data.List.Base.++ wsz E Data.List.Base.∷ Data.List.Base.[])
                          (Once.LinCore.VCode.Arm.ListMap.Cover.CM.stepM fmt bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (wsz E)
                             (Once.LinCore.VCode.Arm.ListMap.Cover.CM.CovM.is C)
                             (Once.LinCore.VCode.Arm.ListMap.Cover.CM.CovM.v C))
                          (Once.LinCore.VCode.Arm.ListMap.Cover.CM.CovM.fr′ C)))
  find-map {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} p l C =
    trans (find-prog p) (cong just (Once.LinCore.VCode.Arm.ListMap.Cover.CM.block-map fmt bw U ncty (idx p) {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} (lookupA blocks-all p) C l))

  -- ★ (plan 0.159 arm 6, the lent list-map B) a covered lent map's key (`Arm.ListMap.CoverB.CMB.CovMB`, its list write
  -- on): its name finds the destination-passing loop (`Arm.ListMap.CoverB.CMB.block-mapB`), at the canonical spelling
  find-mapB : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath} {p : lentOn ≡ Data.Bool.Base.true}
                {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
                (q : (bsig (just (μt (LIST b₁) ⊗t E)) One (μt (LIST b₂)) , kbfold {at = pa} ds′ (LIST b₁) p alg) ∈ allK (univ ds f))
            → listOn (kbfold {at = pa} ds′ (LIST b₁) p alg) ≡ Data.Bool.Base.true
            → (C : Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.CovMB fmt bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) ds′ alg)
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx q)))
              ≡ just (Lowering.named (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q)
                        (Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.freshFun fmt bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (wsz E)
                           (wsz E Data.List.Base.∷ Data.List.Base.upTo (wsz E))
                           (Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.stepB fmt bw (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (wsz E)
                              (Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.CovMB.is C)
                              (Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.CovMB.v C))
                           (Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.CovMB.fr′ C)))
  find-mapB {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} q l C =
    trans (find-prog q) (cong just (Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.block-mapB fmt bw U ncty (idx q) {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} (lookupA blocks-all q) C l))

  -- ★ (plan 0.159, the other tree walks W6) a walk key's name finds the walk's loop `W` (`Arm.TreeWalk.Cover.CW.block-walk`),
  -- at the canonical spelling
  find-walk : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
                (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f))
            → walkOn (kfold {at = pa} ds′ F alg) ≡ Data.Bool.Base.true → ∀ {W}
            → Lowering.treeFoldLoop (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) Data.Bool.Base.true (idx p) (wsz E)
                (Data.List.Base.upTo (wsz E) Data.List.Base.++ wsz E Data.List.Base.∷ Data.List.Base.[]) F (treeFold? ds′ F alg) ≡ just W
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx p)))
              ≡ just (Lowering.named (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) W)
  find-walk {ds′ = ds′} {F} {E} {A} {pa} {alg} p w L =
    trans (find-prog p) (cong just (Once.LinCore.VCode.Arm.TreeWalk.Cover.CW.block-walk fmt bw U ncty (idx p) {ds′ = ds′} {F} {E} {A} {pa} {alg} (lookupA blocks-all p) w L))

  -- ★ …and a lent walk key's, its lent loop (`block-walkB`)
  find-walkB : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ Data.Bool.Base.true}
                 {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
                 (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f))
             → walkOn (kbfold {at = pa} ds′ F p alg) ≡ Data.Bool.Base.true → ∀ {W}
             → Lowering.treeFoldLoop (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) Data.Bool.Base.false (idx q) (wsz E)
                 (wsz E Data.List.Base.∷ Data.List.Base.upTo (wsz E)) F (treeFold? ds′ F alg) ≡ just W
             → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameOf (idx q)))
               ≡ just (Lowering.named (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) W)
  find-walkB {ds′ = ds′} {F} {E} {A} {pa} {p} {alg} q w L =
    trans (find-prog q) (cong just (Once.LinCore.VCode.Arm.TreeWalk.Cover.CW.block-walkB fmt bw U ncty (idx q) {ds′ = ds′} {F} {E} {A} {pa} {p} {alg} (lookupA blocks-all q) w L))

  -- ★ (plan 0.159 arm 2 B) …and the recursion's own name finds its second function `g′` (`FindFunction.FB.find-rec`)
  find-more : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f))
            → recOn (kfold {at = pa} ds′ F alg) ≡ Data.Bool.Base.true → ∀ {o g′}
            → Lowering.recForm (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) Data.Bool.Base.true (idx p) (wsz E)
                (Data.List.Base.upTo (wsz E) Data.List.Base.++ wsz E Data.List.Base.∷ Data.List.Base.[]) ds′ F A alg
              ≡ just (o Data.List.Base.∷ g′ Data.List.Base.∷ Data.List.Base.[])
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Prog (e-fn (nameR (idx p)))
              ≡ just (Lowering.recNamed (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) g′)
  find-more ds′ F {E} {A} {pa} alg p e {o} {g′} q =
    Once.LinCore.VCode.Lowering.FindFunction.FB.find-rec fmt ans bw ds f {FS} ldConst fr (allK U) blocks-all 0 p
      (Relation.Binary.PropositionalEquality.Core.subst
         (λ b → (Data.Bool.Base.if b then Lowering.recForm U ncty Data.Bool.Base.true (idx p) (wsz E)
                   (Data.List.Base.upTo (wsz E) Data.List.Base.++ wsz E Data.List.Base.∷ Data.List.Base.[]) ds′ F A alg else nothing)
                ≡ just (o Data.List.Base.∷ g′ Data.List.Base.∷ Data.List.Base.[]))
         (Relation.Binary.PropositionalEquality.Core.sym (∧-l (genOf (verdictOf (kfold {at = pa} ds′ F alg))) e)) q)
    where
      ∧-l : ∀ a {b} → a Data.Bool.Base.∧ b ≡ Data.Bool.Base.true → a ≡ Data.Bool.Base.true
      ∧-l Data.Bool.Base.true  _ = refl
      ∧-l Data.Bool.Base.false ()
