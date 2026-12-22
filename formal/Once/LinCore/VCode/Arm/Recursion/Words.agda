-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Words — plan 0.159 arm 2 B (R2): ★ THE TREE RECURSION'S ANSWER HOLDS NO CELL. A fold
-- the recursion takes (`VCode.Compile.Lower.recOn`) has an answer the recogniser read as words
-- (`CoreOpt.Recognise.Recursion.widthOf`), and a value of words counts no cell.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Recursion.Words (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LTy; Bt; _⊗t_; One; Zero; _⊕t_; Ct; Fn; Nu; μt; Defs; Tm; LF; LF∙; lentOn; shapeF)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Image.Machine fmt bw using (kfold; kbfold)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Recursion; widthOf; recursion?)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layerOf)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (recOn; recGate; genOf; verdictOf)
import Data.Maybe
import Once.LinCore.CoreOpt.Recognise.Tree
import Once.LinCore.CoreOpt.Recognise.ListWrite

private
  bind-inv : ∀ {X Y : Set} (m : Maybe X) {k : X → Maybe Y} {y} → (m >>= k) ≡ just y → Σ X λ x → m ≡ just x
  bind-inv (just x) q = x , refl
  bind-inv nothing ()

  bind-k : ∀ {X Y : Set} (m : Maybe X) {x} {k : X → Maybe Y} {y} → m ≡ just x → (m >>= k) ≡ just y → k x ≡ just y
  bind-k (just x) refl q = q

  ∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧₂ true  e = e
  ∧₂ false ()

  just-of : ∀ {X : Set} (m : Maybe X) → Data.Maybe.is-just m ≡ true → Σ X λ x → m ≡ just x
  just-of (just x) e = x , refl
  just-of nothing ()

-- ★ a value of words counts no cell
width-cnt : ∀ (A : LTy) {w} → widthOf A ≡ just w → ∀ (x : MV A) i → cnt x i ≡ 0
width-cnt (Bt b) e (mbase x) i = refl
width-cnt (A ⊗t B) {w} e (mpair x y) i =
  let (a , ea) = bind-inv (widthOf A) e
      (b , eb) = bind-inv (widthOf B) (bind-k (widthOf A) ea e)
  in cong₂ _+_ (width-cnt A ea x i) (width-cnt B eb y i)
width-cnt One ()
width-cnt Zero ()
width-cnt (A ⊕t B) ()
width-cnt (Ct l X) ()
width-cnt (Fn k g A B) ()
width-cnt (Nu F) ()
width-cnt (μt F) ()

-- what the recogniser read: the answer's width
recursion-width : ∀ {Γ E X A} (ds : Defs Γ) (F : LF) (alg : Tm Γ E X A) {r : Recursion} → recursion? ds F alg ≡ just r
                → Σ ℕ λ w → widthOf A ≡ just w
recursion-width {A = A} ds F alg q =
  let (G , eG) = bind-inv (layerOf F) q
  in bind-inv (widthOf A) (bind-k (layerOf F) eG q)

-- a fold the recursion takes: the recogniser read it
rec-of : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
       → recOn (kfold {at = pa} ds′ F alg) ≡ true → Σ Recursion λ r → recursion? ds′ F alg ≡ just r
rec-of {ds′ = ds′} {F = F} {pa = pa} {alg = alg} e =
  just-of (recursion? ds′ F alg)
    (∧₂ (Data.Maybe.is-nothing (Once.LinCore.CoreOpt.Recognise.ListWrite.listWrite? fmt ds′ F alg))
      (∧₂ (Data.Maybe.is-nothing (Once.LinCore.CoreOpt.Recognise.Tree.treeFold? fmt ds′ F alg))
        (∧₂ (genOf (verdictOf (kfold {at = pa} ds′ F alg))) e)))

-- ★★ (R2) a fold the recursion takes: its answer holds no cell
rec-words : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F A) A}
          → recOn (kfold {at = pa} ds′ F alg) ≡ true → ∀ (w : MV A) i → cnt w i ≡ 0
rec-words {ds′ = ds′} {F = F} {A = A} {pa = pa} {alg = alg} e =
  let (r , er) = rec-of {ds′ = ds′} {F = F} {pa = pa} {alg = alg} e
      (w , ew) = recursion-width ds′ F alg er
  in width-cnt A ew

-- (L1) a lent fold the recursion takes: the recogniser read it
rec-ofB : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
        → recOn (kbfold {at = pa} ds′ F p alg) ≡ true → Σ Recursion λ r → recursion? ds′ F alg ≡ just r
rec-ofB {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} e =
  just-of (recursion? ds′ F alg)
    (∧₂ (Data.Maybe.is-nothing (Once.LinCore.CoreOpt.Recognise.ListWrite.listWrite? fmt ds′ F alg))
      (∧₂ (Data.Maybe.is-nothing (Once.LinCore.CoreOpt.Recognise.Tree.treeFold? fmt ds′ F alg))
        (∧₂ (genOf (verdictOf (kbfold {at = pa} ds′ F p alg))) e)))

-- ★★ (R2, lent) its answer holds no cell
rec-wordsB : ∀ {Γ′} {ds′ : Defs Γ′} {F E A} {pa : SrcPath} {p : lentOn ≡ true} {alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
           → recOn (kbfold {at = pa} ds′ F p alg) ≡ true → ∀ (w : MV A) i → cnt w i ≡ 0
rec-wordsB {ds′ = ds′} {F = F} {A = A} {pa = pa} {p = p} {alg = alg} e =
  let (r , er) = rec-ofB {ds′ = ds′} {F = F} {pa = pa} {p = p} {alg = alg} e
      (w , ew) = recursion-width ds′ F alg er
  in width-cnt A ew
