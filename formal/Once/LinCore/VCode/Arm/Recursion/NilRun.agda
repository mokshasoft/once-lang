-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NilRun — plan 0.159 arm 2 B (R4d): ★ NIL'S CODE (`FoldFun.FF.ZRun`). The fold
-- function's nil block computes nil's normal form (`Form.FM.Shape.zS`, the recogniser's, at no symbol) by its code
-- (`Shape.zCE`); that normal form stands for R3's nil answer (`CoreRun.nil-mt`), so the code's run
-- (`Expr.EX.Run.xrun`) leaves that answer's word at the answer's name, the memory kept. Where every op of it is a word
-- op (`plainE`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (Bool; true)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Recursion.NilRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; Bt; Kone; _⊕f_; μt)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mmu; minl; mone; Id; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; module RecInv; rec-run; nil-mt; σS)
import Once.LinCore.VCode.Arm.Recursion.Form
import Once.LinCore.VCode.Arm.Recursion.FoldFun
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Data.Maybe.Base
import Once.LinCore.VCode.Syntax

module NR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; vbase)
  open Once.LinCore.VCode.Syntax.Step fmt {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets)
  open Once.LinCore.VCode.Arm.Recursion.Form.FM fmt bw U ncty using (Shape; ShapeG; ShapeT; module Shape)
  open Once.LinCore.VCode.Arm.Recursion.FoldFun.FF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ZRun; module Gen; ansW)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; OpC; module Run; XOut; module XOut; gets-inv)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-nil)

  private
    just-inj : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
    just-inj refl = refl

    hd : List W → W → W
    hd []      d = d
    hd (x ∷ _) d = x

    -- an `Int` value's one word, at the answer's name
    at-name : ∀ (w : MV (Bt int)) (e′ : Env) zr {ws} → (∀ {rd} → VW rd w ws) → gets e′ (zr ∷ []) ≡ just ws → e′ zr ≡ just (wordOf {int} (er w))
    at-name (mbase u) e′ zr vw g = by (vw {rd = λ _ → Data.Maybe.Base.nothing}) g
      where
        by : ∀ {ws} → VW (λ _ → Data.Maybe.Base.nothing) (mbase {int} u) ws → gets e′ (zr ∷ []) ≡ just ws → e′ zr ≡ just (wordOf {int} u)
        by vbase g′ = let (w , ws , ex , eg , ew) = gets-inv e′ zr [] g′ in trans ex (cong just (sym (cong (λ l → hd l (wordOf {int} u)) ew)))

  -- ★★ NIL'S CODE'S RUN, generic in the answer (`w`: R3's nil value, owned or lent, the word `ansW` gives) and in the
  -- shape's mode: nil's normal form stands for it (`mtw`), so the code computes its word
  nil-runG : LitOK → OpC → ∀ {G E} (fG : Flat G) (ansW : MV E → MV (μt (Kone ⊕f G)) → ℕ → W) (own : Bool)
             {Γ′} {ds′ : Defs Γ′} {F : LF} {E′ X} {alg : Tm Γ′ E′ X (Bt int)} {tl wE ps j fs} (S : ShapeT tl own wE ps ds′ F alg j fs)
           → plainE (Shape.zS S) ≡ true
           → (w : MV E → Id → ℕ → MV (Bt int)) → (∀ e i n → Mt (σS []) (Shape.zS S) (Bt int) (w e i n))
           → (∀ e i n → ansW e (mmu i (minl mone)) n ≡ wordOf {int} (er (w e i n)))
           → Gen.ZRun fG ansW own (Shape.zc S) (Shape.zr S)
  nil-runG lok oV fG ansW own S pz w mtw aw frm bl k st e₀ m e i n h =
    XOut.N O , XOut.e′ O , XOut.m′ O , XOut.run O
    , trans (at-name (w e i n) (XOut.e′ O) (Shape.zr S) (XOut.val O) (XOut.get O)) (cong just (sym (aw e i n)))
    , freed-nil (XOut.kept O) , XOut.tr O
    where
      O = Run.xrun lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) [] (mtw e i n) (Shape.zEn S) (Shape.zFr S) (Shape.zCE S) pz {e₀} (λ ()) (Shape.zB S) frm bl k st m h

  -- the owned fold's
  nil-run : LitOK → OpC → ∀ {Γ′} (ds′ : Defs Γ′) {G E} (fG : Flat G) (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
            (I : RecInv ds′ (Kone ⊕f G) alg) {tl j fs} (S : ShapeT tl true (wsz E) (upTo (wsz E) ++ wsz E ∷ []) ds′ (Kone ⊕f G) alg j fs) → plainE (Shape.zS S) ≡ true
          → ZRun ds′ fG pa alg I (Shape.zc S) (Shape.zr S)
  nil-run lok oV ds′ {G} fG pa alg I S pz =
    nil-runG lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) fG (ansW ds′ fG pa alg I) true S pz (λ e i n → RecOut.w (rec-run ds′ pa alg I e (mmu {F = Kone ⊕f G} i (minl mone)) n))
      (λ e i n → subst (λ z → Mt (σS []) z (Bt int) (RecOut.w (rec-run ds′ pa alg I e (mmu {F = Kone ⊕f G} i (minl mone)) n)))
                       (just-inj (trans (sym (RecInv.nilS I)) (Shape.zN S))) (nil-mt ds′ pa alg I e i n))
      (λ e i n → refl)
