-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.FunctionsWalk — ★ A PREDICATE OF EVERY FUNCTION THE
-- LOWERING MAKES (`VCode.Compile.Lower.mkFun`'s): what holds of any function of
-- the size its code needs, entered by a call, holds of every function of a
-- program. Over variables (no program evaluated, D700).
--
--   * `funs`: the walk, for any predicate `Q`.
--   * `Entered.funs-entered`: every function but main is entered by a call
--     (`VFun.retw` is 1; plan 0.111 S4, D772).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; suc; _⊔_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Image.FunctionsWalk (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.CCC.Label using (EntryId)
open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF∙; μt)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfun; module VFun; VCode; VBlock)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (needC; needB; module Lowering; module ProgramV; cellW; muLay; flatK?)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW; module In)
open import Once.LinCore.Image.Machine fmt bw using (Key; bsig; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold; mcase)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.SourcePath using (SrcPath)

module Walk {Γ} (ds : Defs Γ) (f : LTm Γ One One) (Q : VFun ℕ → Set)
            (q-mk : ∀ x ps c bs → Q (vfun x (1 ⊔ (needC c ⊔ needB bs)) ps c bs 1)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open ProgramV ds f (univ ds f) refl using (funsOf)
  open Lowering U ncty using (lowBlock; monoidFoldFun; monoidFoldOr; lentFoldFun; lentFoldOr; blockFun; tramp; trampCm; trampFm)
  open In U using (BIn)

  q-low : ∀ {σ} j (κ : Key σ) ev → Q (lowBlock j κ ev)
  q-low {bsig nothing A B}  j κ ev = q-mk _ _ _ _
  q-low {bsig (just E) A B} j κ ev = q-mk _ _ _ _

  -- (plan 0.159 T3b) an owned fold's arm, the op form or the case form
  q-sum : ∀ j wE wC r → Q (monoidFoldFun j wE wC r)
  q-sum j wE wC (mfold c g s h) = q-mk _ _ _ _
  q-sum j wE wC (mcase c z)     = q-mk _ _ _ _

  q-or : ∀ {Γ′} (ds′ : Defs Γ′) j F {E A} {pa : SrcPath} alg ev (m : Maybe _) → Q (monoidFoldOr ds′ j F {E} {A} {pa} alg ev m)
  q-or ds′ j F {E} alg ev (just r) = q-sum j (wsz E) (cellW (muLay F) (wsz (LF∙ F (μt F)))) r
  q-or ds′ j F {pa = pa} alg ev nothing  = q-low j (kfold {at = pa} ds′ F alg) ev

  -- (plan 0.159 T3b S6b) a lent fold's arm
  q-lent : ∀ j wE r → Q (lentFoldFun j wE r)
  q-lent j wE (mfold c g s h) = q-mk _ _ _ _
  q-lent j wE (mcase c z)     = q-mk _ _ _ _

  q-lor : ∀ {Γ′} (ds′ : Defs Γ′) j F {E A} {pa : SrcPath} p alg ev (m : Maybe _) → Q (lentFoldOr ds′ j F {E} {A} {pa} p alg ev m)
  q-lor ds′ j F {E} p alg ev (just r) = q-lent j (wsz E) r
  q-lor ds′ j F {pa = pa} p alg ev nothing  = q-low j (kbfold {at = pa} ds′ F p alg) ev

  q-block : ∀ {σ} j (κ : Key σ) ev → Q (blockFun j κ ev)
  q-block j (kfold ds′ F alg) ev       = q-or ds′ j F alg ev (monoidFold? ds′ F alg)
  q-block j κ@(kbody1 _ _ _) ev        = q-low j κ ev
  q-block j κ@(kbodyω _ _ _) ev        = q-low j κ ev
  q-block j (kbfold ds′ F p alg) ev    = q-lor ds′ j F p alg ev (lentRead ds′ F alg)
  q-block j κ@(kobs _ _ _) ev          = q-low j κ ev
  q-block j κ@(kcopy _) ev             = q-low j κ ev
  q-block j κ@(kfree _) ev             = q-low j κ ev
  q-block j κ@(ktr1 _ _ _) ev          = q-low j κ ev
  q-block j κ@(ktrω _ _ _) ev          = q-low j κ ev
  q-block j κ@(ktro _ _ _) ev          = q-low j κ ev
  q-block j κ@(ktrc _ _) ev            = q-low j κ ev
  q-block j κ@(ktrf _ _) ev            = q-low j κ ev

  private
    all-if : ∀ (b : Bool) {xs : List (VFun ℕ)} → All Q xs → All Q (if b then xs else [])
    all-if true  a = a
    all-if false a = []

  -- (G1) a cell's copy or free trampoline, its type flat or not
  q-trC : ∀ j T₀ m → Q (trampCm j T₀ m)
  q-trC j T₀ nothing  = q-mk _ _ _ _
  q-trC j T₀ (just _) = q-mk _ _ _ _

  q-trF : ∀ j T₀ m → Q (trampFm j T₀ m)
  q-trF j T₀ nothing  = q-mk _ _ _ _
  q-trF j T₀ (just _) = q-mk _ _ _ _

  q-tramp : ∀ {σ} j (κ : Key σ) → All Q (tramp j κ)
  q-tramp j (kbody1 _ _ _)   = q-mk _ _ _ _ ∷ []
  q-tramp j (kbodyω _ _ _)   = q-mk _ _ _ _ ∷ []
  q-tramp j (kobs _ _ _)     = q-mk _ _ _ _ ∷ []
  q-tramp j (kcopy T₀)       = all-if _ (q-trC j T₀ (flatK? (kcopy T₀)) ∷ [])
  q-tramp j (kfree T₀)       = all-if _ (q-trF j T₀ (flatK? (kfree T₀)) ∷ [])
  q-tramp j (kfold _ _ _)    = []
  q-tramp j (kbfold _ _ _ _) = []
  q-tramp j (ktr1 _ _ _)     = []
  q-tramp j (ktrω _ _ _)     = []
  q-tramp j (ktro _ _ _)     = []
  q-tramp j (ktrc _ _)       = []
  q-tramp j (ktrf _ _)       = []

  q-funs : ∀ ks (es : All BIn ks) j → All Q (funsOf ks es j)
  q-funs []             []       j = []
  q-funs ((σ , κ) ∷ ks) (e ∷ es) j = q-block j κ e ∷ ++⁺ (q-tramp j κ) (q-funs ks es (suc j))

module Entered {Γ} (ds : Defs Γ) (f : LTm Γ One One) where
  -- ★ every function but main is entered by a call
  funs-entered : ∀ ks (es : All (In.BIn (univ ds f)) ks) j → All (λ g → VFun.retw g ≡ 1) (ProgramV.funsOf ds f (univ ds f) refl ks es j)
  funs-entered = Walk.q-funs ds f (λ g → VFun.retw g ≡ 1) (λ _ _ _ _ → refl)
