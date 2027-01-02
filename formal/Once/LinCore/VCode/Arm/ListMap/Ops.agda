-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.Ops — plan 0.159 arm 5 (list-map) B2(d): ★ A COVERED MAP'S FUNCTION WRITES ONLY THE
-- UNIVERSE'S OPS (`Image.Ops.OpIn`), `Arm.Recursion.Ops.RO.Src.rec-arm`'s form. Where the cover reads the key
-- (`Arm.ListMap.Cover.CM.CovM`) and its list write is on, the key's block is the in-place loop (`CM.block-map`); its one
-- op-writing piece is `h`'s code (`svCE`, `RO.svCE-ok`), and `h` is a word of the cons layer's normal form, whose ops
-- are the algebra's code's (`AddInUniverse.nf-ops`). No recursion is formed (its gate shut), so nothing follows it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
open import Data.List using (List; []; _∷_; _++_; upTo)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; map; is-just; is-nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.ListMap.Ops (fmt : TargetNum) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; _⊗t_; lentOn; One)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (recursion?)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; normal; envOf; cap; sv-in; sv-inr; sv-pair; sv-var)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty; allK; module In)
open import Once.LinCore.Image.Machine fmt bw using (kfold; kbfold; bsig)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; listOn; genOf; verdictOf; recOn; recGate)
open import Once.LinCore.VCode.Image.Ops fmt bw {FS} using (OpIn)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)
open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; _⨾_)
open import Once.LinCore.VCode.Arm.ListMap.Cover fmt bw using (MapRead; module MapRead; lw-map)
import Once.LinCore.VCode.Arm.ListMap.Cover
import Once.LinCore.VCode.Arm.ListMap.CoverB
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.VCode.Arm.Monoid.AddInUniverse

module LO (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (kin : ∀ {κ} → κ ∈ allK U → In.BIn U κ) where
  open Lowering U ncty using (blockFun; recMore; recFns; recFns-off; seqI; svCE; envF)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO fmt bw {FS} U ncty using (OpsV; OkM; svCE-ok)
  open Once.LinCore.VCode.Arm.Recursion.Ops.RO.Src fmt bw {FS} U ncty kin using (ok-ops)
  open Once.LinCore.VCode.Arm.Monoid.AddInUniverse.S fmt bw U kin using (OkV; RunOK; nf-ops; envOf-ok; ok-in; ok-inr; ok-pair; ok-var)
  open Once.LinCore.VCode.Arm.ListMap.Cover.CM fmt bw U ncty using (CovM; module CovM; inPlace; stepM; block-map)
  open Once.LinCore.VCode.Arm.ListMap.CoverB.CMB fmt bw U ncty using (CovMB; module CovMB; freshFun; stepB; block-mapB)
  open In U using (CIn; AIn)

  private
    ∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
    ∧-l true  e = refl
    ∧-l false ()

    okv-of : ∀ {B} (m : Maybe (ℕ × SV)) {z} → RunOK m B → map proj₂ m ≡ just z → OkV z B
    okv-of nothing        o ()
    okv-of (just (_ , y)) o refl = o

    cons-ops : ∀ {b₂ h} → OkV (sv-in (sv-inr (sv-pair h (sv-var 1)))) (μt (LIST b₂)) → OpsV h
    cons-ops (ok-in (ok-inr (ok-pair oh _))) = ok-ops oh

    allC-seqI : ∀ {P : VIns ℕ → Set} (is : List (VIns ℕ)) (k : VCode ℕ) → All P is → AllC P k → AllC P (seqI is k)
    allC-seqI []       k ps ok = ok
    allC-seqI (i ∷ is) k ps ok = Data.List.Relation.Unary.All.head ps , allC-seqI is k (Data.List.Relation.Unary.All.tail ps) ok

  -- ★★ a covered map's block function and what follows it hold only the universe's ops
  map-arm : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
          → listOn (kfold {at = pa} ds′ (LIST b₁) alg) ≡ true → CovM ds′ alg
          → AIn (bsig (just E) (μt (LIST b₁)) (μt (LIST b₂)) , kfold {at = pa} ds′ (LIST b₁) alg)
          → ∀ j ev → AllF (OpIn U) (blockFun j (kfold {at = pa} ds′ (LIST b₁) alg) ev)
                     × All (AllF (OpIn U)) (recMore j (recFns j (kfold {at = pa} ds′ (LIST b₁) alg)))
  map-arm {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} l C a j ev =
      subst (AllF (OpIn U)) (sym (block-map j {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} ev C l))
        (tt , ((tt , tt) Data.List.Relation.Unary.All.∷ allC-seqI (stepM x is v) _ codeOK tt
               Data.List.Relation.Unary.All.∷ tt Data.List.Relation.Unary.All.∷ tt Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]))
    , subst (λ m → All (AllF (OpIn U)) (recMore j m)) (sym (recFns-off j (kfold {at = pa} ds′ (LIST b₁) alg) off)) Data.List.Relation.Unary.All.[]
    where
      R = CovM.R C
      h = MapRead.h R
      is = CovM.is C
      v = CovM.v C
      x = wsz E
      OH : OpsV h
      OH = cons-ops (okv-of _ (nf-ops cap ds′ alg a cap (envOf-ok E) (ok-inr (ok-pair ok-var ok-var))) (MapRead.consA R))
      isOK : All (OpIn U) is
      isOK = subst OkM (CovM.hC C) (svCE-ok h OH (envF (6 + x)) (6 + x + 2))
      codeOK : All (OpIn U) (stepM x is v)
      codeOK = tt Data.List.Relation.Unary.All.∷ ++⁺ (++⁺ isOK (tt Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[])) (tt Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[])
      shut : recGate ds′ (LIST b₁) alg ≡ false
      shut = cong₂ (λ t w → is-nothing t ∧ (is-nothing w ∧ is-just (recursion? ds′ (LIST b₁) alg))) (MapRead.noTree R) (lw-map R)
      off : recOn (kfold {at = pa} ds′ (LIST b₁) alg) ≡ false
      off = cong₂ _∧_ (∧-l (genOf (verdictOf (kfold {at = pa} ds′ (LIST b₁) alg))) l) shut

  -- ★★ (plan 0.159 arm 6) …and a covered lent map's: the destination-passing loop (`CoverB.CMB.block-mapB`), its one
  -- op-writing piece `h`'s code, `h` a word of the cons layer's normal form at the lent pair
  map-armB : ∀ {Γ′} {ds′ : Defs Γ′} {E b₁ b₂} {pa : SrcPath} {p : lentOn ≡ true}
               {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (LIST b₁) (μt (LIST b₂))) (μt (LIST b₂))}
           → listOn (kbfold {at = pa} ds′ (LIST b₁) p alg) ≡ true → CovMB ds′ alg
           → AIn (bsig (just (μt (LIST b₁) ⊗t E)) One (μt (LIST b₂)) , kbfold {at = pa} ds′ (LIST b₁) p alg)
           → ∀ j ev → AllF (OpIn U) (blockFun j (kbfold {at = pa} ds′ (LIST b₁) p alg) ev)
                      × All (AllF (OpIn U)) (recMore j (recFns j (kbfold {at = pa} ds′ (LIST b₁) p alg)))
  map-armB {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} l C a j ev =
      subst (AllF (OpIn U)) (sym (block-mapB j {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} ev C l))
        (tt , ((tt , tt , tt) Data.List.Relation.Unary.All.∷ (tt , tt , tt , tt) Data.List.Relation.Unary.All.∷ allC-seqI (stepB x is v) _ codeOK tt
               Data.List.Relation.Unary.All.∷ (tt , tt , tt) Data.List.Relation.Unary.All.∷ tt Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]))
    , subst (λ m → All (AllF (OpIn U)) (recMore j m)) (sym (recFns-off j (kbfold {at = pa} ds′ (LIST b₁) p alg) off)) Data.List.Relation.Unary.All.[]
    where
      R = CovMB.R C
      h = MapRead.h R
      is = CovMB.is C
      v = CovMB.v C
      x = wsz E
      OH : OpsV h
      OH = cons-ops (okv-of _ (nf-ops cap ds′ alg a cap (envOf-ok (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E)) (ok-inr (ok-pair ok-var ok-var))) (MapRead.consA R))
      isOK : All (OpIn U) is
      isOK = subst OkM (CovMB.hC C) (svCE-ok h OH (envF (6 + x)) (6 + x + 2))
      codeOK : All (OpIn U) (stepB x is v)
      codeOK = ++⁺ (tt Data.List.Relation.Unary.All.∷ ++⁺ isOK (tt Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[])) (tt Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[])
      shut : recGate ds′ (LIST b₁) alg ≡ false
      shut = cong₂ (λ t w → is-nothing t ∧ (is-nothing w ∧ is-just (recursion? ds′ (LIST b₁) alg))) (MapRead.noTree R) (lw-map R)
      off : recOn (kbfold {at = pa} ds′ (LIST b₁) p alg) ≡ false
      off = cong₂ _∧_ (∧-l (genOf (verdictOf (kbfold {at = pa} ds′ (LIST b₁) p alg))) l) shut
