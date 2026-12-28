-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapAgree — plan 0.159, the other tree walks, map B15b and mirror M6: ★ THE MAP'S
-- ANSWER HAS THE WALKED TREE'S SHAPE, ITS CHILDREN MOVED (`run-agP`, `RelabP.RP.AgP`). By the run's own recursion
-- (`InductionA.fold`, `mapL`): at a nil the answer is nil's normal form's, a nil (`mt-isnil`, the cover's `nz`); at a node
-- it is a node (`MapMeaning.MM.CoreAt.wEq`) whose child slot `j` holds the run's answer at the walked child `src j`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
import Data.Bool.Base
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module MemOps)

module Once.LinCore.VCode.Arm.TreeWrite.MapAgree (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mbase; mpair; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; own; module Node)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent fmt ans bw using (wsz-layIn)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (module MapRun)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (layerSem)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts fmt ans bw using (module MRF)
open import Once.LinCore.VCode.Arm.TreeWrite.MapStatic fmt ans bw using (module MS)
open import Once.LinCore.VCode.Arm.TreeWrite.Relab fmt ans bw using (module RL)
open import Once.LinCore.VCode.Arm.TreeWrite.LoopSetup fmt ans bw using (module LM)
import Once.LinCore.VCode.Machine.LoadCell
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; module Asg; Mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT)
open import Once.LinCore.Core.Syntax fmt using (Bt)
import Once.LinCore.VCode.Arm.TreeWrite.Shape
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.MapFields
import Once.LinCore.VCode.Arm.TreeWrite.MapSem
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.CoreOpt.Recognise.Tree
import Once.LinCore.CoreOpt.Normalise
import Once.LinCore.Core.Values
import Data.List.Membership.Propositional.Properties
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)

open import Once.LinCore.VCode.Arm.TreeWrite.MapMeaning fmt ans bw using (module MM)
open import Once.LinCore.VCode.Arm.TreeWrite.CellWords fmt ans bw using (module CW)
open import Once.LinCore.Core.Syntax fmt using (coh)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-var)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth-len; module View)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)

open import Once.LinCore.VCode.Arm.TreeWrite.MapRen fmt ans bw using (module MR; mt-isnil)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-inl; m-inr; m-unit; m-in; m-hidden; m-op; m-condˡ; m-condʳ; m-app; module Out; normal-sound)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (isNil)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (noS)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ; nth-++⁻)
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.AgreeRun
open import Once.LinCore.Core.Syntax fmt using (One)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL)

private
  sk-inj′ : ∀ {G} {v v′ : MV (μt (Kone ⊕f G))} → just (SlotsOf.sk {G} v) ≡ just (SlotsOf.sk v′) → v ≡ v′
  sk-inj′ refl = refl

  mtvar : ∀ {ts k A q} → Mt (σT ts) (sv-var k) A q → (k , (A , er q)) ∈ ts
  mtvar (m-var (_ , m)) = m

module MA {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
          (C : CR.CovR U ncty G x) (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just (CR.CovR.z C))
          {c₀ : SV} (nodeT : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c₀)
          (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open MM {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e using (T; KMt; module CoreAt; nth-fieldAt; map-mt)
  open CR.CovR C using (fG; kids; fs; p; qs; kE; kidV; nz)
  open Lowering U ncty using (module TreeWrite; fieldAt)
  open MS U ncty x (wCT G) p qs fs G kE using (kid-has; kid-src)
  open MRF ds′ pa alg nA fG kids nilS nodeT e using (yOf)
  open MapRun ds′ pa alg nA fG kids nilS nodeT e using (map-run; module I)
  open SlotsOf {G} using (sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (fmts-nth; fmts-len; sk-kid; kid-entry)

  -- ★★ THE CHILDREN MOVED (`RelabP`): the map's answer agrees with the walked tree, each child slot `j` of a node's answer
  -- with the walked child at `src j` (`run-agP`). Slot by slot first (`mapL-agP`: the core's layer's child at a slot is
  -- the run's answer of the walked layer's child there), then the answer's slot `j` the core's at the variable of its
  -- field, `src j` (`MapStatic.kid-src`, `kid-entry`).
  src : ℕ → ℕ
  src = TreeWrite.src x (wCT G) p qs fs

  -- the answer's child slot `j`, at a node answered by the map's node form: erased, the layer of answers' at the
  -- variable of its field, `src j`
  mkAt : ∀ i pv n (mK : KMt i pv n) j q → nth (slots fG (CoreAt.p′ i pv n mK)) j ≡ just (sk q)
       → Σ ℕ λ j₁ → Σ (MV T) λ v₁ → (src j ≡ j₁) × (nth (slots fG (yOf fG pv n)) j₁ ≡ just (sk v₁)) × (er q ≡ er v₁)
  mkAt i pv n mK j q nb =
    let lt = subst (j <_) (sym (fmts-len (CoreAt.FM i pv n mK))) (nth-len (slots fG (CoreAt.p′ i pv n mK)) nb)
        kj = trans (kid-has j) (sk-kid fG 0 (CoreAt.p′ i pv n mK) nb)
        fv = kid-src kidV (has-∈ (p ∷ qs) j kj)
        mem = mtvar (subst (λ e′ → Mt (CoreAt.σc i pv n mK) e′ T q) fv (fmts-nth (CoreAt.FM i pv n mK) (nth-fieldAt fs j lt) nb))
        (j₁ , e₁ , v₁ , ny₁ , dv₁) = kid-entry fG 0 (yOf fG pv n) mem
    in j₁ , v₁ , e₁ , ny₁ , dv₁

  -- ★★ at any cut (a prune's): each node either answered by the map's node form or cut to its cut's nil
  module Cut (cut : Id → MV (LF∙ G T) → MV T) where
    open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG src cut using (AgP; agp-nil)

    -- a nil's answer: a nil
    nil-ag : ∀ i n → AgP (mmu i (minl mone)) (er (RecOutW.w (map-run (mmu i (minl mone)) n)))
    nil-ag i n =
      let (i′ , a , q) = mt-isnil nz (Out.mt (normal-sound {σS []} (noS []) alg n nilS (env-mt e) (m-inl m-unit)))
      in subst (λ w → AgP (mmu i (minl mone)) (er w)) (sym q) agp-nil

    module ARc = Once.LinCore.VCode.Arm.TreeWrite.AgreeRun.AR fmt ans bw fG src cut (λ v n → RecOutW.w (map-run v n)) yOf
                   (λ fH z n → I.MapOut.n′ (I.mapL fH z n)) (λ z n → refl) (λ h n → _ , refl) (λ fa fb a b n → refl)

    nodeF : ∀ i pv n → KMt i pv n ⊎ ARc.CutF i pv n → ARc.NodeF i pv n ⊎ ARc.CutF i pv n
    nodeF i pv n (inj₁ mK) = inj₁ (proj₁ (CoreAt.NM i pv n mK) , CoreAt.p′ i pv n mK , CoreAt.wEq i pv n mK , mkAt i pv n mK)
    nodeF i pv n (inj₂ c)  = inj₂ c

    run-agC : (∀ i pv n → KMt i pv n ⊎ ARc.CutF i pv n) → ∀ (v : MV T) n → AgP v (er (RecOutW.w (map-run v n)))
    run-agC side = ARc.RunC.run-agP nil-ag (λ i pv n → nodeF i pv n (side i pv n))

  -- ★★ the map's answer: of the walked tree's shape, its children moved (every node kept)
  run-agP : c₀ ≡ CR.CovR.c C → ∀ (v : MV T) n → Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.AgP fmt ans bw fG src (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) v (er (RecOutW.w (map-run v n)))
  run-agP ce = Cut.run-agC (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) (λ i pv n → inj₁ (map-mt ce i pv n))
