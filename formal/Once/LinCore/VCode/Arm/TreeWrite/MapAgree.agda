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
open import Data.Sum.Base using (inj₁; inj₂)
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
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var)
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
          (C : CR.CovR U ncty ds′ G alg x) (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open MM {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nA e using (T; module CoreAt; nth-fieldAt)
  open CR.CovR C using (fG; kids; nilS; nodeT; fs; p; qs; kE; kidV; nz; inPl)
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

  open Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP fmt ans bw fG src using (AgP; agp-nil; agp-node; agPL-of)

  SlotAg : ∀ {H} → Flat H → MV (LF∙ H T) → MV (LF∙ H T) → Set
  SlotAg fH z y = ∀ j q → nth (slots fH y) j ≡ just (sk q) → Σ (MV T) λ w′ → (nth (slots fH z) j ≡ just (sk w′)) × AgP w′ (er q)

  private
    slot-len : ∀ {H} (fH : Flat H) (z : MV (LF∙ H T)) n → length (slots fH (yOf fH z n)) ≡ length (slots fH z)
    slot-len fH z n = MR.slots-len {FS} U ncty wordOf ldConst fr P fG fH (yOf fH z n) z

  mutual
    run-agP : ∀ (v : MV T) n → AgP v (er (RecOutW.w (map-run v n)))
    run-agP (mmu i (minl mone)) n =
      let (i′ , a , q) = mt-isnil nz (Out.mt (normal-sound {σS []} (noS []) alg n nilS (env-mt e) (m-inl m-unit)))
      in subst (λ w → AgP (mmu i (minl mone)) (er w)) (sym q) agp-nil
    run-agP (mmu i (minr pv)) n =
      subst (λ w → AgP (mmu i (minr pv)) (er w)) (sym (CoreAt.wEq i pv n))
        (agp-node (agPL-of fG (slots fG pv) 0 pv (CoreAt.p′ i pv n) (moved i pv n (mapL-agP fG pv n))))

    mapL-agP : ∀ {H} (fH : Flat H) (z : MV (LF∙ H T)) n → SlotAg fH z (yOf fH z n)
    mapL-agP f-id z n zero q e = z , refl , subst (λ q′ → AgP z (er q′)) (sk-inj′ e) (run-agP z n)
    mapL-agP f-id z n (suc j) q ()
    mapL-agP f-one z n j q ()
    mapL-agP f-b (mbase h) n zero q ()
    mapL-agP f-b (mbase h) n (suc j) q ()
    mapL-agP (f-pair fa fb) (mpair a b) n j q e = by (nth-++⁻ (slots fa (yOf fa a n)) _ j e)
      where
        by : _ → Σ (MV T) λ w′ → (nth (slots fa a ++ slots fb b) j ≡ just (sk w′)) × AgP w′ (er q)
        by (inj₁ l) = let (w′ , ew , ag) = mapL-agP fa a n j q l in w′ , nth-++ˡ (slots fa a) (slots fb b) ew , ag
        by (inj₂ (j′ , refl , r)) =
          let (w′ , ew , ag) = mapL-agP fb b (I.MapOut.n′ (I.mapL fa a n)) j′ q r
          in w′ , trans (cong (λ l → nth (slots fa a ++ slots fb b) (l + j′)) (slot-len fa a n)) (trans (nth-++ʳ (slots fa a) (slots fb b) j′) ew) , ag

    -- the answer's child slot `j`: the core's layer's at `src j`
    moved : ∀ i pv n → SlotAg fG pv (yOf fG pv n)
          → ∀ j q → nth (slots fG (CoreAt.p′ i pv n)) j ≡ just (sk q) → Σ (MV T) λ w′ → (nth (slots fG pv) (src (0 + j)) ≡ just (sk w′)) × AgP w′ (er q)
    moved i pv n sa j q nb =
      let lt = subst (j <_) (sym (fmts-len (CoreAt.FM i pv n))) (nth-len (slots fG (CoreAt.p′ i pv n)) nb)
          kj = trans (kid-has j) (sk-kid fG 0 (CoreAt.p′ i pv n) nb)
          fv = kid-src kidV inPl (has-∈ (p ∷ qs) j kj)
          mem = mtvar (subst (λ e′ → Mt (CoreAt.σc i pv n) e′ T q) fv (fmts-nth (CoreAt.FM i pv n) (nth-fieldAt fs j lt) nb))
          (j₁ , e₁ , v₁ , ny₁ , dv₁) = kid-entry fG 0 (yOf fG pv n) mem
          (w′ , ew , ag) = sa j₁ v₁ ny₁
      in w′ , subst (λ k → nth (slots fG pv) k ≡ just (sk w′)) (sym e₁) ew , subst (AgP w′) (sym dv₁) ag
