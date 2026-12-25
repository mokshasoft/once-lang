-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapAgree — plan 0.159, the other tree walks, map B15b: ★ THE MAP'S ANSWER HAS THE
-- WALKED TREE'S SHAPE (`run-ag`, `MapRen.MR.Ag`). By the run's own recursion (`InductionA.fold`, `mapL`): at a nil the
-- answer is nil's normal form's, a nil (`mt-isnil`, the cover's `nz`); at a node it is a node (`MapMeaning.MM.CoreAt.wEq`)
-- whose children stand where the core's layer has the run's answers at the walked children (`kid-er`: one value erased),
-- so of their shape (`agL-tr`).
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

open import Once.LinCore.VCode.Arm.TreeWrite.MapRen fmt ans bw using (module MR)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-inl; m-inr; m-unit; m-in; m-hidden; m-op; m-condˡ; m-condʳ; m-app; module Out; normal-sound)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (isNil)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (noS)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ)
open import Once.LinCore.Core.Syntax fmt using (One)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL)

private
  sk-inj′ : ∀ {G} {v v′ : MV (μt (Kone ⊕f G))} → just (SlotsOf.sk {G} v) ≡ just (SlotsOf.sk v′) → v ≡ v′
  sk-inj′ refl = refl

  mtvar : ∀ {ts k A q} → Mt (σT ts) (sv-var k) A q → (k , (A , er q)) ∈ ts
  mtvar (m-var (_ , m)) = m

  -- a nil's normal form stands for a nil
  mt-isnil : ∀ {σ G z} {w : MV (μt (Kone ⊕f G))} → isNil z ≡ true → Mt σ z (μt (Kone ⊕f G)) w → Σ Id λ i → Σ (MV One) λ a → w ≡ mmu i (minl a)
  mt-isnil q (m-in {i = i} (m-inl {x = a} m)) = i , a , refl
  mt-isnil () (m-in (m-inr _))
  mt-isnil () (m-var _)
  mt-isnil () m-hidden
  mt-isnil () (m-op _ _ _ _)
  mt-isnil () (m-condˡ _ _)
  mt-isnil () (m-condʳ _ _)
  mt-isnil () (m-app _ _ _)

module MA {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
          (C : CR.CovR U ncty ds′ G alg x) (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open MM {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nA e using (T; module CoreAt; nth-fieldAt)
  open CR.CovR C using (fG; kids; nilS; nodeT; fs; p; qs; kE; kidV; nz)
  open Lowering U ncty using (module TreeWrite; fieldAt)
  open MS U ncty x (wCT G) p qs fs G kE using (kid-var; kid-has)
  open MRF ds′ pa alg nA fG kids nilS nodeT e using (yOf)
  open MapRun ds′ pa alg nA fG kids nilS nodeT e using (map-run; module I)
  open SlotsOf {G} using (sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (fmts-nth; fmts-len; sk-kid; kid-entry)
  open MR {FS} U ncty wordOf ldConst fr P fG using (Ag; AgL; ag-nil; ag-node; al-id; al-one; al-b; al-pair)

  -- (a layer's slots: as many at any of its values)
  slots-len : ∀ {H} (fH : Flat H) (y y′ : MV (LF∙ H T)) → length (slots fH y) ≡ length (slots fH y′)
  slots-len fH y y′ = trans (sym (FL.layIn-len fH 0 y)) (FL.layIn-len fH 0 y′)

  -- ★ one shape moves along a layer whose children are erased the same
  agL-tr : ∀ {H} (fH : Flat H) (z y y′ : MV (LF∙ H T)) → AgL fH z (coh H T (er y))
         → (∀ j q q′ → nth (slots fH y) j ≡ just (sk q) → nth (slots fH y′) j ≡ just (sk q′) → er q ≡ er q′)
         → AgL fH z (coh H T (er y′))
  agL-tr f-id z y y′ (al-id ag) h = al-id (subst (Ag z) (h 0 y y′ refl refl) ag)
  agL-tr f-one z y y′ al-one h = al-one
  agL-tr f-b z y y′ al-b h = al-b
  agL-tr (f-pair fa fb) (mpair a b) (mpair ya yb) (mpair ya′ yb′) (al-pair pa pb) h =
    al-pair (agL-tr fa a ya ya′ pa (λ j q q′ u u′ → h j q q′ (nth-++ˡ (slots fa ya) (slots fb yb) u) (nth-++ˡ (slots fa ya′) (slots fb yb′) u′)))
            (agL-tr fb b yb yb′ pb (λ j q q′ u u′ → h (length (slots fa ya) + j) q q′
               (trans (nth-++ʳ (slots fa ya) (slots fb yb) j) u)
               (trans (cong (λ l → nth (slots fa ya′ ++ slots fb yb′) (l + j)) (slots-len fa ya ya′)) (trans (nth-++ʳ (slots fa ya′) (slots fb yb′) j) u′))))

  -- ★ the answer's children: erased, the core's layer's
  kid-er : ∀ i pv nv j q q′ → nth (slots fG (yOf fG pv nv)) j ≡ just (sk q) → nth (slots fG (CoreAt.p′ i pv nv)) j ≡ just (sk q′) → er q ≡ er q′
  kid-er i pv nv j q q′ ny nb =
    let lt = subst (j <_) (sym (fmts-len (CoreAt.FM i pv nv))) (nth-len (slots fG (CoreAt.p′ i pv nv)) nb)
        kj = trans (kid-has j) (sk-kid fG 0 (CoreAt.p′ i pv nv) nb)
        fv = kid-var kidV (has-∈ (p ∷ qs) j kj)
        mem = mtvar (subst (λ e′ → Mt (CoreAt.σc i pv nv) e′ T q′) fv (fmts-nth (CoreAt.FM i pv nv) (nth-fieldAt fs j lt) nb))
        (j₁ , e₁ , v₁ , ny₁ , dv₁) = kid-entry fG 0 (yOf fG pv nv) mem
    in trans (cong er (sk-inj′ (trans (sym ny) (subst (λ z → nth (slots fG (yOf fG pv nv)) z ≡ just (sk v₁)) (sym e₁) ny₁)))) (sym dv₁)

  -- ★★ the map's answer: of the walked tree's shape
  mutual
    run-ag : ∀ (v : MV T) n → Ag v (er (RecOutW.w (map-run v n)))
    run-ag (mmu i (minl mone)) n =
      let (i′ , a , q) = mt-isnil nz (Out.mt (normal-sound {σS []} (noS []) alg n nilS (env-mt e) (m-inl m-unit)))
      in subst (λ w → Ag (mmu i (minl mone)) (er w)) (sym q) ag-nil
    run-ag (mmu i (minr pv)) n =
      subst (λ w → Ag (mmu i (minr pv)) (er w)) (sym (CoreAt.wEq i pv n))
        (ag-node (agL-tr fG pv (yOf fG pv n) (CoreAt.p′ i pv n) (mapL-ag fG pv n) (kid-er i pv n)))

    mapL-ag : ∀ {H} (fH : Flat H) (z : MV (LF∙ H T)) n → AgL fH z (coh H T (er (yOf fH z n)))
    mapL-ag f-id z n = al-id (run-ag z n)
    mapL-ag f-one z n = al-one
    mapL-ag f-b z n = al-b
    mapL-ag (f-pair fa fb) (mpair a b) n = al-pair (mapL-ag fa a n) (mapL-ag fb b (I.MapOut.n′ (I.mapL fa a n)))
