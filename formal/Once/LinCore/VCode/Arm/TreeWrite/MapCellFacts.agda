-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapCellFacts — plan 0.159, the other tree walks, map B14o: the owned map's written
-- cell, its facts (`MapNode` reads them): a slot's word from each slot's (`build`), a symbol's place in the core's layer
-- (`NF.mtvar`), a word's slot no child's (`NF.notKid`), each changed word written as the core's value of its field
-- (`AtN.NodeP.wrs-mem`), the walked node's cell live (`lb-of`).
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

module Once.LinCore.VCode.Arm.TreeWrite.MapCellFacts (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; own; module Node)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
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
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL)
open import Once.LinCore.Core.Syntax fmt using (coh)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-var)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth-len; module View)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)

private
  has-nth : ∀ (ks : List ℕ) k → has ks k ≡ true → Σ ℕ λ c → nth ks c ≡ just k
  has-nth (y ∷ ys) k h = by (k ≡ᵇ y) refl h
    where
      by : ∀ b → (k ≡ᵇ y) ≡ b → b Data.Bool.Base.∨ has ys k ≡ true → Σ ℕ λ c → nth (y ∷ ys) c ≡ just k
      by true  q _  = 0 , cong just (sym (Data.Nat.Properties.≡ᵇ⇒≡ k y (subst Data.Bool.Base.T (sym q) tt)))
      by false _ h′ = let (c , e) = has-nth ys k h′ in suc c , e

  nth-some : ∀ {X : Set} (xs : List X) j → j < length xs → Σ X λ y → nth xs j ≡ just y
  nth-some (y ∷ ys) zero    _        = y , refl
  nth-some (y ∷ ys) (suc j) (s≤s lt) = nth-some ys j lt

  just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
  just-inj refl = refl

module MN {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
          (C : CR.CovR U ncty G x) (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just (CR.CovR.z C))
          (nodeT : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just (CR.CovR.c C))
          (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open MM {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e using (T; wC; nE; mapCode; ansOf; module CoreAt; nth-fieldAt; module At; map-mt)
  open CR.CovR C using (fG; kids; fs; p; qs; kE; kidV)
  open Lowering U ncty using (module TreeWrite; module TreeNames; cellOff; fieldAt)
  open TreeWrite x wC p qs fs using (changed; goW; kid)
  open MS U ncty x wC p qs fs G kE using (mem-changed; word-split; uniq-ch; kid-has; ch-var)
  open MRF ds′ pa alg nA fG kids nilS nodeT e using (cntM; yOf; slot-y; word-y)
  open MapRun ds′ pa alg nA fG kids nilS nodeT e using (map-run)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; wh-hit)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open LM {FS} U ncty wordOf ldConst fr P using (Setup; module Loop)
  open SlotsOf {G} using (Slot; sb; sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (fmts-nth; fmts-len; sk-kid; kid-entry; own-entry)
  open VRelW {FS} U wordOf using (VV; Rd; vcons; vmuC; LiveB; place)
  open View {FS} U wordOf fG using (SWs; SW; []; _∷_; sws-nth; sws-len)
  open CW {FS} U ncty wordOf using (at-ord-of)
  open CW.Layer {FS} U ncty wordOf fG using (slots-vv)
  open Rel {FS} U wordOf using (W; cellLoc)

  LS = layerSem fG cntM e

  -- a slot's word from each slot's
  build : ∀ {R} {Q : ℕ → W → Set} (ss : List Slot) → (∀ j s → nth ss j ≡ just s → Σ W λ w → SW R s w × Q j w)
        → Σ (List W) λ ws → SWs R ss ws × (∀ j w → nth ws j ≡ just w → Q j w)
  build []       f = [] , [] , λ _ _ ()
  build {R} {Q} (s ∷ ss) f =
    let (w , sw , qw) = f 0 s refl
        (ws , sws , qws) = build {R} {λ j → Q (suc j)} ss (λ j s′ q → f (suc j) s′ q)
    in w ∷ ws , sw ∷ sws , λ { zero w′ refl → qw ; (suc j) w′ q → qws j w′ q }

  sb-word : ∀ {b b′} {d : ⟦ b ⟧b} {y : ⟦ b′ ⟧b} → just (sb {b} d) ≡ just (sb {b′} y) → wordOf d ≡ wordOf y
  sb-word refl = refl

  sk-inj : ∀ {v v′ : MV T} → just (sk v) ≡ just (sk v′) → v ≡ v′
  sk-inj refl = refl

  sb≢sk : ∀ {b} {d : ⟦ b ⟧b} {v : MV T} → just (sb {b} d) ≡ just (sk v) → Data.Empty.⊥
  sb≢sk ()

  lb-of : ∀ {R : Rd} {i} {pv : MV (LF∙ G T)} {w} → VV R (mmu i (minr pv)) (w ∷ [])
        → LiveB (VRelW.alR {FS} U wordOf R) (VRelW.θR {FS} U wordOf R i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T)))
  lb-of (vcons _ _ lb) = lb
  lb-of (vmuC () _ _ _)

  -- the node's core facts: a symbol's place, a word's slot no child's
  module NF (i : Id) (pv : MV (LF∙ G T)) (nv : ℕ) where
    open CoreAt i pv nv (map-mt refl i pv nv) using (σc)

    mtvar : ∀ {k A q} → Mt σc (sv-var k) A q → (k , (A , er q)) ∈ layInT fG 0 (yOf fG pv nv)
    mtvar (m-var (_ , m)) = m

    -- (a word's slot is no child's)
    notKid : ∀ {j b} {h0 : ⟦ b ⟧b} → nth (slots fG pv) j ≡ just (sb {b} h0) → kid j ≡ false
    notKid {j} na = kf (kid j) refl
      where
        kf : ∀ bb → kid j ≡ bb → kid j ≡ false
        kf false q = q
        kf true  q =
          let (cn , ncn) = has-nth (p ∷ qs) j q
              ncn′ = subst (λ l → nth l cn ≡ just j) kE ncn
              lt2 = subst (cn <_) (SM.LayerSem.kids-len LS pv nv) (nth-len (kidsOf G 0) ncn′)
              (vn , nk) = nth-some (SM.LayerSem.kidsN LS pv nv) cn lt2
              (j₁ , e₁ , ns) = SM.LayerSem.kid-slot LS pv nv {v = proj₁ vn} {nc = proj₂ vn} ncn′ nk
          in Data.Empty.⊥-elim (sb≢sk (trans (sym na) (subst (λ z → nth (slots fG pv) z ≡ just (sk (proj₁ vn))) (sym e₁) ns)))

  module AtN (lok : LitOK) (oV : OpC) (popL waitL : ℕ) (nodeC : VCode ℕ) (wcode : List (VIns ℕ)) (c″ : ℕ)
             (goE : goW changed (TreeNames.flds x + wC) ≡ just (wcode , c″))
             (plW : all (λ w → plainE (proj₂ w)) changed ≡ true)
             {frm : ℕ} {bl : List (VBlock ℕ)} {st} (S : Setup (mapCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c″ goE) frm bl st)
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
    open Loop {mapCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c″ goE} {frm} {bl} {st} S θ hp₀ al₀ using (module NodeAt)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; kid-word)

    module NodeP {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (place θ i) 0 (ordW wp)) (nv : ℕ) where
      open CoreAt i pv nv (map-mt refl i pv nv) using (p′; wslot)
      wok = At.OkAt.wok lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c″ goE plW (map-mt refl) S θ hp₀ al₀ vvp at nv (map-mt refl i pv nv)

      ok₀ = wok changed (λ m → m)

      -- the writes: each changed field's, its word the core's
      wrs-mem : ∀ ws′ (inc : ∀ {j e} → (j , e) ∈ ws′ → (j , e) ∈ changed) {j e} → (j , e) ∈ ws′
              → Σ Base λ b → Σ ⟦ b ⟧b λ y → (nth (slots fG p′) j ≡ just (sb {b} y)) × ((j , wordOf y) ∈ (NodeAt.WS.wrs vvp at nv) (wok ws′ inc))
      wrs-mem ((j , e′) ∷ ws′) inc (here refl) =
        let W′ = wslot (inc (here refl)) in proj₁ W′ , proj₁ (proj₂ W′) , proj₁ (proj₂ (proj₂ W′)) , here refl
      wrs-mem ((j , e′) ∷ ws′) inc (there m) =
        let (b , y , q , mm) = wrs-mem ws′ (λ m′ → inc (there m′)) m in b , y , q , there mm
