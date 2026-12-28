-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapNode — plan 0.159, the other tree walks, map B14o: ★★ THE OWNED MAP'S WRITTEN
-- CELL IS THE ANSWER'S NODE (`MapMeaning.MM.At.MNode`). Slot by slot (`build`): child slot `j` holds the walked word
-- at field `src j`, moved there or left (`Writes.kid-src-at`), the answer at the walked child there
-- (`MapRunFacts.slot-y`, `MapFields.kid-entry`, `RelabP.RP.rsP-kid`; mirror M6); a changed word's slot the write's word (`wrH-hit`, the fields distinct); an unchanged word's slot its
-- old word, the core's (`MapFields.own-entry`, `MapRunFacts.word-y`, `MapStatic.ch-var`); the cell its words in order
-- (`CellWords`), live as the walked node's.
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

module Once.LinCore.VCode.Arm.TreeWrite.MapNode (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; normal; envOf; sv-inl; sv-inr; sv-unit)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; own; module Node; has)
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
import Once.LinCore.VCode.Arm.TreeWrite.MapCellFacts
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.MapFields
import Once.LinCore.VCode.Arm.TreeWrite.MapSem
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.CoreOpt.Recognise.Tree
import Once.LinCore.CoreOpt.Normalise
import Once.LinCore.Core.Values
import Data.List.Membership.Propositional.Properties
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)

open import Once.LinCore.VCode.Arm.TreeWrite.MapMeaning fmt ans bw using (module MM)
open import Once.LinCore.VCode.Arm.TreeWrite.CellWords fmt ans bw using (module CW)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL)
open import Once.LinCore.Core.Syntax fmt using (coh)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-var)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth-len; module View)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈; in-has)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (kids-in; kids-uniq)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
import Data.List.Membership.Propositional.Properties

module MN {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
          (C : CR.CovR U ncty G x) (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just (CR.CovR.z C))
          {cN : SV} (nodeT : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just cN)
          (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open MM {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e using (T; wC; nE; mapCode; ansOf; ansOfC; module CoreAt; nth-fieldAt; module At; map-mt; KMt)
  open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (src; module RPm; mvs; srcIn)
  open CR.CovR C using (fG; kids; fs; p; qs; kE; kidV)
  open Lowering U ncty using (module TreeWrite; module TreeNames; cellOff; fieldAt)
  open TreeWrite x wC p qs fs using (changed; goW; kid)
  open MS U ncty x wC p qs fs G kE using (mem-changed; word-split; uniq-ch; kid-has; ch-var; kid-src)
  open MRF ds′ pa alg nA fG kids nilS nodeT e using (cntM; yOf; slot-y; word-y)
  open MapRun ds′ pa alg nA fG kids nilS nodeT e using (map-run)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; wh-hit)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open LM {FS} U ncty wordOf ldConst fr P using (module Loop)
  open SlotsOf {G} using (Slot; sb; sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (fmts-nth; fmts-len; sk-kid; kid-entry; own-entry)
  open VRelW {FS} U wordOf using (VV; Rd; vcons; vmuC; LiveB; place)
  open View {FS} U wordOf fG using (SWs; SW; []; _∷_; sws-nth; sws-len)
  open CW {FS} U ncty wordOf using (at-ord-of)
  open CW.Layer {FS} U ncty wordOf fG using (slots-vv)
  open Rel {FS} U wordOf using (W; cellLoc)
  open Once.LinCore.VCode.Arm.TreeWrite.MapCellFacts.MN fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e
    using (build; sb-word; sk-inj; lb-of; module NF)

  LS = layerSem fG cntM e

  module AtN (lok : LitOK) (oV : OpC) (popL waitL : ℕ) (nodeC : VCode ℕ) (wcode : List (VIns ℕ)) (c₀ c″ : ℕ)
             (goE : goW changed c₀ ≡ just (wcode , c″)) (flc : TreeNames.flds x + proj₂ (layIn G 0) ≤ c₀)
             (plW : all (λ w → plainE (proj₂ w)) changed ≡ true)
             {frm : ℕ} {bl : List (VBlock ℕ)} {st}
             (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
    open Loop (mapCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc) frm bl st θ hp₀ al₀ using (module NodeAt)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; kid-word)

    module NodeW {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (place θ i) 0 (ordW wp)) (nv : ℕ)
                 (h : HeapLocation → Maybe W) (mK : KMt i pv nv) where
      open CoreAt i pv nv mK using (σc; p′; wEq; FM; wslot)
      open NF i pv nv using (mtvar; notKid)
      open Once.LinCore.VCode.Arm.TreeWrite.MapCellFacts.MN.AtN fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x C nilS nodeT nA e
             lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc plW {frm} {bl} {st} θ hp₀ al₀ using (module NodeP)
      open NodeP vvp at nv mK using (wrs-mem)
      wok = At.OkAt.wok lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc plW {frm} {bl} {st} θ hp₀ al₀ vvp at nv mK

      ok₀ = wok changed (λ m → m)
      c = place θ i

      -- ★ the cell, at any allocator where it is live: a word slot the writes' word, a child slot `q` the answer word of
      -- the child whose word the walked node held at `src q` (`ansW`: the map's the child's own word, the prune's null
      -- where it cut the child), each child's answer related there
      module Cell′ (cut : Id → MV (LF∙ G T) → MV T) (al : AllocState {FS}) (lb : LiveB al (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))))
                   (ansW : MV T × ℕ → W)
                   (hEw : ∀ j → kid j ≡ false → h (cellLoc c (cellOff wC j))
                               ≡ (NodeAt.WS.wrH vvp at nv) hp₀ ((NodeAt.WS.wrs vvp at nv) ok₀ ++ NodeAt.WS.mvW vvp at nv (NodeAt.WS.mvI vvp at nv)) (cellLoc c (cellOff wC j)))
                   (kidSlot : ∀ {q kv} → kid q ≡ true → kv ∈ SM.LayerSem.kidsN LS pv nv
                            → hp₀ (cellLoc c (cellOff wC (src q))) ≡ just (treeW θ (proj₁ kv)) → h (cellLoc c (cellOff wC q)) ≡ just (ansW kv))
                   (kidsV : All (λ kv → VV (θ , h , al) (ansOfC cut kv) (ansW kv ∷ [])) (SM.LayerSem.kidsN LS pv nv)) where
        R : Rd
        R = θ , h , al

        pv′ : MV (LF∙ G T)
        pv′ = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.fillL fmt ans bw fG src cut fG (slots fG pv) 0 pv (coh G T (er p′))

        RS₀ = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP-slots fmt ans bw fG src cut fG (slots fG pv) 0 pv p′ ([] , [] , sym (Data.List.Properties.++-identityʳ (slots fG pv)) , refl) (mvs pv)

        -- (the children are the kid fields, each read from a kid field)
        kidP : ∀ {q} → q ∈ p ∷ qs → kid q ≡ true
        kidP {q} qm = trans (kid-has q) (in-has {kidsOf G 0} {q} (subst (q ∈_) kE qm))

        kidCase : ∀ j r → nth (slots fG pv′) j ≡ just (sk r) → Σ W λ w → SW R (sk r) w × (h (cellLoc c (cellOff wC j)) ≡ just w)
        kidCase j r q =
          let (v , q′ , na , nb , re) = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.rsP-kid fmt ans bw fG src cut RS₀ q
              (w , nwp , swv) = sws-nth (NodeAt.ND.SWp vvp at nv) na
              lt = subst (j <_) (sym (fmts-len FM)) (nth-len (slots fG p′) nb)
              kj = trans (kid-has j) (sk-kid fG 0 p′ nb)
              jm = has-∈ (p ∷ qs) j kj
              fv = kid-src kidV jm
              mem = mtvar (subst (λ e′ → Mt σc e′ T q′) fv (fmts-nth FM (nth-fieldAt fs j lt) nb))
              (j₁ , e₁ , v₁ , ny₁ , dv₁) = kid-entry fG 0 (yOf fG pv nv) mem
              (n′ , ny , km) = slot-y fG pv nv na
              vEq = sk-inj (trans (sym (subst (λ z → nth (slots fG (yOf fG pv nv)) z ≡ just (sk v₁)) (sym e₁) ny₁)) ny)
              kv = Data.List.Relation.Unary.All.lookup kidsV km
              rE = trans re (cong (Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cut v) (trans dv₁ (cong er vEq)))
          in ansW (v , n′)
           , subst (λ z → VV R z (ansW (v , n′) ∷ [])) (sym rE) kv
           , kidSlot kj km (trans ((NodeAt.ND.at-wp vvp at nv) nwp) (cong just (Data.List.Properties.∷-injectiveˡ (kid-word swv))))

        wordCase : ∀ j {b} (d : ⟦ b ⟧b) → nth (slots fG pv′) j ≡ just (sb {b} d) → Σ W λ w → SW R (sb d) w × (h (cellLoc c (cellOff wC j)) ≡ just w)
        wordCase j {b} d q = by (word-split lt (notKid na))
          where
            RW = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.rsP-wrd fmt ans bw fG src cut RS₀ q
            h0 = proj₁ RW
            na = proj₁ (proj₂ RW)
            nb = proj₂ (proj₂ RW)
            SN = sws-nth (NodeAt.ND.SWp vvp at nv) na
            lt = subst (j <_) (sym (fmts-len FM)) (nth-len (slots fG p′) nb)
            -- (a word's field: the moves miss it)
            mvs-miss : ∀ (hp : HeapLocation → Maybe W) → (NodeAt.WS.wrH vvp at nv) hp ((NodeAt.WS.wrs vvp at nv) ok₀ ++ NodeAt.WS.mvW vvp at nv (NodeAt.WS.mvI vvp at nv)) (cellLoc c (cellOff wC j))
                     ≡ (NodeAt.WS.wrH vvp at nv) hp ((NodeAt.WS.wrs vvp at nv) ok₀) (cellLoc c (cellOff wC j))
            mvs-miss hp = trans ((NodeAt.WS.wrH-++ vvp at nv) hp ((NodeAt.WS.wrs vvp at nv) ok₀) (NodeAt.WS.mvW vvp at nv (NodeAt.WS.mvI vvp at nv)) (cellLoc c (cellOff wC j)))
                            ((NodeAt.WS.wrH-miss vvp at nv) ((NodeAt.WS.wrH vvp at nv) hp ((NodeAt.WS.wrs vvp at nv) ok₀)) (NodeAt.WS.mvW vvp at nv (NodeAt.WS.mvI vvp at nv)) (cellLoc c (cellOff wC j))
                               ((NodeAt.WS.mv-word-miss vvp at nv) kidP {j} (notKid na)))
            by : _ → Σ W λ w → SW R (sb d) w × (h (cellLoc c (cellOff wC j)) ≡ just w)
            by (inj₁ mch) =
              let (b′ , y , yq , mm) = wrs-mem changed (λ m → m) mch
                  uq = subst Unique (sym ((NodeAt.WS.wrs-fst vvp at nv) ok₀)) uniq-ch
              in wordOf d , refl
               , trans (hEw j (notKid na))
                   (trans (mvs-miss _)
                     ((NodeAt.WS.wrH-hit vvp at nv) hp₀ ((NodeAt.WS.wrs vvp at nv) ok₀) uq (subst (λ ww → (j , ww) ∈ (NodeAt.WS.wrs vvp at nv) ok₀) (sym (sb-word (trans (sym nb) yq))) mm)))
            by (inj₂ fv) =
              let mem = mtvar (subst (λ e′ → Mt σc e′ (Bt b) (mbase d)) fv (fmts-nth FM (nth-fieldAt fs j lt) nb))
                  (j₁ , e₁ , h′ , ny₁ , dh) = own-entry fG 0 (yOf fG pv nv) mem
                  ny0 = word-y fG pv nv na
                  wE = trans (sb-word (trans (sym ny0) (subst (λ z → nth (slots fG (yOf fG pv nv)) z ≡ just (sb h′)) (sym e₁) ny₁))) (cong wordOf (sym dh))
                  notW : ∀ {j₂ w₂} → (j₂ , w₂) ∈ (NodeAt.WS.wrs vvp at nv) ok₀ → ¬ cellLoc c (cellOff wC j₂) ≡ cellLoc c (cellOff wC j)
                  notW {j₂} m q″ =
                    let (e₂ , m₂) = (NodeAt.WS.wrs-in vvp at nv) ok₀ m
                        m₃ = subst (λ z → (z , e₂) ∈ changed) ((NodeAt.WS.off-inj vvp at nv) j₂ j ((NodeAt.WS.loc-inj vvp at nv) q″)) m₂
                    in ch-var m₃ (trans (proj₁ (proj₂ (mem-changed m₃))) fv)
              in proj₁ SN , trans (proj₂ (proj₂ SN)) wE
               , trans (hEw j (notKid na)) (trans (mvs-miss _) (trans ((NodeAt.WS.wrH-miss vvp at nv) hp₀ ((NodeAt.WS.wrs vvp at nv) ok₀) (cellLoc c (cellOff wC j)) notW) ((NodeAt.ND.at-wp vvp at nv) (proj₁ (proj₂ SN)))))

        slotAt : ∀ j s → nth (slots fG pv′) j ≡ just s → Σ W λ w → SW R s w × (h (cellLoc c (cellOff wC j)) ≡ just w)
        slotAt j (sk r) q = kidCase j r q
        slotAt j (sb d) q = wordCase j d q

        BW = build {R} {λ j w → h (cellLoc c (cellOff wC j)) ≡ just w} (slots fG pv′) slotAt

        lenW : length (proj₁ BW) ≡ wC
        lenW = trans (sws-len (proj₁ (proj₂ BW))) (trans (sym (FL.layIn-len fG 0 pv′)) nE)

        cell : VV R (mmu i (minr pv′)) (treeW θ (mmu i (minr pv)) ∷ [])
        cell = vcons (slots-vv fG (proj₁ (proj₂ BW)))
                 (at-ord-of (proj₁ BW) (λ {j} {w} q → subst (λ L → h (cellLoc c (cellOff L j)) ≡ just w) (sym lenW) (proj₂ (proj₂ BW) j w q)))
                 lb

        res : VV R (ansOfC cut (mmu i (minr pv) , nv)) (treeW θ (mmu i (minr pv)) ∷ [])
        res = subst (λ w → VV R (Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cut (mmu i (minr pv)) (er w)) (treeW θ (mmu i (minr pv)) ∷ [])) (sym wEq) cell

      -- ★ the map's cell: every slot as the writes left it, each child its own word, at the walk's allocator
      module Cell (tv : VV (θ , hp₀ , al₀) (mmu i (minr pv)) (treeW θ (mmu i (minr pv)) ∷ []))
                  (hE : ∀ k → h (cellLoc c k) ≡ (NodeAt.WS.wrH vvp at nv) hp₀ ((NodeAt.WS.wrs vvp at nv) ok₀ ++ NodeAt.WS.mvW vvp at nv (NodeAt.WS.mvI vvp at nv)) (cellLoc c k))
                  (kidsV : All (λ kv → VV (θ , h , al₀) (ansOf kv) (treeW θ (proj₁ kv) ∷ [])) (SM.LayerSem.kidsN LS pv nv)) where
        -- ★ a child's field after the node's code: the walked word at its source field
        kidAt : ∀ {q} → q ∈ p ∷ qs → kid q ≡ true → h (cellLoc c (cellOff wC q)) ≡ hp₀ (cellLoc c (cellOff wC (src q)))
        kidAt {q} qm kq = trans (hE (cellOff wC q))
                     ((NodeAt.WS.kid-src-at vvp at nv) ok₀ hp₀ (subst Unique (sym kE) (kids-uniq G 0))
                        (λ {k} km → (NodeAt.ND.hW vvp at nv) (proj₂ (kids-in G 0 (subst (src k ∈_) kE (srcIn km))))) qm kq)

        res : VV (θ , h , al₀) (ansOf (mmu i (minr pv) , nv)) (treeW θ (mmu i (minr pv)) ∷ [])
        res = Cell′.res (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) al₀ (lb-of tv) (λ kv → treeW θ (proj₁ kv)) (λ j _ → hE (cellOff wC j))
                (λ {q} kq _ hs → trans (kidAt (has-∈ (p ∷ qs) q kq) kq) hs) kidsV

    -- ★★ the node's write: the answer's node
    mnode : (cE : cN ≡ CR.CovR.c C) → At.MNode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc plW {frm} {bl} {st} θ hp₀ al₀ (map-mt cE)
    mnode cE {i} {pv} vvp at nv h tv hE kidsV = NodeW.Cell.res vvp at nv h (map-mt cE i pv nv) tv hE kidsV
