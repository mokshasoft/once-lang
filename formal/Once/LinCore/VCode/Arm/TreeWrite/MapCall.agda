-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapCall — plan 0.159, the other tree walks, map B15c: ★★ THE OWNED MAP'S CALL AT ITS
-- FUNCTION (`Lowering.TreeWrite.mapFun`, as `mapOwned` builds it where the cover read the map). Its blocks
-- (`MapCode.MC.MB`: the start, the node block, the waits, the pop, the end, the nil root's), its loop code from the cover
-- (`MapMeaning.MM.mapCode`, its node block's code `MB.is-eq`/`next-eq`), the writes' meaning (`MapMeaning`, `MapNode`):
-- `FnMap.FM.Call.callRun` gives the run to the caller's next code, the heap as it was off the tree's blocks, the answer
-- at the walked tree's names related there (`ansOf`), the allocator as it was.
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
import Once.LinCore.VCode.Arm.Recursion.Cells
open import Data.List using (upTo)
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
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module MemOps; LocState; module LocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.MapCall (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Arm.TreeWrite.MapCode fmt ans bw using (module MC)

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; own; module Node)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; VCode; VIns; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent fmt ans bw using (wsz-layIn)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs; module KC)
open import Once.LinCore.VCode.Arm.TreeWrite.Cover fmt ans bw using (module CN)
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
import Once.LinCore.VCode.Arm.TreeWrite.MapNode
import Once.LinCore.VCode.Arm.TreeWrite.MapCode
import Once.LinCore.VCode.Arm.TreeWrite.FnMap
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Sim.Names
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
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CellWords fmt ans bw using (module CW)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (module FL)
open import Once.LinCore.Core.Syntax fmt using (coh)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-var)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (has)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth-len; module View)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)

private
  ≡ᵇ-refl : ∀ k → (k ≡ᵇ k) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc k) = ≡ᵇ-refl k

  any-∈ : ∀ (ks : List ℕ) {k} → k ∈ ks → Data.Bool.ListAction.any (k ≡ᵇ_) ks ≡ true
  any-∈ (y ∷ ys) {k} (here refl) = cong (Data.Bool.Base._∨ Data.Bool.ListAction.any (k ≡ᵇ_) ys) (≡ᵇ-refl k)
  any-∈ (y ∷ ys) {k} (there m)   = by (k ≡ᵇ y)
    where
      by : ∀ b → b Data.Bool.Base.∨ Data.Bool.ListAction.any (k ≡ᵇ_) ys ≡ true
      by true  = refl
      by false = any-∈ ys m

module MCl {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ))
           {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G)))
           (C : CN.CovN U ncty ds′ G alg (wsz E)) (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open MM {FS} U ncty wordOf ldConst fr P ds′ pa alg (wsz E) (CR.ofN U ncty C) (CN.CovN.nilS C) (CN.CovN.nodeT C) nA e using (T; wC; mapCode; ansOf; module At; map-mt; flc₀)
  open CN.CovN C using (fG; kids; nilS; nodeT; fs; p; qs; kE)
  open Lowering U ncty using (module TreeWrite; module TreeNames; seqI)
  open TreeNames (wsz E) using (flds; t; acc)
  open TreeWrite (wsz E) wC p qs fs using (changed; goW; kid; inPlace; mapFun; module MapD)
  open MRF ds′ pa alg nA fG kids nilS nodeT e using (cntM)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open LM {FS} U ncty wordOf ldConst fr P using (Setup)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅; susp)
  open VRelW {FS} U wordOf using (VV; vv-len; place)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (sets-last)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Cells; module Cells)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; kid-word)
  open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids)
  open TCs fG using (cs)
  open Once.LinCore.VCode.Arm.TreeWrite.FnMap.FM fmt ans bw {FS} U ncty wordOf ldConst fr P using (Res; module Call)
  open MC U ncty (wsz E) wC p qs fs using (popL; endL; afterL; stepC)

  x : ℕ
  x = wsz E

  ps : List ℕ
  ps = upTo x ++ x ∷ []

  module Run (lok : LitOK) (oV : OpC) (j : ℕ) (is : List (VIns ℕ)) (c′ : ℕ) (inP : inPlace [] (flds + wC) ≡ just (is , c′))
             (plW : all (λ w → plainE (proj₂ w)) changed ≡ true)
             (fF : findFn P (e-fn (nameOf j)) ≡ just (mapFun j ps (is , c′))) where
    F : VFun ℕ
    F = mapFun j ps (is , c′)

    module B (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) = MC.MB U ncty x wC p qs fs {FS} wordOf ldConst fr P {G} (fr F) st is

    IE = B.is-eq [] (flds + wC) inP

    wcode : List (VIns ℕ)
    wcode = proj₁ IE

    goE : goW changed (flds + wC) ≡ just (wcode , c′)
    goE = proj₁ (proj₂ IE)

    nodeC : VCode ℕ
    nodeC = seqI is MapD.nextC

    Cd = mapCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL 2 nodeC wcode (flds + wC) c′ goE flc₀

    setup : ∀ st → Setup Cd (fr F) (VFun.blocks F) st
    setup st = record { nodeE = trans (cong (seqI is) (B.next-eq st)) (proj₂ (proj₂ IE)) }

    module CL = Call Cd F (nameOf j) fF afterL endL refl (B.b0 []) (B.ba []) setup

    -- ★★ the call: the answer at the walked tree's names, related where the call leaves the heap
    mapRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ wsE xw (θ : Id → ℕ) (v : MV T) n
           → gets e₀ as ≡ just (wsE ++ xw ∷ [])
           → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) e wsE
           → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
           → Cells wC (Mem.alloc m₀) (map (place θ) (tids v))
           → LocState.halted (Mem.loc m₀) ≡ false
           → Res frm₀ bl₀ cK st₀ e₀ m₀ (nameOf j) as r₀ (treeW θ v) (map θ (cs v))
                 (λ h → VV (θ , h , Mem.alloc m₀) (ansOf (v , n)) (treeW θ v ∷ []))
    mapRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ wsE xw θ v n eg vE vX CL hm =
      CL.callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ (wsE ++ xw ∷ []) θ (v , n) eg EX TVv UQ hm θ (ansOf)
        (Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF.TV fmt ans bw {FS} U ncty wordOf ldConst fr P fG (layerSem fG cntM e) θ hp₀ al₀)
        (At.meaning lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL 2 nodeC wcode (flds + wC) c′ goE flc₀ plW {fr F} {VFun.blocks F} {stF} θ hp₀ al₀ (map-mt refl)
          (Once.LinCore.VCode.Arm.TreeWrite.MapNode.MN.AtN.mnode fmt ans bw {FS} U ncty wordOf ldConst fr P ds′ pa alg x (CR.ofN U ncty C) (CN.CovN.nilS C) (CN.CovN.nodeT C) nA e
             lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL 2 nodeC wcode (flds + wC) c′ goE flc₀ plW {fr F} {VFun.blocks F} {stF} θ hp₀ al₀ refl))
        TVv (B.bp []) refl (B.be []) (B.wb2 stF)
        (cong (Data.Bool.Base._∨ Data.Bool.ListAction.any (p ≡ᵇ_) qs) (≡ᵇ-refl p))
        (λ {q} m → any-∈ (p ∷ qs) (there m))
        (λ pv nv → KC.csL-kids fG (Once.LinCore.VCode.Arm.TreeWrite.MapSem.noAns fmt ans bw) cntM e fG pv nv)
      where
        hp₀ = LocState.heapMem (Mem.loc m₀)
        al₀ = Mem.alloc m₀
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        KW : xw ∷ [] ≡ treeW θ v ∷ []
        KW = kid-word vX
        EX : sets ∅ ps (wsE ++ xw ∷ []) x ≡ just (treeW θ v)
        EX = trans (sets-last ∅ (upTo x) wsE x xw (trans (Data.List.Properties.length-upTo x) (sym (vv-len vE))))
                   (cong just (Data.List.Properties.∷-injectiveˡ KW))
        TVv : VV (θ , hp₀ , al₀) v (treeW θ v ∷ [])
        TVv = subst (VV (θ , hp₀ , al₀) v) KW vX
        UQ : Unique (map θ (cs v))
        UQ = subst Unique (trans (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.ser-map fmt ans bw {FS} U ncty wordOf ldConst fr P θ (tids v))
                                 (cong (map θ) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v))))
                   (Cells.c-uniq CL)
