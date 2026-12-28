-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapMeaning — plan 0.159, the other tree walks, map B14: ★★ WHAT THE OWNED MAP'S
-- NODE WRITES MEAN (`LoopSetup.LM.Loop.Meaning`), from the core's run. Where the cover read the map
-- (`CoverRead.CR.CovR`), its loop's code (`mapCode`: the changed words, the fields they read, the map's layer meaning
-- `MapSem.layerSem` at the run's counter `MapRunFacts.MRF.cntM`); the answer at a subtree is the run's, at the walked
-- tree's names (`Relab.RL.relab`), its placement the tree's; the subtrees good where they are related (`TV`):
-- m-nil a nil's word, m-kids a node's children related, m-cells its cells the tree's, m-bnd each write in the cell;
-- m-ok each changed word the core's value (`MapFields.own-tr` at the run's layer, `MapStatic`); m-node the written cell
-- the answer's node (`CellWords`, `Relab.RS`, `MapFields.kid-entry`, `MapRunFacts.kids-y`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; not)
import Data.Bool.Base
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map; filterᵇ)
import Data.List.Properties
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic
import Relation.Nullary.Decidable.Core
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.MapMeaning (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var; normal; envOf; sv-inl; sv-inr; sv-unit; sv-in)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; own; module Node)
open import Once.LinCore.VCode.Arm.TreeWalk.Own fmt ans bw using (has-∈)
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

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
  ∧-r {true} e = e

  t≢f : true ≡ false → Data.Empty.⊥
  t≢f ()

  not-t : ∀ {b} → Data.Bool.Base.not b ≡ true → b ≡ false
  not-t {false} _ = refl

  all-∈ : ∀ {X : Set} (f : X → Bool) {xs : List X} {y} → all f xs ≡ true → y ∈ xs → f y ≡ true
  all-∈ f a (here refl) = ∧-l a
  all-∈ f {x ∷ _} a (there m) = all-∈ f (∧-r {f x} a) m

  nth-some : ∀ {X : Set} (xs : List X) j → j < length xs → Σ X λ y → nth xs j ≡ just y
  nth-some (y ∷ ys) zero    _         = y , refl
  nth-some (y ∷ ys) (suc j) (s≤s lt) = nth-some ys j lt

module MM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {Γ′} (ds′ : Defs Γ′) {E G} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G))) (x : ℕ)
          (C : CR.CovR U ncty G x) (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just (CR.CovR.z C))
          {c₀ : SV} (nodeT : normal ds′ alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c₀)
          (nA : NotFn (μt (Kone ⊕f G))) (e : MV E) where
  open CR.CovR C using (fG; kids; fs; p; qs; kE; wE; kidV; ok; nz; cE; fsE; y)
  open Lowering U ncty using (module TreeWrite; module TreeNames; cellOff)
  open TreeWrite x (wCT G) p qs fs using (changed; reads; goW; kid)
  open MS U ncty x (wCT G) p qs fs G kE using (rown-ch; mem-changed; word-split; uniq-ch; reads-sub; kid-has; module Placed)
  open Lowering U ncty using (fieldAt)
  open SlotsOf {G} using (sb; sk; slots)
  open Once.LinCore.VCode.Arm.TreeWrite.MapFields.MF fmt ans bw {G} using (FMts; mt-fields; fmts-nth; fmts-len; own-tr; sk-kid)

  open MRF ds′ pa alg nA fG kids nilS nodeT e using (cntM; yOf; kids-y; same-y)
  open MapRun ds′ pa alg nA fG kids nilS nodeT e using (map-run; map-node-mt)
  open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG (Once.LinCore.VCode.Arm.TreeWrite.MapSem.noAns fmt ans bw) cntM e using (mapY)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open LM {FS} U ncty wordOf ldConst fr P using (Code; Setup; module Loop)

  nth-fieldAt : ∀ (vs : List SV) j → j < length vs → nth vs j ≡ just (fieldAt vs j)
  nth-fieldAt (v ∷ vs) zero    _        = refl
  nth-fieldAt (v ∷ vs) (suc j) (s≤s lt) = nth-fieldAt vs j lt

  -- ★ the symbols at a node, and what its kept node stands for there (a map: every node's, `map-mt`; a prune: a kept
  -- node's, by its test)
  σAt : MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → Asg
  σAt pv nv = σT (layInT fG 0 (yOf fG pv nv))

  KMt : Id → MV (LF∙ G (μt (Kone ⊕f G))) → ℕ → Set
  KMt i pv nv = Mt (σAt pv nv) (sv-in (sv-inr y)) (μt (Kone ⊕f G)) (RecOutW.w (map-run (mmu i (minr pv)) nv))

  map-mt : c₀ ≡ CR.CovR.c C → ∀ i pv nv → KMt i pv nv
  map-mt refl i pv nv = subst (λ c′ → Mt (σAt pv nv) c′ (μt (Kone ⊕f G)) (RecOutW.w (map-run (mmu i (minr pv)) nv))) cE (map-node-mt i pv nv)

  -- ★ an own symbol at a node: the machine's for the core's (no kept node needed: a prune's test reads it at any node)
  tr-atS : ∀ pv nv {k A d} → own (kidsOf G 0) (proj₂ (layIn G 0)) (sv-var k) ≡ true
         → Asg.at (σAt pv nv) k A d → Asg.at (σS (SM.LayerSem.syms (layerSem fG cntM e) pv nv)) k A d
  tr-atS pv nv o (nf , m) = own-tr fG 0 (yOf fG pv nv) (mapY fG pv nv) (same-y fG pv nv nv) m (not-t (∧-r o))

  -- ★ the core's answer at a node: a node, its layer each field's term's (at `mK`, what its kept node stands for)
  module CoreAt (i : Id) (pv : MV (LF∙ G (μt (Kone ⊕f G)))) (nv : ℕ) (mK : KMt i pv nv) where
    σc : Asg
    σc = σAt pv nv

    NM = Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-node fmt ans bw mK


    opaque
      p′ : MV (LF∙ G (μt (Kone ⊕f G)))
      p′ = proj₁ (proj₂ NM)

      wEq : RecOutW.w (map-run (mmu i (minr pv)) nv) ≡ mmu (proj₁ NM) (minr p′)
      wEq = proj₁ (proj₂ (proj₂ NM))

      FM : FMts σc fs (slots fG p′)
      FM = mt-fields fG fsE (proj₂ (proj₂ (proj₂ NM)))

    -- an own symbol: the machine's for the core's
    tr-at : ∀ {k A d} → own (kidsOf G 0) (proj₂ (layIn G 0)) (sv-var k) ≡ true
          → Asg.at σc k A d → Asg.at (σS (SM.LayerSem.syms (layerSem fG cntM e) pv nv)) k A d
    tr-at {k} {A} {d} o q = tr-atS pv nv {k} {A} {d} o q

    -- ★ a changed word's slot: a word, the core's value of its term
    opaque
      wslot : ∀ {j e} → (j , e) ∈ changed → Σ Base λ b → Σ ⟦ b ⟧b λ d → (nth (slots fG p′) j ≡ just (sb {b} d)) × Mt σc e (Bt b) (mbase d)
      wslot {j} {e} m = by (nth-some (slots fG p′) j (subst (j <_) (fmts-len FM) lt))
        where
          MC : (kid j ≡ false) × (e ≡ fieldAt fs j) × (j < length fs)
          MC = mem-changed m
          lt : j < length fs
          lt = proj₂ (proj₂ MC)
          by : (Σ _ λ s → nth (slots fG p′) j ≡ just s) → Σ Base λ b → Σ ⟦ b ⟧b λ d → (nth (slots fG p′) j ≡ just (sb {b} d)) × Mt σc e (Bt b) (mbase d)
          by (sb {b} d , q) = b , d , q , subst (λ e′ → Mt σc e′ (Bt b) (mbase d)) (sym (proj₁ (proj₂ MC))) (fmts-nth FM (nth-fieldAt fs j lt) q)
          by (sk v , q) = Data.Empty.⊥-elim (t≢f (trans (sym (sk-kid fG 0 p′ q)) (trans (sym (kid-has j)) (proj₁ MC))))

  T : LTy
  T = μt (Kone ⊕f G)

  -- a field's offset in a cell of `w` words: before the last its own place, the last at the link
  off-in : ∀ {j w} → j < w → cellOff w j < 1 ⊔ w
  off-in {j} {w} lt = by (suc j ≡ᵇ w) refl
    where
      by : ∀ b → (suc j ≡ᵇ w) ≡ b → (if b then 0 else suc j) < 1 ⊔ w
      by true  _ = Data.Nat.Properties.m≤m⊔n 1 w
      by false q = Data.Nat.Properties.≤-trans
                     (Data.Nat.Properties.≤∧≢⇒< lt (λ eq → subst Data.Bool.Base.T q (Data.Nat.Properties.≡⇒≡ᵇ (suc j) w eq)))
                     (Data.Nat.Properties.m≤n⊔m 1 w)

  wC : ℕ
  wC = wCT G

  nE : proj₂ (layIn G 0) ≡ wC
  nE = Data.Nat.Properties.≡ᵇ⇒≡ (proj₂ (layIn G 0)) wC (subst Data.Bool.Base.T (sym wE) tt)

  open Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (src; module RPm; module CKm; perm; permK; mvs; srcIn)

  -- ★ a child's field and a changed word's: in the cell
  kidB : ∀ {q} → q ∈ p ∷ qs → cellOff wC q < cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))
  kidB {q} qm = subst (λ w → cellOff wC q < 1 ⊔ w) (sym (trans (sym (wsz-layIn {G} fG 0)) nE))
                  (off-in (subst (q <_) nE (proj₂ (Once.LinCore.VCode.Arm.TreeWrite.CopyStatic.kids-in fmt ans bw G 0 (subst (q ∈_) kE qm)))))

  bnd-ch : ∀ {j e} → (j , e) ∈ changed → cellOff wC j < cellW lay-null (wsz (LF∙ (Kone ⊕f G) T))
  bnd-ch m = let (_ , _ , lt) = mem-changed m
             in subst (λ w → cellOff wC _ < 1 ⊔ w) (sym (trans (sym (wsz-layIn {G} fG 0)) nE))
                  (off-in (subst (_ <_) (trans (sym (Once.LinCore.VCode.Arm.TreeWrite.MapFields.fields-len fmt ans bw fG 0 _ fsE)) nE) lt))

  -- ★ the map's loop code, from the cover
  -- (the map's first free name: above the fields' and the cell's words)
  flc₀ : TreeNames.flds x + proj₂ (layIn G 0) ≤ TreeNames.flds x + wC
  flc₀ = subst (λ w → TreeNames.flds x + w ≤ TreeNames.flds x + wC) (sym nE) Data.Nat.Properties.≤-refl

  -- (the writes' code from the first free name `c₀`: the map's above the cell's words, a prune's above its test's names)
  mapCode : LitOK → OpC → (popL waitL : ℕ) (nodeC : VCode ℕ) (wcode : List (VIns ℕ)) (c₀ c″ : ℕ)
          → goW changed c₀ ≡ just (wcode , c″) → TreeNames.flds x + proj₂ (layIn G 0) ≤ c₀ → Code
  mapCode lok oV popL waitL nodeC wcode c₀ c″ goE flc = record
    { lok = lok ; oV = λ {s} {x′} {y₀} → oV {s} {x′} {y₀} ; G = G ; fG = fG ; LS = layerSem fG cntM e ; x = x ; wC = wC ; p = p ; qs = qs ; fs = fs
    ; kE = kE ; nE = nE ; wlen = trans (sym (wsz-layIn {G} fG 0)) nE ; popL = popL ; waitL = waitL ; nodeC = nodeC
    ; R = reads changed ; ws = changed ; wcode = wcode ; c₀ = c₀ ; c″ = c″ ; goE = goE
    ; flc = flc
    ; perm = perm
    ; mvlt = λ {k} km → let (j , jm , ke) = Data.List.Membership.Propositional.Properties.∈-map⁻ src km
                         in subst (_< proj₂ (layIn G 0)) (sym ke) (proj₂ (Once.LinCore.VCode.Arm.TreeWrite.CopyStatic.kids-in fmt ans bw G 0 (subst (src j ∈_) kE (srcIn (mv-kid jm)))))
    ; mvB  = λ {j} jm → kidB (mv-kid jm)
    ; rown = rown-ch (∧-l ok) }
    where
      -- (a moved field: a child's)
      mv-kid : ∀ {j} → j ∈ filterᵇ (λ j′ → not (src j′ ≡ᵇ j′)) (p ∷ qs) → j ∈ p ∷ qs
      mv-kid {j} jm = proj₁ (Data.List.Membership.Propositional.Properties.∈-filter⁻ (λ j′ → Relation.Nullary.Decidable.Core.T? (not (src j′ ≡ᵇ j′))) {xs = p ∷ qs} jm)

  -- ★ the answer at a subtree: the run's, at the walked tree's names, each child slot `q` at the walked child `src q`
  -- (at a cut: the walked node `cut` makes, where its answer is a nil; the map's never is: `ansOf`)
  ansOfC : (Id → MV (LF∙ G T) → MV T) → MV T × ℕ → MV T
  ansOfC cut (v , n) = Once.LinCore.VCode.Arm.TreeWrite.RelabP.RP.relabP fmt ans bw fG src cut v (er (RecOutW.w (map-run v n)))

  ansOf : MV T × ℕ → MV T
  ansOf (v , n) = RPm.relabP v (er (RecOutW.w (map-run v n)))

  module MRP = Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.P.Perm fmt ans bw {FS} U ncty wordOf ldConst fr P fG src mvs permK

  module At (lok : LitOK) (oV : OpC) (popL waitL : ℕ) (nodeC : VCode ℕ) (wcode : List (VIns ℕ)) (c₀ c″ : ℕ)
            (goE : goW changed c₀ ≡ just (wcode , c″))
            (flc : TreeNames.flds x + proj₂ (layIn G 0) ≤ c₀) (plW : all (λ w → plainE (proj₂ w)) changed ≡ true)
            {frm : ℕ} {bl : List (VBlock ℕ)} {st}
            (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
    open Loop (mapCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL waitL nodeC wcode c₀ c″ goE flc) frm bl st θ hp₀ al₀
    open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG (layerSem fG cntM e) using (TV)

    -- ★ each changed word: the core's value of its term, at the node block's symbols
    module OkAt {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (VRelW.place {FS} U wordOf θ i) 0 (ordW wp)) (nv : ℕ) (mK : KMt i pv nv) where
      open NodeAt vvp at nv
      open CoreAt i pv nv mK

      wok : ∀ (ws′ : List (ℕ × SV)) → (∀ {j e} → (j , e) ∈ ws′ → (j , e) ∈ changed) → WS.WOk ws′
      wok []              inc = WS.w[]
      wok ((j , e) ∷ ws′) inc =
        WS.w∷ (proj₁ W) (proj₁ (proj₂ W)) (Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-own fmt ans bw OW (λ {k} {A} {d} o q → tr-at {k} {A} {d} o q) (proj₂ (proj₂ (proj₂ W))))
              OW (all-∈ (λ w → plainE (proj₂ w)) plW m) (reads-sub m) (proj₁ MC) (wok ws′ (λ m′ → inc (there m′)))
        where
          m = inc (here refl)
          W = wslot m
          MC = mem-changed m
          OW = subst (λ e′ → own (kidsOf G 0) (proj₂ (layIn G 0)) e′ ≡ true) (sym (proj₁ (proj₂ MC)))
                     (Placed.own-word (∧-l ok) (proj₂ (proj₂ MC)) (proj₁ MC))

    -- ★ a node's children related, where it is
    kidsTV : ∀ i pv nv → TV θ hp₀ al₀ (mmu i (minr pv) , nv) → All (TV θ hp₀ al₀) (SM.LayerSem.kidsN (layerSem fG cntM e) pv nv)
    kidsTV i pv nv (vcons vvp at lb) = proj₂ (NodeAt.ND.kids-at vvp at nv p qs kE (SM.LayerSem.kids-len (layerSem fG cntM e) pv nv))
    kidsTV i pv nv (vmuC () _ _ _)

    -- the node's write: the answer's node (`MapNode`)
    MNode : (mk : ∀ i pv nv → KMt i pv nv) → Set
    MNode mk = ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (VRelW.place {FS} U wordOf θ i) 0 (ordW wp)) nv
              (h : HeapLocation → Maybe (Rel.W {FS} U wordOf)) → TV θ hp₀ al₀ (mmu i (minr pv) , nv)
          → (∀ k → h (Rel.cellLoc {FS} U wordOf (VRelW.place {FS} U wordOf θ i) k)
                 ≡ NodeAt.WS.wrH vvp at nv hp₀ (NodeAt.WS.wrs vvp at nv (OkAt.wok vvp at nv (mk i pv nv) changed (λ m → m)) ++ NodeAt.WS.mvW vvp at nv (NodeAt.WS.mvI vvp at nv)) (Rel.cellLoc {FS} U wordOf (VRelW.place {FS} U wordOf θ i) k))
          → All (λ kv → VV (θ , h , al₀) (ansOf kv) (Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.treeW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} θ (proj₁ kv) ∷ [])) (SM.LayerSem.kidsN (layerSem fG cntM e) pv nv)
          → VV (θ , h , al₀) (ansOf (mmu i (minr pv) , nv)) (Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ.treeW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} θ (mmu i (minr pv)) ∷ [])

    -- ★★ what the node's writes mean
    meaning : (mk : ∀ i pv nv → KMt i pv nv) → MNode mk → Meaning θ ansOf (TV θ hp₀ al₀)
    meaning mk mnode = record
      { m-ok    = λ {i} {pv} vvp at nv → OkAt.wok vvp at nv (mk i pv nv) changed (λ m → m)
      ; m-bnd   = bnd-ch
      ; m-nil   = λ { j nv h (vnil q) → vnil q }
      ; m-node  = mnode
      ; m-kids  = kidsTV
      ; m-cells = λ { (v , n′) tv j c1 t1 →
                      Data.List.Membership.Propositional.Properties.∈-map⁺ θ
                        (subst (j ∈_) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v))
                          (Once.LinCore.VCode.Arm.Recursion.KidCells.KC.cnt-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG tv j
                            (subst (1 ≤_) (MRP.cnt-relabP v _ j) c1) t1)) }
      }
