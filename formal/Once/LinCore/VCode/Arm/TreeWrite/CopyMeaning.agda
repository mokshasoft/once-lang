-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyMeaning — plan 0.159, the other tree walks, map B40: ★★ WHAT THE LENT COPY'S
-- NODE WRITES MEAN (`CopySetup.CSU.Loop.CMeaning`), from the core's run, as `MapMeaning` for the owned map. Where the
-- lent copy's cover (`CoverRead.CR.CovCp`: the lent map's, `ofNBc`; a tree's copy's), its loop's code (`copyCode`: every
-- own word, the copy's code of them); the answer at a subtree is the core's run's (`CopyCore.CA.ansOf`, any run's
-- `CopyCore.MapCore`: the lent map's), placed by
-- `φ` (a node's copy where it is allocated, a nil where the walked tree has it: at 0); the subtrees good where they are
-- related (`TV`): mc-ok each word the core's value of its field (`CA.CoreAt.wslot`, `cwok`, as `MM.At.OkAt.wok` for all the own
-- words), mc-nil a nil's word, mc-kids a node's children related, mc-cells the answer's cells the copies of the tree's,
-- mc-node the copy's cell the answer's node (`CopyNode`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _⊔_; z≤n; s≤s; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (wks)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)

module Once.LinCore.VCode.Arm.TreeWrite.CopyMeaning (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Kone; _⊕f_; Bt)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone; mbase; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-var)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf; own)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; vbumpt; vst; jmp; _⨾_)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; σS)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
import Once.LinCore.VCode.Arm.TreeWrite.HoleFill
import Once.LinCore.VCode.Arm.TreeWrite.CopyRd
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.MapStatic fmt ans bw using (module MS)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; NodeMt; module CA)
import Once.LinCore.VCode.Arm.TreeWrite.Moved
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWrite.RelabP
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (module CS)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.Shape

private
  ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
  ∧-l {true} _ = refl

  t≢f : true ≡ false → Data.Empty.⊥
  t≢f ()

  all-∈ : ∀ {X : Set} (f : X → Bool) {xs : List X} {y} → all f xs ≡ true → y ∈ xs → f y ≡ true
  all-∈ f a (here refl) = ∧-l a
  all-∈ f {x ∷ _} a (there m) = all-∈ f (∧-r {f x} a) m
    where
      ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
      ∧-r {true} e = e


module CM {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {G : LF} {x : ℕ}
          (C : CR.CovR U ncty G x) {E′} {e : MV E′} (Mc : MapCore (CR.CovR.fG C) e (CR.CovR.c C))
          (nA : NotFn (μt (Kone ⊕f G))) (cut : Id → MV (LF∙ G (μt (Kone ⊕f G))) → MV (μt (Kone ⊕f G))) where
  open CA U ncty C Mc nA cut using (T; wC; nE; LS; ansOf; module CoreAt; tr-at)
  open CR.CovR C using (fG; fs; p; qs; kE; ok; fsE)
  open Lowering U ncty using (module TreeWrite; module TreeNames; cellOff)
  open TreeWrite x wC p qs fs using (words)
  open MS U ncty x wC p qs fs G kE using (module Placed)
  open CS U ncty x wC p qs fs using (mem-words)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyRd.RD.At fmt ans bw U ncty C wordOf ldConst fr P using (CcArgs; module CcArgs; ccA)

  -- ★ at a lent copy's code (`ccA`: the reader's node, an instance's choices `A`)
  module At (lok : LitOK) (oV : OpC) (A : CcArgs)
            (plWB : all (λ w → plainE (proj₂ w)) words ≡ true)
            {frm : ℕ} {bl : List (VBlock ℕ)} {st} (S : CSetup (ccA lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) LS A) frm bl st)
            (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
    module LP = Loop {ccA lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) LS A} {frm} {bl} {st} S θ hp₀ al₀ using (src; ansW; module NodeAt)
    open LP
    open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC; place; LiveB)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleFill.HF fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (KidsW)
    open TCs fG using (cs)

    -- ★ each copy word: the core's value of its term, at the node block's symbols (at a node with the core's node form)
    module OkAt {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (place θ i) 0 (ordW wp))
                (nv : ℕ) (c : Id) (nm : NodeMt Mc i pv nv) where
      open NodeAt vvp at nv c
      open CoreAt i pv nv nm using (wslot)

      cwok : ∀ (ws′ : List (ℕ × SV)) → (∀ {j e′} → (j , e′) ∈ ws′ → (j , e′) ∈ words) → CO.CWOk ws′
      cwok []               inc = CO.c[]
      cwok ((j , e′) ∷ ws′) inc =
        CO.c∷ (proj₁ W) (proj₁ (proj₂ W))
              (Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-own fmt ans bw OW (λ {k} {A′} {d} o q → tr-at pv nv {k} {A′} {d} o q) (proj₂ (proj₂ (proj₂ W))))
              OW (all-∈ (λ w → plainE (proj₂ w)) plWB m) (proj₁ MC) (cwok ws′ (λ m′ → inc (there m′)))
        where
          m = inc (here refl)
          W = wslot m
          MC = mem-words m
          OW = subst (λ e″ → own (kidsOf G 0) (proj₂ (layIn G 0)) e″ ≡ true) (sym (proj₁ (proj₂ MC)))
                     (Placed.own-word (∧-l ok) (proj₂ (proj₂ MC)) (proj₁ MC))

    -- ★ the placement and the answers' allocator at the end, the core's node form at a kept node
    module Mean (φ : Id → ℕ) (alF : AllocState {FS}) (φ0 : ∀ j → θ j ≡ 0 → φ j ≡ 0) (φ1 : ∀ j → 1 ≤ φ j → 1 ≤ θ j)
                (nmK : ∀ i pv nv → CcArgs.keep A i pv nv ≡ true → NodeMt Mc i pv nv) where
      -- the copy's cell: the answer's node (`CopyNode`), its children's words the answers' (`ansW`)
      -- (a record: met through two module copies it is compared by its arguments, never unfolded)
      record MNodeC : Set where
        field
          node-vv : ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (place θ i) 0 (ordW wp)) nv (h H₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf))
                 → (kk : CcArgs.keep A i pv nv ≡ true) → TV θ hp₀ al₀ (mmu i (minr pv) , nv)
                 → (∀ k → (∀ {q} → q ∈ p ∷ qs → ¬ k ≡ cellOff wC q)
                        → h (Rel.cellLoc {FS} U wordOf (place φ i) k)
                          ≡ NodeAt.CO.wrC vvp at nv (place φ i) H₀ (NodeAt.CO.cwrs vvp at nv (place φ i) (OkAt.cwok vvp at nv (place φ i) (nmK i pv nv kk) words (λ m → m)))
                              (Rel.cellLoc {FS} U wordOf (place φ i) k))
                 → KidsW h (place φ i) wC (ansW φ) (p ∷ qs) (wks (p ∷ qs) (map src (p ∷ qs)) (SM.LayerSem.kidsN LS pv nv))
                 → All (λ kv → VV (φ , h , alF) (ansOf kv) (ansW φ kv ∷ [])) (SM.LayerSem.kidsN LS pv nv)
                 → (∀ {kv kv′} → kv ∈ SM.LayerSem.kidsN LS pv nv → kv′ ∈ SM.LayerSem.kidsN LS pv nv → proj₁ kv ≡ proj₁ kv′ → ansW φ kv ≡ ansW φ kv′)
                 → LiveB alF (φ i) wC
                 → VV (φ , h , alF) (ansOf (mmu i (minr pv) , nv)) (treeW φ (mmu i (minr pv)) ∷ [])

-- ★★ THE LENT MAP'S (and a tree's copy's): every node kept, the core's node form at every node, the identity relabelling
module CMap {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
            (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
            (P : List (VFun ℕ))
            {G : LF} {x : ℕ}
            (CB : CR.CovCp U ncty G x) {E′} {e : MV E′} (Mc : MapCore (CR.CovR.fG (CR.CovCp.rd CB)) e (CR.CovR.c (CR.CovCp.rd CB)))
            (nA : NotFn (μt (Kone ⊕f G))) where
  C = CR.CovCp.rd CB
  open CA U ncty C Mc nA (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) using (T; wC; nE; LS; ansOf)
  open CR.CovR C using (fG; fs; p; qs; kE)
  open CR.CopyCode (CR.CovCp.cc CB) using (is; cpE)
  open Lowering U ncty using (module TreeWrite; module TreeNames)
  open TreeWrite x wC p qs fs using (words)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; module Loop)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyRd.RD.At fmt ans bw U ncty C wordOf ldConst fr P using (CcArgs; ccA)
  module MDc = Once.LinCore.VCode.Arm.TreeWrite.Moved.MD fmt ans bw U ncty C using (mvs; permK; src)
  module MRP = Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.P.Perm fmt ans bw {FS} U ncty wordOf ldConst fr P fG MDc.src MDc.mvs MDc.permK using (cnt-relabP)

  -- ★ the copy's choices: every node kept, its visit the head, nothing loaded before the node block
  args : (popL takeL endL : ℕ) → CcArgs
  args popL takeL endL = record
    { popL = popL ; takeL = takeL ; endL = endL ; have = [] ; hvO = λ () ; is = is ; cc = TreeNames.flds x + wC
    ; c″ = CR.CopyCode.fr (CR.CovCp.cc CB) ; cpE = cpE
    ; flc = subst (λ w → TreeNames.flds x + w ≤ TreeNames.flds x + wC) (sym nE) Data.Nat.Properties.≤-refl
    ; keep = λ _ _ _ → true ; visitC = vbumpt (TreeNames.acc x) wC ⨾ vst (TreeNames.d x) 0 (TreeNames.acc x) ⨾ jmp 2 []
    ; headL = 1 ; nodeL = 2 ; waitL = 3 }

  -- ★ the copy's loop code
  copyCode : LitOK → OpC → (popL takeL endL : ℕ) → CCode
  copyCode lok oV popL takeL endL = ccA lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) LS (args popL takeL endL)

  module At (lok : LitOK) (oV : OpC) (popL takeL endL : ℕ)
            (plWB : all (λ w → plainE (proj₂ w)) words ≡ true)
            {frm : ℕ} {bl : List (VBlock ℕ)} {st} (S : CSetup (copyCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL takeL endL) frm bl st)
            (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
    module AG = CM.At {FS} U ncty wordOf ldConst fr P C Mc nA (Once.LinCore.VCode.Arm.TreeWrite.RelabP.keepN fmt ans bw) lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (args popL takeL endL) plWB S θ hp₀ al₀ using (module LP; module Mean; module OkAt)
    open AG.LP using (module NodeAt)
    open Loop S θ hp₀ al₀ using (CMeaning; ansW-all; module AllKept)
    open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC; place; LiveB)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW)

    module Mean (φ : Id → ℕ) (alF : AllocState {FS}) (φ0 : ∀ j → θ j ≡ 0 → φ j ≡ 0) (φ1 : ∀ j → 1 ≤ φ j → 1 ≤ θ j)
                (nmt : ∀ i pv nv → NodeMt Mc i pv nv) where
      open AG.Mean φ alF φ0 φ1 (λ i pv nv _ → nmt i pv nv) using (MNodeC; module MNodeC)

      -- ★★ what the node's writes mean
      meaning : (∀ pv nv → TCs.csL fG fG pv ≡ TCs.css fG (SM.LayerSem.kidsN LS pv nv)) → MNodeC → CMeaning φ ansOf (TV θ hp₀ al₀) alF
      meaning csK mnode = record
        { mc-ok    = λ {i} {pv} vvp at nv c _ → AG.OkAt.cwok vvp at nv c (nmt i pv nv) words (λ m → m)
        ; mc-nil   = λ { j nv h (vnil q) → vnil (φ0 j q) }
        ; mc-cut   = λ { i pv nv h () gd }
        ; mc-node  = λ vvp at nv h H₀ kk tv he KW as live → MNodeC.node-vv mnode vvp at nv h H₀ kk tv he KW as
                       (λ {kv} {kv′} _ _ e → trans (ansW-all (λ _ _ _ → refl) φ kv) (trans (cong (treeW φ) e) (sym (ansW-all (λ _ _ _ → refl) φ kv′)))) live
        ; mc-kids  = λ { i pv nv kk (vcons vvp at lb) → proj₂ (NodeAt.ND.kids-at vvp at nv (place θ i) p qs kE (SM.LayerSem.kids-len LS pv nv))
                       ; i pv nv kk (vmuC () _ _ _) }
        ; mc-cells = λ { (v , n′) tv j c1 t1 →
                         AllKept.kin-all (λ _ _ _ → refl) csK (SM.sz fG v) (v , n′) Data.Nat.Properties.≤-refl
                           (subst (j ∈_) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v))
                             (Once.LinCore.VCode.Arm.Recursion.KidCells.KC.cnt-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG tv j
                               (subst (1 ≤_) (MRP.cnt-relabP v _ j) c1) (φ1 j t1))) }
        }
