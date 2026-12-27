-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyMeaning — plan 0.159, the other tree walks, map B40: ★★ WHAT THE LENT COPY'S
-- NODE WRITES MEAN (`CopySetup.CSU.Loop.CMeaning`), from the core's run, as `MapMeaning` for the owned map. Where the
-- lent cover read the map (`CoverB.CNB.CovNB`, its reader's part `CoverRead.CR.ofNB`), its loop's code (`copyCode`: every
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
open import Data.List.Relation.Binary.Permutation.Propositional using (↭-reflexive)
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
open import Once.LinCore.VCode.Arm.TreeWrite.Walked using (wks; wks-self)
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
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; σS)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWalk.FnRunLent fmt ans bw using (wsz-layIn)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverB fmt ans bw using (module CNB)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.MapStatic fmt ans bw using (module MS)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore; module CA)
open import Once.LinCore.VCode.Arm.TreeWrite.Relab fmt ans bw using (module RL)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyStatic fmt ans bw using (kids-in; kids-uniq; module CS)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWalk.NodeFacts
import Once.LinCore.VCode.Arm.TreeWrite.MapFields
import Once.LinCore.VCode.Arm.TreeWrite.Shape
import Data.List.Membership.Propositional.Properties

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
          {Γ′} {ds′ : Defs Γ′} {E X G} {alg : Tm Γ′ E X (μt (Kone ⊕f G))} {x : ℕ}
          (CB : CNB.CovNB U ncty ds′ G alg x) {E′} {e : MV E′} (Mc : MapCore (CNB.CovNB.fG CB) e (CNB.CovNB.c CB))
          (nA : NotFn (μt (Kone ⊕f G))) where
  open CA U ncty (CR.ofNB U ncty CB) Mc nA using (T; wC; nE; LS; ansOf; module CoreAt; off-in)
  open CNB.CovNB CB using (fG; fs; p; qs; kE; ok; is; cpE; fsE; inPl)
  open Lowering U ncty using (module TreeWrite; module TreeNames; cellOff)
  open TreeWrite x wC p qs fs using (words)
  open MS U ncty x wC p qs fs G kE using (module Placed)
  open CS U ncty x wC p qs fs using (mem-words)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; module Loop)

  -- (a field's offset in a cell of `w` words, inside it)
  off-lt : ∀ {j w} → j < w → cellOff w j < w
  off-lt {j} {w} lt = subst (cellOff w j <_) (Data.Nat.Properties.m≤n⇒m⊔n≡n (Data.Nat.Properties.≤-trans (s≤s z≤n) lt)) (off-in lt)

  -- (the lent map moves no child: each slot's child its own)
  module CKm = Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs

  -- ★ the copy's loop code, from the lent cover
  copyCode : LitOK → OpC → (popL takeL endL : ℕ) → CCode
  copyCode lok oV popL takeL endL = record
    { lok = lok ; oV = λ {s} {x′} {y₀} → oV {s} {x′} {y₀} ; G = G ; fG = fG ; LS = LS ; x = x ; wC = wC ; p = p ; qs = qs ; fs = fs
    ; kE = kE ; nE = nE ; wlen = trans (sym (wsz-layIn {G} fG 0)) nE ; popL = popL ; takeL = takeL ; endL = endL
    ; ws = words ; is = is ; cc = TreeNames.flds x + wC ; c″ = CNB.CovNB.fr CB ; cpE = cpE
    ; flc = subst (λ w → TreeNames.flds x + w ≤ TreeNames.flds x + wC) (sym nE) Data.Nat.Properties.≤-refl
    ; kU = subst Unique (sym kE) (kids-uniq G 0)
    ; perm = ↭-reflexive (CKm.map-src (p ∷ qs) (λ m → all-∈ (λ j → TreeWrite.src x wC p qs fs j ≡ᵇ j) {p ∷ qs} inPl m))
    ; kB = λ {q} qm → off-lt (subst (q <_) nE (proj₂ (kids-in G 0 (subst (q ∈_) kE qm))))
    ; wB = λ m → off-lt (subst (_ <_) (trans (sym (Once.LinCore.VCode.Arm.TreeWrite.MapFields.fields-len fmt ans bw fG 0 _ fsE)) nE)
                                       (proj₂ (proj₂ (mem-words m)))) }

  wk-self : ∀ {X : Set} (ks : List X) → length (p ∷ qs) ≡ length ks
          → wks (p ∷ qs) (map (TreeWrite.src x wC p qs fs) (p ∷ qs)) ks ≡ ks
  wk-self ks l = trans (cong (λ ys → wks (p ∷ qs) ys ks) (CKm.map-src (p ∷ qs) (λ m → all-∈ (λ j → TreeWrite.src x wC p qs fs j ≡ᵇ j) {p ∷ qs} inPl m)))
                       (wks-self (p ∷ qs) ks (subst Unique (sym kE) (kids-uniq G 0)) l)

  module At (lok : LitOK) (oV : OpC) (popL takeL endL : ℕ)
            (plWB : all (λ w → plainE (proj₂ w)) words ≡ true)
            {frm : ℕ} {bl : List (VBlock ℕ)} {st} (S : CSetup (copyCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL takeL endL) frm bl st)
            (θ : Id → ℕ) (hp₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf)) (al₀ : AllocState {FS}) where
    module LP = Loop {copyCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) popL takeL endL} {frm} {bl} {st} S θ hp₀ al₀
    open LP
    open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC; place; LiveB)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeFacts.NF fmt ans bw {FS} U ncty wordOf ldConst fr P fG LS using (TV)
    open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (treeW; KidsAt)
    open TCs fG using (cs)

    -- ★ each copy word: the core's value of its term, at the node block's symbols
    module OkAt {i} {pv : MV (LF∙ G T)} {wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (place θ i) 0 (ordW wp))
                (nv : ℕ) (c : Id) where
      open NodeAt vvp at nv c
      open CoreAt i pv nv using (tr-at; wslot)

      cwok : ∀ (ws′ : List (ℕ × SV)) → (∀ {j e′} → (j , e′) ∈ ws′ → (j , e′) ∈ words) → CO.CWOk ws′
      cwok []               inc = CO.c[]
      cwok ((j , e′) ∷ ws′) inc =
        CO.c∷ (proj₁ W) (proj₁ (proj₂ W))
              (Once.LinCore.VCode.Arm.TreeWrite.Shape.mt-own fmt ans bw OW (λ {k} {A} {d} o q → tr-at {k} {A} {d} o q) (proj₂ (proj₂ (proj₂ W))))
              OW (all-∈ (λ w → plainE (proj₂ w)) plWB m) (proj₁ MC) (cwok ws′ (λ m′ → inc (there m′)))
        where
          m = inc (here refl)
          W = wslot m
          MC = mem-words m
          OW = subst (λ e″ → own (kidsOf G 0) (proj₂ (layIn G 0)) e″ ≡ true) (sym (proj₁ (proj₂ MC)))
                     (Placed.own-word (∧-l ok) (proj₂ (proj₂ MC)) (proj₁ MC))

    -- ★ the placement and the answers' allocator at the end, for what the node's write means
    module Mean (φ : Id → ℕ) (alF : AllocState {FS}) (φ0 : ∀ j → θ j ≡ 0 → φ j ≡ 0) (φ1 : ∀ j → 1 ≤ φ j → 1 ≤ θ j) where
      -- the copy's cell: the answer's node (`CopyNode`)
      MNodeC : Set
      MNodeC = ∀ {i pv wp} (vvp : VV (θ , hp₀ , al₀) pv wp) (at : Rel.At {FS} U wordOf hp₀ (place θ i) 0 (ordW wp)) nv (h H₀ : HeapLocation → Maybe (Rel.W {FS} U wordOf))
             → TV θ hp₀ al₀ (mmu i (minr pv) , nv)
             → (∀ k → (∀ {q} → q ∈ p ∷ qs → ¬ k ≡ cellOff wC q)
                    → h (Rel.cellLoc {FS} U wordOf (place φ i) k)
                      ≡ NodeAt.CO.wrC vvp at nv (place φ i) H₀ (NodeAt.CO.cwrs vvp at nv (place φ i) (OkAt.cwok vvp at nv (place φ i) words (λ m → m)))
                          (Rel.cellLoc {FS} U wordOf (place φ i) k))
             → KidsAt h (place φ i) φ wC (p ∷ qs) (SM.LayerSem.kidsN LS pv nv)
             → All (λ kv → VV (φ , h , alF) (ansOf kv) (treeW φ (proj₁ kv) ∷ [])) (SM.LayerSem.kidsN LS pv nv)
             → LiveB alF (φ i) wC
             → VV (φ , h , alF) (ansOf (mmu i (minr pv) , nv)) (treeW φ (mmu i (minr pv)) ∷ [])

      -- ★★ what the node's writes mean
      meaning : MNodeC → CMeaning φ ansOf (TV θ hp₀ al₀) alF
      meaning mnode = record
        { mc-ok    = λ vvp at nv c → OkAt.cwok vvp at nv c words (λ m → m)
        ; mc-nil   = λ { j nv h (vnil q) → vnil (φ0 j q) }
        ; mc-node  = λ {i} {pv} vvp at nv h H₀ tv he KA as live →
                       mnode vvp at nv h H₀ tv he
                         (subst (KidsAt h (place φ i) φ wC (p ∷ qs))
                                (wk-self (SM.LayerSem.kidsN LS pv nv) (trans (cong length kE) (SM.LayerSem.kids-len LS pv nv))) KA) as live
        ; mc-kids  = λ { i pv nv (vcons vvp at lb) → proj₂ (NodeAt.ND.kids-at vvp at nv (place θ i) p qs kE (SM.LayerSem.kids-len LS pv nv))
                       ; i pv nv (vmuC () _ _ _) }
        ; mc-cells = λ { (v , n′) tv j c1 t1 →
                         Data.List.Membership.Propositional.Properties.∈-map⁺ φ
                           (subst (j ∈_) (sym (Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v))
                             (Once.LinCore.VCode.Arm.Recursion.KidCells.KC.cnt-tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG tv j
                               (subst (1 ≤_) (RL.cnt-relab fG v _ j) c1) (φ1 j t1))) }
        }
