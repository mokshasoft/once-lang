-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyListEnd — plan 0.159, the other tree walks: ★ THE LENT COPY'S CALL AS A
-- LIST WALK'S END (`WalkSiteL.WSL.ListEnd`): the answer's placement from the copies' order's facts (`Place`: the
-- walk's ids at the copies' blocks, every other id where the caller has it), and the call's result (`CopyCallEnd.CCE.Res`)
-- at an answer equal to `w` the end of a walk to `w` (`listEnd`: the copies written, the allocator bumped a cell a
-- node, grown; the end's placement the copies' at the answer's ids, the caller's elsewhere, `pick`). Stated over any
-- answer, view, placement and call: the lent map's, the copy's and the lent prune's (whose view has ids the answer has
-- not: its cut subtrees') give them.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Arm.TreeWrite.CopyListEnd (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; One; Defs; LTm; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vcall; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (occ)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (occ-all; in-occ)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng; rng-in)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCallEnd fmt ans bw using (module CCE)
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.TreeWalk.ChainFree
import Once.LinCore.VCode.Arm.Recursion.Cells
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.Words
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.WordsExt
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords

private
  one≰0 : 1 ≤ 0 → ⊥
  one≰0 ()

module CLE {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (stepsS; vstate)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV)
  open Once.LinCore.VCode.Sim.WordsExt.VE fmt ans bw {FS} U wordOf using (vv-ext)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (ListEnd; OldOrNew; nxt)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (bump; bumpN; next-bumpN; freed-bumpN; size-old)
  open CCE {FS} U ncty wordOf ldConst fr Pv using (Res; module Res; bumpN-slots; bumpN-marks)

  -- (the allocator bumped: its saved frames as they were)
  bumpN-saved : ∀ w k a → AllocState.saved-frames (bumpN w k a) ≡ AllocState.saved-frames a
  bumpN-saved w zero    a = refl
  bumpN-saved w (suc k) a = bumpN-saved w k (bump w a)

  -- (the allocator bumped: grown, every old block as it was)
  grow-bump : ∀ w k al₀ al → al ≡ bumpN w k al₀ → Grow al₀ al
  grow-bump w k al₀ .(bumpN w k al₀) refl = record
    { g-next = subst (AllocState.next-heap-ref al₀ ≤_) (sym (next-bumpN w k al₀)) (Data.Nat.Properties.m≤m+n _ k)
    ; g-size = λ y lt → size-old w k al₀ y lt
    ; g-free = λ y _ → freed-bumpN w k al₀ y }

  -- (a view's tree related: its nodes' blocks live, its node ids its cells')
  module Tv {G : LF} (fG : Flat G) (θ° : Id → ℕ) (v° : MV (μt (Kone ⊕f G))) {hp al ws} (tv : VV (θ° , hp , al) v° ws) where
    open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (tids; vv-tlive)
    open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG using (nids; cnt-tree)
    open TCs fG using (cs)

    CS : cs v° ≡ tids v°
    CS = Once.LinCore.VCode.Arm.TreeWalk.ChainFree.CF.cs-tids fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG v°

    occ-le : ∀ i → occ i (cs v°) ≤ cnt v° i
    occ-le i = subst (_≤ cnt v° i) (cong (occ i) (sym CS))
                 (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (occ i (tids v°)) (occ i (nids v°))) (Data.Nat.Properties.≤-reflexive (sym (cnt-tree v° i))))

    -- (a node's copy: its block at least one)
    pos : ∀ i → 1 ≤ occ i (cs v°) → 1 ≤ θ° i
    pos i o = proj₂ (proj₂ (proj₂ (occ-all (cs v°) (subst (All _) (sym CS) (vv-tlive tv)) i o)))

    -- ★ every node copied (the lent map's, the copy's): an answer's id placed live, a node of the view
    occ-pos : ∀ (w : MV (μt (Kone ⊕f G))) (φ : Id → ℕ) → (∀ i → 1 ≤ cnt w i → 1 ≤ cnt v° i) → (∀ i → occ i (cs v°) ≡ 0 → φ i ≡ θ° i)
            → ∀ i → 1 ≤ cnt w i → 1 ≤ φ i → 1 ≤ occ i (cs v°)
    occ-pos w φ SUB φoff i hi q = by (occ i (cs v°)) refl
      where
        by : ∀ m → occ i (cs v°) ≡ m → 1 ≤ occ i (cs v°)
        by zero    o = ⊥-elim (one≰0 (subst (1 ≤_) o (subst (λ l → 1 ≤ occ i l) (sym CS)
                         (in-occ (tids v°)
                           (Once.LinCore.VCode.Arm.Recursion.KidCells.KC.cnt-tids fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG tv i
                             (SUB i hi) (subst (1 ≤_) (φoff i o) q))))))
        by (suc m) o = subst (1 ≤_) (sym o) (s≤s z≤n)

  -- ★ the answer's placement φ, from the copies' order's facts (`ord` the copied ids, the view's nodes'): the copies at
  -- the copies' blocks, every other id where the caller has it
  module Place {G : LF} (fG : Flat G) (θ θ° φ : Id → ℕ) (v° w : MV (μt (Kone ⊕f G))) (nx k : ℕ) (ord : List Id) {hp al ws}
               (tv : VV (θ° , hp , al) v° ws)
               (U1v : ∀ i → cnt v° i ≤ 1) (ordC : ∀ i → occ i ord ≤ occ i (TCs.cs fG v°))
               (φoff : ∀ i → occ i ord ≡ 0 → φ i ≡ θ° i)
               (φin : ∀ i → 1 ≤ occ i ord → φ i ∈ rng nx k)
               (φinj : ∀ i i′ → 1 ≤ occ i ord → 1 ≤ occ i′ ord → φ i ≡ φ i′ → i ≡ i′) where
    open TCs fG using (cs)
    open Tv fG θ° v° tv using (occ-le; pos)

    U1° : ∀ i → occ i (cs v°) ≤ 1
    U1° i = Data.Nat.Properties.≤-trans (occ-le i) (U1v i)

    pos′ : ∀ i → 1 ≤ occ i ord → 1 ≤ θ° i
    pos′ i o = pos i (Data.Nat.Properties.≤-trans o (ordC i))

    φ0 : ∀ i → θ° i ≡ 0 → φ i ≡ 0
    φ0 i z = by (occ i ord) refl
      where
        by : ∀ m → occ i ord ≡ m → φ i ≡ 0
        by zero    o = trans (φoff i o) z
        by (suc m) o = ⊥-elim (one≰0 (subst (1 ≤_) z (pos′ i (subst (1 ≤_) (sym o) (s≤s z≤n)))))

    φ1 : ∀ i → 1 ≤ φ i → 1 ≤ θ° i
    φ1 i q = by (occ i ord) refl
      where
        by : ∀ m → occ i ord ≡ m → 1 ≤ θ° i
        by zero    o = subst (1 ≤_) (φoff i o) q
        by (suc m) o = pos′ i (subst (1 ≤_) (sym o) (s≤s z≤n))

    -- ★ an answer's id placed live a copied one: the answer's ids apart, on the copies' blocks
    module Copied (copied : ∀ i → 1 ≤ cnt w i → 1 ≤ φ i → 1 ≤ occ i ord) where
      injW : ∀ i i′ → 1 ≤ cnt w i → 1 ≤ cnt w i′ → 1 ≤ φ i → φ i ≡ φ i′ → i ≡ i′
      injW i i′ hi hj q e′ = φinj i i′ (copied i hi q) (copied i′ hj (subst (1 ≤_) e′ q)) e′

      plc : ∀ i → 1 ≤ cnt w i → 1 ≤ φ i → OldOrNew θ mone nx (φ i)
      plc i hi q = inj₂ (proj₁ (rng-in nx k (φin i (copied i hi q))))

  -- ★ the end's placement: the copies' at the answer's ids, the caller's elsewhere
  pick : ℕ → ℕ → ℕ → ℕ
  pick zero    a b = a
  pick (suc _) a b = b

  pick-at : ∀ m a b → 1 ≤ m → pick m a b ≡ b
  pick-at (suc m) a b _ = refl

  -- ★★ the call's result, its answer `w`: the end of a walk to `w`
  listEnd : ∀ {G} {frm₀ bl₀ cK st₀ e₀ m₀ g as c} {θ φ : Id → ℕ} {n} {a w : MV (μt (Kone ⊕f G))} {wC k : ℕ} {xw : W}
            (R : Res frm₀ bl₀ cK st₀ e₀ m₀ g as c xw wC k (λ h → VV (φ , h , bumpN wC k (Mem.alloc m₀)) a (xw ∷ [])))
          → a ≡ w
          → (∀ i i′ → 1 ≤ cnt w i → 1 ≤ cnt w i′ → 1 ≤ φ i → φ i ≡ φ i′ → i ≡ i′)
          → (∀ i → 1 ≤ cnt w i → 1 ≤ φ i → OldOrNew θ mone (nxt m₀) (φ i))
          → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
              ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
              × ListEnd m₀ m′ θ mone n w wR
              × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
  listEnd {m₀ = m₀} {θ = θ} {φ} {a = a} {w} {wC} {k} {xw} R ANS injW plc =
    Res.N R , Res.m′ R , xw , Res.run R ,
    record { θ′ = θ′ ; al₁ = Mem.alloc (Res.m′ R) ; L = rng nx k
           ; vv = subst (λ al → VV (θ′ , LocState.heapMem (Mem.loc (Res.m′ R)) , al) w (xw ∷ [])) (sym (Res.al R))
                    (vv-ext (λ i o → sym (at i o)) (subst (λ u → VV (φ , LocState.heapMem (Mem.loc (Res.m′ R)) , bumpN wC k al₀) u (xw ∷ [])) ANS (Res.got R)))
           ; keepθ = λ i z → cong (λ m → pick m (θ i) (φ i)) z
           ; injW = λ i i′ hi hj q e′ → injW i i′ hi hj (subst (1 ≤_) (at i hi) q) (trans (sym (at i hi)) (trans e′ (at i′ hj)))
           ; plc = λ i hi q → subst (OldOrNew θ mone (nxt m₀)) (sym (at i hi)) (plc i hi (subst (1 ≤_) (at i hi) q))
           ; gr = grow-bump wC k al₀ (Mem.alloc (Res.m′ R)) (Res.al R)
           ; fm = record { h-miss = λ hl d → Res.off R hl (Data.List.Relation.Unary.All.Properties.All¬⇒¬Any d)
                         ; a-size = λ y → refl ; a-next = refl ; a-free = λ y _ → refl }
           ; wrt = Data.List.Relation.Unary.All.tabulate (λ m → inj₂ (proj₁ (rng-in nx k m)))
           ; hlt = Res.hlt R ; log = Res.log R
           ; slots = trans (cong AllocState.frame-slots (Res.al R)) (bumpN-slots wC k al₀)
           ; saved = trans (cong savedOf (Res.al R)) (cong₂ _,_ (bumpN-saved wC k al₀) (bumpN-marks wC k al₀))
           ; kfree′ = λ y _ → trans (cong (λ al → AllocState.freed al y) (Res.al R)) (freed-bumpN wC k al₀ y) }
    , Res.tr R
    where
      al₀ = Mem.alloc m₀
      nx = AllocState.next-heap-ref al₀
      θ′ : Id → ℕ
      θ′ i = pick (cnt w i) (θ i) (φ i)
      at : ∀ i → 1 ≤ cnt w i → θ′ i ≡ φ i
      at i o = pick-at (cnt w i) (θ i) (φ i) o
