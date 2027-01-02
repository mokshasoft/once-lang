-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.AnsPlace — plan 0.159, the other tree walks, prune B P4: ★ A WRITTEN TREE'S
-- ANSWER PLACED AT THE WALKED TREE'S BLOCKS. A walk that writes the walked tree's nodes in place answers `w`, of the
-- shape (`MapRen.MR.Ag`) of `u`: the answer at the walked names, its nodes some of the walked tree's (`sub`), each at its
-- own block (`UQ`). Its own names placed (`Walk.Assign.assign`): its nodes at the blocks of `u`'s in order, its nils at 0.
-- Then the placement is the walked one off `w`'s names (`keep`), one-to-one on them (`injW`), each placed node at a
-- walked node's block (`plc`). The owned tree map's (`FnRunMap`: `u` the walked tree reordered) and the prune's
-- (`FnPrune`: `u` its kept nodes).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
open import Data.List using (List; []; _∷_; length; map)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
import Data.List.Membership.Propositional.Properties
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Arm.TreeWrite.AnsPlace (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (Id; MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; er)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.Walk.Assign fmt ans bw using (assign; sel; sel-yes; sel-no; occ; assign-map; assign-off; assign-in; assign-inj)
import Once.LinCore.VCode.Arm.TreeWrite.MapRen
import Once.LinCore.VCode.Arm.Recursion.Cells

private
  one≰0 : 1 ≤ 0 → Data.Empty.⊥
  one≰0 ()

  -- a count of one: the nils' ids off the nodes'
  le1-off : ∀ a b → a + b ≤ 1 → 1 ≤ b → a ≡ 0
  le1-off zero    b _ _ = refl
  le1-off (suc a) b (s≤s le) o = Data.Empty.⊥-elim (one≰0 (Data.Nat.Properties.≤-trans o (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m b a) le)))

module AP {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} (fG : Flat G)
          (θ : Id → ℕ) (v u w : MV (μt (Kone ⊕f G)))
          (AGu : Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR.Ag fmt ans bw {FS} U ncty wordOf ldConst fr P fG u (er w))
          (sub : ∀ {k} → k ∈ Once.LinCore.VCode.Arm.Recursion.Cells.TC.tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG u
                       → k ∈ Once.LinCore.VCode.Arm.Recursion.Cells.TC.tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG v)
          (UQ : Unique (map θ (Once.LinCore.VCode.Arm.Recursion.Cells.TC.tids fmt ans bw {FS} U ncty wordOf ldConst fr P fG u)))
          (U1 : ∀ i → cnt w i ≤ 1) where
  open Once.LinCore.VCode.Arm.Recursion.Cells.TC fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (tids)
  open Once.LinCore.VCode.Arm.TreeWrite.MapRen.MR fmt ans bw {FS} U ncty wordOf ldConst fr P fG using (nids; cnt-tree; ag-len)

  -- ★ the answer's placement: its nodes at the blocks of `u`'s nodes in order, its nils at 0
  Bv : List ℕ
  Bv = map θ (tids u)
  dθ : Id → ℕ
  dθ i = sel (1 Data.Nat.≤? occ i (nids w)) 0 (θ i)
  θ′ : Id → ℕ
  θ′ = assign (tids w) Bv dθ

  LEN : length (tids w) ≡ length Bv
  LEN = trans (ag-len u w AGu) (sym (Data.List.Properties.length-map θ (tids u)))
  ole : ∀ i → occ i (tids w) ≤ 1
  ole i = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n _ _) (subst (_≤ 1) (cnt-tree w i) (U1 i))
  MAP : map θ′ (tids w) ≡ Bv
  MAP = assign-map (tids w) Bv dθ ole LEN
  nz0 : ∀ i → 1 ≤ occ i (nids w) → θ′ i ≡ 0
  nz0 i o = trans (assign-off (tids w) Bv dθ i (le1-off (occ i (tids w)) (occ i (nids w)) (subst (_≤ 1) (cnt-tree w i) (U1 i)) o))
                  (sel-yes o (1 Data.Nat.≤? occ i (nids w)) 0 (θ i))

  occ-pos : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → 1 ≤ occ i (tids w)
  occ-pos i hh q = by (occ i (tids w)) refl
    where
      by : ∀ k → occ i (tids w) ≡ k → 1 ≤ occ i (tids w)
      by zero    o = Data.Empty.⊥-elim (one≰0 (subst (1 ≤_) (nz0 i (subst (1 ≤_) (trans (cnt-tree w i) (cong (_+ occ i (nids w)) o)) hh)) q))
      by (suc k) o = subst (1 ≤_) (sym o) (s≤s z≤n)

  -- ★ off the answer's names, the walked placement
  keep : ∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i
  keep i z = trans (assign-off (tids w) Bv dθ i (Data.Nat.Properties.m+n≡0⇒m≡0 _ (trans (sym (cnt-tree w i)) z)))
                   (sel-no (λ o → one≰0 (subst (1 ≤_) (Data.Nat.Properties.m+n≡0⇒n≡0 (occ i (tids w)) (trans (sym (cnt-tree w i)) z)) o))
                           (1 Data.Nat.≤? occ i (nids w)) 0 (θ i))

  -- ★ one-to-one on the answer's placed names
  injW : ∀ i j′ → 1 ≤ cnt w i → 1 ≤ cnt w j′ → 1 ≤ θ′ i → θ′ i ≡ θ′ j′ → i ≡ j′
  injW i j′ hi hj q e′ = assign-inj (tids w) Bv dθ LEN UQ i j′ (occ-pos i hi q) (occ-pos j′ hj (subst (1 ≤_) e′ q)) e′

  -- ★ each placed node at a walked node's block
  plc : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → Σ Id λ k → (k ∈ tids v) × (θ′ i ≡ θ k)
  plc i hh q = let (k , mk , ek) = Data.List.Membership.Propositional.Properties.∈-map⁻ θ (assign-in (tids w) Bv dθ i LEN (occ-pos i hh q))
               in k , sub mk , ek
