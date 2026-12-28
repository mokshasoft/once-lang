-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneWaits — plan 0.159, the other tree walks, prune B E3: ★ THE OWNED PRUNE'S
-- WAITING CHILDREN (`Lowering.TreeWrite.Prune.D`'s `apart u (childK u) (pushAddr x)`): the hole waits
-- (`HoleWaits.HW.Wait`) at the node's own cell, each child's word into the test's name `u` by the map's child code
-- (`ChildK.CK.ckI`: its field loaded where it has not moved, its source's load name where it has), the heap kept. A
-- child that is a node waits in its field of the node, whose word the walk's answer for it replaces (`waits-run`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≡ᵇ_; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Arm.TreeWrite.PruneWaits (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (Id; MV)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Pushes
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.TreeWrite.Waits
import Once.LinCore.VCode.Arm.TreeWrite.ChildK
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue

module PW {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P using (Stk; Same; module Same)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (T; treeW)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-step; tr-0)
  open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (Heap; hpOf)
  open Lowering U ncty using (cellOff; module TreeNames; module TreeWrite)

  -- `x` the node (its fields the holes), `u` the test's name, the node's layout `wC p qs fs`, `K` after the last child
  module Waits (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (x u wC p : ℕ) (qs : List ℕ) (fs : List SV) (K : VCode ℕ) where
    open TreeNames x using (t; flds)
    open TreeWrite x wC p qs fs using (src)
    open Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs using (ckI; ck-ld; ck-mv)

    -- a child's load: the map's child code into `u`
    ldP : ℕ → VCode ℕ → VCode ℕ
    ldP q k = ckI u q ⨾ k

    module H = Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW.Wait fmt ans bw {FS} U ncty wordOf ldConst fr P {G} frm bl st x x u t wC K ldP
    module AW = Once.LinCore.VCode.Arm.TreeWrite.Waits.AW.Wait fmt ans bw {FS} U ncty wordOf ldConst fr P {G} frm bl st x u wC K ckI

    -- ★ a child's word: at its field (not moved), or in its source's load name (moved)
    KidP : Env → Heap → Id → (Id → ℕ) → ℕ → MV T × ℕ → Set
    KidP e hp ci θ q (v , nv) = (((src q ≡ᵇ q) ≡ true) × (hp (cellLoc ci (cellOff wC q)) ≡ just (treeW θ v)))
                              ⊎ (((src q ≡ᵇ q) ≡ false) × (¬ flds + src q ≡ u) × (e (flds + src q) ≡ just (treeW θ v)))

    data KPs (e : Env) (hp : Heap) (ci : Id) (θ : Id → ℕ) : List ℕ → List (MV T × ℕ) → Set where
      kp[] : KPs e hp ci θ [] []
      kp∷  : ∀ {q qs′ k ks} → KidP e hp ci θ q k → KPs e hp ci θ qs′ ks → KPs e hp ci θ (q ∷ qs′) (k ∷ ks)

    -- (kept where the heap is and the load names)
    kp-pres : ∀ {e e′ hp hp′ ci θ qs′ ks} → (∀ q → ¬ flds + src q ≡ u → e′ (flds + src q) ≡ e (flds + src q)) → (∀ l → hp′ l ≡ hp l)
            → KPs e hp ci θ qs′ ks → KPs e′ hp′ ci θ qs′ ks
    kp-pres ee hh kp[] = kp[]
    kp-pres ee hh (kp∷ (inj₁ (b , h)) K′) = kp∷ (inj₁ (b , trans (hh _) h)) (kp-pres ee hh K′)
    kp-pres ee hh (kp∷ (inj₂ (b , nu , h)) K′) = kp∷ (inj₂ (b , nu , trans (ee _ nu) h)) (kp-pres ee hh K′)

    -- (a load name above the walk's names)
    fl≢t : ∀ s → ¬ flds + s ≡ t
    fl≢t s eq = Data.Nat.Properties.<-irrefl (sym eq)
                  (Data.Nat.Properties.<-≤-trans (s≤s (s≤s (s≤s (s≤s (Data.Nat.Properties.m≤n+m x 2))))) (Data.Nat.Properties.m≤m+n (6 + x) s))

    -- ★★ THE PRUNE'S WAITS' RUN, at the node's cell `ci`
    module Run (ci : Id) (θ : Id → ℕ) (a₀ : AllocState {FS}) (M : ℕ → Bool) (xu : ¬ x ≡ u) where
      Ok : List ℕ → List (MV T × ℕ) → Env → Mem → Set
      Ok qs′ ks e m₀ = (e x ≡ just (cellPtr ci)) × KPs e (hpOf m₀) ci θ qs′ ks

      hw : ℕ → MV T → Heap → Heap
      hw _ _ h = h

      open H.Run θ ci a₀ M hw (λ q v e l → e l) Ok using (LdOut; hwQ)

      -- (the waits leave the heap as it was)
      hwQ-id : ∀ qs′ ks (h : Heap) l → hwQ qs′ ks h l ≡ h l
      hwQ-id []        ks             h l = refl
      hwQ-id (q ∷ qs′) []             h l = refl
      hwQ-id (q ∷ qs′) ((v , n) ∷ ks) h l = hwQ-id qs′ ks h l

      ldR : ∀ q qs′ v nv ks (k : VCode ℕ) (e : Env) m₀ {L} → Ok (q ∷ qs′) ((v , nv) ∷ ks) e m₀ → Stk a₀ M L m₀ → LdOut q qs′ v ks k e m₀ L
      ldR q qs′ v nv ks k e m₀ {L} (ex , kp∷ kq K′) S = record
        { N = 1 ; e′ = set e u (treeW θ v) ; m′ = proj₁ KS ; run = trans (cong (λ σ → σ) (proj₁ (proj₂ KS))) refl
        ; eu = set-hit e u (treeW θ v) ; keepE = λ y ne → set-miss e u (treeW θ v) y ne
        ; heap = λ l → Same.s-heap (proj₁ (proj₂ (proj₂ KS))) l
        ; stk = proj₁ (proj₂ (proj₂ (proj₂ KS))) ; log = Same.s-log (proj₁ (proj₂ (proj₂ KS)))
        ; tr = tr-step (proj₂ (proj₂ (proj₂ (proj₂ KS)))) tr-0
        ; ok = trans (set-miss e u (treeW θ v) x xu) ex
             , kp-pres (λ q′ nu → set-miss e u (treeW θ v) (flds + src q′) nu) (Same.s-heap (proj₁ (proj₂ (proj₂ KS)))) K′ }
        where
          ko : AW.KidOK u e (hpOf m₀) ci θ q (v , nv)
          ko = by kq
            where
              by : KidP e (hpOf m₀) ci θ q (v , nv) → AW.KidOK u e (hpOf m₀) ci θ q (v , nv)
              by (inj₁ (b , h)) = inj₁ (ck-ld u q b , h)
              by (inj₂ (b , nu , h)) = inj₂ (flds + src q , ck-mv u q b , nu , h)
          KS = AW.kstep u ci θ q v nv k e m₀ ex ko S

      okP : ∀ qs′ ks (e e′ : Env) m₀ m′ → Ok qs′ ks e m₀ → (∀ y → ¬ y ≡ t → e′ y ≡ e y) → (∀ l → hpOf m′ l ≡ hpOf m₀ l) → Ok qs′ ks e′ m′
      okP qs′ ks e e′ m₀ m′ (ex , K′) ke hh = trans (ke x xt) ex , kp-pres (λ q _ → ke (flds + src q) (fl≢t (src q))) hh K′
        where
          xt : ¬ x ≡ t
          xt q = Data.Nat.Properties.<-irrefl q (Data.Nat.Properties.≤-trans (s≤s (Data.Nat.Properties.m≤n+m x 2)) (Data.Nat.Properties.≤-refl {3 + x}))

      okNil : ∀ {q qs′ e m₀} → Ok (q ∷ qs′) [] e m₀ → ⊥
      okNil (_ , ())
