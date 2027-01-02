-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PushFacts — plan 0.159, the other tree walks, map B32: the children a node's
-- block pushes (`Pushes.PZ.pushK`: the nodes, the last on top), read against the children: their cells a permutation
-- (`css-pushK`), their sizes the sum (`szs-pushK`), a property of each kept (`pushK-all`), each a node (`pushK-nd`), and
-- back (`pushK-back`). Over any flat layer; the owned and the lent loops' both.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; false)
open import Data.List using (List; []; _∷_; _++_)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Binary.Permutation.Propositional using (_↭_; ↭-refl; ↭-trans; ↭-reflexive)
import Data.List.Relation.Binary.Permutation.Propositional.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)

module Once.LinCore.VCode.Arm.TreeWrite.PushFacts (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minl; minr; mone)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat)
open import Once.LinCore.VCode.Arm.TreeWalk.SumSem fmt ans bw using (module SM)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Visited fmt ans bw using (module TCs)
import Once.LinCore.VCode.Arm.TreeWalk.Pushes

private
  module PP′ = Data.List.Relation.Binary.Permutation.Propositional.Properties using (++-comm; ++⁺ʳ)

  sw : ∀ {X : Set} (xs ys zs : List X) → xs ++ (ys ++ zs) ↭ ys ++ (xs ++ zs)
  sw xs ys zs = ↭-trans (↭-reflexive (sym (Data.List.Properties.++-assoc xs ys zs)))
                 (↭-trans (PP′.++⁺ʳ zs (PP′.++-comm xs ys)) (↭-reflexive (Data.List.Properties.++-assoc ys xs zs)))

module PF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) {G : LF} (fG : Flat G) where
  open SM fG using (sz; szs)
  open SlotsOf {G} using (T)
  open TCs fG using (cs; css)
  open Once.LinCore.VCode.Arm.TreeWalk.Pushes.PZ fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (isNil; pushK)

  Nd : MV T × ℕ → Set
  Nd vn = isNil (proj₁ vn) ≡ false

  css-pushK : ∀ ks′ pend → css (pushK ks′ pend) ↭ css ks′ ++ css pend
  css-pushK []                            pend = ↭-refl
  css-pushK ((mmu j (minl _) , k) ∷ ks′)  pend = css-pushK ks′ pend
  css-pushK ((mmu j (minr pv) , k) ∷ ks′) pend =
    ↭-trans (css-pushK ks′ ((mmu j (minr pv) , k) ∷ pend))
     (↭-trans (sw (css ks′) (cs (mmu j (minr pv))) (css pend)) (↭-reflexive (sym (Data.List.Properties.++-assoc (cs (mmu j (minr pv))) (css ks′) (css pend)))))

  szs-pushK : ∀ ks′ pend → szs (pushK ks′ pend) ≡ szs ks′ + szs pend
  szs-pushK []                            pend = refl
  szs-pushK ((mmu j (minl _) , k) ∷ ks′)  pend = szs-pushK ks′ pend
  szs-pushK ((mmu j (minr pv) , k) ∷ ks′) pend =
    trans (szs-pushK ks′ ((mmu j (minr pv) , k) ∷ pend))
          (trans (sym (Data.Nat.Properties.+-assoc (szs ks′) (sz (mmu j (minr pv))) (szs pend)))
                 (cong (_+ szs pend) (Data.Nat.Properties.+-comm (szs ks′) (sz (mmu j (minr pv))))))

  pushK-all : ∀ {Q : MV T × ℕ → Set} ks′ pend → All Q ks′ → All Q pend → All Q (pushK ks′ pend)
  pushK-all []                            pend []       qp = qp
  pushK-all ((mmu j (minl _) , k) ∷ ks′)  pend (q ∷ qk) qp = pushK-all ks′ pend qk qp
  pushK-all ((mmu j (minr pv) , k) ∷ ks′) pend (q ∷ qk) qp = pushK-all ks′ _ qk (q ∷ qp)

  pushK-nd : ∀ ks′ pend → All Nd pend → All Nd (pushK ks′ pend)
  pushK-nd []                            pend qp = qp
  pushK-nd ((mmu j (minl _) , k) ∷ ks′)  pend qp = pushK-nd ks′ pend qp
  pushK-nd ((mmu j (minr pv) , k) ∷ ks′) pend qp = pushK-nd ks′ _ (refl ∷ qp)

  -- a node among the children: pushed
  pushK-pend : ∀ ks′ pend {kv} → kv ∈ pend → kv ∈ pushK ks′ pend
  pushK-pend []                            pend m = m
  pushK-pend ((mmu j (minl _) , k) ∷ ks′)  pend m = pushK-pend ks′ pend m
  pushK-pend ((mmu j (minr pv) , k) ∷ ks′) pend m = pushK-pend ks′ _ (there m)

  pushK-mem : ∀ ks′ pend {kv} → kv ∈ ks′ → Nd kv → kv ∈ pushK ks′ pend
  pushK-mem ((mmu j (minl _) , k) ∷ ks′)  pend (here refl) ()
  pushK-mem ((mmu j (minr pv) , k) ∷ ks′) pend (here refl) nd = pushK-pend ks′ _ (here refl)
  pushK-mem ((mmu j (minl _) , k) ∷ ks′)  pend (there m)   nd = pushK-mem ks′ pend m nd
  pushK-mem ((mmu j (minr pv) , k) ∷ ks′) pend (there m)   nd = pushK-mem ks′ _ m nd

  -- (back: the answers of the pushed, nil's of the rest)
  pushK-back : ∀ {Q R : MV T × ℕ → Set} → (∀ j nv → R (mmu j (minl mone) , nv) → Q (mmu j (minl mone) , nv)) → ∀ ks′ pend
             → All R ks′ → All Q (pushK ks′ pend) → All Q ks′ × All Q pend
  pushK-back qn []                                pend []       a = [] , a
  pushK-back qn ((mmu j (minl mone) , k) ∷ ks′)   pend (r ∷ rs) a = let (b , c) = pushK-back qn ks′ pend rs a in (qn j k r ∷ b) , c
  pushK-back qn ((mmu j (minr pv) , k) ∷ ks′)     pend (r ∷ rs) a =
    let (b , c) = pushK-back qn ks′ ((mmu j (minr pv) , k) ∷ pend) rs a
    in (Data.List.Relation.Unary.All.head c ∷ b) , Data.List.Relation.Unary.All.tail c
