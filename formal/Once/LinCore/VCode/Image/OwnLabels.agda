-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.OwnLabels — ★ WHAT A FUNCTION'S CODE NAMES IS A LABEL OF ITS OWN (`seg-lab`):
-- a label it defines (its owner's, `SymbolsAny.OwnL`), or one it jumps to, which it defines. (Was the first
-- section of `VCode.Image.StackSegments`; the free-leaf proof needs it without the stack's.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Data.Nat using (ℕ)

module Once.LinCore.VCode.Image.OwnLabels (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Nat using (zero; suc)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _,_)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Footprint using (FpView; fpView; fv-ctrl; fv-alloc; fv-free; fv-chain; fv-room; fv-other)
open import Once.LinCore.VCode.Compile.Emit fmt using (labOf)
open import Once.LinCore.LabelsC fmt ans bw using (module LabsC)
open import Once.LinCore.Machine.JumpOf using (jump-of)
open import Once.LinCore.Jumps fmt ans bw using (Jmps; jmp)
open import Once.LinCore.Image.LabelNames {FS} using (names; names-at)
import Once.LinCore.VCode.Image.SymbolsAny

open FlatMachine {FS} using (fetch; label-of?)
open LabsC {FS} using (Labs; lab)
open Once.LinCore.VCode.Image.SymbolsAny fmt ans bw {FS} using (OwnL; module OwnL)

private
  just≢nothing : ∀ {A : Set} {a : A} → just a ≡ nothing → ⊥
  just≢nothing ()

names-lj : ∀ x {l} → names x ≡ just l → label-of? x ≡ just l ⊎ jump-of x ≡ just l
names-lj x n = go x (fpView x) n
  where
    go : ∀ y {l} → FpView y → names y ≡ just l → label-of? y ≡ just l ⊎ jump-of y ≡ just l
    go .(instr-ctrl (c-label _)) (fv-ctrl (c-label _)) n′ = inj₁ n′
    go .(instr-ctrl (c-jmp _)) (fv-ctrl (c-jmp _)) n′ = inj₂ n′
    go .(instr-ctrl (c-branch-tag-zero _)) (fv-ctrl (c-branch-tag-zero _)) n′ = inj₂ n′
    go .(instr-ctrl (c-branch-reg _ _ _)) (fv-ctrl (c-branch-reg _ _ _)) n′ = inj₂ n′
    go .(instr-ctrl (c-entry _ _)) (fv-ctrl (c-entry _ _)) ()
    go .(instr-ctrl (c-ret _)) (fv-ctrl (c-ret _)) ()
    go .(instr-ctrl (c-call-fn _)) (fv-ctrl (c-call-fn _)) ()
    go .(instr-ctrl (c-start _ _)) (fv-ctrl (c-start _ _)) ()
    go .(instr-ctrl c-leave) (fv-ctrl c-leave) ()
    go .(instr-ctrl (c-push _)) (fv-ctrl (c-push _)) ()
    go .(instr-ctrl (c-keep _)) (fv-ctrl (c-keep _)) ()
    go .(instr-ctrl (c-push-at _ _)) (fv-ctrl (c-push-at _ _)) ()
    go .(instr-ctrl (c-pop _)) (fv-ctrl (c-pop _)) ()
    go .(instr-ctrl (c-call-top _)) (fv-ctrl (c-call-top _)) ()
    go .(instr-room _) (fv-room _) ()
    go .(instr-alloc-heap _ _) (fv-alloc _ _) ()
    go .(instr-free-heap _) (fv-free _) ()
    go .(instr-free-chain _ _ _) (fv-chain _ _ _) ()
    go y (fv-other ct _ _) n′ = ⊥-elim (just≢nothing (trans (sym n′) (cong names-at ct)))

-- a label defined at a place is among the code's labels; a label jumped to there, among its jumps
lab-at : ∀ xs q {x l} → fetch xs q ≡ just x → label-of? x ≡ just l → l ∈ Labs xs
lab-at []       q       () e
lab-at (y ∷ ys) zero    {l = l} refl e = subst (λ m → l ∈ lab m (Labs ys)) (sym e) (here refl)
lab-at (y ∷ ys) (suc q) {l = l} f e = go (label-of? y)
  where
    go : ∀ mo → l ∈ lab mo (Labs ys)
    go (just _) = there (lab-at ys q f e)
    go nothing  = lab-at ys q f e

jmp-at : ∀ xs q {x l} → fetch xs q ≡ just x → jump-of x ≡ just l → l ∈ Jmps xs
jmp-at []       q       () e
jmp-at (y ∷ ys) zero    {l = l} refl e = subst (λ m → l ∈ jmp m (Jmps ys)) (sym e) (here refl)
jmp-at (y ∷ ys) (suc q) {l = l} f e = go (jump-of y)
  where
    go : ∀ mo → l ∈ jmp mo (Jmps ys)
    go (just _) = there (jmp-at ys q f e)
    go nothing  = jmp-at ys q f e

-- a label of a code whose labels are an owner's is the owner's
own-in : ∀ {o} xs → All (OwnL o) xs → ∀ {l} → l ∈ Labs xs → Σ ℕ λ t → l ≡ labOf o t
own-in {o} []       []      ()
own-in {o} (x ∷ xs) (h ∷ a) {l} m = go (label-of? x) refl m
  where
    go : ∀ mo → label-of? x ≡ mo → l ∈ lab mo (Labs xs) → Σ ℕ λ t → l ≡ labOf o t
    go nothing   e m′          = own-in xs a m′
    go (just l′) e (here refl) = OwnL.own-f h l e
    go (just l′) e (there m′)  = own-in xs a m′

-- ★ a function's code: whatever it names is its owner's label
seg-lab : ∀ {o} xs → All (OwnL o) xs → All (λ L → L ∈ Labs xs) (Jmps xs)
        → ∀ q {x} l → fetch xs q ≡ just x → names x ≡ just l → Σ ℕ λ t → l ≡ labOf o t
seg-lab xs ow cl q {x} l e n = own-in xs ow (pick (names-lj x n))
  where
    pick : label-of? x ≡ just l ⊎ jump-of x ≡ just l → l ∈ Labs xs
    pick (inj₁ a) = lab-at xs q e a
    pick (inj₂ b) = Data.List.Relation.Unary.All.lookup cl (jmp-at xs q e b)
