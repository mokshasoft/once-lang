-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.BoundsChosen — plan 0.159 P1: ★ THE REGISTER BOUNDS THE COMPILER EMITS AT, HELD (`chosen`).
-- `Compile.High.progH` emits at the bounds it found where their check holds, and at `k` everywhere otherwise; there the
-- check holds of any code (`held-all`), so in both cases the image is a `progR` at bounds that pass it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Emit.BoundsChosen (fmt : TargetNum) where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Nat.Base using (ℕ; _+_; _≤ᵇ_; _⊓_)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun)
import Data.Nat.Properties
import Once.LinCore.VCode.Compile.Bounds
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.High
open import Once.LinCore.VCode.Compile.Alloc fmt using (argBase)

private
  to-≡ : ∀ {b} → T b → b ≡ true
  to-≡ {true} _ = refl

-- ★ at `k` everywhere the check holds of any code
module AllK (k : ℕ) where
  open Once.LinCore.VCode.Compile.Bounds.Held (λ _ → k) k using (boundE; heldT; instrᵇ; enter)

  bound-k : ∀ e → boundE e ≡ k
  bound-k (e-fn _)    = refl
  bound-k (e-thunk _) = refl

  enter-k : ∀ i → enter k i ≡ k
  enter-k (instr-load _ _)                   = refl
  enter-k (instr-store _ _)                  = refl
  enter-k instr-call-closure                 = refl
  enter-k (instr-sigop _)                    = refl
  enter-k instr-save-closure-reg             = refl
  enter-k (instr-alloc-heap _ _)             = refl
  enter-k (instr-reg-op _)                   = refl
  enter-k (instr-ctrl (c-label _))           = refl
  enter-k (instr-ctrl (c-jmp _))             = refl
  enter-k (instr-ctrl (c-branch-tag-zero _)) = refl
  enter-k (instr-ctrl (c-branch-reg _ _ _))  = refl
  enter-k (instr-ctrl (c-entry e _))         = bound-k e
  enter-k (instr-ctrl (c-ret _))             = refl
  enter-k (instr-ctrl (c-call-fn _))         = refl
  enter-k (instr-ctrl (c-start _ _))         = refl
  enter-k (instr-ctrl c-leave)               = refl
  enter-k (instr-ctrl (c-push _))            = refl
  enter-k (instr-ctrl (c-pop _))             = refl
  enter-k (instr-ctrl (c-push-at _ _))       = refl
  enter-k (instr-ctrl (c-keep _))            = refl
  enter-k (instr-ctrl (c-call-top _))        = refl
  enter-k (instr-free-heap _)                = refl
  enter-k (instr-room _)                     = refl
  enter-k (instr-free-chain _ _ _)               = refl
  enter-k (instr-list _)                     = refl

  held-k : ∀ cs h p → h ≡ k → heldT cs h p ≡ true
  held-k cs h []      e    = refl
  held-k cs h (i ∷ p) refl = cong₂ _∧_ (at (enter k i) (enter-k i)) (held-k cs (enter k i) p (enter-k i))
    where
      at : ∀ h′ → h′ ≡ k → ((k ≤ᵇ h′) ∨ instrᵇ cs h′ i) ≡ true
      at h′ refl = cong (_∨ instrᵇ cs k i) (to-≡ (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-refl {k})))

  fits-k : ∀ (fs : List (VFun ℕ)) → all (λ f → ((argBase + length (VFun.params f)) ⊓ k) ≤ᵇ boundE (VFun.name f)) fs ≡ true
  fits-k []       = refl
  fits-k (f ∷ fs) = cong₂ _∧_ (at (boundE (VFun.name f)) (bound-k (VFun.name f))) (fits-k fs)
    where
      at : ∀ b → b ≡ k → (((argBase + length (VFun.params f)) ⊓ k) ≤ᵇ b) ≡ true
      at b refl = to-≡ (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.m⊓n≤n (argBase + length (VFun.params f)) k))

module C (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.High.Search fmt ldConst k ro using (heldP; progH; found; look; module Emitted)

  private
    progR : (CanonicalName → ℕ) → VFun ℕ → List (VFun ℕ) → AbstractTrace
    progR H = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progR fmt ldConst k ro H free

  held-all : ∀ mainF fs p → heldP (λ _ → k) mainF fs p ≡ true
  held-all mainF fs p = cong₂ _∧_ (AllK.fits-k k fs) (AllK.held-k k (RegOps.sig-clob ro) _ p (AllK.bound-k k (VFun.name mainF)))

  -- ★★ the image is the program's at bounds that hold
  Chosen : VFun ℕ → List (VFun ℕ) → AbstractTrace → Set
  Chosen mainF fs im = Σ (CanonicalName → ℕ) λ H → im ≡ progR H mainF fs × heldP H mainF fs (progR H mainF fs) ≡ true

  chosen : ∀ mainF fs → Chosen mainF fs (progH free mainF fs)
  chosen mainF fs = go (look (found mainF fs))
    where
      at : ∀ H b → heldP H mainF fs (progR H mainF fs) ≡ b → Chosen mainF fs (Emitted.pick free mainF fs b (progR H mainF fs))
      at H true  h = H , refl , h
      at H false _ = (λ _ → k) , refl , held-all mainF fs (progR (λ _ → k) mainF fs)

      go : ∀ H → Chosen mainF fs (Emitted.emitAt free mainF fs H (progR H mainF fs))
      go H = at H (heldP H mainF fs (progR H mainF fs)) refl
