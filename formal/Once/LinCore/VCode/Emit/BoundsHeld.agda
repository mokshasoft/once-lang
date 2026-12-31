-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.BoundsHeld — plan 0.159 C12.4 (2026-12-17): ★ A PROGRAM THAT PASSES THE CHECK KEEPS THE BOUNDS.
--
-- `Compile.Bounds.heldT` true of an image: each function's code, from its entry to the next, writes below its bound and
-- calls only within it (`RegsKept.Bounded.Bl`). What the simulation asks of a function (`Emit.StepImageFacts`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.LinCore.VCode.Emit.BoundsHeld {FS : FrameSemantics} where

open import Data.Nat using (ℕ; zero; suc; _≤_; _<_; _≤ᵇ_; _<ᵇ_)
import Data.Nat.Properties as NP
import Once.LinCore.VCode.Compile.Bounds
open import Data.Bool using (Bool; true; false; T; _∧_; _∨_)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; ∃)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (Below; RBelow; module Bounded)
open FlatMachine {FS} using (entry-of?; fetch)

-- no entry of a function (a body's code has none: `ImageFacts.Entries.bodyNE`)
NE : AbstractInstr → Set
NE i = entry-of? i ≡ nothing

private
  ∧-both : ∀ a {b} → (a ∧ b) ≡ true → (a ≡ true) × (b ≡ true)
  ∧-both true e = refl , e

  le : ∀ m n → (m ≤ᵇ n) ≡ true → m ≤ n
  le m n e = NP.≤ᵇ⇒≤ m n (subst T (sym e) tt)

-- `cs`: the registers a SigOp's call may change, at least those the machine's clears
module Sound (H : CanonicalName → ℕ) (k cs : ℕ) (sclob : FrameSemantics.fs-sclob FS ≤ cs) where
  open Once.LinCore.VCode.Compile.Bounds.Held H k using (boundE; regᵇ; instrᵇ; enter; heldT)
  open Bounded H k using (CallsIn; Bl)

  rbelow-ok : ∀ h r → regᵇ h r ≡ true → RBelow h r
  rbelow-ok h Input1 e = tt
  rbelow-ok h Output e = tt
  rbelow-ok h (Gp i) e = NP.<ᵇ⇒< i h (subst T (sym e) tt)

  instr-ok : ∀ h i → instrᵇ cs h i ≡ true → Below h i × CallsIn h i
  instr-ok h (instr-load _ r)                   e = rbelow-ok h r e , tt
  instr-ok h (instr-store _ _)                  e = tt , tt
  instr-ok h instr-call-closure                 e = tt , le k h e
  instr-ok h (instr-sigop _)                    e = NP.≤-trans sclob (le cs h e) , tt
  instr-ok h instr-save-closure-reg             e = tt , tt
  instr-ok h (instr-alloc-heap r _)             e = rbelow-ok h r e , tt
  instr-ok h (instr-reg-op (r-bit d))           e = rbelow-ok h d e , tt
  instr-ok h (instr-reg-op (r-sigop _ _ d))     e = rbelow-ok h d e , tt
  instr-ok h (instr-reg-op out-nz)              e = tt , tt
  instr-ok h (instr-reg-op out-z)               e = tt , tt
  instr-ok h (instr-reg-op (r-dead _))          e = tt , tt
  instr-ok h (instr-ctrl (c-label _))           e = tt , tt
  instr-ok h (instr-ctrl (c-jmp _))             e = tt , tt
  instr-ok h (instr-ctrl (c-branch-tag-zero _)) e = tt , tt
  instr-ok h (instr-ctrl (c-branch-reg _ _ _))  e = tt , tt
  instr-ok h (instr-ctrl (c-entry _ _))         e = tt , tt
  instr-ok h (instr-ctrl (c-ret _))             e = tt , tt
  instr-ok h (instr-ctrl (c-call-fn g))         e = tt , le (H g) h e
  instr-ok h (instr-ctrl (c-start _ _))         e = tt , tt
  instr-ok h (instr-ctrl c-leave)               e = tt , tt
  instr-ok h (instr-ctrl (c-push _))            e = tt , tt
  instr-ok h (instr-ctrl (c-pop d))             e = rbelow-ok h d e , tt
  instr-ok h (instr-ctrl (c-push-at _ _))       e = tt , tt
  instr-ok h (instr-ctrl (c-keep _))            e = tt , tt
  instr-ok h (instr-ctrl (c-call-top g))        e = tt , le (H g) h e
  instr-ok h (instr-free-heap _)                e = tt , tt
  instr-ok h (instr-room _)                     e = tt , tt
  instr-ok h (instr-free-chain _ _ _)               e = tt , tt
  instr-ok h (instr-list (l-take d _))          e = rbelow-ok h d e , tt
  instr-ok h (instr-list (l-give _ _))          e = tt , tt
  instr-ok h (instr-list (l-bump d _))          e = rbelow-ok h d e , tt
  instr-ok h (instr-list (l-bumpt d _))         e = rbelow-ok h d e , tt
  instr-ok h (instr-list l-fits)                e = tt , tt
  instr-ok h (instr-list (l-room _))            e = tt , tt
  instr-ok h (instr-list (l-link _ _))          e = tt , tt
  instr-ok h (instr-list (l-next _ _))          e = tt , tt

  -- a bound of `k` or more says nothing
  bl-ok : ∀ h i → ((k ≤ᵇ h) ∨ instrᵇ cs h i) ≡ true → Bl h i
  bl-ok h i e lt = instr-ok h i (go (k ≤ᵇ h) refl e)
    where
      go : ∀ b → (k ≤ᵇ h) ≡ b → (b ∨ instrᵇ cs h i) ≡ true → instrᵇ cs h i ≡ true
      go true  d _  = ⊥-elim (NP.<⇒≱ lt (le k h d))
      go false d e′ = e′

  enter-ne : ∀ h i → NE i → enter h i ≡ h
  enter-ne h (instr-load _ _)                   e = refl
  enter-ne h (instr-store _ _)                  e = refl
  enter-ne h instr-call-closure                 e = refl
  enter-ne h (instr-sigop _)                    e = refl
  enter-ne h instr-save-closure-reg             e = refl
  enter-ne h (instr-alloc-heap _ _)             e = refl
  enter-ne h (instr-reg-op _)                   e = refl
  enter-ne h (instr-ctrl (c-label _))           e = refl
  enter-ne h (instr-ctrl (c-jmp _))             e = refl
  enter-ne h (instr-ctrl (c-branch-tag-zero _)) e = refl
  enter-ne h (instr-ctrl (c-branch-reg _ _ _))  e = refl
  enter-ne h (instr-ctrl (c-entry _ _))         ()
  enter-ne h (instr-ctrl (c-ret _))             e = refl
  enter-ne h (instr-ctrl (c-call-fn _))         e = refl
  enter-ne h (instr-ctrl (c-start _ _))         e = refl
  enter-ne h (instr-ctrl c-leave)               e = refl
  enter-ne h (instr-ctrl (c-push _))            e = refl
  enter-ne h (instr-ctrl (c-pop _))             e = refl
  enter-ne h (instr-ctrl (c-push-at _ _))       e = refl
  enter-ne h (instr-ctrl (c-keep _))            e = refl
  enter-ne h (instr-ctrl (c-call-top _))        e = refl
  enter-ne h (instr-free-heap _)                e = refl
  enter-ne h (instr-room _)                     e = refl
  enter-ne h (instr-free-chain _ _ _)               e = refl
  enter-ne h (instr-list _)                     e = refl

  -- ★ code with no entry, walked at `h`: all of it within `h`
  held-run : ∀ h t t′ → All NE t → heldT cs h (t ++ t′) ≡ true → All (Bl h) t
  held-run h []      t′ []       e = []
  held-run h (i ∷ t) t′ (n ∷ ns) e =
    bl-ok h i (proj₁ s) ∷ held-run h t t′ ns (proj₂ s)
    where
      s : (((k ≤ᵇ h) ∨ instrᵇ cs h i) ≡ true) × (heldT cs h (t ++ t′) ≡ true)
      s = ∧-both ((k ≤ᵇ h) ∨ instrᵇ cs h i)
            (subst (λ z → (((k ≤ᵇ z) ∨ instrᵇ cs z i) ∧ heldT cs z (t ++ t′)) ≡ true) (enter-ne h i n) e)

  -- ★ past any code, at some bound
  held-past : ∀ h t t′ → heldT cs h (t ++ t′) ≡ true → ∃ λ h′ → heldT cs h′ t′ ≡ true
  held-past h []      t′ e = h , e
  held-past h (i ∷ t) t′ e = held-past (enter h i) t t′ (proj₂ (∧-both ((k ≤ᵇ enter h i) ∨ instrᵇ cs (enter h i) i) e))
