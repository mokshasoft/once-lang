-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.PushRegion — plan 0.159 arm 2 (tree-general) B, step 3c-C3: THE BUDGET IN A
-- PUSH REGION.
--
-- From the `l-room` of a push function entered from outside to the return that leaves it, the stack may run below the
-- limit `L` (D836): no room check of the main budget holds there. What keeps the words off the heap is the room the
-- `l-room`s asked, spent down by the pushes (`CCC.Codegen.PushZones`: `cred`). The invariant:
--
--   * frontier + slots (credit) ≤ frame base — the credit `cred pc` past a prologue, 0 in one;
--   * THE CHAIN, from the frame in force down: a pushed word's frame (its mark false) sits one slot below the frame it
--     saved; an in-region call's frame (mark true, its return in `z-in`) leaves frontier + slots (cred r) below the
--     frame it returns to; and the base, the frame in force when the region was entered (a call's, from outside), is
--     the main budget's saved rows (`Budget.SavedOK`).
--
-- The steps keep it (`pb-*`); the region is entered by `pb-enter` and left by its base's return (`Budget.bg-ret-from`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; suc; _+_; _*_; _∸_; _≤_; NonZero; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; +-assoc; +-comm; *-monoˡ-≤; +-monoʳ-≤; +-monoˡ-≤; m≤m+n; m+n≤o⇒m≤o∸n; m∸n+n≡m; ≤-refl; ≤-reflexive; m≤n+m)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.PushRegion
  (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  ⦃ slot-size-nz : NonZero slot-size ⦄
  (word-eq : frame-word FS ≡ slot-size)
  (Reg : Set)
  (roles : RegRoles Reg)
  (State : Set)
  (rreg : State → Reg → ℕ)
  (memory : State → (ℕ → Maybe ℕ))
  (xhalted : State → Bool)
  (heap-base : ℕ)
  where

open import Once.CCC.Machine.SMCore using (AbstractTrace; AllocState; module AllocState)
open AllocState using (current-frame; frame-slots; saved-frames; marks)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; by-call; under)
open FlatState using (falloc; fpc; fret)
open FrameSemantics FS using (Frame; frame-base)
open import Once.CCC.Codegen.PushZones {FS} using (PushCert; module PushCert; z-out; z-pro; z-in; inZ)
open import Once.CCC.Codegen.StackDepth using (Cert)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open Rooms (FrameSemantics.fs-rooms FS) using (tbl)
open import Once.CCC.Codegen.RoomChecksFacts (FrameSemantics.fs-rooms FS) using (module NoFall)
open NoFall {FS} using (FF)
import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
private
  module CFC = FC FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
    using (HeapView; slots; module HeapView)
open CFC using (HeapView; slots)
open CFC.HeapView using (hfront; hlim; hstarted)
open import Once.Adequacy.ArchCorrectness.FlatCore.Budget o FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
  using (fbase; SavedOK; saved-lower)

------------------------------------------------------------------------
-- THE CREDIT AT A PC: past a prologue its table's, in one none yet
------------------------------------------------------------------------
credAt : ∀ {prog : AbstractTrace} → PushCert prog → ℕ → ℕ
credAt C p = if inZ (PushCert.zone C p) then PushCert.cred C p else 0

cr-in : ∀ {prog : AbstractTrace} (C : PushCert prog) {p : ℕ} → PushCert.zone C p ≡ z-in → credAt C p ≡ PushCert.cred C p
cr-in C {p} e = cong (λ z → if inZ z then PushCert.cred C p else 0) e

cr-pro : ∀ {prog : AbstractTrace} (C : PushCert prog) {p : ℕ} → PushCert.zone C p ≡ z-pro → credAt C p ≡ 0
cr-pro C {p} e = cong (λ z → if inZ z then PushCert.cred C p else 0) e

-- in the region: past a prologue, or in one (a callee's, entered by a top call)
data InR {prog : AbstractTrace} (C : PushCert prog) (p : ℕ) : Set where
  ir-in  : PushCert.zone C p ≡ z-in  → InR C p
  ir-pro : PushCert.zone C p ≡ z-pro → InR C p

------------------------------------------------------------------------
-- THE CHAIN, from the frame in force (its base `b`, the marks from its own) down
------------------------------------------------------------------------
data Chain (hv : HeapView) {prog : AbstractTrace} (C : PushCert prog) : ℕ → List Bool → List ℕ → List (Frame × ℕ) → Set where
  -- the frame in force when the region was entered: a call's, the main budget's rows below
  ch-base : ∀ {b ms rs frs} → by-call ms ≡ true → SavedOK hv prog (PushCert.zone C) rs frs → Chain hv C b ms rs frs
  -- a pushed word: its frame one slot below the frame it saved
  ch-push : ∀ {b ms rs f x frs} → by-call ms ≡ false → frame-base f ≡ b + slots 1
          → Chain hv C (frame-base f) (under ms) rs frs → Chain hv C b ms rs ((f , x) ∷ frs)
  -- an in-region call: its return past the call, the credit there left above the frontier
  ch-call : ∀ {b ms r rs f x frs} → by-call ms ≡ true → PushCert.zone C r ≡ z-in
          → hfront hv + slots (PushCert.cred C r) ≤ frame-base f
          → Chain hv C (frame-base f) (under ms) rs frs → Chain hv C b ms (r ∷ rs) ((f , x) ∷ frs)

-- (the chain at a view of the same frontier and limit: a descended stack mark)
chain-view : ∀ {hv hv′ : HeapView} {prog : AbstractTrace} {C : PushCert prog} {b ms rs frs}
           → hfront hv′ ≡ hfront hv → hlim hv′ ≡ hlim hv → Chain hv C b ms rs frs → Chain hv′ C b ms rs frs
chain-view {hv} {hv′} {C = C} {rs = rs} {frs = frs} e l (ch-base bc sv) =
  ch-base bc (saved-lower {hv} {hv′} rs frs (≤-reflexive l) sv)
chain-view e l (ch-push bc fb ch) = ch-push bc fb (chain-view e l ch)
chain-view {hv} {hv′} {C = C} e l (ch-call {r = r} {f = f} bc z cr ch) =
  ch-call bc z (subst (λ h → h + slots (PushCert.cred C r) ≤ frame-base f) (sym e) cr) (chain-view e l ch)

-- WHAT A POP FINDS: a pushed word (its frame's mark is false), the frame it saved one slot up
pop-view : ∀ {hv : HeapView} {prog : AbstractTrace} {C : PushCert prog} {b ms rs frs}
         → Chain hv C b ms rs frs → by-call ms ≡ false
         → Σ Frame (λ f → Σ ℕ (λ x → Σ (List (Frame × ℕ)) (λ frs′ →
             frs ≡ (f , x) ∷ frs′ × frame-base f ≡ b + slots 1 × Chain hv C (frame-base f) (under ms) rs frs′)))
pop-view (ch-base bc _)                 nb = ⊥-elim (t≢f (trans (sym bc) nb))
  where t≢f : true ≡ false → ⊥
        t≢f ()
pop-view (ch-push {f = f} {x = x} {frs = frs′} bc fb ch) nb = f , x , frs′ , refl , fb , ch
pop-view (ch-call bc _ _ _)             nb = ⊥-elim (t≢f (trans (sym bc) nb))
  where t≢f : true ≡ false → ⊥
        t≢f ()

-- WHAT A RETURN FINDS (its frame's mark is true): the region's base (the return leaves it), or an in-region call
data RetView (hv : HeapView) {prog : AbstractTrace} (C : PushCert prog) (ms : List Bool) (rs : List ℕ) (frs : List (Frame × ℕ)) : Set where
  rv-base : SavedOK hv prog (PushCert.zone C) rs frs → RetView hv C ms rs frs
  rv-call : ∀ {r rs′ f x frs′} → rs ≡ r ∷ rs′ → frs ≡ (f , x) ∷ frs′ → PushCert.zone C r ≡ z-in
          → hfront hv + slots (PushCert.cred C r) ≤ frame-base f
          → Chain hv C (frame-base f) (under ms) rs′ frs′ → RetView hv C ms rs frs

ret-view : ∀ {hv : HeapView} {prog : AbstractTrace} {C : PushCert prog} {b ms rs frs}
         → Chain hv C b ms rs frs → by-call ms ≡ true → RetView hv C ms rs frs
ret-view (ch-base _ sv)       _  = rv-base sv
ret-view (ch-push bc _ _)     bt = ⊥-elim (t≢f (trans (sym bt) bc))
  where t≢f : true ≡ false → ⊥
        t≢f ()
ret-view (ch-call _ z cr ch)  _  = rv-call refl refl z cr ch

------------------------------------------------------------------------
-- THE INVARIANT
------------------------------------------------------------------------
record PBudget (hv : HeapView) (prog : AbstractTrace) (fs : FlatState) : Set where
  constructor mkPB
  field
    pb-started : hstarted hv ≡ true
    pb-pc      : PushCert prog
    pb-in      : InR pb-pc (fpc fs)
    pb-credit  : hfront hv + slots (credAt pb-pc (fpc fs)) ≤ fbase fs
    pb-chain   : Chain hv pb-pc (fbase fs) (marks (falloc fs)) (fret fs) (saved-frames (falloc fs))
    pb-cert    : Cert (tbl prog) prog
    pb-ff      : FF prog
open PBudget public
