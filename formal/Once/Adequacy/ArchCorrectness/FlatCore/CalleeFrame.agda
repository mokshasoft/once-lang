-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.CalleeFrame (plan 0.111 S4 (c))
--
-- A CALLEE THAT KEEPS THE CONTRACT'S FRAME PRESERVES THE CALLER
-- (`Spec.ABI.Call.Frame` gives `PreservesCaller`), on any target whose role
-- registers are among the convention's callee-saved ones, at a call with the
-- convention's stack window free above the heap.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _≤_)
open import Data.Bool.Base using (Bool; false)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.ABI using (Machine; Convention; module Machine; module Convention; module Call)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; module RegRoles; role-out; role-in1)

import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove

module Once.Adequacy.ArchCorrectness.FlatCore.CalleeFrame
  {Reg P : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) (roles : RegRoles P) (xreg : Machine.State M → P → ℕ)
  (xhalted : Machine.State M → Bool)
  (sp-is    : ∀ s → xreg s (RegRoles.sp-reg roles) ≡ Machine.reg M s (Convention.sp κ))
  (sclob    : ℕ)   -- the caller-saved block (D790)
  (saved    : Once.Adequacy.ArchCorrectness.FlatCore.ExternalMove.Saved M κ roles xreg sclob)
  -- the program's memory reaches from 0 to `limit` (the stack's region)
  (limit    : ℕ)
  (owned    : ∀ {a} → a ≤ limit → Machine.Owned M a)
  where

open import Data.Nat.Base using (_+_; _*_; _∸_; _<_)
open import Data.Nat.Properties using (≤-trans; <-≤-trans; ≤-<-trans; <⇒≤; <-irrefl; m∸n+n≡m; m+n≤o⇒m≤o; m+n≤o⇒n≤o; m+n≤o⇒m≤o∸n)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; subst; cong)
open Machine M
open Convention κ
open Call M κ tn using (Frame; module Frame; _∈ʷ_; stack-window; dst-window)
open import Once.Adequacy.ArchCorrectness.FlatCore.PreservesCaller word-bytes P roles State xreg load xhalted sclob
  using (PreservesCaller; CallerWord)

-- a caller's word is not in the stack window of a callee using n words
apart : ∀ {front top a n} s → front + (call-words + n) * word-bytes ≤ reg s sp
      → CallerWord front (reg s sp) top a → a ∈ʷ stack-window n s → ⊥
apart {front} s rm (_ , inj₁ lt) (lo , _) =
  <-irrefl refl (<-≤-trans lt (≤-trans (m+n≤o⇒m≤o∸n front rm) lo))
apart {front} {top} {a} s rm (_ , inj₂ (le , _)) (_ , hi) =
  <-irrefl refl (<-≤-trans (subst (a <_) (m∸n+n≡m (m+n≤o⇒n≤o front rm)) hi) le)

frame-preserves : ∀ {b n} {front top} s s′ → Frame b n s s′
                → front + (call-words + n) * word-bytes ≤ reg s sp → reg s sp ≤ top → top ≤ limit
                → PreservesCaller front top (λ a → a ∈ʷ dst-window b s) s s′
frame-preserves {b} {n} {front} {top} s s′ fr rm st tl = record
  { pv-role = λ ρ {re} no ni nc → let (r , m , e) = saved ρ re no ni nc in trans (e s′) (trans (Frame.regs fr r m) (sym (e s)))
  ; pv-mem  = λ a cw nd → Frame.memory fr a (proj₁ cw) (owned (≤-trans (in-top a (proj₂ cw)) tl)) (apart s rm (cw′ cw)) nd
  }
  where
    spr = RegRoles.sp-reg roles
    cw′ : ∀ {a} → CallerWord front (xreg s spr) top a → CallerWord front (reg s sp) top a
    cw′ {a} = subst (λ q → CallerWord front q top a) (sp-is s)
    in-top : ∀ a → _ → a ≤ top
    in-top a (inj₁ lt)      = ≤-trans (<⇒≤ lt) (≤-trans (m+n≤o⇒m≤o front rm) st)
    in-top a (inj₂ (_ , u)) = u
