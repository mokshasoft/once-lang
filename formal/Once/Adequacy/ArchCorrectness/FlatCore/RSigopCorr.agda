-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.RSigopCorr — D643/D645 (plan 0.159): a register SigOp's
-- operand on the machine, generically. Past the gate, an operand's word (`opndWord`) is either its
-- register's, which the machine register holds encoded (`reg-eq`), or a word in memory through its
-- register, which the machine memory holds encoded at the register's word plus the displacement
-- (`heap-eq`, or `stack-read` in a live window: the frame gate, D645). ★ `opnd-at`: the operand's
-- word on the machine (`OpndAt`). Each arch reads its own operand (`ropnd-of`) off this.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Data.Nat using (ℕ; NonZero; _+_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.List.Base using ([]; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles)
import Once.IR.Semantics.Boundary
import Once.CCC.FrameSemantics
import Once.Spec.Type

module Once.Adequacy.ArchCorrectness.FlatCore.RSigopCorr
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

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
module FC = Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
open FC using (HeapView; FlatCorr; enc-sv; reg-eq; reg-rd-valid; RegsReal; RegsOff; stack-read; haddr-offset; slot-to-disp; readMem; module FlatCorr)
open RegRoles roles using (areg)
open import Once.CCC.Machine.SMCore
open LocState using (regs; heapMem; stackMem)
open import Once.CCC.Machine.Locations using (AtDynamic; AtStack; ValueLocation)
open import Once.Memory.HeapAddress using (offsetHL)
open ExecFinal {FS} using (frame-gate; stack-gate)
open import Once.CCC.Machine.Flat
open FlatMachine {FS} using (opnds-gated; present; FlatState; module FlatState)
open FlatState using (floc; falloc)
open import Once.CCC.Machine.RSigopChain using (opAt)

-- an operand's word, on the machine
OpndAt : HeapView → State → ROpnd → StoredValue FS → Set
OpndAt hv s (ro-reg r)  w = rreg s (areg r) ≡ enc-sv hv w
OpndAt hv s (ro-at r k) w = readMem (memory s) (rreg s (areg r) + slot-to-disp k) ≡ just (enc-sv hv w)
-- (an immediate: the literal read at the target, as the arch reads it)
OpndAt hv s (ro-lit n)  w = Once.IR.Semantics.Boundary.atTarget (Once.CCC.FrameSemantics.fs-numerics FS) {0} Once.Spec.Type.Int n ≡ enc-sv hv w

private
  ∧-l : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
  ∧-l {true} e = refl
  ∧-l {false} ()

  ∧-r : ∀ {a b} → (a ∧ b) ≡ true → b ≡ true
  ∧-r {true} e = e
  ∧-r {false} ()

  just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  ifRd-inv : ∀ {X : Set} b (m : Maybe X) {w} → ifRd b m ≡ just w → (b ≡ true) × (m ≡ just w)
  ifRd-inv true  m e = refl , e
  ifRd-inv false m ()

  gate-just : ∀ b (l : ValueLocation FS) → present (stack-gate b l) ≡ true → stack-gate b l ≡ just l
  gate-just true  l _ = refl
  gate-just false l ()

-- the gate's word in memory: its location passes the frame gate
gated-at : ∀ al (loc : LocState FS) as i r k → opnds-gated al loc as ≡ true → opAt as i ≡ just (ro-at r k)
         → present (frame-gate al k (sv-as-loc (readReg (regs loc) r))) ≡ true
gated-at al loc []                 i       r k g ()
gated-at al loc (ro-reg r′ ∷ os)   Data.Nat.zero    r k g ()
gated-at al loc (ro-reg r′ ∷ os)   (Data.Nat.suc i) r k g e    = gated-at al loc os i r k g e
gated-at al loc (ro-at r′ k′ ∷ os) Data.Nat.zero    r k g refl = ∧-l g
gated-at al loc (ro-at r′ k′ ∷ os) (Data.Nat.suc i) r k g e    = gated-at al loc os i r k (∧-r {present (frame-gate al k′ (sv-as-loc (readReg (regs loc) r′)))} g) e
gated-at al loc (ro-lit n ∷ os)    Data.Nat.zero    r k g ()
gated-at al loc (ro-lit n ∷ os)    (Data.Nat.suc i) r k g e    = gated-at al loc os i r k g e

-- ★ an operand past the gate: its word on the machine
opnd-at : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s → RegsReal → RegsOff fs
        → ∀ as i o w → opnds-gated (falloc fs) (floc fs) as ≡ true → opAt as i ≡ just o
        → opndWord (floc fs) o ≡ just w → OpndAt hv s o w
opnd-at {hv} {fs} {s} corr rr ro as i (ro-reg r) w g oa e =
  trans (reg-eq corr r {reg-rd-valid rr (floc fs) r (proj₁ inv)}) (cong (enc-sv hv) (just-inj (proj₂ inv)))
  where inv = ifRd-inv (regRd (floc fs) r) (just (readReg (regs (floc fs)) r)) e
opnd-at {hv} {fs} {s} corr rr ro as i (ro-at r k) w g oa e =
  at (readReg (regs (floc fs)) r) refl (proj₂ inv)
  where
    inv = ifRd-inv (regRd (floc fs) r) (atWord (floc fs) k (readReg (regs (floc fs)) r)) e
    valid = reg-rd-valid rr (floc fs) r (proj₁ inv)
    gk = gated-at (falloc fs) (floc fs) as i r k g oa
    at : ∀ v → readReg (regs (floc fs)) r ≡ v → atWord (floc fs) k v ≡ just w → OpndAt hv s (ro-at r k) w
    at (SV-Ptr (AtDynamic hl)) i-eq h-eq =
      trans (cong (readMem (memory s))
               (trans (cong (_+ slot-to-disp k) (trans (reg-eq corr r {valid}) (cong (enc-sv hv) i-eq)))
                      (sym (haddr-offset hv hl k))))
            (FlatCorr.heap-eq corr (offsetHL hl k) (ro r hl i-eq k) h-eq)
    at (SV-Ptr (AtStack f j)) i-eq h-eq =
      stack-read r {valid} k f j w corr i-eq
        (gate-just _ (AtStack f j) (trans (cong (λ v → present (frame-gate (falloc fs) k (sv-as-loc v))) (sym i-eq)) gk)) h-eq
    at (SV-Tag _)   i-eq ()
    at (SV-Lit _ _) i-eq ()
    at (SV-Code _)  i-eq ()
opnd-at {hv} corr rr ro as i (ro-lit n) w g oa e = cong (enc-sv hv) (just-inj e)
