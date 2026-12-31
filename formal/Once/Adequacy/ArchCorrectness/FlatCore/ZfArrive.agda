-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ZfArrive — decision B: where the flags are known, how the
-- run came there.
--
-- A target may lower `cd-zf r` as a branch on the flags a subtraction before it left
-- (`CCC.Machine.ZeroFlag`: the walk `at`, the guard `ZfGuard`, `Emitted.em-zf`). That the flags are
-- still its is a fact of the RUN: the branch, and each move before it, is reached by falling through
-- from the instruction before, and by no other way. Here, on the image the machine runs (the room
-- checks', `RunLow`):
--
--   * the room checks keep the guard (`zg-room`): a check follows a boundary instruction only, past
--     which nothing is known;
--   * a step goes one on, halts, or lands on a label, an entry or a return address (`Lands`, read off
--     `RunWF.pcView`);
--   * so a step onto an instruction that reads the flags (`Reads`), and goes on running, wrote them or
--     kept them (`zf-arrive`): a label and an entry read none, and a return lands on a check
--     (`RunLow.ret-lands-check`): `falls`;
--   * (D924) the same arrival for a saved closure still in its scratch register (`clos-arrive`), and the guard that a
--     closure call is reached so (`low-clos`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Data.Nat using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.ZfArrive (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  (word-eq : frame-word FS ≡ slot-size)
  where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.ZeroFlag
import Once.CCC.Machine.ClosureMoves
module CM = Once.CCC.Machine.ClosureMoves
open import Once.CCC.Machine.FnCall using (FnCall)
open import Once.CCC.Label using (LabelId; e-fn; e-thunk)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (fpc; floc; fret)
open LocState using (halted)
open import Once.CCC.Codegen.StackDepth using (Depths; Owner; own; o-start)
open import Once.CCC.Codegen.RoomChecks using (boundary?; stretch; checks; re; reserve; module Rooms)
open Rooms (FrameSemantics.fs-rooms FS) using (room-checks; room-checks-def; pick; rsv-of)
open import Once.CCC.Codegen.RoomReserve using (re-inv)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq
  using (module Emitted; module RunAt)
import Once.Adequacy.ArchCorrectness.FlatCore.RunWF
module RW = Once.Adequacy.ArchCorrectness.FlatCore.RunWF o FS slot-size word-eq
open RW using (PcView; pv-suc; pv-jump; pv-thunk; pv-ret; pv-start; pv-leave; pv-call; pv-call-fn; pv-push; pv-pop; push-adv; pop-adv; fn-step
              ; JumpPost; jp-suc; jp-halt; jp-to; pcView; slot-adv)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o FS slot-size word-eq
  using (RunLow; module RunLow; frame-op-absurd; ret-lands-check)

-- the compare with 0 as a condition
CZ : AbstractReg → Bool → LabelId → AbstractInstr
CZ r z ℓ = instr-ctrl (c-branch-reg (cd-zf r) z ℓ)

-- what reads the flags' register at its place: the branch, and a move that keeps it
data Reads : AbstractInstr → ℕ → Set where
  rd-br   : ∀ g z ℓ → Reads (CZ (Gp g) z ℓ) g
  rd-keep : ∀ {i g} → ZfKeep i g → Reads i g

------------------------------------------------------------------------
-- THE ROOM CHECKS KEEP THE GUARD.
------------------------------------------------------------------------
private
  f≢t′ : false ≡ true → ⊥
  f≢t′ ()

  -- past a boundary instruction nothing is known
  bound-forgets : ∀ i → boundary? i ≡ true → Forgets i
  bound-forgets (instr-ctrl c)          b = forgets (instr-ctrl c) refl (λ _ → refl)
  bound-forgets instr-call-closure      b = forgets instr-call-closure refl (λ _ → refl)
  bound-forgets (instr-sigop si)        b = forgets (instr-sigop si) refl (λ _ → refl)
  bound-forgets (instr-room r)          b = forgets (instr-room r) refl (λ _ → refl)
  bound-forgets instr-save-closure-reg  b = forgets instr-save-closure-reg refl (λ _ → refl)
  bound-forgets (instr-alloc-heap d k)  b = forgets (instr-alloc-heap d k) refl (λ _ → refl)
  bound-forgets (instr-free-heap k)     b = forgets (instr-free-heap k) refl (λ _ → refl)
  bound-forgets (instr-free-chain k cf cl)    b = forgets (instr-free-chain k cf cl) refl (λ _ → refl)
  bound-forgets (instr-store r p)       b = ⊥-elim (f≢t′ b)
  bound-forgets (instr-list o)          b = forgets (instr-list o) refl (λ _ → refl)
  bound-forgets (instr-load s d)        b = ⊥-elim (f≢t′ b)
  bound-forgets (instr-reg-op o)        b = ⊥-elim (f≢t′ b)

zg-checks : ∀ (T : Depths) (o′ : Owner) z (t : AbstractTrace) → Guard z t → Guard z (checks T o′ t)
zg-checks T o′ z []      g       = tt
zg-checks T o′ z (i ∷ t) (k , g) = k , by (boundary? i) refl
  where
    ih : Guard (after z i) (checks T (own o′ i) t)
    ih = zg-checks T (own o′ i) (after z i) t g

    by : ∀ b → boundary? i ≡ b
       → Guard (after z i) (if b then instr-room (stretch T (own o′ i) t) ∷ checks T (own o′ i) t else checks T (own o′ i) t)
    by true  e = subst (λ m → Guard m (instr-room (stretch T (own o′ i) t) ∷ checks T (own o′ i) t)) (sym (bound-forgets i e z))
                   (tt , subst (λ m → Guard m (checks T (own o′ i) t)) (bound-forgets i e z) ih)
    by false e = ih

-- the reserve: the start's count
zg-reserve : ∀ (n : ℕ) z (t : AbstractTrace) → Guard z t → Guard z (reserve n t)
zg-reserve n z []      g       = tt
zg-reserve n z (i ∷ t) (k , g) =
  subst (Knows z) (sym (re-inv zfBranch (λ _ _ _ → refl) n i)) k
  , subst (λ m → Guard m (reserve n t)) (sym (re-inv (after z) (λ b r r′ → trans (start-forgets b r) (sym (start-forgets b r′))) n i)) (zg-reserve n (after z i) t g)
  where
    start-forgets : ∀ b r → after z (instr-ctrl (c-start b r)) ≡ nothing
    start-forgets b r = forgets (instr-ctrl (c-start b r)) refl (λ _ → refl) z

-- …so the pass keeps it
zg-room : ∀ (t : AbstractTrace) → ZfGuard t → ZfGuard (room-checks t)
zg-room t g = subst ZfGuard (sym (room-checks-def t)) (zg-reserve (rsv-of t) nothing (checks (pick t) o-start t) (zg-checks (pick t) o-start nothing t g))

-- the image the machine runs keeps it: its source's (`Emitted.em-zf`) through the pass
zg-low : ∀ {prog fs} → RunLow prog fs → ZfGuard prog
zg-low run = subst ZfGuard (sym (RunLow.run-prog run)) (zg-room (RunLow.run-src run) (Emitted.em-zf (RunAt.run-em (RunLow.run-img run))))

------------------------------------------------------------------------
-- The walk at a position the machine fetches
------------------------------------------------------------------------
private
  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

at-suc : ∀ z t p {i} → fetch t p ≡ just i → at z t (suc p) ≡ after (at z t p) i
at-suc z (j ∷ t) zero    refl = refl
at-suc z (j ∷ t) (suc p) e    = at-suc (after z j) t p e

guard-at : ∀ z t p {i} → Guard z t → fetch t p ≡ just i → Knows (at z t p) (zfBranch i)
guard-at z (j ∷ t) zero    (k , g) refl = k
guard-at z (j ∷ t) (suc p) (k , g) e    = guard-at (after z j) t p g e

-- at a branch on the flags alone: the register known there is its
at-branch : ∀ prog fs r z ℓ → RunLow prog fs → fetch prog (fpc fs) ≡ just (CZ r z ℓ)
          → Σ ℕ (λ g → (r ≡ Gp g) × (at nothing prog (fpc fs) ≡ just g))
at-branch prog fs r z ℓ run e = go (at nothing prog (fpc fs)) refl (guard-at nothing prog (fpc fs) (zg-low run) e)
  where
    go : ∀ m → at nothing prog (fpc fs) ≡ m → Knows m (just r) → Σ ℕ (λ g → (r ≡ Gp g) × (at nothing prog (fpc fs) ≡ just g))
    go (just g) q k = g , k , q

------------------------------------------------------------------------
-- WHERE A STEP LANDS.
------------------------------------------------------------------------
data Lands (prog : AbstractTrace) (fs : FlatState) (i : AbstractInstr) : Set where
  ld-suc   : fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs) → Lands prog fs i
  ld-halt  : halted (floc (flat-exec-instr i prog fs)) ≡ true → Lands prog fs i
  ld-label : ∀ m → fetch prog (fpc (flat-exec-instr i prog fs)) ≡ just (instr-ctrl (c-label m)) → Lands prog fs i
  ld-entry : ∀ e b → fetch prog (fpc (flat-exec-instr i prog fs)) ≡ just (instr-ctrl (c-entry e b)) → Lands prog fs i
  ld-ret   : ∀ rest → fret fs ≡ fpc (flat-exec-instr i prog fs) ∷ rest → Lands prog fs i

private
  -- a straight step: one on, or faulted
  ld-adv : ∀ prog fs i → (fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs)) ⊎ (flat-exec-instr i prog fs ≡ flat-fault fs) → Lands prog fs i
  ld-adv prog fs i (inj₁ a) = ld-suc a
  ld-adv prog fs i (inj₂ e) = ld-halt (cong (λ g → halted (floc g)) e)

  ld-jump : ∀ prog fs i m → JumpPost i m prog fs → Lands prog fs i
  ld-jump prog fs i m (jp-suc a _)   = ld-suc a
  ld-jump prog fs i m (jp-halt _ hl) = ld-halt hl
  ld-jump prog fs i m (jp-to q fq e) = ld-label m (subst (λ n → fetch prog n ≡ just (instr-ctrl (c-label m))) (sym e) (find-label-sound prog m q fq))

  ld-retp : ∀ prog fs b → RetPost b fs → Lands prog fs (instr-ctrl (c-ret b))
  ld-retp prog fs b (rp-fault e)          = ld-halt (cong (λ g → halted (floc g)) e)
  ld-retp prog fs b (rp-ret p ps fe _ _ eq) = ld-ret ps (trans fe (cong (λ n → n ∷ ps) (sym (cong fpc eq))))

  ld-entry-at : ∀ prog fs i e j → fpc (flat-exec-instr i prog fs) ≡ j
              → Σ ℕ (λ b → fetch prog j ≡ just (instr-ctrl (c-entry e b))) → Lands prog fs i
  ld-entry-at prog fs i e j pj (b , fj) = ld-entry e b (subst (λ n → fetch prog n ≡ just (instr-ctrl (c-entry e b))) (sym pj) fj)

  ld-call : ∀ prog fs → CallPost prog fs → Lands prog fs instr-call-closure
  ld-call prog fs (cp-fault e)                 = ld-halt (cong (λ g → halted (floc g)) e)
  ld-call prog fs (cp-enter ℓ j _ _ _ feq eeq) = ld-entry-at prog fs instr-call-closure (e-thunk ℓ) j (cong fpc eeq) (find-thunk-sound prog ℓ j feq)

  ld-fn : ∀ prog fs {i} f → FnCall i f → (mj : Maybe ℕ) → find-fn prog f ≡ mj → Lands prog fs i
  ld-fn prog fs f c nothing  fe = ld-halt (trans (cong (λ t → halted (floc t)) (fn-step c)) (cong (λ x → halted (floc (do-call-at x fs))) fe))
  ld-fn prog fs f c (just j) fe =
    ld-entry-at prog fs _ (e-fn f) j (trans (cong fpc (fn-step c)) (cong (λ x → fpc (do-call-at x fs)) fe)) (find-entry-sound prog (e-fn f) j fe)

lands-view : ∀ prog fs i → PcView i → Lands prog fs i
lands-view prog fs i (pv-suc _ _ adv)              = ld-adv prog fs i (adv prog fs)
lands-view prog fs i (pv-jump _ m _ jp)            = ld-jump prog fs i m (jp prog fs)
lands-view prog fs .(instr-ctrl (c-entry ℓ bb)) (pv-thunk ℓ bb refl) = ld-suc refl
lands-view prog fs .(instr-ctrl (c-ret bb)) (pv-ret bb refl)         = ld-retp prog fs bb (retView bb fs)
lands-view prog fs .(instr-ctrl (c-start bb rsv)) (pv-start bb rsv refl) = ld-suc refl
lands-view prog fs .(instr-ctrl c-leave) (pv-leave refl)             = ld-halt refl
lands-view prog fs .instr-call-closure (pv-call refl)                = ld-call prog fs (callView prog fs)
lands-view prog fs i (pv-call-fn f c)               = ld-fn prog fs f c (find-fn prog f) refl
lands-view prog fs i (pv-push p)                    = ld-adv prog fs i (push-adv p prog fs)
lands-view prog fs .(instr-ctrl (c-pop r)) (pv-pop r refl) = ld-adv prog fs (instr-ctrl (c-pop r)) (pop-adv r prog fs)

-- (a view: the check, or not)
data RoomV (i : AbstractInstr) : Set where
  rv-room : ∀ k → i ≡ instr-room k → RoomV i
  rv-not  : (∀ k → i ≡ instr-room k → ⊥) → RoomV i

roomV : ∀ i → RoomV i
roomV (instr-room k)          = rv-room k refl
roomV (instr-load _ _)        = rv-not (λ k ())
roomV (instr-store _ _)       = rv-not (λ k ())
roomV (instr-free-heap _)     = rv-not (λ k ())
roomV (instr-free-chain _ _ _)    = rv-not (λ k ())
roomV instr-call-closure      = rv-not (λ k ())
roomV (instr-sigop _)         = rv-not (λ k ())
roomV instr-save-closure-reg  = rv-not (λ k ())
roomV (instr-alloc-heap _ _)  = rv-not (λ k ())
roomV (instr-reg-op _)        = rv-not (λ k ())
roomV (instr-ctrl _)          = rv-not (λ k ())
roomV (instr-list _)          = rv-not (λ k ())

lands-at : ∀ prog fs i → RunLow prog fs → fetch prog (fpc fs) ≡ just i → RoomV i → Lands prog fs i
lands-at prog fs .(instr-room k) run ftq (rv-room k refl) = ld-adv prog fs (instr-room k) (slot-adv (instr-room k) fs)
lands-at prog fs i run ftq (rv-not nr) = lands-view prog fs i (pcView i (frame-op-absurd prog fs i run ftq nr))

lands : ∀ prog fs i → RunLow prog fs → fetch prog (fpc fs) ≡ just i → Lands prog fs i
lands prog fs i run ftq = lands-at prog fs i run ftq (roomV i)

------------------------------------------------------------------------
-- THE ARRIVAL: a running step onto an instruction inside straight code (no label, no entry, no check) came from the one
-- before it.
------------------------------------------------------------------------
inner? : AbstractInstr → Bool
inner? (instr-ctrl (c-label _))   = false
inner? (instr-ctrl (c-entry _ _)) = false
inner? (instr-room _)             = false
{-# CATCHALL #-}
inner? _                          = true

private
  f≢t : false ≡ true → ⊥
  f≢t ()

  at-is : ∀ prog n {i j : AbstractInstr} → fetch prog n ≡ just i → fetch prog n ≡ just j → inner? j ≡ true → inner? i ≡ true
  at-is prog n e e′ t = subst (λ y → inner? y ≡ true) (just-inj (trans (sym e′) e)) t

  falls-by : ∀ prog fs i
           → halted (floc (flat-exec-instr i prog fs)) ≡ false
           → ∀ j → fetch prog (fpc (flat-exec-instr i prog fs)) ≡ just j → inner? j ≡ true
           → (∀ rpc rest → fret fs ≡ rpc ∷ rest → Σ Room (λ k → fetch prog rpc ≡ just (instr-room k)))
           → Lands prog fs i → fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs)
  falls-by prog fs i hp j fj t rl (ld-suc a)       = a
  falls-by prog fs i hp j fj t rl (ld-halt hl)     = ⊥-elim (f≢t (trans (sym hp) hl))
  falls-by prog fs i hp j fj t rl (ld-label m f)   = ⊥-elim (f≢t (at-is prog _ f fj t))
  falls-by prog fs i hp j fj t rl (ld-entry e b f) = ⊥-elim (f≢t (at-is prog _ f fj t))
  falls-by prog fs i hp j fj t rl (ld-ret rest fr) = ⊥-elim (f≢t (at-is prog _ (proj₂ (rl _ rest fr)) fj t))

falls : ∀ prog fs i → RunLow prog fs → fetch prog (fpc fs) ≡ just i
      → halted (floc (flat-exec-instr i prog fs)) ≡ false
      → ∀ j → fetch prog (fpc (flat-exec-instr i prog fs)) ≡ just j → inner? j ≡ true
      → fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs)
falls prog fs i run ftq hp j fj t = falls-by prog fs i hp j fj t (ret-lands-check prog fs run) (lands prog fs i run ftq)

------------------------------------------------------------------------
-- (decision B) …so one that reads the flags: they were written by the step, or kept.
------------------------------------------------------------------------
reads-inner : ∀ {j g} → Reads j g → inner? j ≡ true
reads-inner (rd-br g z ℓ)          = refl
reads-inner (rd-keep (zk a d g e)) = refl
reads-inner (rd-keep (zk-st r p g)) = refl

zf-arrive : ∀ prog fs i → RunLow prog fs → fetch prog (fpc fs) ≡ just i
          → halted (floc (flat-exec-instr i prog fs)) ≡ false
          → ∀ j g → fetch prog (fpc (flat-exec-instr i prog fs)) ≡ just j → Reads j g
          → at nothing prog (fpc (flat-exec-instr i prog fs)) ≡ just g
          → Known (at nothing prog (fpc fs)) i g
zf-arrive prog fs i run ftq hp j g fj rd k =
  known _ i g (trans (sym (at-suc nothing prog (fpc fs) ftq))
                     (trans (cong (at nothing prog) (sym (falls prog fs i run ftq hp j fj (reads-inner rd)))) k))

------------------------------------------------------------------------
-- (D924) …and one where the saved closure is still in its register: the step saved it, or moved.
------------------------------------------------------------------------
known-suc : ∀ z t p {i} → fetch t p ≡ just i → CM.known-at z t (suc p) ≡ CM.past (CM.known-at z t p) i
known-suc z (j ∷ t) zero    refl = refl
known-suc z (j ∷ t) (suc p) e    = known-suc (CM.past z j) t p e

clos-arrive : ∀ prog fs i → RunLow prog fs → fetch prog (fpc fs) ≡ just i
            → halted (floc (flat-exec-instr i prog fs)) ≡ false
            → ∀ j → fetch prog (fpc (flat-exec-instr i prog fs)) ≡ just j → inner? j ≡ true
            → CM.known-at false prog (fpc (flat-exec-instr i prog fs)) ≡ true
            → CM.Saved (CM.known-at false prog (fpc fs)) i
clos-arrive prog fs i run ftq hp j fj t k =
  CM.saved _ i (trans (sym (known-suc false prog (fpc fs) ftq))
                      (trans (cong (CM.known-at false prog) (sym (falls prog fs i run ftq hp j fj t))) k))

-- the guard at a call the machine fetches. Decided on the image (`ClosureMoves.closOK?`); OWED only for one it refuses
-- (none is emitted: `insC`'s closure call has its arguments' moves alone between the save and the call)
module ClosOwed where
  postulate
    low-clos-owed : ∀ {prog fs} → RunLow prog fs → CM.closOK? prog ≡ false → fetch prog (fpc fs) ≡ just instr-call-closure
                  → CM.known-at false prog (fpc fs) ≡ true

private
  ∧₁ : ∀ {a b} → a Data.Bool.Base.∧ b ≡ true → a ≡ true
  ∧₁ {true} _ = refl
  ∧₂ : ∀ {a b} → a Data.Bool.Base.∧ b ≡ true → b ≡ true
  ∧₂ {true} e = e

call-known : ∀ z t p → CM.guardOK z t ≡ true → fetch t p ≡ just instr-call-closure → CM.known-at z t p ≡ true
call-known z (j ∷ t) zero    g refl = ∧₁ g
call-known z (j ∷ t) (suc p) g e    = call-known (CM.past z j) t p (∧₂ {CM.callOK z j} g) e

low-clos : ∀ {prog fs} → RunLow prog fs → fetch prog (fpc fs) ≡ just instr-call-closure → CM.known-at false prog (fpc fs) ≡ true
low-clos {prog} {fs} run ftq = by (CM.closOK? prog) refl
  where
    by : ∀ b → CM.closOK? prog ≡ b → CM.known-at false prog (fpc fs) ≡ true
    by true  e = call-known false prog (fpc fs) e ftq
    by false e = ClosOwed.low-clos-owed run e ftq
