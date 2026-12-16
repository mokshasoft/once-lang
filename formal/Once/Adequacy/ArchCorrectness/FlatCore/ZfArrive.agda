-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ZfArrive — decision B: a compare with
-- 0 is reached only from its writer.
--
-- A target may lower `cd-zf r` as a branch on the flags its writer left
-- (`SMCore.ZfWriter`, right before it: `Flat.ZfGuard`, `Emitted.em-zf`). That
-- the flags are still the writer's is a fact of the RUN: the branch is reached
-- by falling through from the writer, and by no other way. Here, on the image
-- the machine runs (the room checks', `RunLow`):
--
--   * the room checks keep the guard (`zg-room`): a check follows a boundary
--     instruction only, and a writer is no boundary;
--   * a step goes one on, halts, or lands on a label, an entry or a return
--     address (`Lands`, read off `RunWF.pcView`);
--   * so a step that lands on a compare with 0 and goes on running WAS its
--     writer (`zf-arrive`): a label and an entry are no branch, and a return
--     lands on a check (`RunLow.ret-lands-check`).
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
import Data.Maybe.Base
open import Data.Nat.Properties using (suc-injective)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.FnCall using (FnCall)
open import Once.CCC.Label using (LabelId; e-fn; e-thunk)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (fpc; floc; fret)
open LocState using (halted)
open import Once.CCC.Codegen.StackDepth using (Depths; Owner; own; o-start)
open import Once.CCC.Codegen.RoomChecks using (boundary?; stretch; checks; re; reserve; module Rooms)
open Rooms (FrameSemantics.fs-rooms FS) using (room-checks; room-checks-def; pick; rsv-of)
open import Once.CCC.Codegen.RoomReserve using (module ReserveRun; re-keep)
open ReserveRun {FS} using (fetch-reserve; fetch-back)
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

-- what the guard says of one position: its writer right before it
ZfAt : AbstractTrace → ℕ → AbstractReg → Set
ZfAt t p r = Σ ℕ (λ q → (p ≡ suc q) × Σ AbstractInstr (λ w → (fetch t q ≡ just w) × ZfWriter w r))

------------------------------------------------------------------------
-- THE ROOM CHECKS KEEP THE GUARD.
------------------------------------------------------------------------
private
  -- the guard past the first position: closed under the tail, which the guard is not
  ZG′ : AbstractTrace → Set
  ZG′ t = ∀ q r z ℓ → fetch t (suc q) ≡ just (CZ r z ℓ) → Σ AbstractInstr (λ w → (fetch t q ≡ just w) × ZfWriter w r)

  -- one position on: its writer at the position before
  zf-pred : ∀ t q r → ZfAt t (suc q) r → Σ AbstractInstr (λ w → (fetch t q ≡ just w) × ZfWriter w r)
  zf-pred t q r (q′ , e , w , fw , W) = w , subst (λ n → fetch t n ≡ just w) (sym (suc-injective e)) fw , W

  zf-succ : ∀ t q r → Σ AbstractInstr (λ w → (fetch t q ≡ just w) × ZfWriter w r) → ZfAt t (suc q) r
  zf-succ t q r (w , fw , W) = q , refl , w , fw , W

  zf-zero : ∀ t r {A : Set} → ZfAt t zero r → A
  zf-zero t r (q , () , _)

  zg-pos : ∀ t → ZfGuard t → ZG′ t
  zg-pos t g q r z ℓ f = zf-pred t q r (g (suc q) r z ℓ f)

  zg-tail : ∀ x t → ZG′ (x ∷ t) → ZG′ t
  zg-tail x t g q r z ℓ f = g (suc q) r z ℓ f

  -- a writer is no boundary, and the reserve leaves it
  writer-nb : ∀ {w r} → ZfWriter w r → boundary? w ≡ false
  writer-nb (zw _ _ _ _) = refl

  re-w : ∀ (n : ℕ) {w r} → ZfWriter w r → re n w ≡ w
  re-w n (zw _ _ _ _) = refl

  t≢f : true ≡ false → ⊥
  t≢f ()

  just-inj : ∀ {a b : AbstractInstr} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  -- the first instruction the writer: then it is no boundary
  head-nb : ∀ x₀ t r → Σ AbstractInstr (λ w → (fetch (x₀ ∷ t) zero ≡ just w) × ZfWriter w r) → boundary? x₀ ≡ false
  head-nb x₀ t r (w , fw , W) = subst (λ y → boundary? y ≡ false) (sym (just-inj fw)) (writer-nb W)

  -- the checks' first instruction is the image's
  first : ∀ (T : Depths) (o′ : Owner) (t : AbstractTrace) → fetch (checks T o′ t) 0 ≡ fetch t 0
  first T o′ []      = refl
  first T o′ (y ∷ r) = refl

  -- the position right after the image's first instruction, by whether it is a boundary
  zg-after : ∀ (T : Depths) (o′ : Owner) (x₀ : AbstractInstr) (t : AbstractTrace)
           → ZG′ (x₀ ∷ t) → ZG′ (checks T (own o′ x₀) t)
           → ∀ b → boundary? x₀ ≡ b → ∀ q r z ℓ
           → fetch (x₀ ∷ (if b then instr-room (stretch T (own o′ x₀) t) ∷ checks T (own o′ x₀) t else checks T (own o′ x₀) t)) (suc q) ≡ just (CZ r z ℓ)
           → Σ AbstractInstr (λ w → (fetch (x₀ ∷ (if b then instr-room (stretch T (own o′ x₀) t) ∷ checks T (own o′ x₀) t else checks T (own o′ x₀) t)) q ≡ just w) × ZfWriter w r)
  -- right after a boundary, its check: no compare
  zg-after T o′ x₀ t g ih true  bd zero          r z ℓ ()
  -- the image's first after a boundary `x₀`: a compare there would make `x₀` its writer
  zg-after T o′ x₀ t g ih true  bd (suc zero)    r z ℓ f =
    ⊥-elim (t≢f (trans (sym bd) (head-nb x₀ t r (g zero r z ℓ (trans (sym (first T (own o′ x₀) t)) f)))))
  zg-after T o′ x₀ t g ih true  bd (suc (suc q)) r z ℓ f = ih q r z ℓ f
  zg-after T o′ x₀ t g ih false bd zero          r z ℓ f = g zero r z ℓ (trans (sym (first T (own o′ x₀) t)) f)
  zg-after T o′ x₀ t g ih false bd (suc q)       r z ℓ f = ih q r z ℓ f

  zg-checks′ : ∀ (T : Depths) (o′ : Owner) (t : AbstractTrace) → ZG′ t → ZG′ (checks T o′ t)
  zg-checks′ T o′ []       g q r z ℓ ()
  zg-checks′ T o′ (x₀ ∷ t) g q r z ℓ f =
    zg-after T o′ x₀ t g (zg-checks′ T (own o′ x₀) t (zg-tail x₀ t g)) (boundary? x₀) refl q r z ℓ f

  zg-checks-at : ∀ (T : Depths) (o′ : Owner) (t : AbstractTrace) → ZfGuard t → ∀ p r z ℓ
               → fetch (checks T o′ t) p ≡ just (CZ r z ℓ) → ZfAt (checks T o′ t) p r
  zg-checks-at T o′ t g zero    r z ℓ f = zf-zero t r (g zero r z ℓ (trans (sym (first T o′ t)) f))
  zg-checks-at T o′ t g (suc q) r z ℓ f = zf-succ (checks T o′ t) q r (zg-checks′ T o′ t (zg-pos t g) q r z ℓ f)

  -- the reserve: the start's count, and a writer is no start
  zg-res-w : ∀ (n : ℕ) (t : AbstractTrace) p r → ZfAt t p r → ZfAt (reserve n t) p r
  zg-res-w n t p r (q , e , w , fw , W) =
    q , e , w , trans (fetch-reserve n t q) (trans (cong (Data.Maybe.Base.map (re n)) fw) (cong just (re-w n W))) , W

  zg-res-at : ∀ (n : ℕ) (t : AbstractTrace) → ZfGuard t → ∀ p r z ℓ
            → Σ AbstractInstr (λ y → (fetch t p ≡ just y) × (re n y ≡ CZ r z ℓ)) → ZfAt (reserve n t) p r
  zg-res-at n t g p r z ℓ (y , fy , ey) =
    zg-res-w n t p r (g p r z ℓ (trans fy (cong just (re-keep n y (CZ r z ℓ) ey (λ b r′ ())))))

zg-checks : ∀ (T : Depths) (o′ : Owner) (t : AbstractTrace) → ZfGuard t → ZfGuard (checks T o′ t)
zg-checks T o′ t g = zg-checks-at T o′ t g

zg-reserve : ∀ (n : ℕ) (t : AbstractTrace) → ZfGuard t → ZfGuard (reserve n t)
zg-reserve n t g p r z ℓ f = zg-res-at n t g p r z ℓ (fetch-back n t p f)

-- …so the pass keeps it
zg-room : ∀ (t : AbstractTrace) → ZfGuard t → ZfGuard (room-checks t)
zg-room t g = subst ZfGuard (sym (room-checks-def t)) (zg-reserve (rsv-of t) (checks (pick t) o-start t) (zg-checks (pick t) o-start t g))

-- the image the machine runs keeps it: its source's (`Emitted.em-zf`) through the pass
zg-low : ∀ {prog fs} → RunLow prog fs → ZfGuard prog
zg-low run = subst ZfGuard (sym (RunLow.run-prog run)) (zg-room (RunLow.run-src run) (Emitted.em-zf (RunAt.run-em (RunLow.run-img run))))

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
roomV (instr-free-chain _)    = rv-not (λ k ())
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
-- THE ARRIVAL: a running step onto a compare with 0 was its writer.
------------------------------------------------------------------------
private
  f≢t : false ≡ true → ⊥
  f≢t ()

  lab≢ : ∀ {m r z ℓ} → just (instr-ctrl (c-label m)) ≡ just (CZ r z ℓ) → ⊥
  lab≢ ()

  ent≢ : ∀ {e b r z ℓ} → just (instr-ctrl (c-entry e b)) ≡ just (CZ r z ℓ) → ⊥
  ent≢ ()

  room≢ : ∀ {k r z ℓ} → just (instr-room k) ≡ just (CZ r z ℓ) → ⊥
  room≢ ()

  -- a return lands on a check: no compare
  ret≢ : ∀ prog n r z ℓ → Σ Room (λ k → fetch prog n ≡ just (instr-room k)) → fetch prog n ≡ just (CZ r z ℓ) → ⊥
  ret≢ prog n r z ℓ (k , fk) fz = room≢ (trans (sym fk) fz)

  -- one on: the guard's writer is the position before, the step's own instruction
  arrive-suc : ∀ prog fs i r → fetch prog (fpc fs) ≡ just i → fpc (flat-exec-instr i prog fs) ≡ suc (fpc fs)
             → ZfAt prog (fpc (flat-exec-instr i prog fs)) r → ZfWriter i r
  arrive-suc prog fs i r ftq a (q , e , w , fw , W) =
    subst (λ y → ZfWriter y r) (just-inj (trans (sym fw) (subst (λ n → fetch prog n ≡ just i) (suc-injective (trans (sym a) e)) ftq))) W

  arrive-by : ∀ prog fs i → ZfGuard prog → fetch prog (fpc fs) ≡ just i
            → halted (floc (flat-exec-instr i prog fs)) ≡ false
            → ∀ r z ℓ → fetch prog (fpc (flat-exec-instr i prog fs)) ≡ just (CZ r z ℓ)
            → (∀ rpc rest → fret fs ≡ rpc ∷ rest → Σ Room (λ k → fetch prog rpc ≡ just (instr-room k)))
            → Lands prog fs i → ZfWriter i r
  arrive-by prog fs i G ftq hp r z ℓ fz rl (ld-suc a)       = arrive-suc prog fs i r ftq a (G (fpc (flat-exec-instr i prog fs)) r z ℓ fz)
  arrive-by prog fs i G ftq hp r z ℓ fz rl (ld-halt hl)     = ⊥-elim (f≢t (trans (sym hp) hl))
  arrive-by prog fs i G ftq hp r z ℓ fz rl (ld-label m f)   = ⊥-elim (lab≢ (trans (sym f) fz))
  arrive-by prog fs i G ftq hp r z ℓ fz rl (ld-entry e b f) = ⊥-elim (ent≢ (trans (sym f) fz))
  arrive-by prog fs i G ftq hp r z ℓ fz rl (ld-ret rest fr) = ⊥-elim (ret≢ prog (fpc (flat-exec-instr i prog fs)) r z ℓ (rl _ rest fr) fz)

zf-arrive : ∀ prog fs i → RunLow prog fs → fetch prog (fpc fs) ≡ just i
          → halted (floc (flat-exec-instr i prog fs)) ≡ false
          → ∀ r z ℓ → fetch prog (fpc (flat-exec-instr i prog fs)) ≡ just (CZ r z ℓ)
          → ZfWriter i r
zf-arrive prog fs i run ftq hp r z ℓ fz =
  arrive-by prog fs i (zg-low run) ftq hp r z ℓ fz (ret-lands-check prog fs run) (lands prog fs i run ftq)
