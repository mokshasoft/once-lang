-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.OuterFrame — D765 continued (plan
-- 0.159, "Certified has no unproved parameters"): THE OUTERMOST FRAME ENDS AT
-- A FRAME BASE, OR SITS ON THE FLOOR.
--
-- A live frame's top is bounded by the next (older) frame's base: the
-- correspondence threads that (`FlatCorrespondence.StackWindows`' floor). The
-- OUTERMOST frame has no next frame; it is the one the start reserved below
-- the frame it was handed (the loader's). So, of the run alone:
--
--   the outermost live frame `(f , b)` either ends where a frame begins
--   (`frame-base f + b * slot-size ≡ frame-base F`), or its base is 0 (the
--   reservation outgrew the address below it, `∸` stopped at 0).
--
-- A run invariant (`run-outer`, an induction on `Reachable`): at the start the
-- one frame reserves nothing; a body marker or the start deepens the CURRENT
-- frame, which is the outermost only when no caller is saved, and then it ends
-- at the frame it was shifted from (`shift-base`) or sits at 0; a call pushes
-- and a return pops ABOVE the outermost, which they leave as it is. A
-- correspondence excludes the second case wherever the outermost frame is the
-- current one (the stack pointer is above the heap frontier, which is above 0),
-- so every live frame ends at a frame base, a word (`InSpace.slot-range`).
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Name using (CanonicalName)

module Once.Adequacy.ArchCorrectness.FlatCore.OuterFrame
  (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  (word-eq : frame-word FS ≡ slot-size)
  where

open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _≤_; _<_)
open import Data.Nat.Properties using (_≤?_; m∸n+n≡m; m≤n⇒m∸n≡0; ≰⇒>; <⇒≤; +-identityʳ)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst)

open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.FrameStep {FS} using (p-push; p-keep; p-at)
import Once.CCC.Machine.PushPop
private module PP = Once.CCC.Machine.PushPop {FS}
open AllocState using (frame-slots; saved-frames; current-frame)
open FrameSemantics FS using (Frame; frame-base; shift-frame; shift-base)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (fpc; falloc; fret)
open import Once.CCC.Machine.FrameFree using (ImageI)
open import Once.CCC.Machine.FlatStackSlot FS using (SameFrames; module SameFrames; flat-same-frames)
open SameFrames using (sf-slots; sf-saved; sf-cur)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq
open import Once.Adequacy.ArchCorrectness.FlatCore.RunWF o FS slot-size word-eq
  using (PcView; pv-suc; pv-jump; pv-thunk; pv-ret; pv-start; pv-leave; pv-call; pv-call-fn; pv-push; pv-pop; fn-step; pcView)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o FS slot-size word-eq using (RunLow; mkRunLow)

------------------------------------------------------------------------
-- THE OUTERMOST FRAME, and what it is owed
------------------------------------------------------------------------

-- the last of the live frames, the current one first
outer : Frame × ℕ → List (Frame × ℕ) → Frame × ℕ
outer h []       = h
outer h (x ∷ xs) = outer x xs

-- it ends where a frame begins, or sits on the floor
Ends : Frame × ℕ → Set
Ends (f , b) = Σ Frame (λ F → frame-base f + b * slot-size ≡ frame-base F) ⊎ (frame-base f ≡ 0)

OuterEnds : AllocState {FS} → Set
OuterEnds a = Ends (outer (current-frame a , frame-slots a) (saved-frames a))

------------------------------------------------------------------------
-- HOW THE FRAME STEPS MOVE IT
------------------------------------------------------------------------

-- a frame reserving nothing ends at its own base
ends-empty : ∀ (f : Frame) → Ends (f , 0)
ends-empty f = inj₁ (f , +-identityʳ (frame-base f))

-- a frame shifted down by `b` slots and reserving them ends at the frame it
-- was shifted from, or (the shift stopped at 0) sits on the floor
ends-shift : ∀ (f : Frame) (b : ℕ) → Ends (shift-frame f b , b)
ends-shift f b = by (b * slot-size ≤? frame-base f)
  where
    base′ : frame-base (shift-frame f b) ≡ frame-base f ∸ b * slot-size
    base′ = trans (shift-base f b) (cong (λ w → frame-base f ∸ b * w) word-eq)
    by : Dec (b * slot-size ≤ frame-base f) → Ends (shift-frame f b , b)
    by (yes le) = inj₁ (f , trans (cong (_+ b * slot-size) base′) (m∸n+n≡m le))
    by (no nle) = inj₂ (trans base′ (m≤n⇒m∸n≡0 (<⇒≤ (≰⇒> nle))))

-- deepening the current frame (a body marker, the start): the outermost moves
-- only when the current frame is it
grow-outer : ∀ (fl : List (Frame × ℕ)) (f : Frame) (b old : ℕ)
           → Ends (outer (f , old) fl) → Ends (outer (shift-frame f b , b) fl)
grow-outer []       f b old e = ends-shift f b
grow-outer (x ∷ xs) f b old e = e

oe-grow : ∀ (b : ℕ) (a : AllocState {FS}) → OuterEnds a → OuterEnds (grow-frame b a)
oe-grow b a = grow-outer (saved-frames a) (current-frame a) b (frame-slots a)

-- a call pushes above it
oe-enter : ∀ (a : AllocState {FS}) → OuterEnds a → OuterEnds (enter-call a)
oe-enter a e = e

-- a return pops above it (and, with no caller, leaves the state as it is)
leave-outer : ∀ (fl : List (Frame × ℕ)) (a : AllocState {FS}) → saved-frames a ≡ fl
            → OuterEnds a → OuterEnds (leave-frame-aux fl a)
leave-outer []             a eq e = e
leave-outer ((f , b) ∷ fs) a eq e = subst (λ l → Ends (outer (current-frame a , frame-slots a) l)) eq e

oe-leave : ∀ (a : AllocState {FS}) → OuterEnds a → OuterEnds (leave-frame a)
oe-leave a = leave-outer (saved-frames a) a refl

-- a step that leaves the frames alone
oe-same : ∀ {fs′ fs : FlatState} → SameFrames fs′ fs → OuterEnds (falloc fs) → OuterEnds (falloc fs′)
oe-same {fs′} {fs} sf e =
  subst Ends (sym (cong₂ outer (cong₂ _,_ (sf-cur sf) (sf-slots sf)) (sf-saved sf))) e

------------------------------------------------------------------------
-- ★ THE RUN INVARIANT (`Reachable` from a start that reserves nothing)
------------------------------------------------------------------------
run-outer : ∀ prog → All ImageI prog → ∀ (fs : FlatState) → Reachable prog 0 fs → OuterEnds (falloc fs)
run-outer prog img = go
  where
    go : ∀ (fs : FlatState) → Reachable prog 0 fs → OuterEnds (falloc fs)
    go fs (reach-start .fs el eqB _) =
      subst Ends (sym (cong₂ outer (cong (current-frame (falloc fs) ,_) eqB) (proj₁ (proj₂ (proj₂ (proj₂ el))))))
        (ends-empty (current-frame (falloc fs)))
    go .(flat-exec-instr i prog fs) (reach-step i fs r ftq h) =
      step (pcView i (fetch-All {prog = prog} {k = fpc fs} img ftq))
      where
        ih = go fs r
        P : AbstractInstr → Set
        P z = OuterEnds (falloc (flat-exec-instr z prog fs))
        at : ∀ {z} → i ≡ z → P z → P i
        at e p = subst P (sym e) p
        call-at : ∀ (mj : Maybe ℕ) → OuterEnds (falloc (do-call-at mj fs))
        call-at (just j) = oe-enter (falloc fs) ih
        call-at nothing  = ih
        step : PcView i → P i
        step (pv-suc ff nj adv)        = oe-same (flat-same-frames i prog fs ff) ih
        step (pv-jump ff m ml jp)      = oe-same (flat-same-frames i prog fs ff) ih
        step (pv-thunk ℓ bb ieq)       = at ieq (oe-grow bb (falloc fs) ih)
        step (pv-start bb rsv ieq)     = at ieq (oe-grow bb (falloc fs) ih)
        step (pv-leave ieq)            = at ieq ih
        step (pv-ret bb ieq)           = at ieq (ret (retView bb fs))
          where
            ret : RetPost bb fs → OuterEnds (falloc (do-ret bb (fret fs) fs))
            ret (rp-fault e)           = subst (λ t → OuterEnds (falloc t)) (sym e) ih
            ret (rp-ret rpc rs req _ be e) = subst (λ t → OuterEnds (falloc t)) (sym e) (oe-leave (falloc fs) ih)
        step (pv-call ieq)             = at ieq (call (callView prog fs))
          where
            call : CallPost prog fs → OuterEnds (falloc (do-call prog fs))
            call (cp-fault e)                   = subst (λ t → OuterEnds (falloc t)) (sym e) ih
            call (cp-enter ℓ j hl ce he fe e)   = subst (λ t → OuterEnds (falloc t)) (sym e) (oe-enter (falloc fs) ih)
        step (pv-call-fn f c)          = subst (λ t → OuterEnds (falloc t)) (sym (fn-step c)) (call-at (find-fn prog f))
        step (pv-push (p-push {r}))    = PP.push-keeps (λ t → OuterEnds (falloc t)) r fs (λ _ _ → ih) ih
        step (pv-push (p-keep {r}))    = PP.push-keeps (λ t → OuterEnds (falloc t)) r fs (λ _ _ → ih) ih
        step (pv-push (p-at {r} {k}))  = PP.push-at-keeps (λ t → OuterEnds (falloc t)) r k fs (λ _ _ → ih) ih ih
        step (pv-pop r refl)           = PP.pop-keeps (λ t → OuterEnds (falloc t)) r fs (λ _ → oe-leave (falloc fs) ih) ih

-- …at a run context
run-outer-at : ∀ prog (fs : FlatState) → RunAt prog fs → OuterEnds (falloc fs)
run-outer-at prog fs r = run-outer prog (Emitted.em-image (RunAt.run-em r)) fs (RunAt.run-reach r)

-- …and of the lowered image's run: a lifted state keeps the frames
low-outer : ∀ prog (fs : FlatState) → RunLow prog fs → OuterEnds (falloc fs)
low-outer prog fs (mkRunLow src fs₀ p pe r le pc) = subst (λ t → OuterEnds (falloc t)) (sym le) (run-outer-at src fs₀ r)
