-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FrameFree   (Plan 0.54 rung D, item 2)
--
-- "This instruction is one the live emitter can produce, and so is everything
-- it runs." Concretely: not a frame op. (It also excluded the retired
-- `instr-loop`, `instr-case-on-tag` and `lea-indexed`, which had no producer;
-- plan 0.135 deleted them from the machine.)
--
-- The four abstract frame instructions — `instr-alloc-stack`,
-- `instr-dealloc-stack`, `instr-push-frame`, `instr-pop-frame` — are the ONLY
-- writers of `Registers.frame-slots` in `exec-abstract` (SMCore: `incrStackSlot`,
-- `decrStackSlot`, `writeStackSlot`, at exactly those three sites). So this
-- predicate is what makes the live stack window CONSTANT along a run, which is
-- what the flat↔x86-64 slot residuals rest on.
--
-- (`SMPrimitives.NoFrameOp` is the older shallow push/pop-frame fence of the
-- legacy IR-WF layer; it is not this and does not cover alloc/dealloc-stack.)
------------------------------------------------------------------------

module Once.CCC.Machine.FrameFree where

open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)

import Once.CCC.Machine.ListOpKeeps
open import Once.CCC.Machine.SMCore
open AllocState using (next-slot; current-frame)
open LocState using (stackMem; halted)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (ℕ; suc)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)

-- D528: the record's words (D470/D472) are inside the record, the region's
-- first `rec-size` words, below the frontier — whichever register a load or a
-- store uses. Every other operand is unconstrained here.
PlaceW : Place → Set
PlaceW (p-slot _)  = ⊤
PlaceW (p-at _ _)  = ⊤
PlaceW (p-rec k)   = RecW k

SrcW : Src → Set
SrcW (s-reg _)       = ⊤
SrcW (s-word p)      = PlaceW p
SrcW (s-addr-slot _) = ⊤
SrcW (s-addr-at _ _) = ⊤
SrcW (s-tag _)       = ⊤
SrcW (s-const _ _)   = ⊤
SrcW (s-code _)      = ⊤

-- Shallow: no instruction carries a nested trace (plan 0.135).
FrameFreeI : AbstractInstr → Set
-- `lea-slot` is the ONE INSTRUCTION THAT CREATES A STACK POINTER
-- (`exec-abstract (lea-slot slot)` writes `SV-Ptr (AtStack …)`; nothing else
-- in the machine does). Plan 0.63 step 2b: it is emitted only by the four
-- STACK-MODE clauses of `ir-to-trace'` (`⟨_,_⟩ Stack`, `curry _ Stack`,
-- `inl/inr Stack`), so a HEAP-MODED trace contains none — which is why the
-- walk below (`FrameFreeTrace`) is now conditional on `HeapModed`.
-- (plan 0.146, D453/D454: the new image takes stack addresses; `lea-slot`
-- moves no frame, so it is frame-free, and every access through the pointer
-- it makes is checked against a live frame's window)
-- The two closure markers are NOT fossils — they are the opposite,
-- scaffolding ahead of their producer (Plan 0.63 step 1 added the
-- constructors; step 2b puts closure BODIES into `ir-to-trace`, which is
-- what will emit them). Until then no emitted trace contains either, and
-- this is the honest way to say so.
--
-- BOTH now MOVE THE FRAME (step 2a: the body's `subq`/`addq` reservation
-- rides on the marker), so they belong here for a second reason too — this
-- is the frame fence, and they are frame ops. What step 2 owes them is a
-- real correspondence: `c-thunk`'s is `block-step-alloc-stack`'s premise
-- set (freshness of the callee frame, from `untouched` + the high-water
-- mark, plus the honest `stack-room`), and `c-ret`'s additionally needs
-- the `FlatCorr` field relating the ghost `fret` to the machine stack.
FrameFreeI (instr-ctrl (c-entry _ _)) = ⊥
FrameFreeI (instr-ctrl (c-start _ _)) = ⊥  -- plan 0.107: it reserves the outermost frame
FrameFreeI (instr-room _)           = ⊥  -- D377: the room-check pass adds checks AFTER the image
-- D470/D472: the record's words move no frame; inside the record, as `EmittableI` has them
FrameFreeI (instr-load s _)         = SrcW s
FrameFreeI (instr-store _ p)        = PlaceW p
-- plan 0.123 B.4 α: the four fixed-offset forms are retired — the flat layout
-- reads and writes at `load-at`/`store-at`/`addr-at` offsets, so no emitter
-- produces them
FrameFreeI (instr-ctrl (c-ret _))     = ⊥
-- …and THE CALL joins them (D092): now that it is modelled, it pushes the
-- caller's frame and enters one a slot down (`enter-call`), so it moves the
-- frame stack, the return stack and the pc. Emitted, like the markers — so it
-- leaves this SEMANTIC fence while staying in `EmittableI` below.
FrameFreeI instr-call-closure         = ⊥
-- D245: the direct call moves the frame exactly as the closure call does.
FrameFreeI (instr-ctrl (c-call-fn _)) = ⊥
-- plan 0.159: a push enters a frame of one word and a pop leaves it; the checked call is a direct call
FrameFreeI (instr-ctrl (c-push _)) = ⊥
FrameFreeI (instr-ctrl (c-keep _)) = ⊥
FrameFreeI (instr-ctrl (c-push-at _ _)) = ⊥
FrameFreeI (instr-ctrl (c-pop _)) = ⊥
FrameFreeI (instr-ctrl (c-call-top _)) = ⊥
{-# CATCHALL #-}
FrameFreeI _                         = ⊤

------------------------------------------------------------------------
-- THE EMITTER FENCE, SPLIT OFF (Plan 0.63, 2b).
--
-- `FrameFreeI` was carrying two jobs at once: a SEMANTIC one ("this
-- instruction does not move the frame" — what `flat-same-frames`, the
-- stack-pointer and pointer-bounds inductions consume) and an EMITTER one
-- ("`ir-to-trace` never produces this" — what the correspondence's dispatch
-- consumes). While the closure markers had no producer the two sets
-- coincided, so one predicate served both.
--
-- The flip separates them, and only for the markers: `c-thunk`/`c-ret` are
-- now EMITTED (so they must leave the fence) but they still MOVE THE FRAME
-- (so they must stay ⊥ above — that statement is what makes the frame
-- invariants true). Everything else — the four frame ops, the two fossils,
-- `lea-slot` on the heap-moded path — is unchanged and in both.
--
-- Keeping `FrameFreeI` honest rather than widening it is the whole point: a
-- widened version would claim a marker leaves `frame-slots` alone, which is
-- exactly false.
EmittableI : AbstractInstr → Set
-- D453: the new image takes stack addresses (an area, a structured argument
-- or answer by address); D454 checks every access through one
-- plan 0.107: the program's START is not in any unit — it is the image's
-- header (`ProgramImage.program-image`), at pc 0 only.
EmittableI (instr-ctrl (c-start _ _))  = ⊥
-- (plan 0.146: the new image frees cells, `instr-free-heap`, emittable)
-- D377: the image holds no check of its own; the room-check pass
-- (`RoomChecks.room-checks`) adds them after it, to the lowered image.
EmittableI (instr-room _)            = ⊥
-- D470/D472: the allocator record's words, inside the record (the region's
-- first `rec-size` words, below the frontier)
EmittableI (instr-load s _)          = SrcW s
EmittableI (instr-store _ p)         = PlaceW p
-- plan 0.123 B.4 α: the four fixed-offset forms are retired (no emitter
-- produces them; the flat layout uses the offset forms)
{-# CATCHALL #-}
EmittableI _                         = ⊤

-- …and what may sit ANYWHERE in a program image: a unit's instruction, or the
-- start. The consumers that run over every reachable pc (the frame and
-- pointer inductions, `pcView`) take this; the dispatch, which runs only
-- after the start, takes `EmittableI`.
ImageI : AbstractInstr → Set
ImageI (instr-ctrl (c-start _ _)) = ⊤
{-# CATCHALL #-}
ImageI i                        = EmittableI i

emittable-image : ∀ (i : AbstractInstr) → EmittableI i → ImageI i
emittable-image (instr-load _ _) e = e
emittable-image (instr-store _ _) e = e
emittable-image instr-call-closure e = e
emittable-image instr-save-closure-reg e = e
emittable-image (instr-sigop _) e = e
emittable-image (instr-alloc-heap ar _) e = e
emittable-image (instr-reg-op _) e = e
emittable-image (instr-ctrl (c-label _)) e = e
emittable-image (instr-ctrl (c-jmp _)) e = e
emittable-image (instr-ctrl (c-branch-tag-zero _)) e = e
emittable-image (instr-ctrl (c-call-fn _)) e = e
emittable-image (instr-ctrl (c-ret _)) e = e
emittable-image (instr-ctrl (c-entry _ _)) e = e
emittable-image (instr-ctrl c-leave) e = e
emittable-image (instr-ctrl (c-start _ _)) ()
emittable-image (instr-free-heap _) e = e
emittable-image (instr-room _) e = e
emittable-image (instr-ctrl (c-branch-reg _ _ _)) e = e
emittable-image (instr-free-chain _ _ _) e = e
emittable-image (instr-list _) e = e
emittable-image (instr-ctrl (c-push _)) e = e
emittable-image (instr-ctrl (c-pop _)) e = e
emittable-image (instr-ctrl (c-push-at _ _)) e = e
emittable-image (instr-ctrl (c-keep _)) e = e
emittable-image (instr-ctrl (c-call-top _)) e = e

-- (plan 0.159 P1) WHAT THE ARCH LAYER COVERS of the instructions an image may hold: not a free list a loop holds itself,
-- nor a word pushed but by the push mode (`c-keep`/`c-pop`, a walk's checked `c-push`/`c-push-at`) and its room check `l-room` (plan 0.159 arm 2; their arch
-- steps owed, `Adequacy.ArchCorrectness.FlatCore.PushOwed`). A program with one is owed whole
-- (`VCode.Top.Uncovered`); of a covered program it is what its check says (`VCode.Emit.Vop.VopShape.vopI`).
CoveredI : AbstractInstr → Set
-- (D814: a chain's splice, the head into its last block's link, is any program's that frees a chain)
CoveredI (instr-list (l-link _ w))    = RecW w
CoveredI (instr-list (l-next _ w))    = RecW w
CoveredI (instr-list (l-take _ _))    = ⊥
CoveredI (instr-list (l-give _ _))    = ⊥
CoveredI (instr-list (l-bump _ _))    = ⊥
-- (D834 option a) a push function's cell: popped or bumped under the stack pointer, the limit read where it is left
-- (push-only: `PushZones.pushOnly`)
CoveredI (instr-list (l-bumpt _ _))   = ⊤
CoveredI (instr-list l-fits)          = ⊤
{-# CATCHALL #-}
CoveredI _                            = ⊤

-- (plan 0.159 arm 2) the one list op an image of a covered program holds before the expansion: a push's room asked
-- (no free list read; the chain's splice `l-link` comes at the expansion)
RoomL : ListOp → Set
RoomL (l-room _) = ⊤
-- (D834 option a) …and a push function's cell and its limit
RoomL (l-bumpt _ _) = ⊤
RoomL l-fits        = ⊤
{-# CATCHALL #-}
RoomL _          = ⊥

-- …and the fence is WEAKER, so every consumer that only needs "no fossil"
-- can still be fed a frame-free witness. ENUMERATED on the ⊥ set (the
-- catch-alls do not reduce on a variable).
frame-free-emittable : ∀ (i : AbstractInstr) → FrameFreeI i → EmittableI i
frame-free-emittable (instr-load _ _)        e = e
frame-free-emittable (instr-store _ _)       e = e
frame-free-emittable (instr-ctrl (c-entry _ _)) ()
frame-free-emittable (instr-ctrl (c-start _ _)) ()
frame-free-emittable (instr-free-heap _)       _ = tt
frame-free-emittable (instr-room _)        ()
frame-free-emittable (instr-ctrl (c-call-fn _)) ()
frame-free-emittable (instr-ctrl (c-ret _))     ()
frame-free-emittable (instr-ctrl c-leave)                _ = tt
frame-free-emittable (instr-ctrl (c-label _))            _ = tt
frame-free-emittable (instr-ctrl (c-jmp _))              _ = tt
frame-free-emittable (instr-ctrl (c-branch-tag-zero _))  _ = tt
frame-free-emittable instr-call-closure        _ = tt
frame-free-emittable (instr-sigop _)           _ = tt
frame-free-emittable instr-save-closure-reg    _ = tt
frame-free-emittable (instr-alloc-heap ar _)      _ = tt
frame-free-emittable (instr-reg-op _)          _ = tt
frame-free-emittable (instr-ctrl (c-branch-reg _ _ _)) _ = tt
frame-free-emittable (instr-free-chain _ _ _)      _ = tt
frame-free-emittable (instr-list _)            _ = tt
frame-free-emittable (instr-ctrl (c-push _)) ()
frame-free-emittable (instr-ctrl (c-keep _)) ()
frame-free-emittable (instr-ctrl (c-push-at _ _)) ()
frame-free-emittable (instr-ctrl (c-pop _)) ()
frame-free-emittable (instr-ctrl (c-call-top _)) ()

FrameFreeT : AbstractTrace → Set
FrameFreeT []       = ⊤
FrameFreeT (i ∷ is) = FrameFreeI i × FrameFreeT is

-- Splicing two frame-free traces keeps them frame-free (every emitter clause
-- that concatenates needs this).
frame-free-++ : ∀ t₁ t₂ → FrameFreeT t₁ → FrameFreeT t₂ → FrameFreeT (t₁ ++ t₂)
frame-free-++ []       t₂ ff₁        ff₂ = ff₂
frame-free-++ (i ∷ is) t₂ (fi , ffs) ff₂ = fi , frame-free-++ is t₂ ffs ff₂

-- `FrameFreeT` and `All FrameFreeI` are interchangeable. Both forms are wanted:
-- `All` is a DATATYPE, so its append (`++⁺`) unifies at a splice `t₁ ++ t₂` —
-- which is what an induction over the emitter is made of; `FrameFreeT` is
-- structural.
frame-free-all : ∀ t → FrameFreeT t → All FrameFreeI t
frame-free-all []       ff         = []
frame-free-all (i ∷ is) (fi , ffs) = fi ∷ frame-free-all is ffs

frame-free-nest : ∀ {t} → All FrameFreeI t → FrameFreeT t
frame-free-nest []         = tt
frame-free-nest (fi ∷ ffs) = fi , frame-free-nest ffs

------------------------------------------------------------------------
-- D150: a frame-free execution PRESERVES `next-slot`.
--
-- This is the direct payoff of making `next-slot` construction-time only.
-- Before that change it was false — `instr-alloc-stack` bumped it and
-- `instr-reclaim-to` set it — and the WF handlers papered over the gap by
-- putting `instr-alloc-stack` into traces the compiler never emits, which is
-- what made `trace-is-ir-to-trace` unprovable eleven times over.
--
-- Now no instruction moves `next-slot`. The frame-free premise is not a
-- restriction on real programs; it is how we say "this trace is one the
-- compiler could actually produce".
--
-- What it buys: a WF handler may pass a sub-IR a CONSTRUCTION frontier
-- (`record alloc { next-slot = n + scratch }`) while the runtime threads the
-- unbumped `alloc`, and bridge the two — the use `SMPrimitives`'
-- `exec-abstract-state-next-slot-invariant` was written for and never had.
------------------------------------------------------------------------

module _ {FS : FrameSemantics} where
  open AbstractExec {FS}

  -- The two dispatch helpers that return an ALLOC as well as a state. Both
  -- branches pass `alloc` through untouched, but that does not reduce while
  -- the `Maybe` is a variable, so each needs its two-clause split.
  load-from-slot-alloc : ∀ (mv : Maybe (StoredValue FS)) (s : LocState FS) (alloc : AllocState {FS})
    → next-slot (proj₂ (exec-load-from-slot-with-value mv s alloc)) ≡ next-slot alloc
  load-from-slot-alloc (just _) s alloc = refl
  load-from-slot-alloc nothing  s alloc = refl

  restore-input-alloc : ∀ (mv : Maybe (StoredValue FS)) (s : LocState FS) (alloc : AllocState {FS})
    → next-slot (proj₂ (exec-restore-input-with-value mv s alloc)) ≡ next-slot alloc
  restore-input-alloc (just _) s alloc = refl
  restore-input-alloc nothing  s alloc = refl

  exec-abstract-preserves-next-slot :
    ∀ (i : AbstractInstr) (s : LocState FS) (alloc : AllocState {FS})
    → FrameFreeI i
    → next-slot (proj₂ (exec-abstract i s alloc)) ≡ next-slot alloc
  -- D528: a load or a store leaves the allocator as it is
  exec-abstract-preserves-next-slot (instr-load _ _)          s alloc _ = refl
  exec-abstract-preserves-next-slot (instr-store _ _)         s alloc _ = refl
  exec-abstract-preserves-next-slot (instr-free-heap _)      s alloc _ = refl
  exec-abstract-preserves-next-slot (instr-room _)      s alloc _ = refl
  exec-abstract-preserves-next-slot instr-call-closure       s alloc _ = refl
  exec-abstract-preserves-next-slot (instr-sigop _)          s alloc _ = refl
  exec-abstract-preserves-next-slot instr-save-closure-reg   s alloc _ = refl
  exec-abstract-preserves-next-slot (instr-alloc-heap ar _)     s alloc _ = refl
  exec-abstract-preserves-next-slot (instr-reg-op _)         s alloc _ = refl
  exec-abstract-preserves-next-slot (instr-ctrl _)           s alloc _ = refl
  exec-abstract-preserves-next-slot (instr-list k)           s alloc _ = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ next-slot (λ _ _ _ → refl) k s alloc
  -- D634: the chain free marks blocks freed, nothing else of the allocator
  exec-abstract-preserves-next-slot (instr-free-chain _ cf cl)   s alloc _ =
    Relation.Binary.PropositionalEquality.cong next-slot
      (proj₂ (chain-alloc _ (suc (AllocState.next-heap-ref alloc)) (readReg (LocState.regs s) cf) (readReg (LocState.regs s) cl) s alloc))

  -- …and the trace-level statement, by induction. The `halted` split mirrors
  -- `exec-trace`'s own: a halted state is returned untouched, so `next-slot`
  -- is trivially preserved there.
  exec-trace-preserves-next-slot :
    ∀ (t : AbstractTrace) (s : LocState FS) (alloc : AllocState {FS})
    → FrameFreeT t
    → next-slot (proj₂ (exec-trace t s alloc)) ≡ next-slot alloc
  exec-trace-preserves-next-slot []       s alloc _ = refl
  exec-trace-preserves-next-slot (i ∷ is) s alloc (fi , ffs) with halted s
  ... | true  = refl
  ... | false =
    trans (exec-trace-preserves-next-slot is
             (proj₁ (exec-abstract i s alloc)) (proj₂ (exec-abstract i s alloc)) ffs)
          (exec-abstract-preserves-next-slot i s alloc fi)

  -- The STATE companion. Every clause is `refl`: an instruction's STATE effect reads
  -- `current-frame` or `next-heap-ref`, never `next-slot`, and the record
  -- update preserves both.
  -- state-level twins of the two alloc helpers above
  load-from-slot-state : ∀ (mv : Maybe (StoredValue FS)) (s : LocState FS)
      (a b : AllocState {FS})
    → proj₁ (exec-load-from-slot-with-value mv s a)
      ≡ proj₁ (exec-load-from-slot-with-value mv s b)
  load-from-slot-state (just _) s a b = refl
  load-from-slot-state nothing  s a b = refl

  restore-input-state : ∀ (mv : Maybe (StoredValue FS)) (s : LocState FS)
      (a b : AllocState {FS})
    → proj₁ (exec-restore-input-with-value mv s a)
      ≡ proj₁ (exec-restore-input-with-value mv s b)
  restore-input-state (just _) s a b = refl
  restore-input-state nothing  s a b = refl

  load-from-slot-alloc-full : ∀ (mv : Maybe (StoredValue FS)) (s : LocState FS)
      (alloc : AllocState {FS}) (k : ℕ)
    → proj₂ (exec-load-from-slot-with-value mv s (record alloc { next-slot = k }))
      ≡ record (proj₂ (exec-load-from-slot-with-value mv s alloc)) { next-slot = k }
  load-from-slot-alloc-full (just _) s alloc k = refl
  load-from-slot-alloc-full nothing  s alloc k = refl

  restore-input-alloc-full : ∀ (mv : Maybe (StoredValue FS)) (s : LocState FS)
      (alloc : AllocState {FS}) (k : ℕ)
    → proj₂ (exec-restore-input-with-value mv s (record alloc { next-slot = k }))
      ≡ record (proj₂ (exec-restore-input-with-value mv s alloc)) { next-slot = k }
  restore-input-alloc-full (just _) s alloc k = refl
  restore-input-alloc-full nothing  s alloc k = refl

  -- D454: the frame gate reads the live frames, not `next-slot`
  gate-nsi : ∀ (al : AllocState {FS}) (k n : ℕ) (ml : Maybe (ValueLocation FS))
           → ExecFinal.frame-gate {FS} al n ml ≡ ExecFinal.frame-gate {FS} (record al { next-slot = k }) n ml
  gate-nsi al k n (just (AtStack f j))  = refl
  gate-nsi al k n (just (AtDynamic hl)) = refl
  gate-nsi al k n nothing               = refl

  -- D528: a load's and a store's effect reads `current-frame`, the live frames
  -- (`frame-gate`) or the record, never `next-slot`
  load-src-nsi : ∀ (src : Src) (r : AbstractReg) (s : LocState FS) (alloc : AllocState {FS}) (k : ℕ)
    → load-src src r s alloc ≡ load-src src r s (record alloc { next-slot = k })
  load-src-nsi (s-reg _)          r s alloc k = refl
  load-src-nsi (s-word (p-slot _)) r s alloc k = refl
  load-src-nsi (s-word (p-at r′ j)) r s alloc k =
    Relation.Binary.PropositionalEquality.cong (λ g → ExecFinal.exec-load-at-resolved {FS} j r g s) (gate-nsi alloc k j (sv-as-loc (readReg (LocState.regs s) r′)))
  load-src-nsi (s-word (p-rec _)) r s alloc k = refl
  load-src-nsi (s-addr-slot _)    r s alloc k = refl
  load-src-nsi (s-addr-at _ _)    r s alloc k = refl
  load-src-nsi (s-tag _)          r s alloc k = refl
  load-src-nsi (s-const _ _)      r s alloc k = refl
  load-src-nsi (s-code _)         r s alloc k = refl

  store-place-nsi : ∀ (r : AbstractReg) (pl : Place) (s : LocState FS) (alloc : AllocState {FS}) (k : ℕ)
    → store-place r pl s alloc ≡ store-place r pl s (record alloc { next-slot = k })
  store-place-nsi r (p-slot _)  s alloc k = refl
  store-place-nsi r (p-at r′ j) s alloc k =
    Relation.Binary.PropositionalEquality.cong (λ g → ExecFinal.exec-store-at-resolved {FS} (ExecFinal.live-size alloc) j g (readReg (LocState.regs s) r) s) (gate-nsi alloc k j (sv-as-loc (readReg (LocState.regs s) r′)))
  store-place-nsi r (p-rec _)   s alloc k = refl

  -- (D641: a slot frontier's update keeps the sizes and the marks the chain's walk reads)
  ns-keeps : ∀ k → KeepsMarks (λ a → record a { next-slot = k })
  ns-keeps k = record { km-upd = λ a m → refl ; km-fr = λ a → refl ; km-size = λ a → refl }

  exec-abstract-state-nsi :
    ∀ (i : AbstractInstr) (s : LocState FS) (alloc : AllocState {FS}) (k : ℕ)
    → FrameFreeI i
    → proj₁ (exec-abstract i s alloc)
      ≡ proj₁ (exec-abstract i s (record alloc { next-slot = k }))
  exec-abstract-state-nsi (instr-load src r)      s alloc k _ = Relation.Binary.PropositionalEquality.cong (reg-guard (load-ok? src r s) s) (load-src-nsi src r s alloc k)
  exec-abstract-state-nsi (instr-store r pl)      s alloc k _ = Relation.Binary.PropositionalEquality.cong (reg-guard (store-ok? r pl s) s) (store-place-nsi r pl s alloc k)
  exec-abstract-state-nsi (instr-free-heap _)      s alloc k _ = refl
  exec-abstract-state-nsi (instr-room _)      s alloc k _ = refl
  exec-abstract-state-nsi instr-call-closure       s alloc k _ = refl
  exec-abstract-state-nsi (instr-sigop _)          s alloc k _ = refl
  exec-abstract-state-nsi instr-save-closure-reg   s alloc k _ = refl
  exec-abstract-state-nsi (instr-alloc-heap ar _)     s alloc k _ = refl
  exec-abstract-state-nsi (instr-reg-op _)         s alloc k _ = refl
  exec-abstract-state-nsi (instr-ctrl _)           s alloc k _ = refl
  exec-abstract-state-nsi (instr-list o)           s alloc k _ = Relation.Binary.PropositionalEquality.sym (Relation.Binary.PropositionalEquality.cong proj₁ (Once.CCC.Machine.ListOpKeeps.list-slot o s alloc k))
  exec-abstract-state-nsi (instr-free-chain _ cf cl)   s alloc k _ =
    Relation.Binary.PropositionalEquality.sym
      (chain-state _ (suc (AllocState.next-heap-ref alloc)) (readReg (LocState.regs s) cf) (readReg (LocState.regs s) cl) s
                   alloc (ns-keeps k))

  -- The alloc half: re-threading with a different `next-slot` gives back the
  -- same alloc with that `next-slot`. Needed because the trace induction has to
  -- know the two runs' allocs stay related after each step.
  exec-abstract-alloc-nsi :
    ∀ (i : AbstractInstr) (s : LocState FS) (alloc : AllocState {FS}) (k : ℕ)
    → FrameFreeI i
    → proj₂ (exec-abstract i s (record alloc { next-slot = k }))
      ≡ record (proj₂ (exec-abstract i s alloc)) { next-slot = k }
  exec-abstract-alloc-nsi (instr-load _ _)         s alloc k _ = refl
  exec-abstract-alloc-nsi (instr-store _ _)        s alloc k _ = refl
  exec-abstract-alloc-nsi (instr-free-heap _)      s alloc k _ = refl
  exec-abstract-alloc-nsi (instr-room _)      s alloc k _ = refl
  exec-abstract-alloc-nsi instr-call-closure       s alloc k _ = refl
  exec-abstract-alloc-nsi (instr-sigop _)          s alloc k _ = refl
  exec-abstract-alloc-nsi instr-save-closure-reg   s alloc k _ = refl
  exec-abstract-alloc-nsi (instr-alloc-heap ar _)     s alloc k _ = refl
  exec-abstract-alloc-nsi (instr-reg-op _)         s alloc k _ = refl
  exec-abstract-alloc-nsi (instr-ctrl _)           s alloc k _ = refl
  exec-abstract-alloc-nsi (instr-list o)           s alloc k _ = Relation.Binary.PropositionalEquality.cong proj₂ (Once.CCC.Machine.ListOpKeeps.list-slot o s alloc k)
  exec-abstract-alloc-nsi (instr-free-chain _ cf cl)   s alloc k _ =
    chain-alloc-upd _ (suc (AllocState.next-heap-ref alloc)) (readReg (LocState.regs s) cf) (readReg (LocState.regs s) cl) s
                    alloc (ns-keeps k)

  ------------------------------------------------------------------------
  -- THE BRIDGE. Running a frame-free trace from a construction frontier
  -- (`record alloc { next-slot = k }`) and from the runtime alloc gives the
  -- SAME state, and allocs that differ in `next-slot` and nothing else.
  --
  -- This is what a WF handler needs to dispatch a sub-IR at `n + scratch`
  -- while the runtime threads the unbumped alloc — the use
  -- `SMPrimitives.exec-abstract-state-next-slot-invariant` was written for and
  -- never had, now available at TRACE level, which is where handlers use it.
  ------------------------------------------------------------------------
  exec-trace-nsi :
    ∀ (t : AbstractTrace) (s : LocState FS) (alloc : AllocState {FS}) (k : ℕ)
    → FrameFreeT t
    → (proj₁ (exec-trace t s alloc)
       ≡ proj₁ (exec-trace t s (record alloc { next-slot = k })))
    × (proj₂ (exec-trace t s (record alloc { next-slot = k }))
       ≡ record (proj₂ (exec-trace t s alloc)) { next-slot = k })
  exec-trace-nsi []       s alloc k _ = refl , refl
  exec-trace-nsi (i ∷ is) s alloc k (fi , ffs) with halted s
  ... | true  = refl , refl
  ... | false
    rewrite exec-abstract-state-nsi i s alloc k fi
          | exec-abstract-alloc-nsi i s alloc k fi
    = exec-trace-nsi is (proj₁ (exec-abstract i s (record alloc { next-slot = k })))
                        (proj₂ (exec-abstract i s alloc)) k ffs
