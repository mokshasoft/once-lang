-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.FlatStackSlot   (Plan 0.54 rung D item 2; gutted by 0.63)
--
-- THE LIVE STACK WINDOW ONLY MOVES AT A CALL OR RETURN.
--
-- This module used to be 300 lines. `Registers.stackSlot` was a RUNTIME
-- MIRROR of `%rsp` living in the abstract register file, written by
-- `exec-abstract` at three sites, and proving it constant needed an
-- induction over `exec-abstract` mutual with the nested trace/case/loop
-- walks.
--
-- Plan 0.63 deleted the mirror. The current frame's reserved slot count now
-- lives with the frame stack, as `AllocState.frame-slots`, written by
-- `enter-frame`/`leave-frame` and by nothing else — so `exec-abstract`
-- cannot touch it and every straight-line case is `refl`. What is left is
-- the enumeration itself, kept because `flat-exec-instr`'s catch-all does
-- not reduce for an abstract `i`.
--
-- Consumed by `ConcFlatSim.run-stack-slot`, which makes the window constant
-- along a run and turns `slot-read-in-frame` into arithmetic about the
-- emitter's static budget.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Machine.FlatStackSlot (FS : FrameSemantics) where

open import Once.CCC.Label using (LabelId)

open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (Bool; true; false)
open import Once.Type using (fits-int; fits-float)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

open import Once.CCC.Machine.SMCore
import Once.CCC.Machine.ListOpKeeps
open AllocState using (frame-slots; saved-frames; current-frame; marks)
open LocState using (regs; stackMem)
open AbstractExec {FS}
open import Once.CCC.Machine.FrameFree using (FrameFreeI)
open import Once.CCC.Machine.Flat
open FlatMachine {FS}
open FlatState using (falloc; fret; floc)

------------------------------------------------------------------------
-- "…leaves the frame stack alone". Plan 0.63: THREE equations, not one (D765 continued: four, the current frame too).
--
-- `frame-slots` is the current frame's reservation, `saved-frames` the
-- callers' beside their frames (D084), and `fret` the ghost return-pc stack
-- (step 1). A frame-free step touches NONE of them, and stating that as one
-- record is what lets the segmented-budget invariant carry the whole stack
-- through a run rather than just its top.
------------------------------------------------------------------------
record SameFrames (fs' fs : FlatState) : Set where
  constructor mkSameFrames
  field
    sf-slots : frame-slots  (falloc fs') ≡ frame-slots  (falloc fs)
    sf-saved : saved-frames (falloc fs') ≡ saved-frames (falloc fs)
    sf-ret   : fret fs'                  ≡ fret fs
    -- D765 continued: …and the current frame itself (what the outermost frame
    -- is when it is the only one, `RunWF`'s `OuterEnds`)
    sf-cur   : current-frame (falloc fs') ≡ current-frame (falloc fs)
    -- plan 0.159: …and what entered each frame
    sf-marks : marks (falloc fs') ≡ marks (falloc fs)

sf-refl : ∀ (fs : FlatState) → SameFrames fs fs
sf-refl fs = mkSameFrames refl refl refl refl refl

sf-jump : ∀ (mpc : Maybe ℕ) (fs : FlatState) → SameFrames (do-jump mpc fs) fs
sf-jump (just pc') fs = mkSameFrames refl refl refl refl refl
sf-jump nothing    fs = mkSameFrames refl refl refl refl refl

sf-branch : ∀ (b : Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState)
          → SameFrames (do-branch b m prog fs) fs
sf-branch true  m prog fs = sf-jump (find-label prog m) fs
sf-branch false m prog fs = mkSameFrames refl refl refl refl refl

-- D367: the guarded tag branch and `out-nz`
sf-test : ∀ (mb : Maybe Bool) (m : LabelId) (prog : AbstractTrace) (fs : FlatState)
        → SameFrames (do-branch-test mb m prog fs) fs
sf-test (just b) m prog fs = sf-branch b m prog fs
sf-test nothing  m prog fs = mkSameFrames refl refl refl refl refl

sf-nz : ∀ (v : StoredValue FS) (fs : FlatState) → SameFrames (do-nz v fs) fs
sf-nz (SV-Lit fits-int _)   fs = straight-keeps (λ t → SameFrames t fs) (instr-reg-op out-nz) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
sf-nz (SV-Lit fits-float _) fs = mkSameFrames refl refl refl refl refl
sf-nz (SV-Tag _)            fs = mkSameFrames refl refl refl refl refl
sf-nz (SV-Ptr _)            fs = mkSameFrames refl refl refl refl refl
sf-nz (SV-Code _)           fs = mkSameFrames refl refl refl refl refl

-- the two aux-style slot reads dispatch through a `Maybe`, so they need the
-- split even though both sides are `refl` (a halt is a LocState update)
ss-mv : ∀ (mv : Maybe (StoredValue FS)) (ls : LocState FS) (alloc : AllocState {FS})
      → frame-slots (proj₂ (exec-load-from-slot-with-value mv ls alloc)) ≡ frame-slots alloc
ss-mv (just v) ls alloc = refl
ss-mv nothing  ls alloc = refl

ss-mv-saved : ∀ (mv : Maybe (StoredValue FS)) (ls : LocState FS) (alloc : AllocState {FS})
            → saved-frames (proj₂ (exec-load-from-slot-with-value mv ls alloc)) ≡ saved-frames alloc
ss-mv-saved (just v) ls alloc = refl
ss-mv-saved nothing  ls alloc = refl

ss-mv-ri : ∀ (mv : Maybe (StoredValue FS)) (ls : LocState FS) (alloc : AllocState {FS})
         → frame-slots (proj₂ (exec-restore-input-with-value mv ls alloc)) ≡ frame-slots alloc
ss-mv-ri (just v) ls alloc = refl
ss-mv-ri nothing  ls alloc = refl

ss-mv-ri-saved : ∀ (mv : Maybe (StoredValue FS)) (ls : LocState FS) (alloc : AllocState {FS})
               → saved-frames (proj₂ (exec-restore-input-with-value mv ls alloc)) ≡ saved-frames alloc
ss-mv-ri-saved (just v) ls alloc = refl
ss-mv-ri-saved nothing  ls alloc = refl

-- NB the closure markers are the one place the frame stack legitimately MOVES
-- (`c-thunk` pushes the caller's frame and reserves the callee's, `c-ret` pops
-- both, and `instr-call-closure` will push the return pc). All three are
-- excluded here by `FrameFreeI`; giving them their real correspondence is what
-- lands with their producer.

------------------------------------------------------------------------
-- Lifted to the FLAT machine. Control moves `fpc`/`halted` only; the
-- straight-line cases thread `exec-abstract`, which cannot reach the frame
-- fields — so each is `refl`. The frame-moving instructions and the closure
-- markers are `⊥`-elim (exactly what `FrameFreeI` excludes).
------------------------------------------------------------------------
flat-same-frames : ∀ (i : AbstractInstr) (prog : AbstractTrace) (fs : FlatState)
                 → FrameFreeI i
                 → SameFrames (flat-exec-instr i prog fs) fs
flat-same-frames (instr-load src r) prog fs ff = straight-keeps (λ t → SameFrames t fs) (instr-load src r) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-store r pl) prog fs ff = straight-keeps (λ t → SameFrames t fs) (instr-store r pl) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-ctrl (c-label m))               prog fs ff = mkSameFrames refl refl refl refl refl
flat-same-frames (instr-ctrl c-leave)                   prog fs ff = mkSameFrames refl refl refl refl refl
flat-same-frames (instr-ctrl (c-thunk m b))             prog fs ()
flat-same-frames (instr-ctrl (c-ret b))                 prog fs ()
flat-same-frames (instr-ctrl (c-jmp m))                 prog fs ff = sf-jump (find-label prog m) fs
flat-same-frames (instr-ctrl (c-branch-tag-zero m))     prog fs ff =
  sf-test (tag-test (flat-read-tag (falloc fs) (floc fs))) m prog fs
flat-same-frames (instr-free-heap n) prog fs ff =
  straight-keeps (λ t → SameFrames t fs) (instr-free-heap n) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-room n) prog fs ff = mkSameFrames refl refl refl refl refl
-- D092: the call MOVES the frame stack (it pushes the caller's frame and the
-- return pc), so it left `FrameFreeI` — the route is absurd like the markers'.
flat-same-frames instr-call-closure       prog fs ()
flat-same-frames (instr-sigop si)         prog fs ff = mkSameFrames refl refl refl refl refl
flat-same-frames instr-save-closure-reg   prog fs ff = save-keeps (λ t → SameFrames t fs) (regRd (floc fs) Input1) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-alloc-heap ar k)     prog fs ff =
  straight-keeps (λ t → SameFrames t fs) (instr-alloc-heap ar k) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-reg-op out-nz)    prog fs ff = sf-nz (readReg (regs (floc fs)) Output) fs
flat-same-frames (instr-reg-op out-z) prog fs ff =
  straight-keeps (λ t → SameFrames t fs) (instr-reg-op out-z) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-reg-op (r-dead d₀)) prog fs ff =
  straight-keeps (λ t → SameFrames t fs) (instr-reg-op (r-dead d₀)) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-reg-op (r-sigop si as d)) prog fs ff =
  straight-keeps (λ t → SameFrames t fs) (instr-reg-op (r-sigop si as d)) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-ctrl (c-branch-reg r z m)) prog fs ff =
  sf-test (polar z (reg-test (falloc fs) (floc fs) r)) m prog fs
flat-same-frames (instr-reg-op (r-bit d₀)) prog fs ff =
  straight-keeps (λ t → SameFrames t fs) (instr-reg-op (r-bit d₀)) fs (mkSameFrames refl refl refl refl refl) (mkSameFrames refl refl refl refl refl)
flat-same-frames (instr-list k) prog fs ff =
  straight-keeps (λ t → SameFrames t fs) (instr-list k) fs
    (mkSameFrames (cong frame-slots ca) (cong saved-frames ca) refl (cong current-frame ca) (cong marks ca)) (mkSameFrames refl refl refl refl refl)
  where
    -- the frames of the allocator, kept (the rest of it set to the old one's)
    ca = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ (λ a → record (falloc fs) { current-frame = current-frame a ; frame-slots = frame-slots a ; saved-frames = saved-frames a ; marks = marks a })
           (λ _ _ _ → refl) k (floc fs) (falloc fs)
-- D633: the chain free marks blocks freed alone
flat-same-frames (instr-free-chain n cf cl) prog fs ff =
  straight-keeps (λ t → SameFrames t fs) (instr-free-chain n cf cl) fs
    (mkSameFrames (cong frame-slots ca) (cong saved-frames ca) refl (cong current-frame ca) (cong marks ca)) (mkSameFrames refl refl refl refl refl)
  where
    ca = proj₂ (chain-alloc _ (suc (AllocState.next-heap-ref (falloc fs))) (readReg (regs (floc fs)) cf) (readReg (regs (floc fs)) cl) (floc fs) (falloc fs))

-- (`flat-stack-slot`, the single-field projection, is GONE: `SegWF` carries the
-- whole frame stack now, so every consumer wants `flat-same-frames` itself.)
