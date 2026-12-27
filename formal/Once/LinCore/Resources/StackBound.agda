-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Resources.StackBound (was `StackBound`, T4b) — plan 0.157 S2 step 8 (D514): ★ THE STACK NEVER
-- SLOWLY GROWS, on the flat run of any program with SEGMENTS.
--
-- A program's code is cut into segments by its OPENERS (`c-entry`, `c-start`):
-- each reserves its budget, and the code after it, up to the next opener, runs
-- in that frame. `F prog p`, the frame a state at `p` holds, is static: 0 at an
-- opener (a call enters an empty frame; the opener reserves), else the budget
-- of the last opener before `p` (`G`). The invariant (`Inv`): the current frame
-- is `F` of the pc, every saved frame `F` of its pending return. Every flat
-- instruction keeps it or halts the run (a fault halts), given four facts of
-- the program (`Seg`): the start is at 0 only; nothing falls into an entry; a
-- jump or a branch lands where `G` is the jump's; no instruction moves a frame.
-- So the stack in use is a function of where the run is, never of how long it
-- has run (`Implementation.BoundedStack`, assembled in `Certified`).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Footprint using (ctrl-of; FpView; fpView; fv-ctrl; fv-alloc; fv-free; fv-chain; fv-room; fv-other)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.CCC.Machine.ListOpKeeps
open import Once.CCC.Machine.SMPrimitives using (module InstrPrimitives)

module Once.LinCore.Resources.StackBound {FS : FrameSemantics} where

open import Once.CCC.Codegen.RoomChecksFacts (FrameSemantics.fs-rooms FS) using (module NoFall)

open FlatMachine {FS}
open FlatState using (floc; falloc; fpc; fret)
open AllocState using (frame-slots; saved-frames; marks)
open LocState using (halted)
open AbstractExec {FS} using (exec-abstract; exec-load-from-slot-with-value; exec-restore-input-with-value)
open InstrPrimitives {FS} using (exec-abstract-preserves-saved)
open NoFall {FS} using (FF; leaves?)

------------------------------------------------------------------------
-- 1. A straight instruction keeps the frame's size
------------------------------------------------------------------------

private
  lfs-slots : ∀ (mv : Maybe (StoredValue FS)) s (a : AllocState {FS})
            → frame-slots (proj₂ (exec-load-from-slot-with-value mv s a)) ≡ frame-slots a
  lfs-slots (just _) s a = refl
  lfs-slots nothing  s a = refl

  ri-slots : ∀ (mv : Maybe (StoredValue FS)) s (a : AllocState {FS})
           → frame-slots (proj₂ (exec-restore-input-with-value mv s a)) ≡ frame-slots a
  ri-slots (just _) s a = refl
  ri-slots nothing  s a = refl

slots-ea : ∀ (i : AbstractInstr) s (a : AllocState {FS}) → frame-slots (proj₂ (exec-abstract i s a)) ≡ frame-slots a
slots-ea (instr-load _ _) s a = refl
slots-ea (instr-store _ _) s a = refl
slots-ea instr-call-closure s a = refl
slots-ea (instr-sigop si) s a = refl
slots-ea instr-save-closure-reg s a = refl
slots-ea (instr-alloc-heap ar n) s a = refl
slots-ea (instr-reg-op r) s a = refl
slots-ea (instr-ctrl c) s a = refl
slots-ea (instr-free-heap n) s a = refl
-- D633: the chain free marks blocks freed alone
slots-ea (instr-free-chain n f l) s a =
  cong frame-slots (proj₂ (AbstractExec.chain-alloc {FS} _ (suc (AllocState.next-heap-ref a)) (readReg (LocState.regs s) f) (readReg (LocState.regs s) l) s a))
slots-ea (instr-room k) s a = refl
slots-ea (instr-list k) s a = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ frame-slots (λ _ _ _ → refl) k s a

-- (D915) …and what entered each frame
marks-ea : ∀ (i : AbstractInstr) s (a : AllocState {FS}) → marks (proj₂ (exec-abstract i s a)) ≡ marks a
marks-ea (instr-load _ _) s a = refl
marks-ea (instr-store _ _) s a = refl
marks-ea instr-call-closure s a = refl
marks-ea (instr-sigop si) s a = refl
marks-ea instr-save-closure-reg s a = refl
marks-ea (instr-alloc-heap ar n) s a = refl
marks-ea (instr-reg-op r) s a = refl
marks-ea (instr-ctrl c) s a = refl
marks-ea (instr-free-heap n) s a = refl
marks-ea (instr-free-chain n f l) s a =
  cong marks (proj₂ (AbstractExec.chain-alloc {FS} _ (suc (AllocState.next-heap-ref a)) (readReg (LocState.regs s) f) (readReg (LocState.regs s) l) s a))
marks-ea (instr-room k) s a = refl
marks-ea (instr-list k) s a = Once.CCC.Machine.ListOpKeeps.list-keepsᵃ marks (λ _ _ _ → refl) k s a

------------------------------------------------------------------------
-- 2. The segments: the frame a point holds
------------------------------------------------------------------------

-- the budget an instruction OPENS a segment with
opensC : FlatCtrl → Maybe ℕ
opensC (c-entry _ b) = just b
opensC (c-start b _) = just b
{-# CATCHALL #-}
opensC _             = nothing

-- D528: a function of the instruction's control op (its footprint)
opens-at : Maybe FlatCtrl → Maybe ℕ
opens-at (just c) = opensC c
opens-at nothing  = nothing

opens : AbstractInstr → Maybe ℕ
opens i = opens-at (ctrl-of i)

opm : Maybe AbstractInstr → Maybe ℕ
opm nothing  = nothing
opm (just i) = opens i

-- an instruction that does not fall through (a jump, a return, the leave:
-- `RoomChecksFacts.NoFall`'s)
stops : AbstractInstr → Bool
stops = leaves?

pickB : Maybe ℕ → ℕ → ℕ
pickB (just b) _ = b
pickB nothing  g = g

zap : Maybe ℕ → ℕ → ℕ
zap (just _) _ = 0
zap nothing  g = g

-- the budget of the last opener strictly before `p`, `g` if none
Gf : ℕ → AbstractTrace → ℕ → ℕ
Gf g prog zero    = g
Gf g prog (suc p) = pickB (opm (fetch prog p)) (Gf g prog p)

G : AbstractTrace → ℕ → ℕ
G = Gf 0

-- ★ the frame a state at `p` holds: 0 at an opener, else its segment's budget
F : AbstractTrace → ℕ → ℕ
F prog p = zap (opm (fetch prog p)) (G prog p)


private
  zap-n : ∀ {m : Maybe ℕ} (g : ℕ) → m ≡ nothing → zap m g ≡ g
  zap-n g refl = refl

  pickB-n : ∀ {m : Maybe ℕ} (g : ℕ) → m ≡ nothing → pickB m g ≡ g
  pickB-n g refl = refl

  zap0 : ∀ (m : Maybe ℕ) → zap m 0 ≡ 0
  zap0 (just _) = refl
  zap0 nothing  = refl

  t≢f : true ≡ false → ⊥
  t≢f ()

  suc-inj : ∀ {a b : ℕ} → suc a ≡ suc b → a ≡ b
  suc-inj refl = refl

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

------------------------------------------------------------------------
-- 3. What the program owes: its segments
------------------------------------------------------------------------

record Seg (prog : AbstractTrace) : Set where
  field
    -- the start is at 0 only
    start0  : ∀ p b r → fetch prog p ≡ just (instr-ctrl (c-start b r)) → p ≡ 0
    -- nothing falls into an entry (`RoomChecksFacts.NoFall.FF`: what the room-checks
    -- pass keeps of `Emitted.em-guard`)
    guard   : FF prog
    -- a jump or a branch lands in its own segment
    jumps   : ∀ p n t → fetch prog p ≡ just (instr-ctrl (c-jmp n)) → find-label prog n ≡ just t → G prog t ≡ G prog p
    branches : ∀ p n t → fetch prog p ≡ just (instr-ctrl (c-branch-tag-zero n)) → find-label prog n ≡ just t → G prog t ≡ G prog p
    -- D629: …and a register's branch
    branchesR : ∀ p r z n t → fetch prog p ≡ just (instr-ctrl (c-branch-reg r z n)) → find-label prog n ≡ just t → G prog t ≡ G prog p
    -- no instruction moves a frame (`FrameFree.EmittableI`)

------------------------------------------------------------------------
-- 4. The invariant, and every instruction keeps it
------------------------------------------------------------------------

-- a point no segment opens at
NotOpen : AbstractTrace → ℕ → Set
NotOpen prog p = opm (fetch prog p) ≡ nothing

-- D915: the frames, top first, with what entered each: the active calls' frames, each `F` of its point (the current
-- call's the pc, a caller's its pending return), each with the words that call pushed above it (a frame of one slot,
-- never at an opener: an entry's frame is a call's)
data Frames (prog : AbstractTrace) : ℕ → List ℕ → List ℕ → List Bool → Set where
  fr-outer  : ∀ {p n ms} → n ≡ F prog p → Frames prog p [] (n ∷ []) ms
  fr-pushed : ∀ {p rs n ns ms} → NotOpen prog p → n ≡ 1 → Frames prog p rs ns ms → Frames prog p rs (n ∷ ns) (false ∷ ms)
  fr-called : ∀ {p r rs n ns ms} → n ≡ F prog p → Frames prog r rs ns ms → Frames prog p (r ∷ rs) (n ∷ ns) (true ∷ ms)

-- the frames' sizes, the current first
slotsOf : AllocState {FS} → List ℕ
slotsOf a = frame-slots a ∷ map proj₂ (saved-frames a)

Inv : AbstractTrace → FlatState → Set
Inv prog fs = Frames prog (fpc fs) (fret fs) (slotsOf (falloc fs)) (marks (falloc fs))

-- a state is good when halted, or the invariant holds
Good : AbstractTrace → FlatState → Set
Good prog fs = halted (floc fs) ≡ true ⊎ Inv prog fs

-- the frames at another point of the same budget, not an opener
move : ∀ {prog p q rs ns ms} → NotOpen prog q → F prog q ≡ F prog p → Frames prog p rs ns ms → Frames prog q rs ns ms
move nq e (fr-outer x)      = fr-outer (trans x (sym e))
move nq e (fr-pushed _ o f) = fr-pushed nq o (move nq e f)
move nq e (fr-called x f)   = fr-called (trans x (sym e)) f

-- the frames of an allocator that keeps the sizes, the saved frames and the marks
keepA : ∀ {prog q rs} (a a′ : AllocState {FS}) → frame-slots a′ ≡ frame-slots a → saved-frames a′ ≡ saved-frames a
      → marks a′ ≡ marks a → Frames prog q rs (slotsOf a) (marks a) → Frames prog q rs (slotsOf a′) (marks a′)
keepA {prog} {q} {rs} a a′ es ev em f =
  subst₂ (Frames prog q rs) (sym (cong₂ _∷_ es (cong (map proj₂) ev))) (sym em) f

private
  no-frames : ∀ {prog p rs ms} → Frames prog p rs [] ms → ⊥
  no-frames ()

  and3 : ∀ (x y z : Bool) → (x ∧ y ∧ z) ≡ true → z ≡ true
  and3 true  true  z e  = e
  and3 true  false z ()
  and3 false y     z ()

  nothing≢just : ∀ {A : Set} {a : A} → nothing ≡ just a → ⊥
  nothing≢just ()

module Steps (prog : AbstractTrace) (S : Seg prog) where
  open Seg S

  -- after an instruction that falls through, no segment opens
  next-closed : ∀ p i → fetch prog p ≡ just i → stops i ≡ false → opm (fetch prog (suc p)) ≡ nothing
  next-closed p i fe ns = go (fetch prog (suc p)) refl
    where
      viewC : ∀ c → fetch prog (suc p) ≡ just (instr-ctrl c) → opensC c ≡ nothing
      viewC (c-entry ℓ bb) e =
        let (y , fy , ly) = guard p (instr-ctrl (c-entry ℓ bb)) e refl
        in ⊥-elim (t≢f (trans (sym ly) (trans (cong stops (just-inj (trans (sym fy) fe))) ns)))
      viewC (c-start b r)  e = ⊥-elim (suc≢0 (start0 (suc p) b r e))
        where suc≢0 : suc p ≡ 0 → ⊥
              suc≢0 ()
      viewC (c-label _)           e = refl
      viewC (c-jmp _)             e = refl
      viewC (c-branch-tag-zero _) e = refl
      viewC (c-branch-reg _ _ _)  e = refl
      viewC (c-ret _)             e = refl
      viewC (c-call-fn _)         e = refl
      viewC c-leave               e = refl
      viewC (c-push _)            e = refl
      viewC (c-pop _)             e = refl
      viewC (c-push-at _ _)       e = refl
      viewC (c-keep _)            e = refl
      viewC (c-call-top _)        e = refl

      view : ∀ j → FpView j → fetch prog (suc p) ≡ just j → opens j ≡ nothing
      view _ (fv-ctrl c)        e = viewC c e
      view _ (fv-alloc _ _)     e = refl
      view _ (fv-free _)        e = refl
      view _ (fv-chain _ _ _)   e = refl
      view _ (fv-room _)        e = refl
      view _ (fv-other ct _ _)  e = cong opens-at ct

      go : ∀ m → fetch prog (suc p) ≡ m → opm m ≡ nothing
      go nothing  e = refl
      go (just j) e = view j (fpView j) e

  -- a fall-through keeps the frame
  fall : ∀ p i → fetch prog p ≡ just i → opens i ≡ nothing → stops i ≡ false → F prog (suc p) ≡ F prog p
  fall p i fe on ns =
    trans (zap-n (G prog (suc p)) (next-closed p i fe ns))
          (trans (pickB-n (G prog p) at) (sym (zap-n (G prog p) at)))
    where at : opm (fetch prog p) ≡ nothing
          at = trans (cong opm fe) on

  -- past an opener, its budget
  opened : ∀ p i b → fetch prog p ≡ just i → opens i ≡ just b → stops i ≡ false → F prog (suc p) ≡ b
  opened p i b fe ob ns =
    trans (zap-n (G prog (suc p)) (next-closed p i fe ns)) (cong (λ m → pickB m (G prog p)) (trans (cong opm fe) ob))

  -- at a label, its segment's budget
  at-label : ∀ t n → fetch prog t ≡ just (instr-ctrl (c-label n)) → F prog t ≡ G prog t
  at-label t n fe = zap-n (G prog t) (cong opm fe)

  -- at a jump, its segment's budget
  at-plain : ∀ p i → fetch prog p ≡ just i → opens i ≡ nothing → F prog p ≡ G prog p
  at-plain p i fe on = zap-n (G prog p) (trans (cong opm fe) on)

  -- past a fall-through, not an opener
  nc : ∀ p i → fetch prog p ≡ just i → stops i ≡ false → NotOpen prog (suc p)
  nc = next-closed

  -- the pc moves on to the next instruction, the frames as they are
  on : ∀ fs i → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing → stops i ≡ false
     → Frames prog (suc (fpc fs)) (fret fs) (slotsOf (falloc fs)) (marks (falloc fs))
  on fs i I fe op ns = move (nc (fpc fs) i fe ns) (fall (fpc fs) i fe op ns) I

  -- a straight instruction, its step or its fault
  straight : ∀ i fs → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing → stops i ≡ false
           → Good prog (flat-step-straight i fs)
  straight i fs I fe op ns =
    straight-keeps (Good prog) i fs
      (inj₂ (keepA (falloc fs) (proj₂ (exec-abstract i (floc fs) (falloc fs)))
                   (slots-ea i (floc fs) (falloc fs)) (exec-abstract-preserves-saved i (floc fs) (falloc fs))
                   (marks-ea i (floc fs) (falloc fs)) (on fs i I fe op ns)))
      (inj₁ refl)

  -- the pc moves on, nothing else
  next : ∀ i fs → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing → stops i ≡ false
       → Inv prog (record fs { fpc = suc (fpc fs) })
  next i fs I fe op ns = on fs i I fe op ns

  -- a jump to `mt`, the label `n`'s
  jump : ∀ fs i n (mt : Maybe ℕ) → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing
       → find-label prog n ≡ mt → (∀ t → find-label prog n ≡ just t → G prog t ≡ G prog (fpc fs))
       → Good prog (do-jump mt fs)
  jump fs i n nothing  I fe op e hj = inj₁ refl
  jump fs i n (just t) I fe op e hj =
    let fl = find-label-sound prog n t e
    in inj₂ (move (cong opm fl)
                  (trans (at-label t n fl) (trans (hj t e) (sym (at-plain (fpc fs) i fe op)))) I)

  -- a call lands on an entry `j`: an empty frame entered by a call, the caller's below, owed the next point
  enter : ∀ i fs j → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing → stops i ≡ false
        → (Σ EntryId λ ℓ → Σ ℕ λ b → fetch prog j ≡ just (instr-ctrl (c-entry ℓ b)))
        → Good prog (do-call-at (just j) fs)
  enter i fs j I fe op ns (ℓ , b , fj) =
    inj₂ (fr-called (sym (cong (λ m → zap (opm m) (G prog j)) fj)) (on fs i I fe op ns))

  -- a direct call (also with words pushed: `c-call-top`)
  call-fn : ∀ fs f c (mj : Maybe ℕ) → Inv prog fs → fetch prog (fpc fs) ≡ just (instr-ctrl c)
          → opensC c ≡ nothing → stops (instr-ctrl c) ≡ false
          → find-fn prog f ≡ mj → Good prog (do-call-at mj fs)
  call-fn fs f c nothing  I fe op ns e = inj₁ refl
  call-fn fs f c (just j) I fe op ns e =
    enter (instr-ctrl c) fs j I fe op ns
      (let (b , fj) = find-entry-sound prog (e-fn f) j e in e-fn f , b , fj)

  -- a closure call
  call-clo : ∀ fs → Inv prog fs → fetch prog (fpc fs) ≡ just instr-call-closure → Good prog (do-call prog fs)
  call-clo fs I fe = go (callView prog fs)
    where
      go : CallPost prog fs → Good prog (do-call prog fs)
      go (cp-fault e) = subst (Good prog) (sym e) (inj₁ refl)
      go (cp-enter ℓ j hl ce he fq e) =
        subst (Good prog) (sym e)
          (enter instr-call-closure fs j I fe refl refl
             (let (b , fj) = find-thunk-sound prog ℓ j fq in e-thunk ℓ , b , fj))

  -- the frames under a call's, by the gate's mark
  under-call : ∀ {q r rs n ns ms} → Frames prog q (r ∷ rs) (n ∷ ns) ms → by-call ms ≡ true
             → Frames prog r rs ns (under ms)
  under-call (fr-pushed _ _ _) ()
  under-call (fr-called _ f) e = f

  -- the frames under a pushed word's, by the gate's mark
  under-push : ∀ {q rs n s ns ms} → Frames prog q rs (n ∷ s ∷ ns) (false ∷ ms) → Frames prog q rs (s ∷ ns) ms
  under-push (fr-pushed _ _ f) = f

  -- the allocator a frame left: the saved ones' sizes, the marks under
  left : ∀ {q rs} (a : AllocState {FS}) (sv : List _) → saved-frames a ≡ sv
       → Frames prog q rs (map proj₂ sv) (under (marks a)) → Frames prog q rs (slotsOf (leave-frame a)) (marks (leave-frame a))
  left a []              esv f = ⊥-elim (no-frames f)
  left {q} {rs} a ((f₀ , s₀) ∷ frs) esv f =
    subst₂ (Frames prog q rs)
      (sym (cong₂ _∷_ (leave-frame-slots-∷ a f₀ s₀ frs esv) (cong (map proj₂) (leave-frame-saved-∷ a f₀ s₀ frs esv))))
      (sym (cong (λ l → marks (leave-frame-aux l a)) esv)) f

  -- a return: the caller's frames back, at its pending return
  ret : ∀ fs b → Inv prog fs → Good prog (do-ret b (fret fs) fs)
  ret fs b I = go (retView b fs)
    where
      go : RetPost b fs → Good prog (do-ret b (fret fs) fs)
      go (rp-fault e) = subst (Good prog) (sym e) (inj₁ refl)
      go (rp-ret p ps e be _ eq) =
        subst (Good prog) (sym eq)
          (inj₂ (left (falloc fs) (saved-frames (falloc fs)) refl
                   (under-call (subst (λ r → Frames prog (fpc fs) r (slotsOf (falloc fs)) (marks (falloc fs))) e I) be)))

  -- an opener reserves its budget: the frame in force is a call's (a pushed word is never at an opener)
  reopen : ∀ {p q rs n ns ms} b → (NotOpen prog p → ⊥) → b ≡ F prog q → Frames prog p rs (n ∷ ns) ms → Frames prog q rs (b ∷ ns) ms
  reopen b no e (fr-outer _)        = fr-outer e
  reopen b no e (fr-pushed nop _ _) = ⊥-elim (no nop)
  reopen b no e (fr-called _ f)     = fr-called e f

  open-at : ∀ fs i b → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ just b → stops i ≡ false
          → Good prog (do-thunk b fs)
  open-at fs i b I fe ob ns =
    inj₂ (reopen b (λ nop → nothing≢just (trans (sym nop) (trans (cong opm fe) ob))) (sym (opened (fpc fs) i b fe ob ns)) I)

  -- a word pushed (or not, at a null), or a fault
  push : ∀ fs i (t : Maybe Bool) (w : Maybe (StoredValue FS)) → Inv prog fs → fetch prog (fpc fs) ≡ just i
       → opens i ≡ nothing → stops i ≡ false → Good prog (push-if t w fs)
  push fs i (just true)  w        I fe op ns = inj₂ (on fs i I fe op ns)
  push fs i (just false) (just v) I fe op ns = inj₂ (fr-pushed (nc (fpc fs) i fe ns) refl (on fs i I fe op ns))
  push fs i (just false) nothing  I fe op ns = inj₁ refl
  push fs i nothing      w        I fe op ns = inj₁ refl

  -- a pop: of a pushed word's frame (the gate), the frames under it
  pop-land : ∀ fs i r (sv : List _) (ms : List Bool) → saved-frames (falloc fs) ≡ sv → marks (falloc fs) ≡ ms
           → by-push sv ms ≡ true → Inv prog fs → fetch prog (fpc fs) ≡ just i → stops i ≡ false → opens i ≡ nothing
           → Good prog (pop-at true r fs)
  pop-land fs i r [] ms esv em () I fe ns op
  pop-land fs i r (_ ∷ _) [] esv em () I fe ns op
  pop-land fs i r (_ ∷ _) (true ∷ _) esv em () I fe ns op
  pop-land fs i r ((f₀ , s₀) ∷ frs) (false ∷ ms) esv em bp I fe ns op =
    inj₂ (left (falloc fs) ((f₀ , s₀) ∷ frs) esv
            (subst (λ m → Frames prog (suc (fpc fs)) (fret fs) (s₀ ∷ map proj₂ frs) m) (sym (cong under em))
               (under-push (subst₂ (Frames prog (suc (fpc fs)) (fret fs))
                                    (cong (λ l → frame-slots (falloc fs) ∷ map proj₂ l) esv) em (on fs i I fe op ns)))))

  pop : ∀ fs i r (g : Bool) → pop-ok r (falloc fs) ≡ g → Inv prog fs → fetch prog (fpc fs) ≡ just i
      → stops i ≡ false → opens i ≡ nothing → Good prog (pop-at g r fs)
  pop fs i r false eg I fe ns op = inj₁ refl
  pop fs i r true  eg I fe ns op =
    pop-land fs i r (saved-frames (falloc fs)) (marks (falloc fs)) refl refl
      (and3 (regIn FS r) (frame-slots (falloc fs) ≡ᵇ 1) (by-push (saved-frames (falloc fs)) (marks (falloc fs))) eg)
      I fe ns op

  -- the word as a tag: the straight step, or a fault
  nz : ∀ fs (v : StoredValue FS) → Inv prog fs → fetch prog (fpc fs) ≡ just (instr-reg-op out-nz) → Good prog (do-nz v fs)
  nz fs (SV-Lit fits-int _)   I fe = straight (instr-reg-op out-nz) fs I fe refl refl
  nz fs (SV-Lit fits-float _) I fe = inj₁ refl
  nz fs (SV-Tag _)            I fe = inj₁ refl
  nz fs (SV-Ptr _)            I fe = inj₁ refl
  nz fs (SV-Code _)           I fe = inj₁ refl

  -- the tag branch: on, a jump; off, the next instruction; no answer, a fault
  br-tag : ∀ fs n (mb : Maybe Bool) → Inv prog fs → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero n))
         → Good prog (do-branch-test mb n prog fs)
  br-tag fs n nothing      I fe = inj₁ refl
  br-tag fs n (just false) I fe = inj₂ (next (instr-ctrl (c-branch-tag-zero n)) fs I fe refl refl)
  br-tag fs n (just true)  I fe =
    jump fs (instr-ctrl (c-branch-tag-zero n)) n (find-label prog n) I fe refl refl (λ t e → branches (fpc fs) n t fe e)

  br-reg : ∀ fs r z n (mb : Maybe Bool) → Inv prog fs → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg r z n))
         → Good prog (do-branch-test mb n prog fs)
  br-reg fs r z n nothing      I fe = inj₁ refl
  br-reg fs r z n (just false) I fe = inj₂ (next (instr-ctrl (c-branch-reg r z n)) fs I fe refl refl)
  br-reg fs r z n (just true)  I fe =
    jump fs (instr-ctrl (c-branch-reg r z n)) n (find-label prog n) I fe refl refl (λ t e → branchesR (fpc fs) r z n t fe e)

  -- ★ ONE STEP: every instruction keeps the invariant, or halts the run
  step : ∀ i fs → Inv prog fs → fetch prog (fpc fs) ≡ just i → Good prog (flat-exec-instr i prog fs)
  step (instr-load src r) fs I fe = straight (instr-load src r) fs I fe refl refl
  step (instr-store r p) fs I fe = straight (instr-store r p) fs I fe refl refl
  step instr-call-closure       fs I fe = call-clo fs I fe
  step (instr-sigop si)         fs I fe = straight (instr-sigop si) fs I fe refl refl
  step instr-save-closure-reg   fs I fe =
    save-keeps (Good prog) (regRd (floc fs) Input1) fs (inj₂ (on fs instr-save-closure-reg I fe refl refl)) (inj₁ refl)
  step (instr-alloc-heap ar n)     fs I fe = straight (instr-alloc-heap ar n) fs I fe refl refl
  step (instr-reg-op out-nz)    fs I fe = nz fs (readReg (LocState.regs (floc fs)) Output) I fe
  step (instr-reg-op out-z)     fs I fe = straight (instr-reg-op out-z) fs I fe refl refl
  step (instr-reg-op (r-dead d)) fs I fe = straight (instr-reg-op (r-dead d)) fs I fe refl refl
  step (instr-reg-op (r-bit d)) fs I fe = straight (instr-reg-op (r-bit d)) fs I fe refl refl
  step (instr-free-heap n)      fs I fe = straight (instr-free-heap n) fs I fe refl refl
  step (instr-free-chain n f l) fs I fe = straight (instr-free-chain n f l) fs I fe refl refl
  step (instr-reg-op (r-sigop si as d)) fs I fe = straight (instr-reg-op (r-sigop si as d)) fs I fe refl refl
  step (instr-ctrl (c-branch-reg r z n)) fs I fe =
    br-reg fs r z n (polar z (reg-test (falloc fs) (floc fs) r)) I fe
  step (instr-room k)           fs I fe = straight (instr-room k) fs I fe refl refl
  step (instr-list k)           fs I fe = straight (instr-list k) fs I fe refl refl
  step (instr-ctrl (c-label n)) fs I fe = inj₂ (next (instr-ctrl (c-label n)) fs I fe refl refl)
  step (instr-ctrl (c-jmp n))   fs I fe =
    jump fs (instr-ctrl (c-jmp n)) n (find-label prog n) I fe refl refl (λ t e → jumps (fpc fs) n t fe e)
  step (instr-ctrl (c-branch-tag-zero n)) fs I fe = br-tag fs n (tag-test (flat-read-tag (falloc fs) (floc fs))) I fe
  step (instr-ctrl (c-entry ℓ b)) fs I fe = open-at fs (instr-ctrl (c-entry ℓ b)) b I fe refl refl
  step (instr-ctrl (c-ret b))   fs I fe = ret fs b I
  step (instr-ctrl (c-call-fn f)) fs I fe = call-fn fs f (c-call-fn f) (find-fn prog f) I fe refl refl refl
  step (instr-ctrl (c-call-top f)) fs I fe = call-fn fs f (c-call-top f) (find-fn prog f) I fe refl refl refl
  step (instr-ctrl (c-start b r)) fs I fe = open-at fs (instr-ctrl (c-start b r)) b I fe refl refl
  step (instr-ctrl c-leave)     fs I fe = inj₁ refl
  step (instr-ctrl (c-push r))  fs I fe =
    push fs (instr-ctrl (c-push r)) (just false) (opndWord (floc fs) (ro-reg r)) I fe refl refl
  step (instr-ctrl (c-keep r))  fs I fe =
    push fs (instr-ctrl (c-keep r)) (just false) (opndWord (floc fs) (ro-reg r)) I fe refl refl
  step (instr-ctrl (c-push-at r k)) fs I fe =
    push fs (instr-ctrl (c-push-at r k)) (reg-test (falloc fs) (floc fs) (cd-mem r k)) (opndWord (floc fs) (ro-at r k)) I fe refl refl
  step (instr-ctrl (c-pop r))   fs I fe = pop fs (instr-ctrl (c-pop r)) r (pop-ok r (falloc fs)) refl I fe refl refl

  -- ★ THE RUN: from a good state, every state is good
  run : ∀ k fs → Good prog fs → Good prog (exec-flat k prog fs)
  run zero    fs g        = g
  run (suc k) fs (inj₁ h) = subst (Good prog) (sym (exec-flat-halted (suc k) prog fs h)) (inj₁ h)
  run (suc k) fs (inj₂ I) = go (halted (floc fs)) refl
    where
      go-f : halted (floc fs) ≡ false → ∀ m → fetch prog (fpc fs) ≡ m → Good prog (exec-flat (suc k) prog fs)
      go-f h nothing  e = subst (Good prog) (sym (exec-flat-offend k prog fs h e)) (inj₁ refl)
      go-f h (just i) e = subst (Good prog) (sym (exec-flat-step k prog fs i h e)) (run k (flat-exec-instr i prog fs) (step i fs I e))

      go : ∀ b → halted (floc fs) ≡ b → Good prog (exec-flat (suc k) prog fs)
      go true  h = subst (Good prog) (sym (exec-flat-halted (suc k) prog fs h)) (inj₁ h)
      go false h = go-f h (fetch prog (fpc fs)) refl

  -- ★★ BOUNDED STACK (D915): from a start state (pc 0, no frame, nothing saved, no return owed), at every step the run
  -- has not halted at, the frames are the active calls' frames, each `F` of its point, each with the words it pushed
  bounded : ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
          → ∀ k → halted (floc (exec-flat k prog fs₀)) ≡ false → Inv prog (exec-flat k prog fs₀)
  bounded fs₀ p0 z sv rt k h = out (run k fs₀ (inj₂ start))
    where
      start : Inv prog fs₀
      start = subst₂ (λ r l → Frames prog (fpc fs₀) r (frame-slots (falloc fs₀) ∷ map proj₂ l) (marks (falloc fs₀)))
                (sym rt) (sym sv) (fr-outer (trans z (sym (trans (cong (F prog) p0) (zap0 (opm (fetch prog 0)))))))

      out : Good prog (exec-flat k prog fs₀) → Inv prog (exec-flat k prog fs₀)
      out (inj₁ t) = ⊥-elim (t≢f (trans (sym t) h))
      out (inj₂ I) = I
