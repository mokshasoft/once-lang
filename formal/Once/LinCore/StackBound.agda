-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.StackBound — plan 0.157 S2 step 8 (D514): ★ THE STACK NEVER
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

open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (LabelId; EntryId; e-fn; e-thunk)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.SMPrimitives using (module InstrPrimitives)

module Once.LinCore.StackBound {FS : FrameSemantics} where

open FlatMachine {FS}
open FlatState using (floc; falloc; fpc; fret)
open AllocState using (frame-slots; saved-frames)
open LocState using (halted)
open AbstractExec {FS} using (exec-abstract; exec-load-from-slot-with-value; exec-restore-input-with-value)
open InstrPrimitives {FS} using (exec-abstract-preserves-saved)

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
slots-ea mov-to-output s a = refl
slots-ea mov-to-input s a = refl
slots-ea load-indirect s a = refl
slots-ea load-indirect-suc s a = refl
slots-ea (load-from-slot k) s a = lfs-slots (LocState.stackMem s (AllocState.current-frame a) k) s a
slots-ea (store-at-slot k) s a = refl
slots-ea store-indirect s a = refl
slots-ea store-indirect-suc s a = refl
slots-ea (lea-slot k) s a = refl
slots-ea (restore-input k) s a = ri-slots (LocState.stackMem s (AllocState.current-frame a) k) s a
slots-ea (instr-alloc-stack n) s a = refl
slots-ea (instr-dealloc-stack n) s a = refl
slots-ea (instr-reclaim-to n) s a = refl
slots-ea (instr-push-frame c) s a = refl
slots-ea instr-pop-frame s a = refl
slots-ea instr-call-closure s a = refl
slots-ea (worklist-init k) s a = refl
slots-ea (worklist-push k) s a = refl
slots-ea (worklist-pop k) s a = lfs-slots (LocState.stackMem s (AllocState.current-frame a) k) s a
slots-ea (worklist-check k) s a = refl
slots-ea (instr-sigop si) s a = refl
slots-ea (instr-load-const p v) s a = refl
slots-ea (instr-load-code-addr ℓ) s a = refl
slots-ea instr-save-closure-reg s a = refl
slots-ea (instr-load-tag-lit t) s a = refl
slots-ea (instr-alloc-heap n) s a = refl
slots-ea (instr-reg-op r) s a = refl
slots-ea (instr-ctrl c) s a = refl
slots-ea (instr-free-heap n) s a = refl
slots-ea (instr-room k) s a = refl
slots-ea (load-at k) s a = refl
slots-ea (store-at k) s a = refl
slots-ea (addr-at k) s a = refl
slots-ea (load-rec k) s a = refl
slots-ea (store-rec k) s a = refl

------------------------------------------------------------------------
-- 2. The segments: the frame a point holds
------------------------------------------------------------------------

-- the budget an instruction OPENS a segment with
opensC : FlatCtrl → Maybe ℕ
opensC (c-entry _ b) = just b
opensC (c-start b _) = just b
{-# CATCHALL #-}
opensC _             = nothing

opens : AbstractInstr → Maybe ℕ
opens (instr-ctrl c) = opensC c
{-# CATCHALL #-}
opens _              = nothing

opm : Maybe AbstractInstr → Maybe ℕ
opm nothing  = nothing
opm (just i) = opens i

-- an instruction that does not fall through
stops : AbstractInstr → Bool
stops (instr-ctrl (c-jmp _)) = true
stops (instr-ctrl (c-ret _)) = true
stops (instr-ctrl c-leave)   = true
{-# CATCHALL #-}
stops _                      = false

pick : Maybe ℕ → ℕ → ℕ
pick (just b) _ = b
pick nothing  g = g

zap : Maybe ℕ → ℕ → ℕ
zap (just _) _ = 0
zap nothing  g = g

-- the budget of the last opener strictly before `p`
G : AbstractTrace → ℕ → ℕ
G prog zero    = 0
G prog (suc p) = pick (opm (fetch prog p)) (G prog p)

-- ★ the frame a state at `p` holds: 0 at an opener, else its segment's budget
F : AbstractTrace → ℕ → ℕ
F prog p = zap (opm (fetch prog p)) (G prog p)

data OpView : AbstractInstr → Set where
  ov-entry : ∀ e b → OpView (instr-ctrl (c-entry e b))
  ov-start : ∀ b r → OpView (instr-ctrl (c-start b r))
  ov-none  : ∀ {i} → opens i ≡ nothing → OpView i

opView : ∀ i → OpView i
opView (instr-ctrl (c-entry e b))         = ov-entry e b
opView (instr-ctrl (c-start b r))         = ov-start b r
opView (instr-ctrl (c-label _))           = ov-none refl
opView (instr-ctrl (c-jmp _))             = ov-none refl
opView (instr-ctrl (c-branch-tag-zero _)) = ov-none refl
opView (instr-ctrl (c-ret _))             = ov-none refl
opView (instr-ctrl (c-call-fn _))         = ov-none refl
opView (instr-ctrl c-leave)               = ov-none refl
opView mov-to-output            = ov-none refl
opView mov-to-input             = ov-none refl
opView load-indirect            = ov-none refl
opView load-indirect-suc        = ov-none refl
opView (load-from-slot _)       = ov-none refl
opView (store-at-slot _)        = ov-none refl
opView store-indirect           = ov-none refl
opView store-indirect-suc       = ov-none refl
opView (lea-slot _)             = ov-none refl
opView (restore-input _)        = ov-none refl
opView (instr-alloc-stack _)    = ov-none refl
opView (instr-dealloc-stack _)  = ov-none refl
opView (instr-reclaim-to _)     = ov-none refl
opView (instr-push-frame _)     = ov-none refl
opView instr-pop-frame          = ov-none refl
opView instr-call-closure       = ov-none refl
opView (worklist-init _)        = ov-none refl
opView (worklist-push _)        = ov-none refl
opView (worklist-pop _)         = ov-none refl
opView (worklist-check _)       = ov-none refl
opView (instr-sigop _)          = ov-none refl
opView (instr-load-const _ _)   = ov-none refl
opView (instr-load-code-addr _) = ov-none refl
opView instr-save-closure-reg   = ov-none refl
opView (instr-load-tag-lit _)   = ov-none refl
opView (instr-alloc-heap _)     = ov-none refl
opView (instr-reg-op _)         = ov-none refl
opView (instr-free-heap _)      = ov-none refl
opView (instr-room _)           = ov-none refl
opView (load-at _)              = ov-none refl
opView (store-at _)             = ov-none refl
opView (addr-at _)              = ov-none refl
opView (load-rec _)             = ov-none refl
opView (store-rec _)            = ov-none refl

private
  zap-n : ∀ {m : Maybe ℕ} (g : ℕ) → m ≡ nothing → zap m g ≡ g
  zap-n g refl = refl

  pick-n : ∀ {m : Maybe ℕ} (g : ℕ) → m ≡ nothing → pick m g ≡ g
  pick-n g refl = refl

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
    -- nothing falls into an entry (`RunContext.GuardAt`'s form, `Emitted.em-guard`)
    guard   : ∀ p (ℓ : EntryId) (bb : ℕ) → fetch prog p ≡ just (instr-ctrl (c-entry ℓ bb))
            → Σ ℕ (λ q → (p ≡ suc q)
                  × ((Σ LabelId (λ m → fetch prog q ≡ just (instr-ctrl (c-jmp m))))
                     ⊎ (Σ ℕ (λ b → fetch prog q ≡ just (instr-ctrl (c-ret b))))
                     ⊎ (fetch prog q ≡ just (instr-ctrl c-leave))))
    -- a jump or a branch lands in its own segment
    jumps   : ∀ p n t → fetch prog p ≡ just (instr-ctrl (c-jmp n)) → find-label prog n ≡ just t → G prog t ≡ G prog p
    branches : ∀ p n t → fetch prog p ≡ just (instr-ctrl (c-branch-tag-zero n)) → find-label prog n ≡ just t → G prog t ≡ G prog p
    -- no instruction moves a frame (`FrameFree.EmittableI`)
    no-alloc : ∀ p n → fetch prog p ≡ just (instr-alloc-stack n) → ⊥
    no-dealloc : ∀ p n → fetch prog p ≡ just (instr-dealloc-stack n) → ⊥
    no-push : ∀ p c → fetch prog p ≡ just (instr-push-frame c) → ⊥
    no-pop : ∀ p → fetch prog p ≡ just instr-pop-frame → ⊥

------------------------------------------------------------------------
-- 4. The invariant, and every instruction keeps it
------------------------------------------------------------------------

record Inv (prog : AbstractTrace) (fs : FlatState) : Set where
  constructor mkInv
  field
    cur : frame-slots (falloc fs) ≡ F prog (fpc fs)
    svd : Pointwise (λ fr r → proj₂ fr ≡ F prog r) (saved-frames (falloc fs)) (fret fs)
open Inv

-- a state is good when halted, or the invariant holds
Good : AbstractTrace → FlatState → Set
Good prog fs = halted (floc fs) ≡ true ⊎ Inv prog fs

module Steps (prog : AbstractTrace) (S : Seg prog) where
  open Seg S

  -- after an instruction that falls through, no segment opens
  next-closed : ∀ p i → fetch prog p ≡ just i → stops i ≡ false → opm (fetch prog (suc p)) ≡ nothing
  next-closed p i fe ns = go (fetch prog (suc p)) refl
    where
      stop-at : ∀ q → p ≡ q
              → ((Σ LabelId (λ m → fetch prog q ≡ just (instr-ctrl (c-jmp m))))
                 ⊎ (Σ ℕ (λ b → fetch prog q ≡ just (instr-ctrl (c-ret b))))
                 ⊎ (fetch prog q ≡ just (instr-ctrl c-leave))) → ⊥
      stop-at q refl (inj₁ (m , e))        = t≢f (trans (cong stops (just-inj (trans (sym e) fe))) ns)
      stop-at q refl (inj₂ (inj₁ (b , e))) = t≢f (trans (cong stops (just-inj (trans (sym e) fe))) ns)
      stop-at q refl (inj₂ (inj₂ e))       = t≢f (trans (cong stops (just-inj (trans (sym e) fe))) ns)

      view : ∀ j → OpView j → fetch prog (suc p) ≡ just j → opens j ≡ nothing
      view _ (ov-entry ℓ bb) e = let (q , sq , st) = guard (suc p) ℓ bb e in ⊥-elim (stop-at q (suc-inj sq) st)
      view _ (ov-start b r)  e = ⊥-elim (suc≢0 (start0 (suc p) b r e))
        where suc≢0 : suc p ≡ 0 → ⊥
              suc≢0 ()
      view _ (ov-none o)     e = o

      go : ∀ m → fetch prog (suc p) ≡ m → opm m ≡ nothing
      go nothing  e = refl
      go (just j) e = view j (opView j) e

  -- a fall-through keeps the frame
  fall : ∀ p i → fetch prog p ≡ just i → opens i ≡ nothing → stops i ≡ false → F prog (suc p) ≡ F prog p
  fall p i fe on ns =
    trans (zap-n (G prog (suc p)) (next-closed p i fe ns))
          (trans (pick-n (G prog p) at) (sym (zap-n (G prog p) at)))
    where at : opm (fetch prog p) ≡ nothing
          at = trans (cong opm fe) on

  -- past an opener, its budget
  opened : ∀ p i b → fetch prog p ≡ just i → opens i ≡ just b → stops i ≡ false → F prog (suc p) ≡ b
  opened p i b fe ob ns =
    trans (zap-n (G prog (suc p)) (next-closed p i fe ns)) (cong (λ m → pick m (G prog p)) (trans (cong opm fe) ob))

  -- at a label, its segment's budget
  at-label : ∀ t n → fetch prog t ≡ just (instr-ctrl (c-label n)) → F prog t ≡ G prog t
  at-label t n fe = zap-n (G prog t) (cong opm fe)

  -- at a jump, its segment's budget
  at-plain : ∀ p i → fetch prog p ≡ just i → opens i ≡ nothing → F prog p ≡ G prog p
  at-plain p i fe on = zap-n (G prog p) (trans (cong opm fe) on)

  -- a straight instruction, its step or its fault
  straight : ∀ i fs → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing → stops i ≡ false
           → Good prog (flat-step-straight i fs)
  straight i fs I fe on ns = straight-keeps (Good prog) i fs (inj₂ (mkInv c s)) (inj₁ refl)
    where
      c = trans (slots-ea i (floc fs) (falloc fs)) (trans (cur I) (sym (fall (fpc fs) i fe on ns)))
      s = subst (λ l → Pointwise (λ fr r → proj₂ fr ≡ F prog r) l (fret fs))
                (sym (exec-abstract-preserves-saved i (floc fs) (falloc fs))) (svd I)

  -- the pc moves on, nothing else
  next : ∀ i fs → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing → stops i ≡ false
       → Inv prog (record fs { fpc = suc (fpc fs) })
  next i fs I fe on ns = mkInv (trans (cur I) (sym (fall (fpc fs) i fe on ns))) (svd I)

  -- a jump to `mt`, the label `n`'s
  jump : ∀ fs i n (mt : Maybe ℕ) → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing
       → find-label prog n ≡ mt → (∀ t → find-label prog n ≡ just t → G prog t ≡ G prog (fpc fs))
       → Good prog (do-jump mt fs)
  jump fs i n nothing  I fe on e hj = inj₁ refl
  jump fs i n (just t) I fe on e hj =
    inj₂ (mkInv (trans (cur I) (trans (at-plain (fpc fs) i fe on) (trans (sym (hj t e)) (sym (at-label t n (find-label-sound prog n t e))))))
                (svd I))

  -- a call lands on an entry `j`: an empty frame, the caller's saved
  enter : ∀ i fs j → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ nothing → stops i ≡ false
        → (Σ EntryId λ ℓ → Σ ℕ λ b → fetch prog j ≡ just (instr-ctrl (c-entry ℓ b)))
        → Good prog (do-call-at (just j) fs)
  enter i fs j I fe on ns (ℓ , b , fj) =
    inj₂ (mkInv (sym (cong (λ m → zap (opm m) (G prog j)) fj))
                (trans (cur I) (sym (fall (fpc fs) i fe on ns)) ∷ svd I))

  -- a direct call
  call-fn : ∀ fs f (mj : Maybe ℕ) → Inv prog fs → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-fn f))
          → find-fn prog f ≡ mj → Good prog (do-call-at mj fs)
  call-fn fs f nothing  I fe e = inj₁ refl
  call-fn fs f (just j) I fe e =
    enter (instr-ctrl (c-call-fn f)) fs j I fe refl refl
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

  -- a return: the saved frame back, at its pending return
  ret : ∀ fs b → Inv prog fs → Good prog (do-ret b (fret fs) fs)
  ret fs b I = go (retView b fs)
    where
      land : ∀ p ps (sv : List _) → saved-frames (falloc fs) ≡ sv
           → Pointwise (λ fr r → proj₂ fr ≡ F prog r) sv (p ∷ ps)
           → Inv prog (record fs { falloc = leave-frame (falloc fs) ; fpc = p ; fret = ps })
      land p ps ((f , s) ∷ frs) esv (r ∷ rs) =
        mkInv (trans (leave-frame-slots-∷ (falloc fs) f s frs esv) r)
              (subst (λ l → Pointwise (λ fr r → proj₂ fr ≡ F prog r) l ps) (sym (leave-frame-saved-∷ (falloc fs) f s frs esv)) rs)

      go : RetPost b fs → Good prog (do-ret b (fret fs) fs)
      go (rp-fault e) = subst (Good prog) (sym e) (inj₁ refl)
      go (rp-ret p ps e be eq) =
        subst (Good prog) (sym eq)
          (inj₂ (land p ps (saved-frames (falloc fs)) refl
                   (subst (Pointwise (λ fr r → proj₂ fr ≡ F prog r) (saved-frames (falloc fs))) e (svd I))))

  -- an opener reserves its budget
  open-at : ∀ fs i b → Inv prog fs → fetch prog (fpc fs) ≡ just i → opens i ≡ just b → stops i ≡ false
          → Good prog (do-thunk b fs)
  open-at fs i b I fe ob ns = inj₂ (mkInv (sym (opened (fpc fs) i b fe ob ns)) (svd I))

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

  -- ★ ONE STEP: every instruction keeps the invariant, or halts the run
  step : ∀ i fs → Inv prog fs → fetch prog (fpc fs) ≡ just i → Good prog (flat-exec-instr i prog fs)
  step mov-to-output            fs I fe = straight mov-to-output fs I fe refl refl
  step mov-to-input             fs I fe = straight mov-to-input fs I fe refl refl
  step load-indirect            fs I fe = straight load-indirect fs I fe refl refl
  step load-indirect-suc        fs I fe = straight load-indirect-suc fs I fe refl refl
  step (load-from-slot k)       fs I fe = straight (load-from-slot k) fs I fe refl refl
  step (store-at-slot k)        fs I fe = straight (store-at-slot k) fs I fe refl refl
  step store-indirect           fs I fe = straight store-indirect fs I fe refl refl
  step store-indirect-suc       fs I fe = straight store-indirect-suc fs I fe refl refl
  step (lea-slot k)             fs I fe = straight (lea-slot k) fs I fe refl refl
  step (restore-input k)        fs I fe = straight (restore-input k) fs I fe refl refl
  step (instr-alloc-stack n)    fs I fe = ⊥-elim (no-alloc (fpc fs) n fe)
  step (instr-dealloc-stack n)  fs I fe = ⊥-elim (no-dealloc (fpc fs) n fe)
  step (instr-reclaim-to n)     fs I fe = straight (instr-reclaim-to n) fs I fe refl refl
  step (instr-push-frame c)     fs I fe = ⊥-elim (no-push (fpc fs) c fe)
  step instr-pop-frame          fs I fe = ⊥-elim (no-pop (fpc fs) fe)
  step instr-call-closure       fs I fe = call-clo fs I fe
  step (worklist-init k)        fs I fe = straight (worklist-init k) fs I fe refl refl
  step (worklist-push k)        fs I fe = straight (worklist-push k) fs I fe refl refl
  step (worklist-pop k)         fs I fe = straight (worklist-pop k) fs I fe refl refl
  step (worklist-check k)       fs I fe = straight (worklist-check k) fs I fe refl refl
  step (instr-sigop si)         fs I fe = straight (instr-sigop si) fs I fe refl refl
  step (instr-load-const p v)   fs I fe = straight (instr-load-const p v) fs I fe refl refl
  step (instr-load-code-addr ℓ) fs I fe = straight (instr-load-code-addr ℓ) fs I fe refl refl
  step instr-save-closure-reg   fs I fe = inj₂ (mkInv (trans (cur I) (sym (fall (fpc fs) instr-save-closure-reg fe refl refl))) (svd I))
  step (instr-load-tag-lit t)   fs I fe = straight (instr-load-tag-lit t) fs I fe refl refl
  step (instr-alloc-heap n)     fs I fe = straight (instr-alloc-heap n) fs I fe refl refl
  step (instr-reg-op out-nz)    fs I fe = nz fs (readReg (LocState.regs (floc fs)) Output) I fe
  step (instr-free-heap n)      fs I fe = straight (instr-free-heap n) fs I fe refl refl
  step (instr-room k)           fs I fe = straight (instr-room k) fs I fe refl refl
  step (load-at k)              fs I fe = straight (load-at k) fs I fe refl refl
  step (store-at k)             fs I fe = straight (store-at k) fs I fe refl refl
  step (addr-at k)              fs I fe = straight (addr-at k) fs I fe refl refl
  step (load-rec k)             fs I fe = straight (load-rec k) fs I fe refl refl
  step (store-rec k)            fs I fe = straight (store-rec k) fs I fe refl refl
  step (instr-ctrl (c-label n)) fs I fe = inj₂ (next (instr-ctrl (c-label n)) fs I fe refl refl)
  step (instr-ctrl (c-jmp n))   fs I fe =
    jump fs (instr-ctrl (c-jmp n)) n (find-label prog n) I fe refl refl (λ t e → jumps (fpc fs) n t fe e)
  step (instr-ctrl (c-branch-tag-zero n)) fs I fe = br-tag fs n (tag-test (flat-read-tag (falloc fs) (floc fs))) I fe
  step (instr-ctrl (c-entry ℓ b)) fs I fe = open-at fs (instr-ctrl (c-entry ℓ b)) b I fe refl refl
  step (instr-ctrl (c-ret b))   fs I fe = ret fs b I
  step (instr-ctrl (c-call-fn f)) fs I fe = call-fn fs f (find-fn prog f) I fe refl
  step (instr-ctrl (c-start b r)) fs I fe = open-at fs (instr-ctrl (c-start b r)) b I fe refl refl
  step (instr-ctrl c-leave)     fs I fe = inj₁ refl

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

  -- ★★ BOUNDED STACK: from a start state (pc 0, no frame, nothing saved, no
  -- return owed), at every step the run has not halted at, the current frame
  -- is `F` of the pc and every saved frame `F` of its pending return
  bounded : ∀ fs₀ → fpc fs₀ ≡ 0 → frame-slots (falloc fs₀) ≡ 0 → saved-frames (falloc fs₀) ≡ [] → fret fs₀ ≡ []
          → ∀ k → halted (floc (exec-flat k prog fs₀)) ≡ false → Inv prog (exec-flat k prog fs₀)
  bounded fs₀ p0 z sv rt k h = out (run k fs₀ (inj₂ start))
    where
      start : Inv prog fs₀
      start = mkInv (trans z (sym (trans (cong (F prog) p0) (zap0 (opm (fetch prog 0))))))
                    (subst (λ r → Pointwise (λ fr r → proj₂ fr ≡ F prog r) (saved-frames (falloc fs₀)) r) (sym rt)
                       (subst (λ l → Pointwise (λ fr r → proj₂ fr ≡ F prog r) l []) (sym sv) []))

      out : Good prog (exec-flat k prog fs₀) → Inv prog (exec-flat k prog fs₀)
      out (inj₁ t) = ⊥-elim (t≢f (trans (sym t) h))
      out (inj₂ I) = I
