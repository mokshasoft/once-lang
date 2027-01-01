-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedBelow — plan 0.159 step 4a (3e): A STEP OF THE FUNCTION'S OWN FRAME LEAVES THE FRAMES BELOW IT. The
-- pushed words lie below the function's frame (`FramedCells`). An instruction of the forms a framed function emits writes its
-- own frame's slots, the heap, or through a pointer; and through a pointer into the stack only a live frame (the machine's gate),
-- none of them below the current one (`FramedPush.Lowest`). So each cell below reads as it did (`step-below`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedBelow (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                           (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (FR : ℕ) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.LinCore.VCode.Emit.Frames {FS} using (step-other; write-other)
open import Once.LinCore.VCode.Emit.FramedCode fmt {FS} ldConst k ro H FR using (One; o-get; o-put; o-reg; o-tag; o-const; o-code; o-addr; o-ld; o-st; o-alloc; o-bumpt; o-chain; o-z; o-fits; o-room; o-bit; o-sig; o-slot₀; o-call)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (Lowest; _≼_)
open import Once.LinCore.VCode.Emit.FramedCells fmt {FS} using (≺-≢)
open FrameSemantics FS using (Frame; _≺_; ≺-trans)
open ExecFinal {FS} using (live-frames; in-window; frame-gate; stack-gate; exec-store-at-resolved; exec-store-in-block; in-block?; live-size)
open AbstractExec {FS} using (reg-guard; reg-rd)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight)
open FlatState using (floc; falloc)
open LocState using (regs; stackMem)
open AllocState using (current-frame)

private
  f≢t : false ≡ true → ⊥
  f≢t ()

  off : ∀ {g h} → g ≺ h → h ≢ g
  off l refl = ≺-≢ l refl

  up : ∀ {g h f} → g ≺ h → h ≼ f → f ≢ g
  up l (inj₁ refl) = off l
  up l (inj₂ m)    = off (≺-trans l m)

-- a store through a gated pointer: into a live frame, or the heap
store-below : ∀ al bs n (ml : Maybe (ValueLocation FS)) v s → Lowest al → ∀ g → g ≺ current-frame al → ∀ j
            → stackMem (exec-store-at-resolved bs n (frame-gate al n ml) v s) g j ≡ stackMem s g j
store-below al bs n nothing               v s L g l j = refl
store-below al bs n (just (AtDynamic hl)) v s L g l j = heap (in-block? bs (offsetLoc (AtDynamic hl) n))
  where
    heap : ∀ b → stackMem (exec-store-in-block b (offsetLoc (AtDynamic hl) n) v s) g j ≡ stackMem s g j
    heap true  = write-other (current-frame al) s (offsetLoc (AtDynamic hl) n) v tt g j (off l)
    heap false = refl
store-below al bs n (just (AtStack f i))  v s L g l j = gated (in-window (live-frames al) f (n + i)) refl
  where
    at : f ≢ g → ∀ b → stackMem (exec-store-in-block b (offsetLoc (AtStack f i) n) v s) g j ≡ stackMem s g j
    at ne true  = write-other f s (offsetLoc (AtStack f i) n) v refl g j ne
    at ne false = refl
    gated : ∀ b → in-window (live-frames al) f (n + i) ≡ b → stackMem (exec-store-at-resolved bs n (stack-gate b (AtStack f i)) v s) g j ≡ stackMem s g j
    gated false _ = refl
    gated true  w = at (up l (L f (n + i) w)) (in-block? bs (offsetLoc (AtStack f i) n))

-- ★ a step of the function's own frame
step-below : ∀ {i} → One i → ∀ fs → Lowest (falloc fs) → ∀ g → g ≺ current-frame (falloc fs) → ∀ j
           → stackMem (floc (flat-step-straight i fs)) g j ≡ stackMem (floc fs) g j
step-below (o-get i r _ _)   fs L g l j = step-other (instr-load (s-word (p-slot i)) r) fs tt g j (off l)
step-below (o-put r i _)     fs L g l j = step-other (instr-store r (p-slot i)) fs tt g j (off l)
step-below (o-reg r′ r _)    fs L g l j = step-other (instr-load (s-reg r′) r) fs tt g j (off l)
step-below (o-tag n r _)     fs L g l j = step-other (instr-load (s-tag n) r) fs tt g j (off l)
step-below (o-const p v r _) fs L g l j = step-other (instr-load (s-const p v) r) fs tt g j (off l)
step-below (o-code ℓ r _)    fs L g l j = step-other (instr-load (s-code ℓ) r) fs tt g j (off l)
step-below (o-addr r′ i r _) fs L g l j = step-other (instr-load (s-addr-at r′ i) r) fs tt g j (off l)
step-below (o-ld r′ i r _)   fs L g l j = step-other (instr-load (s-word (p-at r′ i)) r) fs tt g j (off l)
step-below (o-alloc r n _)   fs L g l j = step-other (instr-alloc-heap r n) fs tt g j (off l)
step-below (o-bumpt r n _)   fs L g l j = step-other (instr-list (l-bumpt r n)) fs tt g j (off l)
step-below (o-chain n f c)   fs L g l j = step-other (instr-free-chain n f c) fs tt g j (off l)
step-below o-z               fs L g l j = step-other (instr-reg-op out-z) fs tt g j (off l)
step-below o-fits            fs L g l j = step-other (instr-list l-fits) fs tt g j (off l)
step-below (o-room n)        fs L g l j = step-other (instr-list (l-room n)) fs tt g j (off l)
step-below (o-bit d _)       fs L g l j = step-other (instr-reg-op (r-bit d)) fs tt g j (off l)
step-below (o-sig si as d _) fs L g l j = step-other (instr-reg-op (r-sigop si as d)) fs tt g j (off l)
step-below (o-slot₀ r _ _)   fs L g l j = step-other (instr-load (s-addr-slot 0) r) fs tt g j (off l)
step-below (o-call si nm _ _) fs L g l j = step-other (instr-sigop si) fs (λ m → ⊥-elim (f≢t (trans (sym nm) m))) g j (off l)
step-below (o-st r r′ n)     fs L g l j = guarded (reg-rd (floc fs) r ∧ reg-rd (floc fs) r′)
  where
    al = falloc fs
    s  = floc fs
    guarded : ∀ b → stackMem (reg-guard b s (exec-store-at-resolved (live-size al) n (frame-gate al n (sv-as-loc (readReg (regs s) r′))) (readReg (regs s) r) s)) g j
                    ≡ stackMem s g j
    guarded true  = store-below al (live-size al) n (sv-as-loc (readReg (regs s) r′)) (readReg (regs s) r) s L g l j
    guarded false = refl
