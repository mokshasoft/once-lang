-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedGate — plan 0.159 step 4a (3a) (x86-32's tree walks): ★ A STEP THAT DOES NOT FAULT WITHOUT THE
-- PUSHED FRAMES DOES THE SAME WITH THEM ON.
--
-- An access through a pointer passes the frame gate when the pointer is into a live frame (`SMCore.in-window`). `Above A al`:
-- what is live in `al` is live with the frames `A` in its place — so for frames pushed over `al`'s, each another frame than
-- those below it (`above-push`). Then a gate passed stays passed, and a load, a store or a sigop's word in memory that did
-- not fault at `fs` reads and writes the same at `onto A fs`; nothing is asked of where the pointer came from.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Bool.Base using (Bool; false; true; _∧_; _∨_; not)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Emit.FramedGate (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; frames; module Frames; ontoA; onto; sigop-onto)
open FrameSemantics FS using (Frame; _≟F_)
open ExecFinal {FS} using (live-frames; in-window; stack-gate; frame-gate; exec-load-at-resolved; exec-store-at-resolved; live-size; range-ok; ans-ok)
open AbstractExec {FS} using (reg-guard; reg-rd; reg-in; sigop-gate; sigop-regs-ok; exec-sigop-halts; exec-sigop-faults; arg-words; ans-words)
open FlatMachine {FS} using (FlatState; module FlatState; opnds-fit; flat-step-straight; straight-go; straight-at; gate-ok; opnds-gated; present; reg-test; tag-test)
open FlatState using (floc; falloc; fpc)
open LocState using (regs; halted)

Above : Frames → AllocState {FS} → Set
Above A al = ∀ f j → in-window (live-frames al) f j ≡ true → in-window (live-frames (ontoA A al)) f j ≡ true

-- a frame pushed on: another than every frame live in `al`
above-push : ∀ {A al} g n m → (∀ f j → in-window (live-frames al) f j ≡ true → g ≢ f) → Above A al
           → Above (frames g n ((Frames.cur A , Frames.slots A) ∷ Frames.saved A) (m ∷ Frames.how A)) al
above-push {A} {al} g n m new up f j w = at (g ≟F f)
  where
    at : ∀ (d : Dec (g ≡ f)) → win-pick d (j <ᵇ n) (in-window ((Frames.cur A , Frames.slots A) ∷ Frames.saved A) f j) ≡ true
    at (yes e) = ⊥-elim (new f j w e)
    at (no ne) = up f j w

-- ★ a gate passed stays passed
gate-up : ∀ {A al} → Above A al → ∀ j l {x} → frame-gate al j l ≡ just x → frame-gate (ontoA A al) j l ≡ just x
gate-up {A} {al} up j (just (AtDynamic hl)) e = e
gate-up {A} {al} up j (just (AtStack f i))  e = at (in-window (live-frames al) f (j + i)) refl e
  where
    at : ∀ b → in-window (live-frames al) f (j + i) ≡ b → ∀ {x} → stack-gate b (AtStack f i) ≡ just x → frame-gate (ontoA A al) j (just (AtStack f i)) ≡ just x
    at true  w q  = trans (cong (λ b → stack-gate b (AtStack f i)) (up f (j + i) w)) q
    at false w ()
gate-up up j nothing ()

-- ★ a load and a store through a register that did not fault
private
  t≢f : true ≡ false → ⊥
  t≢f ()

  guard-run : ∀ b (s x : LocState FS) → halted (reg-guard b s x) ≡ false → b ≡ true
  guard-run true  s x h = refl
  guard-run false s x h = ⊥-elim (t≢f h)

load-up : ∀ {A fs} r′ j r → Above A (falloc fs)
        → halted (floc (flat-step-straight (instr-load (s-word (p-at r′ j)) r) fs)) ≡ false
        → flat-step-straight (instr-load (s-word (p-at r′ j)) r) (onto A fs) ≡ onto A (flat-step-straight (instr-load (s-word (p-at r′ j)) r) fs)
load-up {A} {fs} r′ j r up h = at (frame-gate al j l) refl
  where
    s  = floc fs
    al = falloc fs
    l  = sv-as-loc (readReg (regs s) r′)
    b  = reg-rd s r′ ∧ reg-in r
    go : Maybe (ValueLocation FS) → FlatState
    go m = record fs { floc = reg-guard b s (exec-load-at-resolved j r m s) ; falloc = ontoA A al ; fpc = suc (fpc fs) }
    b≡ = guard-run b s (exec-load-at-resolved j r (frame-gate al j l) s) h
    at : ∀ m → frame-gate al j l ≡ m → go (frame-gate (ontoA A al) j l) ≡ go (frame-gate al j l)
    at (just x) e = cong go (trans (gate-up {A} {al} up j l e) (sym e))
    at nothing  e = ⊥-elim (t≢f (trans (sym (cong₂ (λ c m → halted (reg-guard c s (exec-load-at-resolved j r m s))) b≡ e)) h))

store-up : ∀ {A fs} r r′ j → Above A (falloc fs)
         → halted (floc (flat-step-straight (instr-store r (p-at r′ j)) fs)) ≡ false
         → flat-step-straight (instr-store r (p-at r′ j)) (onto A fs) ≡ onto A (flat-step-straight (instr-store r (p-at r′ j)) fs)
store-up {A} {fs} r r′ j up h = at (frame-gate al j l) refl
  where
    s  = floc fs
    al = falloc fs
    l  = sv-as-loc (readReg (regs s) r′)
    b  = reg-rd s r ∧ reg-rd s r′
    st : Maybe (ValueLocation FS) → LocState FS
    st m = exec-store-at-resolved (live-size al) j m (readReg (regs s) r) s
    go : Maybe (ValueLocation FS) → FlatState
    go m = record fs { floc = reg-guard b s (st m) ; falloc = ontoA A al ; fpc = suc (fpc fs) }
    b≡ = guard-run b s (st (frame-gate al j l)) h
    at : ∀ m → frame-gate al j l ≡ m → go (frame-gate (ontoA A al) j l) ≡ go (frame-gate al j l)
    at (just x) e = cong go (trans (gate-up {A} {al} up j l e) (sym e))
    at nothing  e = ⊥-elim (t≢f (trans (sym (cong₂ (λ c m → halted (reg-guard c s (st m))) b≡ e)) h))

-- ★ a sigop's words in memory
gated-up : ∀ {A al} → Above A al → ∀ l os → opnds-gated al l os ≡ true → opnds-gated (ontoA A al) l os ≡ true
gated-up up l []                e = refl
gated-up up l (ro-reg r ∷ os)   e = gated-up up l os e
gated-up {A} {al} up l (ro-at r j ∷ os) e = at (frame-gate al j (sv-as-loc (readReg (regs l) r))) refl
  where
    at : ∀ m → frame-gate al j (sv-as-loc (readReg (regs l) r)) ≡ m → opnds-gated (ontoA A al) l (ro-at r j ∷ os) ≡ true
    at (just x) q = cong₂ (λ g c → present g ∧ c) (gate-up {A} {al} up j (sv-as-loc (readReg (regs l) r)) q)
                      (gated-up up l os (trans (sym (cong (λ g → present g ∧ opnds-gated al l os) q)) e))
    at nothing  q = ⊥-elim (t≢f (trans (sym e) (cong (λ g → present g ∧ opnds-gated al l os) q)))
gated-up up l (ro-lit n ∷ os)   e = gated-up up l os e

-- a straight step that did not halt passed its gate
gate-run : ∀ i fs → halted (floc (flat-step-straight i fs)) ≡ false → gate-ok i (floc fs) (falloc fs) ≡ true
gate-run i fs h = at (gate-ok i (floc fs) (falloc fs)) refl h
  where
    at : ∀ b → gate-ok i (floc fs) (falloc fs) ≡ b → halted (floc (straight-at b i fs)) ≡ false → gate-ok i (floc fs) (falloc fs) ≡ true
    at true  e q = e
    at false e q = ⊥-elim (t≢f q)

∧-l : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧-l true e = refl

sigop-up : ∀ {A fs X Y} (si : SigOpInfo X Y) as d → Above A (falloc fs)
         → halted (floc (flat-step-straight (instr-reg-op (r-sigop si as d)) fs)) ≡ false
         → flat-step-straight (instr-reg-op (r-sigop si as d)) (onto A fs) ≡ onto A (flat-step-straight (instr-reg-op (r-sigop si as d)) fs)
sigop-up {A} {fs} si as d up h = sigop-onto A fs si as d (trans (gated-up {A} {falloc fs} up (floc fs) as g) (sym g))
  where
    g : opnds-gated (falloc fs) (floc fs) as ≡ true
    g = ∧-l (opnds-gated (falloc fs) (floc fs) as) (gate-run (instr-reg-op (r-sigop si as d)) fs h)

-- ★ a sigop by call: its argument's window and its answer's buffer, live frames'
private
  range-up : ∀ {A al} → Above A al → ∀ n w → range-ok (live-frames al) n w ≡ true → range-ok (live-frames (ontoA A al)) n w ≡ true
  range-up up zero    w                       e = refl
  range-up up (suc n) (SV-Ptr (AtStack f j))  e = up f (n + j) e

  ans-up : ∀ {A al} → Above A al → ∀ n w → ans-ok (live-frames al) n w ≡ true → ans-ok (live-frames (ontoA A al)) n w ≡ true
  ans-up up zero    w                         e = refl
  ans-up up (suc n) (SV-Ptr (AtStack f j))    e = up f (n + j) e

  ∧-r : ∀ a {b} → a ∧ b ≡ true → b ≡ true
  ∧-r true e = e

  not-off : ∀ a {b} → a ∨ not b ≡ false → b ≡ true
  not-off false {true}  _ = refl

call-up : ∀ {A fs X Y} (si : SigOpInfo X Y) → Above A (falloc fs) → halted (floc (flat-step-straight (instr-sigop si) fs)) ≡ false
        → flat-step-straight (instr-sigop si) (onto A fs) ≡ onto A (flat-step-straight (instr-sigop si) fs)
call-up {A} {fs} {X} {Y} si up h = cong go (trans gate-A (sym g))
  where
    s  = floc fs
    al = falloc fs
    go : Bool → FlatState
    go b = record (straight-go (instr-sigop si) fs)
      { falloc = ontoA A al
      ; floc = record (floc (straight-go (instr-sigop si) fs))
          { halted = exec-sigop-halts si s ∨ not b ; faulted = exec-sigop-faults si s ∨ (not b ∨ LocState.faulted s) } }
    g : sigop-gate al si s ≡ true
    g = not-off (exec-sigop-halts si s) h
    ro = range-ok (live-frames al) (arg-words (SigOpInfo.baseA si)) (readReg (regs s) Input1)
    ao = ans-ok (live-frames al) (ans-words Y) (readReg (regs s) Output)
    rest = ∧-r (sigop-regs-ok Y s) g
    gate-A : sigop-gate (ontoA A al) si s ≡ true
    gate-A = cong₂ _∧_ (∧-l (sigop-regs-ok Y s) g)
               (cong₂ _∧_ (range-up {A} {al} up (arg-words (SigOpInfo.baseA si)) (readReg (regs s) Input1) (∧-l ro rest))
                 (cong₂ _∧_ (ans-up {A} {al} up (ans-words Y) (readReg (regs s) Output) (∧-l ao (∧-r ro rest))) (∧-r ao (∧-r ro rest))))

-- ★ a branch's test that has an answer
test-up : ∀ {A al} → Above A al → ∀ l c {b} → reg-test al l c ≡ just b → reg-test (ontoA A al) l c ≡ just b
test-up up l (cd-tag r)     e = e
test-up up l (cd-zf r)      e = e
test-up {A} {al} up l (cd-cmp o r x) {b} e = at (opnds-gated al l (x ∷ [])) refl e
  where
    tst : Bool → Maybe Bool
    tst g = ifRd (g ∧ opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) (x ∷ []))
                 (cmpTest o (ifRd (regRd l r) (just (readReg (regs l) r))) (opndWord l x))
    at : ∀ g → opnds-gated al l (x ∷ []) ≡ g → tst g ≡ just b → tst (opnds-gated (ontoA A al) l (x ∷ [])) ≡ just b
    at true  q e′ = trans (cong tst (gated-up {A} {al} up l (x ∷ []) q)) e′
    at false q ()
test-up {A} {al} up l (cd-mem r k) {b} e = at (opnds-gated al l (ro-at r k ∷ [])) refl e
  where
    tst : Bool → Maybe Bool
    tst g = ifRd g (tag-test (opndWord l (ro-at r k)))
    at : ∀ g → opnds-gated al l (ro-at r k ∷ []) ≡ g → tst g ≡ just b → tst (opnds-gated (ontoA A al) l (ro-at r k ∷ [])) ≡ just b
    at true  q e′ = trans (cong tst (gated-up {A} {al} up l (ro-at r k ∷ []) q)) e′
    at false q ()
