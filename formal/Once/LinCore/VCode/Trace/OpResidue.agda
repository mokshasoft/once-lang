-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.OpResidue (was `VOpRes`, T4b) — plan 0.159 R4 (D744, D747): ★ A VOP'S RESIDUE,
-- FROM THE WORLD'S CONTRACT AT THE MACHINE'S HISTORY.
--
-- At a running `vop s as rs` whose argument's words are `ws` (`VCode.Trace.Residue.ResOp`):
--   * an in-memory answer exists (`AnsExV`): the contract for an answer in
--     memory (`Machine.OpStep.Agree.OpValN true`, D747) says the sigop answers at
--     `argD`, and the machine's state after the answer's buffer address is
--     exactly that (`VCode.Machine.OpRun.Armed.a-arg`, then `lea-run`);
--   * a register-shaped sigop's argument words decode (`RegInV`): the
--     contract says the sigop does not halt at its argument; a pure one
--     halts exactly when its argument does not decode (D392), so it decodes
--     — a scalar its register's word (`Input1`, the word itself), a product
--     read in place from the buffer (`readTyped`). Reading back in place
--     pins each word's shape (an `Int` slot holds an `Int` literal), so the
--     words decode as a list (`decodeWs`). No fact about `wordOf` is needed.
-- A comparison (`cmpOf s = just o`) answers an `Int`: no answer in memory;
-- its block's sigop's argument decodes as above.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Function.Base using (case_of_)
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.SigOp.Info using (SigOpInfo; mk-info'; module SigOpInfo; effect; EffectShape; Pure; Emits; Halts; Answers)
open import Once.Type using (fits-int; fits-float)
open import Once.Semantics.Machine using (module Value)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c; flt-c)
import Once.Spec.Type as ST

module Once.LinCore.VCode.Trace.OpResidue
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; sdom; scod; ⌜_⌝)
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Core.Values fmt bw using (MV; wsz)
open import Once.LinCore.Lower fmt bw using (inMem; flatB; opSig)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (needOp)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree)
open import Once.LinCore.Machine.ArgumentDecode fmt ans bw using (tsize-wsz)
import Once.LinCore.VCode.Machine.OpRun
import Once.LinCore.VCode.Machine.RegsOff
import Once.LinCore.VCode.Trace.Residue

module OR {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; argM; ansM; bufIn; kind; Kind; k-reg; k-mem; k-none; pureW; pureS; wordsA; regA)
  open Once.LinCore.VCode.Machine.RegsOff.RO fmt {FS} ldConst using (ArgOK; Fit)
  open Rel {FS} U wordOf using (W; VW; SlotsAt; vone; vpair; vinl; vinr; vbase; vw-len)
  open Agree {FS} U wordOf using (OpValN; OpValM; arg; at-arg; argV; argD)
  open FlatMachine {FS} using (FlatState; module FlatState; present)
  open FlatState using (floc; falloc)
  open AbstractExec {FS} using (readTyped; readTyped-int; readTyped-float; combine-typed; decode-at; tsize;
                                exec-sigop-halts; exec-sigop-halts-of; unread?; sigop-answer)
  open Once.LinCore.VCode.Machine.OpRun.O fmt ans bw {FS} U wordOf ldConst using (Armed; module Armed; Armed-at; fsOf; vw-flat; lea-run; needs)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (AnsExV; RegInV; OpEx; opx; module OpEx)
  open import Once.LinCore.Moves {FS} using (slot)

  ----------------------------------------------------------------------
  -- ★ small facts
  ----------------------------------------------------------------------

  private
    ∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
    ∧-l {true} _ = refl

    ∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
    ∧-r {true} e = e

    -- a register sigop's shape, by part
    rs-pure : ∀ s → pureW s ≡ true → pureS (effect (Sig.info s)) ≡ true
    rs-pure s = ∧-l {pureS (effect (Sig.info s))}

    rs-words : ∀ s → pureW s ≡ true → wordsA (SigOpInfo.baseA (Sig.info s)) ≡ true
    rs-words s rs = ∧-l {wordsA (SigOpInfo.baseA (Sig.info s))} (∧-r {pureS (effect (Sig.info s))} rs)

    rs-reg : ∀ s → pureW s ≡ true → regA (kind (SigOpInfo.conB (Sig.info s))) ≡ true
    rs-reg s rs = ∧-r {wordsA (SigOpInfo.baseA (Sig.info s))} (∧-r {pureS (effect (Sig.info s))} rs)

    t≡ : ∀ {b : Bool} → Data.Bool.T b → b ≡ true
    t≡ {true} _ = refl

    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

    read-present : ∀ {X : Set} (m : Maybe X) → unread? m ≡ false → present m ≡ true
    read-present (just _) _ = refl

    comb-l : ∀ {A B} (ma : Maybe (Value.⟦ A ⟧)) (mb : Maybe (Value.⟦ B ⟧)) → present (combine-typed ma mb) ≡ true → present ma ≡ true
    comb-l (just a) (just b) _ = refl
    comb-l (just a) nothing ()
    comb-l nothing  mb ()

    comb-r : ∀ {A B} (ma : Maybe (Value.⟦ A ⟧)) (mb : Maybe (Value.⟦ B ⟧)) → present (combine-typed ma mb) ≡ true → present mb ≡ true
    comb-r (just a) (just b) _ = refl
    comb-r (just a) nothing ()
    comb-r nothing  mb ()

    -- words after words
    slots-++ : ∀ {sm : ℕ → Maybe W} {d} (xs ys : List W) → SlotsAt sm d (xs ++ ys)
             → SlotsAt sm d xs × SlotsAt sm (length xs + d) ys
    slots-++ []       ys s       = tt , s
    slots-++ {sm} {d} (x ∷ xs) ys (e , s) =
      (e , proj₁ (slots-++ xs ys s)) , subst (λ z → SlotsAt sm z ys) (Data.Nat.Properties.+-suc (length xs) d) (proj₂ (slots-++ xs ys s))

    -- a register answer is not in memory
    reg-mem : ∀ {B} (b : ST.Base ST.∅ₖ B) → regA (kind b) ≡ true → inMem b ≡ false
    reg-mem (ST.b-var {i = ()} _)
    reg-mem ST.b-Int     _ = refl
    reg-mem ST.b-Float   _ = refl
    reg-mem ST.b-Unit    ()
    reg-mem ST.b-Void    ()
    reg-mem (ST.b-* _ _) ()
    reg-mem (ST.b-+ _ _) ()

  ----------------------------------------------------------------------
  -- ★ THE DECODE ROUND TRIP: an argument the sigop reads decodes as words
  ----------------------------------------------------------------------

  private
    -- a scalar word the machine reads as an `Int` (a `Float`) is one
    int-word : ∀ w rest → present (readTyped-int (just w)) ≡ true → Σ _ λ v → decodeWs ST.b-Int (w ∷ rest) ≡ just (v , rest)
    int-word (SV-Lit fits-int v)   rest _ = v , refl
    int-word (SV-Lit fits-float v) rest ()
    int-word (SV-Ptr _)            rest ()
    int-word (SV-Tag _)            rest ()
    int-word (SV-Code _)           rest ()

    flt-word : ∀ w rest → present (readTyped-float (just w)) ≡ true → Σ _ λ v → decodeWs ST.b-Float (w ∷ rest) ≡ just (v , rest)
    flt-word (SV-Lit fits-float v) rest _ = v , refl
    flt-word (SV-Lit fits-int v)   rest ()
    flt-word (SV-Ptr _)            rest ()
    flt-word (SV-Tag _)            rest ()
    flt-word (SV-Code _)           rest ()

    int-reg : ∀ w (st : LocState FS) → present (decode-at ST.b-Int w st) ≡ true → present (decodeWs ST.b-Int (w ∷ [])) ≡ true
    int-reg (SV-Lit fits-int v)   st _ = refl
    int-reg (SV-Lit fits-float v) st ()
    int-reg (SV-Ptr _)            st ()
    int-reg (SV-Tag _)            st ()
    int-reg (SV-Code _)           st ()

    flt-reg : ∀ w (st : LocState FS) → present (decode-at ST.b-Float w st) ≡ true → present (decodeWs ST.b-Float (w ∷ [])) ≡ true
    flt-reg (SV-Lit fits-float v) st _ = refl
    flt-reg (SV-Lit fits-int v)   st ()
    flt-reg (SV-Ptr _)            st ()
    flt-reg (SV-Tag _)            st ()
    flt-reg (SV-Code _)           st ()

  -- ★ a value of words only, read in place from slots holding its words: its words decode, the rest given back
  read-back : ∀ {A} (b : ST.Base ST.∅ₖ A) → wordsA b ≡ true → (st : LocState FS) → ∀ cf d {h} {x : MV ⌜ flatB b ⌝} {wx : List W}
            → VW h x wx → SlotsAt (LocState.stackMem st cf) d wx → present (readTyped A (AtStack cf d) st) ≡ true
            → ∀ rest → Σ _ λ v → decodeWs b (wx ++ rest) ≡ just (v , rest)
  read-back (ST.b-var {i = ()} _)
  read-back ST.b-Unit    wt st cf d vone sx p rest = _ , refl
  read-back ST.b-Int     wt st cf d (vbase {x = n}) (e , _) p rest =
    int-word (wordOf n) rest (subst (λ z → present (readTyped-int z) ≡ true) e p)
  read-back ST.b-Float   wt st cf d (vbase {x = n}) (e , _) p rest =
    flt-word (wordOf n) rest (subst (λ z → present (readTyped-float z) ≡ true) e p)
  read-back ST.b-Void    () st cf d px sx p rest
  read-back (ST.b-+ _ _) () st cf d px sx p rest
  read-back (ST.b-* {A = A₁} {B = B₁} a b) wt st cf d (vpair {wa = wa} {wb} pa pb) sx p rest =
    (proj₁ ra , proj₁ rb)
    , trans (cong (decodeWs (ST.b-* a b)) (Data.List.Properties.++-assoc wa wb rest))
        (trans (cong (decPair (decodeWs b)) (proj₂ ra)) (cong (decPair2 (proj₁ ra)) (proj₂ rb)))
    where
      ln : length wa ≡ tsize A₁
      ln = trans (vw-len pa) (sym (tsize-wsz {FS} a))
      ra = read-back a (∧-l {wordsA a} wt) st cf d pa (proj₁ (slots-++ wa wb sx)) (comb-l _ _ p) (wb ++ rest)
      rb = read-back b (∧-r {wordsA a} wt) st cf (tsize A₁ + d) pb
             (subst (λ z → SlotsAt (LocState.stackMem st cf) (z + d) wb) ln (proj₂ (slots-++ wa wb sx)))
             (comb-r _ _ p) rest

  -- ★ the sigop's argument at its state decodes: its words do
  arg-back : ∀ {A} (b : ST.Base ST.∅ₖ A) → wordsA b ≡ true → (fs : FlatState) (v : StoredValue FS) → ∀ {h} {x : MV ⌜ flatB b ⌝} {ws : List W}
           → VW h x ws → SlotsAt (slot fs) 0 ws
           → present (decode-at b (argV b fs 0 ws) (at-arg fs v)) ≡ true
           → present (decodeWs b ws) ≡ true
  arg-back (ST.b-var {i = ()} _)
  arg-back ST.b-Unit    wt fs v vone sx p = refl
  arg-back ST.b-Int     wt fs v (vbase {x = n}) sx p = int-reg (wordOf n) (at-arg fs v) p
  arg-back ST.b-Float   wt fs v (vbase {x = n}) sx p = flt-reg (wordOf n) (at-arg fs v) p
  arg-back ST.b-Void    () fs v px sx p
  arg-back (ST.b-+ _ _) () fs v px sx p
  arg-back b@(ST.b-* l r) wt fs v {ws = ws} px sx p =
    subst (λ z → present (decodeWs b z) ≡ true) (Data.List.Properties.++-identityʳ ws)
      (cong present (proj₂ (read-back b wt (at-arg fs v) (AllocState.current-frame (falloc fs)) 0 px sx p [])))

  -- a pure sigop that does not halt decodes its argument (D392)
  pure-dec : ∀ {A B} (e : EffectShape B) (si : SigOpInfo A B) (st : LocState FS) → pureS e ≡ true
           → exec-sigop-halts-of e si st ≡ false
           → present (decode-at (SigOpInfo.baseA si) (readReg (LocState.regs st) Input1) st) ≡ true
  pure-dec Pure      si st _  h = read-present (decode-at (SigOpInfo.baseA si) (readReg (LocState.regs st) Input1) st) h
  pure-dec (Emits _) si st () h
  pure-dec (Halts _) si st () h
  pure-dec Answers   si st () h

  -- ★★ a register-shaped sigop at its argument set, not halting there: its argument's words decode
  reg-in : ∀ {A B} (si : SigOpInfo A B) (fs : FlatState) (ws : List W) → ∀ {h} {x : MV ⌜ flatB (SigOpInfo.baseA si) ⌝}
         → VW h x ws → SlotsAt (slot fs) 0 ws
         → pureS (effect si) ≡ true → wordsA (SigOpInfo.baseA si) ≡ true
         → exec-sigop-halts si (at-arg fs (argV (SigOpInfo.baseA si) fs 0 ws)) ≡ false
         → present (decodeWs (SigOpInfo.baseA si) ws) ≡ true
  reg-in si fs ws px sx pe wt hf =
    arg-back (SigOpInfo.baseA si) wt fs (argV (SigOpInfo.baseA si) fs 0 ws) px sx
      (pure-dec (effect si) si (at-arg fs (argV (SigOpInfo.baseA si) fs 0 ws)) pe hf)

  ----------------------------------------------------------------------
  -- ★ THE ANSWER IN MEMORY: the contract's answer at `argD` is the machine's
  ----------------------------------------------------------------------

  private
    ans-in : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
           → kind (SigOpInfo.conB (Sig.info s)) ≡ k-mem
           → Armed s ws m (fsOf (bufIn 0 ws m))
           → (length ws Data.Nat.<ᵇ AllocState.frame-slots (Mem.alloc (bufIn 0 ws m))) ≡ true
           → VW (LocState.heapMem (Mem.loc m)) x ws
           → OpValN true s x y E (fsOf (bufIn 0 ws m))
           → Σ _ λ v → sigop-answer (Sig.info s)
                 (Mem.loc (ansM (kind (SigOpInfo.conB (Sig.info s))) (length ws) (argM (kind (SigOpInfo.baseA (Sig.info s))) ws (bufIn 0 ws m)))) ≡ just v
    ans-in s ws m km A ba vx C = proj₁ an , trans (cong (sigop-answer (Sig.info s)) eqL) (proj₂ an)
      where
        fs = fsOf (bufIn 0 ws m)
        a  = length ws
        sA = arg s fs 0 ws
        R  = C 0 a ws (vw-flat (sdom s) vx) (Armed.a-slots A)
        an = proj₁ (proj₂ (proj₂ R))
        eqL : Mem.loc (ansM (kind (SigOpInfo.conB (Sig.info s))) a (argM (kind (SigOpInfo.baseA (Sig.info s))) ws (bufIn 0 ws m)))
              ≡ argD s fs 0 a ws
        eqL = trans (cong (λ k → Mem.loc (ansM k a (argM (kind (SigOpInfo.baseA (Sig.info s))) ws (bufIn 0 ws m)))) km)
                (trans (cong (λ z → Mem.loc (run (lea-slot a) z)) (Armed.a-arg A))
                       (cong Mem.loc (lea-run a (mem sA (falloc fs)) ba)))

    -- the buffer past the argument's, inside the frame
    gate-a : ∀ (s : Sig) ws m → (A : Armed s ws m (fsOf (bufIn 0 ws m))) → suc (length ws) ≤ AllocState.frame-slots (Mem.alloc m)
           → (length ws Data.Nat.<ᵇ AllocState.frame-slots (Mem.alloc (bufIn 0 ws m))) ≡ true
    gate-a s ws m A le =
      subst (λ al → (length ws Data.Nat.<ᵇ AllocState.frame-slots al) ≡ true) (sym (Armed.a-al A))
        (t≡ (Data.Nat.Properties.<⇒<ᵇ le))

  private
    -- (an answer in memory: a product's, a sum's; any other has none in memory)
    ans-ex : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
           → LocState.halted (Mem.loc m) ≡ false
           → needOp s (length ws) (wsz ⌜ scod s ⌝) ≤ AllocState.frame-slots (Mem.alloc m)
           → VW (LocState.heapMem (Mem.loc m)) x ws
           → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x y E fs)
           → AnsExV s ws m
    ans-ex (sig (mk-info' nm c bA (ST.b-var {i = ()} _)))
    ans-ex (sig (mk-info' nm c bA ST.b-Unit))  ws m hm nd vx C ()
    ans-ex (sig (mk-info' nm c bA ST.b-Void))  ws m hm nd vx C ()
    ans-ex (sig (mk-info' nm c bA ST.b-Int))   ws m hm nd vx C ()
    ans-ex (sig (mk-info' nm c bA ST.b-Float)) ws m hm nd vx C ()
    ans-ex s@(sig (mk-info' nm c bA (ST.b-* _ _))) ws m hm nd vx C _ =
      ans-in s ws m refl A (gate-a s ws m A (proj₂ (proj₂ (needs s (length ws) _ _ nd)) refl)) vx (C (fsOf (bufIn 0 ws m)) (Armed.a-log A))
      where A = Armed-at s ws m _ hm nd vx
    ans-ex s@(sig (mk-info' nm c bA (ST.b-+ _ _))) ws m hm nd vx C _ =
      ans-in s ws m refl A (gate-a s ws m A (proj₂ (proj₂ (needs s (length ws) _ _ nd)) refl)) vx (C (fsOf (bufIn 0 ws m)) (Armed.a-log A))
      where A = Armed-at s ws m _ hm nd vx

    -- (a register-shaped sigop: its answer not in memory, the contract's first fact: it does not halt)
    reg-ex : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
           → LocState.halted (Mem.loc m) ≡ false
           → needOp s (length ws) (wsz ⌜ scod s ⌝) ≤ AllocState.frame-slots (Mem.alloc m)
           → VW (LocState.heapMem (Mem.loc m)) x ws
           → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x y E fs)
           → pureW s ≡ true → RegInV s ws
    reg-ex s {x} {y} {E} ws m hm nd vx C rs =
      reg-in (Sig.info s) fs ws vx (Armed.a-slots A) (rs-pure s rs) (rs-words s rs)
        (proj₁ (R0 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A)))
      where
        A  = Armed-at s ws m (wsz ⌜ scod s ⌝) hm nd vx
        fs = fsOf (bufIn 0 ws m)
        R0 : OpValN false s x y E fs
        R0 = subst (λ k → OpValN k s x y E fs) (reg-mem (SigOpInfo.conB (Sig.info s)) (rs-reg s rs)) (C fs (Armed.a-log A))

  -- a scalar argument's word is there (its value's words)
  arg-vw : ∀ (s : Sig) {rd} {x : MV ⌜ sdom s ⌝} ws → VW rd x ws → ArgOK (kind (SigOpInfo.baseA (Sig.info s))) ws
  arg-vw (sig (mk-info' nm c (ST.b-var {i = ()} _) bB))
  arg-vw (sig (mk-info' nm c ST.b-Unit bB))    ws  v     = tt
  arg-vw (sig (mk-info' nm c ST.b-Void bB))    ws  v     = tt
  arg-vw (sig (mk-info' nm c ST.b-Int bB))     ._  vbase = tt
  arg-vw (sig (mk-info' nm c ST.b-Float bB))   ._  vbase = tt
  arg-vw (sig (mk-info' nm c (ST.b-* _ _) bB)) ws  v     = tt
  arg-vw (sig (mk-info' nm c (ST.b-+ _ _) bB)) ws  v     = tt

  -- a comparison's argument is a pair
  arg-cmp : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) ws → ArgOK (kind (SigOpInfo.baseA (Sig.info (opSig s (just o))))) ws
  arg-cmp (sig (mk-info' nm c (ST.b-* ST.b-Int ST.b-Int) bB))     (int-c op) ws = tt
  arg-cmp (sig (mk-info' nm c (ST.b-* ST.b-Float ST.b-Float) bB)) (flt-c op) ws = tt

  arg-op : ∀ (s : Sig) (mo : Maybe (CmpAt (Sig.sA s))) {rd} {x : MV ⌜ sdom s ⌝} ws → VW rd x ws → ArgOK (kind (SigOpInfo.baseA (Sig.info (opSig s mo)))) ws
  arg-op s nothing  ws v = arg-vw s ws v
  arg-op s (just o) ws v = arg-cmp s o ws

  -- ★ a frame covering its buffer (`Lower.needOp`) holds the buffer's addresses
  fit-need : ∀ (s : Sig) ws r (al : AllocState {FS}) → needOp s (length ws) r ≤ AllocState.frame-slots al
           → ArgOK (kind (SigOpInfo.baseA (Sig.info s))) ws → Fit s ws al
  fit-need s ws r al nd a = record
    { f-arg = a
    ; f-in  = lt (≤-trans (≤-trans (m≤m⊔n 1 (length ws + r)) (m≤m⊔n (1 ⊔ (length ws + r)) out)) nd)
    ; f-out = λ q → lt (≤-trans (subst (λ b → suc (length ws) ≤ (if b then suc (length ws) else 0)) (sym (mem-in (SigOpInfo.conB (Sig.info s)) q)) ≤-refl)
                                (≤-trans (m≤n⊔m (1 ⊔ (length ws + r)) out) nd))
    ; f-len = ≤-trans (≤-trans (m≤m+n (length ws) r) (m≤n⊔m 1 (length ws + r))) (≤-trans (m≤m⊔n (1 ⊔ (length ws + r)) out) nd) }
    where
      open import Data.Nat using (_⊔_; _+_; _<ᵇ_)
      open import Data.Nat.Properties using (≤-trans; ≤-refl; m≤m⊔n; m≤n⊔m; m≤m+n; <⇒<ᵇ)
      out = if inMem (SigOpInfo.conB (Sig.info s)) then suc (length ws) else 0
      T-true : ∀ {b} → Data.Bool.T b → b ≡ true
      T-true {true} _ = refl
      lt : ∀ {a n} → suc a ≤ n → (a <ᵇ n) ≡ true
      lt l = T-true (<⇒<ᵇ l)
      mem-in : ∀ {A} (b : ST.Base ST.∅ₖ A) → kind b ≡ k-mem → inMem b ≡ true
      mem-in (ST.b-var {i = ()} _)
      mem-in ST.b-Unit    ()
      mem-in ST.b-Void    ()
      mem-in ST.b-Int     ()
      mem-in ST.b-Float   ()
      mem-in (ST.b-* _ _) _ = refl
      mem-in (ST.b-+ _ _) _ = refl

  -- a word SigOp has no buffer
  fit-w : ∀ (s : Sig) ws (al : AllocState {FS}) → pureW s ≡ true → pureW s ≡ false → Fit s ws al
  fit-w s ws al q n = case trans (sym q) n of λ ()

  -- ★★ AN OP'S RESIDUE (not a comparison): by the contract at the machine's history, in a frame covering its buffer
  op-res : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
         → LocState.halted (Mem.loc m) ≡ false
         → needOp s (length ws) (wsz ⌜ scod s ⌝) ≤ AllocState.frame-slots (Mem.alloc m)
         → VW (LocState.heapMem (Mem.loc m)) x ws
         → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x y E fs)
         → OpEx s ws m
  op-res s ws m hm nd vx C = opx (ans-ex s ws m hm nd vx C) (reg-ex s ws m hm nd vx C) (λ _ → fit-need s ws (wsz ⌜ scod s ⌝) (Mem.alloc m) nd (arg-vw s ws vx))

  private
    -- a word SigOp's answer is not in memory (its codomain a register's)
    ans-w : ∀ (s : Sig) ws m → pureW s ≡ true → AnsExV s ws m
    ans-w (sig (mk-info' nm c bA (ST.b-var {i = ()} _)))
    ans-w (sig (mk-info' nm c bA ST.b-Unit))  ws m q ()
    ans-w (sig (mk-info' nm c bA ST.b-Void))  ws m q ()
    ans-w (sig (mk-info' nm c bA ST.b-Int))   ws m q ()
    ans-w (sig (mk-info' nm c bA ST.b-Float)) ws m q ()
    ans-w s@(sig (mk-info' nm c bA (ST.b-* _ _))) ws m q _ = case rs-reg s q of λ ()
    ans-w s@(sig (mk-info' nm c bA (ST.b-+ _ _))) ws m q _ = case rs-reg s q of λ ()

  -- ★ (plan 0.159 route 1) …and a WORD SigOp's residue needs no frame: its answer is not in memory, its argument's
  -- decoding reads the words only (the residue at a ghost memory with the buffer's slots)
  op-resW : ∀ (s : Sig) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
          → LocState.halted (Mem.loc m) ≡ false
          → VW (LocState.heapMem (Mem.loc m)) x ws
          → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x y E fs)
          → pureW s ≡ true → OpEx s ws m
  op-resW s ws m hm vx C q = opx (ans-w s ws m q) (OpEx.x-dec (op-res s ws m′ hm Data.Nat.Properties.≤-refl vx C)) (fit-w s ws (Mem.alloc m) q)
    where
      m′ : Mem
      m′ = record m { alloc = record (Mem.alloc m) { frame-slots = needOp s (length ws) (wsz ⌜ scod s ⌝) } }

  private
    cmp-reg : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
            → LocState.halted (Mem.loc m) ≡ false
            → needOp (opSig s (just o)) (length ws) 1 ≤ AllocState.frame-slots (Mem.alloc m)
            → VW (LocState.heapMem (Mem.loc m)) x ws
            → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValM s (just o) x y E fs)
            → pureW (opSig s (just o)) ≡ true → RegInV (opSig s (just o)) ws
    cmp-reg s@(sig (mk-info' nm c (ST.b-* ST.b-Int ST.b-Int) bB)) o@(int-c op) ws m hm nd vx C rs =
      reg-in (Sig.info (opSig s (just o))) fs ws vx (Armed.a-slots A) (rs-pure (opSig s (just o)) rs) (rs-words (opSig s (just o)) rs)
        (proj₁ (C fs (Armed.a-log A) 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A)))
      where
        fs = fsOf (bufIn 0 ws m)
        A  = Armed-at (opSig s (just o)) ws m 1 hm nd vx
    cmp-reg s@(sig (mk-info' nm c (ST.b-* ST.b-Float ST.b-Float) bB)) o@(flt-c op) ws m hm nd vx C rs =
      reg-in (Sig.info (opSig s (just o))) fs ws vx (Armed.a-slots A) (rs-pure (opSig s (just o)) rs) (rs-words (opSig s (just o)) rs)
        (proj₁ (C fs (Armed.a-log A) 0 ws (vw-flat (sdom s) vx) (Armed.a-slots A)))
      where
        fs = fsOf (bufIn 0 ws m)
        A  = Armed-at (opSig s (just o)) ws m 1 hm nd vx

  -- ★★ A COMPARISON'S RESIDUE: its block's sigop answers an `Int` (none in memory), its argument decodes
  cmp-res : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
          → LocState.halted (Mem.loc m) ≡ false
          → needOp (opSig s (just o)) (length ws) 1 ≤ AllocState.frame-slots (Mem.alloc m)
          → VW (LocState.heapMem (Mem.loc m)) x ws
          → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValM s (just o) x y E fs)
          → OpEx (opSig s (just o)) ws m
  cmp-res s o ws m hm nd vx C = opx (λ ()) (cmp-reg s o ws m hm nd vx C) (λ _ → fit-need (opSig s (just o)) ws 1 (Mem.alloc m) nd (arg-cmp s o ws))

  -- ★ (route 1) …and with no frame when its block SigOp is a word SigOp (the residue at a ghost memory)
  cmp-resW : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {y : MV ⌜ scod s ⌝} {E} ws m
           → LocState.halted (Mem.loc m) ≡ false
           → VW (LocState.heapMem (Mem.loc m)) x ws
           → (∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValM s (just o) x y E fs)
           → pureW (opSig s (just o)) ≡ true → OpEx (opSig s (just o)) ws m
  cmp-resW s o ws m hm vx C q = opx (λ ()) (cmp-reg s o ws m′ hm Data.Nat.Properties.≤-refl vx C) (fit-w (opSig s (just o)) ws (Mem.alloc m) q)
    where
      m′ : Mem
      m′ = record m { alloc = record (Mem.alloc m) { frame-slots = needOp (opSig s (just o)) (length ws) 1 } }
