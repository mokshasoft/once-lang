-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedLive — plan 0.159 step 4a (3e): THE RELATION PAST A PUSH AND A POP, THE PUSHED FRAMES OFF. `FramedJoint` has
-- the running function's part (`Run`); here the whole of `Assemble.Live`: the suspended callers' chain and the words they
-- pushed lie at or above the function's own frame, and the word pushed goes below it (`push-live`). Past a pop its word is in the
-- name's register (`pop-live-reg`) or its slot, which is none of theirs (`pop-live-slot`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.FramedLive (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
  (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ)) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ)
  (image : AbstractTrace) where

import Data.Nat
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (true; false)
open import Data.Nat.Base using (_<ᵇ_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-refl)
open import Data.List.Base using ([]; _∷_; length)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst; _≢_)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.SavedFrames {FS} using (savedOf)
open Once.LinCore.VCode.Syntax fmt using (VFun; VIns; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Alloc fmt using (defI; copyOf)
open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (Kept)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (stack-frame; stack-other)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.FramedCells fmt {FS} using (≺-≢)
import Once.LinCore.VCode.Emit.FramedJoint
open FrameSemantics FS using (Frame; _≺_; ≺-trans)
open FlatMachine {FS} using (FlatState; module FlatState; pop-mem)
open FlatState using (floc; falloc)
open Assemble ldConst fr VP k ro H image
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; set)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS)
open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; PushedIn; pushed-up; chain-keep)

-- `FramedJoint` at a function's parameters
module FJ (P : FunP) = Once.LinCore.VCode.Emit.FramedJoint.FramedJoint fmt {FS} ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
                         (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P)

push-live : ∀ (i : VIns ℕ) x g r {c frm bl e m m₁ st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs)
          → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e m₁ st → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
          → CFu.seqI (Live.P L) i c ≡ true → defI i ≡ [] → g ≺ AllocState.current-frame (falloc fs)
          → FJ.GpKept (Live.P L) r (LocState.regs (floc fs)) → Kept k (FunP.h (Live.P L)) (LocState.regs (floc fs)) r
          → Live (vstate frm bl c e (FJ.offM (Live.P L) g x m) st) (FJ.offF (Live.P L) g x r (length (CE.insC (Live.P L) i)) fs)
push-live i x g r {c} {frm} {bl} {e} {m} {m₁} {st} {fs} L eq ow sq d lt gk kp =
  record { P = P ; run = FJ.push-off P i c frm bl e m st fs g x r (Live.run L) sq d (≺-≢ lt) gk
         ; frames = frames′ ; frm = Live.frm L ; place = proj₁ (proj₁ a) ; own = proj₂ a ; rok = Live.rok L ; vstk = vstk′ }
  where
    P = Live.P L
    s₁ = record (floc fs) { regs = r }
    fs′ = FJ.offF P g x r (length (CE.insC P i)) fs
    cur = AllocState.current-frame (falloc fs)
    a : AtO P st (vstate frm bl c e m₁ st)
    a = subst (AtO P st) eq ow
    frames′ : Frames (FunP.B P) (keepsA P) (FunP.h P) st fs′
    frames′ = chain-keep {fs = fs} {fs′} kp (stack-frame s₁ g 0 x cur (FunP.B P) (≺-≢ lt))
                         (λ f j l → stack-frame s₁ g 0 x f j (≺-≢ (≺-trans lt l))) (Live.frames L)
    -- the words the callers pushed: at or above the function's frame
    off : ∀ f → PushedIn cur (proj₁ (savedOf (falloc fs))) (proj₂ (savedOf (falloc fs))) f → g ≺ f
    off f p = by (pushed-up (Live.frames L) p)
      where
        by : _ → g ≺ f
        by (inj₁ refl) = lt
        by (inj₂ l)    = ≺-trans lt l
    vstk′ : VStk (vstate frm bl c e (FJ.offM P g x m) st) fs′
    vstk′ = vstkC (λ f p → trans (stack-frame (Mem.loc m) g 0 x f 0 (≺-≢ (off f p)))
                                 (trans (VStk.at (Live.vstk L) f p) (sym (stack-frame s₁ g 0 x f 0 (≺-≢ (off f p))))))
                  (λ f p w q → VStk.wns (Live.vstk L) f p w (trans (sym (stack-frame s₁ g 0 x f 0 (≺-≢ (off f p)))) q))

-- ★ … nothing pushed
skip-live : ∀ (i : VIns ℕ) r {c frm bl e m m₁ st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs)
          → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e m₁ st → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
          → CFu.seqI (Live.P L) i c ≡ true → defI i ≡ []
          → FJ.GpKept (Live.P L) r (LocState.regs (floc fs)) → Kept k (FunP.h (Live.P L)) (LocState.regs (floc fs)) r
          → Live (vstate frm bl c e m st) (record fs { floc = record (floc fs) { regs = r } ; fpc = FlatState.fpc fs Data.Nat.+ length (CE.insC (Live.P L) i) })
skip-live i r {c} {frm} {bl} {e} {m} {m₁} {st} {fs} L eq ow sq d gk kp =
  record { P = P ; run = FJ.skip-off P i c frm bl e m st fs r (Live.run L) sq d gk
         ; frames = chain-keep {fs = fs} {record fs { floc = record (floc fs) { regs = r } ; fpc = FlatState.fpc fs Data.Nat.+ length (CE.insC P i) }} kp refl (λ _ _ _ → refl) (Live.frames L)
         ; frm = Live.frm L ; place = proj₁ (proj₁ a) ; own = proj₂ a ; rok = Live.rok L
         ; vstk = vstkC (VStk.at (Live.vstk L)) (VStk.wns (Live.vstk L)) }
  where
    P = Live.P L
    a : AtO P st (vstate frm bl c e m₁ st)
    a = subst (AtO P st) eq ow

-- ★ THE POP, into a register
pop-live-reg : ∀ (i : VIns ℕ) d v {c frm bl e m e₁ m₁ st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs)
             → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e₁ m₁ st → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
             → CFu.seqI (Live.P L) i c ≡ true → defI i ≡ d ∷ [] → copyOf i ≡ [] → (FunP.col (Live.P L) d <ᵇ k) ≡ true → NS v
             → Kept k (FunP.h (Live.P L)) (LocState.regs (floc fs)) (writeReg (LocState.regs (floc fs)) (Gp (FunP.col (Live.P L) d)) v)
             → Live (vstate frm bl c (set e d v) (FJ.popM′ (Live.P L) v m) st) (FJ.popR (Live.P L) v (FunP.col (Live.P L) d) (length (CE.insC (Live.P L) i)) fs)
pop-live-reg i d v {c} {frm} {bl} {e} {m} {e₁} {m₁} {st} {fs} L eq ow sq df cp rk nv kp =
  record { P = P ; run = FJ.pop-off-reg P i d v c frm bl e m st fs (Live.run L) sq df cp rk nv
         ; frames = chain-keep {fs = fs} {fs′} kp refl (λ _ _ _ → refl) (Live.frames L)
         ; frm = Live.frm L ; place = proj₁ (proj₁ a) ; own = proj₂ a ; rok = Live.rok L
         ; vstk = vstkC (VStk.at (Live.vstk L)) (VStk.wns (Live.vstk L)) }
  where
    P = Live.P L
    fs′ = FJ.popR P v (FunP.col P d) (length (CE.insC P i)) fs
    a : AtO P st (vstate frm bl c e₁ m₁ st)
    a = subst (AtO P st) eq ow

-- ★ … into a slot of the function's frame
pop-live-slot : ∀ (i : VIns ℕ) d v {c frm bl e m e₁ m₁ st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs)
              → stepS VP (vstate frm bl (i ⨾ c) e m st) ≡ vstate frm bl c e₁ m₁ st → AtO (Live.P L) st (stepS VP (vstate frm bl (i ⨾ c) e m st))
              → CFu.seqI (Live.P L) i c ≡ true → defI i ≡ d ∷ [] → copyOf i ≡ [] → (FunP.col (Live.P L) d <ᵇ k) ≡ false → NS v
              → Kept k (FunP.h (Live.P L)) (LocState.regs (floc fs)) (writeReg (LocState.regs (floc fs)) Output v)
              → Live (vstate frm bl c (set e d v) (FJ.popM′ (Live.P L) v m) st)
                     (FJ.popS (Live.P L) v (slot k (FunP.B (Live.P L)) (FunP.col (Live.P L) d)) (length (CE.insC (Live.P L) i)) fs)
pop-live-slot i d v {c} {frm} {bl} {e} {m} {e₁} {m₁} {st} {fs} L eq ow sq df cp sk nv kp =
  record { P = P ; run = FJ.pop-off-slot P i d v c frm bl e m st fs (Live.run L) sq df cp sk nv
         ; frames = chain-keep {fs = fs} {fs′} kp (stack-other s₁ cur j v cur (FunP.B P) buf)
                               (λ f j′ l → stack-frame s₁ cur j v f j′ (≺-≢ l)) (Live.frames L)
         ; frm = Live.frm L ; place = proj₁ (proj₁ a) ; own = proj₂ a ; rok = Live.rok L
         ; vstk = vstkC (λ f p → trans (VStk.at (Live.vstk L) f p) (sym (zero f))) (λ f p w q → VStk.wns (Live.vstk L) f p w (trans (sym (zero f)) q)) }
  where
    P = Live.P L
    j = slot k (FunP.B P) (FunP.col P d)
    cur = AllocState.current-frame (falloc fs)
    s₁ = pop-mem Output (just v) (floc fs)
    fs′ = FJ.popS P v j (length (CE.insC P i)) fs
    a : AtO P st (vstate frm bl c e₁ m₁ st)
    a = subst (AtO P st) eq ow
    buf : j ≢ FunP.B P
    buf q = slot-past k (FunP.B P) (FunP.col P d) ≤-refl (sym q)
    nz : j ≢ 0
    nz q = slot-past k (FunP.B P) (FunP.col P d) (s≤s z≤n) (sym q)
    zero : ∀ f → LocState.stackMem (floc fs′) f 0 ≡ LocState.stackMem (floc fs) f 0
    zero f = stack-other s₁ cur j v f 0 nz
