-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedRel — plan 0.159 step 4a (3e): ★ THE RELATION WHILE A FRAMED FUNCTION RUNS. Its pushed words lie
-- under its own frame. Both machines' states are plain ones with those frames on (`FLive`): the plain pair related as ever
-- (`Assemble.Live`), by the plain program `C` (`progC`); the emitted program is `R` (`progR`), which reads the function's slots
-- through a register. The words themselves are `FramedCells.Cells`.
--
-- `steady`: a segment the step theorem answers for the plain pair, of steps that move no frame, is one of the emitted
-- program's from the pair with the frames on.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; _<ᵇ_; z≤n; s≤s)
open import Data.List.Base using (List)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Emit.FramedChain
import Once.LinCore.VCode.Emit.FramedStep

module Once.LinCore.VCode.Emit.FramedRel (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C R : AbstractTrace) (owner : EntryId)
  -- the framed function that runs: itself, its frame, its body's pcs in both programs
  (F : Once.LinCore.VCode.Syntax.VFun fmt ℕ) (FR : ℕ) (In : ℕ → Set)
  (tw : ∀ A → Once.LinCore.VCode.Emit.FramedChain.Twin fmt {FS} ldConst k ro H FR A C R In) where

import Data.Nat
open import Data.Nat.Properties using (m<n⇒m<1+n)
open import Data.Bool.Base using (true; false; _∨_; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Base using (just)
open import Relation.Nullary using (Dec; yes; no)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open Once.LinCore.VCode.Syntax fmt using (VFun; module Step; module Machine)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; Obs; vctrl; vctrls; ctrlC)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Seg; module Seg; Quiet; unmoved)
open import Once.LinCore.VCode.Emit.Steady {FS} using (shifts; steady-mv)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; module Frames; onto; module Based; based)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (own; Grown; none; more; Asc; low-asc; above)
open import Once.LinCore.VCode.Emit.FramedCells fmt {FS} using (Cells; cells-keep)
open import Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H FR using (At; module At; at-st; Same; module Same; carry; Fit; f-one; f-move)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst using (ontoV)
open import Once.LinCore.VCode.Emit.FramedGood fmt {FS} ldConst fr VP k ro H C owner using (Along; GoodS; good-step; step-onto; steps-onto; steps-k0)
open import Once.LinCore.VCode.Emit.FramedCode fmt {FS} ldConst k ro H FR using (o-get; o-put; m-push; m-pop; Low)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (rF)
open FrameSemantics FS using (_≟F_)
open ExecFinal {FS} using (in-window; live-frames)
open AbstractExec {FS} using (reg-rd)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (FlatState; module FlatState; fetch)
open FlatState using (floc; falloc; fpc)
open AllocState using (current-frame; saved-frames; frame-slots)
open Assemble ldConst fr VP k ro H C using (Live; module Live; Rel; LitC; module CJ)
open Stopped ldConst using (Stop; module Stop)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (module Mem)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepS; stepsS)
module PL = Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP

record FLive (σ : VState) (fs : FlatState) : Set where
  constructor flive
  field
    A     : Frames
    σ₀    : VState
    fs₀   : FlatState
    on-v  : σ ≡ ontoV fr VP A σ₀
    on-f  : fs ≡ onto A fs₀
    live  : Live σ₀ fs₀
    grown : Grown (falloc fs₀) A
    asc   : Asc (current-frame (falloc fs₀)) (saved-frames (falloc fs₀))
    cells : Cells (locOf ldConst fr σ₀) (floc fs₀) grown
    at    : At A C R In fs₀
    place : PL.At F σ₀

-- … or both machines stopped, alike
FRel : VState → FlatState → Set
FRel σ fs = FLive σ fs ⊎ Stop (VState.vmem σ) fs

-- no name and no heap word a stack pointer
live-good : ∀ {σ fs} → Live σ fs → GoodS σ
live-good L = inj₂ (CJ.Run.ns {Live.P L} (Live.run L) , CJ.Run.hns {Live.P L} (Live.run L))

private
  t≢f : true ≡ false → ⊥
  t≢f ()

  running : ∀ {σ fs} → Rel σ fs → LocState.halted (floc fs) ≡ false → Live σ fs
  running (inj₁ L) h = L
  running (inj₂ S) h = ⊥-elim (t≢f (trans (sym (Stop.f-halted S)) h))

  -- the frames of two states the same: what was pushed on one is pushed on the other
  grown-own : ∀ {al al′ A} → own al′ ≡ own al → Grown al A → Grown al′ A
  grown-own {al} {al′} e none = subst (Grown al′) e none
  grown-own e (more G) = more (grown-own e G)

  cells-own : ∀ {al al′ A s t} (e : own al′ ≡ own al) (G : Grown al A) → Cells s t G → Cells s t (grown-own {al} {al′} e G)
  cells-own {al} {al′} {s = s} {t} e none c = at-own e
    where
      at-own : ∀ {B} (q : own al′ ≡ B) → Cells s t (subst (Grown al′) q none)
      at-own refl = _
  cells-own e (more G) (w , c) = w , cells-own e G c

  asc-own : ∀ {al al′} → own al′ ≡ own al → Asc (current-frame al) (saved-frames al) → Asc (current-frame al′) (saved-frames al′)
  asc-own e a = subst (λ B → Asc (Frames.cur B) (Frames.saved B)) (sym e) a

  along-≤ : ∀ {m n σ} → m ≤ n → Along n σ → Along m σ
  along-≤ le L j l = L j (Data.Nat.Properties.≤-trans l le)

  vctrls-onto : LitC → ∀ A n {σ} → Along n σ → GoodS σ → vctrls ldConst fr VP n (ontoV fr VP A σ) ≡ vctrls ldConst fr VP n σ
  vctrls-onto lc A zero    L g = refl
  vctrls-onto lc A (suc n) {σ} L g =
    cong₂ _+_ refl (trans (cong (vctrls ldConst fr VP n) (step-onto A (L 0 (s≤s Data.Nat.z≤n)) g))
                          (vctrls-onto lc A n (λ j l → L (suc j) (s≤s l)) (good-step lc {σ} (L 0 (s≤s Data.Nat.z≤n)) g)))

-- ★ THE STEADY SEGMENT
steady : LitC → ∀ {σ fs} (f : FLive σ fs) (g : Seg {FS} ldConst fr VP C Rel (FLive.σ₀ f) (FLive.fs₀ f))
       → Along (suc (Seg.K g)) (FLive.σ₀ f) → PL.At F (stepsS VP (suc (Seg.K g)) (FLive.σ₀ f))
       → shifts (Seg.ch g) ≡ 0 → LocState.halted (floc (Seg.fs′ g)) ≡ false → Seg {FS} ldConst fr VP R FRel σ fs
steady lc (flive A σ₀ fs₀ refl refl L G a c S p) g W p′ z h = record
  { K = K ; M = Seg.M g ; fs′ = onto A fs₁ ; ch = proj₁ X
  ; rel = inj₁ (flive A σ₁ fs₁ (on (suc K) Data.Nat.Properties.≤-refl) refl (running (Seg.rel g) h) (grown-own e G) (asc-own {falloc fs₀} {falloc fs₁} e a) (cells-own e G cells′)
                (proj₁ (proj₂ (proj₂ (proj₂ X)))) p′)
  ; ctl = subst₂ _≤_ (sym (vctrls-onto lc A (suc K) W good)) (sym (proj₁ (proj₂ X))) (Seg.ctl g)
  ; qt  = λ j l → quiet j l (Seg.qt g j l)
  ; mv  = steady-mv (proj₁ X) (unmoved (VState.code (ontoV fr VP A σ₀))) (proj₁ (proj₂ (proj₂ X))) }
  where
    K    = Seg.K g
    fs₁  = Seg.fs′ g
    σ₁   = stepsS VP (suc K) σ₀
    good = live-good L
    X    = carry A C R In (tw A) (Seg.ch g) z h S
    sm   = proj₂ (proj₂ (proj₂ (proj₂ X)))
    e    = Same.frames sm
    on : ∀ n → n ≤ suc K → stepsS VP n (ontoV fr VP A σ₀) ≡ ontoV fr VP A (stepsS VP n σ₀)
    on n le = steps-onto lc A n (along-≤ le W) good
    cells′ : Cells (locOf ldConst fr σ₁) (floc fs₁) G
    cells′ = cells-keep G (λ g′ _ → steps-k0 lc (suc K) W good g′) (λ g′ l → Same.below sm (low-asc (falloc fs₀) a) g′ l 0) c
    obs-on : ∀ n → n ≤ suc K → Obs ldConst fr (locOf ldConst fr (stepsS VP n (ontoV fr VP A σ₀))) ≡ Obs ldConst fr (locOf ldConst fr (stepsS VP n σ₀))
    obs-on n le = cong (λ τ → Obs ldConst fr (locOf ldConst fr τ)) (on n le)
    quiet : ∀ j → j < K → Quiet {FS} ldConst fr VP K σ₀ j → Quiet {FS} ldConst fr VP K (ontoV fr VP A σ₀) j
    quiet j l (inj₁ q)        = inj₁ (trans (obs-on (suc j) (m<n⇒m<1+n l)) (trans q (sym (obs-on (suc K) Data.Nat.Properties.≤-refl))))
    quiet j l (inj₂ (q , v)) = inj₂ (trans q (sym (obs-on (suc j) (m<n⇒m<1+n l))) , trans (vctrls-onto lc A (suc j) (along-≤ (m<n⇒m<1+n l) W) good) v)

----------------------------------------------------------------------
-- what its pushes and pops share
----------------------------------------------------------------------

-- a slot of the current frame is live
own-in : ∀ (al : AllocState {FS}) j → (j <ᵇ frame-slots al) ≡ true → in-window (live-frames al) (current-frame al) j ≡ true
own-in al j lt = at (current-frame al ≟F current-frame al)
  where
    at : ∀ (d : Dec (current-frame al ≡ current-frame al)) → win-pick d (j <ᵇ frame-slots al) (in-window (AllocState.saved-frames al) (current-frame al) j) ≡ true
    at (yes refl) = cong (_∨ in-window (AllocState.saved-frames al) (current-frame al) j) lt
    at (no ne)    = ⊥-elim (ne refl)

free-ctl : ∀ {σ : VState} {n} → ctrlC {FS} ldConst fr (VState.code σ) ≡ 0 → vctrl {FS} ldConst fr σ ≤ n
free-ctl {σ} z = subst (_≤ _) (sym (by σ z (LocState.halted (Mem.loc (VState.vmem σ))))) z≤n
  where
    by : ∀ τ → ctrlC {FS} ldConst fr (VState.code τ) ≡ 0 → ∀ b → (if b then 0 else ctrlC {FS} ldConst fr (VState.code τ)) ≡ 0
    by τ z′ true  = refl
    by τ z′ false = z′

-- ★ the frame register after a step that leaves it as it was, whatever is pushed
at-past : ∀ {A B fs₀} lc p → Asc (current-frame (falloc fs₀)) (saved-frames (falloc fs₀)) → Grown (falloc fs₀) B → At A C R In fs₀
        → readReg (LocState.regs lc) rF ≡ readReg (LocState.regs (floc fs₀)) rF → reg-rd lc rF ≡ reg-rd (floc fs₀) rF → In p
        → At B C R In (record fs₀ { floc = lc ; fpc = p })
at-past {A} {B} {fs₀} lc p a G S w r n =
  at-st (At.slots S) (based (trans w (Based.word (At.base S))) (trans r (Based.rd (At.base S))) (λ j lt → up (current-frame (falloc fs₀)) j (own-in (falloc fs₀) j lt))) up n
  where
    up = above {falloc fs₀} {B} (low-asc (falloc fs₀) a) G

-- what the twin says of an instruction at a pc of the body: a slot read is inside its frame
in-FR : ∀ {A pc j r} → Fit A C R In pc (instr-load (s-word (p-slot j)) r) → (j <ᵇ FR) ≡ true
in-FR (f-one (o-get j r lt _) _ _ _) = lt
in-FR (f-move () _ _)

-- a push is in the emitted program as it is, and the body runs on past it
moved : ∀ {A pc r} → Fit A C R In pc (instr-ctrl (c-push r))
      → (fetch R pc ≡ just (instr-ctrl (c-push r))) × In (suc pc)
moved (f-one () _ _ _)
moved (f-move _ f n) = f , n refl

moved-at : ∀ {A pc r j} → Fit A C R In pc (instr-ctrl (c-push-at r j)) → (fetch R pc ≡ just (instr-ctrl (c-push-at r j))) × In (suc pc)
moved-at (f-one () _ _ _)
moved-at (f-move _ f n) = f , n refl

-- … a pop too, its register below the frame's
moved-pop : ∀ {A pc r} → Fit A C R In pc (instr-ctrl (c-pop r)) → (fetch R pc ≡ just (instr-ctrl (c-pop r))) × In (suc pc) × Low r
moved-pop (f-one () _ _ _)
moved-pop (f-move (m-pop r l) f n) = f , n refl , l

put-FR : ∀ {A pc j r} → Fit A C R In pc (instr-store r (p-slot j)) → (j <ᵇ FR) ≡ true
put-FR (f-one (o-put r j lt) _ _ _) = lt
put-FR (f-move () _ _)

ite : ∀ {X : Set} {b} {x y : X} → b ≡ true → (if b then x else y) ≡ x
ite refl = refl

itf : ∀ {X : Set} {b} {x y : X} → b ≡ false → (if b then x else y) ≡ y
itf refl = refl
