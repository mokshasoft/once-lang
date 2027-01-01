-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Enter (was `EmitEnter`, T4b) — plan 0.159 R4 (g) (D574): ★ A CALL'S ENTRY,
-- against the flat machine — the callee's parameters in.
--
-- The parameters taken in (`param1-core`, `paramsIn-core`) are `VCode.Emit.ParamsIn`; here, the call:
-- the entry run (`enter-core`) and `vcall`/`vcallc` in the joint.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_; _⊓_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻ˡ; ++⁻ʳ)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.LinCore.Core.FlatTypes using (Lit)

import Once.LinCore.VCode.Compile.Slot

module Once.LinCore.VCode.Emit.Enter (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Jump
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.Machine.LabelCount
import Once.LinCore.VCode.Emit.Vop
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel; stack-same)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (∧-t; module P)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (Holds)
open import Once.LinCore.VCode.Emit.Names fmt using (module Sets)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Other; Free; FreeB; NoPtrStore)
open import Once.LinCore.Moves {FS} using (store-frame)
open import Once.LinCore.VCode.Emit.ParamsIn fmt {FS} using (module EnterStep; module ToBufFrames)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open ExecFinal {FS} using (in-window; live-frames; exec-load-with-value; exec-load-at-resolved; frame-gate; stack-gate)
open AbstractExec {FS} using (load-src; reg-guard)
open FrameSemantics FS using (Frame)

-- clearing a frame keeps the others
clear-other : ∀ (sm : StackMem FS) f b f′ j → ¬ f ≡ f′ → MemOps.clear-frame {FS} sm f b f′ j ≡ sm f′ j
clear-other sm f b f′ j ne = at (FrameSemantics._≟F_ FS f f′) (Data.Nat.Properties._<?_ j b)
  where
    at : (d : Relation.Nullary.Dec (f ≡ f′)) (d′ : Relation.Nullary.Dec (j < b)) → MemOps.clear-frame-aux {FS} d d′ (sm f′ j) ≡ sm f′ j
    at (Relation.Nullary.yes e) _ = ⊥-elim (ne e)
    at (Relation.Nullary.no _)  _ = refl

-- ★ a straight step through its gate
run-cons : ∀ i t (fs : FlatState) → LocState.halted (floc fs) ≡ false → FlatMachine.gate-ok {FS} i (floc fs) (falloc fs) ≡ true
         → runS (i ∷ t) fs ≡ runS t (FlatMachine.straight-go {FS} i fs)
run-cons i t fs h g =
  trans (cong (λ b → if b then fs else runS t (flat-step-straight i fs)) h) (cong (λ G → runS t (straight-at G i fs)) g)

----------------------------------------------------------------------
-- ★★★ (D574) `vcall` IN THE JOINT: the caller suspended, the callee's `Run` and the frames above it
----------------------------------------------------------------------

open import Once.CCC.Label using (e-fn; e-thunk)
open import Data.Maybe.Base using (maybe′)
open import Once.Memory.HeapAddress using (heap-loc; sucHL; offsetHL)
open ExecFinal {FS} using (in-block?; heap-gate; exec-addr-at-resolved; exec-addr-in-block)
open import Data.Nat using (_∸_)
open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; module VFun; VBlock; module VBlock; VCode; VIns; vcall; vcallc; vcallt; _⨾_)
open import Once.LinCore.VCode.Emit.Placed fmt using (Pos; prevP)
import Once.LinCore.VCode.Emit.Placed
import Data.List.Properties
import Data.Bool
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; unionN; none; module Walk; defI; useI; copyOf; argBase)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; module Defd)
open import Once.LinCore.VCode.Emit.Names fmt using (module OnWalk; mem-unionˡ; mem-unionʳ; ∧-r; refl-ᵇ; ∨-l)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; kp-load; kp-store; keeps-of; pushedB; anyB; anyPush)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At; At-++ˡ; At-++ʳ; At-∷; Straight; st-load; st-store; st-sigop)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module BufStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module VopStep)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
import Once.LinCore.VCode.Compile.Bounds
import Data.Bool.ListAction
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (Kept; Within; kept-refl; kept-trans; kept-up; module Bounded)
open import Once.CCC.Machine.SavedFrames {FS} using (savedOf; callOver)
open import Once.LinCore.VCode.Emit.ResultsOut fmt {FS} using (win-saved)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (keeps-cur; module FromBufFrames; slot0-kept)
open import Once.LinCore.VCode.Emit.RegPass fmt {FS} using (RegsHold; regs-hold-pt; rdG; module RegStep; module RegForms)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; HeapNS)
open import Once.LinCore.VCode.Emit.Frames {FS} using (runS-other; runS-slot; runS-fret; free-run; freeB-run)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.LinCore.VCode.Emit.Steady {FS} using (push-of; crosses; straight-out; Crossed; Into; into-after; Past; pushes-subst; straight-unpushed)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls)
open FlatMachine {FS} using (fetch; flat-exec-instr; do-call-at; find-fn; enter-call; grow-frame; do-thunk; straight-go; do-save-closure; by-push)

-- (the caller's parameters one record, `Pc`: the helpers below are lifted over it, not over its 25 fields)
module JointCall (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace)
                 (Pc : Calls.FunP ldConst fr VP k ro H image) where
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; SavedAt; Chain; above; Frames; keepsA; chain-keep; RetOK; Across; OwnP; rdIn; rdIn-keep; PushedTop; SlotsSaved; slotsSaved; PKept; PushedIn; pushed-up; pushed-in-any)
  open FunP Pc using (Bl; B; fb; FR; owner; col; us; LI; Pm; ps; nb; gpfit; slfit; bufit)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; callS; faultS; findFn; Susp; susp; enterM; ∅)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; step-eq; vm-runs; SlotsOK; module SlotsOK; own-np; fits≡; slots-ᵇ)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open OpStep ldConst k ro B owner fb col us using (LSQ; toBuf-all; gets-rd; gets-len; Mid; module Mid; get-in)
  open VopStep ldConst k ro B owner fb col us using (gets-ns)
  open BufStep ldConst k ro B owner fb col us using (Rd; BufW; module BufW; toBuf-core; rd-same)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB; toBuf-nps)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN; argsInRegs; saveIf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (setF; rF)
  open InFun owner B fb col us using (callArea; callPass; callBack; namesToRegs; fromBuf; codeC; toBuf; get; lab; areaIf)
  open Walk none LI Pm using (walk)
  open OnWalk LI Pm col using (defs-sep)
  open FrameSemantics FS using (_≺_; ≺-irrefl; ≺-trans; shift-frame; shift-≺; shift-below)
  open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
  open FlatState using (fret)
  open FlatStepsAPI {FS} using ([]; _∷_)

  LS : LSQ Straight
  LS = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LK : LSQ Keeps
  LK = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  -- the callee's side, under its own parameters
  module CJ (P : FunP) = Joint ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P)
  private
    module CO (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CN (P : FunP) = Names k (FunP.B P)
    module CS (P : FunP) = Sets {FlatState} {StoredValue FS} (CN.rdC P) (FunP.col P)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  private
    module CW (P : FunP) = Walk none (FunP.LI P) (FunP.Pm P)
    module CD (P : FunP) = Defd (FunP.LI P) (FunP.Pm P)
    module EP (P : FunP) = EnterStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- (D587) a call's place: the caller's blocks its function's, its continuation in it, its results within its buffer
  CallPl : List (VBlock ℕ) → VCode ℕ → List ℕ → Set
  CallPl bl c rs = bl ≡ VFun.blocks (FunP.fn Pc) × Σ (Pos (FunP.fn Pc) c) (λ p → OwnP Pc (prevP {F = FunP.fn Pc} p) c) × length rs ≤ B

  -- (D778) the callee's parameters in: from the registers when they fit, else through the caller's buffer
  paramsI : FunP → List ℕ → AbstractTrace
  paramsI P prs = if argsInRegs (length prs) then CE.regsToNames P argBase prs else CE.paramsIn P 0 prs

  -- …then the frame's register set, where the callee has one (plan 0.159 step 4a (3d))
  entryIn : FunP → List ℕ → AbstractTrace
  entryIn P prs = paramsI P prs ++ setF (FunP.setr P)

  private
    module FBF (P : FunP) = FromBufFrames ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  LSP : (P : FunP) → CO.LSQ P Straight
  LSP P = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LKP : (P : FunP) → CO.LSQ P Keeps
  LKP P = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  paramsI-all : ∀ {Q : AbstractInstr → Set} (P : FunP) → CO.LSQ P Q → ∀ prs c
              → All Q (if c then CE.regsToNames P argBase prs else CE.paramsIn P 0 prs)
  paramsI-all P L prs true  = RegForms.fromRegs-all ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) L argBase prs
  paramsI-all P L prs false = EP.paramsIn-all P (CO.LSQ.q-ld {P} L) (CO.LSQ.q-st {P} L) 0 prs

  setF-all : ∀ {Q : AbstractInstr → Set} → (∀ s r → Q (instr-load s r)) → ∀ b → All Q (setF b)
  setF-all L true  = L _ _ ∷ []
  setF-all L false = []

  entryIn-all : ∀ {Q : AbstractInstr → Set} (P : FunP) → CO.LSQ P Q → ∀ prs → All Q (entryIn P prs)
  entryIn-all P L prs = ++⁺ (paramsI-all P L prs (argsInRegs (length prs))) (setF-all (CO.LSQ.q-ld {P} L) (FunP.setr P))

  -- the words a call passes: in the registers, or in the caller's buffer (its frame's first words)
  ArgsAt : Bool → FlatState → List (StoredValue FS) → Set
  ArgsAt true  fs ws = RegsHold fs argBase ws
  ArgsAt false fs ws = Holds (floc fs) (cur (falloc fs)) 0 ws

  ArgsIn : Bool → FlatState → Frame → List (StoredValue FS) → Set
  ArgsIn true  fs f ws = RegsHold fs argBase ws
  ArgsIn false fs f ws = Holds (floc fs) f 0 ws

  t≢f : true ≡ false → ⊥
  t≢f ()

  ≤ᵇ-≤ : ∀ a b → (a Data.Nat.≤ᵇ b) ≡ true → a ≤ b
  ≤ᵇ-≤ a b q = Data.Nat.Properties.≤ᵇ⇒≤ a b (subst Data.Bool.T (sym q) tt)

  -- the words, where the callee's entry finds them
  args-in : ∀ c (fsB fsE : FlatState) g ws → (∀ i → rdG fsE i ≡ rdG fsB i) → Other g (floc fsB) (floc fsE) → ¬ g ≡ cur (falloc fsB)
          → ArgsAt c fsB ws → ArgsIn c fsE (cur (falloc fsB)) ws
  args-in true  fsB fsE g ws e O ne H = regs-hold-pt fsB fsE e argBase ws H
  args-in false fsB fsE g ws e O ne H = EP.holds-other Pc {floc fsB} {floc fsE} 0 ws O ne H

  -- (D778 stage B) the caller's area's address in `Input1`, a written word
  AddrAt : FlatState → Frame → Set
  AddrAt fs f = (Registers.input1 (LocState.regs (floc fs)) ≡ SV-Ptr (AtStack f 0)) × (Registers.in1-ok (LocState.regs (floc fs)) ≡ true)

  -- passed unless the arguments (`b`) and the results (`r`) both fit
  AreaIn : Bool → Bool → FlatState → Set
  AreaIn true  true  fs = ⊤
  AreaIn true  false fs = AddrAt fs (cur (falloc fs))
  AreaIn false r     fs = AddrAt fs (cur (falloc fs))

  area-r : ∀ b fs → AreaIn b false fs → AddrAt fs (cur (falloc fs))
  area-r true  fs A = A
  area-r false fs A = A

  area-b : ∀ {r} b fs → b ≡ false → AreaIn b r fs → AddrAt fs (cur (falloc fs))
  area-b false fs refl A = A

  -- ★ what the callee's parameters in leave
  record EnterIn (P′ : FunP) (prs : List ℕ) (ws : List (StoredValue FS)) (m′ : Mem) (fsE fsP′ : FlatState) : Set where
    field
      rel   : MemRel (FunP.B P′) m′ fsP′
      runs  : LocState.halted (floc fsP′) ≡ false
      alloc : falloc fsP′ ≡ falloc fsE
      names : ∀ n → memN n prs ≡ true → ∀ w → CS.setsE P′ ∅ prs ws n ≡ just w → CN.rdC P′ fsP′ (FunP.col P′ n) ≡ just w
      other : Other (cur (falloc fsE)) (floc fsE) (floc fsP′)
      slot  : LocState.stackMem (floc fsP′) (cur (falloc fsE)) (FunP.B P′) ≡ LocState.stackMem (floc fsE) (cur (falloc fsE)) (FunP.B P′)

  params-area-of : ∀ (P′ : FunP) prs ws m′ fsE
                 → (∀ d d′ → memN d prs ≡ true → memN d′ prs ≡ true → d′ ≢ d → FunP.col P′ d′ ≢ FunP.col P′ d)
                 → CS.Chain P′ fsE prs ws (runS (CE.paramsIn P′ 0 prs) fsE) × MemRel (FunP.B P′) m′ (runS (CE.paramsIn P′ 0 prs) fsE)
                   × LocState.halted (floc (runS (CE.paramsIn P′ 0 prs) fsE)) ≡ false × falloc (runS (CE.paramsIn P′ 0 prs) fsE) ≡ falloc fsE
                   × Registers.input1 (LocState.regs (floc (runS (CE.paramsIn P′ 0 prs) fsE))) ≡ Registers.input1 (LocState.regs (floc fsE))
                 → EnterIn P′ prs ws m′ fsE (runS (CE.paramsIn P′ 0 prs) fsE)
  params-area-of P′ prs ws m′ fsE pdist (ch , R , h , a , _) = record
    { rel = R ; runs = h ; alloc = a
    ; names = CS.sets-step P′ prs ws {∅} {fsE} {runS (CE.paramsIn P′ 0 prs) fsE} {[]} {prs} ch (λ n ())
                (λ n mn nd → ⊥-elim (t≢f (trans (sym mn) nd))) (λ n mn nd → ⊥-elim (t≢f (trans (sym mn) nd))) pdist
    ; other = runS-other (CE.paramsIn P′ 0 prs) fsE (keeps-cur (EP.paramsIn-all P′ kp-load kp-store 0 prs))
                (free-run (CE.paramsIn P′ 0 prs) (EP.paramsIn-free P′ 0 prs) fsE)
    ; slot = runS-slot (FunP.B P′) (CE.paramsIn P′ 0 prs) fsE (keeps-cur (EP.paramsIn-all P′ kp-load kp-store 0 prs))
               (freeB-run (FunP.B P′) (CE.paramsIn P′ 0 prs) (EP.paramsIn-freeB P′ 0 prs) fsE) }

  -- through the caller's buffer
  params-area : ∀ (P′ : FunP) prs ws m′ fsE fB → length prs ≡ length ws → MemRel (FunP.B P′) m′ fsE → LocState.halted (floc fsE) ≡ false
              → AllocState.frame-slots (falloc fsE) ≡ FunP.FR P′
              → Registers.input1 (LocState.regs (floc fsE)) ≡ SV-Ptr (AtStack fB 0) → Registers.in1-ok (LocState.regs (floc fsE)) ≡ true
              → (∀ j′ → j′ < 0 + length ws → in-window (live-frames (falloc fsE)) fB (j′ + 0) ≡ true) → ¬ cur (falloc fsE) ≡ fB
              → Holds (floc fsE) fB 0 ws
              → (∀ d d′ → memN d prs ≡ true → memN d′ prs ≡ true → d′ ≢ d → FunP.col P′ d′ ≢ FunP.col P′ d)
              → EnterIn P′ prs ws m′ fsE (runS (CE.paramsIn P′ 0 prs) fsE)
  params-area P′ prs ws m′ fsE fB lw RE hE slt ip io winP neP HE pdist =
    params-area-of P′ prs ws m′ fsE pdist (EP.paramsIn-core P′ prs ws 0 m′ fsE fB lw RE hE (CJ.fits≡ P′ fsE slt) ip io winP neP HE)

  -- from the registers
  params-regs-of : ∀ (P′ : FunP) prs ws m′ fsE → 0 < FunP.B P′ → length prs ≤ FunP.B P′
                 → RegStep.FromRegs ldConst k ro (FunP.B P′) (FunP.owner P′) (FunP.fb P′) (FunP.col P′) (FunP.us P′) m′ fsE (runS (CE.regsToNames P′ argBase prs) fsE) ∅ prs ws prs
                 → EnterIn P′ prs ws m′ fsE (runS (CE.regsToNames P′ argBase prs) fsE)
  params-regs-of P′ prs ws m′ fsE bp lB FR = record
    { rel = RegStep.FromRegs.rel FR ; runs = RegStep.FromRegs.runs FR ; alloc = RegStep.FromRegs.alloc FR
    ; names = RegStep.FromRegs.names FR
    ; other = runS-other (CE.regsToNames P′ argBase prs) fsE (keeps-cur (RegForms.fromRegs-all ldConst k ro (FunP.B P′) (FunP.owner P′) (FunP.fb P′) (FunP.col P′) (FunP.us P′) (LKP P′) argBase prs))
                (free-run (CE.regsToNames P′ argBase prs) (RegStep.fromRegs-free ldConst k ro (FunP.B P′) (FunP.owner P′) (FunP.fb P′) (FunP.col P′) (FunP.us P′) (FBF.fromBuf-free P′ 0) argBase prs) fsE)
    ; slot = runS-slot (FunP.B P′) (CE.regsToNames P′ argBase prs) fsE (keeps-cur (RegForms.fromRegs-all ldConst k ro (FunP.B P′) (FunP.owner P′) (FunP.fb P′) (FunP.col P′) (FunP.us P′) (LKP P′) argBase prs))
               (freeB-run (FunP.B P′) (CE.regsToNames P′ argBase prs) (RegStep.fromRegs-freeB ldConst k ro (FunP.B P′) (FunP.owner P′) (FunP.fb P′) (FunP.col P′) (FunP.us P′) bp argBase prs lB (FBF.fromBuf-freeB P′ 0 prs)) fsE) }

  params-regs : ∀ (P′ : FunP) prs ws m′ fsE → length prs ≡ length ws → MemRel (FunP.B P′) m′ fsE → LocState.halted (floc fsE) ≡ false
              → AllocState.frame-slots (falloc fsE) ≡ FunP.FR P′ → 0 < FunP.B P′ → length prs ≤ FunP.B P′ → argBase + length prs ≤ k
              → RegsHold fsE argBase ws
              → (∀ d d′ → memN d prs ≡ true → memN d′ prs ≡ true → d′ ≢ d → FunP.col P′ d′ ≢ FunP.col P′ d)
              → All (FunP.Bl P′) (CE.regsToNames P′ argBase prs)
              → EnterIn P′ prs ws m′ fsE (runS (CE.regsToNames P′ argBase prs) fsE)
  params-regs P′ prs ws m′ fsE lw RE hE slt bp lB lk H pdist bl =
    params-regs-of P′ prs ws m′ fsE bp lB
      (RegStep.fromRegs-core ldConst k ro (FunP.B P′) (FunP.owner P′) (FunP.fb P′) (FunP.col P′) (FunP.us P′) argBase prs ws m′ fsE ∅ [] prs RE hE (CJ.fits≡ P′ fsE slt)
         (λ fr j′ lt → subst (λ z → (j′ <ᵇ z) ≡ true) (sym slt)
                          (Once.LinCore.VCode.Compile.Bounds.framed-in (FunP.bufit P′) (CE.regsToNames P′ argBase prs) bl fr j′ lt))
         lB lk (FunP.kgp P′) lw H (λ n ())
         (λ n mn nd → ⊥-elim (t≢f (trans (sym mn) nd))) (λ n mn nd → ⊥-elim (t≢f (trans (sym mn) nd))) pdist)

  params-in : ∀ (P′ : FunP) prs ws m′ fsE fB → ∀ c → argsInRegs (length prs) ≡ c → ArgsIn c fsE fB ws
            → length prs ≡ length ws → MemRel (FunP.B P′) m′ fsE → LocState.halted (floc fsE) ≡ false
            → AllocState.frame-slots (falloc fsE) ≡ FunP.FR P′
            → (c ≡ false → AddrAt fsE fB)
            → (c ≡ false → ∀ j′ → j′ < 0 + length ws → in-window (live-frames (falloc fsE)) fB (j′ + 0) ≡ true) → ¬ cur (falloc fsE) ≡ fB
            → 0 < FunP.B P′ → length prs ≤ FunP.B P′
            → (∀ d d′ → memN d prs ≡ true → memN d′ prs ≡ true → d′ ≢ d → FunP.col P′ d′ ≢ FunP.col P′ d)
            → All (FunP.Bl P′) (if c then CE.regsToNames P′ argBase prs else CE.paramsIn P′ 0 prs)
            → EnterIn P′ prs ws m′ fsE (runS (if c then CE.regsToNames P′ argBase prs else CE.paramsIn P′ 0 prs) fsE)
  params-in P′ prs ws m′ fsE fB true  q A lw RE hE slt AA winP neP bp lB pdist bl =
    params-regs P′ prs ws m′ fsE lw RE hE slt bp lB (≤ᵇ-≤ (argBase + length prs) k q) A pdist bl
  params-in P′ prs ws m′ fsE fB false q A lw RE hE slt AA winP neP bp lB pdist bl =
    params-area P′ prs ws m′ fsE fB lw RE hE slt (proj₁ (AA refl)) (proj₂ (AA refl)) (winP refl) neP A pdist

  -- ★ (plan 0.159 step 4a (3d)) THE FRAME'S REGISTER SET: slot 0's address in it, nothing else moved
  setR : FlatState → FlatState
  setR fs = record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) rF (SV-Ptr (AtStack (cur (falloc fs)) 0)) } ; fpc = suc (fpc fs) }

  -- (the slot in the frame, the register the target's)
  set-eq : ∀ fs → LocState.halted (floc fs) ≡ false → (0 <ᵇ AllocState.frame-slots (falloc fs)) ≡ true → (k ∸ 1 <ᵇ FrameSemantics.fs-gp FS) ≡ true
         → runS (setF true) fs ≡ setR fs
  set-eq fs h s g =
    trans (run-cons (instr-load (s-addr-slot 0) rF) [] fs h s)
      (cong (λ b → record fs { floc = reg-guard b (floc fs) (load-src (s-addr-slot 0) rF (floc fs) (falloc fs)) ; fpc = suc (fpc fs) }) g)

  -- what the parameters in leave, left by it too: no parameter is in the register
  set-in : ∀ (P′ : FunP) prs ws m′ fsE fs → (∀ n → FunP.col P′ n ≢ k ∸ 1) → EnterIn P′ prs ws m′ fsE fs → EnterIn P′ prs ws m′ fsE (setR fs)
  set-in P′ prs ws m′ fsE fs off E = record
    { rel   = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R
                     ; pub = λ { (AtStack _ _) () ; (AtDynamic hl) p → MemRel.pub R (AtDynamic hl) p } }
    ; runs  = EnterIn.runs E ; alloc = EnterIn.alloc E
    ; names = λ n m w q → trans (reads (FunP.col P′ n) (off n)) (EnterIn.names E n m w q)
    ; other = EnterIn.other E ; slot = EnterIn.slot E }
    where
      R = EnterIn.rel E
      miss : ∀ c → c ≢ k ∸ 1 → (c Data.Nat.≡ᵇ k ∸ 1) ≡ false
      miss c ne = go (c Data.Nat.≡ᵇ k ∸ 1) refl
        where
          go : ∀ b → (c Data.Nat.≡ᵇ k ∸ 1) ≡ b → b ≡ false
          go true  e = ⊥-elim (ne (Data.Nat.Properties.≡ᵇ⇒≡ c (k ∸ 1) (subst Data.Bool.T (sym e) tt)))
          go false e = refl
      reads : ∀ c → c ≢ k ∸ 1 → CN.rdC P′ (setR fs) c ≡ CN.rdC P′ fs c
      reads c ne = cong (λ b → if c <ᵇ k then (if (if b then true else Registers.gp-ok (LocState.regs (floc fs)) c)
                                               then just (if b then SV-Ptr (AtStack (cur (falloc fs)) 0) else Registers.gp (LocState.regs (floc fs)) c) else nothing)
                               else readLoc (floc fs) (AtStack (cur (falloc fs)) (Once.LinCore.VCode.Compile.Slot.slot k (FunP.B P′) c))) (miss c ne)

  -- ★ the callee's entry, whole: the parameters in, then its frame's register
  entry-in : ∀ (P′ : FunP) prs ws m′ fsE → AllocState.frame-slots (falloc fsE) ≡ FunP.FR P′ → All (FunP.Bl P′) (entryIn P′ prs)
           → EnterIn P′ prs ws m′ fsE (runS (paramsI P′ prs) fsE) → EnterIn P′ prs ws m′ fsE (runS (entryIn P′ prs) fsE)
  entry-in P′ prs ws m′ fsE slt bl E =
    subst (EnterIn P′ prs ws m′ fsE) (sym (runS-++ (paramsI P′ prs) (setF (FunP.setr P′)) fsE)) (go (FunP.setr P′) refl (++⁻ʳ (paramsI P′ prs) bl))
    where
      fs = runS (paramsI P′ prs) fsE
      go : ∀ b → FunP.setr P′ ≡ b → All (FunP.Bl P′) (setF b) → EnterIn P′ prs ws m′ fsE (runS (setF b) fs)
      go false q _  = E
      go true  q bs = subst (EnterIn P′ prs ws m′ fsE) (sym (set-eq fs (EnterIn.runs E) in-frame in-regs)) (set-in P′ prs ws m′ fsE fs (FunP.offr P′ q) E)
        where
          in-frame : (0 <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
          in-frame = trans (cong (0 <ᵇ_) (trans (cong AllocState.frame-slots (EnterIn.alloc E)) slt))
                       (Once.LinCore.VCode.Compile.Bounds.framed-in (FunP.bufit P′) (setF true) bs refl 0 (Data.Nat.s≤s Data.Nat.z≤n))
          below : ∀ n → 1 < n → n ∸ 1 < n
          below (suc n) _ = Data.Nat.Properties.n<1+n n
          in-regs : (k ∸ 1 <ᵇ FrameSemantics.fs-gp FS) ≡ true
          in-regs = t-of (Data.Nat.Properties.<⇒<ᵇ (Data.Nat.Properties.<-≤-trans (below k (FunP.setk P′ q)) (FunP.kgp P′)))
            where
              t-of : ∀ {b} → Data.Bool.T b → b ≡ true
              t-of {true} _ = refl

  -- ★ the function called (for review: what the program's layout and the checker give)
  record Callee (q : EntryId) (ws : List (StoredValue FS)) (rs : List ℕ) : Set where
    field
      F     : VFun ℕ
      P     : FunP
      j     : ℕ
      o     : EntryId
      labE  : ℕ
      found : findFn VP q ≡ just F
      entry : FlatMachine.find-entry {FS} image q ≡ just j
      frF   : fr F ≡ FunP.FR P
      fnF   : FunP.fn P ≡ F
      code  : At image j (instr-ctrl (c-entry o (FunP.FR P)) ∷ (saveIf (keepsA P) (FunP.B P)
                          ++ entryIn P (VFun.params F)) ++ proj₁ (CE.codeC P (FunP.ps P) 0 labE (VFun.entry F)))
      -- (D627) the entry falls into block 0
      fallE : 0 < FunP.nb P → fetch image (suc j + length ((saveIf (keepsA P) (FunP.B P)
                          ++ entryIn P (VFun.params F)) ++ proj₁ (CE.codeC P (FunP.ps P) 0 labE (VFun.entry F))))
                          ≡ just (instr-ctrl (c-label (CE.lab P 0)))
      -- plan 0.159 C12.4: its bound the callers count on, covering the words passed to it and what its code writes
      bnd   : FunP.h P ≡ Once.LinCore.VCode.Compile.Bounds.Held.boundE H k q
      parsh : (argBase + length (VFun.params F)) ⊓ k ≤ FunP.h P
      belE  : All (FunP.Bl P) ((saveIf (keepsA P) (FunP.B P) ++ entryIn P (VFun.params F)) ++ proj₁ (CE.codeC P (FunP.ps P) 0 labE (VFun.entry F)))
      arity : length (VFun.params F) ≡ length ws
      pdist : ∀ d d′ → memN d (VFun.params F) ≡ true → memN d′ (VFun.params F) ≡ true → d′ ≢ d → FunP.col P d′ ≢ FunP.col P d
      apE   : apart (FunP.col P) (proj₂ (CW.walk P (VFun.entry F))) ≡ true
      dfE   : CD.codeD P (VFun.params F) (VFun.entry F) ≡ true
      -- (D606) its returns of the call's result count
      rets  : Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true

  -- the state the VCode machine calls into: the callee's entry, the caller suspended
  called : ∀ {q ws rs} → Callee q ws rs → ℕ → List (VBlock ℕ) → Env → VCode ℕ → List ℕ → Mem → List Susp → VState
  called {q} {ws} Ce frm bl e c rs m st =
    vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m) (susp frm bl e c rs ∷ st)
    where open Callee Ce using (F)

  -- the callee's frame, below the caller's `f`
  calleeF : ∀ {q ws rs} → Callee q ws rs → Frame → Frame
  calleeF Ce f = shift-frame (shift-frame f 1) (FunP.FR (Callee.P Ce))

  callee-≺ : ∀ {q ws rs} (Ce : Callee q ws rs) f → calleeF Ce f ≺ f
  callee-≺ Ce f = shift-below (FunP.FR (Callee.P Ce)) (shift-≺ f 1 (Data.Nat.s≤s Data.Nat.z≤n))

  -- ★ what the callee's entry leaves of the caller's side
  record EnterKeep {q ws rs} (Ce : Callee q ws rs) (fsB fsP : FlatState) : Set where
    field
      alloc : falloc fsP ≡ grow-frame (FunP.FR (Callee.P Ce)) (enter-call (falloc fsB))
      rets  : fret fsP ≡ suc (fpc fsB) ∷ fret fsB
      other : Other (calleeF Ce (cur (falloc fsB))) (floc fsB) (floc fsP)
      regs  : Kept k (FunP.h (Callee.P Ce)) (LocState.regs (floc fsB)) (LocState.regs (floc fsP))
      slot  : keepsA (Callee.P Ce) ≡ false → LocState.stackMem (floc fsP) (calleeF Ce (cur (falloc fsB))) (FunP.B (Callee.P Ce)) ≡ just (SV-Ptr (AtStack (cur (falloc fsB)) 0))

  -- a chain moved to an equal start counts its control steps alike
  ctrls-subst : ∀ {n x y z} (eq : x ≡ y) (c : FlatSteps image n x z) → chain-ctrls (subst (λ w → FlatSteps image n w z) eq c) ≡ chain-ctrls c
  ctrls-subst refl c = refl

  -- ★ (D778 stage B) the callee's entry before its parameters: the area's address kept in slot `B′`, or nothing
  record SaveE (B′ : ℕ) (g′ fB : Frame) (sv : Bool) (fsD fsE : FlatState) : Set where
    field
      run   : runS (saveIf sv B′) fsD ≡ fsE
      hlt   : LocState.halted (floc fsE) ≡ LocState.halted (floc fsD)
      flt   : LocState.faulted (floc fsE) ≡ LocState.faulted (floc fsD)
      lft   : LocState.left (floc fsE) ≡ LocState.left (floc fsD)
      log   : LocState.ev-log (floc fsE) ≡ LocState.ev-log (floc fsD)
      alloc : falloc fsE ≡ falloc fsD
      ret   : fret fsE ≡ fret fsD
      heap  : ∀ hl → readLoc (floc fsE) (AtDynamic hl) ≡ readLoc (floc fsD) (AtDynamic hl)
      gp    : ∀ i → rdG fsE i ≡ rdG fsD i
      in1   : Registers.input1 (LocState.regs (floc fsE)) ≡ Registers.input1 (LocState.regs (floc fsD))
      in1ok : Registers.in1-ok (LocState.regs (floc fsE)) ≡ Registers.in1-ok (LocState.regs (floc fsD))
      other : Other g′ (floc fsD) (floc fsE)
      slot  : sv ≡ false → LocState.stackMem (floc fsE) g′ B′ ≡ just (SV-Ptr (AtStack fB 0))

  save-none : ∀ B′ g′ fB fsD → SaveE B′ g′ fB true fsD fsD
  save-none B′ g′ fB fsD = record
    { run = refl ; hlt = refl ; flt = refl ; lft = refl ; log = refl ; alloc = refl ; ret = refl ; heap = λ _ → refl
    ; gp = λ _ → refl ; in1 = refl ; in1ok = refl ; other = λ _ _ _ → refl ; slot = λ () }

  -- `Output` ← `Input1` (`b`: the word written)
  movOut : FlatState → Bool → FlatState
  movOut fsD b = record fsD { floc = record (floc fsD) { regs = record (LocState.regs (floc fsD))
                   { output = readReg (LocState.regs (floc fsD)) Input1 ; out-ok = b } } ; fpc = suc (fpc fsD) }

  save-keep : ∀ B′ fB fsD → LocState.halted (floc fsD) ≡ false → (B′ <ᵇ AllocState.frame-slots (falloc fsD)) ≡ true
            → AddrAt fsD fB → SaveE B′ (cur (falloc fsD)) fB false fsD (straight-go (store-at-slot B′) (movOut fsD true))
  save-keep B′ fB fsD hD gB (ip , io) = record
    { run   = trans (run-cons mov-to-output (store-at-slot B′ ∷ []) fsD hD refl)
                    (trans (run-cons (store-at-slot B′) [] (straight-go mov-to-output fsD) hD gB) (cong (λ b → straight-go (store-at-slot B′) (movOut fsD b)) io))
    ; hlt = refl ; flt = refl ; lft = refl ; log = refl ; alloc = refl ; ret = refl ; heap = λ _ → refl
    ; gp = λ _ → refl ; in1 = refl ; in1ok = refl
    ; other = λ g₁ j₁ ne → store-frame (floc (movOut fsD true)) (cur (falloc fsD)) B′ _ g₁ j₁ ne
    ; slot  = λ _ → trans (stack-same (floc (movOut fsD true)) (cur (falloc fsD)) B′ _) (cong just ip) }

  saveOf : ∀ sv B′ fB fsD → LocState.halted (floc fsD) ≡ false → (sv ≡ false → (B′ <ᵇ AllocState.frame-slots (falloc fsD)) ≡ true)
         → (sv ≡ false → AddrAt fsD fB) → Σ FlatState (SaveE B′ (cur (falloc fsD)) fB sv fsD)
  saveOf false B′ fB fsD hD gB A = _ , save-keep B′ fB fsD hD (gB refl) (A refl)
  saveOf true  B′ fB fsD hD gB A = fsD , save-none B′ (cur (falloc fsD)) fB fsD

  saveSt : ∀ sv B′ → All Straight (saveIf sv B′)
  saveSt false B′ = st-load _ _ ∷ st-store _ _ ∷ []
  saveSt true  B′ = []

  saveKp : ∀ sv B′ → All Keeps (saveIf sv B′)
  saveKp false B′ = kp-load _ _ ∷ kp-store _ _ ∷ []
  saveKp true  B′ = []

  -- ★★ THE CALL'S WAY IN, from the call instruction on: the arguments in the caller's buffer or the registers,
  -- the area's address in `Input1` when passed, the call entering the callee's code — its entry, its parameters
  -- in, its `Run`
  private
    -- a straight code has no entry
    past-in : ∀ j t → At image (suc j) t → All Straight t → Past image j (suc j + length t)
    past-in j t a s = Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length t)) , between (suc j) t a s
      where
        between : ∀ p t → At image p t → All Straight t → ∀ i {x} → p ≤ i → i < p + length t → fetch image i ≡ just x → crosses x ≡ false
        between p []      a []       i lo hi g = ⊥-elim (Data.Nat.Properties.<⇒≱ hi (subst (_≤ i) (sym (Data.Nat.Properties.+-identityʳ p)) lo))
        between p (y ∷ t) a (s ∷ ss) i {x} lo hi g = by (Data.Nat.Properties.m≤n⇒m<n∨m≡n lo)
          where
            by : p < i ⊎ p ≡ i → crosses x ≡ false
            by (inj₁ lt)   = between (suc p) t (At-∷ image p y t a) ss i lt (subst (i <_) (Data.Nat.Properties.+-suc p (length t)) hi) g
            by (inj₂ refl) = trans (cong crosses (just-inj (trans (sym g) (subst (λ z → fetch image z ≡ just y) (Data.Nat.Properties.+-identityʳ p) (a 0 y refl)))))
                                   (straight-out y (Straight.s-ctrl s))
              where
                just-inj : ∀ {a b : AbstractInstr} → just a ≡ just b → a ≡ b
                just-inj refl = refl

  enter-core : ∀ {q ws rs} (Ce : Callee q ws rs) m fsB (callI : AbstractInstr) → push-of callI ≡ 0 → (stk : List Susp)
             → LocState.halted (floc fsB) ≡ false
             → fetch image (fpc fsB) ≡ just callI
             → flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB
             → MemRel B m fsB
             → ∀ b r → argsInRegs (length (VFun.params (Callee.F Ce))) ≡ b → (keepsA (Callee.P Ce) ≡ false → r ≡ false) → AreaIn b r fsB
             → ArgsAt (argsInRegs (length (VFun.params (Callee.F Ce)))) fsB ws
             → (argsInRegs (length (VFun.params (Callee.F Ce))) ≡ false → length ws ≤ AllocState.frame-slots (falloc fsB))
             → All NS ws → HeapNS (Mem.loc m)
             -- (the top call) a frame pushed anywhere: the callee bare (a push function calls only itself)
             → (anyB fsB ≡ true → FunP.FR (Callee.P Ce) ≡ 0)
             → Σ ℕ λ M → Σ FlatState λ fsP → Σ (FlatSteps image M fsB fsP) λ ch
               → Into (Callee.j Ce) ch
                 × CJ.Run (Callee.P Ce) (vstate (fr (Callee.F Ce)) (VFun.blocks (Callee.F Ce)) (VFun.entry (Callee.F Ce))
                                                 (sets ∅ (VFun.params (Callee.F Ce)) ws) (enterM (fr (Callee.F Ce)) m) stk) fsP
                 × EnterKeep Ce fsB fsP
  enter-core {q} {ws} Ce m fsB callI pz stk hB fetch-cf exec-cf RB b r qb ks AI HB wl nsW hnsM bA =
    2 + CJ.Flat.e-M {P′} FE , fsP , ch₂′ , ctl , run′ , keep
    where
      open Callee Ce using (F; j; o; labE)
      open Data.Nat using (s≤s; z≤n)
      P′ = Callee.P Ce
      B′ = FunP.B P′
      FR′ = FunP.FR P′
      col′ = FunP.col P′
      prs = VFun.params F
      codeE = proj₁ (CE.codeC P′ (FunP.ps P′) 0 labE (VFun.entry F))
      ce = instr-ctrl (c-entry o FR′)
      sv = keepsA P′
      pIn = entryIn P′ prs
      tE = saveIf sv B′ ++ pIn
      alB = falloc fsB
      fB = cur alB
      fsC : FlatState
      fsC = record fsB { falloc = enter-call alB ; fret = suc (fpc fsB) ∷ fret fsB ; flink = just (suc (fpc fsB)) ; fpc = j }
      fsD = do-thunk FR′ fsC
      fetch-ce : fetch image j ≡ just ce
      fetch-ce = subst (λ p → fetch image p ≡ just ce) (Data.Nat.Properties.+-identityʳ j) (Callee.code Ce 0 ce refl)
      -- the callee keeps the address (its slot `B′`) when a return of it needs it, and takes its parameters in
      at₂ : At image (suc j) (tE ++ codeE)
      at₂ = At-∷ image j ce _ (Callee.code Ce)
      -- (D812) the address kept: its slot, so its frame
      gB′ : sv ≡ false → (B′ <ᵇ FR′) ≡ true
      gB′ e = Once.LinCore.VCode.Compile.Bounds.framed-in (FunP.bufit P′) (saveIf sv B′) (++⁻ˡ (saveIf sv B′) (++⁻ˡ tE (Callee.belE Ce)))
                (subst (λ v → Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (saveIf v B′) ≡ false) (sym e) refl)
                B′ (Data.Nat.Properties.n<1+n B′)
      -- (D769) the caller's `Input1` is a written word, so the keep's check passes; (stage B) passed whenever kept
      SVΣ = saveOf sv B′ fB fsD hB gB′ (λ e → area-r b fsB (subst (λ r′ → AreaIn b r′ fsB) (ks e) AI))
      fsE = proj₁ SVΣ
      SV = proj₂ SVΣ
      fsP = runS tE fsD
      fsP′ = runS pIn fsE
      eqP : fsP ≡ fsP′
      eqP = trans (runS-++ (saveIf sv B′) pIn fsD) (cong (runS pIn) (SaveE.run SV))
      FE : CJ.Flat P′ fsD fsP (length tE)
      FE = CJ.straight-flat P′ tE fsD (λ _ → At-++ˡ image (suc j) tE codeE at₂)
             (++⁺ (saveSt sv B′) (entryIn-all P′ (LSP P′) prs))
             (++⁺ (saveKp sv B′) (entryIn-all P′ (LKP P′) prs))
      ch₂′ : FlatSteps image (2 + CJ.Flat.e-M {P′} FE) fsB fsP
      ch₂′ = (hB , fetch-cf) ∷ subst (λ z → FlatSteps image (1 + CJ.Flat.e-M {P′} FE) z fsP) (sym exec-cf)
                                     ((hB , fetch-ce) ∷ CJ.Flat.e-chain {P′} FE)
      tail₂ : FlatSteps image (1 + CJ.Flat.e-M {P′} FE) fsC fsP
      tail₂ = (hB , fetch-ce) ∷ CJ.Flat.e-chain {P′} FE
      ctl₀ : Crossed ch₂′
      ctl₀ = (Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (ctrls-subst (sym exec-cf) tail₂)) (s≤s z≤n))
                                        (Data.Nat.Properties.m≤n+m _ (FlatEventTrace.ctrl-of {FS} callI)))
            , trans (Relation.Binary.PropositionalEquality.Core.cong₂ _+_ pz (pushes-subst (sym exec-cf) tail₂)) (straight-unpushed (CJ.Flat.e-chain {P′} FE) (CJ.Flat.e-ctrl {P′} FE))
      g′ = calleeF Ce fB
      neP : ¬ g′ ≡ fB
      neP q′ = ≺-irrefl (subst (_≺ fB) q′ (callee-≺ Ce fB))
      neE : ¬ cur (falloc fsE) ≡ fB
      neE = subst (λ q′ → ¬ cur q′ ≡ fB) (sym (SaveE.alloc SV)) neP
      oth : Other g′ (floc fsB) (floc fsE)
      oth g₁ j₁ ne = trans (SaveE.other SV g₁ j₁ ne) (clear-other (LocState.stackMem (floc fsB)) g′ FR′ g₁ j₁ ne)
      -- the relation, into the callee's frame
      m′ = enterM FR′ m
      pubE : ∀ l → Pub l → readLoc (Mem.loc m′) l ≡ readLoc (floc fsE) l
      pubE (AtStack _ _) ()
      pubE (AtDynamic hl) pl = trans (MemRel.pub RB (AtDynamic hl) pl) (sym (SaveE.heap SV hl))
      RE : MemRel B′ m′ fsE
      RE = record { al-eq = trans (cong (λ q′ → grow-frame FR′ (enter-call q′)) (MemRel.al-eq RB)) (sym (SaveE.alloc SV))
                  ; hlt-eq = trans (MemRel.hlt-eq RB) (sym (SaveE.hlt SV)) ; flt-eq = trans (MemRel.flt-eq RB) (sym (SaveE.flt SV))
                  ; lft-eq = trans (MemRel.lft-eq RB) (sym (SaveE.lft SV)) ; log-eq = trans (MemRel.log-eq RB) (sym (SaveE.log SV))
                  ; pub = pubE }
      AE : ArgsIn (argsInRegs (length prs)) fsE fB ws
      AE = args-in (argsInRegs (length prs)) fsB fsE g′ ws (SaveE.gp SV) oth neP HB
      winP : argsInRegs (length prs) ≡ false → ∀ j′ → j′ < 0 + length ws → in-window (live-frames (falloc fsE)) fB (j′ + 0) ≡ true
      winP ea j′ lt = subst (λ q′ → in-window (live-frames q′) fB (j′ + 0) ≡ true) (sym (SaveE.alloc SV))
                     (win-saved (falloc fsD) fB (AllocState.frame-slots alB) (AllocState.saved-frames alB) (j′ + 0) refl neP
                       (subst (_< AllocState.frame-slots alB) (sym (Data.Nat.Properties.+-identityʳ j′)) (Data.Nat.Properties.<-≤-trans lt (wl ea))))
      AA : argsInRegs (length prs) ≡ false → AddrAt fsE fB
      AA e = trans (SaveE.in1 SV) (proj₁ (area-b b fsB (trans (sym qb) e) AI)) , trans (SaveE.in1ok SV) (proj₂ (area-b b fsB (trans (sym qb) e) AI))
      bpE : 0 < B′
      bpE = Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.buf-pos fmt ldConst k ro (FunP.fn P′)) (FunP.fnbuf P′)
      lBE : length prs ≤ B′
      lBE = Data.Nat.Properties.≤-trans
              (subst (λ G → length (VFun.params G) ≤ Once.LinCore.VCode.Compile.Emit.Emit.bufOf fmt ldConst k ro (FunP.fn P′)) (Callee.fnF Ce)
                     (Once.LinCore.VCode.Emit.Placed.Sizes.params-buf fmt ldConst k ro (FunP.fn P′)))
              (FunP.fnbuf P′)
      blI : All (FunP.Bl P′) pIn
      blI = ++⁻ʳ (saveIf sv B′) (++⁻ˡ tE (Callee.belE Ce))
      PI : EnterIn P′ prs ws m′ fsE fsP′
      PI = entry-in P′ prs ws m′ fsE (cong AllocState.frame-slots (SaveE.alloc SV)) blI (params-in P′ prs ws m′ fsE fB (argsInRegs (length prs)) refl AE (Callee.arity Ce) RE (trans (SaveE.hlt SV) hB)
             (cong AllocState.frame-slots (SaveE.alloc SV)) AA winP neE bpE lBE (Callee.pdist Ce)
             (++⁻ˡ (paramsI P′ prs) blI))
      aP : falloc fsP′ ≡ falloc fsD
      aP = trans (EnterIn.alloc PI) (SaveE.alloc SV)
      hP′ : LocState.halted (floc fsP′) ≡ false
      hP′ = EnterIn.runs PI
      hP : LocState.halted (floc fsP) ≡ false
      hP = trans (cong (λ z → LocState.halted (floc z)) eqP) hP′
      ctl : Into j ch₂′
      ctl = (ctl₀ , subst (Past image j) (sym pcP) (past-in j tE at₂ᵗ (++⁺ (saveSt sv B′) (entryIn-all P′ (LSP P′) prs))))
        where
          at₂ᵗ : At image (suc j) tE
          at₂ᵗ = At-++ˡ image (suc j) tE codeE at₂
          pcP : fpc fsP ≡ suc j + length tE
          pcP = CJ.Flat.e-pc {P′} FE hP
      othP : Other g′ (floc fsE) (floc fsP′)
      othP = subst (λ q′ → Other (cur q′) (floc fsE) (floc fsP′)) (SaveE.alloc SV) (EnterIn.other PI)
      slP : LocState.stackMem (floc fsP′) g′ B′ ≡ LocState.stackMem (floc fsE) g′ B′
      slP = subst (λ q′ → LocState.stackMem (floc fsP′) (cur q′) B′ ≡ LocState.stackMem (floc fsE) (cur q′) B′) (SaveE.alloc SV) (EnterIn.slot PI)
      namesE : ∀ n → memN n (proj₁ (CW.walk P′ (VFun.entry F))) ≡ true → ∀ w → sets ∅ prs ws n ≡ just w → CN.rdC P′ fsP′ (col′ n) ≡ just w
      namesE n _ w en = by (memN n prs) refl
        where
          by : ∀ b → memN n prs ≡ b → CN.rdC P′ fsP′ (col′ n) ≡ just w
          by true  p = EnterIn.names PI n p w (trans (sym (cong (λ z → z n) (CO.sets-eq P′ ∅ prs ws))) en)
          by false p = ⊥-elim (nj (trans (sym (CO.sets-other P′ ∅ prs ws n p)) en))
            where
              nj : nothing ≡ just w → ⊥
              nj ()
      run″ : CJ.Run P′ (vstate FR′ (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM FR′ m) stk) fsP′
      run″ = record
        { rel    = EnterIn.rel PI
        ; runs   = hP′
        ; slots  = CJ.slotsOK {P′} (λ _ → cong AllocState.frame-slots aP)
                     (λ q → ⊥-elim (t≢f (trans (sym q) (cong (λ a → by-push (AllocState.saved-frames a) (AllocState.marks a)) aP))))
                     (λ q → ⊥-elim (t≢f (trans (sym q) (cong (λ a → by-push (AllocState.saved-frames a) (AllocState.marks a)) aP))))
                     (λ q → bA (trans (sym (cong (λ a → anyPush (AllocState.saved-frames a) (AllocState.marks a)) aP)) q))
        ; names  = namesE
        ; apartC = Callee.apE Ce
        ; D      = prs
        ; defd   = Callee.dfE Ce
        ; dfn    = λ n mn → CO.sets-def P′ ∅ prs ws n (Data.Nat.Properties.≤-reflexive (Callee.arity Ce)) mn
        ; ns     = CO.sets-ns P′ ∅ prs ws (λ n w ()) nsW
        ; hns    = hnsM
        ; nx     = 0
        ; lab    = labE
        ; at     = subst (λ z → At image (fpc z) codeE) eqP
                         (subst (λ p → At image p codeE) (sym (CJ.Flat.e-pc {P′} FE hP)) (At-++ʳ image (suc j) tE codeE at₂))
        ; bel    = ++⁻ʳ tE (Callee.belE Ce)
        ; fall   = λ lt → subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (CE.lab P′ 0))))
                                (trans (cong (suc j +_) (Data.List.Properties.length-++ tE))
                                       (trans (sym (Data.Nat.Properties.+-assoc (suc j) (length tE) (length codeE)))
                                              (cong (_+ length codeE) (trans (sym (CJ.Flat.e-pc {P′} FE hP)) (cong fpc eqP)))))
                                (Callee.fallE Ce lt) }
      run′ : CJ.Run P′ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM (fr F) m) stk) fsP
      run′ = subst (λ z → CJ.Run P′ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM (fr F) m) stk) z) (sym eqP)
               (subst (λ b′ → CJ.Run P′ (vstate b′ (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM b′ m) stk) fsP′) (sym (Callee.frF Ce)) run″)
      keep : EnterKeep Ce fsB fsP
      keep = record
        { alloc = trans (cong falloc eqP) aP
        ; rets  = trans (cong fret eqP) (trans (runS-fret pIn fsE) (SaveE.ret SV))
        ; other = λ g₁ j₁ ne → trans (cong (λ z → LocState.stackMem (floc z) g₁ j₁) eqP) (trans (othP g₁ j₁ ne) (oth g₁ j₁ ne))
        ; regs  = Bounded.kept-run H k tE fsD (++⁻ˡ tE (Callee.belE Ce))
        ; slot  = λ e → trans (cong (λ z → LocState.stackMem (floc z) g′ B′) eqP) (trans slP (SaveE.slot SV e)) }

  -- ★ the frames one deeper, from what the entry kept: the caller suspended at `fsB`
  frames-in : ∀ {q ws rs} (Ce : Callee q ws rs) {fsB fsP sp st} → EnterKeep Ce fsB fsP
            → Within k (FunP.h (Callee.P Ce)) (FunP.h Pc)
            → SavedAt Pc (FunP.h (Callee.P Ce)) sp (cur (falloc fsB)) (AllocState.frame-slots (falloc fsB)) (suc (fpc fsB)) fsP
            → RetOK (FunP.fn Pc) st
            → SlotsSaved Pc (AllocState.frame-slots (falloc fsB)) (savedOf (falloc fsB))
            → Chain (cur (falloc fsB)) B (keepsA Pc) (FunP.h Pc) st (savedOf (falloc fsB)) (fret fsB) fsP
            → Frames (FunP.B (Callee.P Ce)) (keepsA (Callee.P Ce)) (FunP.h (Callee.P Ce)) (sp ∷ st) fsP
  frames-in Ce {fsB} {fsP} {sp} {st} K hle S rk pb rest =
    subst (λ q′ → Chain (AllocState.current-frame q′) B′ a′ (FunP.h (Callee.P Ce)) (sp ∷ st) (savedOf q′) (fret fsP) fsP) (sym (EnterKeep.alloc K))
      (subst (λ rr → Chain g′ B′ a′ (FunP.h (Callee.P Ce)) (sp ∷ st) (callOver fB (AllocState.frame-slots alB) (savedOf alB)) rr fsP) (sym (EnterKeep.rets K))
        (above Pc hle (callee-≺ Ce fB) (λ x _ → EnterKeep.slot K x) S rk pb rest))
    where
      B′ = FunP.B (Callee.P Ce)
      a′ = keepsA (Callee.P Ce)
      alB = falloc fsB
      fB = cur alB
      g′ = calleeF Ce fB

  -- what a run keeps of the closure register
  runS-fcl : ∀ t fs → FlatState.fclosure (runS t fs) ≡ FlatState.fclosure fs
  runS-fcl []      fs = refl
  runS-fcl (i ∷ t) fs = go (LocState.halted (floc fs))
    where
      st : ∀ G → FlatState.fclosure (straight-at G i fs) ≡ FlatState.fclosure fs
      st true  = refl
      st false = refl
      go : ∀ b → FlatState.fclosure (if b then fs else runS t (flat-step-straight i fs)) ≡ FlatState.fclosure fs
      go true  = refl
      go false = trans (runS-fcl t (flat-step-straight i fs)) (st (FlatMachine.gate-ok {FS} i (floc fs) (falloc fs)))

  ----------------------------------------------------------------------
  -- ★★★ A CALL FROM ITS AREA ON: the arguments out, the address in `Input1`, the call instruction, the callee's
  -- entry; the caller suspended. `fs₀` is where the area starts (the call's own setup before it — a closure's
  -- — changes only registers); `fs` the caller's state at the call.
  ----------------------------------------------------------------------

  -- (D778) the arguments passed: in registers when they fit, else into the caller's buffer; the area's address into
  -- `Input1` unless the arguments and the results (`r`) both fit (stage B)
  passT : Bool → Bool → List ℕ → AbstractTrace
  passT b r as = if b then namesToRegs argBase as ++ areaIf r else callArea as

  -- ★ what the pass leaves for the call
  record Passed (b r : Bool) (as : List ℕ) (ws : List (StoredValue FS)) (mX : Mem) (fs₀ fsB : FlatState) : Set where
    field
      flat  : Flat fs₀ fsB (length (passT b r as))
      rel   : MemRel B mX fsB
      runs  : LocState.halted (floc fsB) ≡ false
      alloc : falloc fsB ≡ falloc fs₀
      rets  : fret fsB ≡ fret fs₀
      fcl   : FlatState.fclosure fsB ≡ FlatState.fclosure fs₀
      area  : AreaIn b r fsB
      args  : ArgsAt b fsB ws
      slotB : LocState.stackMem (floc fsB) (cur (falloc fs₀)) B ≡ LocState.stackMem (floc fs₀) (cur (falloc fs₀)) B
      other : Other (cur (falloc fs₀)) (floc fs₀) (floc fsB)
      -- every colour past the words passed in registers
      cols  : ∀ c → (argBase + length as) ⊓ k ≤ c → rdC fsB c ≡ rdC fs₀ c

  -- the stack, as the area's last two forms leave it
  holds-st : ∀ {s₁ s₂ : LocState FS} f j ws → (∀ j′ → LocState.stackMem s₂ f j′ ≡ LocState.stackMem s₁ f j′) → Holds s₁ f j ws → Holds s₂ f j ws
  holds-st f j []       e H        = tt
  holds-st f j (w ∷ ws) e (h , H)  = trans (e j) h , holds-st f (suc j) ws e H

  -- `lea-slot 0; mov-to-input` after a straight run `t`: the area's address in `Input1`
  addr-in : ∀ t (fs₀ : FlatState) → LocState.halted (floc (runS t fs₀)) ≡ false
          → (0 <ᵇ AllocState.frame-slots (falloc (runS t fs₀))) ≡ true
          → runS (t ++ lea-slot 0 ∷ mov-to-input ∷ []) fs₀ ≡ straight-go mov-to-input (straight-go (lea-slot 0) (runS t fs₀))
  addr-in t fs₀ hA g0 =
    trans (runS-++ t (lea-slot 0 ∷ mov-to-input ∷ []) fs₀)
          (trans (run-cons (lea-slot 0) (mov-to-input ∷ []) (runS t fs₀) hA g0) (run-cons mov-to-input [] (straight-go (lea-slot 0) (runS t fs₀)) hA refl))

  -- (D812: `bc`, the caller's buffer in its frame — it calls, so it has one)
  pass-area : ∀ (bc : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) as ws mX fs₀ → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false → AllocState.frame-slots (falloc fs₀) ≡ FR
            → length as ≤ B → Rd fs₀ as ws → At image (fpc fs₀) (callArea as) → ∀ r → Passed false r as ws mX fs₀ (runS (callArea as) fs₀)
  pass-area bc as ws mX fs₀ R₀ h₀ sl₀ la rd₀ at r = record
    { flat  = straight-flat (callArea as) fs₀ (λ _ → at)
                (++⁺ (toBuf-all LS 0 as) (st-load _ _ ∷ st-load _ _ ∷ [])) (++⁺ (toBuf-all LK 0 as) (kp-load _ _ ∷ kp-load _ _ ∷ []))
    ; rel   = RB
    ; runs  = trans (cong (λ z → LocState.halted (floc z)) eqB) hA
    ; alloc = trans eAB alA
    ; rets  = runS-fret (callArea as) fs₀
    ; fcl   = runS-fcl (callArea as) fs₀
    ; area  = trans (cong (λ z → Registers.input1 (LocState.regs (floc z))) eqB) (cong (λ q′ → SV-Ptr (AtStack (cur q′) 0)) (sym eAB))
            , cong (λ z → Registers.in1-ok (LocState.regs (floc z))) eqB
    ; args  = subst (λ q′ → Holds (floc fsB) (cur q′) 0 ws) (sym (trans eAB alA))
                (holds-st (cur (falloc fs₀)) 0 ws (λ j′ → cong (λ z → LocState.stackMem (floc z) (cur (falloc fs₀)) j′) eqB) (BufW.holds BW))
    ; slotB = trans (cong (λ z → LocState.stackMem (floc z) (cur (falloc fs₀)) B) eqB)
                    (runS-slot B (toBuf 0 as) fs₀ KcA (freeB-run B (toBuf 0 as) (toBuf-freeB 0 as la) fs₀))
    ; other = λ f₁ j₁ ne → trans (cong (λ z → LocState.stackMem (floc z) f₁ j₁) eqB)
                                 (runS-other (toBuf 0 as) fs₀ KcA (free-run (toBuf 0 as) (toBuf-free 0 as) fs₀) f₁ j₁ ne)
    ; cols  = λ c _ → trans (cong (λ z → rdC z c) eqB) (BufW.others BW c) }
    where
      bf : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs₀)) ≡ true
      bf j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym sl₀) (bc j′ lt)
      BW = toBuf-core 0 as ws mX fs₀ R₀ h₀ (fits≡ fs₀ sl₀) (λ j′ lt → bf j′ (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans la (Data.Nat.Properties.n≤1+n B))))
             (Data.Nat.Properties.≤-trans la (Data.Nat.Properties.n≤1+n B)) rd₀
      fsA = runS (toBuf 0 as) fs₀
      alA : falloc fsA ≡ falloc fs₀
      alA = BufW.alloc BW
      hA = BufW.runs BW
      g0 : (0 <ᵇ AllocState.frame-slots (falloc fsA)) ≡ true
      g0 = subst (λ q′ → (0 <ᵇ AllocState.frame-slots q′) ≡ true) (sym alA) (bf 0 (Data.Nat.s≤s Data.Nat.z≤n))
      fsB = runS (callArea as) fs₀
      eqB : fsB ≡ straight-go mov-to-input (straight-go (lea-slot 0) fsA)
      eqB = addr-in (toBuf 0 as) fs₀ hA g0
      eAB : falloc fsB ≡ falloc fsA
      eAB = cong falloc eqB
      KcA = keeps-cur (toBuf-all LK 0 as)
      RA = BufW.rel BW
      pubB : ∀ l → Pub l → readLoc (Mem.loc mX) l ≡ readLoc (floc fsB) l
      pubB (AtStack _ _) ()
      pubB (AtDynamic hl) pl = trans (MemRel.pub RA (AtDynamic hl) pl) (sym (cong (λ z → readLoc (floc z) (AtDynamic hl)) eqB))
      RB : MemRel B mX fsB
      RB = record { al-eq = trans (MemRel.al-eq RA) (sym eAB)
                  ; hlt-eq = trans (MemRel.hlt-eq RA) (sym (cong (λ z → LocState.halted (floc z)) eqB))
                  ; flt-eq = trans (MemRel.flt-eq RA) (sym (cong (λ z → LocState.faulted (floc z)) eqB))
                  ; lft-eq = trans (MemRel.lft-eq RA) (sym (cong (λ z → LocState.left (floc z)) eqB))
                  ; log-eq = trans (MemRel.log-eq RA) (sym (cong (λ z → LocState.ev-log (floc z)) eqB))
                  ; pub = pubB }

  -- (stage B) the area's address after the registers, or nothing
  tl : Bool → FlatState → FlatState
  tl true  x = x
  tl false x = straight-go mov-to-input (straight-go (lea-slot 0) x)

  tl-pres : ∀ {A : Set} (X : FlatState → A) → (∀ x → X (tl false x) ≡ X x) → ∀ r x → X (tl r x) ≡ X x
  tl-pres X h true  x = refl
  tl-pres X h false x = h x

  tl-run : ∀ r t (fs₀ : FlatState) → LocState.halted (floc (runS t fs₀)) ≡ false
         → (r ≡ false → (0 <ᵇ AllocState.frame-slots (falloc (runS t fs₀))) ≡ true)
         → runS (t ++ areaIf r) fs₀ ≡ tl r (runS t fs₀)
  tl-run true  t fs₀ hA g0 = runS-++ t [] fs₀
  tl-run false t fs₀ hA g0 = addr-in t fs₀ hA (g0 refl)

  areaSt : ∀ r → All Straight (areaIf r)
  areaSt true  = []
  areaSt false = st-load _ _ ∷ st-load _ _ ∷ []

  areaKp : ∀ r → All Keeps (areaIf r)
  areaKp true  = []
  areaKp false = kp-load _ _ ∷ kp-load _ _ ∷ []

  area-tl : ∀ r fsB → (r ≡ false → AddrAt fsB (cur (falloc fsB))) → AreaIn true r fsB
  area-tl true  fsB A = tt
  area-tl false fsB A = A refl

  -- ★ (D778) the arguments in the registers — (the top call) of a bare caller too: what reaches the frame within
  -- its reservation (`fsl`), a move through the buffer of a framed one (`bc`), the results' area of one alike (`g0`)
  pass-regsG : ∀ r as ws mX fs₀ → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false
             → (∀ j → (j <ᵇ FR) ≡ true → (j <ᵇ AllocState.frame-slots (falloc fs₀)) ≡ true)
             → (Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (namesToRegs argBase as) ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true)
             → (r ≡ false → (0 <ᵇ FR) ≡ true)
             → length as ≤ B → argBase + length as ≤ k → Rd fs₀ as ws → At image (fpc fs₀) (passT true r as) → Passed true r as ws mX fs₀ (runS (passT true r as) fs₀)
  pass-regsG r as ws mX fs₀ R₀ h₀ fsl bc g0′ la lk rd₀ at = record
    { flat  = straight-flat (passT true r as) fs₀ (λ _ → at)
                (++⁺ (RegForms.toRegs-all ldConst k ro B owner fb col us LS argBase as) (areaSt r)) (++⁺ (RegForms.toRegs-all ldConst k ro B owner fb col us LK argBase as) (areaKp r))
    ; rel   = RB
    ; runs  = trans (pr (λ z → LocState.halted (floc z)) (λ _ → refl)) hA
    ; alloc = trans eAB alA
    ; rets  = runS-fret (passT true r as) fs₀
    ; fcl   = runS-fcl (passT true r as) fs₀
    ; area  = area-tl r fsB AF
    ; args  = regs-hold-pt fsA fsB (λ i → pr (λ z → rdG z i) (λ _ → refl)) argBase ws (RegStep.ToRegs.held TR)
    ; slotB = trans (pr (λ z → LocState.stackMem (floc z) (cur (falloc fs₀)) B) (λ _ → refl))
                    (runS-slot B (namesToRegs argBase as) fs₀ KcA (freeB-run B (namesToRegs argBase as) (RegStep.toRegs-freeB ldConst k ro B owner fb col us bpC argBase as (toBuf-freeB 0 as la)) fs₀))
    ; other = λ f₁ j₁ ne → trans (pr (λ z → LocState.stackMem (floc z) f₁ j₁) (λ _ → refl))
                                 (runS-other (namesToRegs argBase as) fs₀ KcA (free-run (namesToRegs argBase as) (RegStep.toRegs-free ldConst k ro B owner fb col us (toBuf-free 0) argBase as) fs₀) f₁ j₁ ne)
    ; cols  = λ c e → trans (pr (λ z → rdC z c) (λ _ → refl)) (RegStep.ToRegs.slots TR c
                (subst (_≤ c) (trans (Data.Nat.Properties.m≤n⇒m⊓n≡m lk) (cong (argBase +_) (gets-lenRd as ws rd₀))) e)) }
    where
      gets-lenRd : ∀ as′ ws′ → Rd fs₀ as′ ws′ → length as′ ≡ length ws′
      gets-lenRd = RegStep.len-rd ldConst k ro B owner fb col us fs₀
      bpC : 0 < B
      bpC = Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.buf-pos fmt ldConst k ro (FunP.fn Pc)) (FunP.fnbuf Pc)
      bf : Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (namesToRegs argBase as) ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs₀)) ≡ true
      bf fr j′ lt = fsl j′ (bc fr j′ lt)
      TR = RegStep.toRegs-core ldConst k ro B owner fb col us argBase as ws mX fs₀ R₀ h₀ (λ n → gpfit n , λ q → fsl _ (slfit n q)) bf la lk (FunP.kgp Pc) rd₀
      fsA = runS (namesToRegs argBase as) fs₀
      alA : falloc fsA ≡ falloc fs₀
      alA = RegStep.ToRegs.alloc TR
      hA = RegStep.ToRegs.runs TR
      g0 : r ≡ false → (0 <ᵇ AllocState.frame-slots (falloc fsA)) ≡ true
      g0 e = subst (λ q′ → (0 <ᵇ AllocState.frame-slots q′) ≡ true) (sym alA) (fsl 0 (g0′ e))
      fsB = runS (passT true r as) fs₀
      eqB : fsB ≡ tl r fsA
      eqB = tl-run r (namesToRegs argBase as) fs₀ hA g0
      pr : ∀ {A : Set} (X : FlatState → A) → (∀ x → X (tl false x) ≡ X x) → X fsB ≡ X fsA
      pr X h = trans (cong X eqB) (tl-pres X h r fsA)
      eAB : falloc fsB ≡ falloc fsA
      eAB = pr falloc (λ _ → refl)
      AF : r ≡ false → AddrAt fsB (cur (falloc fsB))
      AF e = trans (cong (λ z → Registers.input1 (LocState.regs (floc z))) eqF) (cong (λ q′ → SV-Ptr (AtStack (cur q′) 0)) (sym eAB))
           , cong (λ z → Registers.in1-ok (LocState.regs (floc z))) eqF
        where
          eqF : fsB ≡ tl false fsA
          eqF = subst (λ r′ → fsB ≡ tl r′ fsA) e eqB
      KcA = keeps-cur (RegForms.toRegs-all ldConst k ro B owner fb col us LK argBase as)
      RA = RegStep.ToRegs.rel TR
      pubB : ∀ l → Pub l → readLoc (Mem.loc mX) l ≡ readLoc (floc fsB) l
      pubB (AtStack _ _) ()
      pubB (AtDynamic hl) pl = trans (MemRel.pub RA (AtDynamic hl) pl) (sym (pr (λ z → readLoc (floc z) (AtDynamic hl)) (λ _ → refl)))
      RB : MemRel B mX fsB
      RB = record { al-eq = trans (MemRel.al-eq RA) (sym eAB)
                  ; hlt-eq = trans (MemRel.hlt-eq RA) (sym (pr (λ z → LocState.halted (floc z)) (λ _ → refl)))
                  ; flt-eq = trans (MemRel.flt-eq RA) (sym (pr (λ z → LocState.faulted (floc z)) (λ _ → refl)))
                  ; lft-eq = trans (MemRel.lft-eq RA) (sym (pr (λ z → LocState.left (floc z)) (λ _ → refl)))
                  ; log-eq = trans (MemRel.log-eq RA) (sym (pr (λ z → LocState.ev-log (floc z)) (λ _ → refl)))
                  ; pub = pubB }

  pass : ∀ (bc : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) b r as ws mX fs₀ → argsInRegs (length as) ≡ b → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false
       → AllocState.frame-slots (falloc fs₀) ≡ FR → length as ≤ B → Rd fs₀ as ws → At image (fpc fs₀) (passT b r as)
       → Passed b r as ws mX fs₀ (runS (passT b r as) fs₀)
  pass bc true  r as ws mX fs₀ q R₀ h₀ sl₀ la rd₀ at =
    pass-regsG r as ws mX fs₀ R₀ h₀ (λ j q′ → subst (λ z → (j <ᵇ z) ≡ true) (sym sl₀) q′) (λ _ → bc) (λ _ → bc 0 (Data.Nat.s≤s Data.Nat.z≤n))
      la (≤ᵇ-≤ (argBase + length as) k q) rd₀ at
  pass bc false r as ws mX fs₀ q R₀ h₀ sl₀ la rd₀ at = pass-area bc as ws mX fs₀ R₀ h₀ sl₀ la rd₀ at r

  -- (stage B) a callee keeping the area's address: the call's results do not fit
  keeps-call : ∀ {q ws rs} (Ce : Callee q ws rs) → keepsA (Callee.P Ce) ≡ false → inRegsN (length rs) ≡ false
  keeps-call {rs = rs} Ce kf =
    Once.LinCore.VCode.Check.Soundness.RetsBound.keeps-rs fmt ldConst k ro (length rs) (FunP.fn (Callee.P Ce))
      (subst (λ G → Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) G ≡ true) (sym (Callee.fnF Ce)) (Callee.rets Ce)) kf

  -- ★ (the top call) a call, its pass given: of a framed caller through its frame, of a bare one (a push function's
  -- top call) in registers. The caller's reservation and pushed frames from its `SlotsOK`; its pushed words kept
  call-core : ∀ (i : VIns ℕ) as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (i ⨾ c) e m st) fs) (Fr : Frames B (keepsA Pc) (FunP.h Pc) st fs)
            → defI i ≡ rs → copyOf i ≡ [] → (∀ n → memN n as ≡ true → memN n (useI i) ≡ true)
            → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
            → RetOK (FunP.fn Pc) st
            → ∀ {q} (Ce : Callee q ws rs) → Across LI Pm col q c rs → Within k (Once.LinCore.VCode.Compile.Bounds.Held.boundE H k q) (FunP.h Pc) → ∀ mX fs₀ (callI : AbstractInstr) → push-of callI ≡ 0
            → Kept k (FunP.h Pc) (LocState.regs (floc fs)) (LocState.regs (floc fs₀))
            → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false → HeapNS (Mem.loc mX)
            → falloc fs₀ ≡ falloc fs → fret fs₀ ≡ fret fs
            → (∀ f₁ j₁ → LocState.stackMem (floc fs₀) f₁ j₁ ≡ LocState.stackMem (floc fs) f₁ j₁) → (∀ c′ → rdC fs₀ c′ ≡ rdC fs c′)
            → ∀ b → argsInRegs (length as) ≡ b
            → At image (fpc fs₀) (passT b (inRegsN (length rs)) as ++ (callI ∷ (callBack rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c))))
            → All (FunP.Bl Pc) (passT b (inRegsN (length rs)) as ++ (callI ∷ (callBack rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c))))
            → (Run.nx Rn < nb → fetch image (fpc fs₀ + length (passT b (inRegsN (length rs)) as ++ (callI ∷ (callBack rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)))))
                                ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
            → (∀ fsB → FlatState.fclosure fsB ≡ FlatState.fclosure fs₀ → (∀ hl → LocState.heapMem (floc fsB) hl ≡ LocState.heapMem (floc fs₀) hl)
               → flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB)
            → (Rd fs₀ as ws → At image (fpc fs₀) (passT b (inRegsN (length rs)) as)
               → Passed b (inRegsN (length rs)) as ws mX fs₀ (runS (passT b (inRegsN (length rs)) as) fs₀))
            → (b ≡ false → length ws ≤ AllocState.frame-slots (falloc fs))
            → (anyB fs ≡ true → FunP.FR (Callee.P Ce) ≡ 0)
            → (anyB fs ≡ true → LocState.stackMem (floc (runS (passT b (inRegsN (length rs)) as) fs₀)) (cur (falloc fs)) 0
                                ≡ LocState.stackMem (floc fs₀) (cur (falloc fs)) 0)
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs₀ fs′) λ ch
              → CJ.Run (Callee.P Ce) (called Ce frm bl e c rs mX st) fs′ × Frames (FunP.B (Callee.P Ce)) (keepsA (Callee.P Ce)) (FunP.h (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                × (anyB fs′ ≡ anyB fs) × PKept fs fs′ × Into (Callee.j Ce) ch
  call-core i as rs c frm bl e m st fs {ws} Rn Fr dI cp ua g fq la pl rk {q} Ce xc₀ hle₀ mX fs₀ callI pz ab₀ R₀ h₀ hnsX alE fretE stE rdE b qb at₁ bel₁ fall₁ exe psF wlF bA s0 =
    Flat.e-M FA + proj₁ EC , fsP , chain , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ EC)))) , frames′
    , trans (cong (λ a → anyPush (AllocState.saved-frames a) (AllocState.marks a)) (EnterKeep.alloc K))
            (cong (λ a → anyPush (AllocState.saved-frames a) (AllocState.marks a)) (trans eBal alE))
    , pk , ctl
    where
      sp = susp frm bl e c rs
      al = falloc fs
      al₀ = falloc fs₀
      R₀′ = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      tP = passT b (inRegsN (length rs)) as
      lw : length as ≡ length ws
      lw = gets-len e as g
      rd₀ : Rd fs₀ as ws
      rd₀ = rd-same as ws rdE (gets-rd e as {ws} {fs} {proj₁ (walk (i ⨾ c))} g (λ n mn → mem-unionˡ n (useI i) _ (ua n mn)) (Run.names Rn))
      -- ★ the arguments out, the area's address into `Input1`
      PS = psF rd₀ (At-++ˡ image (fpc fs₀) tP _ at₁)
      fsB = runS tP fs₀
      FA : Flat fs₀ fsB (length tP)
      FA = Passed.flat PS
      hB : LocState.halted (floc fsB) ≡ false
      hB = Passed.runs PS
      alB = falloc fsB
      eBal : alB ≡ al₀
      eBal = Passed.alloc PS
      fB = cur alB
      pB : fpc fsB ≡ fpc fs₀ + length tP
      pB = Flat.e-pc FA hB
      fetch-cf : fetch image (fpc fsB) ≡ just callI
      fetch-cf = subst (λ p → fetch image p ≡ just callI) (trans (Data.Nat.Properties.+-identityʳ _) (sym pB))
                       (At-++ʳ image (fpc fs₀) tP _ at₁ 0 callI refl)
      RB = Passed.rel PS
      -- the call instruction: the closure register and the heap as at the pass's start
      exec-cf : flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB
      exec-cf = exe fsB (Passed.fcl PS) (λ hl → trans (sym (MemRel.pub RB (AtDynamic hl) tt)) (MemRel.pub R₀ (AtDynamic hl) tt))
      -- the arguments where the callee reads them: the pass's choice is the callee's (the arity)
      eqA : b ≡ argsInRegs (length (VFun.params (Callee.F Ce)))
      eqA = trans (sym qb) (cong argsInRegs (trans lw (sym (Callee.arity Ce))))
      HB : ArgsAt (argsInRegs (length (VFun.params (Callee.F Ce)))) fsB ws
      HB = subst (λ c′ → ArgsAt c′ fsB ws) eqA (Passed.args PS)
      eal : alB ≡ al
      eal = trans eBal alE
      S = Run.slots Rn
      wl : argsInRegs (length (VFun.params (Callee.F Ce))) ≡ false → length ws ≤ AllocState.frame-slots alB
      wl ea = subst (length ws ≤_) (cong AllocState.frame-slots (sym eal)) (wlF (trans eqA ea))
      -- ★ the call, the callee's entry
      EC = enter-core Ce mX fsB callI pz (sp ∷ st) hB fetch-cf exec-cf RB b (inRegsN (length rs)) (sym eqA) (keeps-call Ce) (Passed.area PS) HB wl (gets-ns e as g (Run.ns Rn)) hnsX
             (λ q → bA (subst (λ a → anyPush (AllocState.saved-frames a) (AllocState.marks a) ≡ true) eal q))
      fsP = proj₁ (proj₂ EC)
      chP = proj₁ (proj₂ (proj₂ EC))
      K : EnterKeep Ce fsB fsP
      K = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ EC))))
      -- ★ the caller, suspended
      DS = defs-sep i c rs dI cp (Run.apartC Rn)
      g′ = calleeF Ce fB
      neB : ∀ f₁ → fB ≡ f₁ ⊎ fB ≺ f₁ → ¬ g′ ≡ f₁
      neB f₁ (inj₁ e₁) q′ = ≺-irrefl (subst (_≺ fB) (trans q′ (sym e₁)) (callee-≺ Ce fB))
      neB f₁ (inj₂ lt) q′ = ≺-irrefl (subst (_≺ f₁) q′ (≺-trans (callee-≺ Ce fB) lt))
      live : ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → memN n (proj₁ (walk (i ⨾ c))) ≡ true
      live n mn = mem-unionʳ n (useI i) (minusN (proj₁ (walk c)) (defI i)) (subst (λ d → memN n (minusN (proj₁ (walk c)) d) ≡ true) (sym dI) mn)
      -- ★ the callee writes below its bound, the caller's and the names' places above it
      hC = FunP.h (Callee.P Ce)
      hle : Within k hC (FunP.h Pc)
      hle = subst (λ h → Within k h (FunP.h Pc)) (sym (Callee.bnd Ce)) hle₀
      xc : ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → hC ⊓ k ≤ col n
      xc n mn = subst (λ h → h ⊓ k ≤ col n) (sym (Callee.bnd Ce)) (xc₀ n mn)
      passed : (argBase + length as) ⊓ k ≤ hC ⊓ k
      passed = Data.Nat.Properties.⊓-glb (subst (λ z → (argBase + z) ⊓ k ≤ hC) (trans (Callee.arity Ce) (sym lw)) (Callee.parsh Ce)) (Data.Nat.Properties.m⊓n≤n (argBase + length as) k)
      nmS : ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → ∀ w → e n ≡ just w → rdIn B fB (col n) fsP ≡ just w
      nmS n mn w en =
        trans (rdIn-keep {hC} B fB (col n) {fsB} {fsP} (xc n mn) (EnterKeep.regs K)
                         (EnterKeep.other K fB (Once.LinCore.VCode.Compile.Slot.slot k B (col n)) (neB fB (inj₁ refl))))
              (trans (Passed.cols PS (col n) (Data.Nat.Properties.≤-trans passed (xc n mn))) (trans (rdE (col n)) (Run.names Rn n (live n mn) w en)))
      saved : SavedAt Pc hC sp fB (AllocState.frame-slots alB) (suc (fpc fsB)) fsP
      saved = record
        { fr-eq = fq ; nx = Run.nx Rn ; lab = Run.lab Rn
        ; fall = λ lt → subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                              (trans (cong (fpc fs₀ +_) (Data.List.Properties.length-++ tP))
                                (trans (sym (Data.Nat.Properties.+-assoc (fpc fs₀) (length tP) (suc (length (callBack rs ++ R₀′)))))
                                  (trans (Data.Nat.Properties.+-suc (fpc fs₀ + length tP) (length (callBack rs ++ R₀′)))
                                    (cong (λ p → suc p + length (callBack rs ++ R₀′)) (sym pB)))))
                              (fall₁ lt)
        ; at = subst (λ p → At image (suc p) (callBack rs ++ R₀′)) (sym pB)
                     (At-∷ image (fpc fs₀ + length tP) callI _ (At-++ʳ image (fpc fs₀) tP _ at₁))
        ; bel = Data.List.Relation.Unary.All.tail (++⁻ʳ tP bel₁)
        ; cross = xc ; names = nmS
        ; apartC = proj₂ (proj₂ DS) ; rsep = proj₁ DS ; rdist = proj₁ (proj₂ DS)
        ; D = Run.D Rn ; defd = subst (λ d → CD.codeD Pc (unionN d (Run.D Rn)) c ≡ true) dI (∧-r _ (Run.defd Rn))
        ; dfn = Run.dfn Rn ; ns = Run.ns Rn
        ; sblk = proj₁ pl ; spos = proj₁ (proj₁ (proj₂ pl)) ; sown = proj₂ (proj₁ (proj₂ pl)) ; rbuf = proj₂ (proj₂ pl) }
      eqC : cur al ≡ fB
      eqC = sym (cong cur (trans eBal alE))
      eb : LocState.stackMem (floc fsP) (cur al) B ≡ LocState.stackMem (floc fs) (cur al) B
      eb = trans (EnterKeep.other K (cur al) B (neB (cur al) (inj₁ (sym eqC))))
                 (trans (subst (λ q′ → LocState.stackMem (floc fsB) q′ B ≡ LocState.stackMem (floc fs₀) q′ B) (cong cur alE) (Passed.slotB PS))
                        (stE (cur al) B))
      ea : ∀ f₁ j₁ → cur al ≺ f₁ → LocState.stackMem (floc fsP) f₁ j₁ ≡ LocState.stackMem (floc fs) f₁ j₁
      ea f₁ j₁ lt = trans (EnterKeep.other K f₁ j₁ (neB f₁ (inj₂ (subst (_≺ f₁) eqC lt))))
                          (trans (Passed.other PS f₁ j₁ (λ q′ → ≺-irrefl (subst (_≺ f₁) (trans (cong cur (sym alE)) q′) lt)))
                                 (stE f₁ j₁))
      abP : Kept k (FunP.h Pc) (LocState.regs (floc fs)) (LocState.regs (floc fsP))
      abP = kept-trans (LocState.regs (floc fs)) (LocState.regs (floc fs₀)) (LocState.regs (floc fsP)) ab₀
              (kept-trans (LocState.regs (floc fs₀)) (LocState.regs (floc fsB)) (LocState.regs (floc fsP))
                (Bounded.kept-run H k tP fs₀ (++⁻ˡ tP bel₁))
                (kept-up (LocState.regs (floc fsB)) (LocState.regs (floc fsP)) hle (EnterKeep.regs K)))
      rest : Chain fB B (keepsA Pc) (FunP.h Pc) st (savedOf alB) (fret fsB) fsP
      rest = subst (λ q′ → Chain (cur q′) B (keepsA Pc) (FunP.h Pc) st (savedOf q′) (fret fsB) fsP) (sym (trans eBal alE))
               (subst (λ rr → Chain (cur al) B (keepsA Pc) (FunP.h Pc) st (savedOf al) rr fsP) (sym (trans (Passed.rets PS) fretE))
                 (chain-keep abP eb ea Fr))
      frames′ : Frames (FunP.B (Callee.P Ce)) (keepsA (Callee.P Ce)) (FunP.h (Callee.P Ce)) (sp ∷ st) fsP
      frames′ = frames-in Ce K hle saved rk (slotsSaved (λ q′ → trans (cong AllocState.frame-slots eal) (SlotsOK.own S (subst (λ a → by-push (AllocState.saved-frames a) (AllocState.marks a) ≡ false) eal q′)))
                                                (λ pt → trans (cong AllocState.frame-slots eal) (SlotsOK.one S (subst (λ a → by-push (AllocState.saved-frames a) (AllocState.marks a) ≡ true) eal pt)))
                                                (λ a′ → SlotsOK.bareA S (subst (λ a → anyPush (AllocState.saved-frames a) (AllocState.marks a) ≡ true) eal a′))) rest
      -- (the top call) the callee's pushed frames: the caller's (its call mark skipped), their slot 0 as before
      pk : PKept fs fsP
      pk g′′ p = p₀ , go (pushed-up Fr p₀)
        where
          p₁ : PushedIn fB (AllocState.saved-frames alB) (AllocState.marks alB) g′′
          p₁ = subst (λ a → PushedIn (cur a) (AllocState.saved-frames a) (AllocState.marks a) g′′) (EnterKeep.alloc K) p
          p₀ : PushedIn (cur al) (AllocState.saved-frames al) (AllocState.marks al) g′′
          p₀ = subst (λ a → PushedIn (cur a) (AllocState.saved-frames a) (AllocState.marks a) g′′) eal p₁
          go : g′′ ≡ cur al ⊎ cur al ≺ g′′ → LocState.stackMem (floc fsP) g′′ 0 ≡ LocState.stackMem (floc fs) g′′ 0
          go (inj₁ refl) = trans (EnterKeep.other K (cur al) 0 (neB (cur al) (inj₁ (sym eqC))))
                                 (trans (s0 (pushed-in-any (cur al) (AllocState.saved-frames al) (AllocState.marks al) (cur al) p₀)) (stE (cur al) 0))
          go (inj₂ lt) = ea g′′ 0 lt
      chain = FlatSteps-++ (Flat.e-chain FA) chP
      ctl : Into (Callee.j Ce) chain
      ctl = into-after (Flat.e-chain FA) {chP} (Flat.e-ctrl FA) (proj₁ (proj₂ (proj₂ (proj₂ EC))))

  call-tail : ∀ (i : VIns ℕ) as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (i ⨾ c) e m st) fs) (Fr : Frames B (keepsA Pc) (FunP.h Pc) st fs)
            → defI i ≡ rs → copyOf i ≡ [] → (∀ n → memN n as ≡ true → memN n (useI i) ≡ true)
            → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
            → RetOK (FunP.fn Pc) st
            → ∀ {q} (Ce : Callee q ws rs) → Across LI Pm col q c rs → Within k (Once.LinCore.VCode.Compile.Bounds.Held.boundE H k q) (FunP.h Pc) → ∀ mX fs₀ (callI : AbstractInstr) → push-of callI ≡ 0
            → Once.LinCore.VCode.Compile.Bounds.frameless callI ≡ false
            → Kept k (FunP.h Pc) (LocState.regs (floc fs)) (LocState.regs (floc fs₀))
            → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false → HeapNS (Mem.loc mX)
            → falloc fs₀ ≡ falloc fs → fret fs₀ ≡ fret fs
            → (∀ f₁ j₁ → LocState.stackMem (floc fs₀) f₁ j₁ ≡ LocState.stackMem (floc fs) f₁ j₁) → (∀ c′ → rdC fs₀ c′ ≡ rdC fs c′)
            → ∀ b → argsInRegs (length as) ≡ b
            → At image (fpc fs₀) (passT b (inRegsN (length rs)) as ++ (callI ∷ (callBack rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c))))
            → All (FunP.Bl Pc) (passT b (inRegsN (length rs)) as ++ (callI ∷ (callBack rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c))))
            → (Run.nx Rn < nb → fetch image (fpc fs₀ + length (passT b (inRegsN (length rs)) as ++ (callI ∷ (callBack rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)))))
                                ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
            → (∀ fsB → FlatState.fclosure fsB ≡ FlatState.fclosure fs₀ → (∀ hl → LocState.heapMem (floc fsB) hl ≡ LocState.heapMem (floc fs₀) hl)
               → flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB)
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs₀ fs′) λ ch
              → CJ.Run (Callee.P Ce) (called Ce frm bl e c rs mX st) fs′ × Frames (FunP.B (Callee.P Ce)) (keepsA (Callee.P Ce)) (FunP.h (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                × (anyB fs′ ≡ true → ⊥) × Into (Callee.j Ce) ch
  call-tail i as rs c frm bl e m st fs {ws} Rn Fr dI cp ua g fq la pl rk {q} Ce xc₀ hle₀ mX fs₀ callI pz fc ab₀ R₀ h₀ hnsX alE fretE stE rdE b qb at₁ bel₁ fall₁ exe =
    proj₁ T , proj₁ (proj₂ T) , proj₁ (proj₂ (proj₂ T)) , proj₁ (proj₂ (proj₂ (proj₂ T))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T))))
    , (λ q′ → na₀ (trans (sym (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T))))))) q′)) , proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T))))))
    where
      tP = passT b (inRegsN (length rs)) as
      -- (D812) a function that calls has its frame: its call reaches it (it is not bare)
      bufC : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true
      bufC = bufit (Data.List.Relation.Unary.All.head (++⁻ʳ tP bel₁)) fc
      -- (plan 0.159 arm 2) so it runs under a call's mark, nothing pushed (`SlotsOK.bare`, `bareA`)
      np₀ : pushedB fs ≡ true → ⊥
      np₀ q′ = t≢f (trans (sym (bufC B (Data.Nat.Properties.n<1+n B))) (subst (λ z → (B <ᵇ z) ≡ false) (sym (SlotsOK.bare (Run.slots Rn) q′)) refl))
      na₀ : anyB fs ≡ true → ⊥
      na₀ q′ = t≢f (trans (sym (bufC B (Data.Nat.Properties.n<1+n B))) (subst (λ z → (B <ᵇ z) ≡ false) (sym (SlotsOK.bareA (Run.slots Rn) q′)) refl))
      sl₀ : AllocState.frame-slots (falloc fs₀) ≡ FR
      sl₀ = trans (cong AllocState.frame-slots alE) (own-np (Run.slots Rn) np₀)
      lw : length as ≡ length ws
      lw = gets-len e as g
      wlF : b ≡ false → length ws ≤ AllocState.frame-slots (falloc fs)
      wlF _ = subst (length ws ≤_) (sym (trans (cong AllocState.frame-slots (sym alE)) sl₀))
                (Data.Nat.Properties.≤-trans (subst (_≤ B) lw la)
                  (Data.Nat.Properties.<⇒≤ (Data.Nat.Properties.<ᵇ⇒< B FR (subst Data.Bool.T (sym (bufC B (Data.Nat.Properties.n<1+n B))) tt))))
      T = call-core i as rs c frm bl e m st fs Rn Fr dI cp ua g fq la pl rk Ce xc₀ hle₀ mX fs₀ callI pz ab₀ R₀ h₀ hnsX alE fretE stE rdE b qb at₁ bel₁ fall₁ exe
            (λ rd₀ at′ → pass bufC b (inRegsN (length rs)) as ws mX fs₀ qb R₀ h₀ sl₀ la rd₀ at′) wlF (λ q′ → ⊥-elim (na₀ q′)) (λ q′ → ⊥-elim (na₀ q′))

  ----------------------------------------------------------------------
  -- ★★★ `vcall`
  ----------------------------------------------------------------------

  joint-call : ∀ fn as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (vcall fn as rs ⨾ c) e m st) fs) (Fr : Frames B (keepsA Pc) (FunP.h Pc) st fs)
             → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
             → Across LI Pm col (e-fn fn) c rs
             → RetOK (FunP.fn Pc) st
             → (Ce : Callee (e-fn fn) ws rs)
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → stepS VP (vstate frm bl (vcall fn as rs ⨾ c) e m st) ≡ called Ce frm bl e c rs m st
                 × CJ.Run (Callee.P Ce) (called Ce frm bl e c rs m st) fs′ × Frames (FunP.B (Callee.P Ce)) (keepsA (Callee.P Ce)) (FunP.h (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                 × (anyB fs′ ≡ true → ⊥) × Into (Callee.j Ce) ch
  joint-call fn as rs c frm bl e m st fs {ws} Rn Fr g fq la pl xc rk Ce =
    proj₁ T , proj₁ (proj₂ T) , proj₁ (proj₂ (proj₂ T)) , v-eq , proj₂ (proj₂ (proj₂ T))
    where
      σ = vstate frm bl (vcall fn as rs ⨾ c) e m st
      R₀ = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      cf = instr-ctrl (c-call-fn fn)
      v-eq : stepS VP σ ≡ called Ce frm bl e c rs m st
      v-eq = trans (step-eq {σ} {maybe′ (λ ws′ → callS σ (findFn VP (e-fn fn)) ws′ c rs) (faultS σ) (gets e as)} refl (vm-runs Rn))
                   (trans (cong (maybe′ (λ ws′ → callS σ (findFn VP (e-fn fn)) ws′ c rs) (faultS σ)) g)
                          (cong (λ q′ → callS σ q′ ws c rs) (Callee.found Ce)))
      at₁ : At image (fpc fs) (callPass as rs ++ (cf ∷ (callBack rs ++ R₀)))
      at₁ = subst (At image (fpc fs)) (Data.List.Properties.++-assoc (callPass as rs) (cf ∷ callBack rs) R₀) (Run.at Rn)
      bel₁ : All (FunP.Bl Pc) (callPass as rs ++ (cf ∷ (callBack rs ++ R₀)))
      bel₁ = subst (All (FunP.Bl Pc)) (Data.List.Properties.++-assoc (callPass as rs) (cf ∷ callBack rs) R₀) (Run.bel Rn)
      T = call-tail (vcall fn as rs) as rs c frm bl e m st fs Rn Fr refl refl (λ n mn → mn) g fq la pl rk Ce xc
                    (λ lt → proj₂ (proj₁ (Data.List.Relation.Unary.All.head (++⁻ʳ (callPass as rs) bel₁)) lt)) m fs cf refl refl (kept-refl (FunP.h Pc) (LocState.regs (floc fs)))
                    (Run.rel Rn) (Run.runs Rn) (Run.hns Rn) refl refl (λ _ _ → refl) (λ _ → refl) (argsInRegs (length as)) refl at₁ bel₁
                    (λ lt → subst (λ t → fetch image (fpc fs + length t) ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                                  (Data.List.Properties.++-assoc (callPass as rs) (cf ∷ callBack rs) R₀) (Run.fall Rn lt))
                    (λ fsB _ _ → cong (λ z → do-call-at z fsB) (Callee.entry Ce))

  ----------------------------------------------------------------------
  -- ★★★ (plan 0.159 arm 2) `vcallt`: a push function's own top call. The caller bare (`FR ≡ 0`): its code reaches no
  -- frame, so its arguments and results are in registers; the callee itself, bare too. The caller suspended over its
  -- pushed frames, their words kept (`PKept`)
  ----------------------------------------------------------------------

  joint-calltop : ∀ fn as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (vcallt fn as rs ⨾ c) e m st) fs) (Fr : Frames B (keepsA Pc) (FunP.h Pc) st fs)
                → gets e as ≡ just ws → frm ≡ FR → FR ≡ 0 → length as ≤ B → CallPl bl c rs
                → Across LI Pm col (e-fn fn) c rs
                → RetOK (FunP.fn Pc) st
                → (Ce : Callee (e-fn fn) ws rs) → FunP.FR (Callee.P Ce) ≡ 0
                → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                  → stepS VP (vstate frm bl (vcallt fn as rs ⨾ c) e m st) ≡ called Ce frm bl e c rs m st
                    × CJ.Run (Callee.P Ce) (called Ce frm bl e c rs m st) fs′ × Frames (FunP.B (Callee.P Ce)) (keepsA (Callee.P Ce)) (FunP.h (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                    × (anyB fs′ ≡ anyB fs) × PKept fs fs′ × Into (Callee.j Ce) ch
  joint-calltop fn as rs c frm bl e m st fs {ws} Rn Fr g fq fr0 la pl xc rk Ce fr0′ =
    proj₁ T , proj₁ (proj₂ T) , proj₁ (proj₂ (proj₂ T)) , v-eq , proj₂ (proj₂ (proj₂ T))
    where
      σ = vstate frm bl (vcallt fn as rs ⨾ c) e m st
      R₀ = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      cf = instr-ctrl (c-call-top fn)
      r = inRegsN (length rs)
      v-eq : stepS VP σ ≡ called Ce frm bl e c rs m st
      v-eq = trans (step-eq {σ} {maybe′ (λ ws′ → callS σ (findFn VP (e-fn fn)) ws′ c rs) (faultS σ) (gets e as)} refl (vm-runs Rn))
                   (trans (cong (maybe′ (λ ws′ → callS σ (findFn VP (e-fn fn)) ws′ c rs) (faultS σ)) g)
                          (cong (λ q′ → callS σ q′ ws c rs) (Callee.found Ce)))
      at₁ : At image (fpc fs) (callPass as rs ++ (cf ∷ (callBack rs ++ R₀)))
      at₁ = subst (At image (fpc fs)) (Data.List.Properties.++-assoc (callPass as rs) (cf ∷ callBack rs) R₀) (Run.at Rn)
      bel₁ : All (FunP.Bl Pc) (callPass as rs ++ (cf ∷ (callBack rs ++ R₀)))
      bel₁ = subst (All (FunP.Bl Pc)) (Data.List.Properties.++-assoc (callPass as rs) (cf ∷ callBack rs) R₀) (Run.bel Rn)
      -- its code reaches no frame
      allT : ∀ t → All (λ i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true) t → Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless t ≡ true
      allT []      []       = refl
      allT (i ∷ t) (p ∷ ps) = Relation.Binary.PropositionalEquality.Core.cong₂ Data.Bool._∧_ p (allT t ps)
      fl : ∀ {t} → All (FunP.Bl Pc) t → All (λ i → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true) t
      fl bl′ = Data.List.Relation.Unary.All.map (λ b′ → proj₂ b′ fr0) bl′
      ff : ∀ t → All (FunP.Bl Pc) t → Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless t ≡ false → ⊥
      ff t bl′ q′ = t≢f (trans (sym (allT t (fl bl′))) q′)
      frA : Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (callArea as) ≡ false
      frA = Once.LinCore.VCode.Compile.Bounds.fr-++ʳ (toBuf 0 as) (lea-slot 0 ∷ mov-to-input ∷ []) refl
      blP : All (FunP.Bl Pc) (passT (argsInRegs (length as)) r as)
      blP = ++⁻ˡ (passT (argsInRegs (length as)) r as) bel₁
      -- the pass: in registers
      psB : ∀ b → argsInRegs (length as) ≡ b → All (FunP.Bl Pc) (passT b r as) → Rd fs as ws → At image (fpc fs) (passT b r as)
          → Passed b r as ws m fs (runS (passT b r as) fs)
      psB true  q blp rd₀ at′ =
        pass-regsG r as ws m fs (Run.rel Rn) (Run.runs Rn) (slots-ᵇ (Run.slots Rn))
          (λ frl j′ lt → Once.LinCore.VCode.Compile.Bounds.framed-in bufit (namesToRegs argBase as) (++⁻ˡ (namesToRegs argBase as) blp) frl j′ lt)
          (λ e₀ → ⊥-elim (ff (areaIf r) (++⁻ʳ (namesToRegs argBase as) blp) (subst (λ r′ → Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (areaIf r′) ≡ false) (sym e₀) refl)))
          la (≤ᵇ-≤ (argBase + length as) k q) rd₀ at′
      psB false q blp rd₀ at′ = ⊥-elim (ff (callArea as) blp frA)
      wlF : argsInRegs (length as) ≡ false → length ws ≤ AllocState.frame-slots (falloc fs)
      wlF e₀ = ⊥-elim (ff (callArea as) (subst (λ b′ → All (FunP.Bl Pc) (passT b′ r as)) e₀ blP) frA)
      -- its slot 0 kept by the pass
      areaN : ∀ r′ → All NoPtrStore (areaIf r′)
      areaN true  = []
      areaN false = tt ∷ tt ∷ []
      s0B : ∀ b → All (FunP.Bl Pc) (passT b r as)
          → LocState.stackMem (floc (runS (passT b r as) fs)) (cur (falloc fs)) 0 ≡ LocState.stackMem (floc fs) (cur (falloc fs)) 0
      s0B true  blp = slot0-kept (passT true r as) fs (fl blp)
                        (++⁺ (RegStep.toRegs-nps ldConst k ro B owner fb col us argBase as (toBuf-nps 0 as)) (areaN r))
                        (keeps-cur (++⁺ (RegForms.toRegs-all ldConst k ro B owner fb col us LK argBase as) (areaKp r)))
      s0B false blp = ⊥-elim (ff (callArea as) blp frA)
      T = call-core (vcallt fn as rs) as rs c frm bl e m st fs Rn Fr refl refl (λ n mn → mn) g fq la pl rk Ce xc
                    (λ lt → proj₂ (proj₁ (Data.List.Relation.Unary.All.head (++⁻ʳ (callPass as rs) bel₁)) lt)) m fs cf refl (kept-refl (FunP.h Pc) (LocState.regs (floc fs)))
                    (Run.rel Rn) (Run.runs Rn) (Run.hns Rn) refl refl (λ _ _ → refl) (λ _ → refl) (argsInRegs (length as)) refl at₁ bel₁
                    (λ lt → subst (λ t → fetch image (fpc fs + length t) ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                                  (Data.List.Properties.++-assoc (callPass as rs) (cf ∷ callBack rs) R₀) (Run.fall Rn lt))
                    (λ fsB _ _ → cong (λ z → do-call-at z fsB) (Callee.entry Ce))
                    (psB (argsInRegs (length as)) refl blP) wlF (λ _ → fr0′) (λ _ → s0B (argsInRegs (length as)) blP)

  ----------------------------------------------------------------------
  -- ★★★ `vcallc`: a closure's call — its code word read through the closure (both machines read the heap
  -- word `w` of the closure, the flat one through the closure register `fclosure` and `sucHL`), then a call
  ----------------------------------------------------------------------

  private
    -- the code word's address, as the flat machine forms it
    suc-off : ∀ hl w → 1 ≤ w → sucHL (offsetHL hl (w ∸ 1)) ≡ offsetHL hl w
    suc-off (heap-loc r o) (suc w′) _ = refl

    elwv-st : ∀ r mv (s : LocState FS) f j → LocState.stackMem (exec-load-with-value r mv s) f j ≡ LocState.stackMem s f j
    elwv-st r (just v) s f j = refl
    elwv-st r nothing  s f j = refl

    guard-st : ∀ b (s x : LocState FS) f j → LocState.stackMem x f j ≡ LocState.stackMem s f j
             → LocState.stackMem (reg-guard b s x) f j ≡ LocState.stackMem s f j
    guard-st true  s x f j e = e
    guard-st false s x f j e = refl

  -- `get Input1 x` keeps the stack
  get-stack : ∀ x fs f j → LocState.stackMem (floc (runS (get Input1 x ∷ []) fs)) f j ≡ LocState.stackMem (floc fs) f j
  get-stack x fs f j = go (LocState.halted (floc fs))
    where
      s = floc fs
      al = falloc fs
      ld : ∀ src → (∀ s′ → LocState.stackMem (load-src src Input1 s′ al) f j ≡ LocState.stackMem s′ f j)
         → LocState.stackMem (floc (flat-step-straight (instr-load src Input1) fs)) f j ≡ LocState.stackMem s f j
      ld src e = at (FlatMachine.gate-ok {FS} (instr-load src Input1) s al)
        where
          at : ∀ G → LocState.stackMem (floc (straight-at G (instr-load src Input1) fs)) f j ≡ LocState.stackMem s f j
          at true  = guard-st (AbstractExec.load-ok? {FS} src Input1 s) s (load-src src Input1 s al) f j (e s)
          at false = refl
      gt : ∀ b → LocState.stackMem (floc (flat-step-straight (if b then instr-load (s-reg (Gp (col x))) Input1
                                                               else instr-load (s-word (p-slot (Once.LinCore.VCode.Compile.Slot.slot k B (col x)))) Input1) fs)) f j
                 ≡ LocState.stackMem s f j
      gt true  = ld (s-reg (Gp (col x))) (λ _ → refl)
      gt false = ld (s-word (p-slot (Once.LinCore.VCode.Compile.Slot.slot k B (col x)))) (λ s′ → elwv-st Input1 (LocState.stackMem s′ (AllocState.current-frame al) (Once.LinCore.VCode.Compile.Slot.slot k B (col x))) s′ f j)
      go : ∀ b → LocState.stackMem (floc (if b then fs else flat-step-straight (get Input1 x) fs)) f j ≡ LocState.stackMem s f j
      go true  = refl
      go false = gt (col x <ᵇ k)

  -- a `get` is a load, whichever its form
  getQ : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ r n → Q (get r n)
  getQ {Q} q r n = go (col n <ᵇ k)
    where
      go : ∀ b → Q (if b then instr-load (s-reg (Gp (col n))) r else instr-load (s-word (p-slot (Once.LinCore.VCode.Compile.Slot.slot k B (col n)))) r)
      go true  = q _ _
      go false = q _ _

  joint-callc : ∀ x w as rs c frm bl e m st fs {ws} {hl ℓ}
                  (Rn : Run (vstate frm bl (vcallc x w as rs ⨾ c) e m st) fs) (Fr : Frames B (keepsA Pc) (FunP.h Pc) st fs)
              → e x ≡ just (SV-Ptr (AtDynamic hl)) → 1 ≤ w
              → LocState.heapMem (floc fs) (offsetHL hl w) ≡ just (SV-Code ℓ)
              → in-block? (AllocState.block-size (falloc fs)) (AtDynamic (offsetHL hl (w ∸ 1))) ≡ true
              → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
              → Across LI Pm col (e-thunk ℓ) c rs
              → RetOK (FunP.fn Pc) st
              → (Ce : Callee (e-thunk ℓ) ws rs)
              → let p = SV-Ptr (AtDynamic hl)
                    m₁ = mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Input1 p) Output (SV-Code ℓ) }) (Mem.alloc m) in
                Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → stepS VP (vstate frm bl (vcallc x w as rs ⨾ c) e m st) ≡ called Ce frm bl e c rs m₁ st
                  × CJ.Run (Callee.P Ce) (called Ce frm bl e c rs m₁ st) fs′ × Frames (FunP.B (Callee.P Ce)) (keepsA (Callee.P Ce)) (FunP.h (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                  × (anyB fs′ ≡ true → ⊥) × Into (Callee.j Ce) ch
  joint-callc x w as rs c frm bl e m st fs {ws} {hl} {ℓ} Rn Fr ex w1 cw ib g fq la pl xc rk Ce =
    Flat.e-M F₀ + (1 + proj₁ T) , proj₁ (proj₂ T) , chain , v-eq , proj₁ (proj₂ (proj₂ (proj₂ T))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T))))
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T))))) , ctl
    where
      p = SV-Ptr (AtDynamic hl)
      rgm = LocState.regs (Mem.loc m)
      m₁ = mem (record (Mem.loc m) { regs = writeReg (writeReg rgm Input1 p) Output (SV-Code ℓ) }) (Mem.alloc m)
      σ = vstate frm bl (vcallc x w as rs ⨾ c) e m st
      R = Run.rel Rn
      h = Run.runs Rn
      R₀ = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      cc = instr-call-closure
      sv = instr-save-closure-reg
      kk = w ∸ 1
      ptr = SV-Ptr (AtDynamic (offsetHL hl kk))
      gI = get Input1 x
      aI = addr-at kk
      mvi = mov-to-input
      t₀ = gI ∷ aI ∷ mvi ∷ []
      -- ★ the VCode step: the code word through the closure, the callee found
      hwV : LocState.heapMem (Mem.loc m) (offsetHL hl w) ≡ just (SV-Code ℓ)
      hwV = trans (MemRel.pub R (AtDynamic (offsetHL hl w)) tt) cw
      sI = record (Mem.loc m) { regs = writeReg rgm Input1 p }
      m₁eq : Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (load-at w) (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p m) ≡ m₁
      m₁eq = cong (λ mv → mem (exec-load-with-value Output mv sI) (Mem.alloc m)) hwV
      K₁ : Mem → VState
      K₁ mm = maybe′ (λ ws′ → maybe′ (λ q′ → callS (record σ { vmem = mm }) (findFn VP q′) ws′ c rs) (faultS σ) (Machine.codeEntry {FS} {ℕ} Data.Nat._≟_ ldConst fr mm))
                     (faultS σ) (gets e as)
      Kp : StoredValue FS → VState
      Kp p′ = K₁ (Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (load-at w) (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p′ m))
      v-eq : stepS VP σ ≡ called Ce frm bl e c rs m₁ st
      v-eq = trans (step-eq {σ} {Step.use {FS} {ℕ} Data.Nat._≟_ ldConst e x m Kp (λ m′ → record σ { vmem = m′ })} refl (vm-runs Rn))
               (trans (cong (maybe′ Kp (record σ { vmem = Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m })) ex)
                 (trans (cong K₁ m₁eq)
                   (trans (cong (maybe′ (λ ws′ → callS (record σ { vmem = m₁ }) (findFn VP (e-thunk ℓ)) ws′ c rs) (faultS σ)) g)
                          (cong (λ q′ → callS (record σ { vmem = m₁ }) q′ ws c rs) (Callee.found Ce)))))
      -- ★ the flat machine: the closure into `Input1`, the code word's address, into `Input1`
      at₀ : At image (fpc fs) (t₀ ++ (sv ∷ ((callPass as rs ++ (cc ∷ callBack rs)) ++ R₀)))
      at₀ = Run.at Rn
      mx : memN x (proj₁ (walk (vcallc x w as rs ⨾ c))) ≡ true
      mx = mem-unionˡ x (x ∷ as) _ (cong (Data.Bool._∨ memN x as) (refl-ᵇ x))
      M₀ : Mid m fs fs 0
      M₀ = record { rel = R ; win = λ i () ; others = λ _ → refl ; alloc = refl ; runs = h }
      GI = get-in x p M₀ (fits fs (Run.slots Rn) x) (Run.names Rn x mx p ex)
      fs₁ = runS (gI ∷ []) fs
      M₁ = proj₁ GI
      s₁ = floc fs₁
      rg₁ = LocState.regs s₁
      al₁ = falloc fs₁
      aM : al₁ ≡ falloc fs
      aM = Mid.alloc M₁
      h₁ : LocState.halted s₁ ≡ false
      h₁ = Mid.runs M₁
      ip₁ : readReg rg₁ Input1 ≡ p
      ip₁ = sym (proj₁ (proj₂ GI))
      ib₁ : in-block? (AllocState.block-size al₁) (AtDynamic (offsetHL hl kk)) ≡ true
      ib₁ = subst (λ q′ → in-block? (AllocState.block-size q′) (AtDynamic (offsetHL hl kk)) ≡ true) (sym aM) ib
      fs₂ : FlatState
      fs₂ = record fs₁ { floc = record s₁ { regs = writeReg rg₁ Output ptr } ; fpc = suc (fpc fs₁) }
      eqA : straight-go aI fs₁ ≡ fs₂
      eqA = trans (cong (λ g → record fs₁ { floc = AbstractExec.reg-guard {FS} (g Data.Bool.∧ true) s₁ (AbstractExec.load-src {FS} (s-addr-at Input1 kk) Output s₁ al₁) ; fpc = suc (fpc fs₁) }) (proj₂ (proj₂ (proj₂ GI))))
            (trans (cong (λ v → record fs₁ { floc = exec-addr-at-resolved Output (AllocState.block-size al₁) kk (heap-gate (sv-as-loc v)) s₁ ; fpc = suc (fpc fs₁) }) ip₁)
                  (cong (λ b → record fs₁ { floc = exec-addr-in-block Output b (AtDynamic (offsetHL hl kk)) s₁ ; fpc = suc (fpc fs₁) }) ib₁))
      fs₃ = straight-go mvi fs₂
      eqT : runS t₀ fs ≡ fs₃
      eqT = trans (runS-++ (gI ∷ []) (aI ∷ mvi ∷ []) fs)
                  (trans (run-cons aI (mvi ∷ []) fs₁ h₁ refl) (trans (cong (runS (mvi ∷ [])) eqA) (run-cons mvi [] fs₂ h₁ refl)))
      F₀ : Flat fs (runS t₀ fs) 3
      F₀ = straight-flat t₀ fs (λ _ → At-++ˡ image (fpc fs) t₀ _ at₀)
                         (getQ {Straight} st-load Input1 x ∷ st-load _ _ ∷ st-load _ _ ∷ []) (getQ {Keeps} kp-load Input1 x ∷ kp-load _ _ ∷ kp-load _ _ ∷ [])
      pc₃ : fpc fs₃ ≡ fpc fs + 3
      pc₃ = trans (sym (cong fpc eqT)) (Flat.e-pc F₀ (trans (cong (λ z → LocState.halted (floc z)) eqT) h₁))
      -- ★ the closure register: the code word's address
      fs₄ = do-save-closure fs₃
      fetch-sv : fetch image (fpc fs₃) ≡ just sv
      fetch-sv = subst (λ q′ → fetch image q′ ≡ just sv) (trans (Data.Nat.Properties.+-identityʳ _) (sym pc₃))
                       (At-++ʳ image (fpc fs) t₀ _ at₀ 0 sv refl)
      ch₄ : FlatSteps image 1 fs₃ fs₄
      ch₄ = (h₁ , fetch-sv) ∷ []
      -- ★ from the area on, as a function's call
      -- the label after the code: past the closure's own setup
      Y₀ = (callPass as rs ++ (cc ∷ callBack rs)) ++ R₀
      fall₄ : Run.nx Rn < nb → fetch image (fpc fs₄ + length (callPass as rs ++ (cc ∷ (callBack rs ++ R₀))))
                               ≡ just (instr-ctrl (c-label (lab (Run.nx Rn))))
      fall₄ lt = subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                       (trans (sym (Data.Nat.Properties.+-assoc (fpc fs) 4 (length Y₀)))
                         (trans (cong (_+ length Y₀) (Data.Nat.Properties.+-suc (fpc fs) 3))
                           (trans (cong (λ q′ → suc q′ + length Y₀) (sym pc₃))
                             (cong (λ t → suc (fpc fs₃) + length t) (Data.List.Properties.++-assoc (callPass as rs) (cc ∷ callBack rs) R₀)))))
                       (Run.fall Rn lt)
      at₄ : At image (fpc fs₄) (callPass as rs ++ (cc ∷ (callBack rs ++ R₀)))
      at₄ = subst (λ q′ → At image (suc q′) (callPass as rs ++ (cc ∷ (callBack rs ++ R₀)))) (sym pc₃)
              (subst (At image (suc (fpc fs + 3))) (Data.List.Properties.++-assoc (callPass as rs) (cc ∷ callBack rs) R₀)
                (At-∷ image (fpc fs + 3) sv _ (At-++ʳ image (fpc fs) t₀ _ at₀)))
      bel₄ : All (FunP.Bl Pc) (callPass as rs ++ (cc ∷ (callBack rs ++ R₀)))
      bel₄ = subst (All (FunP.Bl Pc)) (Data.List.Properties.++-assoc (callPass as rs) (cc ∷ callBack rs) R₀)
               (Data.List.Relation.Unary.All.tail (++⁻ʳ t₀ (Run.bel Rn)))
      ab₄ : Kept k (FunP.h Pc) (LocState.regs (floc fs)) (LocState.regs (floc fs₄))
      ab₄ = subst (λ z → Kept k (FunP.h Pc) (LocState.regs (floc fs)) (LocState.regs (floc z))) eqT
              (Bounded.kept-run H k t₀ fs (++⁻ˡ t₀ (Run.bel Rn)))
      R₁ = Mid.rel M₁
      rgF = writeReg (writeReg rg₁ Output ptr) Input1 ptr
      R₄′ : MemRel B (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p m) fs₄
      R₄′ = P.At.rel-keep ldConst k ro B col (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p m) fs₁ R₁ h₁ 0 p fs₄ refl refl refl refl refl
                        (λ l _ → P.rd-regs ldConst k ro B col s₁ rgF l)
      R₄ : MemRel B m₁ fs₄
      R₄ = P.rel-regs ldConst k ro B col (writeReg (writeReg rgm Input1 p) Output (SV-Code ℓ)) R₄′
      hw₁ : LocState.heapMem s₁ (offsetHL hl w) ≡ just (SV-Code ℓ)
      hw₁ = trans (sym (MemRel.pub R₁ (AtDynamic (offsetHL hl w)) tt)) hwV
      exe : ∀ fsB → FlatState.fclosure fsB ≡ FlatState.fclosure fs₄ → (∀ hl′ → LocState.heapMem (floc fsB) hl′ ≡ LocState.heapMem (floc fs₄) hl′)
          → flat-exec-instr cc image fsB ≡ do-call-at (just (Callee.j Ce)) fsB
      exe fsB fcl hp =
        trans (cong (λ v → FlatMachine.do-call-sv {FS} image v fsB) fcl)
              (trans (cong (λ mv → FlatMachine.do-call-code {FS} image mv fsB)
                           (trans (hp (sucHL (offsetHL hl kk))) (trans (cong (LocState.heapMem s₁) (suc-off hl w w1)) hw₁)))
                     (cong (λ z → do-call-at z fsB) (Callee.entry Ce)))
      T = call-tail (vcallc x w as rs) as rs c frm bl e m st fs Rn Fr refl refl (λ n mn → ∨-l (n Data.Nat.≡ᵇ x) mn) g fq la pl rk Ce xc
                    (λ lt → proj₂ (proj₁ (Data.List.Relation.Unary.All.head (++⁻ʳ (callPass as rs) bel₄)) lt)) m₁ fs₄ cc refl refl ab₄ R₄ h₁ (Run.hns Rn) aM (runS-fret (gI ∷ []) fs) (λ f₁ j₁ → get-stack x fs f₁ j₁)
                    (λ c′ → Mid.others M₁ c′) (argsInRegs (length as)) refl at₄ bel₄ fall₄ exe
      chain = FlatSteps-++ (subst (λ z → FlatSteps image (Flat.e-M F₀) fs z) eqT (Flat.e-chain F₀))
                           (FlatSteps-++ ch₄ (proj₁ (proj₂ (proj₂ T))))
      ctl : Into (Callee.j Ce) chain
      ctl = into-after (subst (λ z → FlatSteps image (Flat.e-M F₀) fs z) eqT (Flat.e-chain F₀)) {FlatSteps-++ ch₄ (proj₁ (proj₂ (proj₂ T)))} (trans (ctrls-end eqT (Flat.e-chain F₀)) (Flat.e-ctrl F₀))
              (into-after ch₄ {proj₁ (proj₂ (proj₂ T))} refl (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T)))))))
        where
          ctrls-end : ∀ {n x y z} (eq : y ≡ z) (c : FlatSteps image n x y) → chain-ctrls (subst (λ w → FlatSteps image n x w) eq c) ≡ chain-ctrls c
          ctrls-end refl c = refl
