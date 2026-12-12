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

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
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
open import Once.LinCore.VCode.Emit.Frames {FS} using (Other; Free; FreeB)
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
open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; module VFun; VBlock; module VBlock; VCode; VIns; vcall; vcallc; _⨾_)
open import Once.LinCore.VCode.Emit.Placed fmt using (Pos)
import Once.LinCore.VCode.Emit.Placed
import Data.List.Properties
import Data.Bool
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; unionN; module Walk; defI; useI; copyOf)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; module Defd)
open import Once.LinCore.VCode.Emit.Names fmt using (module OnWalk; mem-unionˡ; mem-unionʳ; ∧-r; refl-ᵇ; ∨-l)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; kp-load; kp-store; keeps-of)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At; At-++ˡ; At-++ʳ; At-∷; Straight; st-load; st-store; st-sigop)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module BufStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module VopStep)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Return fmt {FS} using (win-saved; keeps-cur; module FromBufFrames)
open import Once.LinCore.VCode.Emit.RegPass fmt {FS} using (RegsHold; regs-hold-pt; rdG; module RegStep)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; HeapNS)
open import Once.LinCore.VCode.Emit.Frames {FS} using (runS-other; runS-slot; runS-fret; free-run; freeB-run)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (fetch; flat-exec-instr; do-call-at; find-fn; enter-call; grow-frame; do-thunk; straight-go; do-save-closure)

-- (the caller's parameters one record, `Pc`: the helpers below are lifted over it, not over its 25 fields)
module JointCall (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (image : AbstractTrace)
                 (Pc : Calls.FunP ldConst fr VP k ro image) where
  open Calls ldConst fr VP k ro image using (FunP; module FunP; SavedAt; Chain; above; Frames; chain-keep; RetOK)
  open FunP Pc using (B; fb; FR; owner; col; us; LI; Pm; ps; nb; gpfit; slfit; bufit)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; callS; faultS; findFn; Susp; susp; enterM; ∅)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; step-eq; vm-runs)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open OpStep ldConst k ro B owner fb col us using (LSQ; toBuf-all; gets-rd; gets-len; Mid; module Mid; get-in)
  open VopStep ldConst k ro B owner fb col us using (gets-ns)
  open BufStep ldConst k ro B owner fb col us using (Rd; BufW; module BufW; toBuf-core; rd-same)
  open ToBufFrames ldConst k ro B owner fb col us using (toBuf-free; toBuf-freeB)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN)
  open InFun owner B fb col us using (callArea; callPass; callBack; namesToRegs; fromBuf; codeC; toBuf; get; lab)
  open Walk LI Pm using (walk)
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
  module CJ (P : FunP) = Joint ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P)
  module CO (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CN (P : FunP) = Names k (FunP.B P)
  module CS (P : FunP) = Sets {FlatState} {StoredValue FS} (CN.rdC P) (FunP.col P)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CW (P : FunP) = Walk (FunP.LI P) (FunP.Pm P)
  module CD (P : FunP) = Defd (FunP.LI P) (FunP.Pm P)
  module EP (P : FunP) = EnterStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)

  -- (D587) a call's place: the caller's blocks its function's, its continuation in it, its results within its buffer
  CallPl : List (VBlock ℕ) → VCode ℕ → List ℕ → Set
  CallPl bl c rs = bl ≡ VFun.blocks (FunP.fn Pc) × Pos (FunP.fn Pc) c × length rs ≤ B

  -- (D778) the callee's parameters in: from the registers when they fit, else through the caller's buffer
  entryIn : FunP → List ℕ → AbstractTrace
  entryIn P prs = if inRegsN (length prs) then CE.regsToNames P prs else CE.paramsIn P 0 prs

  module RP (P : FunP) = RegStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module FBF (P : FunP) = FromBufFrames ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module RC = RegStep ldConst k ro B owner fb col us

  LSP : (P : FunP) → CO.LSQ P Straight
  LSP P = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LKP : (P : FunP) → CO.LSQ P Keeps
  LKP P = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  entryIn-all : ∀ {Q : AbstractInstr → Set} (P : FunP) → CO.LSQ P Q → ∀ prs c
              → All Q (if c then CE.regsToNames P prs else CE.paramsIn P 0 prs)
  entryIn-all P L prs true  = RP.fromRegs-all P L prs
  entryIn-all P L prs false = EP.paramsIn-all P (CO.LSQ.q-ld {P} L) (CO.LSQ.q-st {P} L) 0 prs

  -- the words a call passes: in the registers, or in the caller's buffer (its frame's first words)
  ArgsAt : Bool → FlatState → List (StoredValue FS) → Set
  ArgsAt true  fs ws = RegsHold fs 0 ws
  ArgsAt false fs ws = Holds (floc fs) (cur (falloc fs)) 0 ws

  ArgsIn : Bool → FlatState → Frame → List (StoredValue FS) → Set
  ArgsIn true  fs f ws = RegsHold fs 0 ws
  ArgsIn false fs f ws = Holds (floc fs) f 0 ws

  t≢f : true ≡ false → ⊥
  t≢f ()

  ≤ᵇ-≤ : ∀ a b → (a Data.Nat.≤ᵇ b) ≡ true → a ≤ b
  ≤ᵇ-≤ a b q = Data.Nat.Properties.≤ᵇ⇒≤ a b (subst Data.Bool.T (sym q) tt)

  -- the words, where the callee's entry finds them
  args-in : ∀ c (fsB fsE : FlatState) g ws → (∀ i → rdG fsE i ≡ rdG fsB i) → Other g (floc fsB) (floc fsE) → ¬ g ≡ cur (falloc fsB)
          → ArgsAt c fsB ws → ArgsIn c fsE (cur (falloc fsB)) ws
  args-in true  fsB fsE g ws e O ne H = regs-hold-pt fsB fsE e 0 ws H
  args-in false fsB fsE g ws e O ne H = EP.holds-other Pc {floc fsB} {floc fsE} 0 ws O ne H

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
    params-area-of P′ prs ws m′ fsE pdist (EP.paramsIn-core P′ prs ws 0 m′ fsE fB lw RE hE (CJ.fits P′ fsE slt) ip io winP neP HE)

  -- from the registers
  params-regs-of : ∀ (P′ : FunP) prs ws m′ fsE → 0 < FunP.B P′ → length prs ≤ FunP.B P′
                 → RP.FromRegs P′ m′ fsE (runS (CE.regsToNames P′ prs) fsE) ∅ prs ws prs
                 → EnterIn P′ prs ws m′ fsE (runS (CE.regsToNames P′ prs) fsE)
  params-regs-of P′ prs ws m′ fsE bp lB FR = record
    { rel = RP.FromRegs.rel {P′} FR ; runs = RP.FromRegs.runs {P′} FR ; alloc = RP.FromRegs.alloc {P′} FR
    ; names = RP.FromRegs.names {P′} FR
    ; other = runS-other (CE.regsToNames P′ prs) fsE (keeps-cur (RP.fromRegs-all P′ (LKP P′) prs))
                (free-run (CE.regsToNames P′ prs) (RP.fromRegs-free P′ (FBF.fromBuf-free P′ 0) prs) fsE)
    ; slot = runS-slot (FunP.B P′) (CE.regsToNames P′ prs) fsE (keeps-cur (RP.fromRegs-all P′ (LKP P′) prs))
               (freeB-run (FunP.B P′) (CE.regsToNames P′ prs) (RP.fromRegs-freeB P′ bp prs lB (FBF.fromBuf-freeB P′ 0 prs)) fsE) }

  params-regs : ∀ (P′ : FunP) prs ws m′ fsE → length prs ≡ length ws → MemRel (FunP.B P′) m′ fsE → LocState.halted (floc fsE) ≡ false
              → AllocState.frame-slots (falloc fsE) ≡ FunP.FR P′ → 0 < FunP.B P′ → length prs ≤ FunP.B P′ → length prs ≤ k
              → RegsHold fsE 0 ws
              → (∀ d d′ → memN d prs ≡ true → memN d′ prs ≡ true → d′ ≢ d → FunP.col P′ d′ ≢ FunP.col P′ d)
              → EnterIn P′ prs ws m′ fsE (runS (CE.regsToNames P′ prs) fsE)
  params-regs P′ prs ws m′ fsE lw RE hE slt bp lB lk H pdist =
    params-regs-of P′ prs ws m′ fsE bp lB
      (RP.fromRegs-core P′ prs ws m′ fsE ∅ [] prs RE hE (CJ.fits P′ fsE slt)
         (λ j′ lt → subst (λ z → (j′ <ᵇ z) ≡ true) (sym slt) (FunP.bufit P′ j′ lt)) lB lk (FunP.kgp P′) lw H (λ n ())
         (λ n mn nd → ⊥-elim (t≢f (trans (sym mn) nd))) (λ n mn nd → ⊥-elim (t≢f (trans (sym mn) nd))) pdist)

  params-in : ∀ (P′ : FunP) prs ws m′ fsE fB → ∀ c → inRegsN (length prs) ≡ c → ArgsIn c fsE fB ws
            → length prs ≡ length ws → MemRel (FunP.B P′) m′ fsE → LocState.halted (floc fsE) ≡ false
            → AllocState.frame-slots (falloc fsE) ≡ FunP.FR P′
            → Registers.input1 (LocState.regs (floc fsE)) ≡ SV-Ptr (AtStack fB 0) → Registers.in1-ok (LocState.regs (floc fsE)) ≡ true
            → (∀ j′ → j′ < 0 + length ws → in-window (live-frames (falloc fsE)) fB (j′ + 0) ≡ true) → ¬ cur (falloc fsE) ≡ fB
            → 0 < FunP.B P′ → length prs ≤ FunP.B P′
            → (∀ d d′ → memN d prs ≡ true → memN d′ prs ≡ true → d′ ≢ d → FunP.col P′ d′ ≢ FunP.col P′ d)
            → EnterIn P′ prs ws m′ fsE (runS (if c then CE.regsToNames P′ prs else CE.paramsIn P′ 0 prs) fsE)
  params-in P′ prs ws m′ fsE fB true  q A lw RE hE slt ip io winP neP bp lB pdist =
    params-regs P′ prs ws m′ fsE lw RE hE slt bp lB (≤ᵇ-≤ (length prs) k q) A pdist
  params-in P′ prs ws m′ fsE fB false q A lw RE hE slt ip io winP neP bp lB pdist =
    params-area P′ prs ws m′ fsE fB lw RE hE slt ip io winP neP A pdist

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
      code  : At image j (instr-ctrl (c-entry o (FunP.FR P)) ∷ mov-to-output ∷ store-at-slot (FunP.B P)
                          ∷ entryIn P (VFun.params F) ++ proj₁ (CE.codeC P (FunP.ps P) 0 labE (VFun.entry F)))
      -- (D627) the entry falls into block 0
      fallE : 0 < FunP.nb P → fetch image (suc j + length (mov-to-output ∷ store-at-slot (FunP.B P)
                          ∷ entryIn P (VFun.params F) ++ proj₁ (CE.codeC P (FunP.ps P) 0 labE (VFun.entry F))))
                          ≡ just (instr-ctrl (c-label (CE.lab P 0)))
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
      slot  : LocState.stackMem (floc fsP) (calleeF Ce (cur (falloc fsB))) (FunP.B (Callee.P Ce)) ≡ just (SV-Ptr (AtStack (cur (falloc fsB)) 0))

  -- a chain moved to an equal start counts its control steps alike
  ctrls-subst : ∀ {n x y z} (eq : x ≡ y) (c : FlatSteps image n x z) → chain-ctrls (subst (λ w → FlatSteps image n w z) eq c) ≡ chain-ctrls c
  ctrls-subst refl c = refl

  -- ★★ THE CALL'S WAY IN, from the call instruction on: the arguments in the caller's buffer, its address in
  -- `Input1`, the call entering the callee's code — its entry, its parameters in, its `Run`
  enter-core : ∀ {q ws rs} (Ce : Callee q ws rs) m fsB (callI : AbstractInstr) (stk : List Susp)
             → LocState.halted (floc fsB) ≡ false
             → fetch image (fpc fsB) ≡ just callI
             → flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB
             → MemRel B m fsB
             → Registers.input1 (LocState.regs (floc fsB)) ≡ SV-Ptr (AtStack (cur (falloc fsB)) 0)
             → Registers.in1-ok (LocState.regs (floc fsB)) ≡ true
             → ArgsAt (inRegsN (length (VFun.params (Callee.F Ce)))) fsB ws
             → length ws ≤ AllocState.frame-slots (falloc fsB)
             → All NS ws → HeapNS (Mem.loc m)
             → Σ ℕ λ M → Σ FlatState λ fsP → Σ (FlatSteps image M fsB fsP) λ ch
               → 1 ≤ chain-ctrls ch
                 × CJ.Run (Callee.P Ce) (vstate (fr (Callee.F Ce)) (VFun.blocks (Callee.F Ce)) (VFun.entry (Callee.F Ce))
                                                 (sets ∅ (VFun.params (Callee.F Ce)) ws) (enterM (fr (Callee.F Ce)) m) stk) fsP
                 × EnterKeep Ce fsB fsP
  enter-core {q} {ws} Ce m fsB callI stk hB fetch-cf exec-cf RB ip io HB wl nsW hnsM =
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
      mvo = mov-to-output
      sto = store-at-slot B′
      pIn = entryIn P′ prs
      tE = mvo ∷ sto ∷ pIn
      alB = falloc fsB
      fB = cur alB
      fsC : FlatState
      fsC = record fsB { falloc = enter-call alB ; fret = suc (fpc fsB) ∷ fret fsB ; flink = just (suc (fpc fsB)) ; fpc = j }
      fsD = do-thunk FR′ fsC
      fetch-ce : fetch image j ≡ just ce
      fetch-ce = subst (λ p → fetch image p ≡ just ce) (Data.Nat.Properties.+-identityʳ j) (Callee.code Ce 0 ce refl)
      -- the callee keeps the address (its slot `B′`) and takes its parameters in
      at₂ : At image (suc j) (tE ++ codeE)
      at₂ = At-∷ image j ce _ (Callee.code Ce)
      gB′ : (B′ <ᵇ FR′) ≡ true
      gB′ = FunP.bufit P′ B′ (Data.Nat.Properties.n<1+n B′)
      -- (D769) the caller's `Input1` is a written word (`io`), so the keep's check passes
      movAt : Bool → FlatState
      movAt b = record fsD { floc = record (floc fsD) { regs = record (LocState.regs (floc fsD))
                               { output = readReg (LocState.regs (floc fsD)) Input1 ; out-ok = b } } ; fpc = suc (fpc fsD) }
      fsE = straight-go sto (movAt true)
      eqE : runS (mvo ∷ sto ∷ []) fsD ≡ fsE
      eqE = trans (run-cons mvo (sto ∷ []) fsD hB refl) (trans (run-cons sto [] (straight-go mvo fsD) hB gB′) (cong (λ b → straight-go sto (movAt b)) io))
      fsP = runS tE fsD
      fsP′ = runS pIn fsE
      eqP : fsP ≡ fsP′
      eqP = trans (runS-++ (mvo ∷ sto ∷ []) pIn fsD) (cong (runS pIn) eqE)
      FE : CJ.Flat P′ fsD fsP (length tE)
      FE = CJ.straight-flat P′ tE fsD (λ _ → At-++ˡ image (suc j) tE codeE at₂)
             (st-load _ _ ∷ st-store _ _ ∷ entryIn-all P′ (LSP P′) prs (inRegsN (length prs)))
             (kp-load _ _ ∷ kp-store _ _ ∷ entryIn-all P′ (LKP P′) prs (inRegsN (length prs)))
      ch₂′ : FlatSteps image (2 + CJ.Flat.e-M {P′} FE) fsB fsP
      ch₂′ = (hB , fetch-cf) ∷ subst (λ z → FlatSteps image (1 + CJ.Flat.e-M {P′} FE) z fsP) (sym exec-cf)
                                     ((hB , fetch-ce) ∷ CJ.Flat.e-chain {P′} FE)
      tail₂ : FlatSteps image (1 + CJ.Flat.e-M {P′} FE) fsC fsP
      tail₂ = (hB , fetch-ce) ∷ CJ.Flat.e-chain {P′} FE
      ctl : 1 ≤ chain-ctrls ch₂′
      ctl = Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (ctrls-subst (sym exec-cf) tail₂)) (s≤s z≤n))
                                        (Data.Nat.Properties.m≤n+m _ (FlatEventTrace.ctrl-of {FS} callI))
      g′ = calleeF Ce fB
      neP : ¬ g′ ≡ fB
      neP q′ = ≺-irrefl (subst (_≺ fB) q′ (callee-≺ Ce fB))
      sX = floc (movAt true)
      oth : Other g′ (floc fsB) (floc fsE)
      oth g₁ j₁ ne = trans (store-frame sX g′ B′ _ g₁ j₁ ne) (clear-other (LocState.stackMem (floc fsB)) g′ FR′ g₁ j₁ ne)
      slotE : LocState.stackMem (floc fsE) g′ B′ ≡ just (SV-Ptr (AtStack fB 0))
      slotE = trans (stack-same sX g′ B′ _) (cong just ip)
      -- the relation, into the callee's frame
      m′ = enterM FR′ m
      pubE : ∀ l → Pub l → readLoc (Mem.loc m′) l ≡ readLoc (floc fsE) l
      pubE (AtStack _ _) ()
      pubE (AtDynamic hl) pl = MemRel.pub RB (AtDynamic hl) pl
      RE : MemRel B′ m′ fsE
      RE = record { al-eq = cong (λ q′ → grow-frame FR′ (enter-call q′)) (MemRel.al-eq RB)
                  ; hlt-eq = MemRel.hlt-eq RB ; flt-eq = MemRel.flt-eq RB ; lft-eq = MemRel.lft-eq RB ; log-eq = MemRel.log-eq RB
                  ; pub = pubE }
      AE : ArgsIn (inRegsN (length prs)) fsE fB ws
      AE = args-in (inRegsN (length prs)) fsB fsE g′ ws (λ i → refl) oth neP HB
      winP : ∀ j′ → j′ < 0 + length ws → in-window (live-frames (falloc fsE)) fB (j′ + 0) ≡ true
      winP j′ lt = win-saved (falloc fsE) fB (AllocState.frame-slots alB) (AllocState.saved-frames alB) (j′ + 0) refl neP
                     (subst (_< AllocState.frame-slots alB) (sym (Data.Nat.Properties.+-identityʳ j′)) (Data.Nat.Properties.<-≤-trans lt wl))
      bpE : 0 < B′
      bpE = Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.buf-pos fmt ldConst k ro (FunP.fn P′)) (FunP.fnbuf P′)
      lBE : length prs ≤ B′
      lBE = Data.Nat.Properties.≤-trans
              (subst (λ G → length (VFun.params G) ≤ Once.LinCore.VCode.Compile.Emit.Emit.bufOf fmt ldConst k ro (FunP.fn P′)) (Callee.fnF Ce)
                     (Once.LinCore.VCode.Emit.Placed.Sizes.params-buf fmt ldConst k ro (FunP.fn P′)))
              (FunP.fnbuf P′)
      PI : EnterIn P′ prs ws m′ fsE fsP′
      PI = params-in P′ prs ws m′ fsE fB (inRegsN (length prs)) refl AE (Callee.arity Ce) RE hB refl ip io winP neP bpE lBE (Callee.pdist Ce)
      aP : falloc fsP′ ≡ falloc fsE
      aP = EnterIn.alloc PI
      hP′ : LocState.halted (floc fsP′) ≡ false
      hP′ = EnterIn.runs PI
      hP : LocState.halted (floc fsP) ≡ false
      hP = trans (cong (λ z → LocState.halted (floc z)) eqP) hP′
      othP : Other g′ (floc fsE) (floc fsP′)
      othP = EnterIn.other PI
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
        ; slots  = cong AllocState.frame-slots aP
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
        ; fall   = λ lt → subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (CE.lab P′ 0))))
                                (trans (cong (suc j +_) (Data.List.Properties.length-++ tE))
                                       (trans (sym (Data.Nat.Properties.+-assoc (suc j) (length tE) (length codeE)))
                                              (cong (_+ length codeE) (trans (sym (CJ.Flat.e-pc {P′} FE hP)) (cong fpc eqP)))))
                                (Callee.fallE Ce lt) }
      run′ : CJ.Run P′ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM (fr F) m) stk) fsP
      run′ = subst (λ z → CJ.Run P′ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM (fr F) m) stk) z) (sym eqP)
               (subst (λ b → CJ.Run P′ (vstate b (VFun.blocks F) (VFun.entry F) (sets ∅ prs ws) (enterM b m) stk) fsP′) (sym (Callee.frF Ce)) run″)
      keep : EnterKeep Ce fsB fsP
      keep = record
        { alloc = trans (cong falloc eqP) aP
        ; rets  = trans (cong fret eqP) (runS-fret pIn fsE)
        ; other = λ g₁ j₁ ne → trans (cong (λ z → LocState.stackMem (floc z) g₁ j₁) eqP) (trans (othP g₁ j₁ ne) (oth g₁ j₁ ne))
        ; slot  = trans (cong (λ z → LocState.stackMem (floc z) g′ B′) eqP)
                        (trans (EnterIn.slot PI) slotE) }

  -- ★ the frames one deeper, from what the entry kept: the caller suspended at `fsB`
  frames-in : ∀ {q ws rs} (Ce : Callee q ws rs) {fsB fsP sp st} → EnterKeep Ce fsB fsP
            → SavedAt Pc sp (cur (falloc fsB)) (AllocState.frame-slots (falloc fsB)) (suc (fpc fsB)) fsP
            → RetOK (FunP.fn Pc) st
            → Chain (cur (falloc fsB)) B st (AllocState.saved-frames (falloc fsB)) (fret fsB) fsP
            → Frames (FunP.B (Callee.P Ce)) (sp ∷ st) fsP
  frames-in Ce {fsB} {fsP} {sp} {st} K S rk rest =
    subst (λ q′ → Chain (AllocState.current-frame q′) B′ (sp ∷ st) (AllocState.saved-frames q′) (fret fsP) fsP) (sym (EnterKeep.alloc K))
      (subst (λ rr → Chain g′ B′ (sp ∷ st) ((fB , AllocState.frame-slots alB) ∷ AllocState.saved-frames alB) rr fsP) (sym (EnterKeep.rets K))
        (above Pc (callee-≺ Ce fB) (EnterKeep.slot K) S rk rest))
    where
      B′ = FunP.B (Callee.P Ce)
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

  -- (D778) the arguments passed: in registers when they fit, else into the caller's buffer; the area's address into `Input1`
  passT : Bool → List ℕ → AbstractTrace
  passT b as = if b then namesToRegs as ++ lea-slot 0 ∷ mov-to-input ∷ [] else callArea as

  -- ★ what the pass leaves for the call
  record Passed (b : Bool) (as : List ℕ) (ws : List (StoredValue FS)) (mX : Mem) (fs₀ fsB : FlatState) : Set where
    field
      flat  : Flat fs₀ fsB (length (passT b as))
      rel   : MemRel B mX fsB
      runs  : LocState.halted (floc fsB) ≡ false
      alloc : falloc fsB ≡ falloc fs₀
      rets  : fret fsB ≡ fret fs₀
      fcl   : FlatState.fclosure fsB ≡ FlatState.fclosure fs₀
      ip    : Registers.input1 (LocState.regs (floc fsB)) ≡ SV-Ptr (AtStack (cur (falloc fsB)) 0)
      io    : Registers.in1-ok (LocState.regs (floc fsB)) ≡ true
      args  : ArgsAt b fsB ws
      slotB : LocState.stackMem (floc fsB) (cur (falloc fs₀)) B ≡ LocState.stackMem (floc fs₀) (cur (falloc fs₀)) B
      other : Other (cur (falloc fs₀)) (floc fs₀) (floc fsB)
      cols  : ∀ c → (c <ᵇ k) ≡ false → rdC fsB c ≡ rdC fs₀ c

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

  pass-area : ∀ as ws mX fs₀ → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false → AllocState.frame-slots (falloc fs₀) ≡ FR
            → length as ≤ B → Rd fs₀ as ws → At image (fpc fs₀) (callArea as) → Passed false as ws mX fs₀ (runS (callArea as) fs₀)
  pass-area as ws mX fs₀ R₀ h₀ sl₀ la rd₀ at = record
    { flat  = straight-flat (callArea as) fs₀ (λ _ → at)
                (++⁺ (toBuf-all LS 0 as) (st-load _ _ ∷ st-load _ _ ∷ [])) (++⁺ (toBuf-all LK 0 as) (kp-load _ _ ∷ kp-load _ _ ∷ []))
    ; rel   = RB
    ; runs  = trans (cong (λ z → LocState.halted (floc z)) eqB) hA
    ; alloc = trans eAB alA
    ; rets  = runS-fret (callArea as) fs₀
    ; fcl   = runS-fcl (callArea as) fs₀
    ; ip    = trans (cong (λ z → Registers.input1 (LocState.regs (floc z))) eqB) (cong (λ q′ → SV-Ptr (AtStack (cur q′) 0)) (sym eAB))
    ; io    = cong (λ z → Registers.in1-ok (LocState.regs (floc z))) eqB
    ; args  = subst (λ q′ → Holds (floc fsB) (cur q′) 0 ws) (sym (trans eAB alA))
                (holds-st (cur (falloc fs₀)) 0 ws (λ j′ → cong (λ z → LocState.stackMem (floc z) (cur (falloc fs₀)) j′) eqB) (BufW.holds BW))
    ; slotB = trans (cong (λ z → LocState.stackMem (floc z) (cur (falloc fs₀)) B) eqB)
                    (runS-slot B (toBuf 0 as) fs₀ KcA (freeB-run B (toBuf 0 as) (toBuf-freeB 0 as la) fs₀))
    ; other = λ f₁ j₁ ne → trans (cong (λ z → LocState.stackMem (floc z) f₁ j₁) eqB)
                                 (runS-other (toBuf 0 as) fs₀ KcA (free-run (toBuf 0 as) (toBuf-free 0 as) fs₀) f₁ j₁ ne)
    ; cols  = λ c _ → trans (cong (λ z → rdC z c) eqB) (BufW.others BW c) }
    where
      bf : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs₀)) ≡ true
      bf j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym sl₀) (bufit j′ lt)
      BW = toBuf-core 0 as ws mX fs₀ R₀ h₀ (fits fs₀ sl₀) bf (Data.Nat.Properties.≤-trans la (Data.Nat.Properties.n≤1+n B)) rd₀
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

  -- ★ (D778) the arguments in the registers
  pass-regs : ∀ as ws mX fs₀ → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false → AllocState.frame-slots (falloc fs₀) ≡ FR
            → length as ≤ B → length as ≤ k → Rd fs₀ as ws → At image (fpc fs₀) (passT true as) → Passed true as ws mX fs₀ (runS (passT true as) fs₀)
  pass-regs as ws mX fs₀ R₀ h₀ sl₀ la lk rd₀ at = record
    { flat  = straight-flat (passT true as) fs₀ (λ _ → at)
                (++⁺ (RC.toRegs-all LS as) (st-load _ _ ∷ st-load _ _ ∷ [])) (++⁺ (RC.toRegs-all LK as) (kp-load _ _ ∷ kp-load _ _ ∷ []))
    ; rel   = RB
    ; runs  = trans (cong (λ z → LocState.halted (floc z)) eqB) hA
    ; alloc = trans eAB alA
    ; rets  = runS-fret (passT true as) fs₀
    ; fcl   = runS-fcl (passT true as) fs₀
    ; ip    = trans (cong (λ z → Registers.input1 (LocState.regs (floc z))) eqB) (cong (λ q′ → SV-Ptr (AtStack (cur q′) 0)) (sym eAB))
    ; io    = cong (λ z → Registers.in1-ok (LocState.regs (floc z))) eqB
    ; args  = regs-hold-pt fsA fsB (λ i → cong (λ z → rdG z i) eqB) 0 ws (RC.ToRegs.held TR)
    ; slotB = trans (cong (λ z → LocState.stackMem (floc z) (cur (falloc fs₀)) B) eqB)
                    (runS-slot B (namesToRegs as) fs₀ KcA (freeB-run B (namesToRegs as) (RC.toRegs-freeB bpC as (toBuf-freeB 0 as la)) fs₀))
    ; other = λ f₁ j₁ ne → trans (cong (λ z → LocState.stackMem (floc z) f₁ j₁) eqB)
                                 (runS-other (namesToRegs as) fs₀ KcA (free-run (namesToRegs as) (RC.toRegs-free (toBuf-free 0) as) fs₀) f₁ j₁ ne)
    ; cols  = λ c e → trans (cong (λ z → rdC z c) eqB) (RC.ToRegs.slots TR c e) }
    where
      bpC : 0 < B
      bpC = Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.buf-pos fmt ldConst k ro (FunP.fn Pc)) (FunP.fnbuf Pc)
      bf : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs₀)) ≡ true
      bf j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym sl₀) (bufit j′ lt)
      TR = RC.toRegs-core as ws mX fs₀ R₀ h₀ (fits fs₀ sl₀) bf la lk (FunP.kgp Pc) rd₀
      fsA = runS (namesToRegs as) fs₀
      alA : falloc fsA ≡ falloc fs₀
      alA = RC.ToRegs.alloc TR
      hA = RC.ToRegs.runs TR
      g0 : (0 <ᵇ AllocState.frame-slots (falloc fsA)) ≡ true
      g0 = subst (λ q′ → (0 <ᵇ AllocState.frame-slots q′) ≡ true) (sym alA) (bf 0 (Data.Nat.s≤s Data.Nat.z≤n))
      fsB = runS (passT true as) fs₀
      eqB : fsB ≡ straight-go mov-to-input (straight-go (lea-slot 0) fsA)
      eqB = addr-in (namesToRegs as) fs₀ hA g0
      eAB : falloc fsB ≡ falloc fsA
      eAB = cong falloc eqB
      KcA = keeps-cur (RC.toRegs-all LK as)
      RA = RC.ToRegs.rel TR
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

  pass : ∀ b as ws mX fs₀ → inRegsN (length as) ≡ b → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false
       → AllocState.frame-slots (falloc fs₀) ≡ FR → length as ≤ B → Rd fs₀ as ws → At image (fpc fs₀) (passT b as)
       → Passed b as ws mX fs₀ (runS (passT b as) fs₀)
  pass true  as ws mX fs₀ q R₀ h₀ sl₀ la rd₀ at = pass-regs as ws mX fs₀ R₀ h₀ sl₀ la (≤ᵇ-≤ (length as) k q) rd₀ at
  pass false as ws mX fs₀ q R₀ h₀ sl₀ la rd₀ at = pass-area as ws mX fs₀ R₀ h₀ sl₀ la rd₀ at

  call-tail : ∀ (i : VIns ℕ) as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (i ⨾ c) e m st) fs) (Fr : Frames B st fs)
            → defI i ≡ rs → copyOf i ≡ [] → (∀ n → memN n as ≡ true → memN n (useI i) ≡ true)
            → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
            → (∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
            → RetOK (FunP.fn Pc) st
            → ∀ {q} (Ce : Callee q ws rs) mX fs₀ (callI : AbstractInstr)
            → MemRel B mX fs₀ → LocState.halted (floc fs₀) ≡ false → HeapNS (Mem.loc mX)
            → falloc fs₀ ≡ falloc fs → fret fs₀ ≡ fret fs
            → (∀ f₁ j₁ → LocState.stackMem (floc fs₀) f₁ j₁ ≡ LocState.stackMem (floc fs) f₁ j₁) → (∀ c′ → rdC fs₀ c′ ≡ rdC fs c′)
            → ∀ b → inRegsN (length as) ≡ b
            → At image (fpc fs₀) (passT b as ++ (callI ∷ (callBack rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c))))
            → (Run.nx Rn < nb → fetch image (fpc fs₀ + length (passT b as ++ (callI ∷ (callBack rs ++ proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)))))
                                ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
            → (∀ fsB → FlatState.fclosure fsB ≡ FlatState.fclosure fs₀ → (∀ hl → LocState.heapMem (floc fsB) hl ≡ LocState.heapMem (floc fs₀) hl)
               → flat-exec-instr callI image fsB ≡ do-call-at (just (Callee.j Ce)) fsB)
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs₀ fs′) λ ch
              → CJ.Run (Callee.P Ce) (called Ce frm bl e c rs mX st) fs′ × Frames (FunP.B (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                × 1 ≤ chain-ctrls ch
  call-tail i as rs c frm bl e m st fs {ws} Rn Fr dI cp ua g fq la pl xc rk Ce mX fs₀ callI R₀ h₀ hnsX alE fretE stE rdE b qb at₁ fall₁ exe =
    Flat.e-M FA + proj₁ EC , fsP , chain , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ EC)))) , frames′ , ctl
    where
      sp = susp frm bl e c rs
      al = falloc fs
      al₀ = falloc fs₀
      R₀′ = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c)
      tP = passT b as
      sl₀ : AllocState.frame-slots al₀ ≡ FR
      sl₀ = trans (cong AllocState.frame-slots alE) (Run.slots Rn)
      lw : length as ≡ length ws
      lw = gets-len e as g
      rd₀ : Rd fs₀ as ws
      rd₀ = rd-same as ws rdE (gets-rd e as {ws} {fs} {proj₁ (walk (i ⨾ c))} g (λ n mn → mem-unionˡ n (useI i) _ (ua n mn)) (Run.names Rn))
      -- ★ the arguments out, the area's address into `Input1`
      PS = pass b as ws mX fs₀ qb R₀ h₀ sl₀ la rd₀ (At-++ˡ image (fpc fs₀) tP _ at₁)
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
      eqA : b ≡ inRegsN (length (VFun.params (Callee.F Ce)))
      eqA = trans (sym qb) (cong inRegsN (trans lw (sym (Callee.arity Ce))))
      HB : ArgsAt (inRegsN (length (VFun.params (Callee.F Ce)))) fsB ws
      HB = subst (λ c′ → ArgsAt c′ fsB ws) eqA (Passed.args PS)
      sl-al : AllocState.frame-slots alB ≡ FR
      sl-al = trans (cong AllocState.frame-slots eBal) sl₀
      wl : length ws ≤ AllocState.frame-slots alB
      wl = subst (length ws ≤_) (sym sl-al)
             (Data.Nat.Properties.≤-trans (subst (_≤ B) lw la)
               (Data.Nat.Properties.<⇒≤ (Data.Nat.Properties.<ᵇ⇒< B FR (subst Data.Bool.T (sym (bufit B (Data.Nat.Properties.n<1+n B))) tt))))
      -- ★ the call, the callee's entry
      EC = enter-core Ce mX fsB callI (sp ∷ st) hB fetch-cf exec-cf RB (Passed.ip PS) (Passed.io PS) HB wl (gets-ns e as g (Run.ns Rn)) hnsX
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
      nmS : ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → ∀ w → e n ≡ just w
          → LocState.stackMem (floc fsP) fB (suc (B + col n)) ≡ just w
      nmS n mn w en =
        trans (EnterKeep.other K fB (suc (B + col n)) (neB fB (inj₁ refl)))
              (trans (sym (cong (λ b′ → if b′ then (if reg-ok (LocState.regs (floc fsB)) (Gp (col n)) then just (readReg (LocState.regs (floc fsB)) (Gp (col n))) else nothing)
                                         else readLoc (floc fsB) (AtStack fB (suc (B + col n)))) (xc n mn)))
                     (trans (Passed.cols PS (col n) (xc n mn)) (trans (rdE (col n)) (Run.names Rn n (live n mn) w en))))
      saved : SavedAt Pc sp fB (AllocState.frame-slots alB) (suc (fpc fsB)) fsP
      saved = record
        { fr-eq = fq ; sl-eq = sl-al ; nx = Run.nx Rn ; lab = Run.lab Rn
        ; fall = λ lt → subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                              (trans (cong (fpc fs₀ +_) (Data.List.Properties.length-++ tP))
                                (trans (sym (Data.Nat.Properties.+-assoc (fpc fs₀) (length tP) (suc (length (callBack rs ++ R₀′)))))
                                  (trans (Data.Nat.Properties.+-suc (fpc fs₀ + length tP) (length (callBack rs ++ R₀′)))
                                    (cong (λ p → suc p + length (callBack rs ++ R₀′)) (sym pB)))))
                              (fall₁ lt)
        ; at = subst (λ p → At image (suc p) (callBack rs ++ R₀′)) (sym pB)
                     (At-∷ image (fpc fs₀ + length tP) callI _ (At-++ʳ image (fpc fs₀) tP _ at₁))
        ; cross = xc ; names = nmS
        ; apartC = proj₂ (proj₂ DS) ; rsep = proj₁ DS ; rdist = proj₁ (proj₂ DS)
        ; D = Run.D Rn ; defd = subst (λ d → CD.codeD Pc (unionN d (Run.D Rn)) c ≡ true) dI (∧-r _ (Run.defd Rn))
        ; dfn = Run.dfn Rn ; ns = Run.ns Rn
        ; sblk = proj₁ pl ; spos = proj₁ (proj₂ pl) ; rbuf = proj₂ (proj₂ pl) }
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
      rest : Chain fB B st (AllocState.saved-frames alB) (fret fsB) fsP
      rest = subst (λ q′ → Chain (cur q′) B st (AllocState.saved-frames q′) (fret fsB) fsP) (sym (trans eBal alE))
               (subst (λ rr → Chain (cur al) B st (AllocState.saved-frames al) rr fsP) (sym (trans (Passed.rets PS) fretE))
                 (chain-keep eb ea Fr))
      frames′ : Frames (FunP.B (Callee.P Ce)) (sp ∷ st) fsP
      frames′ = frames-in Ce K saved rk rest
      chain = FlatSteps-++ (Flat.e-chain FA) chP
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (Flat.e-chain FA) chP))
              (Data.Nat.Properties.≤-trans (proj₁ (proj₂ (proj₂ (proj₂ EC)))) (Data.Nat.Properties.m≤n+m _ (chain-ctrls (Flat.e-chain FA))))

  ----------------------------------------------------------------------
  -- ★★★ `vcall`
  ----------------------------------------------------------------------

  joint-call : ∀ fn as rs c frm bl e m st fs {ws} (Rn : Run (vstate frm bl (vcall fn as rs ⨾ c) e m st) fs) (Fr : Frames B st fs)
             → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
             → (∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
             → RetOK (FunP.fn Pc) st
             → (Ce : Callee (e-fn fn) ws rs)
             → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
               → stepS VP (vstate frm bl (vcall fn as rs ⨾ c) e m st) ≡ called Ce frm bl e c rs m st
                 × CJ.Run (Callee.P Ce) (called Ce frm bl e c rs m st) fs′ × Frames (FunP.B (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                 × 1 ≤ chain-ctrls ch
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
      at₁ : At image (fpc fs) (callPass as ++ (cf ∷ (callBack rs ++ R₀)))
      at₁ = subst (At image (fpc fs)) (Data.List.Properties.++-assoc (callPass as) (cf ∷ callBack rs) R₀) (Run.at Rn)
      T = call-tail (vcall fn as rs) as rs c frm bl e m st fs Rn Fr refl refl (λ n mn → mn) g fq la pl xc rk Ce m fs cf
                    (Run.rel Rn) (Run.runs Rn) (Run.hns Rn) refl refl (λ _ _ → refl) (λ _ → refl) (inRegsN (length as)) refl at₁
                    (λ lt → subst (λ t → fetch image (fpc fs + length t) ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                                  (Data.List.Properties.++-assoc (callPass as) (cf ∷ callBack rs) R₀) (Run.fall Rn lt))
                    (λ fsB _ _ → cong (λ z → do-call-at z fsB) (Callee.entry Ce))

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
                                                               else instr-load (s-word (p-slot (suc (B + col x)))) Input1) fs)) f j
                 ≡ LocState.stackMem s f j
      gt true  = ld (s-reg (Gp (col x))) (λ _ → refl)
      gt false = ld (s-word (p-slot (suc (B + col x)))) (λ s′ → elwv-st Input1 (LocState.stackMem s′ (AllocState.current-frame al) (suc (B + col x))) s′ f j)
      go : ∀ b → LocState.stackMem (floc (if b then fs else flat-step-straight (get Input1 x) fs)) f j ≡ LocState.stackMem s f j
      go true  = refl
      go false = gt (col x <ᵇ k)

  -- a `get` is a load, whichever its form
  getQ : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ r n → Q (get r n)
  getQ {Q} q r n = go (col n <ᵇ k)
    where
      go : ∀ b → Q (if b then instr-load (s-reg (Gp (col n))) r else instr-load (s-word (p-slot (suc (B + col n)))) r)
      go true  = q _ _
      go false = q _ _

  joint-callc : ∀ x w as rs c frm bl e m st fs {ws} {hl ℓ}
                  (Rn : Run (vstate frm bl (vcallc x w as rs ⨾ c) e m st) fs) (Fr : Frames B st fs)
              → e x ≡ just (SV-Ptr (AtDynamic hl)) → 1 ≤ w
              → LocState.heapMem (floc fs) (offsetHL hl w) ≡ just (SV-Code ℓ)
              → in-block? (AllocState.block-size (falloc fs)) (AtDynamic (offsetHL hl (w ∸ 1))) ≡ true
              → gets e as ≡ just ws → frm ≡ FR → length as ≤ B → CallPl bl c rs
              → (∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false)
              → RetOK (FunP.fn Pc) st
              → (Ce : Callee (e-thunk ℓ) ws rs)
              → let p = SV-Ptr (AtDynamic hl)
                    m₁ = mem (record (Mem.loc m) { regs = writeReg (writeReg (LocState.regs (Mem.loc m)) Input1 p) Output (SV-Code ℓ) }) (Mem.alloc m) in
                Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
                → stepS VP (vstate frm bl (vcallc x w as rs ⨾ c) e m st) ≡ called Ce frm bl e c rs m₁ st
                  × CJ.Run (Callee.P Ce) (called Ce frm bl e c rs m₁ st) fs′ × Frames (FunP.B (Callee.P Ce)) (susp frm bl e c rs ∷ st) fs′
                  × 1 ≤ chain-ctrls ch
  joint-callc x w as rs c frm bl e m st fs {ws} {hl} {ℓ} Rn Fr ex w1 cw ib g fq la pl xc rk Ce =
    Flat.e-M F₀ + (1 + proj₁ T) , proj₁ (proj₂ T) , chain , v-eq , proj₁ (proj₂ (proj₂ (proj₂ T))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ T))))
    , ctl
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
      at₀ : At image (fpc fs) (t₀ ++ (sv ∷ ((callPass as ++ (cc ∷ callBack rs)) ++ R₀)))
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
      Y₀ = (callPass as ++ (cc ∷ callBack rs)) ++ R₀
      fall₄ : Run.nx Rn < nb → fetch image (fpc fs₄ + length (callPass as ++ (cc ∷ (callBack rs ++ R₀))))
                               ≡ just (instr-ctrl (c-label (lab (Run.nx Rn))))
      fall₄ lt = subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (lab (Run.nx Rn)))))
                       (trans (sym (Data.Nat.Properties.+-assoc (fpc fs) 4 (length Y₀)))
                         (trans (cong (_+ length Y₀) (Data.Nat.Properties.+-suc (fpc fs) 3))
                           (trans (cong (λ q′ → suc q′ + length Y₀) (sym pc₃))
                             (cong (λ t → suc (fpc fs₃) + length t) (Data.List.Properties.++-assoc (callPass as) (cc ∷ callBack rs) R₀)))))
                       (Run.fall Rn lt)
      at₄ : At image (fpc fs₄) (callPass as ++ (cc ∷ (callBack rs ++ R₀)))
      at₄ = subst (λ q′ → At image (suc q′) (callPass as ++ (cc ∷ (callBack rs ++ R₀)))) (sym pc₃)
              (subst (At image (suc (fpc fs + 3))) (Data.List.Properties.++-assoc (callPass as) (cc ∷ callBack rs) R₀)
                (At-∷ image (fpc fs + 3) sv _ (At-++ʳ image (fpc fs) t₀ _ at₀)))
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
      T = call-tail (vcallc x w as rs) as rs c frm bl e m st fs Rn Fr refl refl (λ n mn → ∨-l (n Data.Nat.≡ᵇ x) mn) g fq la pl xc rk Ce
                    m₁ fs₄ cc R₄ h₁ (Run.hns Rn) aM (runS-fret (gI ∷ []) fs) (λ f₁ j₁ → get-stack x fs f₁ j₁)
                    (λ c′ → Mid.others M₁ c′) (inRegsN (length as)) refl at₄ fall₄ exe
      chain = FlatSteps-++ (subst (λ z → FlatSteps image (Flat.e-M F₀) fs z) eqT (Flat.e-chain F₀))
                           (FlatSteps-++ ch₄ (proj₁ (proj₂ (proj₂ T))))
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (subst (λ z → FlatSteps image (Flat.e-M F₀) fs z) eqT (Flat.e-chain F₀)) (FlatSteps-++ ch₄ (proj₁ (proj₂ (proj₂ T))))))
              (Data.Nat.Properties.≤-trans
                (subst (1 ≤_) (sym (chain-ctrls-++ ch₄ (proj₁ (proj₂ (proj₂ T))))) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ T))))))
                (Data.Nat.Properties.m≤n+m _ _))
