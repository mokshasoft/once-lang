-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.EventEngine
--
-- THE EVENT ENGINE, stated once for every arch (plan 0.65 G2 item 4, slice 3).
--
-- `ConcFlatSim` is the largest single file in the cluster and the one every
-- new target would otherwise have to write again: the fuel induction relating
-- the concrete `run-events` trace to the abstract `flat-events`, the
-- per-instruction dispatch, and the invariant threaded through both. Slice 2
-- built the interface it needs from an arch (`BlockSteps`); this module is
-- what consumes that interface.
--
-- WHAT MAKES IT GENERIC, and it is not that the machine went away. The engine
-- touches the machine in exactly four ways, and each is a parameter here:
--
--   the EMITTER          `compile-abstract` and the label scans, through
--                        `FlatComposition`'s law surface — 39 lowering clauses
--                        at the arch, none of them here.
--   the TRACE LOOP       `RunTraceCore.RunTrace`, which was ALREADY generic;
--                        each arch's `RunTrace` module is a ~40-line
--                        instantiation of it, so the event layer is a
--                        parameter surface rather than a subsystem.
--   the STEP             `mexecInstr`/`exec`, plus the ONE ISA enumeration the
--                        trace backbone needs (`nonhalt-noncall`).
--   the BLOCK STEPS      `BlockSteps`, slice 2's record.
--
-- Everything else — `FlatInv`, the run context, the well-formedness layer — is
-- about the ABSTRACT machine and was never arch-specific to begin with.
------------------------------------------------------------------------

open import Once.CCC.Codegen.RoomChecks using (r0)
open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _≤_; _<_; NonZero; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; not)
import Data.Bool.Base
import Data.Maybe.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List; []; _∷_; _++_; drop; length)
open import Data.List.Properties using (++-assoc)
open import Once.IR.Semantics.Out using (stop; _▹_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Once.SigOp.Info using (SigOpInfo; effect; Pure; Internal; External; module SigOpInfo)
open SigOpInfo using (sem)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.SymbolFresh using (host-leave-symbol; host-exhausted-symbol; leave≢osp; exhausted≢osp)
open import Once.CCC.Machine.FlatLeft using (LeftFree; module LeftPres)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Event using (SigOpEvent)
import Once.Adequacy.ArchCorrectness.FlatCore.EngineInterface as EI

open import Once.Spec.Float.Decimal using (Decimal)
open import Data.Integer.Base using (ℤ)

module Once.Adequacy.ArchCorrectness.FlatCore.EventEngine
  -- Plan 0.63 (D089): the DEFINITION'S identity, which keys its labels.
  (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  ⦃ slot-size-nz : NonZero slot-size ⦄
  (word-eq : frame-word FS ≡ slot-size)
  (Reg : Set)
  (roles : RegRoles Reg)
  (modulus : ℕ)
  -- …and the three records of `EngineInterface`: what a TARGET owes.
  --
  -- BUNDLED, NOT LOOSE, and the reason is memory rather than taste. The
  -- dispatch is ~19 mutually recursive members and each carries this whole
  -- telescope; at 64 loose parameters it needs more than 5.5 GiB and the OOM
  -- cap kills it (measured 2026-08-15 — and again after splitting the dispatch
  -- into its own file, which changes nothing). The bodies below are unaffected:
  -- the records are `open`ed straight away, so every name reads as before.
  (E : EI.Emitter FS Reg)
  (M : EI.Machine FS Reg E)
  (T : EI.TraceLoop FS Reg E M)
  where

open EI.Emitter   {FS} {Reg} E
open EI.Machine   {FS} {Reg} {E} M
open EI.TraceLoop {FS} {Reg} {E} {M} T
open EI FS Reg using (Moves; moves-none; moves-one)

open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Once.Type using (fits-int; fits-float)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Properties using (just-injective)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong)

------------------------------------------------------------------------
-- THE THREE LAYERS THIS SITS ON, instantiated here rather than passed in.
-- Module application is by alias, so every one of these IS the arch's own
-- instance whenever the arch applies this engine to the same arguments.
------------------------------------------------------------------------
import Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition
module FlatComposition = Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition FS Instr
       compile-abstract compile-trace ct-nil ct-cons
       mfetch mfetch-nil mfetch-zero mfetch-suc
       is-label? mk-label find-label-go find-label-nil skip-law
       label-hit label-miss headView
  using (blk-len; blk-off; drop-compile; fetch-block-2nd; fetch-block-head; fetch-block-nth; fetch-drop
        ; find-thunk-corr; drop-len-++)
open FlatComposition

import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
module CompiledCorrespondence = Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
       o FS slot-size word-eq Reg roles State rreg memory xhalted heap-base link-claim
       xpc (List Instr) compile-trace find-label blk-off blk-len exec modulus
  using (BlockStep; BlockSteps; condM; opndM; CondW; CondF; CompiledCorr; fetch-just-drop; fetch-nothing-drop; slot-heap-disj; store-guard; module BlockSteps; module CompiledCorr; module InSpace)
open CompiledCorrespondence
open CompiledCorrespondence.CompiledCorr using (pc-off; dataCorr)

-- D377: the machine runs the LOWERED image (`room-checks` of the program
-- image), so the run context the engine carries is `RunLow` — a lift of the
-- image's own run (`RunContext.RunAt`, which `RunWF` speaks of). Exported under
-- the engine's name for it, `RunAt`: "the run of the program the machine runs".
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
module RunContext′ = Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq
  hiding (RunAt; module RunAt; mkRunAt; run-sound; run-emitted)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o FS slot-size word-eq
  using (module RunLow; low-step-past; run-ptr-bounds)
  renaming (RunLow to RunAt)
open import Once.Adequacy.ArchCorrectness.FlatCore.ZfArrive o FS slot-size word-eq using (zf-arrive; Reads; inner?; clos-arrive)
open import Once.CCC.Machine.ZeroFlag using (at; ZfKeep; Known; kn-set; kn-keep; zk; zk-st)
open import Once.CCC.Machine.ClosureMoves using (known-at; MoveI; mv-load; mv-store; Saved; sv-save; sv-move)

-- …and the data correspondence itself, which `CompiledCorrespondence` keeps
-- private (an instance re-opened publicly would clash with the `C` every arch
-- already binds). Same application, hence the same types.
import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
module CFC = FC FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
  using (HeapView; Floor; Fresh; mkFloor; mkFresh; extend-view; enc-sv; reg-eq; reg-rd-valid; slots; stack-eq-cur; stack-read; rec-gate-open; RegsReal; regs-off; inmem-0; ptr-inmem-suc; module FlatCorr; module HeapView)
open CFC using (HeapView; slots)

------------------------------------------------------------------------
-- THE TRACE LOOP. `RT.run-events` here IS the arch's `run-events`: both are
-- the same application of `RunTraceCore.RunTrace`.
------------------------------------------------------------------------
open RegRoles roles using (in1-reg; sp-reg; out-reg; clos-reg; clos-on)
import Once.Arith.Backend.RunTraceCore as Core
module RT = Core.RunTrace State (List Instr) Instr Payload
                          xhalted xpc mfetch mexecInstr matchCall ret-call dispatchArith
  using (ArithEnv; EvExtractor; run-events; run-events-arith; run-events-exhausted
        ; run-events-external; run-events-fetch-none; run-events-halted; run-events-leave
        ; run-events-noncall; run-events-ret)

-- unqualified, as `CompiledCorrespondence` imports it: `halted`/`regs`/… are
-- `LocState` fields that `Machine.Flat` itself picks up this way.
-- (`hiding (Instr)`: the abstract machine has an `Instr` of its own, and this
-- module's `Instr` is the CONCRETE one.)
open import Once.CCC.Machine.SMCore hiding (Instr)
import Data.Nat.Base
import Once.Spec.Numerics
import Once.CCC.FrameSemantics
open AllocState using (next-heap-ref)
open LocState using (halted; regs)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; fetch; flat-exec-instr; straight-keeps; module FlatState)
open FlatState using (falloc; fclosure; fpc; floc; fret)
open MemOps {FS} using (readLoc)
open import Once.CCC.Machine.FlatStoreWF FS using (FlatWF; flat-wf-step; cl-step; sv-below; svm-below)
import Once.Memory.HeapAddress as HA
open import Once.CCC.Machine.Locations using (Slot)
open import Once.CCC.Machine.FlatPtrBounds FS using (ClosB; clb-step)

------------------------------------------------------------------------
-- THE FLAT-MACHINE INVARIANT carried through the event-trace induction.
--
-- The arch-neutral store invariant of the abstract machine (plan 0.135
-- retired the second, the counter registers' tag invariant, with the
-- registers), bundled so the ~19 mutually recursive members carry ONE
-- hypothesis, plus the run context that makes the residuals TRUE rather than merely unproved.
--
-- `ev`/`env` are pinned because the SigOp contracts speak about them:
-- quantified over an arbitrary `env`, `arith-sigop-contract` asserts
-- `env sym ≡ just pl`, which `env := λ _ → nothing` refutes.
------------------------------------------------------------------------
record FlatInv (ev : RT.EvExtractor) (env : RT.ArithEnv)
               (prog : AbstractTrace) (fs : FlatState) : Set where
  constructor mkFlatInv
  field
    inv-wf      : FlatWF fs
    -- D097: the CLOSURE REGISTER is below the frontier too. `FlatWF` is indexed
    -- by the `LocState` and `fclosure` is a `FlatState` field, so it needs
    -- saying separately — load-bearing because the closure register's encoding
    -- must survive an allocation extending the heap view.
    inv-closure : sv-below (next-heap-ref (falloc fs)) (fclosure fs)
    -- D818: …and in bounds of its block (`FlatPtrBounds.ClosB`), so a closure call reads no record word
    inv-clb     : ClosB fs
    inv-ev      : ev ≡ ev-arch
    inv-env     : ArithTable prog env
    inv-run     : RunAt prog fs
    -- plan 0.107: the correspondence runs AFTER the start, which the per-arch
    -- start lemma covers on its own; no step returns there. D377: said of the
    -- image's own run the lowered run lifts (its start is pc 0 there, while the
    -- lowered image has the start's check first) — `RunWF.run-step-pc-pos`.
    inv-started : fpc (RunLow.run-at inv-run) ≡ 0 → ⊥
    -- D320: the run has not left — `left` is set only by `c-leave`, after
    -- which the machine is halted and the induction stops.
    inv-left    : LocState.left (floc fs) ≡ false
open FlatInv

-- One flat step preserves it: each component by its own flat-machine theorem
-- (no per-block-step obligation), and the run context by `reach-step`.
flat-inv-step : ∀ {ev env} (i : AbstractInstr) (prog : AbstractTrace) (fs : FlatState)
              → fetch prog (fpc fs) ≡ just i → halted (floc fs) ≡ false → LeftFree i
              → FlatInv ev env prog fs → FlatInv ev env prog (flat-exec-instr i prog fs)
flat-inv-step i prog fs ftq h lf inv = record
  { inv-wf      = flat-wf-step i prog fs (inv-wf inv)
  ; inv-closure = cl-step i prog fs (inv-wf inv) (inv-closure inv)
  ; inv-clb     = clb-step i prog fs (run-ptr-bounds prog fs (inv-run inv)) (inv-closure inv) (inv-clb inv)
  ; inv-ev      = inv-ev inv
  ; inv-env     = inv-env inv
  ; inv-run     = proj₁ nxt
  ; inv-started = proj₂ nxt
  ; inv-left    = trans (LeftPres.flat-exec-instr-left i lf prog fs) (inv-left inv)
  }
  where nxt = low-step-past prog fs i (inv-run inv) ftq h (inv-started inv)

------------------------------------------------------------------------
-- (decision B) THE FLAGS AT A COMPARE WITH 0, and how a step leaves them.
-- Not a fact of the correspondence (`CompiledCorr`, which a block step
-- re-establishes from its pre-state alone): it is the RUN's, that the compare
-- is reached from its writer, over moves (`ZfArrive.zf-arrive`), so the
-- induction carries it.
------------------------------------------------------------------------
-- the flags hold general register `g`'s zero test, `g` one of the target's
Held : State → ℕ → Set
Held s g = (regIn FS (Gp g) ≡ true) × zf-ok s (RegRoles.areg roles (Gp g))

-- a running state at an instruction that reads the flags: they hold the zero test of the register the image's walk
-- knows there (`ZeroFlag.at`)
FlagsAt : AbstractTrace → FlatState → State → Set
FlagsAt prog fs s = halted (floc fs) ≡ false → ∀ i g → fetch prog (fpc fs) ≡ just i → Reads i g
                  → at nothing prog (fpc fs) ≡ just g → Held s g

-- what a step owes the flags past it: nothing, unless it is a register SigOp (a writer, `ZfWriter`), or a move between
-- registers or a store, which keeps what is known at it
ZfPost : AbstractTrace → FlatState → AbstractInstr → State → Set
ZfPost prog fs (instr-reg-op (r-sigop si as d)) s′ = ∀ g → ZfWriter (instr-reg-op (r-sigop si as d)) (Gp g) → Held s′ g
ZfPost prog fs (instr-load (s-reg a) d)         s′ =
  ∀ g → ZfKeep (instr-load (s-reg a) d) g → at nothing prog (fpc fs) ≡ just g → Held s′ g
ZfPost prog fs (instr-store r p)                s′ =
  ∀ g → ZfKeep (instr-store r p) g → at nothing prog (fpc fs) ≡ just g → Held s′ g
{-# CATCHALL #-}
ZfPost prog fs _                                s′ = ⊤

zf-post : ∀ prog fs i s′ → ZfPost prog fs i s′ → ∀ g → Known (at nothing prog (fpc fs)) i g → Held s′ g
zf-post prog fs .(instr-reg-op (r-sigop si as (Gp g))) s′ zp g (kn-set (zw si as .g e))    = zp g (zw si as g e)
zf-post prog fs .(instr-load (s-reg a) d)              s′ zp g (kn-keep k (zk a d .g e)) = zp g (zk a d g e) k
zf-post prog fs .(instr-store r p)                     s′ zp g (kn-keep k (zk-st r p .g)) = zp g (zk-st r p g) k

-- …so past any step, by the arrival
flags-post : ∀ prog fs i s′ → RunAt prog fs → fetch prog (fpc fs) ≡ just i → ZfPost prog fs i s′
           → FlagsAt prog (flat-exec-instr i prog fs) s′
flags-post prog fs i s′ run ftq zp hp j g fj rd k = zf-post prog fs i s′ zp g (zf-arrive prog fs i run ftq hp j g fj rd k)

------------------------------------------------------------------------
-- (D924) THE SAVED CLOSURE, where the target keeps it in a scratch register from its save to the call only (`Scratch`:
-- `clos-on` false). The run's fact as the flags' is: the call is reached from the save over loads and stores
-- (`ZfArrive.clos-arrive`), which write no such register. Where `clos-on`, the correspondence says it at every step
-- (`FlatCorr.clos-eq`), and nothing is claimed here.
------------------------------------------------------------------------
Scratch : Set
Scratch = Data.Bool.Base.T (not clos-on)

ClosIs : HeapView → FlatState → State → Set
ClosIs hv fs s = rreg s clos-reg ≡ CFC.enc-sv hv (fclosure fs)

ClosAt : HeapView → AbstractTrace → FlatState → State → Set
ClosAt hv prog fs s = Scratch → halted (floc fs) ≡ false → ∀ i → fetch prog (fpc fs) ≡ just i → inner? i ≡ true
                    → known-at false prog (fpc fs) ≡ true → ClosIs hv fs s

-- what a step owes past it: nothing, unless it is the save, or a load or store the closure was known at
ClosPost : HeapView → AbstractTrace → FlatState → AbstractInstr → State → Set
ClosPost hv prog fs instr-save-closure-reg s′ = Scratch → ClosIs hv (flat-exec-instr instr-save-closure-reg prog fs) s′
ClosPost hv prog fs (instr-load a d)       s′ =
  Scratch → known-at false prog (fpc fs) ≡ true → ClosIs hv (flat-exec-instr (instr-load a d) prog fs) s′
ClosPost hv prog fs (instr-store r p)      s′ =
  Scratch → known-at false prog (fpc fs) ≡ true → ClosIs hv (flat-exec-instr (instr-store r p) prog fs) s′
{-# CATCHALL #-}
ClosPost hv prog fs _                      s′ = ⊤

clos-saved : ∀ {hv} prog fs i s′ → ClosPost hv prog fs i s′ → Scratch → Saved (known-at false prog (fpc fs)) i
           → ClosIs hv (flat-exec-instr i prog fs) s′
clos-saved prog fs .instr-save-closure-reg s′ cp sc sv-save                  = cp sc
clos-saved prog fs .(instr-load a d)       s′ cp sc (sv-move (mv-load a d) k)  = cp sc k
clos-saved prog fs .(instr-store r p)      s′ cp sc (sv-move (mv-store r p) k) = cp sc k

clos-post : ∀ {hv} prog fs i s′ → RunAt prog fs → fetch prog (fpc fs) ≡ just i → ClosPost hv prog fs i s′
          → ClosAt hv prog (flat-exec-instr i prog fs) s′
clos-post {hv} prog fs i s′ run ftq cp sc hp j fj t k = clos-saved {hv} prog fs i s′ cp sc (clos-arrive prog fs i run ftq hp j fj t k)

-- ★ the run's register facts, as the induction carries them
RegsAt : HeapView → AbstractTrace → FlatState → State → Set
RegsAt hv prog fs s = FlagsAt prog fs s × ClosAt hv prog fs s

regs-post : ∀ {hv} prog fs i s′ → RunAt prog fs → fetch prog (fpc fs) ≡ just i → ZfPost prog fs i s′ → ClosPost hv prog fs i s′
          → RegsAt hv prog (flat-exec-instr i prog fs) s′
regs-post {hv} prog fs i s′ run ftq zp cp = flags-post prog fs i s′ run ftq zp , clos-post {hv} prog fs i s′ run ftq cp

-- what a block step of a move or of the save reads that off: where the machine was before it (`clos-step`)
ClosPre : HeapView → AbstractTrace → FlatState → AbstractInstr → State → Set
ClosPre hv prog fs instr-save-closure-reg s = CompiledCorr hv prog fs s × (regRd (floc fs) Input1 ≡ true)
ClosPre hv prog fs (instr-load a d)       s = CompiledCorr hv prog fs s × ClosAt hv prog fs s
ClosPre hv prog fs (instr-store r p)      s = CompiledCorr hv prog fs s × ClosAt hv prog fs s
{-# CATCHALL #-}
ClosPre hv prog fs _                      s = ⊤

-- (…from the target's own two facts, `Supply.move-keeps` and `save-sets`)
MoveKeeps : Set
MoveKeeps = Scratch → ∀ prog fs s s′ i → MoveI i → fetch prog (fpc fs) ≡ just i → xpc s ≡ blk-off prog (fpc fs) → xhalted s ≡ false
          → exec (blk-len i) (compile-trace prog) s ≡ just s′ → rreg s′ clos-reg ≡ rreg s clos-reg

SaveSets : Set
SaveSets = Scratch → ∀ prog fs s s′ → fetch prog (fpc fs) ≡ just instr-save-closure-reg → xpc s ≡ blk-off prog (fpc fs) → xhalted s ≡ false
         → exec (blk-len instr-save-closure-reg) (compile-trace prog) s ≡ just s′ → rreg s′ clos-reg ≡ rreg s in1-reg

-- a move leaves the flat closure alone
move-closure : ∀ prog fs i → MoveI i → fclosure (flat-exec-instr i prog fs) ≡ fclosure fs
move-closure prog fs .(instr-load a d)  (mv-load a d)  = straight-keeps (λ t → fclosure t ≡ fclosure fs) (instr-load a d) fs refl refl
move-closure prog fs .(instr-store r p) (mv-store r p) = straight-keeps (λ t → fclosure t ≡ fclosure fs) (instr-store r p) fs refl refl

module ClosStep (mk : MoveKeeps) (ss : SaveSets) where
  moved : ∀ {hv} prog fs s i s′ → MoveI i → inner? i ≡ true → halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just i
        → exec (blk-len i) (compile-trace prog) s ≡ just s′ → CompiledCorr hv prog fs s → ClosAt hv prog fs s
        → Scratch → known-at false prog (fpc fs) ≡ true → ClosIs hv (flat-exec-instr i prog fs) s′
  moved {hv} prog fs s i s′ m t h ftq ex cc ca sc k =
    trans (mk sc prog fs s s′ i m ftq (pc-off cc) (trans (CFC.FlatCorr.halt-eq (dataCorr cc)) h) ex)
      (trans (ca sc h i ftq t k) (cong (CFC.enc-sv hv) (sym (move-closure prog fs i m))))

  clos-step : ∀ {hv} prog fs s i s′ → halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just i
            → exec (blk-len i) (compile-trace prog) s ≡ just s′ → ClosPre hv prog fs i s → ClosPost hv prog fs i s′
  clos-step prog fs s (instr-load a d)  s′ h ftq ex (cc , ca) = moved prog fs s (instr-load a d) s′ (mv-load a d) refl h ftq ex cc ca
  clos-step prog fs s (instr-store r p) s′ h ftq ex (cc , ca) = moved prog fs s (instr-store r p) s′ (mv-store r p) refl h ftq ex cc ca
  clos-step {hv} prog fs s instr-save-closure-reg s′ h ftq ex (cc , ok) sc =
    trans (ss sc prog fs s s′ ftq (pc-off cc) (trans (CFC.FlatCorr.halt-eq (dataCorr cc)) h) ex)
      (trans (CFC.FlatCorr.in1-eq (dataCorr cc) ok)
             (cong (λ b → CFC.enc-sv hv (fclosure (FlatMachine.save-closure-at {FS} b fs))) (sym ok)))
  clos-step prog fs s instr-call-closure       s′ h ftq ex cp = tt
  clos-step prog fs s (instr-ctrl _)           s′ h ftq ex cp = tt
  clos-step prog fs s (instr-sigop _)          s′ h ftq ex cp = tt
  clos-step prog fs s (instr-room _)           s′ h ftq ex cp = tt
  clos-step prog fs s (instr-reg-op _)         s′ h ftq ex cp = tt
  clos-step prog fs s (instr-list _)           s′ h ftq ex cp = tt
  clos-step prog fs s (instr-alloc-heap _ _)   s′ h ftq ex cp = tt
  clos-step prog fs s (instr-free-heap _)      s′ h ftq ex cp = tt
  clos-step prog fs s (instr-free-chain _ _ _) s′ h ftq ex cp = tt

------------------------------------------------------------------------
-- WITNESS-FREE BLOCK CHAINING: if `exec L` reaches a NON-halted `s'`, then
-- every one of the L steps was non-halting (else `exec` would have stopped at
-- a halted state ≠ s'), hence non-call — so `run-events` mirrors it, emitting
-- [] and landing on `s'`. The concrete-side backbone of the whole dispatch,
-- derived purely from `exec L ≡ just s'` + `halted s' ≡ false`.
--
-- Key mechanism: in each branch the `with … in` abstraction has ALREADY
-- reduced `exec (suc L)` inside `eq`'s type, so we USE that rather than fight
-- it. Every early stop leaves `eq : just <a halted state> ≡ just s'`, whose
-- `halted = true` clashes with `hs'` (`maybe′ halted`-cong avoids
-- `just-injective`'s eta-expansion of `s'`).
------------------------------------------------------------------------
private
  t≢f : true ≡ false → ⊥
  t≢f ()
  n≢j : ∀ {A : Set} {x : A} → nothing ≡ just x → ⊥
  n≢j ()

block-run-exec : ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv) (h : List SigOpEvent)
                   L rest cprog s {s'} → exec L cprog s ≡ just s' → xhalted s' ≡ false
               → RT.run-events ev env h (L + rest) cprog s
                   ≡ RT.run-events ev env h rest cprog s'
block-run-exec ev env h zero rest cprog s eq hs' =
  cong (RT.run-events ev env h rest cprog)
       (just-injective (trans (sym (exec-zero cprog s)) eq))
block-run-exec ev env h (suc L) rest cprog s {s'} eq hs' = go-h (xhalted s) refl
  where
    go-h : ∀ (b : Bool) → xhalted s ≡ b
         → RT.run-events ev env h (suc L + rest) cprog s
             ≡ RT.run-events ev env h rest cprog s'
    -- HALTED ALREADY: `exec` returns `s` itself, so `s ≡ s'` and `s'` is halted
    -- too — which `hs'` denies.
    go-h true  hs = ⊥-elim (t≢f (trans (sym hs)
                      (trans (cong xhalted (just-injective
                               (trans (sym (exec-halted L cprog s hs)) eq))) hs')))
    go-h false hs = go-f (mfetch cprog (xpc s)) refl
      where
        go-f : ∀ (mi : Maybe Instr) → mfetch cprog (xpc s) ≡ mi
             → RT.run-events ev env h (suc L + rest) cprog s
                 ≡ RT.run-events ev env h rest cprog s'
        -- PAST THE END: `exec` halts, `s'` is halted, same clash.
        go-f nothing  ftn = ⊥-elim (t≢f (trans (sym (exec-end L cprog s hs ftn eq)) hs'))
        go-f (just j) ftq = go-e (mexecInstr cprog s j) refl
          where
            go-e : ∀ (ms : Maybe State) → mexecInstr cprog s j ≡ ms
                 → RT.run-events ev env h (suc L + rest) cprog s
                     ≡ RT.run-events ev env h rest cprog s'
            -- STUCK: `exec` returns nothing, but it reached `just s'`.
            go-e nothing   exn =
              ⊥-elim (n≢j (trans (sym (exec-stuck L cprog s j hs ftq exn)) eq))
            go-e (just s₁) exq = go-h1 (xhalted s₁) refl
              where
                go-h1 : ∀ (b : Bool) → xhalted s₁ ≡ b
                      → RT.run-events ev env h (suc L + rest) cprog s
                          ≡ RT.run-events ev env h rest cprog s'
                -- the step HALTS: `exec` stops at `s₁ ≡ s'`, halted — clash again.
                go-h1 true  h1 = ⊥-elim (t≢f (trans (sym h1)
                                   (trans (cong xhalted (just-injective
                                     (trans (sym (exec-step-halt L cprog s j s₁ hs ftq exq h1)) eq)))
                                     hs')))
                -- THE ONE REAL STEP: still running, hence not a `call-sym`, so
                -- `run-events` mirrors it with no event and we recurse.
                go-h1 false h1 =
                  trans (RT.run-events-noncall ev env h (L + rest) cprog s j hs ftq
                           (nonhalt-noncall cprog s j exq h1) exq)
                        (block-run-exec ev env h L rest cprog s₁
                           (trans (sym (exec-step-run L cprog s j s₁ hs ftq exq h1)) eq) hs')

------------------------------------------------------------------------
-- THE PROGRAM-END BOUNDARY, and the two SIGOP REDUCTIONS.
------------------------------------------------------------------------
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatEventTrace {FS} using (flat-events; event-of; flat-ctrls; ctrl-of; ctrl-≤1)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-identityʳ; ≤-refl; +-suc)
open import Once.CCC.Codegen.StackDepth using (sigop-need)
open import Data.Nat.Base using (s≤s; z≤n)

-- PROGRAM END: the abstract fetch runs out, so the concrete pc — which `pc-off`
-- pins to `blk-off prog (fpc fs)` — sits past the compiled program, where the
-- fetch is `nothing` and `run-events` emits [].
events-running-end : ∀ {hv : HeapView} (n : ℕ) (ev : RT.EvExtractor) (env : RT.ArithEnv) (lg : List SigOpEvent)
                       prog fs s → CompiledCorr hv prog fs s → FlatInv ev env prog fs
                   → halted (floc fs) ≡ false
                   → fetch prog (fpc fs) ≡ nothing
                   → Σ ℕ (λ M → RT.run-events ev env lg M (compile-trace prog) s ≡ stop)
events-running-end {hv} n ev env lg prog fs s cc wf h ftq =
  1 , RT.run-events-fetch-none ev env lg 0 (compile-trace prog) s cfetch-nothing
  where cfetch-nothing : mfetch (compile-trace prog) (xpc s) ≡ nothing
        cfetch-nothing =
          trans (cong (mfetch (compile-trace prog)) (pc-off cc))
          (trans (fetch-drop (compile-trace prog) (blk-off prog (fpc fs)))
          (trans (cong (λ z → mfetch z 0) (drop-compile prog (fpc fs)))
          (trans (cong (λ z → mfetch (compile-trace z) 0)
                       (fetch-nothing-drop prog (fpc fs) ftq))
                 (trans (cong (λ z → mfetch z 0) ct-nil) (mfetch-nil 0)))))

-- PC-ALIGNMENT AT A SIGOP: the concrete pc fetches the compiled head of
-- `instr-sigop si`, which is exactly its one call-by-symbol.
sigop-concrete-fetch : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B)
                     → Internal (sem si)
                     → CompiledCorr hv prog fs s
                     → fetch prog (fpc fs) ≡ just (instr-sigop si)
                     → mfetch (compile-trace prog) (xpc s)
                         ≡ just (sigop-call (once-symbol-path (SigOpInfo.name si)))
sigop-concrete-fetch prog fs s si int cc ftq =
  trans (cong (mfetch (compile-trace prog)) (pc-off cc))
  (trans (fetch-drop (compile-trace prog) (blk-off prog (fpc fs)))
  (trans (cong (λ z → mfetch z 0) (drop-compile prog (fpc fs)))
  (trans (cong (λ z → mfetch (compile-trace z) 0)
               (fetch-just-drop prog (fpc fs) (instr-sigop si) ftq))
  (trans (cong (λ z → mfetch z 0) (ct-cons (instr-sigop si) (drop (suc (fpc fs)) prog)))
  (trans (cong (λ z → mfetch (z ++ compile-trace (drop (suc (fpc fs)) prog)) 0)
               (sigop-lowering si int))
         (mfetch-zero (sigop-call (once-symbol-path (SigOpInfo.name si)))
                      (compile-trace (drop (suc (fpc fs)) prog))))))))

-- D320: …and at the program's LEAVE, its one call of the Host's symbol.
leave-concrete-fetch : ∀ {hv : HeapView} prog fs s
                     → CompiledCorr hv prog fs s
                     → fetch prog (fpc fs) ≡ just (instr-ctrl c-leave)
                     → mfetch (compile-trace prog) (xpc s) ≡ just (sigop-call host-leave-symbol)
leave-concrete-fetch prog fs s cc ftq =
  trans (cong (mfetch (compile-trace prog)) (pc-off cc))
  (trans (fetch-drop (compile-trace prog) (blk-off prog (fpc fs)))
  (trans (cong (λ z → mfetch z 0) (drop-compile prog (fpc fs)))
  (trans (cong (λ z → mfetch (compile-trace z) 0)
               (fetch-just-drop prog (fpc fs) (instr-ctrl c-leave) ftq))
  (trans (cong (λ z → mfetch z 0) (ct-cons (instr-ctrl c-leave) (drop (suc (fpc fs)) prog)))
  (trans (cong (λ z → mfetch (z ++ compile-trace (drop (suc (fpc fs)) prog)) 0) leave-lowering)
         (mfetch-zero (sigop-call host-leave-symbol)
                      (compile-trace (drop (suc (fpc fs)) prog))))))))

-- ARITH (Pure) SigOp: the emitted call is fetched, matched, and dispatched to
-- the arith block with NO event — mirroring `flat-events`' [] for a Pure SigOp.
sigop-run-arith : ∀ {hv : HeapView} ev env lg n prog fs s {A B} (si : SigOpInfo A B) (pl : Payload)
                → Internal (sem si)
                → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
                → fetch prog (fpc fs) ≡ just (instr-sigop si)
                → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl
                → RT.run-events ev env lg (suc n) (compile-trace prog) s
                    ≡ RT.run-events ev env lg n (compile-trace prog) (dispatchArith pl s)
sigop-run-arith ev env lg n prog fs s si pl int cc h ftq env-eq =
  RT.run-events-arith ev env lg n (compile-trace prog) s
    (sigop-call (once-symbol-path (SigOpInfo.name si)))
    (once-symbol-path (SigOpInfo.name si)) pl
    (trans (CFC.FlatCorr.halt-eq (dataCorr cc)) h)
    (sigop-concrete-fetch prog fs s si int cc ftq)
    (sigop-matchCall s (once-symbol-path (SigOpInfo.name si)))
    (λ q → leave≢osp (SigOpInfo.name si) (sym q))
    (λ q → exhausted≢osp (SigOpInfo.name si) (sym q))
    env-eq

------------------------------------------------------------------------
-- plan 0.111 S2.1 (D769): THE MOVES BEFORE AN EXTERNAL CALL (`ext-setup`) run
-- as ordinary steps and emit nothing; the call is then at `ext-pre si s`.
------------------------------------------------------------------------
moves-pc : ∀ {P xs s s′} → Moves matchCall (mexecInstr P) xhalted xpc xs s s′
         → xpc s′ ≡ xpc s + length xs
moves-pc {s = s} moves-none = sym (+-identityʳ (xpc s))
moves-pc {xs = x ∷ xs} {s = s} (moves-one _ _ _ pc₁ mv) =
  trans (moves-pc mv) (trans (cong (_+ length xs) pc₁) (sym (+-suc (xpc s) (length xs))))

moves-halted : ∀ {P xs s s′} → Moves matchCall (mexecInstr P) xhalted xpc xs s s′
             → xhalted s ≡ false → xhalted s′ ≡ false
moves-halted moves-none h = h
moves-halted (moves-one _ _ h₁ _ mv) _ = moves-halted mv h₁

moves-run : ∀ ev env lg n (P xs Q : List Instr) s s′
          → Moves matchCall (mexecInstr P) xhalted xpc xs s s′
          → xhalted s ≡ false
          → (∀ k → mfetch P (xpc s + k) ≡ mfetch (drop k (xs ++ Q)) zero)
          → RT.run-events ev env lg (length xs + n) P s ≡ RT.run-events ev env lg n P s′
moves-run ev env lg n P [] Q s .s moves-none h f = refl
moves-run ev env lg n P (x ∷ xs) Q s s′ (moves-one {s₁ = s₁} mc ex h₁ pc₁ mv) h f =
  trans (RT.run-events-noncall ev env lg (length xs + n) P s x h
           (trans (cong (mfetch P) (sym (+-identityʳ (xpc s))))
                  (trans (f zero) (mfetch-zero x (xs ++ Q))))
           mc ex)
        (moves-run ev env lg n P xs Q s₁ s′ mv h₁
           (λ k → trans (cong (mfetch P) (trans (cong (_+ k) pc₁) (sym (+-suc (xpc s) k)))) (f (suc k))))

-- the external block's instructions, from the concrete pc on
ext-concrete-fetch : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B)
                   → External (sem si)
                   → CompiledCorr hv prog fs s
                   → fetch prog (fpc fs) ≡ just (instr-sigop si)
                   → ∀ k → mfetch (compile-trace prog) (xpc s + k)
                           ≡ mfetch (drop k (ext-setup si ++ (sigop-call (once-symbol-path (SigOpInfo.name si))
                                                ∷ compile-trace (drop (suc (fpc fs)) prog)))) zero
ext-concrete-fetch prog fs s si ext cc ftq k =
  trans (cong (λ z → mfetch (compile-trace prog) (z + k)) (pc-off cc))
  (trans (fetch-block-nth prog (fpc fs) k (instr-sigop si) ftq)
  (trans (cong (λ z → mfetch (drop k (z ++ compile-trace (drop (suc (fpc fs)) prog))) zero) (sigop-lowering-ext si ext))
         (cong (λ z → mfetch (drop k z) zero)
               (++-assoc (ext-setup si) (sigop-call (once-symbol-path (SigOpInfo.name si)) ∷ [])
                         (compile-trace (drop (suc (fpc fs)) prog))))))

-- EXTERNAL SigOp: the moves, then the same fetch and match, but the env has no
-- block for the symbol, so the loop EMITS `ev lbl s₁` (at the call, past the
-- moves) and continues from where the call returns — the world's answer in
-- place (plan 0.105), the log grown by it.
sigop-run-external : ∀ {hv : HeapView} ev env lg n prog fs s {A B} (si : SigOpInfo A B)
                   → External (sem si)
                   → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
                   → fetch prog (fpc fs) ≡ just (instr-sigop si)
                   → env (once-symbol-path (SigOpInfo.name si)) ≡ nothing
                   → RT.run-events ev env lg (length (ext-setup si) + suc n) (compile-trace prog) s
                       ≡ ev (once-symbol-path (SigOpInfo.name si)) (ext-pre si s)
                         ▹ RT.run-events-ret ev env (lg ++ ev (once-symbol-path (SigOpInfo.name si)) (ext-pre si s)) n
                              (compile-trace prog) (ret-call lg (once-symbol-path (SigOpInfo.name si)) (ext-pre si s))
sigop-run-external ev env lg n prog fs s si ext cc h ftq env-eq =
  trans (moves-run ev env lg (suc n) (compile-trace prog) (ext-setup si) rest s (ext-pre si s) mv hs
           (ext-concrete-fetch prog fs s si ext cc ftq))
  (RT.run-events-external ev env lg n (compile-trace prog) (ext-pre si s)
    (sigop-call (once-symbol-path (SigOpInfo.name si)))
    (once-symbol-path (SigOpInfo.name si))
    (moves-halted mv hs)
    (trans (cong (mfetch (compile-trace prog)) (moves-pc mv))
    (trans (ext-concrete-fetch prog fs s si ext cc ftq (length (ext-setup si)))
    (trans (cong (λ z → mfetch z zero) (drop-len-++ (ext-setup si) rest))
           (mfetch-zero (sigop-call (once-symbol-path (SigOpInfo.name si))) (compile-trace (drop (suc (fpc fs)) prog))))))
    (sigop-matchCall (ext-pre si s) (once-symbol-path (SigOpInfo.name si)))
    (λ q → leave≢osp (SigOpInfo.name si) (sym q))
    (λ q → exhausted≢osp (SigOpInfo.name si) (sym q))
    env-eq)
  where hs = trans (CFC.FlatCorr.halt-eq (dataCorr cc)) h
        rest = sigop-call (once-symbol-path (SigOpInfo.name si)) ∷ compile-trace (drop (suc (fpc fs)) prog)
        mv = ext-moves si (compile-trace prog) s hs

-- A Pure SigOp emits no event (the extractor's Pure branch is []).
event-of-pure : ∀ {A B} (si : SigOpInfo A B) fs → effect si ≡ Pure
              → event-of (instr-sigop si) fs ≡ []
event-of-pure si fs eqe rewrite eqe = refl

------------------------------------------------------------------------
-- THE STUCK ROUTES — the engine's SECOND per-arch supply (slice 3).
--
-- Slice 2's `BlockSteps` covers every branch where the abstract machine
-- STEPS. These are the branches where it does not: a jump to a label that is
-- not there. (An empty heap cell was one too, until plan 0.123 A.4 step 4:
-- reading one faults, and the run never faults — `RunWF.heap-load-written`.) Neither is a `BlockStep` — nothing steps — and
-- neither can be folded into that record: what an arch owes here is a
-- run-events EQUATION, not a `BlockStep`.
--
-- WHY THEY ARE PER-ARCH AT ALL. "Both machines stop" is half generic and half
-- not. The ABSTRACT half — the flat machine halts, so `flat-events` is [] — is
-- the engine's, and `stuck-result` below discharges it once. The CONCRETE half
-- is the claim that the emitted block gets stuck or halts too, and stating it
-- means naming the instruction: `mov rax, [rdi]` faulting on an unmapped
-- address, a `jmp` to a missing label setting `halted`. That is the arch's.
--
-- The engine therefore asks for exactly the concrete half, and no ISA detail
-- crosses the boundary. It also absorbs what would otherwise have been engine
-- parameters: `execInstr-cmp-mi` is used only inside the tag-branch's stuck
-- route, so with this record `nonhalt-noncall` is the ONE ISA enumeration the
-- engine still needs.
------------------------------------------------------------------------

-- what an arch owes: the concrete machine emits nothing from here on.
-- (at any log: a stuck machine makes no call, so what it has called is moot)
StuckAt : RT.EvExtractor → RT.ArithEnv → List Instr → State → Set
StuckAt ev env cprog s = ∀ (lg : List SigOpEvent) → Σ ℕ (λ M → RT.run-events ev env lg M cprog s ≡ stop)

record StuckSteps : Set₁ where
  field
    -- the two control routes whose label is MISSING. Only the TAKEN
    -- ones are here: a not-taken branch never consults the label and is an
    -- ordinary block step (`bs-c-branch-tag-nz`).
    st-c-jmp :
      ∀ {hv : HeapView} ev env prog fs s m → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-jmp m))
      → FlatMachine.find-label {FS} prog m ≡ nothing
      → StuckAt ev env (compile-trace prog) s
    st-c-branch-tag-zero :
      ∀ {hv : HeapView} ev env prog fs s m loc → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero m))
      → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
      → readLoc (floc fs) loc ≡ just (SV-Tag 0)
      → memory s (rreg s in1-reg + 0) ≡ just 0
      → FlatMachine.find-label {FS} prog m ≡ nothing
      → StuckAt ev env (compile-trace prog) s
    -- D641: the register branch, taken (its register's zero test at its polarity)
    st-c-branch-reg :
      ∀ {hv : HeapView} ev env prog fs s r z m → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg r z m))
      → FlatMachine.polar {FS} z (condM s r) ≡ just true
      → CondW s r
      → CondF zf-ok s r
      → FlatMachine.find-label {FS} prog m ≡ nothing
      → StuckAt ev env (compile-trace prog) s

-- THE GENERIC HALF, discharged once: if the flat machine has halted at the
-- post-state and the instruction emits no event, then the arch's "nothing more
-- comes out of the concrete machine" IS the correspondence at this branch.
stuck-result : ∀ ev env lg n prog fs s (i : AbstractInstr)
             → halted (floc (flat-exec-instr i prog fs)) ≡ true
             → LocState.left (floc (flat-exec-instr i prog fs)) ≡ false
             → event-of i fs ≡ []
             → StuckAt ev env (compile-trace prog) s
             → Σ ℕ (λ M → (RT.run-events ev env lg M (compile-trace prog) s
                   ≡ event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs)) × ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs) ≤ suc M)
-- (At no fuel the flat side shows nothing yet, and neither does the concrete
-- one at none; with fuel, both have stopped.)
stuck-result ev env lg zero    prog fs s i hpost lpost ev-eq st =
  0 , sym (cong (_▹ flat-events zero prog (flat-exec-instr i prog fs)) ev-eq)
    , ≤-trans (≤-reflexive (+-identityʳ (ctrl-of i))) (ctrl-≤1 i)
stuck-result ev env lg (suc n) prog fs s i hpost lpost ev-eq st =
  proj₁ (st lg) , trans (proj₂ (st lg)) (sym (trans (cong (_▹ flat-events (suc n) prog (flat-exec-instr i prog fs)) ev-eq)
                           (flat-stop n (flat-exec-instr i prog fs) hpost lpost)))
  , ≤-trans (≤-reflexive (trans (cong (ctrl-of i +_) (flat-none n (flat-exec-instr i prog fs) hpost)) (+-identityʳ (ctrl-of i))))
            (≤-trans (ctrl-≤1 i) (s≤s z≤n))
  where flat-stop : ∀ n fs′ → halted (floc fs′) ≡ true → LocState.left (floc fs′) ≡ false → flat-events (suc n) prog fs′ ≡ stop
        flat-stop n fs′ h l rewrite h | l = refl
        flat-none : ∀ n fs′ → halted (floc fs′) ≡ true → flat-ctrls (suc n) prog fs′ ≡ 0
        flat-none n fs′ h rewrite h = refl

------------------------------------------------------------------------
-- THE WHOLE SUPPLY, in one record — what an ARCH hands the dispatch.
--
-- The two interfaces above plus the resource bounds. One record rather than
-- fifteen parameters for the same reason `EngineInterface` bundles: the
-- dispatch's mutual members each carry the telescope, and the telescope is
-- what the typechecker's memory is spent on.
--
-- The bounds are D087-class PARAMETERS, not postulates — honest runtime facts
-- (the machine is finite; an emitted immediate fits) that the apex constrains.
-- Memory exhaustion is no longer one of them (plan 0.123 A.4 step 5). The two SigOp contracts are the per-(SigOp × target)
-- trusted base (D061); they are postulates at x86-64 today and passing them as
-- fields makes them what they always were.
------------------------------------------------------------------------

-- plan 0.159: THE HOST'S `once_exhausted` REACHED: the state's instruction calls its symbol from there — a call of it
-- (`sigop-call`), or (x86-64) a conditional jump to it whose condition holds (`matchCall` reads the state). The
-- trace ends `exhausted` at it (`RunTraceCore.run-events-exhausted`).
Exhausts : List Instr → State → Set
Exhausts p s = Σ Instr (λ i → (mfetch p (xpc s) ≡ just i) × (matchCall s i ≡ just host-exhausted-symbol))

-- …a call of the symbol is one
exh-call : ∀ {p s} → mfetch p (xpc s) ≡ just (sigop-call host-exhausted-symbol) → Exhausts p s
exh-call {p} {s} ft = sigop-call host-exhausted-symbol , ft , sigop-matchCall s host-exhausted-symbol

-- Plan 0.123 A.4: THE ROOM CHECK's two outcomes. Its lowering branches, so
-- unlike a `BlockStep` its step count is the arch's to say: either the room
-- is there, and some run of the check lands in the correspondence past it (the
-- flat step is a no-op), or it is not, and the check reaches, still running,
-- the call of the Host's `once_exhausted`, which ends the run.
--
-- The room branch also says WHAT the compare found: `frontier + k words ≤ sp`.
-- That is what re-arms the budget (`Budget.bg-room`): the check's `k` is what
-- the code spends before the next check, so from here to there no room is
-- assumed.
-- (D488 (a3): two compares — the cells' part against the limit, the stack's
-- part from the limit to the stack pointer)
-- D491 (the moving limit): the room branch lands at a view whose limit may be LOWER
-- (the check moved it to make the stack's part fit), all else the same; the
-- compares are against that view.
RoomStep : HeapView → AbstractTrace → FlatState → State → Room → Set₁
RoomStep hv prog fs s k =
    Σ HeapView (λ hv′ → (CFC.HeapView.hfront hv′ ≡ CFC.HeapView.hfront hv)
      × (CFC.HeapView.hstarted hv′ ≡ CFC.HeapView.hstarted hv)
      × (CFC.HeapView.hlim hv′ ≤ CFC.HeapView.hlim hv)
      × Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr (instr-room k) prog fs) s'
                × (CFC.HeapView.hfront hv′ + slots (Room.room-h k) ≤ CFC.HeapView.hlim hv′)
                × (CFC.HeapView.hlim hv′ + slots (Room.room-s k) ≤ rreg s sp-reg))))
  ⊎ Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × Exhausts (compile-trace prog) s'))

-- (plan 0.159 C3) a push region's check (`l-room n`): past it at the same view, the frontier plus its words below the
-- stack pointer; or the call of the host's `once_exhausted`
LRoomStep : HeapView → AbstractTrace → FlatState → State → ℕ → Set
LRoomStep hv prog fs s n =
    Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
          × CompiledCorr hv prog (flat-exec-instr (instr-list (l-room n)) prog fs) s'
          × (CFC.HeapView.hfront hv + slots n ≤ rreg s sp-reg)))
  ⊎ Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × Exhausts (compile-trace prog) s'))

-- (the other tree walks W2) A CHECKED PUSH (`push-room` then the push): `c-push`, and `c-push-at` (a null word skipped)
data CheckedPush : AbstractInstr → Set where
  cp-push : ∀ {r} → CheckedPush (instr-ctrl (c-push r))
  cp-at   : ∀ {r k} → CheckedPush (instr-ctrl (c-push-at r k))

-- …what its flat step did, when it does not fault: a word pushed, or a null one skipped
data PushView (i : AbstractInstr) (prog : AbstractTrace) (fs : FlatState) : Set where
  pv-pushed  : ∀ v → flat-exec-instr i prog fs ≡ FlatMachine.push-word {FS} v fs → PushView i prog fs
  pv-skipped : flat-exec-instr i prog fs ≡ record fs { fpc = suc (FlatState.fpc fs) } → PushView i prog fs

-- …a `c-push-at`'s, as the arch reads it: the cell's word on the machine, 0 exactly at a null (not pushed)
data PushAt (hv : HeapView) (prog : AbstractTrace) (fs : FlatState) (s : State) (r : AbstractReg) (k : ℕ) : Set where
  pa-null : opndM s (ro-at r k) ≡ just 0
          → flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs ≡ record fs { fpc = suc (FlatState.fpc fs) }
          → PushAt hv prog fs s r k
  pa-word : ∀ v → opndM s (ro-at r k) ≡ just (CFC.enc-sv hv v) → (CFC.enc-sv hv v ≡ᵇ 0) ≡ false
          → flat-exec-instr (instr-ctrl (c-push-at r k)) prog fs ≡ FlatMachine.push-word {FS} v fs
          → PushAt hv prog fs s r k

pa-view : ∀ {hv prog fs s r k} → PushAt hv prog fs s r k → PushView (instr-ctrl (c-push-at r k)) prog fs
pa-view (pa-null _ e)     = pv-skipped e
pa-view (pa-word v _ _ e) = pv-pushed v e

-- …the room its check found, where it pushed
RoomAt : ∀ {i prog fs} → PushView i prog fs → HeapView → State → Set
RoomAt (pv-pushed _ _) hv s = CFC.HeapView.hfront hv + slots 1 ≤ rreg s sp-reg
RoomAt (pv-skipped _)  hv s = ⊤

-- …past it at a view of the same frontier and limit, the room found where it pushed; or the call of the host's
-- `once_exhausted`
CPushStep : HeapView → AbstractTrace → FlatState → State → AbstractInstr → Set → Set₁
CPushStep hv prog fs s i Room =
    Σ HeapView (λ hv′ → (CFC.HeapView.hfront hv′ ≡ CFC.HeapView.hfront hv) × (CFC.HeapView.hlim hv′ ≡ CFC.HeapView.hlim hv)
      × (CFC.HeapView.hstarted hv′ ≡ CFC.HeapView.hstarted hv) × Room
      × Σ ℕ (λ c → Σ State (λ s' → (exec (suc c) (compile-trace prog) s ≡ just s')
                × CompiledCorr hv′ prog (flat-exec-instr i prog fs) s')))
  ⊎ Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × Exhausts (compile-trace prog) s'))

-- (the other tree walks W2) THE ARCH'S CHECKED PUSH: its check, then the push (the stack pointer at a whole word:
-- `FrameBounds.run-frames`; no call pending in a walk)
CPushStepField : Set₁
CPushStepField = ∀ {hv : HeapView} prog fs s r → CompiledCorr hv prog fs s
               → halted (floc fs) ≡ false
               → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push r))
               → CFC.RegsReal → regRd (FlatState.floc fs) r ≡ true
               → Σ ℕ (λ k → rreg s sp-reg ≡ k * slot-size)
               → FlatState.flink fs ≡ nothing
               → CPushStep hv prog fs s (instr-ctrl (c-push r)) (CFC.HeapView.hfront hv + slots 1 ≤ rreg s sp-reg)

-- …and one whose word may be a null, not pushed (`c-push-at`)
CPushAtStepField : Set₁
CPushAtStepField = ∀ {hv : HeapView} prog fs s r k → (pa : PushAt hv prog fs s r k) → CompiledCorr hv prog fs s
               → halted (floc fs) ≡ false
               → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push-at r k))
               → Σ ℕ (λ k → rreg s sp-reg ≡ k * slot-size)
               → FlatState.flink fs ≡ nothing
               → CPushStep hv prog fs s (instr-ctrl (c-push-at r k)) (RoomAt (pa-view pa) hv s)

-- ★ (D833 option a) THE ARCH'S BUMP UNDER THE STACK POINTER (`l-bumpt`, a push function's allocation): its check (the
-- frontier plus its words against the stack pointer, `top-room`), then the bump (alloc-heap's) at the extended view;
-- or the call of `once_exhausted`. The premises are alloc-heap's (`BlockSteps.bs-alloc-heap`), but its room: the
-- bump's own check finds it.
BumptStepField : Set₁
BumptStepField = ∀ {hv : HeapView} prog fs s r n → (cc : CompiledCorr hv prog fs s)
  → halted (floc fs) ≡ false
  → CFC.HeapView.hstarted hv ≡ true
  → fetch prog (fpc fs) ≡ just (instr-list (l-bumpt r n))
  → FlatMachine.gate-ok {FS} (instr-list (l-bumpt r n)) (floc fs) (falloc fs) ≡ true
  → CFC.RegsReal
  → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
  → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
  → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
  → (∀ hl → CFC.HeapView.HDom hv hl → svm-below (next-heap-ref (falloc fs)) (LocState.heapMem (floc fs) hl))
  → (∀ (f : FrameSemantics.Frame FS) (k : Slot) → svm-below (next-heap-ref (falloc fs)) (LocState.stackMem (floc fs) f k))
  → (∀ hl → HA.HeapRef.ref-id (HA.HeapLocation.heap-ref hl) ≡ next-heap-ref (falloc fs) → LocState.heapMem (floc fs) hl ≡ nothing)
  → rreg s sp-reg < modulus
  → Σ (CFC.Fresh hv n (rreg s sp-reg)) (λ rm → Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr (CFC.extend-view hv (next-heap-ref (falloc fs)) n (CFC.FlatCorr.dom-fresh (CompiledCorr.dataCorr cc)) rm)
                       prog (flat-exec-instr (instr-list (l-bumpt r n)) prog fs) s')))
    ⊎ Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × Exhausts (compile-trace prog) s'))

-- ★ (D833 option a) …AND ITS LIMIT'S READ (`l-fits`, where a bumping function is left): the frontier against the
-- record's limit, the same view past it with the frontier below the limit; or the call of `once_exhausted`
FitsStepField : Set₁
FitsStepField = ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → CFC.HeapView.hstarted hv ≡ true
  → fetch prog (fpc fs) ≡ just (instr-list l-fits)
  → Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
        × CompiledCorr hv prog (flat-exec-instr (instr-list l-fits) prog fs) s'
        × CFC.HeapView.hfront hv ≤ CFC.HeapView.hlim hv))
    ⊎ Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × Exhausts (compile-trace prog) s'))

-- …the room branch at the SAME view (a check that never moves the limit)
RoomStep₀ : HeapView → AbstractTrace → FlatState → State → Room → Set
RoomStep₀ hv prog fs s k =
    Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × CompiledCorr hv prog (flat-exec-instr (instr-room k) prog fs) s'
                × (CFC.HeapView.hfront hv + slots (Room.room-h k) ≤ CFC.HeapView.hlim hv)
                × (CFC.HeapView.hlim hv + slots (Room.room-s k) ≤ rreg s sp-reg)))
  ⊎ Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × Exhausts (compile-trace prog) s'))

room-same : ∀ {hv prog fs s k} → RoomStep₀ hv prog fs s k → RoomStep hv prog fs s k
room-same {hv} (inj₁ r) = inj₁ (hv , refl , refl , ≤-refl , r)
room-same      (inj₂ r) = inj₂ r

-- D488: THE START's two outcomes, as the room check's: it checks that the
-- region holds `main`'s frame and the stack it reserves (`start-stack-words`),
-- then reserves the frame and sets the stack limit — landing in the
-- correspondence past it, at a view of the arch's choosing (the frame's
-- descent and the limit) — or, without room, reaches `once_exhausted`.
StartStep : AbstractTrace → FlatState → State → ℕ → ℕ → Set₁
StartStep prog fs s b rsv =
    Σ ℕ (λ c → Σ State (λ s' → (exec (suc c) (compile-trace prog) s ≡ just s')
                × Σ HeapView (λ hv′ → (CFC.HeapView.hstarted hv′ ≡ true)
                    -- (D833 option a) its check put the frontier under the limit: `Budget`'s, not the view's
                    × (CFC.HeapView.hfront hv′ ≤ CFC.HeapView.hlim hv′)
                    -- D490: the limit the start's reserve below its frame (D491 stage 4: the instruction's)
                    × (CFC.HeapView.hlim hv′ + slots rsv ≤ rreg s' sp-reg)
                    × CompiledCorr hv′ prog (flat-exec-instr (instr-ctrl (c-start b rsv)) prog fs) s')))
  ⊎ Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                × xhalted s' ≡ false
                × Exhausts (compile-trace prog) s'))

record Supply : Set₁ where
  field
    bss : BlockSteps zf-ok
    -- D488: the start (pc 0): proved per arch
    start-step : ∀ {hv : HeapView} prog fs s b rsv → RunAt prog fs
             → CompiledCorr hv prog fs s
             → halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just (instr-ctrl (c-start b rsv))
             → CFC.HeapView.hfront hv ≡ heap-base + rec-size * slot-size
             → fret fs ≡ []
             -- D488 (a3): nothing has set the limit, and the stack mark is the loader's `%rsp`
             → CFC.HeapView.hstarted hv ≡ false
             → CFC.HeapView.lo hv ≡ rreg s sp-reg
             → StartStep prog fs s b rsv
    -- the room check (plan 0.123 A.4): proved per arch, not assumed.
    room-step : ∀ {hv : HeapView} prog fs s k → RunAt prog fs
             → CompiledCorr hv prog fs s
             → CFC.HeapView.hstarted hv ≡ true
             -- (D836) the stack above the limit: `Budget`'s, not the view's
             → CFC.HeapView.hlim hv ≤ rreg s sp-reg
             -- (D833 option a) the frontier below it: `Budget`'s too
             → CFC.HeapView.hfront hv ≤ CFC.HeapView.hlim hv
             → halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just (instr-room k)
             → RoomStep hv prog fs s k
    -- (plan 0.159 C3) a zero room: no code, the same view. No limit is read (a push region's stack may be below it).
    zroom-step : ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
               → fetch prog (fpc fs) ≡ just (instr-room r0)
               → Σ ℕ (λ c → Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                     × CompiledCorr hv prog (flat-exec-instr (instr-room r0) prog fs) s'))
    lroom-step : ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s
               → halted (floc fs) ≡ false
               -- (the limit's record is written: a check may read it on its way to `once_exhausted`, as x86-32's does)
               → CFC.HeapView.hstarted hv ≡ true
               → fetch prog (fpc fs) ≡ just (instr-list (l-room n))
               → LRoomStep hv prog fs s n
    -- (the other tree walks W2) a checked push in a walk's region: its check, then the push (`CPushStepField`), and
    -- one whose word may be a null (`CPushAtStepField`)
    cpush-step : CPushStepField
    cpush-at-step : CPushAtStepField
    -- (D833 option a) a push function's allocation under the stack pointer, and its limit's read
    bumpt-step : BumptStepField
    fits-step  : FitsStepField
    sts : StuckSteps
    -- (D924) a closure kept in a scratch register: the save puts it there, a load or a store writes no such register
    move-keeps : MoveKeeps
    save-sets  : SaveSets
    -- plan 0.159 R4 (D530): the target has every register the flat machine
    -- admits (proved per arch from its `fs-gp FS ≡ gp-k`)
    regs-real : CFC.RegsReal
    -- (MEMORY / STACK / CALL-DEPTH EXHAUSTION — `heap-room`, `stack-room`,
    -- `call-room` — stood here as resource parameters. Plan 0.123 A.4 step 5
    -- retired them: the room checks make running out observable, and the
    -- budget the checks re-arm (`FlatCore.Budget`) is what gives each spending
    -- instruction its room, `Budget.room-of`.)
    -- THE MACHINE IS FINITE, and the emitted `add` sites do not wrap (plan 0.70).
    -- D765: `reg-range` (every register of every related state, REFUTED:
    -- `…RegRangeRefuted`) and `ret-no-wrap` stood here. The stack pointer, the
    -- heap frontier and the caller's frame base at a return are frame bases by
    -- the correspondence (`CompiledCorrespondence.InSpace`), so the arch owes
    -- only that a frame base is a word — a stack address, in the platform's
    -- address space (`RuntimeContract.in-space`):
    frame-range : ∀ (f : FrameSemantics.Frame FS) → FrameSemantics.frame-base FS f < modulus
    -- …and a word is a register's (D773: that the Int `out-nz` tests is a word is
    -- the flat machine's gate, `SMCore.nz-gate`; it was the premise `RegRange`)
    mod-eq : 2 Data.Nat.Base.^ Once.Spec.Numerics.TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS) ≡ modulus
    -- THE LITERAL SEAM: an emitted immediate fits in a machine word.
    tag-fits : ∀ {hv : HeapView} prog fs s n r → RunAt prog fs
            → CompiledCorr hv prog fs s
            → fetch prog (fpc fs) ≡ just (instr-load (s-tag n) r) → n < modulus
    lit-fits : ∀ {hv : HeapView} prog fs s (v : ℤ) r → RunAt prog fs
            → CompiledCorr hv prog fs s
            → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-int v) r)
            → AbstractExec.lit-value {FS} fits-int v < modulus
    float-fits : ∀ {hv : HeapView} prog fs s (v : Decimal) r → RunAt prog fs
              → CompiledCorr hv prog fs s
              → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-float v) r)
              → AbstractExec.lit-value {FS} fits-float v < modulus
    -- THE TWO SIGOP CONTRACTS (D061).
    arith-sigop-contract : ∀ {hv : HeapView} (env : RT.ArithEnv) prog fs s {A B}
                            (si : SigOpInfo A B)
                        → RunAt prog fs
                        → ArithTable prog env
                        -- plan 0.105: the COMPILER's SigOp (its body is an
                        -- emitted arith block) — not every `Pure` one: a pure
                        -- FFI contract is `Pure` and external.
                        → Internal (sem si) → CompiledCorr hv prog fs s
                        → fetch prog (fpc fs) ≡ just (instr-sigop si)
                        -- D393: the room the check before it left for the
                        -- block's frame, and the run has not stopped
                        → CFC.HeapView.hfront hv + slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ rreg s sp-reg
                        → LocState.halted (floc fs) ≡ false
                        → Σ Payload (λ pl → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl
                            × CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs)
                                (dispatchArith pl s))
    external-sigop-contract : ∀ {hv : HeapView} (ev : RT.EvExtractor) (env : RT.ArithEnv)
                               prog fs s {A B} (si : SigOpInfo A B)
                           → RunAt prog fs
                           → ev ≡ ev-arch → ArithTable prog env
                           -- plan 0.105: an interpretation's contract (Phase 0:
                           -- unconditioned, `env sym ≡ nothing` is false for an
                           -- arith block).
                           → External (sem si)
                           → CompiledCorr hv prog fs s
                           → fetch prog (fpc fs) ≡ just (instr-sigop si)
                           -- plan 0.111 S4 (c): the room the check left for the callee's
                           -- window, and the run has not stopped
                           → CFC.HeapView.hfront hv + slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ rreg s sp-reg
                           → LocState.halted (floc fs) ≡ false
                           -- plan 0.111 S2.1 (D769): read at the call, past the
                           -- moves into the convention's registers (`ext-pre`)
                           → (env (once-symbol-path (SigOpInfo.name si)) ≡ nothing)
                             × (ev (once-symbol-path (SigOpInfo.name si)) (ext-pre si s)
                                 ≡ event-of (instr-sigop si) fs)
                             -- plan 0.105: at the call's return, with the world's
                             -- answer in place — answered at the FLAT log, which the
                             -- binary's log equals (`events-agree` runs from it).
                             × Data.Maybe.Relation.Unary.All.All (CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs))
                                 (ret-call (LocState.ev-log (floc fs)) (once-symbol-path (SigOpInfo.name si)) (ext-pre si s))
-- The dispatch opens `Supply` at its own `sup`.
