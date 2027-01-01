-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.EventDispatch
--
-- THE DISPATCH — `events-agree` and the ~19 members under it: the fuel
-- induction that IS the correspondence between the concrete `run-events` trace
-- and the abstract `flat-events`, written once for every target.
--
-- WHY ITS OWN FILE, on top of the bundling. Two measurements, both from
-- 2026-08-15: with 64 loose parameters this body needs more than 5.5 GiB and
-- the OOM cap kills it, and splitting the file alone does NOT help. The
-- telescope is what costs; the split is what keeps each file's peak its own.
-- Bundled AND split, the members carry twelve entries.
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

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _∸_; _≤_; _<_; _⊓_; NonZero; _≡ᵇ_)
open import Data.Bool.Base using (Bool; true; false; not)
import Data.Maybe.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Once.IR.Semantics.Out using (Out; stop; ended; end-of-left; _▹_; RanOutOf; ▹-ran)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles)
open import Once.SigOp.Info using (SigOpInfo; sigop-owner; Internal; External; internal-pure; module SigOpInfo)
open SigOpInfo using (sem)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Target.SymbolFresh using (host-leave-symbol; host-exhausted-symbol)
open import Once.Spec.Name using (CanonicalName)
import Once.Adequacy.ArchCorrectness.FlatCore.EngineInterface as EI


module Once.Adequacy.ArchCorrectness.FlatCore.EventDispatch
  (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  ⦃ slot-size-nz : NonZero slot-size ⦄
  (word-eq : frame-word FS ≡ slot-size)
  (Reg : Set)
  (roles : RegRoles Reg)
  (modulus : ℕ)
  (E : EI.Emitter FS Reg)
  (M : EI.Machine FS Reg E)
  (T : EI.TraceLoop FS Reg E M)
  where

open import Once.Adequacy.ArchCorrectness.FlatCore.EventEngine
  o FS slot-size word-eq Reg roles modulus E M T
open CompiledCorrespondence using (CompiledCorr; BlockStep; store-guard; slot-heap-disj; condM; opndM; CondW; CondF)
open CompiledCorrespondence.BlockSteps using (bs-c-thunk; bs-c-ret; bs-call; bs-call-fn; bs-call-top; bs-keep; bs-pop; bs-c-jmp; bs-c-branch-tag-zero; bs-c-branch-tag-nz; bs-c-branch-reg; bs-out-nz; bs-out-z; bs-link; bs-next; bs-r-dead; bs-r-bit; bs-load-slot; bs-load-at; bs-addr-at; bs-store-at; bs-load-reg; bs-store-slot; bs-alloc-heap; bs-load-const; bs-load-const-float; bs-lea-slot; bs-load-code-addr; bs-save-closure-reg; bs-load-tag; bs-c-label; bs-load-at-stack; bs-store-at-stack; bs-free-heap; bs-free-chain; bs-r-sigop; bs-r-sigop-zf; bs-load-reg-zf; bs-store-zf; bs-load-rec; bs-load-rec-dead; bs-store-rec)
open CompiledCorrespondence.CompiledCorr using (dataCorr)
open FlatComposition using (blk-len; blk-off; find-thunk-corr)
open FlatInv using (inv-run; inv-ev; inv-env; inv-wf; inv-closure; inv-clb; inv-started; inv-left)
open StuckSteps using (st-c-jmp; st-c-branch-tag-zero; st-c-branch-reg)
open EI.Emitter   {FS} {Reg} E
open EI.Machine   {FS} {Reg} {E} M
open EI.TraceLoop {FS} {Reg} {E} {M} T


open import Data.Product.Base using (Σ; _,_; _×_; proj₁; proj₂)
open import Function.Base using (_$_)
open import Data.Nat.Properties using (≤-reflexive; ≤-trans; m≤n+m; m⊓n≤m; m⊓n≤n; m+n≤o⇒m≤o∸n; +-identityʳ; +-mono-≤; +-suc; n≤1+n)
open import Data.Nat.Base using (s≤s; z≤n)
open import Once.Type using (fits-int; fits-float)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Once.CCC.Machine.ListOpKeeps
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Properties using (++-identityʳ)
open import Once.CCC.Machine.FlatLog using (LogFree)
open import Once.CCC.Machine.FlatLeft using (LeftFree)
import Once.CCC.Machine.FlatLeft
import Once.CCC.Machine.FlatLog
open import Once.Adequacy.ArchCorrectness.FlatCore.ZfArrive o FS slot-size word-eq using (at-branch; low-clos; rd-br; rd-keep)
open import Once.CCC.Machine.SMCore using (LocState)
import Once.CCC.Machine.SMCore
import Once.CCC.FrameSemantics
import Once.CCC.Machine.FnCall
module SMC = Once.CCC.Machine.SMCore
import Once.CCC.Codegen.PushZones
module PZR = Once.CCC.Codegen.PushZones.Rules {FS}
import Data.List.Relation.Unary.All
module PZ = Once.CCC.Codegen.PushZones {FS}
import Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds
module FB = Once.Adequacy.ArchCorrectness.FlatCore.FrameBounds o FS slot-size word-eq
open import Once.Arith.CmpOp using (cmp-word; c-eq)
open import Once.Spec.Numerics using (TargetNum)
import Data.Bool.Base
import Data.Maybe.Base
import Data.Maybe.Properties
import Once.SigOp.Words
import Once.Adequacy.ArchCorrectness.FlatCore.RSigopCorr
module RSC = Once.Adequacy.ArchCorrectness.FlatCore.RSigopCorr FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂; subst; subst₂)

------------------------------------------------------------------------
-- THE THREE LAYERS THIS SITS ON, instantiated here rather than passed in.
-- Module application is by alias, so every one of these IS the arch's own
-- instance whenever the arch applies this engine to the same arguments.
------------------------------------------------------------------------


-- …and the ABSTRACT-MACHINE well-formedness layer, 1,099 lines that mention no
-- machine at all (plan 0.65 G1d). The dispatch leans on it constantly:
-- `slot-read-in-frame`, `load-indirect-target-wf`, `stack-ptr-current`,
-- `frame-op-absurd`, `call-site-shape`, `ret-site-owes`, …


-- …and the data correspondence itself, which `CompiledCorrespondence` keeps
-- private (an instance re-opened publicly would clash with the `C` every arch
-- already binds). Same application, hence the same types.
open CFC using (HeapView; slots)
-- plan 0.123 A.4 step 5: THE BUDGET the room checks re-arm, carried beside the
-- correspondence; it is where every spending instruction's room comes from.
open import Once.Adequacy.ArchCorrectness.FlatCore.PushRegion o FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
  using (PBudget; InvOps; module InvOps; budget-ops; region-ops; ow-in; ow-pro; pb-bump-go; pb-fits-go; pb-in-i; pb-room0; pb-zroom; pb-open; open-r0; pb-cpush; pb-cskip; pb-entry-pro; pb-front-pro; pb-pro; pb-ret; module PBudget; pb-in-z; pb-word; pb-top; pb-enter; pb-arm; pb-str; pb-words; pb-keep; pb-pop; pb-restores; pb-push-mark)
open import Once.Adequacy.ArchCorrectness.FlatCore.Budget o FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
  using (Budget; fbase; fbase-shift; straight-frame; straight-saved; bg-view; bg-plain; bg-str; bg-spent-str; bg-alloc; bg-ret-from
        ; bg-call; bg-room; bg-entry; bg-label; bg-ret; bg-start; front-lim′; floor-by; lim-sp; room-h; fresh-of; entry-room; entry-front; outZ-in
        ; call-fn-room; call-clo-room; call-slot; call-front; sigop-room; module Budget)
-- D490: the depth table the checks were placed by, and its certificate
open import Once.CCC.Codegen.RoomChecks using (module Rooms; r0)
open Rooms (FrameSemantics.fs-rooms FS) using (tbl)
open import Once.CCC.Codegen.StackDepth using (module Depths; module Cert; sigop-need)
import Once.CCC.Codegen.StackDepth
module SD = Once.CCC.Codegen.StackDepth
open import Once.CCC.Codegen.RoomChecksFacts (FrameSemantics.fs-rooms FS) using (module PickCert)
open PickCert {FS} using (at-fetch)

------------------------------------------------------------------------
-- THE TRACE LOOP. `RT.run-events` here IS the arch's `run-events`: both are
-- the same application of `RunTraceCore.RunTrace`.
------------------------------------------------------------------------
open RegRoles roles using (in1-reg; sp-reg; out-reg)

-- unqualified, as `CompiledCorrespondence` imports it: `halted`/`regs`/… are
-- `LocState` fields that `Machine.Flat` itself picks up this way.
-- (`hiding (Instr)`: the abstract machine has an `Instr` of its own, and this
-- module's `Instr` is the CONCRETE one.)
open import Once.CCC.Machine.SMCore hiding (Instr)
import Data.Nat.Properties
import Data.Bool.Base
open AllocState using (saved-frames; current-frame; block-size; frame-slots; next-heap-ref)
open LocState using (halted; heapMem; regs; stackMem)
open import Once.CCC.Machine.Locations using (AtDynamic; ValueLocation; AtStack)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapRef; module HeapLocation; sucHL; offsetHL; heap-loc; mkHeapRef)
open HeapLocation using (heap-offset; heap-ref)
open HeapRef using (ref-id)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using
  -- `find-label` is RENAMED: this module's own `find-label` parameter is the
  -- CONCRETE program's scan, and the flat machine's is the abstract one. Two
  -- different functions over two different types — see `bs-c-jmp`'s comment.
  (fetch; flat-exec-instr; find-thunk; find-fn; enter-call; do-call-sv; do-call-code; do-call-at; ret-pass; do-ret-pc-∷; straight-go; slot-go; load-go; store-go
  ; find-thunk-sound; find-entry-sound; module FlatState; fret-straight; leave-frame-aux; leave-frame-saved-∷
  ; push-if; push-word; pop-at; pop-ok; pop-mem; leave-frame; under)
  renaming (find-label to flat-find-label)
open FlatState using (floc; fpc; fret; falloc; fclosure)
open MemOps {FS} using (readLoc; writeLoc-halted)
open import Once.CCC.Machine.FlatStoreWF FS using
  (FlatWF; flat-wf-step; cl-step; sv-below; svm-below; opnd-below; module StoreWF)
open StoreWF using (wf-regs; wf-heap; wf-stack; wf-fresh)
open import Once.CCC.Machine.FlatPtrBounds FS using (PtrB; PtrB?; pb-word-at; module PBInv; ClosB; clb-step)
open PBInv using (pb-heap; pb-stack)
open import Once.CCC.Label using (thunk; EntryId; LabelId; e-fn; e-thunk)
open import Once.CCC.FrameSemantics using (module FrameSemantics)
open FrameSemantics using (slot-addr; slot-addr-linear)
open FrameSemantics FS using (Frame)


-- …and the ABSTRACT-MACHINE well-formedness layer (plan 0.65 G1d): 1,099 lines
-- that mention no machine at all, and that the dispatch leans on constantly —
-- `slot-read-in-frame`, `load-indirect-target-wf`, `stack-ptr-current`,
-- `frame-op-absurd`, `call-site-shape`, `ret-site-owes`, …
-- D377: the site facts the engine uses are the LOWERED run's (`RunLow`), each
-- `RunWF`'s at the image state the lift is of.
open import Once.Adequacy.ArchCorrectness.FlatCore.RunWF o FS slot-size word-eq
  hiding (branch-reg-wf; branch-cmp-wf; branch-zf-wf; slot-read-written; out-nz-output-word; out-nz-out-ok; save-closure-in1-ok; branch-tag-in1-ok; branch-tag-scrutinee-wf; entry-empty; entry-link; entry-ret; ret-site-owes; ret-budget-matches; run-link-nothing; frame-op-absurd; slot-read-in-frame; free-gate; run-ptr-bounds; emitted-call-fn-resolves; call-site-shape; step-ok; load-at-target-ptr; heap-load-at-written; store-at-target-ptr; store-at-in-block; store-at-inbounds; addr-at-target-ptr; addr-at-in-block; addr-at-inbounds; load-regs; load-ok-go; store-regs; store-ok-go)
open import Once.Adequacy.ArchCorrectness.FlatCore.RunLow o FS slot-size word-eq
  using (covered-at; branch-reg-wf; branch-mem-wf; branch-cmp-wf; branch-zf-wf; load-at-target-ptr; heap-load-at-written; load-at-gate; store-at-gate; stack-load-at-written; addr-at-not-stack; store-at-target-ptr; store-at-in-block; store-at-inbounds; addr-at-target-ptr; addr-at-in-block; addr-at-inbounds; slot-read-written; out-nz-output-word; out-nz-out-ok; save-closure-in1-ok; branch-tag-in1-ok; branch-tag-scrutinee-wf; entry-empty; entry-link; entry-ret; ret-site-owes; ret-by-call; ret-budget-matches; run-link-nothing; frame-op-absurd; slot-read-in-frame; free-gate; run-ptr-bounds; emitted-call-fn-resolves; call-site-shape; step-ok; start-behind; ret-saved; code-addr-has-body; low-step-image; low-step; load-regs; load-ok-go; store-regs)
  renaming (RunLow to RunAt)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatEventTrace {FS} using (flat-events; flat-events-step; flat-events-fetch; event-of; flat-ctrls; flat-ctrls-step; flat-ctrls-fetch; ctrl-of)

------------------------------------------------------------------------
-- NO UNSPILLED RETURN AT A CALL OR A RETURN (plan 0.65 G2, 2026-08-16).
-- `bs-call` and `bs-c-ret` both READ the head return cell, so they need
-- `ret-eq`'s memory row rather than the arch's link claim — and `flink fs ≡
-- nothing` is what selects it. `run-link-nothing` derives it from the fetch,
-- and these are the two clashes it needs: a live link means a BODY MARKER is
-- fetched, and neither branch fetched one.
------------------------------------------------------------------------
call≢thunk : ∀ {ℓ : EntryId} {bb : ℕ}
           → just instr-call-closure ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
call≢thunk ()

callfn≢thunk : ∀ {f} {ℓ : EntryId} {bb : ℕ}
             → just (instr-ctrl (c-call-fn f)) ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
callfn≢thunk ()

top≢thunk : ∀ {f} {ℓ : EntryId} {bb : ℕ}
          → just (instr-ctrl (c-call-top f)) ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
top≢thunk ()

keep≢thunk : ∀ {r} {ℓ : EntryId} {bb : ℕ}
           → just (instr-ctrl (c-keep r)) ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
keep≢thunk ()

ret≢thunk : ∀ {b : ℕ} {ℓ : EntryId} {bb : ℕ}
          → just (instr-ctrl (c-ret b)) ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
ret≢thunk ()

------------------------------------------------------------------------
-- ONE parameter: everything an arch supplies, in `Supply`.
------------------------------------------------------------------------
module Dispatch (sup : Supply) where
  private module LP = Once.CCC.Machine.FlatLog.LogPres {FS}
  private module LL = Once.CCC.Machine.FlatLeft.LeftPres {FS}
  open Supply sup
  -- D765: the stack pointer and a return's caller base are frame bases, so words
  open CompiledCorrespondence.InSpace frame-range using (sp-range; ret-range)

  -- D320: a step that is not the leave keeps the run from having left.
  left-post : ∀ {ev env} (i : AbstractInstr) prog fs → LeftFree i → FlatInv ev env prog fs
            → LocState.left (floc (flat-exec-instr i prog fs)) ≡ false
  left-post i prog fs lf inv = trans (LL.flat-exec-instr-left i lf prog fs) (inv-left inv)


  -- The recursion at the next fuel, as the step lemmas receive it: each
  -- instruction's step takes `events-agree n` as an ARGUMENT, so only the three
  -- dispatchers below are mutually recursive (the termination checker's graph
  -- completion over the former 22-member block took 13.5 s, its positivity
  -- closure 10 s).
  -- plan 0.119 D5: a step's control count is paid in concrete instructions.
  ctrl-le : ∀ i → ctrl-of i ≤ blk-len i
  ctrl-le (instr-load _ _) = z≤n
  ctrl-le (instr-store _ _) = z≤n
  ctrl-le (instr-free-heap _) = z≤n
  ctrl-le (instr-free-chain _ _ _) = z≤n
  ctrl-le (instr-list _) = z≤n
  ctrl-le (instr-room _) = z≤n
  ctrl-le instr-call-closure = z≤n
  ctrl-le (instr-sigop _) = z≤n
  ctrl-le instr-save-closure-reg = z≤n
  ctrl-le (instr-alloc-heap ar _) = z≤n
  ctrl-le (instr-reg-op _) = z≤n
  ctrl-le (instr-ctrl c) = ctrl-len c

  -- D374: the concrete run shows what the flat run shows, and has taken a step
  -- per control step; or it RAN OUT (a failed room check, the Host's
  -- `exhausted`) after a prefix of the flat run's calls.
  AgreeAt : Out → Out → ℕ → ℕ → Set
  AgreeAt o₁ o₂ c M = (o₁ ≡ o₂ × c ≤ suc M) ⊎ RanOutOf o₁ o₂

  -- ★ (plan 0.159 arm 2, tree-general B) THE PUSH MODE'S STEPS, OWED. The image of a program in the push mode
  -- (`VCode.Passes.Compiled.PushCovered`) holds `c-keep`, `c-pop` and `l-room` (`FrameFree.CoveredI` admits them), so
  -- `events-running-fetch` meets them; each is owed as its case states it (a word pushed in a frame of its own, the
  -- frame's word popped, the room checked against the stack pointer). Discharged by their block steps beside the
  -- others' (`CompiledCorrespondence.BlockSteps`), with what the correspondence says of a pushed frame.
  -- Through a step that makes the calls `vs` first: equal runs stay equal (the
  -- bound carried by `f`), a run that ran out stays so.
  agree-pre : ∀ vs {a o₁ o₂ c c′ M M′} → a ≡ vs ▹ o₁ → (c ≤ suc M → c′ ≤ suc M′)
            → AgreeAt o₁ o₂ c M → AgreeAt a (vs ▹ o₂) c′ M′
  agree-pre vs e f (inj₁ (eq , b)) = inj₁ (trans e (cong (vs ▹_) eq) , f b)
  agree-pre vs {o₁ = o₁} {o₂ = o₂} e f (inj₂ r) = inj₂ (subst (λ x → RanOutOf x (vs ▹ o₂)) (sym e) (▹-ran vs {o₁} {o₂} r))

  -- A run that agrees outright (every lemma below that never runs out).
  agree-eq : ∀ {a : ℕ → Out} {o c} → Σ ℕ (λ M → (a M ≡ o) × c ≤ suc M) → Σ ℕ (λ M → AgreeAt (a M) o c M)
  agree-eq (M , e , l) = M , inj₁ (e , l)

  -- the engine's induction hypothesis, at an invariant (the main budget's, `EventsIH`; a push region's, `RegionIH`)
  InvIH : (HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set) → ℕ → Set₁
  InvIH Inv n = ∀ {hv : HeapView} (ev : RT.EvExtractor) (env : RT.ArithEnv) prog fs s
             → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs
             → RegsAt hv prog fs s
             → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s) (flat-events n prog fs) (flat-ctrls n prog fs) M)

  EventsIH : ℕ → Set₁
  EventsIH n = ∀ {hv : HeapView} (ev : RT.EvExtractor) (env : RT.ArithEnv) prog fs s
             → CompiledCorr hv prog fs s → Budget hv prog fs → FlatInv ev env prog fs
             → RegsAt hv prog fs s
             → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s) (flat-events n prog fs) (flat-ctrls n prog fs) M)

  -- ★ (plan 0.159 C3) THE PUSH REGION'S RUN: outside a region a push function's own steps do not run (`Budget.bg-out`,
  -- `PushZones.Rules.out-push`); a region is entered at its `l-room` and run by its own engine (`region-agree`, below)
  -- under its own invariant (`PushRegion.PBudget`) to the return that leaves it.
  RegionIH : ℕ → Set₁
  RegionIH n = InvIH PBudget n

  -- (a rule `InI` refutes: a step neither a push region's nor shared)
  not-plain : ∀ {A : Set} → false ≡ true × A → ⊥
  not-plain (() , _)

  -- The reusable CCC engine, GENERALISED to take an explicit BlockStep: one abstract
  -- step `i` (event-of i fs = [], flat step leaves the machine running: hpost) ↦ its
  -- compiled block `exec (blk-len i)` (the given BlockStep), mirrored into run-events
  -- (block-run-exec), then recurse via events-agree. Taking the BlockStep explicitly
  -- lets witnessed cases (c-jmp with its found-label, …) feed their PROVEN block-step
  -- lemma rather than routing through block-step-any's residual.
  -- `hv'` is the POST view, and it is the only one that appears: `BlockStepAt
  -- hv hv'` discards its first argument definitionally, so a step that LEAVES
  -- the view it arrived at needs nothing special here. `instr-alloc-heap`
  -- (extends the view) and `c-thunk` (DESCENDS it, `CFC.descend-view`) both feed
  -- this unchanged.
  -- Plan 0.123 A.4: the same step at an explicit concrete step count, for the
  -- room check, whose lowering branches; a `BlockStep` is the count `blk-len i`.
  ccc-step-c : ∀ {hv' : HeapView} {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                  prog fs s i (c : ℕ) → ctrl-of i ≤ c
              → (bs : Σ State (λ s' → (exec c (compile-trace prog) s ≡ just s')
                         × CompiledCorr hv' prog (flat-exec-instr i prog fs) s'))
              -- (decision B) what the flags owe past it (`ZfPost`: `⊤`, solved by eta, but past a SigOp)
              → {zp : ZfPost prog fs i (proj₁ bs)}
              -- (D924) …and the saved closure (`ClosPost`: `⊤` but past the save, a load or a store)
              → {cp : ClosPost hv' prog fs i (proj₁ bs)}
              -- plan 0.123 A.4 step 5: the budget past the step, given where it
              -- landed (most steps ignore the post-correspondence; a landing
              -- right before a check reads the layout separation off it)
              → (∀ {s' : State} → CompiledCorr hv' prog (flat-exec-instr i prog fs) s'
                                → Inv hv' prog (flat-exec-instr i prog fs))
              → FlatInv ev env prog fs
              -- the SITE and the pre-state halt flag: what `flat-inv-step` needs to
              -- extend the run context by this step (`reach-step`)
              → fetch prog (fpc fs) ≡ just i → halted (floc fs) ≡ false
              → event-of i fs ≡ []
              -- plan 0.105: …and leaves the log alone (`FlatLog`), so the
              -- concrete run continues at the log it had.
              → LogFree i
              -- D320: …and is not the program's leave (which the dispatch takes itself).
              → LeftFree i
              → halted (floc (flat-exec-instr i prog fs)) ≡ false
              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                    (event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs)) (ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs)) M)
  ccc-step-c {hv'} n IH ev env prog fs s i c cle bs {zp} {cp} bgf wf ftq h ev[] lf lfl hpost = (c + proj₁ rec) , result
    where -- the post-state invariant comes from the FLAT-MACHINE theorem, once,
          -- for every instruction (`FlatStoreWF.flat-wf-step`).
          rec = IH ev env prog (flat-exec-instr i prog fs) (proj₁ bs)
                             (proj₂ (proj₂ bs)) (bgf (proj₂ (proj₂ bs))) (flat-inv-step i prog fs ftq h lfl wf)
                             (regs-post {hv'} prog fs i (proj₁ bs) (inv-run wf) ftq zp cp)
          log≡ : LocState.ev-log (floc (flat-exec-instr i prog fs)) ≡ LocState.ev-log (floc fs)
          log≡ = LP.flat-exec-instr-log i lf prog fs
          -- the block, then the run from its post-state
          pre-eq : RT.run-events ev env (LocState.ev-log (floc fs)) (c + proj₁ rec) (compile-trace prog) s
                 ≡ RT.run-events ev env (LocState.ev-log (floc (flat-exec-instr i prog fs))) (proj₁ rec) (compile-trace prog) (proj₁ bs)
          pre-eq =
            trans (block-run-exec ev env (LocState.ev-log (floc fs)) c (proj₁ rec) (compile-trace prog) s
                     (proj₁ (proj₂ bs)) (trans (CFC.FlatCorr.halt-eq (dataCorr (proj₂ (proj₂ bs)))) hpost))
                  (cong (λ lg → RT.run-events ev env lg (proj₁ rec) (compile-trace prog) (proj₁ bs)) (sym log≡))
          bound : flat-ctrls n prog (flat-exec-instr i prog fs) ≤ suc (proj₁ rec)
                → ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs) ≤ suc (c + proj₁ rec)
          bound b = ≤-trans (+-mono-≤ cle b) (≤-reflexive (+-suc c (proj₁ rec)))
          result : AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) (c + proj₁ rec) (compile-trace prog) s)
                           (event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs))
                           (ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs)) (c + proj₁ rec)
          result rewrite ev[] = agree-pre [] pre-eq bound (proj₂ rec)

  module CS = ClosStep move-keeps save-sets

  ccc-step-bs : ∀ {hv' : HeapView} {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                  prog fs s i → (bs : BlockStep hv' prog fs s i) → {zp : ZfPost prog fs i (proj₁ bs)} → {cp : ClosPre hv' prog fs i s}
              → (∀ {s' : State} → CompiledCorr hv' prog (flat-exec-instr i prog fs) s'
                                → Inv hv' prog (flat-exec-instr i prog fs))
              → FlatInv ev env prog fs
              -- the SITE and the pre-state halt flag: what `flat-inv-step` needs to
              -- extend the run context by this step (`reach-step`)
              → fetch prog (fpc fs) ≡ just i → halted (floc fs) ≡ false
              → event-of i fs ≡ []
              -- plan 0.105: …and leaves the log alone (`FlatLog`), so the
              -- concrete run continues at the log it had.
              → LogFree i
              -- D320: …and is not the program's leave (which the dispatch takes itself).
              → LeftFree i
              → halted (floc (flat-exec-instr i prog fs)) ≡ false
              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                    (event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs)) (ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs)) M)
  ccc-step-bs {hv'} n IH ev env prog fs s i bs {zp} {cp} bgf wf ftq h =
    ccc-step-c n IH ev env prog fs s i (blk-len i) (ctrl-le i) bs {zp}
      {CS.clos-step {hv'} prog fs s i (proj₁ bs) h ftq (proj₁ (proj₂ bs)) cp} bgf wf ftq h

  -- (plan 0.159 C3) A PUSH REGION'S CHECK (`l-room k`), at any invariant: its check passed, the invariant past it
  -- (given the frontier plus its words below the frame); or, as a room check's, the run out of room
  lroom-run : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv) prog fs s k
            → CompiledCorr hv prog fs s → FlatInv ev env prog fs → halted (floc fs) ≡ false → CFC.HeapView.hstarted hv ≡ true
            → fetch prog (fpc fs) ≡ just (instr-list (l-room k))
            → (CFC.HeapView.hfront hv + slots k ≤ FrameSemantics.frame-base FS (current-frame (falloc fs))
                 → Inv hv prog (flat-exec-instr (instr-list (l-room k)) prog fs))
            → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                  (event-of (instr-list (l-room k)) fs ▹ flat-events n prog (flat-exec-instr (instr-list (l-room k)) prog fs))
                  (ctrl-of (instr-list (l-room k)) + flat-ctrls n prog (flat-exec-instr (instr-list (l-room k)) prog fs)) M)
  lroom-run {hv = hv} n IH ev env prog fs s k cc wf h st ftq post = go (lroom-step prog fs s k cc h st ftq)
    where
      go : LRoomStep hv prog fs s k
         → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
               (event-of (instr-list (l-room k)) fs ▹ flat-events n prog (flat-exec-instr (instr-list (l-room k)) prog fs))
               (ctrl-of (instr-list (l-room k)) + flat-ctrls n prog (flat-exec-instr (instr-list (l-room k)) prog fs)) M)
      go (inj₁ (c , s′ , ex , cc′ , le)) =
        ccc-step-c n IH ev env prog fs s (instr-list (l-room k)) c z≤n (s′ , ex , cc′)
          (λ _ → post (subst (λ x → CFC.HeapView.hfront hv + slots k ≤ x) (CFC.FlatCorr.sp-eq (dataCorr cc)) le))
          wf ftq h refl tt tt h
      go (inj₂ (c , s' , ex , hs' , ft')) =
        c + 1 , subst (λ o → AgreeAt o (flat-events n prog (flat-exec-instr (instr-list (l-room k)) prog fs))
                                       (flat-ctrls n prog (flat-exec-instr (instr-list (l-room k)) prog fs)) (c + 1))
                      (sym (trans (block-run-exec ev env (LocState.ev-log (floc fs)) c 1 (compile-trace prog) s ex hs')
                                  (RT.run-events-exhausted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s'
                                     (proj₁ ft') hs' (proj₁ (proj₂ ft')) (proj₂ (proj₂ ft')))))
                      (inj₂ (refl , proj₁ (flat-events n prog (flat-exec-instr (instr-list (l-room k)) prog fs)) , refl))

  -- THE CLOSURE BODY ENTRY — `c-thunk m b` ↔ `label (thunk m) ; sub rsp, 8b`.
  --
  -- This was `events-running-thunk`, a POSTULATE, until the `Window` weakening
  -- and `do-thunk`'s frame clear (D090) made `block-step-c-thunk` provable.
  -- What is left to supply here is the LAYOUT: where the descended high-water
  -- mark lands, and the one honest resource fact that it is legal.
  --
  -- `lo'` — THE NEW HIGH-WATER MARK — is `lo hv ⊓ (%rsp ∸ 8b)`. The meet, not
  -- either side: `lo` must not RISE (it is the lowest `%rsp` EVER held, and
  -- `untouched` about `[hfront, lo)` would be a claim about cells a deeper
  -- earlier frame has written), and it must not exceed the new `%rsp` (or the
  -- reserved frame would sit inside the region called virgin). Both bounds
  -- (`lo'≤lo`, `lo'≤rsp`) are then the two meet projections.
  --
  -- `front-lo'` — that the descended mark stays above the heap — is the ONLY
  -- part that is not free, and it is exactly `stack-room`: from
  -- `hfront + 8b ≤ %rsp` truncated subtraction gives `hfront ≤ %rsp ∸ 8b`, and
  -- `front-lo hv` gives the other half of the meet. The same premise also
  -- yields `fits` (`8b ≤ %rsp`, the `sub` does not underflow) — which is why
  -- the parameter is stated additively rather than as its two consequences.
  -- (plan 0.159 C3) …at any invariant: given the reservation's room and the invariant past it
  entry-run : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                prog fs s (m : EntryId) (b : ℕ) → CompiledCorr hv prog fs s → FlatInv ev env prog fs
            → halted (floc fs) ≡ false
            → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry m b))
            → CFC.HeapView.hfront hv + slots b ≤ rreg s sp-reg
            → (∀ {hv′ : HeapView} → CFC.HeapView.hfront hv′ ≡ CFC.HeapView.hfront hv → CFC.HeapView.hlim hv′ ≡ CFC.HeapView.hlim hv
                 → CFC.HeapView.hstarted hv′ ≡ CFC.HeapView.hstarted hv → Inv hv′ prog (flat-exec-instr (instr-ctrl (c-entry m b)) prog fs))
            → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                  (event-of (instr-ctrl (c-entry m b)) fs
                    ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-entry m b)) prog fs)) (ctrl-of (instr-ctrl (c-entry m b)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-entry m b)) prog fs)) M)
  entry-run {hv = hv} n IH ev env prog fs s m b cc wf h ftq rm post =
    -- (the post view is the DESCENDED one, so `ccc-step-bs`'s `hv'` is left to
    -- inference — pinning it to `hv` here would demand `lo' ≡ lo hv`)
    ccc-step-bs n IH ev env prog fs s (instr-ctrl (c-entry m b))
      (bs-c-thunk bss prog fs s m b (proj₁ lnk) (proj₁ pend) (proj₁ (proj₂ pend))
                          cc h ftq lo' lo'≤lo front-lo' lo'≤rsp fits
                          (entry-empty prog fs m b (inv-run wf) ftq)
                          (sp-range (dataCorr cc))
                          (proj₂ lnk) (proj₂ (proj₂ pend)))
      (λ cc′ → post refl refl refl) wf ftq h refl tt tt h
    where
      -- A BODY ENTRY IS REACHED BY A CALL, hence with the link still live —
      -- what an arch whose marker SPILLS needs before it may store.
      -- (`lnk`, not `link`: D159 gave `SMCore` a top-level `link`, the
      -- placement, and a where-block may not shadow it.)
      lnk = entry-link prog fs m b (inv-run wf) ftq
      -- …and the pending return it was pushed with
      pend = entry-ret prog fs m b (inv-run wf) ftq
      -- the site's room: the reservation stays above the heap frontier — the
      -- budget's, since the call that landed here spent for it (plan 0.123)
      fits : slots b ≤ rreg s sp-reg
      fits = ≤-trans (m≤n+m (slots b) (CFC.HeapView.hfront hv)) rm
      front-rsp : CFC.HeapView.hfront hv ≤ rreg s sp-reg ∸ slots b
      front-rsp = m+n≤o⇒m≤o∸n (CFC.HeapView.hfront hv) rm
      lo' : ℕ
      lo' = CFC.HeapView.lo hv ⊓ (rreg s sp-reg ∸ slots b)
      lo'≤lo : lo' ≤ CFC.HeapView.lo hv
      lo'≤lo = m⊓n≤m (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slots b)
      lo'≤rsp : lo' ≤ rreg s sp-reg ∸ slots b
      lo'≤rsp = m⊓n≤n (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slots b)
      front-lo' : CFC.Floor hv lo'
      front-lo' = floor-by (slots b) rm

  thunk-step : ∀ {hv : HeapView} n → EventsIH n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                 prog fs s (m : EntryId) (b : ℕ) → CompiledCorr hv prog fs s → Budget hv prog fs → FlatInv ev env prog fs
             → halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry m b))
             → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                   (event-of (instr-ctrl (c-entry m b)) fs
                     ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-entry m b)) prog fs)) (ctrl-of (instr-ctrl (c-entry m b)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-entry m b)) prog fs)) M)
  thunk-step {hv} n IH ev env prog fs s m b cc bg wf h ftq =
    entry-run n IH ev env prog fs s m b cc wf h ftq (entry-front bg (dataCorr cc) ftq)
      -- past an entry, a check is next
      (λ hf hl hs → bg-entry bg (inv-run wf) ftq hf hl hs refl
                      (fbase-shift (flat-exec-instr (instr-ctrl (c-entry m b)) prog fs) fs b refl) refl refl refl)

  -- THE RETURN — A THEOREM (D095). `block-step-c-ret` does the machine work
  -- (the `add` lands `%rsp` on the pending return's cell, the `ret` pops it and
  -- jumps to exactly the abstract `fpc`); what this adds is the two facts about
  -- the ABSTRACT run that pick out the shapes it needs — the return stack is a
  -- cons, and the released budget is the reservation in force. The frame stack
  -- comes for free: `RetMatch` pairs it with `fret`, so a cons there IS a cons
  -- here. That pairing is exactly what D086 put it there for.
  -- (plan 0.159 C3) …at any invariant: given the invariant past it, from what a return leaves
  ret-run : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
              prog fs s (b : ℕ) → CompiledCorr hv prog fs s → FlatInv ev env prog fs
          → halted (floc fs) ≡ false
          → fetch prog (fpc fs) ≡ just (instr-ctrl (c-ret b))
          → (∀ rpc rest f₀ b₀ frs → fret fs ≡ rpc ∷ rest → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
               → fpc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ≡ rpc
               → FrameSemantics.frame-base FS (current-frame (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) ≡ FrameSemantics.frame-base FS f₀
               → fret (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ≡ rest
               → saved-frames (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) ≡ frs
               → AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) ≡ FlatMachine.under {FS} (AllocState.marks (falloc fs))
               → Inv hv prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))
          → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                 (event-of (instr-ctrl (c-ret b)) fs
                   ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) (ctrl-of (instr-ctrl (c-ret b)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) M)
  ret-run {hv = hv} n IH ev env prog fs s b cc wf h ftq bgf = go (ret-site-owes prog fs b (inv-run wf) h ftq)
    where
      go : Σ ℕ (λ rpc → Σ (List ℕ) (λ rest → fret fs ≡ rpc ∷ rest))
         → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
               (event-of (instr-ctrl (c-ret b)) fs
                 ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) (ctrl-of (instr-ctrl (c-ret b)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) M)
      go (rpc , rest , req) = go-sv (ret-saved prog fs (inv-run wf) rpc rest req)
        where
          go-sv : Σ Frame (λ f₀ → Σ ℕ (λ b₀ → Σ (List (Frame × ℕ))
                    (λ frs → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs)))
                → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                      (event-of (instr-ctrl (c-ret b)) fs
                        ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) (ctrl-of (instr-ctrl (c-ret b)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) M)
          go-sv (f₀ , b₀ , frs , feq) =
            ccc-step-bs n IH ev env prog fs s (instr-ctrl (c-ret b))
              (bs-c-ret bss prog fs s b rpc rest f₀ b₀ frs cc h ftq req
                 ce (ret-budget-matches prog fs b (inv-run wf) h ftq) feq
                 (ret-range b rpc rest f₀ b₀ frs cc req be feq
                    (run-link-nothing prog fs (inv-run wf) ftq (λ _ ())
                       (λ ℓ bb teq → ret≢thunk (trans (sym ftq) teq)))
                    ce)
                 (run-link-nothing prog fs (inv-run wf) ftq (λ _ ())
                    (λ ℓ bb teq → ret≢thunk (trans (sym ftq) teq))))
              -- one past a call, a check is there
              (λ cc′ → bgf rpc rest f₀ b₀ frs req feq pc′ fb′ rq′ sq′ mq′) wf ftq h refl tt tt hpost
            where ce : Once.CCC.Machine.Flat.FlatMachine.by-call {FS} (AllocState.marks (falloc fs)) ≡ true
                  ce = ret-by-call prog fs b (inv-run wf) h ftq
                  be : b ≡ frame-slots (falloc fs)
                  be = ret-budget-matches prog fs b (inv-run wf) h ftq
                  hpost : halted (floc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) ≡ false
                  hpost = subst (λ t → halted (floc t) ≡ false) (sym (ret-pass b fs rpc rest req ce be)) h
                  pc′ : fpc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ≡ rpc
                  pc′ = do-ret-pc-∷ b fs rpc rest req ce be
                  post = ret-pass b fs rpc rest req ce be
                  -- the caller's frame, back
                  fb′ : FrameSemantics.frame-base FS (current-frame (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)))
                      ≡ FrameSemantics.frame-base FS f₀
                  fb′ = trans (cong (λ z → FrameSemantics.frame-base FS (current-frame (falloc z))) post)
                              (cong (λ l → FrameSemantics.frame-base FS (current-frame (leave-frame-aux l (falloc fs)))) feq)
                  rq′ : fret (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ≡ rest
                  rq′ = cong fret post
                  sq′ : saved-frames (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) ≡ frs
                  sq′ = trans (cong (λ z → saved-frames (falloc z)) post) (leave-frame-saved-∷ (falloc fs) f₀ b₀ frs feq)
                  mq′ : AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) ≡ FlatMachine.under {FS} (AllocState.marks (falloc fs))
                  mq′ = trans (cong (λ z → AllocState.marks (falloc z)) post)
                              (cong (λ l → AllocState.marks (leave-frame-aux l (falloc fs))) feq)

  ret-step : ∀ {hv : HeapView} n → EventsIH n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
               prog fs s (b : ℕ) → CompiledCorr hv prog fs s → Budget hv prog fs → FlatInv ev env prog fs
           → halted (floc fs) ≡ false
           → fetch prog (fpc fs) ≡ just (instr-ctrl (c-ret b))
           → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                 (event-of (instr-ctrl (c-ret b)) fs
                   ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) (ctrl-of (instr-ctrl (c-ret b)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) M)
  ret-step {hv} n IH ev env prog fs s b cc bg wf h ftq =
    ret-run n IH ev env prog fs s b cc wf h ftq
      -- one past a call, a check is there
      (λ rpc rest f₀ b₀ frs req feq pc′ fb′ rq′ sq′ _ → bg-ret bg (inv-run wf) req feq refl refl refl pc′ fb′ rq′ sq′)

  -- THE CALL — A THEOREM (D098), and the last of them.
  --
  -- `block-step-call` does the machine work; this supplies the two things only
  -- the RUN knows: the site's dataflow shape (`call-site-shape`) and the room
  -- for the slot the call spends (`call-room`, a resource PARAMETER per D087).
  -- The heap cell's liveness comes from the correspondence itself —
  -- `dom-written` turns "the abstract machine wrote it" into "the view maps
  -- it", which is exactly the vacuity fix of 2026-07-30 paying off.
  --
  -- `lo'` is the meet, as at `c-thunk`: the high-water mark must not RISE and
  -- must not exceed the new `%rsp`.
  call-step : ∀ {hv : HeapView} n → EventsIH n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                prog fs s → CompiledCorr hv prog fs s → Budget hv prog fs → FlatInv ev env prog fs
            → halted (floc fs) ≡ false
            → fetch prog (fpc fs) ≡ just instr-call-closure → RegsAt hv prog fs s
            → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                  (event-of instr-call-closure fs
                    ▹ flat-events n prog (flat-exec-instr instr-call-closure prog fs)) (ctrl-of instr-call-closure + flat-ctrls n prog (flat-exec-instr instr-call-closure prog fs)) M)
  call-step {hv} n IH ev env prog fs s cc bg wf h ftq fl =
    go (call-site-shape prog fs (inv-run wf) h ftq)
    where
      -- D924: the closure is in its register: always, or by the run up to here
      clos-is : ∀ b → RegRoles.clos-on roles ≡ b → ClosIs hv fs s
      clos-is true  e = CFC.FlatCorr.clos-eq (dataCorr cc) (subst Data.Bool.Base.T (sym e) tt)
      clos-is false e = proj₂ fl (subst (λ b → Data.Bool.Base.T (not b)) (sym e) tt) h _ ftq refl (low-clos (inv-run wf) ftq)
      go : Σ HeapLocation (λ hl → Σ LabelId (λ ℓ → Σ ℕ (λ j →
             (fclosure fs ≡ SV-Ptr (AtDynamic hl))
             × (heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ))
             × (find-thunk prog ℓ ≡ just j))))
         → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
               (event-of instr-call-closure fs
                 ▹ flat-events n prog (flat-exec-instr instr-call-closure prog fs)) (ctrl-of instr-call-closure + flat-ctrls n prog (flat-exec-instr instr-call-closure prog fs)) M)
      go (hl , ℓ , j , ceq , heq , fteq) =
        ccc-step-bs n IH ev env prog fs s instr-call-closure
          (bs-call bss prog fs s hl ℓ j cc h ftq ceq (clos-is (RegRoles.clos-on roles) refl) heq
             (CFC.FlatCorr.dom-written (dataCorr cc) (sucHL hl) heq)
             (CFC.ptr-inmem-suc (dataCorr cc) hl (subst (PtrB (block-size (falloc fs))) ceq (inv-clb wf)))
             fteq lo' lo'≤lo front-lo' lo'≤rsp fits
             (sp-range (dataCorr cc))
             (run-link-nothing prog fs (inv-run wf) ftq (λ _ ())
                (λ ℓ bb teq → call≢thunk (trans (sym ftq) teq))))
          -- the call lands on its body's entry, one slot down
          (λ _ → bg-view refl refl refl $ bg-call (Depths.clo-dep (tbl prog)) (inv-run wf) bg ftq refl refl cov fe′ le′
                   (cong fpc step-eq)
                   (fbase-shift (flat-exec-instr instr-call-closure prog fs) fs 1
                                (cong (λ z → current-frame (falloc z)) step-eq))
                   (cong fret step-eq) (cong (λ z → saved-frames (falloc z)) step-eq)
                   (cong (λ z → FlatMachine.by-call {FS} (AllocState.marks (falloc z))) step-eq))
          wf ftq h refl tt tt hpost
        where
          -- D490: the call's room — its return word and any closure body's depth
          cov = call-clo-room bg ftq
          fe′ = proj₂ (find-thunk-sound prog ℓ j fteq)
          le′ = ≤-trans (Cert.dep-le (Budget.bg-cert bg) j (e-thunk ℓ) _ (trans (at-fetch prog j) fe′))
                        (Cert.clo-le (Budget.bg-cert bg) j ℓ _ (trans (at-fetch prog j) fe′))
          -- the call's own slot, from the budget (plan 0.123 A.4 step 5)
          rm : CFC.HeapView.hfront hv + slot-size ≤ rreg s sp-reg
          rm = call-front (Depths.clo-dep (tbl prog)) bg (dataCorr cc) cov
          fits : slot-size ≤ rreg s sp-reg
          fits = ≤-trans (m≤n+m slot-size (CFC.HeapView.hfront hv)) rm
          front-rsp : CFC.HeapView.hfront hv ≤ rreg s sp-reg ∸ slot-size
          front-rsp = m+n≤o⇒m≤o∸n (CFC.HeapView.hfront hv) rm
          lo' : ℕ
          lo' = CFC.HeapView.lo hv ⊓ (rreg s sp-reg ∸ slot-size)
          lo'≤lo : lo' ≤ CFC.HeapView.lo hv
          lo'≤lo = m⊓n≤m (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slot-size)
          lo'≤rsp : lo' ≤ rreg s sp-reg ∸ slot-size
          lo'≤rsp = m⊓n≤n (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slot-size)
          front-lo' : CFC.Floor hv lo'
          front-lo' = floor-by slot-size rm
          -- the site's shape says the call ENTERS (it does not halt), so the
          -- post-state's halt flag is the pre-state's
          step-eq : flat-exec-instr instr-call-closure prog fs
                  ≡ record fs { falloc = enter-call (falloc fs)
                              ; fret   = suc (fpc fs) ∷ fret fs
                              ; flink  = just (suc (fpc fs))
                              ; fpc    = j }
          step-eq = trans (cong (λ z → do-call-sv prog z fs) ceq)
                   (trans (cong (λ z → do-call-code prog z fs) heq)
                          (cong (λ z → do-call-at z fs) fteq))
          hpost : halted (floc (flat-exec-instr instr-call-closure prog fs)) ≡ false
          hpost rewrite step-eq = h

  -- D245: THE DIRECT CALL. `call-step` without the closure record: the
  -- callee is found by the static scan, which in a linked image always
  -- succeeds (`emitted-call-fn-resolves`), and `bs-call-fn` does the machine
  -- work. The room is the one slot the call spends, as at a closure call.
  callfn-step : ∀ {hv : HeapView} n → EventsIH n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                  prog fs s (f : CanonicalName) → CompiledCorr hv prog fs s → Budget hv prog fs → FlatInv ev env prog fs
              → halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-fn f))
              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                    (event-of (instr-ctrl (c-call-fn f)) fs
                      ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-call-fn f)) prog fs)) (ctrl-of (instr-ctrl (c-call-fn f)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-call-fn f)) prog fs)) M)
  callfn-step {hv} n IH ev env prog fs s f cc bg wf h ftq =
    go (emitted-call-fn-resolves prog fs f Once.CCC.Machine.FnCall.fc-fn (inv-run wf) ftq)
    where
      go : Σ ℕ (λ j → find-fn prog f ≡ just j)
         → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
               (event-of (instr-ctrl (c-call-fn f)) fs
                 ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-call-fn f)) prog fs)) (ctrl-of (instr-ctrl (c-call-fn f)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-call-fn f)) prog fs)) M)
      go (j , fe) =
        ccc-step-bs n IH ev env prog fs s (instr-ctrl (c-call-fn f))
          (bs-call-fn bss prog fs s f j cc h ftq fe lo' lo'≤lo front-lo' lo'≤rsp fits
             (sp-range (dataCorr cc))
             (run-link-nothing prog fs (inv-run wf) ftq (λ _ ())
                (λ ℓ bb teq → callfn≢thunk (trans (sym ftq) teq))))
          -- the call lands on the function's entry, one slot down
          (λ _ → bg-view refl refl refl $ bg-call (Depths.dep (tbl prog) (e-fn f)) (inv-run wf) bg ftq refl refl cov fe′
                   (Cert.dep-le (Budget.bg-cert bg) j (e-fn f) _ (trans (at-fetch prog j) fe′))
                   (cong (λ mj → fpc (do-call-at mj fs)) fe)
                   (fbase-shift (flat-exec-instr (instr-ctrl (c-call-fn f)) prog fs) fs 1
                                (cong (λ mj → current-frame (falloc (do-call-at mj fs))) fe))
                   (cong (λ mj → fret (do-call-at mj fs)) fe) (cong (λ mj → saved-frames (falloc (do-call-at mj fs))) fe)
                   (cong (λ mj → FlatMachine.by-call {FS} (AllocState.marks (falloc (do-call-at mj fs)))) fe))
          wf ftq h refl tt tt hpost
        where
          -- D490: the call's room — its return word and the callee's whole depth
          cov = call-fn-room bg ftq
          fe′ = proj₂ (find-entry-sound prog (e-fn f) j fe)
          -- the call's own slot, from the budget (plan 0.123 A.4 step 5)
          rm : CFC.HeapView.hfront hv + slot-size ≤ rreg s sp-reg
          rm = call-front (Depths.dep (tbl prog) (e-fn f)) bg (dataCorr cc) cov
          fits : slot-size ≤ rreg s sp-reg
          fits = ≤-trans (m≤n+m slot-size (CFC.HeapView.hfront hv)) rm
          front-rsp : CFC.HeapView.hfront hv ≤ rreg s sp-reg ∸ slot-size
          front-rsp = m+n≤o⇒m≤o∸n (CFC.HeapView.hfront hv) rm
          lo' : ℕ
          lo' = CFC.HeapView.lo hv ⊓ (rreg s sp-reg ∸ slot-size)
          lo'≤lo : lo' ≤ CFC.HeapView.lo hv
          lo'≤lo = m⊓n≤m (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slot-size)
          lo'≤rsp : lo' ≤ rreg s sp-reg ∸ slot-size
          lo'≤rsp = m⊓n≤n (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slot-size)
          front-lo' : CFC.Floor hv lo'
          front-lo' = floor-by slot-size rm
          hpost : halted (floc (flat-exec-instr (instr-ctrl (c-call-fn f)) prog fs)) ≡ false
          hpost rewrite fe = h

  -- CONTROL c-jmp: case the found label (J-bridge on find-label, no with). Found ⇒
  -- do-jump just bumps fpc (halted preserved: hpost=h) and the PROVEN block-step-c-jmp
  -- gives the BlockStep ⇒ ccc-step-bs. Missing ⇒ both machines halt on the missing
  -- label — the small `cjmp-miss` residual (the label-missing halt correspondence).
  cjmp-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                prog fs s m → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-ctrl (c-jmp m))
              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                    (event-of (instr-ctrl (c-jmp m)) fs
                      ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs)) (ctrl-of (instr-ctrl (c-jmp m)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs)) M)
  cjmp-step O {hv} n IH ev env prog fs s m cc bg wf h ftq = go-fl (flat-find-label prog m) refl
    where go-fl : ∀ (mj : Maybe ℕ) → flat-find-label prog m ≡ mj
                → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                      (event-of (instr-ctrl (c-jmp m)) fs
                        ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs)) (ctrl-of (instr-ctrl (c-jmp m)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs)) M)
          go-fl (just j) fl-eq =
            ccc-step-bs {hv} n IH ev env prog fs s (instr-ctrl (c-jmp m))
              (bs-c-jmp bss prog fs s m j cc h ftq fl-eq) (λ cc′ → InvOps.o-label O bg (inv-run wf) ftq refl fl-eq (λ _ _ _ x → x j fl-eq) refl refl refl pc′ fb′ rq′ sq′ (jp (λ x → AllocState.marks (falloc x))))
              wf ftq h refl tt tt hpost
            -- the jump's post-state, read through the label found (`do-jump`)
            where jp : ∀ {A : Set} (F : FlatMachine.FlatState {FS} → A) → F (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs) ≡ F (FlatMachine.do-jump {FS} (just j) fs)
                  jp F = cong (λ x → F (FlatMachine.do-jump {FS} x fs)) fl-eq
                  hpost : halted (floc (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs)) ≡ false
                  hpost = trans (jp (λ x → halted (floc x))) h
                  pc′ : fpc (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs) ≡ j
                  pc′ = jp fpc
                  fb′ : FrameSemantics.frame-base FS (current-frame (falloc (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs)))
                      ≡ FrameSemantics.frame-base FS (current-frame (falloc fs))
                  fb′ = jp (λ x → FrameSemantics.frame-base FS (current-frame (falloc x)))
                  rq′ : fret (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs) ≡ fret fs
                  rq′ = jp fret
                  sq′ : saved-frames (falloc (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs)) ≡ saved-frames (falloc fs)
                  sq′ = jp (λ x → saved-frames (falloc x))
          go-fl nothing fl-eq = agree-eq (
            stuck-result ev env (LocState.ev-log (floc fs)) n prog fs s (instr-ctrl (c-jmp m)) hpost (left-post (instr-ctrl (c-jmp m)) prog fs tt wf) refl
              (st-c-jmp sts ev env prog fs s m cc h ftq fl-eq))
            where hpost : halted (floc (flat-exec-instr (instr-ctrl (c-jmp m)) prog fs)) ≡ true
                  hpost = cong (λ x → halted (floc (FlatMachine.do-jump {FS} x fs))) fl-eq

  -- CONTROL c-branch-tag-zero: the condition reads a tag THROUGH Input1's pointer. Chain
  -- load-indirect's witness bridge (Input1 ⇒ dynamic ptr hl; heapMem hl ⇒ just (SV-Tag k))
  -- with the branch's find-label + k pattern-match, then the PROVEN block-step-c-branch-
  -- tag-zero (both taken/not-taken). Liveness now rides `FlatCorr.dom-written`. hpost reduces
  -- flat-read-tag via i-eq/h-eq (as load-indirect), then do-branch.
  tag-branch-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                      prog fs s m → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
                  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero m))
                  → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                        (event-of (instr-ctrl (c-branch-tag-zero m)) fs
                          ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) (ctrl-of (instr-ctrl (c-branch-tag-zero m)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) M)
  tag-branch-step O {hv} n IH ev env prog fs s m cc bg wf h ftq =
    go-loc (proj₁ wits) (proj₁ (proj₂ wits)) (proj₁ (proj₂ (proj₂ wits)))
           (proj₁ (proj₂ (proj₂ (proj₂ wits)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ wits)))))
           (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ wits)))))
    where
      -- The scrutinee discipline (D367) hands a POINTER (either residence) to a
      -- written cell holding a TAG or a POINTER; the concrete read is derived
      -- per residence below, and then per cell.
      wits = branch-tag-scrutinee-wf prog fs m (inv-run wf) h ftq
      -- (D769: `Input1` written, the branch's register check)
      io = branch-tag-in1-ok prog fs m (inv-run wf) h ftq
      dc = dataCorr cc
      pbwf = run-ptr-bounds prog fs (inv-run wf)
      go-fl : ∀ loc k → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
            → readLoc (floc fs) loc ≡ just (SV-Tag k)
            → memory s (rreg s in1-reg + 0) ≡ just k
            → ∀ (mj : Maybe ℕ) → flat-find-label prog m ≡ mj
            → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                  (event-of (instr-ctrl (c-branch-tag-zero m)) fs
                    ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) (ctrl-of (instr-ctrl (c-branch-tag-zero m)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) M)
      go-fl loc zero i-eq g r-eq rd (just j) fl-eq =
        ccc-step-bs {hv} n IH ev env prog fs s (instr-ctrl (c-branch-tag-zero m))
          (bs-c-branch-tag-zero bss prog fs s m loc zero j cc h ftq (branch-tag-in1-ok prog fs m (inv-run wf) h ftq) i-eq g r-eq rd fl-eq)
          (λ cc′ → InvOps.o-label O bg (inv-run wf) ftq refl fl-eq (λ _ _ _ x → proj₁ x j fl-eq) refl refl refl pc′ fb′ rq′ sq′ (bp (λ x → AllocState.marks (falloc x)))) wf ftq h refl tt tt hpost
        -- the taken branch's post-state, read through the tag (i-eq, g, r-eq) and the label found (fl-eq)
        where tg : FlatMachine.tag-test {FS} (FlatMachine.flat-read-tag {FS} (falloc fs) (floc fs)) ≡ just true
              tg = cong (FlatMachine.tag-test {FS})
                     (trans (cong (λ b → ifRd b (FlatMachine.flat-read-at {FS} (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc (readReg (regs (floc fs)) Input1))))) io)
                     (trans (cong (λ z → FlatMachine.flat-read-at {FS} (floc fs) (ExecFinal.frame-gate {FS} (falloc fs) 0 (sv-as-loc z))) i-eq)
                            (trans (cong (FlatMachine.flat-read-at {FS} (floc fs)) g) r-eq)))
              bp : ∀ {A : Set} (F : FlatMachine.FlatState {FS} → A)
                 → F (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ F (FlatMachine.do-jump {FS} (just j) fs)
              bp F = trans (cong (λ t → F (FlatMachine.do-branch-test {FS} t m prog fs)) tg)
                           (cong (λ x → F (FlatMachine.do-jump {FS} x fs)) fl-eq)
              hpost : halted (floc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ false
              hpost = trans (bp (λ x → halted (floc x))) h
              pc′ : fpc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ j
              pc′ = bp fpc
              fb′ : FrameSemantics.frame-base FS (current-frame (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)))
                  ≡ FrameSemantics.frame-base FS (current-frame (falloc fs))
              fb′ = bp (λ x → FrameSemantics.frame-base FS (current-frame (falloc x)))
              rq′ : fret (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ fret fs
              rq′ = bp fret
              sq′ : saved-frames (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ saved-frames (falloc fs)
              sq′ = bp (λ x → saved-frames (falloc x))
      go-fl loc (suc k') i-eq g r-eq rd (just j) fl-eq =
        ccc-step-bs {hv} n IH ev env prog fs s (instr-ctrl (c-branch-tag-zero m))
          (bs-c-branch-tag-zero bss prog fs s m loc (suc k') j cc h ftq (branch-tag-in1-ok prog fs m (inv-run wf) h ftq) i-eq g r-eq rd fl-eq)
          (λ _ → InvOps.o-plain O bg ftq refl refl refl (λ _ _ _ → proj₂) refl pc′ (cong (FrameSemantics.frame-base FS) fb′) rq′ sq′ mq′) wf ftq h refl tt tt hpost
        where hpost : halted (floc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ false
              hpost rewrite io | i-eq | g | r-eq = h
              pc′ : fpc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ suc (fpc fs)
              pc′ rewrite io | i-eq | g | r-eq = refl
              fb′ : current-frame (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs))
                  ≡ current-frame (falloc fs)
              fb′ rewrite io | i-eq | g | r-eq = refl
              rq′ : fret (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ fret fs
              rq′ rewrite io | i-eq | g | r-eq = refl
              sq′ : saved-frames (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ saved-frames (falloc fs)
              sq′ rewrite io | i-eq | g | r-eq = refl
              mq′ : AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ AllocState.marks (falloc fs)
              mq′ rewrite io | i-eq | g | r-eq = refl
      -- MISSING LABEL, NOT TAKEN: never consults the label — the ordinary
      -- fall-through via the label-free `block-step-c-branch-tag-nz`.
      go-fl loc (suc k') i-eq g r-eq rd nothing fl-eq =
        ccc-step-bs {hv} n IH ev env prog fs s (instr-ctrl (c-branch-tag-zero m))
          (bs-c-branch-tag-nz bss prog fs s m loc k' cc h ftq (branch-tag-in1-ok prog fs m (inv-run wf) h ftq) i-eq g (cong (FlatMachine.tag-test {FS}) r-eq) rd)
          (λ _ → InvOps.o-plain O bg ftq refl refl refl (λ _ _ _ → proj₂) refl pc′ (cong (FrameSemantics.frame-base FS) fb′) rq′ sq′ mq′) wf ftq h refl tt tt hpost
        where hpost : halted (floc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ false
              hpost rewrite io | i-eq | g | r-eq = h
              pc′ : fpc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ suc (fpc fs)
              pc′ rewrite io | i-eq | g | r-eq = refl
              fb′ : current-frame (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs))
                  ≡ current-frame (falloc fs)
              fb′ rewrite io | i-eq | g | r-eq = refl
              rq′ : fret (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ fret fs
              rq′ rewrite io | i-eq | g | r-eq = refl
              sq′ : saved-frames (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ saved-frames (falloc fs)
              sq′ rewrite io | i-eq | g | r-eq = refl
              mq′ : AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ AllocState.marks (falloc fs)
              mq′ rewrite io | i-eq | g | r-eq = refl
      -- MISSING LABEL, TAKEN: both machines halt — the concrete `je` to an
      -- absent label sets `halted` (`find-label-none-corr`), and
      -- `do-jump nothing` halts the flat machine. Both traces [].
      go-fl loc zero i-eq g r-eq rd nothing fl-eq =
        agree-eq (stuck-result ev env (LocState.ev-log (floc fs)) n prog fs s (instr-ctrl (c-branch-tag-zero m)) hpost (left-post (instr-ctrl (c-branch-tag-zero m)) prog fs tt wf) refl
          (st-c-branch-tag-zero sts ev env prog fs s m loc cc h ftq i-eq r-eq rd fl-eq))
        where hpost : halted (floc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ true
              hpost rewrite io | i-eq | g | r-eq | fl-eq = refl
      -- D367: A POINTER CELL — a cata stack's top element. Never the sentinel:
      -- the address it encodes to is mapped (`PtrBoundsWF` puts the pointee in
      -- bounds, `dom-sized` maps it), and no mapped address is 0
      -- (`HeapView.dom-pos`). So both machines fall through, label or not.
      -- (A STACK pointer in a cell does not exist under heap mode: `StackPtrWF`.)
      pos-suc : ∀ {x : ℕ} → 0 < x → Σ ℕ (λ y → x ≡ suc y)
      pos-suc {suc y} _ = y , refl
      go-ptr : ∀ loc hl′ → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
             → readLoc (floc fs) loc ≡ just (SV-Ptr (AtDynamic hl′))
             → PtrB (block-size (falloc fs)) (SV-Ptr (AtDynamic hl′))
             → memory s (rreg s in1-reg + 0) ≡ just (CFC.HeapView.haddr hv hl′)
             → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                  (event-of (instr-ctrl (c-branch-tag-zero m)) fs
                    ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) (ctrl-of (instr-ctrl (c-branch-tag-zero m)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) M)
      go-ptr loc hl′ i-eq g r-eq pb rd =
        ccc-step-bs {hv} n IH ev env prog fs s (instr-ctrl (c-branch-tag-zero m))
          (bs-c-branch-tag-nz bss prog fs s m loc (proj₁ pz) cc h ftq (branch-tag-in1-ok prog fs m (inv-run wf) h ftq) i-eq g (cong (FlatMachine.tag-test {FS}) r-eq)
             (trans rd (cong just (proj₂ pz))))
          (λ _ → InvOps.o-plain O bg ftq refl refl refl (λ _ _ _ → proj₂) refl pc′ (cong (FrameSemantics.frame-base FS) fb′) rq′ sq′ mq′) wf ftq h refl tt tt hpost
        where pz = pos-suc {CFC.HeapView.haddr hv hl′}
                     (CFC.HeapView.dom-pos hv (CFC.FlatCorr.dom-sized dc hl′ pb))
              hpost : halted (floc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ false
              hpost rewrite io | i-eq | g | r-eq = h
              pc′ : fpc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ suc (fpc fs)
              pc′ rewrite io | i-eq | g | r-eq = refl
              fb′ : current-frame (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs))
                  ≡ current-frame (falloc fs)
              fb′ rewrite io | i-eq | g | r-eq = refl
              rq′ : fret (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs) ≡ fret fs
              rq′ rewrite io | i-eq | g | r-eq = refl
              sq′ : saved-frames (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ saved-frames (falloc fs)
              sq′ rewrite io | i-eq | g | r-eq = refl
              mq′ : AllocState.marks (falloc (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) ≡ AllocState.marks (falloc fs)
              mq′ rewrite io | i-eq | g | r-eq = refl
      -- per cell, once the concrete read is in hand
      on-cell : ∀ loc (v : StoredValue FS) → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
              → readLoc (floc fs) loc ≡ just v → TagCell v
              → PtrB (block-size (falloc fs)) v
              → memory s (rreg s in1-reg + 0) ≡ just (CFC.enc-sv hv v)
              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                  (event-of (instr-ctrl (c-branch-tag-zero m)) fs
                    ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) (ctrl-of (instr-ctrl (c-branch-tag-zero m)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) M)
      on-cell loc .(SV-Tag k) i-eq g r-eq (tc-tag k) _ rd = go-fl loc k i-eq g r-eq rd (flat-find-label prog m) refl
      on-cell loc .(SV-Ptr (AtDynamic hl′)) i-eq g r-eq (tc-ptr hl′) pb rd = go-ptr loc hl′ i-eq g r-eq pb rd
      -- THE RESIDENCE DISPATCH: derive the concrete read per residence.
      go-loc : ∀ (loc : ValueLocation FS) (v : StoredValue FS)
             → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
             → readLoc (floc fs) loc ≡ just v → TagCell v → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
             → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                  (event-of (instr-ctrl (c-branch-tag-zero m)) fs
                    ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) (ctrl-of (instr-ctrl (c-branch-tag-zero m)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-branch-tag-zero m)) prog fs)) M)
      -- HEAP: the cell is written ⇒ mapped (`dom-written`), `heap-eq`
      -- relates it, and the address is the pointer's encoding.
      go-loc (AtDynamic hl) v i-eq r-eq tc g =
        on-cell (AtDynamic hl) v i-eq g r-eq tc
          (subst (PtrB? (block-size (falloc fs))) r-eq (pb-heap pbwf hl)) rd-heap
        where
          addr-val : rreg s in1-reg + 0 ≡ CFC.HeapView.haddr hv hl
          addr-val = trans (+-identityʳ (rreg s in1-reg))
                           (trans (CFC.FlatCorr.in1-eq dc (branch-tag-in1-ok prog fs m (inv-run wf) h ftq)) (cong (CFC.enc-sv hv) i-eq))
          rd-heap : memory s (rreg s in1-reg + 0) ≡ just (CFC.enc-sv hv v)
          rd-heap = trans (cong (memory s) addr-val)
                          (CFC.FlatCorr.heap-eq dc hl (CFC.inmem-0 hl (CFC.regs-off dc pbwf Input1 hl i-eq 0)) r-eq)
      -- STACK: the tag cell is a slot of a live window (the gate's outcome),
      -- read there (D454)
      go-loc (AtStack f k') v i-eq r-eq tc g =
        on-cell (AtStack f k') v i-eq g r-eq tc
          (subst (PtrB? (block-size (falloc fs))) r-eq (pb-stack pbwf f k'))
          (CFC.stack-read Input1 {branch-tag-in1-ok prog fs m (inv-run wf) h ftq} 0 f k' v dc i-eq g r-eq)

  -- (plan 0.165 C1) THE CONDITION'S ANSWER, on both machines: the abstract test (`reg-test`) and the machine's
  -- (`condM`) at the branch's polarity give one `t`.
  polB : Bool → Bool → Bool
  polB true  x = x
  polB false x = not x

  polar-just : ∀ z x → FlatMachine.polar {FS} z (just x) ≡ just (polB z x)
  polar-just true  x = refl
  polar-just false x = refl

  -- (an operand's word on the machine, as the arch reads it)
  opndM-at : ∀ {hv : HeapView} s x w → RSC.OpndAt hv s x w → opndM s x ≡ just (CFC.enc-sv hv w)
  opndM-at s (ro-reg r)  w e = cong just e
  opndM-at s (ro-at r k) w e = e
  opndM-at s (ro-lit k)  w e = cong just e

  ∧-l : ∀ {a b} → (a Data.Bool.Base.∧ b) ≡ true → a ≡ true
  ∧-l {true}  e = refl
  ∧-l {false} ()

  ∧-r : ∀ {a b} → (a Data.Bool.Base.∧ b) ≡ true → b ≡ true
  ∧-r {true}  e = e
  ∧-r {false} ()

  -- a comparison of two `Int` words, abstract
  cmp-abs : ∀ o g b (v : StoredValue FS) w a y → g ≡ true → b ≡ true → v ≡ SV-Lit fits-int a → w ≡ just (SV-Lit fits-int y)
          → SMC.ifRd g (SMC.cmpTest o (SMC.ifRd b (just v)) w) ≡ just (not (cmp-word (TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS)) o a y))
  cmp-abs o true true .(SV-Lit fits-int a) .(just (SV-Lit fits-int y)) a y refl refl refl refl = refl

  -- … and on the machine
  cmp-mach : ∀ o (ra : ℕ) (mo : Maybe ℕ) a y → ra ≡ a → mo ≡ just y
           → Data.Maybe.Base.map (λ w → not (cmp-word (TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS)) o ra w)) mo
             ≡ just (not (cmp-word (TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS)) o a y))
  cmp-mach o ra mo a y refl refl = refl

  -- a tag cell's answer, on both machines: 0 exactly at the tag 0 (a heap pointer is mapped, so nonzero)
  tag-nz : ∀ x → 0 < x → (x ≡ᵇ 0) ≡ false
  tag-nz (suc _) _ = refl

  tag-ans : ∀ {hv : HeapView} {prog fs s} → CompiledCorr hv prog fs s → ∀ u → TagCell u → PtrB (block-size (falloc fs)) u
          → Σ Bool (λ b → (FlatMachine.tag-test {FS} (just u) ≡ just b) × ((CFC.enc-sv hv u ≡ᵇ 0) ≡ b))
  tag-ans cc .(SV-Tag zero)          (tc-tag zero)    _ = true , refl , refl
  tag-ans cc .(SV-Tag (suc k))       (tc-tag (suc k)) _ = false , refl , refl
  tag-ans {hv} cc .(SV-Ptr (AtDynamic hl)) (tc-ptr hl) p = false , refl , tag-nz _ (CFC.HeapView.dom-pos hv (CFC.FlatCorr.dom-sized (dataCorr cc) hl p))

  -- … of a word in memory, both reads given
  mem-abs : ∀ g w (u : StoredValue FS) b → g ≡ true → w ≡ just u → FlatMachine.tag-test {FS} (just u) ≡ just b
          → SMC.ifRd g (FlatMachine.tag-test {FS} w) ≡ just b
  mem-abs .true .(just u) u b refl refl e = e

  mem-mach : ∀ (mo : Maybe ℕ) x b → mo ≡ just x → (x ≡ᵇ 0) ≡ b → Data.Maybe.Base.map (_≡ᵇ 0) mo ≡ just b
  mem-mach .(just x) x b refl e = cong just e

  cond-answer : ∀ {hv : HeapView} prog fs s c z m → CompiledCorr hv prog fs s → RunAt prog fs → halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m))
              → Σ Bool (λ t → (FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just t)
                              × (FlatMachine.polar {FS} z (condM s c) ≡ just t))
  cond-answer {hv} prog fs s (cd-cmp o r x) z m cc run h ftq =
    let W = branch-cmp-wf prog fs o r x z m run h ftq
        a = proj₁ (proj₂ (proj₂ W))
        y = proj₁ (proj₂ (proj₂ (proj₂ W)))
        ia = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ W))))
        oy = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ W))))
        q = not (cmp-word (TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS)) o a y)
        ra = trans (CFC.reg-eq (dataCorr cc) r {CFC.reg-rd-valid regs-real (floc fs) r (proj₁ (proj₂ W))}) (cong (CFC.enc-sv hv) ia)
        oat = RSC.opnd-at (dataCorr cc) regs-real (CFC.regs-off (dataCorr cc) (run-ptr-bounds prog fs run)) (x ∷ []) 0 x (SV-Lit fits-int y) (∧-l (proj₁ W)) refl oy
    in polB z q
     , trans (cong (FlatMachine.polar {FS} z)
                   (cmp-abs o _ _ (readReg (regs (floc fs)) r) (opndWord (floc fs) x) a y (proj₁ W) (proj₁ (proj₂ W)) ia oy))
             (polar-just z q)
     , trans (cong (FlatMachine.polar {FS} z) (cmp-mach o _ (opndM s x) a y ra (opndM-at s x (SV-Lit fits-int y) oat)))
             (polar-just z q)
  -- (plan 0.159 C13) the word in memory
  cond-answer {hv} prog fs s (cd-mem r k) z m cc run h ftq =
    let W = branch-mem-wf prog fs r k z m run h ftq
        u = proj₁ (proj₂ W)
        oy = proj₁ (proj₂ (proj₂ W))
        pb = subst (PtrB? (block-size (falloc fs))) oy
               (pb-word-at (block-size (falloc fs)) (floc fs) r k (run-ptr-bounds prog fs run))
        A = tag-ans cc u (proj₂ (proj₂ (proj₂ W))) pb
        oat = RSC.opnd-at (dataCorr cc) regs-real (CFC.regs-off (dataCorr cc) (run-ptr-bounds prog fs run)) (ro-at r k ∷ []) 0 (ro-at r k) u (proj₁ W) refl oy
    in polB z (proj₁ A)
     , trans (cong (FlatMachine.polar {FS} z) (mem-abs _ (opndWord (floc fs) (ro-at r k)) u (proj₁ A) (proj₁ W) oy (proj₁ (proj₂ A))))
             (polar-just z (proj₁ A))
     , trans (cong (FlatMachine.polar {FS} z) (mem-mach (opndM s (ro-at r k)) _ (proj₁ A) (opndM-at {hv} s (ro-at r k) u oat) (proj₂ (proj₂ A))))
             (polar-just z (proj₁ A))
  -- (decision B) the compare with 0: the compare-and-branch's at the literal, its gate the literal's (none)
  cond-answer {hv} prog fs s (cd-zf r) z m cc run h ftq =
    let W = branch-zf-wf prog fs r z m run h ftq
        a = proj₁ (proj₂ W)
        y = proj₁ (proj₂ (proj₂ W))
        ia = proj₁ (proj₂ (proj₂ (proj₂ W)))
        oy = proj₂ (proj₂ (proj₂ (proj₂ W)))
        q = not (cmp-word (TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS)) c-eq a y)
        ra = trans (CFC.reg-eq (dataCorr cc) r {CFC.reg-rd-valid regs-real (floc fs) r (proj₁ W)}) (cong (CFC.enc-sv hv) ia)
        oat = RSC.opnd-at (dataCorr cc) regs-real (CFC.regs-off (dataCorr cc) (run-ptr-bounds prog fs run)) (ro-lit 0 ∷ []) 0 (ro-lit 0) (SV-Lit fits-int y) refl refl oy
    in polB z q
     , trans (cong (FlatMachine.polar {FS} z)
                   (cmp-abs c-eq true _ (readReg (regs (floc fs)) r) (opndWord (floc fs) (ro-lit 0)) a y refl (proj₁ W) ia oy))
             (polar-just z q)
     , trans (cong (FlatMachine.polar {FS} z) (cmp-mach c-eq _ (opndM s (ro-lit 0)) a y ra (opndM-at {hv} s (ro-lit 0) (SV-Lit fits-int y) oat)))
             (polar-just z q)
  cond-answer {hv} prog fs s (cd-tag r) z m cc run h ftq = polB z b , a-eq , w-eq
    where
      dc = dataCorr cc
      wits = branch-reg-wf prog fs r z m run h ftq
      v = readReg (regs (floc fs)) r
      pb : PtrB (block-size (falloc fs)) v
      pb = PBInv.pb-regs (run-ptr-bounds prog fs run) r
      w-enc : rreg s (RegRoles.areg roles r) ≡ CFC.enc-sv hv v
      w-enc = CFC.reg-eq dc r {CFC.reg-rd-valid regs-real (floc fs) r (proj₁ wits)}
      A = tag-ans cc v (proj₂ wits) pb
      b = proj₁ A
      a-eq : FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-tag r)) ≡ just (polB z b)
      a-eq = trans (cong (FlatMachine.polar {FS} z) (trans (cong (λ q → ifRd q (FlatMachine.tag-test {FS} (just v))) (proj₁ wits)) (proj₁ (proj₂ A)))) (polar-just z b)
      w-eq : FlatMachine.polar {FS} z (just (rreg s (RegRoles.areg roles r) ≡ᵇ 0)) ≡ just (polB z b)
      w-eq = trans (cong (λ x → FlatMachine.polar {FS} z (just (x ≡ᵇ 0))) w-enc) (trans (cong (λ q → FlatMachine.polar {FS} z (just q)) (proj₂ (proj₂ A))) (polar-just z b))

  -- ★ (the other tree walks W4) A `c-push-at`'s CELL, on both machines: read past the frame gate (`reg-test`'s
  -- `cd-mem`, as a memory branch's), its word a null (0 on the machine, not pushed) or one pushed (not 0)
  push-at-view : ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s → RunAt prog fs → halted (floc fs) ≡ false
               → fetch prog (fpc fs) ≡ just (instr-ctrl (c-push-at r k))
               → PushAt hv prog fs s r k
  push-at-view {hv} prog fs s r k cc run h ftq =
    go (FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-mem r k)) refl (opndWord (floc fs) (ro-at r k)) refl
       (step-ok prog fs (instr-ctrl (c-push-at r k)) run h ftq)
    where
      g = FlatMachine.opnds-gated {FS} (falloc fs) (floc fs) (ro-at r k ∷ [])
      split : ∀ g′ (m : Maybe Bool) {b} → SMC.ifRd g′ m ≡ just b → (g′ ≡ true) × (m ≡ just b)
      split true  m e = refl , e
      split false m ()
      no-word : ∀ g′ {b} → SMC.ifRd g′ (FlatMachine.tag-test {FS} nothing) ≡ just b → ⊥
      no-word true  ()
      no-word false ()
      tc-of : ∀ u {b} → FlatMachine.tag-test {FS} (just u) ≡ just b → TagCell u
      tc-of (SV-Tag n)               _ = tc-tag n
      tc-of (SV-Ptr (AtDynamic hl))  _ = tc-ptr hl
      tc-of (SV-Ptr (AtStack _ _))   ()
      tc-of (SV-Lit _ _)             ()
      tc-of (SV-Code _)              ()
      fin : ∀ u b → opndWord (floc fs) (ro-at r k) ≡ just u → opndM s (ro-at r k) ≡ just (CFC.enc-sv hv u)
          → (CFC.enc-sv hv u ≡ᵇ 0) ≡ b → FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-mem r k) ≡ just b
          → PushAt hv prog fs s r k
      fin u true  ew om z et =
        pa-null (trans om (cong just (Data.Nat.Properties.≡ᵇ⇒≡ (CFC.enc-sv hv u) 0 (subst Data.Bool.Base.T (sym z) tt))))
                (cong (λ t → FlatMachine.push-if {FS} t (opndWord (floc fs) (ro-at r k)) fs) et)
      fin u false ew om z et =
        pa-word u om z (trans (cong (λ t → FlatMachine.push-if {FS} t (opndWord (floc fs) (ro-at r k)) fs) et)
                              (cong (λ w → FlatMachine.push-if {FS} (just false) w fs) ew))
      go : ∀ t → FlatMachine.reg-test {FS} (falloc fs) (floc fs) (cd-mem r k) ≡ t → ∀ w → opndWord (floc fs) (ro-at r k) ≡ w
         → LocState.faulted (floc (FlatMachine.push-if {FS} t w fs)) ≡ false → PushAt hv prog fs s r k
      go nothing  et w        ew ()
      go (just b) et nothing  ew _ = ⊥-elim (no-word g (subst (λ w → SMC.ifRd g (FlatMachine.tag-test {FS} w) ≡ just b) ew et))
      go (just b) et (just u) ew _ = fin u b ew om (trans (proj₂ (proj₂ A)) b′≡b) et
        where
          S = split g (FlatMachine.tag-test {FS} (just u)) (subst (λ w → SMC.ifRd g (FlatMachine.tag-test {FS} w) ≡ just b) ew et)
          tc = tc-of u (proj₂ S)
          pb = subst (PtrB? (block-size (falloc fs))) ew (pb-word-at (block-size (falloc fs)) (floc fs) r k (run-ptr-bounds prog fs run))
          oat = RSC.opnd-at (dataCorr cc) regs-real (CFC.regs-off (dataCorr cc) (run-ptr-bounds prog fs run)) (ro-at r k ∷ []) 0 (ro-at r k) u
                  (proj₁ S) refl ew
          om = opndM-at {hv} s (ro-at r k) u oat
          A = tag-ans cc u tc pb
          b′≡b : proj₁ A ≡ b
          b′≡b = Data.Maybe.Properties.just-injective (trans (sym (proj₁ (proj₂ A))) (proj₂ S))

  -- (decision 3) a comparison's machine words are words of the target: the store invariant's (D397)
  -- a register SigOp past its gate writes one of the target's registers
  gate-dst : ∀ fs {A B} (si : SigOpInfo A B) as d g → ZfWriter (instr-reg-op (r-sigop si as d)) (Gp g)
           → FlatMachine.gate-ok {FS} (instr-reg-op (r-sigop si as d)) (floc fs) (falloc fs) ≡ true → regIn FS (Gp g) ≡ true
  gate-dst fs si as .(Gp g) .g (zw .si .as g e) gk =
    ∧-fst (regIn FS (Gp g)) (∧-snd (FlatMachine.present {FS} (SMC.decodeM (SigOpInfo.baseA si) (SMC.opndWords (floc fs) as))) (∧-snd (FlatMachine.opnds-gated {FS} (falloc fs) (floc fs) as) gk))
    where
      ∧-fst : ∀ a {b} → (a Data.Bool.Base.∧ b) ≡ true → a ≡ true
      ∧-fst true  _ = refl
      ∧-fst false ()
      ∧-snd : ∀ a {b} → (a Data.Bool.Base.∧ b) ≡ true → b ≡ true
      ∧-snd true  e = e
      ∧-snd false ()

  -- (decision B) …and the flags at a compare with 0: the run's (`FlagsAt`)
  cond-flags : ∀ prog fs s c z m → RunAt prog fs → FlagsAt prog fs s → halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m)) → CondF zf-ok s c
  cond-flags prog fs s (cd-tag r)     z m run zfl h ftq = tt
  cond-flags prog fs s (cd-mem r k)   z m run zfl h ftq = tt
  cond-flags prog fs s (cd-cmp o r x) z m run zfl h ftq = tt
  cond-flags prog fs s (cd-zf r)      z m run zfl h ftq =
    let (g , r≡ , k) = at-branch prog fs r z m run ftq
    in subst (λ x → zf-ok s (RegRoles.areg roles x)) (sym r≡)
         (zfl h _ g (subst (λ x → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-zf x) z m))) r≡ ftq) (rd-br g z m) k .proj₂)

  cond-words : ∀ {hv : HeapView} prog fs s c z m → CompiledCorr hv prog fs s → RunAt prog fs → FlatWF fs → halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m)) → CondW s c
  cond-words {hv} prog fs s (cd-tag r) z m cc run fw h ftq = tt
  cond-words {hv} prog fs s (cd-mem r k) z m cc run fw h ftq = tt
  cond-words {hv} prog fs s (cd-zf r) z m cc run fw h ftq = tt
  cond-words {hv} prog fs s (cd-cmp o r x) z m cc run fw h ftq =
    let W = branch-cmp-wf prog fs o r x z m run h ftq
        a = proj₁ (proj₂ (proj₂ W))
        y = proj₁ (proj₂ (proj₂ (proj₂ W)))
        ia = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ W))))
        oy = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ W))))
        ra = trans (CFC.reg-eq (dataCorr cc) r {CFC.reg-rd-valid regs-real (floc fs) r (proj₁ (proj₂ W))}) (cong (CFC.enc-sv hv) ia)
        oat = RSC.opnd-at (dataCorr cc) regs-real (CFC.regs-off (dataCorr cc) (run-ptr-bounds prog fs run)) (x ∷ []) 0 x (SV-Lit fits-int y) (∧-l (proj₁ W)) refl oy
        oM = opndM-at s x (SV-Lit fits-int y) oat
        aB = subst (sv-below (next-heap-ref (falloc fs))) ia (wf-regs fw r)
        yB = subst (svm-below (next-heap-ref (falloc fs))) oy (opnd-below (floc fs) x fw)
    in subst (_< Once.SigOp.Words.IM (Once.CCC.FrameSemantics.fs-numerics FS)) (sym ra) aB
     , (λ w e → subst (_< Once.SigOp.Words.IM (Once.CCC.FrameSemantics.fs-numerics FS)) (Data.Maybe.Properties.just-injective (trans (sym oM) e)) yB)
     , ∧-r (proj₁ W)

  -- D641: THE REGISTER BRANCH. Its register passed the check and holds a tag
  -- cell (`branch-reg-wf`); the machine's register is its encoding (`reg-eq`),
  -- 0 exactly at the tag 0 (a heap pointer is mapped, so nonzero). So both
  -- machines answer alike (`t`), and the step is the arch's `bs-c-branch-reg`;
  -- taken to a missing label, both halt (`st-c-branch-reg`).
  reg-branch-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                      prog fs s c z m → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
                  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m)) → RegsAt hv prog fs s
                  → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                        (event-of (instr-ctrl (c-branch-reg c z m)) fs
                          ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-branch-reg c z m)) prog fs)) (ctrl-of (instr-ctrl (c-branch-reg c z m)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-branch-reg c z m)) prog fs)) M)
  reg-branch-step O {hv} n IH ev env prog fs s c z m cc bg wf h ftq zfl =
    on-answer (proj₁ A) (proj₁ (proj₂ A)) (proj₂ (proj₂ A)) (flat-find-label prog m) refl
    where
      I = instr-ctrl (c-branch-reg c z m)
      A = cond-answer prog fs s c z m cc (inv-run wf) h ftq
      on-answer : ∀ t → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) c) ≡ just t
                → FlatMachine.polar {FS} z (condM s c) ≡ just t
                → ∀ (mj : Maybe ℕ) → flat-find-label prog m ≡ mj
                → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                      (event-of I fs ▹ flat-events n prog (flat-exec-instr I prog fs)) (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) M)
      on-answer true ae we (just j) fl =
        ccc-step-bs {hv} n IH ev env prog fs s I
          (bs-c-branch-reg bss prog fs s c z m true cc h ftq ae we (cond-words prog fs s c z m cc (inv-run wf) (inv-wf wf) h ftq) (cond-flags prog fs s c z m (inv-run wf) (proj₁ zfl) h ftq) (λ _ → j , fl))
          (λ cc′ → InvOps.o-label O bg (inv-run wf) ftq refl fl (λ _ _ _ x → proj₁ x j fl) refl refl refl (cong fpc post) (cong (λ f → FrameSemantics.frame-base FS (current-frame (falloc f))) post)
                     (cong fret post) (cong (λ f → saved-frames (falloc f)) post) (cong (λ f → AllocState.marks (falloc f)) post))
          wf ftq h refl tt tt (subst (λ f → halted (floc f) ≡ false) (sym post) h)
        where post : flat-exec-instr I prog fs ≡ record fs { fpc = j }
              post = trans (cong (λ q → FlatMachine.do-branch-test {FS} q m prog fs) ae) (cong (λ q → FlatMachine.do-jump {FS} q fs) fl)
      on-answer false ae we mj fl =
        ccc-step-bs {hv} n IH ev env prog fs s I
          (bs-c-branch-reg bss prog fs s c z m false cc h ftq ae we (cond-words prog fs s c z m cc (inv-run wf) (inv-wf wf) h ftq) (cond-flags prog fs s c z m (inv-run wf) (proj₁ zfl) h ftq) (λ ()))
          (λ _ → InvOps.o-plain O bg ftq refl refl refl (λ _ _ _ → proj₂) refl (cong fpc post) (cong (λ f → FrameSemantics.frame-base FS (current-frame (falloc f))) post)
                   (cong fret post) (cong (λ f → saved-frames (falloc f)) post) (cong (λ f → AllocState.marks (falloc f)) post))
          wf ftq h refl tt tt (subst (λ f → halted (floc f) ≡ false) (sym post) h)
        where post : flat-exec-instr I prog fs ≡ record fs { fpc = suc (fpc fs) }
              post = cong (λ q → FlatMachine.do-branch-test {FS} q m prog fs) ae
      on-answer true ae we nothing fl =
        agree-eq (stuck-result ev env (LocState.ev-log (floc fs)) n prog fs s I hpost (left-post I prog fs tt wf) refl
          (st-c-branch-reg sts ev env prog fs s c z m cc h ftq we (cond-words prog fs s c z m cc (inv-run wf) (inv-wf wf) h ftq) (cond-flags prog fs s c z m (inv-run wf) (proj₁ zfl) h ftq) fl))
        where hpost : halted (floc (flat-exec-instr I prog fs)) ≡ true
              hpost = cong (λ f → halted (floc f)) (trans (cong (λ q → FlatMachine.do-branch-test {FS} q m prog fs) ae) (cong (λ q → FlatMachine.do-jump {FS} q fs) fl))

  -- plan 0.108: `out-nz` — its block-step, at the word the shape discipline
  -- guarantees is in Output (`out-nz-output-word`).
  out-nz-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                  prog fs s → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just (instr-reg-op out-nz)
              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                    (event-of (instr-reg-op out-nz) fs
                      ▹ flat-events n prog (flat-exec-instr (instr-reg-op out-nz) prog fs)) (ctrl-of (instr-reg-op out-nz) + flat-ctrls n prog (flat-exec-instr (instr-reg-op out-nz) prog fs)) M)
  out-nz-step {Inv} O {hv} n IH ev env prog fs s cc bg wf h ftq =
    ccc-step-bs {hv} n IH ev env prog fs s (instr-reg-op out-nz)
      (bs-out-nz bss prog fs s (proj₁ wd) cc h ftq (proj₂ wd) (out-nz-out-ok prog fs (inv-run wf) h ftq)
                 rng) (λ _ → bg′) wf ftq h refl tt tt hpost
    where wd = out-nz-output-word prog fs (inv-run wf) h ftq
          -- (D769: `Output` written; D773: a word — the step's check)
          oo = out-nz-out-ok prog fs (inv-run wf) h ftq
          on = cong (λ v → FlatMachine.do-nz {FS} v fs) (proj₂ wd)
          rng : rreg s out-reg < modulus
          rng = subst₂ _<_ (sym (trans (CFC.FlatCorr.out-eq (dataCorr cc) (nz-out (LocState.regs (floc fs)) oo)) (cong (CFC.enc-sv hv) (proj₂ wd)))) mod-eq
                  (Data.Nat.Properties.<ᵇ⇒< _ _ (subst Data.Bool.Base.T (sym (trans (cong sv-word (sym (proj₂ wd))) (nz-sv (LocState.regs (floc fs)) oo))) tt))
          hpost : halted (floc (flat-exec-instr (instr-reg-op out-nz) prog fs)) ≡ false
          hpost = trans (cong (λ f → halted (floc f)) (trans on (FlatMachine.straight-pass {FS} (instr-reg-op out-nz) fs oo))) h
          -- on an `Int` it is the straight-line step
          bg′ : Inv hv prog (flat-exec-instr (instr-reg-op out-nz) prog fs)
          bg′ = subst (Inv hv prog) (sym on) (InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl)

  -- MEMORY load-indirect (D073: every route is a theorem now). The load-site
  -- discipline (`load-indirect-target-wf`) hands the pointer + dynamic
  -- in-bounds witnesses; a WRITTEN cell is the PROVEN block-step, and an EMPTY
  -- cell is unreachable: reading one faults, and the run never faults
  -- (`RunWF.heap-load-written`, plan 0.123 A.4 step 4).

  -- MEMORY load-indirect-suc: as load-indirect but the SECOND cell (sucHL hl).

  -- plan 0.159 R4 (D530): a move past its register check halts where the plain move does
  load-halt : ∀ src r fs → AbstractExec.load-ok? {FS} src r (floc fs) ≡ true
            → halted (AbstractExec.load-src {FS} src r (floc fs) (falloc fs)) ≡ false
            → halted (floc (straight-go (instr-load src r) fs)) ≡ false
  load-halt src r fs ok e = subst (λ t → halted (floc t) ≡ false) (sym (load-go src r fs ok)) e

  store-halt : ∀ r p fs → AbstractExec.store-ok? {FS} r p (floc fs) ≡ true
             → halted (AbstractExec.store-place {FS} r p (floc fs) (falloc fs)) ≡ false
             → halted (floc (straight-go (instr-store r p) fs)) ≡ false
  store-halt r p fs ok e = subst (λ t → halted (floc t) ≡ false) (sym (store-go r p fs ok)) e

  -- STACK slot load (D527: into any register): J-bridge on the slot's abstract value.
  -- `just w` ⇒ the PROVEN `bs-load-slot` ⇒ ccc-step-bs; an empty slot is unreachable.
  load-slot-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                          prog fs s (r : AbstractReg) slot → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
                      → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-slot slot)) r) → RegsAt hv prog fs s
                      → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                            (event-of (instr-load (s-word (p-slot slot)) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs)) (ctrl-of (instr-load (s-word (p-slot slot)) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs)) M)
  load-slot-step O {hv} n IH ev env prog fs s r slot cc bg wf h ftq fl =
    go-mem (stackMem (floc fs) (current-frame (falloc fs)) slot) refl
    where go-mem : ∀ (mw : Maybe (StoredValue FS)) → stackMem (floc fs) (current-frame (falloc fs)) slot ≡ mw
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of (instr-load (s-word (p-slot slot)) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs)) (ctrl-of (instr-load (s-word (p-slot slot)) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs)) M)
          go-mem (just w) st-eq =
            ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-word (p-slot slot)) r)
              (bs-load-slot bss prog fs s r slot w cc h ftq (slot-read-in-frame prog fs slot _ (inv-run wf) h ftq refl) st-eq regs-real ok) {cp = cc , proj₂ fl}
              (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
            where sg = slot-go (instr-load (s-word (p-slot slot)) r) prog fs refl (slot-read-in-frame prog fs slot _ (inv-run wf) h ftq refl)
                  ok = load-regs prog fs (s-word (p-slot slot)) r (inv-run wf) h ftq sg
                  hgo′ : halted (AbstractExec.load-src {FS} (s-word (p-slot slot)) r (floc fs) (falloc fs)) ≡ false
                  hgo′ rewrite st-eq = h
                  hgo : halted (floc (straight-go (instr-load (s-word (p-slot slot)) r) fs)) ≡ false
                  hgo = load-halt (s-word (p-slot slot)) r fs ok hgo′
                  hpost : halted (floc (flat-exec-instr (instr-load (s-word (p-slot slot)) r) prog fs)) ≡ false
                  hpost = subst (λ t → halted (floc t) ≡ false)
                            (sym (slot-go (instr-load (s-word (p-slot slot)) r) prog fs refl (slot-read-in-frame prog fs slot _ (inv-run wf) h ftq refl))) hgo
          go-mem nothing st-eq =
            -- UNREACHABLE (Plan 0.54 rung D, D367): reading an unwritten slot
            -- FAULTS, and the program's run never faults (`slot-read-written`)
            -- — which is what the old bidirectional `Window` used to paper
            -- over by declaring the concrete cell unmapped as well.
            ⊥-elim (slot-read-written prog fs slot (instr-load (s-word (p-slot slot)) r) (inv-run wf) h ftq sr-load st-eq)


  -- MEMORY store-indirect: case the Output-target pointer. A live dynamic pointer ⇒ the
  -- PROVEN block-step-store-indirect (HDom from dom-sized ∘ store-indirect-inbounds; the writeLoc↔heap
  -- guard from store-indirect-guard) ⇒ ccc-step-bs. Bad shapes ⇒ store-indirect-bad.

  -- MEMORY store-indirect-suc: as store-indirect but the SECOND cell (sucHL hl).

  -- plan 0.123 B.4 α: MEMORY load-at k. The site hands a pointer (anything else
  -- faults); a stack one is refuted (`StackPtrWF`); a heap one reads a WRITTEN
  -- cell (`heap-load-at-written`), so a mapped one (`dom-written`).
  load-at-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                   prog fs s (r′ r : AbstractReg) (k : ℕ) → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
               → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r) → RegsAt hv prog fs s
               → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                     (event-of (instr-load (s-word (p-at r′ k)) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) (ctrl-of (instr-load (s-word (p-at r′ k)) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) M)
  load-at-step O {hv} n IH ev env prog fs s r′ r k cc bg wf h ftq fl =
    go-loc (proj₁ wits) (proj₂ wits)
    where wits = load-at-target-ptr prog fs r′ r k (inv-run wf) h ftq
          ok = load-regs prog fs (s-word (p-at r′ k)) r (inv-run wf) h ftq refl
          go-mem : ∀ hl → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
                 → ∀ (mw : Maybe (StoredValue FS)) → heapMem (floc fs) (offsetHL hl k) ≡ mw
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of (instr-load (s-word (p-at r′ k)) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) (ctrl-of (instr-load (s-word (p-at r′ k)) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) M)
          go-mem hl i-eq (just w) h-eq =
            ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-word (p-at r′ k)) r)
              (bs-load-at bss prog fs s r′ r k hl w cc h ftq i-eq
                 (CFC.FlatCorr.dom-written (dataCorr cc) (offsetHL hl k) h-eq)
                 (CFC.regs-off (dataCorr cc) (run-ptr-bounds prog fs (inv-run wf)) r′ hl i-eq k) h-eq regs-real ok) {cp = cc , proj₂ fl}
              (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
            where hp′ : halted (AbstractExec.load-src {FS} (s-word (p-at r′ k)) r (floc fs) (falloc fs)) ≡ false
                  hp′ rewrite i-eq | h-eq = h
                  hpost : halted (floc (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) ≡ false
                  hpost = load-halt (s-word (p-at r′ k)) r fs ok hp′
          go-mem hl i-eq nothing h-eq =
            ⊥-elim (heap-load-at-written prog fs r′ r k hl (inv-run wf) h ftq i-eq h-eq)
          go-stk : ∀ f j → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
                 → ExecFinal.frame-gate {FS} (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
                 → ∀ (mw : Maybe (StoredValue FS)) → LocState.stackMem (floc fs) f (k + j) ≡ mw
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of (instr-load (s-word (p-at r′ k)) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) (ctrl-of (instr-load (s-word (p-at r′ k)) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) M)
          go-loc : ∀ (loc : ValueLocation FS) → readReg (regs (floc fs)) r′ ≡ SV-Ptr loc
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of (instr-load (s-word (p-at r′ k)) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) (ctrl-of (instr-load (s-word (p-at r′ k)) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) M)
          go-loc (AtDynamic hl) i-eq = go-mem hl i-eq (heapMem (floc fs) (offsetHL hl k)) refl
          -- D454: a STACK pointer — the slot of a live window, written
          go-loc (AtStack f j)  i-eq = go-stk f j i-eq (load-at-gate prog fs r′ r k (AtStack f j) (inv-run wf) h ftq i-eq)
                                               (LocState.stackMem (floc fs) f (k + j)) refl
          go-stk f j i-eq g (just w) h-eq =
            ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-word (p-at r′ k)) r)
              (bs-load-at-stack bss prog fs s r′ r k f j w cc h ftq i-eq g h-eq regs-real ok) {cp = cc , proj₂ fl}
              (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
            where hp′ : halted (AbstractExec.load-src {FS} (s-word (p-at r′ k)) r (floc fs) (falloc fs)) ≡ false
                  hp′ rewrite i-eq | ExecFinal.stack-gate-true {FS} _ (AtStack f j) g | h-eq = h
                  hpost : halted (floc (flat-exec-instr (instr-load (s-word (p-at r′ k)) r) prog fs)) ≡ false
                  hpost = load-halt (s-word (p-at r′ k)) r fs ok hp′
          go-stk f j i-eq g nothing h-eq =
            ⊥-elim (stack-load-at-written prog fs r′ r k f j (inv-run wf) h ftq i-eq g h-eq)

  -- plan 0.123 B.4 α: addr-at k. The address is a cell of its block (D385), so
  -- a mapped one (`dom-sized`); the arch writes it to the Output role.
  addr-at-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                   prog fs s (r′ r : AbstractReg) (k : ℕ) → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
               → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r) → RegsAt hv prog fs s
               → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                     (event-of (instr-load (s-addr-at r′ k) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-addr-at r′ k) r) prog fs)) (ctrl-of (instr-load (s-addr-at r′ k) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-addr-at r′ k) r) prog fs)) M)
  addr-at-step O {hv} n IH ev env prog fs s r′ r k cc bg wf h ftq fl =
    go-loc (proj₁ wits) (proj₂ wits)
    where wits = addr-at-target-ptr prog fs r′ r k (inv-run wf) h ftq
          ok = load-regs prog fs (s-addr-at r′ k) r (inv-run wf) h ftq refl
          go-loc : ∀ (loc : ValueLocation FS) → readReg (regs (floc fs)) r′ ≡ SV-Ptr loc
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of (instr-load (s-addr-at r′ k) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-addr-at r′ k) r) prog fs)) (ctrl-of (instr-load (s-addr-at r′ k) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-addr-at r′ k) r) prog fs)) M)
          go-loc (AtDynamic hl) i-eq =
            ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-addr-at r′ k) r)
              (bs-addr-at bss prog fs s r′ r k hl cc h ftq i-eq
                 (CFC.FlatCorr.dom-sized (dataCorr cc) (offsetHL hl k) (addr-at-inbounds prog fs r′ r k hl (inv-run wf) h ftq i-eq))
                 ib (inv-run wf) regs-real ok) {cp = cc , proj₂ fl}
              (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
            where ib = addr-at-in-block prog fs r′ r k hl (inv-run wf) h ftq i-eq
                  hp′ : halted (AbstractExec.load-src {FS} (s-addr-at r′ k) r (floc fs) (falloc fs)) ≡ false
                  hp′ rewrite i-eq | ib = h
                  hpost : halted (floc (flat-exec-instr (instr-load (s-addr-at r′ k) r) prog fs)) ≡ false
                  hpost = load-halt (s-addr-at r′ k) r fs ok hp′
          -- D454: an offset ADDRESS is a heap block's only
          go-loc (AtStack f j)  i-eq =
            ⊥-elim (addr-at-not-stack prog fs r′ r k f j (inv-run wf) h ftq i-eq)

  -- plan 0.123 B.4 α: MEMORY store-at k. A heap pointer's offset cell is OF ITS
  -- BLOCK (D385: anything else faults), so mapped (`dom-sized`).
  store-at-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                    prog fs s (r′ r : AbstractReg) (k : ℕ) → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
                → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k)) → RegsAt hv prog fs s
                → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                      (event-of (instr-store r (p-at r′ k)) fs ▹ flat-events n prog (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) (ctrl-of (instr-store r (p-at r′ k)) + flat-ctrls n prog (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) M)
  store-at-step O {hv} n IH ev env prog fs s r′ r k cc bg wf h ftq fl =
    go-loc (proj₁ wits) (proj₂ wits)
    where wits = store-at-target-ptr prog fs r′ r k (inv-run wf) h ftq
          ok = store-regs prog fs r (p-at r′ k) (inv-run wf) h ftq refl
          go-loc : ∀ (loc : ValueLocation FS) → readReg (regs (floc fs)) r′ ≡ SV-Ptr loc
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of (instr-store r (p-at r′ k)) fs ▹ flat-events n prog (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) (ctrl-of (instr-store r (p-at r′ k)) + flat-ctrls n prog (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) M)
          go-loc (AtDynamic hl) i-eq =
            ccc-step-bs {hv} n IH ev env prog fs s (instr-store r (p-at r′ k)) B
              {λ gz qz kz → let z = proj₁ fl h _ gz ftq (rd-keep qz) kz
                     in proj₁ z , bs-store-zf bss prog fs s r (p-at r′ k) gz cc h ftq (proj₁ B) (proj₁ (proj₂ B)) (proj₂ z)} {cp = cc , proj₂ fl}
              (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
            where ib = store-at-in-block prog fs r′ r k hl (inv-run wf) h ftq i-eq
                  B  = bs-store-at bss prog fs s r r′ k hl cc h ftq i-eq
                         (CFC.FlatCorr.dom-sized (dataCorr cc) (offsetHL hl k) (store-at-inbounds prog fs r′ r k hl (inv-run wf) h ftq i-eq))
                         (CFC.regs-off (dataCorr cc) (run-ptr-bounds prog fs (inv-run wf)) r′ hl i-eq k)
                         ib (store-guard fs r (offsetHL hl k)) regs-real ok
                  hp′ : halted (AbstractExec.store-place {FS} r (p-at r′ k) (floc fs) (falloc fs)) ≡ false
                  hp′ rewrite i-eq | ib = trans (writeLoc-halted (floc fs) (AtDynamic (offsetHL hl k)) (readReg (regs (floc fs)) r)) h
                  hpost : halted (floc (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) ≡ false
                  hpost = store-halt r (p-at r′ k) fs ok hp′
          -- D454: a STACK pointer — the slot of a live window
          go-loc (AtStack f j)  i-eq =
            ccc-step-bs {hv} n IH ev env prog fs s (instr-store r (p-at r′ k)) B
              {λ gz qz kz → let z = proj₁ fl h _ gz ftq (rd-keep qz) kz
                     in proj₁ z , bs-store-zf bss prog fs s r (p-at r′ k) gz cc h ftq (proj₁ B) (proj₁ (proj₂ B)) (proj₂ z)} {cp = cc , proj₂ fl}
              (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
            where gt = store-at-gate prog fs r′ r k (AtStack f j) (inv-run wf) h ftq i-eq
                  B  = bs-store-at-stack bss prog fs s r r′ k f j cc h ftq i-eq gt regs-real ok
                  hp′ : halted (AbstractExec.store-place {FS} r (p-at r′ k) (floc fs) (falloc fs)) ≡ false
                  hp′ rewrite i-eq | ExecFinal.stack-gate-true {FS} _ (AtStack f j) gt
                    = trans (writeLoc-halted (floc fs) (AtStack f (k + j)) (readReg (regs (floc fs)) r)) h
                  hpost : halted (floc (flat-exec-instr (instr-store r (p-at r′ k)) prog fs)) ≡ false
                  hpost = store-halt r (p-at r′ k) fs ok hp′

  -- EXTERNAL SIGOP engine: run-events-external EMITS `ev lbl s` then continues past the
  -- call (sigop-run-external, PROVEN); the external contract pins `ev ≡ event-of` and the
  -- ret-past state; recurse via events-agree. The only residual is external-sigop-contract
  -- (the honest per-target observable obligation). Emits AND Halts share this — for Halts
  -- the flat post-state is halted and both tails run to [] (events-agree's halted case).
  -- (plan 0.159 step 4a) …at any invariant: given the callee's room, and the invariant past the call
  sigop-external : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                     prog fs s {A B} (si : SigOpInfo A B) → CompiledCorr hv prog fs s
                 → CFC.HeapView.hfront hv + slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ rreg s sp-reg
                 → Inv hv prog (flat-exec-instr (instr-sigop si) prog fs) → FlatInv ev env prog fs → halted (floc fs) ≡ false
                 → fetch prog (fpc fs) ≡ just (instr-sigop si) → External (sem si)
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of (instr-sigop si) fs ▹ flat-events n prog (flat-exec-instr (instr-sigop si) prog fs)) (ctrl-of (instr-sigop si) + flat-ctrls n prog (flat-exec-instr (instr-sigop si) prog fs)) M)
  sigop-external {hv = hv} n IH ev env prog fs s si cc rm past wf h ftq ext = M′ , goal
    where contract = external-sigop-contract ev env prog fs s si (inv-run wf) (inv-ev wf) (inv-env wf) ext cc ftq rm h
          lbl = once-symbol-path (SigOpInfo.name si)
          -- plan 0.111 S2.1 (D769): the call is past the moves (`ext-pre`)
          s₁ = ext-pre si s
          fs′ = flat-exec-instr (instr-sigop si) prog fs
          -- plan 0.111 S3b: the callee left the run in the program (recurse), or
          -- out of memory (the binary's run ends `exhausted`, after the event)
          after : ∀ r → Data.Maybe.Relation.Unary.All.All (CompiledCorr hv prog fs′) r
                → Σ ℕ (λ M → AgreeAt (RT.run-events-ret ev env (LocState.ev-log (floc fs′)) M (compile-trace prog) r)
                                     (flat-events n prog fs′) (flat-ctrls n prog fs′) M)
          after (just s′) (Data.Maybe.Relation.Unary.All.just cc′) =
            IH ev env prog fs′ s′ cc′ past (flat-inv-step (instr-sigop si) prog fs ftq h tt wf)
               (regs-post {hv} prog fs (instr-sigop si) s′ (inv-run wf) ftq tt tt)
          after nothing _ = zero , inj₂ (refl , proj₁ (flat-events n prog fs′) , refl)
          rec = after (ret-call (LocState.ev-log (floc fs)) lbl s₁) (proj₂ (proj₂ contract))
          M′ = length (ext-setup si) + suc (proj₁ rec)
          -- plan 0.105: both logs grow by the call's event — the flat one by
          -- definition, the concrete one by the event the contract pins.
          log≡ : (LocState.ev-log (floc fs)) ++ ev lbl s₁ ≡ LocState.ev-log (floc (flat-exec-instr (instr-sigop si) prog fs))
          log≡ = cong ((LocState.ev-log (floc fs)) ++_) (proj₁ (proj₂ contract))
          pre-eq : RT.run-events ev env (LocState.ev-log (floc fs)) M′ (compile-trace prog) s
                 ≡ event-of (instr-sigop si) fs
                   ▹ RT.run-events-ret ev env (LocState.ev-log (floc (flat-exec-instr (instr-sigop si) prog fs))) (proj₁ rec)
                       (compile-trace prog) (ret-call (LocState.ev-log (floc fs)) lbl s₁)
          pre-eq = trans (sigop-run-external ev env (LocState.ev-log (floc fs)) (proj₁ rec) prog fs s si ext cc h ftq (proj₁ contract))
                         (cong₂ (λ e lg → e ▹ RT.run-events-ret ev env lg (proj₁ rec) (compile-trace prog) (ret-call (LocState.ev-log (floc fs)) lbl s₁))
                                (proj₁ (proj₂ contract)) log≡)
          goal : AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M′ (compile-trace prog) s)
                         (event-of (instr-sigop si) fs ▹ flat-events n prog (flat-exec-instr (instr-sigop si) prog fs))
                         (ctrl-of (instr-sigop si) + flat-ctrls n prog (flat-exec-instr (instr-sigop si) prog fs)) M′
          goal = agree-pre (event-of (instr-sigop si) fs) pre-eq
                   (λ b → ≤-trans b (≤-trans (n≤1+n _) (s≤s (m≤n+m (suc (proj₁ rec)) (length (ext-setup si))))))
                   (proj₂ rec)

  -- SIGOP engine. Split on WHOSE the SigOp is (`sigop-owner`, plan 0.105): internal ⇒ arith — the run-events
  -- mechanics are PROVEN (sigop-run-arith: pc-align + run-events-arith), event-of is []
  -- (event-of-pure), recurse via events-agree on the flat post-state; the only residual
  -- is `arith-sigop-contract` (the offline arith obligation). Emits/Halts ⇒ external
  -- (sigop-external-rest, the value-carrying observable — next).
  sigop-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv)
                 prog fs s {A B} (si : SigOpInfo A B) → CompiledCorr hv prog fs s
               → CFC.HeapView.hfront hv + slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ rreg s sp-reg
               → Inv hv prog (flat-exec-instr (instr-sigop si) prog fs) → FlatInv ev env prog fs → halted (floc fs) ≡ false
               → fetch prog (fpc fs) ≡ just (instr-sigop si)
               → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                     (event-of (instr-sigop si) fs ▹ flat-events n prog (flat-exec-instr (instr-sigop si) prog fs)) (ctrl-of (instr-sigop si) + flat-ctrls n prog (flat-exec-instr (instr-sigop si) prog fs)) M)
  sigop-step {hv = hv} n IH ev env prog fs s {A} {B} si cc rm past wf h ftq = route (sigop-owner (sem si))
    where route : Internal (sem si) ⊎ External (sem si)
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of (instr-sigop si) fs ▹ flat-events n prog (flat-exec-instr (instr-sigop si) prog fs)) (ctrl-of (instr-sigop si) + flat-ctrls n prog (flat-exec-instr (instr-sigop si) prog fs)) M)
          -- plan 0.105: an EXTERNAL SigOp — an interpretation's contract, pure
          -- FFI included (whose event is empty) — is a call of a symbol the
          -- binary does not define.
          route (inj₂ ext) = sigop-external n IH ev env prog fs s si cc rm past wf h ftq ext
          route (inj₁ int) = suc (proj₁ rec) , goal
            where eqe = internal-pure int
                  contract = arith-sigop-contract env prog fs s si (inv-run wf) (inv-env wf) int cc ftq rm h
                  pl  = proj₁ contract
                  rec = IH ev env prog (flat-exec-instr (instr-sigop si) prog fs)
                          (dispatchArith pl s) (proj₂ (proj₂ contract))
                          past
                          (flat-inv-step (instr-sigop si) prog fs ftq h tt wf)
                          (regs-post {hv} prog fs (instr-sigop si) (dispatchArith pl s) (inv-run wf) ftq tt tt)
                  goal : AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) (suc (proj₁ rec)) (compile-trace prog) s)
                                 (event-of (instr-sigop si) fs ▹ flat-events n prog (flat-exec-instr (instr-sigop si) prog fs))
                                 (ctrl-of (instr-sigop si) + flat-ctrls n prog (flat-exec-instr (instr-sigop si) prog fs)) (suc (proj₁ rec))
                  -- plan 0.105: a Pure SigOp logs nothing, on either machine.
                  log≡ : (LocState.ev-log (floc fs)) ≡ LocState.ev-log (floc (flat-exec-instr (instr-sigop si) prog fs))
                  log≡ = sym (trans (cong ((LocState.ev-log (floc fs)) ++_) (event-of-pure si fs eqe))
                                    (++-identityʳ (LocState.ev-log (floc fs))))
                  -- (no `rewrite`: abstracting the goal over the event cost 34 s once the
                  -- recursion carried the flags, decision B; `subst` at its motive costs nothing)
                  goal = subst (λ evs → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) (suc (proj₁ rec)) (compile-trace prog) s)
                                                (evs ▹ flat-events n prog (flat-exec-instr (instr-sigop si) prog fs))
                                                (ctrl-of (instr-sigop si) + flat-ctrls n prog (flat-exec-instr (instr-sigop si) prog fs)) (suc (proj₁ rec)))
                    (sym (event-of-pure si fs eqe))
                    (agree-pre []
                      (trans (sigop-run-arith ev env (LocState.ev-log (floc fs)) (proj₁ rec) prog fs s si pl int cc h ftq (proj₁ (proj₂ contract)))
                             (cong (λ lg → RT.run-events ev env lg (proj₁ rec) (compile-trace prog) (dispatchArith pl s)) log≡))
                      (λ b → ≤-trans b (n≤1+n _)) (proj₂ rec))


  -- D320: THE LEAVE. The flat machine halts having left (`c-leave`); the
  -- concrete one fetches the call of the Host's symbol, which ends the run.
  leave-step : ∀ {hv : HeapView} n (ev : RT.EvExtractor) (env : RT.ArithEnv) prog fs s
             → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
             → fetch prog (fpc fs) ≡ just (instr-ctrl c-leave)
             → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                   (event-of (instr-ctrl c-leave) fs ▹ flat-events n prog (flat-exec-instr (instr-ctrl c-leave) prog fs)) (ctrl-of (instr-ctrl c-leave) + flat-ctrls n prog (flat-exec-instr (instr-ctrl c-leave) prog fs)) M)
  leave-step zero    ev env prog fs s cc h ftq = 0 , inj₁ (refl , s≤s z≤n)
  leave-step (suc n) ev env prog fs s cc h ftq =
    1 , inj₁ (RT.run-events-leave ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s
          (sigop-call host-leave-symbol) (trans (CFC.FlatCorr.halt-eq (dataCorr cc)) h)
          (leave-concrete-fetch prog fs s cc ftq) (sigop-matchCall s host-leave-symbol)
    , s≤s z≤n)

  -- Plan 0.123 A.4: THE ROOM CHECK. The flat step is a no-op. Room: the arch's
  -- run of the check lands in the correspondence, and the run goes on as after
  -- any silent step. No room: the check reaches the call of the Host's
  -- `once_exhausted`, the concrete run ends `exhausted` there, and that is a
  -- run that RAN OUT of the flat one (`AgreeAt`'s second case): no event yet.
  room-check-step : ∀ {hv : HeapView} n → EventsIH n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv) prog fs s k
                  → CompiledCorr hv prog fs s → (bg : Budget hv prog fs) → FlatInv ev env prog fs
                  → halted (floc fs) ≡ false → fetch prog (fpc fs) ≡ just (instr-room k)
                  → (PZ.PushCert.zone (Budget.bg-pc bg) (suc (fpc fs)) ≡ PZ.z-in → ⊥)
                  → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                        (event-of (instr-room k) fs ▹ flat-events n prog (flat-exec-instr (instr-room k) prog fs))
                        (ctrl-of (instr-room k) + flat-ctrls n prog (flat-exec-instr (instr-room k) prog fs)) M)
  room-check-step n IH ev env prog fs s k cc bg wf h ftq op with room-step prog fs s k (inv-run wf) cc (Budget.bg-started bg) (lim-sp bg (dataCorr cc)) (front-lim′ bg) h ftq
  -- the compares found the room for what follows the check: the budget re-arms
  ... | inj₁ (hv′ , hf , hs , ll , c , s′ , ex , cc′ , lh , ls) =
    ccc-step-c n IH ev env prog fs s (instr-room k) c z≤n (s′ , ex , cc′)
      (λ _ → bg-room bg (inv-run wf) (dataCorr cc) ftq hf hs ll lh ls refl (straight-frame (instr-room k) fs)
                (fret-straight (instr-room k) fs) (straight-saved (instr-room k) fs) refl op)
      wf ftq h refl tt tt h
  ... | inj₂ (c , s' , ex , hs' , ft') =
    c + 1 , subst (λ o → AgreeAt o (flat-events n prog (flat-exec-instr (instr-room k) prog fs))
                                   (flat-ctrls n prog (flat-exec-instr (instr-room k) prog fs)) (c + 1))
                  (sym (trans (block-run-exec ev env (LocState.ev-log (floc fs)) c 1 (compile-trace prog) s ex hs')
                              (RT.run-events-exhausted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s'
                                 (proj₁ ft') hs' (proj₁ (proj₂ ft')) (proj₂ (proj₂ ft')))))
                  (inj₂ (refl , proj₁ (flat-events n prog (flat-exec-instr (instr-room k) prog fs)) , refl))

  -- (plan 0.159 C3) THE STEPS BOTH ENGINES RUN, at any invariant: every instruction a push region may hold past its
  -- prologue but its own (`PushZones.inPlain`), and its jumps and branches
  data SharedI : AbstractInstr → Set where
    sh-reg   : ∀ r′ r → SharedI (instr-load (s-reg r′) r)
    sh-at    : ∀ r′ k r → SharedI (instr-load (s-word (p-at r′ k)) r)
    sh-st    : ∀ r r′ k → SharedI (instr-store r (p-at r′ k))
    sh-rec   : ∀ r k → SharedI (instr-store r (p-rec k))
    sh-lrec  : ∀ k r → SharedI (instr-load (s-word (p-rec k)) r)
    sh-addr  : ∀ r′ k r → SharedI (instr-load (s-addr-at r′ k) r)
    -- (plan 0.159 step 4a) a walk's own frame: its words, its address
    sh-slot  : ∀ k r → SharedI (instr-load (s-word (p-slot k)) r)
    sh-stsl  : ∀ r k → SharedI (instr-store r (p-slot k))
    sh-lea   : ∀ k r → SharedI (instr-load (s-addr-slot k) r)
    sh-tag   : ∀ k r → SharedI (instr-load (s-tag k) r)
    sh-int   : ∀ v r → SharedI (instr-load (s-const fits-int v) r)
    sh-flt   : ∀ v r → SharedI (instr-load (s-const fits-float v) r)
    sh-nz    : SharedI (instr-reg-op out-nz)
    sh-z     : SharedI (instr-reg-op out-z)
    sh-dead  : ∀ d → SharedI (instr-reg-op (r-dead d))
    sh-bit   : ∀ d → SharedI (instr-reg-op (r-bit d))
    sh-sigop : ∀ {A B} (si : SigOpInfo A B) as d → SharedI (instr-reg-op (r-sigop si as d))
    sh-link  : ∀ r w → SharedI (instr-list (l-link r w))
    sh-next  : ∀ r w → SharedI (instr-list (l-next r w))
    sh-label : ∀ m → SharedI (instr-ctrl (c-label m))
    sh-jmp   : ∀ m → SharedI (instr-ctrl (c-jmp m))
    sh-btag  : ∀ m → SharedI (instr-ctrl (c-branch-tag-zero m))
    sh-breg  : ∀ c z m → SharedI (instr-ctrl (c-branch-reg c z m))

  shared-step : ∀ {Inv : HeapView → AbstractTrace → FlatMachine.FlatState {FS} → Set} (O : InvOps Inv) {hv : HeapView} n → InvIH Inv n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv) prog fs s i
              → SharedI i → CompiledCorr hv prog fs s → Inv hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
              → fetch prog (fpc fs) ≡ just i → RegsAt hv prog fs s
              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                    (event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs)) (ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs)) M)
  shared-step O {hv} n IH ev env prog fs s _ (sh-reg r′ r) cc bg wf h ftq fl = ccc-step-bs n IH ev env prog fs s (instr-load (s-reg r′) r) (bs-load-reg bss prog fs s r′ r cc h ftq regs-real (load-regs prog fs (s-reg r′) r (inv-run wf) h ftq refl))
       {let B = bs-load-reg bss prog fs s r′ r cc h ftq regs-real (load-regs prog fs (s-reg r′) r (inv-run wf) h ftq refl)
            ok = load-regs prog fs (s-reg r′) r (inv-run wf) h ftq refl
        in λ g q k → let z = proj₁ fl h _ g ftq (rd-keep q) k
                     in proj₁ z , bs-load-reg-zf bss prog fs s r′ r g q cc h ftq regs-real ok (proj₁ z) (proj₁ B) (proj₁ (proj₂ B)) (proj₂ z)} {cp = cc , proj₂ fl}
       (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
       (load-halt (s-reg r′) r fs (load-regs prog fs (s-reg r′) r (inv-run wf) h ftq refl) h)
  shared-step O {hv} n IH ev env prog fs s _ (sh-nz) cc bg wf h ftq fl = out-nz-step O n IH ev env prog fs s cc bg wf h ftq
  shared-step O {hv} n IH ev env prog fs s _ (sh-z) cc bg wf h ftq fl =
    ccc-step-bs n IH ev env prog fs s (instr-reg-op out-z)
      (bs-out-z bss prog fs s cc h ftq
        (FlatMachine.straight-ok (instr-reg-op out-z) fs (step-ok prog fs (instr-reg-op out-z) (inv-run wf) h ftq)))
      (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
      (subst (λ t → halted (floc t) ≡ false)
             (sym (FlatMachine.straight-pass (instr-reg-op out-z) fs
                    (FlatMachine.straight-ok (instr-reg-op out-z) fs (step-ok prog fs (instr-reg-op out-z) (inv-run wf) h ftq))))
             h)
  shared-step O {hv} n IH ev env prog fs s _ (sh-bit d) cc bg wf h ftq fl =
    ccc-step-bs n IH ev env prog fs s (instr-reg-op (r-bit d)) (bs-r-bit bss prog fs s d cc h ftq regs-real gk)
      (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
      (subst (λ t → halted (floc t) ≡ false) (sym (FlatMachine.straight-pass (instr-reg-op (r-bit d)) fs gk)) h)
    where gk = FlatMachine.straight-ok (instr-reg-op (r-bit d)) fs (step-ok prog fs (instr-reg-op (r-bit d)) (inv-run wf) h ftq)
  -- (the allocator record's word stored: a free's list head, D769)
  shared-step O {hv} n IH ev env prog fs s _ (sh-rec r k) cc bg wf h ftq fl =
      ccc-step-bs {hv} n IH ev env prog fs s (instr-store r (p-rec k)) B
        {λ gz qz kz → let z = proj₁ fl h _ gz ftq (rd-keep qz) kz
                     in proj₁ z , bs-store-zf bss prog fs s r (p-rec k) gz cc h ftq (proj₁ B) (proj₁ (proj₂ B)) (proj₂ z)} {cp = cc , proj₂ fl}
        (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
        (store-halt r (p-rec k) fs ok
          (trans (cong (λ m → halted (ExecFinal.rec-store {FS} k m (reg-ok (regs (floc fs)) r) (readReg (regs (floc fs)) r) (floc fs))) (CFC.rec-gate-open hv (dataCorr cc) k))
                 (trans (rec-halt (reg-ok (regs (floc fs)) r)) h)))
      where ok = store-regs prog fs r (p-rec k) (inv-run wf) h ftq refl
            B  = bs-store-rec bss prog fs s r k cc h ftq (frame-op-absurd prog fs (instr-store r (p-rec k)) (inv-run wf) ftq (λ _ ())) regs-real ok
            -- (D769: stored live or dead, the halt flag as before)
            rec-halt : ∀ b → halted (ExecFinal.rec-store {FS} k (just (AtDynamic (heap-loc (mkHeapRef 0) k))) b (readReg (regs (floc fs)) r) (floc fs)) ≡ halted (floc fs)
            rec-halt true  = writeLoc-halted (floc fs) (AtDynamic (heap-loc (mkHeapRef 0) k)) (readReg (regs (floc fs)) r)
            rec-halt false = refl
  -- (D833 option a: the allocator record's word loaded — a class's head, popped by a push function's allocation too)
  shared-step O {hv} n IH ev env prog fs s _ (sh-lrec k r) cc bg wf h ftq fl =
    go (heapMem (floc fs) (heap-loc (mkHeapRef 0) k)) refl
    where
      gate = CFC.rec-gate-open hv (dataCorr cc) k
      ok = load-regs prog fs (s-word (p-rec k)) r (inv-run wf) h ftq refl
      go : ∀ mw → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ mw
         → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
               (event-of (instr-load (s-word (p-rec k)) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs)) (ctrl-of (instr-load (s-word (p-rec k)) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs)) M)
      go (just w) h-eq =
        ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-word (p-rec k)) r)
          (bs-load-rec bss prog fs s r k w cc h ftq h-eq regs-real ok) {cp = cc , proj₂ fl}
          (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
          (load-halt (s-word (p-rec k)) r fs ok
            (trans (cong (λ m → halted (ExecFinal.rec-load {FS} r k m (floc fs))) gate)
                   (trans (cong (λ mv → halted (ExecFinal.rec-load-value {FS} r mv (LocState.rdead (floc fs) k) (floc fs))) h-eq) h)))
      -- D769: a word holding none was stored dead (else the load faults, and the run does not)
      go nothing h-eq = dead (LocState.rdead (floc fs) k) refl
        where
          true≢false : true ≡ false → ⊥
          true≢false ()
          dead : ∀ d → LocState.rdead (floc fs) k ≡ d
             → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                   (event-of (instr-load (s-word (p-rec k)) r) fs ▹ flat-events n prog (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs)) (ctrl-of (instr-load (s-word (p-rec k)) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-word (p-rec k)) r) prog fs)) M)
          dead true d-eq =
            ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-word (p-rec k)) r)
              (bs-load-rec-dead bss prog fs s r k cc h ftq h-eq d-eq regs-real ok) {cp = cc , proj₂ fl}
              (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
              (load-halt (s-word (p-rec k)) r fs ok
                (trans (cong (λ m → halted (ExecFinal.rec-load {FS} r k m (floc fs))) gate)
                       (trans (cong₂ (λ mv b → halted (ExecFinal.rec-load-value {FS} r mv b (floc fs))) h-eq d-eq) h)))
          dead false d-eq =
            ⊥-elim (true≢false (trans (sym (trans (cong (λ m → LocState.faulted (ExecFinal.rec-load {FS} r k m (floc fs))) gate)
                                                  (cong₂ (λ mv b → LocState.faulted (ExecFinal.rec-load-value {FS} r mv b (floc fs))) h-eq d-eq)))
                                      (load-ok-go prog fs (s-word (p-rec k)) r (inv-run wf) h ftq refl)))
  shared-step O {hv} n IH ev env prog fs s _ (sh-link r w) cc bg wf h ftq fl =
    ccc-step-bs n IH ev env prog fs s (instr-list (l-link r w)) (bs-link bss prog fs s r w cc h ftq gk nf regs-real)
      (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
    where ok = step-ok prog fs (instr-list (l-link r w)) (inv-run wf) h ftq
          gk = FlatMachine.straight-ok (instr-list (l-link r w)) fs ok
          nf : LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-list (l-link r w)) fs)) ≡ false
          nf = subst (λ t → LocState.faulted (floc t) ≡ false) (FlatMachine.straight-pass {FS} (instr-list (l-link r w)) fs gk) ok
          t≢f : true ≡ false → ⊥
          t≢f ()
          -- (it faults, or keeps the halt flag: `ListOpKeeps.LinkOr` at `faulted`)
          kept : ∀ {x : LocState FS} → (LocState.faulted x ≡ true) ⊎ (halted x ≡ halted (floc fs)) → LocState.faulted x ≡ false
               → halted x ≡ halted (floc fs)
          kept (inj₁ t) f = ⊥-elim (t≢f (trans (sym t) f))
          kept (inj₂ e) f = e
          hpost : halted (floc (flat-exec-instr (instr-list (l-link r w)) prog fs)) ≡ false
          hpost = subst (λ t → halted (floc t) ≡ false) (sym (FlatMachine.straight-pass {FS} (instr-list (l-link r w)) fs gk))
                    (trans (kept {proj₁ (AbstractExec.exec-abstract {FS} (instr-list (l-link r w)) (floc fs) (falloc fs))} (Once.CCC.Machine.ListOpKeeps.LinkOr.link-or {FS} LocState.faulted (λ _ → refl) halted (λ _ _ _ → refl) r w (floc fs) (falloc fs)) nf) h)
  shared-step O {hv} n IH ev env prog fs s _ (sh-next r w) cc bg wf h ftq fl =
    ccc-step-bs n IH ev env prog fs s (instr-list (l-next r w)) (bs-next bss prog fs s r w cc h ftq gk nf (covered-at prog fs (instr-list (l-next r w)) (inv-run wf) ftq) (CFC.regs-off (dataCorr cc) (run-ptr-bounds prog fs (inv-run wf))) regs-real)
      (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
    where ok = step-ok prog fs (instr-list (l-next r w)) (inv-run wf) h ftq
          gk = FlatMachine.straight-ok (instr-list (l-next r w)) fs ok
          nf : LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-list (l-next r w)) fs)) ≡ false
          nf = subst (λ t → LocState.faulted (floc t) ≡ false) (FlatMachine.straight-pass {FS} (instr-list (l-next r w)) fs gk) ok
          t≢f : true ≡ false → ⊥
          t≢f ()
          -- (it faults, or keeps the halt flag: `ListOpKeeps.LinkOr` at `faulted`)
          kept : ∀ {x : LocState FS} → (LocState.faulted x ≡ true) ⊎ (halted x ≡ halted (floc fs)) → LocState.faulted x ≡ false
               → halted x ≡ halted (floc fs)
          kept (inj₁ t) f = ⊥-elim (t≢f (trans (sym t) f))
          kept (inj₂ e) f = e
          hpost : halted (floc (flat-exec-instr (instr-list (l-next r w)) prog fs)) ≡ false
          hpost = subst (λ t → halted (floc t) ≡ false) (sym (FlatMachine.straight-pass {FS} (instr-list (l-next r w)) fs gk))
                    (trans (kept {proj₁ (AbstractExec.exec-abstract {FS} (instr-list (l-next r w)) (floc fs) (falloc fs))} (Once.CCC.Machine.ListOpKeeps.LinkOr.next-or {FS} LocState.faulted (λ _ → refl) halted (λ _ _ _ → refl) r w (floc fs) (falloc fs)) nf) h)
  shared-step O {hv} n IH ev env prog fs s _ (sh-dead d) cc bg wf h ftq fl =
    ccc-step-bs n IH ev env prog fs s (instr-reg-op (r-dead d)) (bs-r-dead bss prog fs s d cc h ftq)
      (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
      (subst (λ t → halted (floc t) ≡ false)
             (sym (FlatMachine.straight-pass (instr-reg-op (r-dead d)) fs
                    (FlatMachine.straight-ok (instr-reg-op (r-dead d)) fs (step-ok prog fs (instr-reg-op (r-dead d)) (inv-run wf) h ftq))))
             h)
  shared-step O {hv} n IH ev env prog fs s _ (sh-sigop si as d) cc bg wf h ftq fl =
    ccc-step-bs n IH ev env prog fs s (instr-reg-op (r-sigop si as d)) B
      {λ g w → gate-dst fs si as d g w gk
               , bs-r-sigop-zf bss prog fs s (instr-reg-op (r-sigop si as d)) (Gp g) w cc h ftq (inv-run wf) regs-real gk (proj₁ B) (proj₁ (proj₂ B))}
      (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt hpost
    where ok = step-ok prog fs (instr-reg-op (r-sigop si as d)) (inv-run wf) h ftq
          g-of : ∀ b → LocState.faulted (floc (FlatMachine.straight-at {FS} b (instr-reg-op (r-sigop si as d)) fs)) ≡ false → b ≡ true
          g-of true  _ = refl
          g-of false ()
          gk = g-of (FlatMachine.gate-ok {FS} (instr-reg-op (r-sigop si as d)) (floc fs) (falloc fs)) ok
          B = bs-r-sigop bss prog fs s si as d cc h ftq (inv-run wf) regs-real gk
          hpost : halted (floc (flat-exec-instr (instr-reg-op (r-sigop si as d)) prog fs)) ≡ false
          hpost = subst (λ t → halted (floc t) ≡ false) (sym (FlatMachine.straight-pass {FS} (instr-reg-op (r-sigop si as d)) fs gk)) h
  shared-step O {hv} n IH ev env prog fs s _ (sh-at r′ k r) cc bg wf h ftq fl =
    load-at-step O n IH ev env prog fs s r′ r k cc bg wf h ftq fl
  shared-step O {hv} n IH ev env prog fs s _ (sh-st r r′ k) cc bg wf h ftq fl =
    store-at-step O n IH ev env prog fs s r′ r k cc bg wf h ftq fl
  shared-step O {hv} n IH ev env prog fs s _ (sh-addr r′ k r) cc bg wf h ftq fl =
    addr-at-step O n IH ev env prog fs s r′ r k cc bg wf h ftq fl
  shared-step O {hv} n IH ev env prog fs s _ (sh-slot k r) cc bg wf h ftq fl =
    load-slot-step O n IH ev env prog fs s r k cc bg wf h ftq fl
  shared-step O {hv} n IH ev env prog fs s _ (sh-stsl r slot) cc bg wf h ftq fl =
    ccc-step-bs {hv} n IH ev env prog fs s (instr-store r (p-slot slot)) B
      {λ gz qz kz → let z = proj₁ fl h _ gz ftq (rd-keep qz) kz
                   in proj₁ z , bs-store-zf bss prog fs s r (p-slot slot) gz cc h ftq (proj₁ B) (proj₁ (proj₂ B)) (proj₂ z)} {cp = cc , proj₂ fl}
      (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
      (subst (λ t → halted (floc t) ≡ false) (sym sg) (store-halt r (p-slot slot) fs ok h))
    where sg = slot-go (instr-store r (p-slot slot)) prog fs refl (slot-read-in-frame prog fs slot (instr-store r (p-slot slot)) (inv-run wf) h ftq refl)
          ok = store-regs prog fs r (p-slot slot) (inv-run wf) h ftq sg
          B  = bs-store-slot bss prog fs s r slot cc h ftq
                 (slot-read-in-frame prog fs slot (instr-store r (p-slot slot)) (inv-run wf) h ftq refl)
                 (slot-heap-disj {hv} fs s (dataCorr cc) slot) regs-real ok
  shared-step O {hv} n IH ev env prog fs s _ (sh-lea slot r) cc bg wf h ftq fl =
    ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-addr-slot slot) r)
      (bs-lea-slot bss prog fs s r slot cc h ftq (slot-read-in-frame prog fs slot (instr-load (s-addr-slot slot) r) (inv-run wf) h ftq refl) (inv-run wf) regs-real ok) {cp = cc , proj₂ fl} (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
      (subst (λ t → halted (floc t) ≡ false) (sym sg) (load-halt (s-addr-slot slot) r fs ok h))
    where sg = slot-go (instr-load (s-addr-slot slot) r) prog fs refl (slot-read-in-frame prog fs slot (instr-load (s-addr-slot slot) r) (inv-run wf) h ftq refl)
          ok = load-regs prog fs (s-addr-slot slot) r (inv-run wf) h ftq sg
  shared-step O {hv} n IH ev env prog fs s _ (sh-int v r) cc bg wf h ftq fl =
    ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-const fits-int v) r)
      (bs-load-const bss prog fs s r v cc h ftq
         (lit-fits prog fs s v r (inv-run wf) cc ftq) regs-real ok) {cp = cc , proj₂ fl} (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
      (load-halt (s-const fits-int v) r fs ok h)
    where ok = load-regs prog fs (s-const fits-int v) r (inv-run wf) h ftq refl
  shared-step O {hv} n IH ev env prog fs s _ (sh-flt v r) cc bg wf h ftq fl =
    ccc-step-bs {hv} n IH ev env prog fs s (instr-load (s-const fits-float v) r)
      (bs-load-const-float bss prog fs s r v cc h ftq
         (float-fits prog fs s v r (inv-run wf) cc ftq) regs-real ok) {cp = cc , proj₂ fl} (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
      (load-halt (s-const fits-float v) r fs ok h)
    where ok = load-regs prog fs (s-const fits-float v) r (inv-run wf) h ftq refl
  shared-step O {hv} n IH ev env prog fs s _ (sh-tag k r) cc bg wf h ftq fl = ccc-step-bs n IH ev env prog fs s (instr-load (s-tag k) r) (bs-load-tag bss prog fs s r k cc h ftq (tag-fits prog fs s k r (inv-run wf) cc ftq) regs-real (load-regs prog fs (s-tag k) r (inv-run wf) h ftq refl)) {cp = cc , proj₂ fl} (λ _ → InvOps.o-str O _ bg ftq refl refl refl refl (λ _ _ _ → proj₂) refl) wf ftq h refl tt tt
       (load-halt (s-tag k) r fs (load-regs prog fs (s-tag k) r (inv-run wf) h ftq refl) h)
  shared-step O {hv} n IH ev env prog fs s _ (sh-label m) cc bg wf h ftq fl = ccc-step-bs n IH ev env prog fs s (instr-ctrl (c-label m)) (bs-c-label bss prog fs s m cc h ftq) (λ _ → InvOps.o-plain O bg ftq refl refl refl (λ _ _ _ → proj₂) refl refl refl refl refl refl) wf ftq h refl tt tt h
  shared-step O {hv} n IH ev env prog fs s _ (sh-jmp m) cc bg wf h ftq fl = cjmp-step O n IH ev env prog fs s m cc bg wf h ftq
  shared-step O {hv} n IH ev env prog fs s _ (sh-btag m) cc bg wf h ftq fl = tag-branch-step O n IH ev env prog fs s m cc bg wf h ftq
  shared-step O {hv} n IH ev env prog fs s _ (sh-breg r z m) cc bg wf h ftq fl = reg-branch-step O n IH ev env prog fs s r z m cc bg wf h ftq fl

  -- ★ (the other tree walks W2) A WALK'S CHECKED PUSH in its region (`c-push`, `c-push-at`): the arch's run of its
  -- check (the stack pointer at a whole word, `FrameBounds.run-frames`), then the push — its word's room found
  -- (`PushRegion.pb-cpush`) — or a null skipped (`pb-cskip`); or, as a room check's, the run out of room
  cpush-run : ∀ {hv : HeapView} n → InvIH PBudget n → ∀ (ev : RT.EvExtractor) (env : RT.ArithEnv) prog fs s i → CheckedPush i
            → (pv : PushView i prog fs)
            → (Σ ℕ (λ k → rreg s sp-reg ≡ k * slot-size) → FlatState.flink fs ≡ nothing → CPushStep hv prog fs s i (RoomAt pv hv s))
            → CompiledCorr hv prog fs s → PBudget hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
            → fetch prog (fpc fs) ≡ just i
            → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                  (event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs)) (ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs)) M)
  cpush-run {hv} n IH ev env prog fs s i ci pv step cc pb wf h ftq = go pv (step sl ln)
    where
      sl : Σ ℕ (λ k → rreg s sp-reg ≡ k * slot-size)
      sl = subst (λ x → Σ ℕ (λ k → x ≡ k * slot-size)) (sym (CFC.FlatCorr.sp-eq (dataCorr cc)))
             (proj₁ (Data.List.Relation.Unary.All.head (proj₂ (FB.run-frames (inv-run wf)))))
      nroom : ∀ k → i ≡ instr-room k → ⊥
      nroom k e = cp-room ci e
        where cp-room : ∀ {i′} → CheckedPush i′ → i′ ≡ instr-room k → ⊥
              cp-room cp-push ()
              cp-room cp-at   ()
      nent : ∀ (ℓ : EntryId) (bb : ℕ) → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
      nent ℓ bb e = cp-ent ci (trans (sym ftq) e)
        where cp-ent : ∀ {i′} → CheckedPush i′ → just i′ ≡ just (instr-ctrl (c-entry ℓ bb)) → ⊥
              cp-ent cp-push ()
              cp-ent cp-at   ()
      ln = run-link-nothing prog fs (inv-run wf) ftq nroom nent
      np : PZ.proShape? i ≡ false
      np = cp-np ci
        where cp-np : ∀ {i′} → CheckedPush i′ → PZ.proShape? i′ ≡ false
              cp-np cp-push = refl
              cp-np cp-at   = refl
      zi = pb-in-z pb ftq np
      z0 : PZ.PushCert.cred (PBudget.pb-pc pb) (suc (fpc fs)) ≡ 0
      z0 = cp-cred ci (pb-in-i pb ftq np)
        where cp-cred : ∀ {i′} → CheckedPush i′ → PZ.InI prog (PZ.PushCert.zone (PBudget.pb-pc pb)) (PZ.PushCert.cred (PBudget.pb-pc pb)) (fpc fs) i′
                      → PZ.PushCert.cred (PBudget.pb-pc pb) (suc (fpc fs)) ≡ 0
              cp-cred cp-push e = e
              cp-cred cp-at   e = e
      cp-falls : ∀ {i′} → CheckedPush i′ → SD.falls-k (SD.kind i′) ≡ true
      cp-falls cp-push = refl
      cp-falls cp-at   = refl
      cp-cl : ∀ {i′} → CheckedPush i′ → PZ.clears i′ ≡ false
      cp-cl cp-push = refl
      cp-cl cp-at   = refl
      cp-ctrl : ∀ {i′} c → CheckedPush i′ → ctrl-of i′ ≤ suc c
      cp-ctrl c cp-push = s≤s z≤n
      cp-ctrl c cp-at   = s≤s z≤n
      -- (run out of room at its check: no event yet)
      cp-out : ∀ {i′} → CheckedPush i′ → ∀ c s' → exec c (compile-trace prog) s ≡ just s' → xhalted s' ≡ false
             → Exhausts (compile-trace prog) s'
             → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                   (event-of i′ fs ▹ flat-events n prog (flat-exec-instr i′ prog fs)) (ctrl-of i′ + flat-ctrls n prog (flat-exec-instr i′ prog fs)) M)
      cp-out {i′} cp-push c s' ex hs' ft' =
        c + 1 , subst (λ o → AgreeAt o (flat-events n prog (flat-exec-instr i′ prog fs))
                                       (ctrl-of i′ + flat-ctrls n prog (flat-exec-instr i′ prog fs)) (c + 1))
                      (sym (trans (block-run-exec ev env (LocState.ev-log (floc fs)) c 1 (compile-trace prog) s ex hs')
                                  (RT.run-events-exhausted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s'
                                     (proj₁ ft') hs' (proj₁ (proj₂ ft')) (proj₂ (proj₂ ft')))))
                      (inj₂ (refl , proj₁ (flat-events n prog (flat-exec-instr i′ prog fs)) , refl))
      cp-out {i′} cp-at c s' ex hs' ft' =
        c + 1 , subst (λ o → AgreeAt o (flat-events n prog (flat-exec-instr i′ prog fs))
                                       (ctrl-of i′ + flat-ctrls n prog (flat-exec-instr i′ prog fs)) (c + 1))
                      (sym (trans (block-run-exec ev env (LocState.ev-log (floc fs)) c 1 (compile-trace prog) s ex hs')
                                  (RT.run-events-exhausted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s'
                                     (proj₁ ft') hs' (proj₁ (proj₂ ft')) (proj₂ (proj₂ ft')))))
                      (inj₂ (refl , proj₁ (flat-events n prog (flat-exec-instr i′ prog fs)) , refl))
      post : ∀ {hv′} (p : PushView i prog fs) → RoomAt p hv s
           → CFC.HeapView.hfront hv′ ≡ CFC.HeapView.hfront hv → CFC.HeapView.hlim hv′ ≡ CFC.HeapView.hlim hv
           → CFC.HeapView.hstarted hv′ ≡ CFC.HeapView.hstarted hv
           → PBudget hv′ prog (flat-exec-instr i prog fs)
      post (pv-pushed v e) rm hf hl hs =
        pb-cpush pb ftq (cp-falls ci) (cp-cl ci) zi z0 (subst (CFC.HeapView.hfront hv + slots 1 ≤_) (CFC.FlatCorr.sp-eq (dataCorr cc)) rm) hf hl hs
          (at FlatState.fpc) (fbase-shift (flat-exec-instr i prog fs) fs 1 (at (λ z → current-frame (falloc z))))
          (at (λ z → AllocState.marks (falloc z))) (at fret) (at (λ z → saved-frames (falloc z)))
        where at : ∀ {A : Set} (g : FlatMachine.FlatState {FS} → A) → g (flat-exec-instr i prog fs) ≡ g (push-word v fs)
              at g = cong g e
      post (pv-skipped e) _ hf hl hs =
        pb-cskip pb ftq (cp-falls ci) (cp-cl ci) zi z0 hf hl hs (cong FlatState.fpc e) (cong fbase e)
          (cong (λ z → AllocState.marks (falloc z)) e) (cong fret e) (cong (λ z → saved-frames (falloc z)) e)
      hpost : (p : PushView i prog fs) → halted (floc (flat-exec-instr i prog fs)) ≡ false
      hpost (pv-pushed v e) = subst (λ z → halted (floc z) ≡ false) (sym e) h
      hpost (pv-skipped e)  = subst (λ z → halted (floc z) ≡ false) (sym e) h
      cp-zp : ∀ {i′} s′ → CheckedPush i′ → ZfPost prog fs i′ s′
      cp-zp s′ cp-push = tt
      cp-zp s′ cp-at   = tt
      cp-cw : ∀ {i′} hv′ s′ → CheckedPush i′ → ClosPost hv′ prog fs i′ s′
      cp-cw hv′ s′ cp-push = tt
      cp-cw hv′ s′ cp-at   = tt
      cp-ev : ∀ {i′} → CheckedPush i′ → event-of i′ fs ≡ []
      cp-ev cp-push = refl
      cp-ev cp-at   = refl
      cp-log : ∀ {i′} → CheckedPush i′ → LogFree i′
      cp-log cp-push = tt
      cp-log cp-at   = tt
      cp-left : ∀ {i′} → CheckedPush i′ → LeftFree i′
      cp-left cp-push = tt
      cp-left cp-at   = tt
      go : (p : PushView i prog fs) → CPushStep hv prog fs s i (RoomAt p hv s)
         → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
               (event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs)) (ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs)) M)
      go p (inj₁ (hv′ , hf , hl , hs , rm , c , s′ , ex , cc′)) =
        ccc-step-c n IH ev env prog fs s i (suc c) (cp-ctrl c ci) (s′ , ex , cc′) {cp-zp s′ ci} {cp-cw hv′ s′ ci} (λ _ → post p rm hf hl hs) wf ftq h
          (cp-ev ci) (cp-log ci) (cp-left ci) (hpost p)
      go p (inj₂ (c , s' , ex , hs' , ft')) = cp-out ci c s' ex hs' ft'

  mutual
    events-agree : ∀ {hv : HeapView} N (ev : RT.EvExtractor) (env : RT.ArithEnv)
                     prog fs s → CompiledCorr hv prog fs s → Budget hv prog fs → FlatInv ev env prog fs → RegsAt hv prog fs s
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s) (flat-events N prog fs) (flat-ctrls N prog fs) M)
    events-agree {hv} zero    ev env prog fs s cc bg wf fl = 0 , inj₁ (refl , z≤n)
    events-agree {hv} (suc n) ev env prog fs s cc bg wf fl = go-h (halted (floc fs)) refl
      where go-h : ∀ (b : Bool) → halted (floc fs) ≡ b
                → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                             (flat-events-step b n prog fs) (flat-ctrls-step b n prog fs) M)
            -- both machines have stopped; the flat one has not LEFT (`inv-left`),
            -- so both show `halted`.
            go-h true  eqh = 1 , inj₁ (trans (RT.run-events-halted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s
                                          (trans (CFC.FlatCorr.halt-eq (dataCorr cc)) eqh))
                                       (cong (λ b → ended (end-of-left b)) (sym (inv-left wf)))
                           , z≤n)
            go-h false eqh = events-running n ev env prog fs s cc bg wf fl eqh

    -- Running step: `flat-events (suc n)` (halted false) reduces to the abstract
    -- fetch-dispatch; case the fetch via a J-style `go` bridge and route.
    events-running : ∀ {hv : HeapView} n (ev : RT.EvExtractor) (env : RT.ArithEnv)
                       prog fs s → CompiledCorr hv prog fs s → Budget hv prog fs → FlatInv ev env prog fs → RegsAt hv prog fs s → halted (floc fs) ≡ false
                   → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                                (flat-events-fetch (fetch prog (fpc fs)) n prog fs) (flat-ctrls-fetch (fetch prog (fpc fs)) n prog fs) M)
    events-running {hv} n ev env prog fs s cc bg wf fl h = go (fetch prog (fpc fs)) refl
      where go : ∀ (mi : Maybe AbstractInstr) → fetch prog (fpc fs) ≡ mi
               → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                            (flat-events-fetch mi n prog fs) (flat-ctrls-fetch mi n prog fs) M)
            go nothing  eqf = withBound (events-running-end   n ev env (LocState.ev-log (floc fs)) prog fs s cc wf h eqf)
              where withBound : Σ ℕ (λ M → RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s ≡ stop)
                              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s) (stop) (0) M)
                    withBound (M , e) = M , inj₁ (e , z≤n)
            go (just i) eqf = events-running-fetch n ev env prog fs s i cc bg wf h eqf fl

    -- ★ (plan 0.159 C3) THE PUSH REGION'S ENGINE: as `events-agree`, under `PushRegion.PBudget`
    region-agree : ∀ {hv : HeapView} N (ev : RT.EvExtractor) (env : RT.ArithEnv)
                     prog fs s → CompiledCorr hv prog fs s → PBudget hv prog fs → FlatInv ev env prog fs → RegsAt hv prog fs s
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s) (flat-events N prog fs) (flat-ctrls N prog fs) M)
    region-agree {hv} zero    ev env prog fs s cc pb wf fl = 0 , inj₁ (refl , z≤n)
    region-agree {hv} (suc n) ev env prog fs s cc pb wf fl = go-h (halted (floc fs)) refl
      where go-h : ∀ (b : Bool) → halted (floc fs) ≡ b
                → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                             (flat-events-step b n prog fs) (flat-ctrls-step b n prog fs) M)
            go-h true  eqh = 1 , inj₁ (trans (RT.run-events-halted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s
                                          (trans (CFC.FlatCorr.halt-eq (dataCorr cc)) eqh))
                                       (cong (λ b → ended (end-of-left b)) (sym (inv-left wf)))
                           , z≤n)
            go-h false eqh = region-running n ev env prog fs s cc pb wf fl eqh

    region-running : ∀ {hv : HeapView} n (ev : RT.EvExtractor) (env : RT.ArithEnv)
                       prog fs s → CompiledCorr hv prog fs s → PBudget hv prog fs → FlatInv ev env prog fs → RegsAt hv prog fs s → halted (floc fs) ≡ false
                   → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                                (flat-events-fetch (fetch prog (fpc fs)) n prog fs) (flat-ctrls-fetch (fetch prog (fpc fs)) n prog fs) M)
    region-running {hv} n ev env prog fs s cc pb wf fl h = go (fetch prog (fpc fs)) refl
      where go : ∀ (mi : Maybe AbstractInstr) → fetch prog (fpc fs) ≡ mi
               → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                            (flat-events-fetch mi n prog fs) (flat-ctrls-fetch mi n prog fs) M)
            go nothing  eqf = withBound (events-running-end n ev env (LocState.ev-log (floc fs)) prog fs s cc wf h eqf)
              where withBound : Σ ℕ (λ M → RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s ≡ stop)
                              → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s) (stop) (0) M)
                    withBound (M , e) = M , inj₁ (e , z≤n)
            go (just i) eqf = region-fetch n ev env prog fs s i cc pb wf h eqf fl

    -- (a return in the region lands in it, or past its last return, outside)
    either-agree : ∀ n → InvIH (λ hv p f → PBudget hv p f ⊎ Budget hv p f) n
    either-agree n ev env prog fs s cc (inj₁ pb) wf fl = region-agree n ev env prog fs s cc pb wf fl
    either-agree n ev env prog fs s cc (inj₂ bg) wf fl = events-agree n ev env prog fs s cc bg wf fl

    -- the region's dispatch: a shared step at the region's invariant, one of its own, or none (`InI` refutes it)
    region-fetch : ∀ {hv : HeapView} n (ev : RT.EvExtractor) (env : RT.ArithEnv)
                     prog fs s i → CompiledCorr hv prog fs s → PBudget hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
                 → fetch prog (fpc fs) ≡ just i → RegsAt hv prog fs s
                 → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                       (event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs)) (ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs)) M)
    region-fetch n ev env prog fs s (instr-load (s-reg r′) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-reg r′ r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-load (s-word (p-at r′ k)) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-at r′ k r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-store r (p-at r′ k)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-st r r′ k) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-load (s-addr-at r′ k) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-addr r′ k r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-load (s-tag k) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-tag k r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-load (s-const fits-int v) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-int v r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-load (s-const fits-float v) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-flt v r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-reg-op out-nz) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-nz) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-reg-op out-z) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-z) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-reg-op (r-dead d)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-dead d) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-reg-op (r-bit d)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-bit d) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-reg-op (r-sigop si as d)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-sigop si as d) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-list (l-link r w)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-link r w) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-list (l-next r w)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-next r w) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-ctrl (c-label m)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-label m) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-ctrl (c-jmp m)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-jmp m) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-ctrl (c-branch-tag-zero m)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-btag m) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-ctrl (c-branch-reg c z m)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-breg c z m) cc pb wf h ftq fl
    -- a word pushed (`PushRegion.pb-keep`): its room the credit's word, its register checked (the run does not fault)
    region-fetch {hv} n ev env prog fs s (instr-ctrl (c-keep r)) cc pb wf h ftq fl =
      ccc-step-bs n (region-agree n) ev env prog fs s I
        (bs-keep bss prog fs s r cc h ftq regs-real rd lo' lo'≤lo front-lo' lo'≤rsp fits
           (run-link-nothing prog fs (inv-run wf) ftq (λ _ ()) (λ ℓ bb teq → keep≢thunk (trans (sym ftq) teq))))
        (λ _ → pb-keep pb ftq refl refl zi le refl refl refl (at FlatState.fpc)
                 (fbase-shift (flat-exec-instr I prog fs) fs 1 (at (λ z → current-frame (falloc z))))
                 (at (λ z → AllocState.marks (falloc z))) (at fret) (at (λ z → saved-frames (falloc z))))
        wf ftq h refl tt tt (subst (λ z → halted (floc z) ≡ false) (sym step-eq) h)
      where
        I = instr-ctrl (c-keep r)
        v = readReg (regs (floc fs)) r
        zi = pb-in-z pb ftq refl
        le = pb-in-i pb ftq refl
        rd-of : ∀ b → LocState.faulted (floc (push-if (just false) (ifRd b (just v)) fs)) ≡ false → b ≡ true
        rd-of true  _ = refl
        rd-of false ()
        rd : AbstractExec.reg-rd {FS} (floc fs) r ≡ true
        rd = rd-of (AbstractExec.reg-rd {FS} (floc fs) r) (step-ok prog fs I (inv-run wf) h ftq)
        step-eq : flat-exec-instr I prog fs ≡ push-word v fs
        step-eq = cong (λ b → push-if (just false) (ifRd b (just v)) fs) rd
        at : ∀ {A : Set} (g : FlatMachine.FlatState {FS} → A) → g (flat-exec-instr I prog fs) ≡ g (push-word v fs)
        at g = cong g step-eq
        rm : CFC.HeapView.hfront hv + slot-size ≤ rreg s sp-reg
        rm = subst (CFC.HeapView.hfront hv + slot-size ≤_) (sym (CFC.FlatCorr.sp-eq (dataCorr cc)))
               (pb-word pb zi (≤-trans (s≤s z≤n) le))
        fits : slot-size ≤ rreg s sp-reg
        fits = ≤-trans (m≤n+m slot-size (CFC.HeapView.hfront hv)) rm
        lo' : ℕ
        lo' = CFC.HeapView.lo hv ⊓ (rreg s sp-reg ∸ slot-size)
        lo'≤lo : lo' ≤ CFC.HeapView.lo hv
        lo'≤lo = m⊓n≤m (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slot-size)
        lo'≤rsp : lo' ≤ rreg s sp-reg ∸ slot-size
        lo'≤rsp = m⊓n≤n (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slot-size)
        front-lo' : CFC.Floor hv lo'
        front-lo' = floor-by slot-size rm
    -- a word popped (`PushRegion.pb-pop`): the pushed frame left, the one under it a slot up (`pb-restores`); its gate
    -- passed and its word there (the run does not fault)
    region-fetch {hv} n ev env prog fs s (instr-ctrl (c-pop r)) cc pb wf h ftq fl =
      go (pop-ok r (falloc fs)) refl (step-ok prog fs I (inv-run wf) h ftq)
      where
        I = instr-ctrl (c-pop r)
        zi = pb-in-z pb ftq refl
        le = pb-in-i pb ftq refl
        go : ∀ b → pop-ok r (falloc fs) ≡ b → LocState.faulted (floc (pop-at b r fs)) ≡ false
           → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                 (event-of I fs ▹ flat-events n prog (flat-exec-instr I prog fs)) (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) M)
        go false _  ()
        go true  ok nf = go2 (LocState.stackMem (floc fs) (current-frame (falloc fs)) 0) refl nf
          where
            nb = pb-push-mark (saved-frames (falloc fs)) (AllocState.marks (falloc fs)) (RSC.FC.pop-push r (falloc fs) ok)
            go2 : ∀ mv → LocState.stackMem (floc fs) (current-frame (falloc fs)) 0 ≡ mv
                → LocState.faulted (pop-mem r mv (floc fs)) ≡ false
                → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                 (event-of I fs ▹ flat-events n prog (flat-exec-instr I prog fs)) (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) M)
            go2 nothing  _     ()
            go2 (just v) st-eq _ =
              ccc-step-bs n (region-agree n) ev env prog fs s I
                (bs-pop bss prog fs s r v cc h ftq regs-real ok st-eq
                   (trans (cong (_+ slot-size) (CFC.FlatCorr.sp-eq (dataCorr cc))) (pb-restores pb nb)))
                (λ _ → pb-pop pb ftq refl refl zi le nb refl refl refl (at FlatState.fpc) (at fret) lv)
                wf ftq h refl tt tt (subst (λ z → halted (floc z) ≡ false) (sym step-eq) h)
              where
                post = record fs { floc = record (floc fs) { regs = writeReg (regs (floc fs)) r v }
                                 ; falloc = leave-frame (falloc fs) ; fpc = suc (FlatState.fpc fs) }
                step-eq : flat-exec-instr I prog fs ≡ post
                step-eq = trans (cong (λ b → pop-at b r fs) ok)
                                (cong (λ mv → record fs { floc = pop-mem r mv (floc fs) ; falloc = leave-frame (falloc fs) ; fpc = suc (FlatState.fpc fs) }) st-eq)
                at : ∀ {A : Set} (g : FlatMachine.FlatState {FS} → A) → g (flat-exec-instr I prog fs) ≡ g post
                at g = cong g step-eq
                lv : ∀ f x frs → saved-frames (falloc fs) ≡ (f , x) ∷ frs
                   → (FrameSemantics.frame-base FS (current-frame (falloc (flat-exec-instr I prog fs))) ≡ FrameSemantics.frame-base FS f)
                     × (AllocState.marks (falloc (flat-exec-instr I prog fs)) ≡ under (AllocState.marks (falloc fs)))
                     × (saved-frames (falloc (flat-exec-instr I prog fs)) ≡ frs)
                lv f x frs e =
                  trans (at (λ z → FrameSemantics.frame-base FS (current-frame (falloc z))))
                        (cong (λ sv → FrameSemantics.frame-base FS (current-frame (leave-frame-aux sv (falloc fs)))) e)
                  , trans (at (λ z → AllocState.marks (falloc z))) (cong (λ sv → AllocState.marks (leave-frame-aux sv (falloc fs))) e)
                  , trans (at (λ z → saved-frames (falloc z))) (cong (λ sv → saved-frames (leave-frame-aux sv (falloc fs))) e)
    -- its own top call (`PushRegion.pb-top`): the direct call's block step (`bs-call-top`), its room the credit's word
    region-fetch {hv} n ev env prog fs s (instr-ctrl (c-call-top g)) cc pb wf h ftq fl =
      go (emitted-call-fn-resolves prog fs g Once.CCC.Machine.FnCall.fc-top (inv-run wf) ftq)
      where
        I = instr-ctrl (c-call-top g)
        zi = pb-in-z pb ftq refl
        go : Σ ℕ (λ j → find-fn prog g ≡ just j)
           → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                 (event-of I fs ▹ flat-events n prog (flat-exec-instr I prog fs)) (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) M)
        go (j , fe) =
          ccc-step-bs n (region-agree n) ev env prog fs s I
            (bs-call-top bss prog fs s g j cc h ftq fe lo' lo'≤lo front-lo' lo'≤rsp fits
               (sp-range (dataCorr cc))
               (run-link-nothing prog fs (inv-run wf) ftq (λ _ ())
                  (λ ℓ bb teq → top≢thunk (trans (sym ftq) teq))))
            (λ _ → pb-top pb ftq zi fe refl refl refl
                     (cong (λ mj → fpc (do-call-at mj fs)) fe)
                     (fbase-shift (flat-exec-instr I prog fs) fs 1 (cong (λ mj → current-frame (falloc (do-call-at mj fs))) fe))
                     (cong (λ mj → AllocState.marks (falloc (do-call-at mj fs))) fe)
                     (cong (λ mj → fret (do-call-at mj fs)) fe) (cong (λ mj → saved-frames (falloc (do-call-at mj fs))) fe))
            wf ftq h refl tt tt (subst (λ mj → halted (floc (do-call-at mj fs)) ≡ false) (sym fe) h)
          where
            rm : CFC.HeapView.hfront hv + slot-size ≤ rreg s sp-reg
            rm = subst (CFC.HeapView.hfront hv + slot-size ≤_) (sym (CFC.FlatCorr.sp-eq (dataCorr cc)))
                   (pb-word pb zi (proj₁ (pb-in-i pb ftq refl)))
            fits : slot-size ≤ rreg s sp-reg
            fits = ≤-trans (m≤n+m slot-size (CFC.HeapView.hfront hv)) rm
            lo' : ℕ
            lo' = CFC.HeapView.lo hv ⊓ (rreg s sp-reg ∸ slot-size)
            lo'≤lo : lo' ≤ CFC.HeapView.lo hv
            lo'≤lo = m⊓n≤m (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slot-size)
            lo'≤rsp : lo' ≤ rreg s sp-reg ∸ slot-size
            lo'≤rsp = m⊓n≤n (CFC.HeapView.lo hv) (rreg s sp-reg ∸ slot-size)
            front-lo' : CFC.Floor hv lo'
            front-lo' = floor-by slot-size rm
    -- a zero room (`PushRegion.pb-room0`): no code (the arch's `zroom-step`), the same view
    region-fetch n ev env prog fs s (instr-room k) cc pb wf h ftq fl = go (pb-room0 pb ftq) ftq
      where go : k ≡ r0 → fetch prog (fpc fs) ≡ just (instr-room k)
               → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                     (event-of (instr-room k) fs ▹ flat-events n prog (flat-exec-instr (instr-room k) prog fs))
                     (ctrl-of (instr-room k) + flat-ctrls n prog (flat-exec-instr (instr-room k) prog fs)) M)
            go refl f = ccc-step-c n (region-agree n) ev env prog fs s (instr-room r0) (proj₁ z) z≤n (proj₂ z)
                          (λ _ → pb-zroom pb f refl (straight-frame (instr-room r0) fs) refl
                                   (fret-straight (instr-room r0) fs) (straight-saved (instr-room r0) fs))
                          wf f h refl tt tt h
              where z = zroom-step prog fs s cc f
    -- a callee's prologue's check, or one before a SigOp's call (`PushRegion.pb-arm`): its credit armed
    region-fetch n ev env prog fs s (instr-list (l-room k)) cc pb wf h ftq fl =
      lroom-run n (region-agree n) ev env prog fs s k cc wf h (PBudget.pb-started pb) ftq
        (λ chk → pb-arm pb ftq refl refl refl chk refl refl refl refl refl)
    -- a prologue's bare entry (`PushRegion.pb-entry-pro`): the main engine's entry, its room the region's credit
    region-fetch {hv} n ev env prog fs s (instr-ctrl (c-entry e b)) cc pb wf h ftq fl = go (pb-entry-pro pb ftq)
      where go : (b ≡ 0) × _ × _
               → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                     (event-of (instr-ctrl (c-entry e b)) fs ▹ flat-events n prog (flat-exec-instr (instr-ctrl (c-entry e b)) prog fs))
                     (ctrl-of (instr-ctrl (c-entry e b)) + flat-ctrls n prog (flat-exec-instr (instr-ctrl (c-entry e b)) prog fs)) M)
            go (refl , zp , zn , zc) =
              entry-run n (region-agree n) ev env prog fs s e 0 cc wf h ftq
                (subst (λ x → CFC.HeapView.hfront hv + slots 0 ≤ x) (sym (CFC.FlatCorr.sp-eq (dataCorr cc))) (pb-front-pro pb zp))
                (λ hf hl hs → pb-pro pb zp zn zc (proj₁ (ow-pro (PBudget.pb-pc pb) ftq zp) refl refl) hf hl hs refl
                                (fbase-shift (flat-exec-instr (instr-ctrl (c-entry e 0)) prog fs) fs 0 refl) refl refl refl)
    -- a return (`PushRegion.pb-ret`): to an in-region call's return, or the region's last, to the main budget's rows
    region-fetch {hv} n ev env prog fs s (instr-ctrl (c-ret b)) cc pb wf h ftq fl =
      ret-run n (either-agree n) ev env prog fs s b cc wf h ftq
        (λ rpc rest f₀ b₀ frs req feq pc′ fb′ rq′ sq′ mq′ →
           out req feq pc′ fb′ rq′ sq′ (pb-ret pb (ret-by-call prog fs b (inv-run wf) h ftq) ol refl refl refl req feq pc′ fb′ mq′ rq′ sq′))
      where
        -- (D833 option a) a return owes nothing: the frontier is below the limit
        ol = proj₂ (proj₂ (ow-in (PBudget.pb-pc pb) ftq (pb-in-z pb ftq refl)))
        out : ∀ {rpc rest f₀ b₀ frs} → fret fs ≡ rpc ∷ rest → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
            → fpc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ≡ rpc
            → FrameSemantics.frame-base FS (current-frame (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs))) ≡ FrameSemantics.frame-base FS f₀
            → fret (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ≡ rest
            → saved-frames (falloc (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)) ≡ frs
            → PBudget hv prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ⊎ _
            → PBudget hv prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs) ⊎ Budget hv prog (flat-exec-instr (instr-ctrl (c-ret b)) prog fs)
        out req feq pc′ fb′ rq′ sq′ (inj₁ pb′) = inj₁ pb′
        out req feq pc′ fb′ rq′ sq′ (inj₂ sv)  =
          inj₂ (bg-ret-from (PBudget.pb-started pb) (PBudget.pb-lim pb ol) (PBudget.pb-pc pb) sv (PBudget.pb-cert pb) (PBudget.pb-ff pb) (inv-run wf) req feq refl refl refl pc′ fb′ rq′ sq′)
    region-fetch n ev env prog fs s (instr-load (s-word (p-slot sl)) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-slot sl r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-load (s-word (p-rec k)) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-lrec k r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-load (s-addr-slot sl) r) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-lea sl r) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-load (s-code k) r) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-store r (p-slot sl)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-stsl r sl) cc pb wf h ftq fl
    region-fetch n ev env prog fs s (instr-store r (p-rec k)) cc pb wf h ftq fl = shared-step region-ops n (region-agree n) ev env prog fs s _ (sh-rec r k) cc pb wf h ftq fl
    region-fetch n ev env prog fs s instr-call-closure cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    -- (plan 0.159 step 4a) a SigOp called with words pushed: its callee's room the credit its check armed
    region-fetch {hv} n ev env prog fs s (instr-sigop si) cc pb wf h ftq fl =
      sigop-step n (region-agree n) ev env prog fs s si cc
        (subst (CFC.HeapView.hfront hv + slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤_) (sym (CFC.FlatCorr.sp-eq (dataCorr cc)))
           (pb-words pb (pb-in-z pb ftq refl) (proj₁ (pb-in-i pb ftq refl))))
        (pb-str (instr-sigop si) pb ftq refl refl (λ _ _ _ → proj₂) refl) wf h ftq
    region-fetch n ev env prog fs s instr-save-closure-reg cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-alloc-heap ar k) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-free-heap k) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-free-chain k a b) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-list (l-take d k)) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-list (l-give d k)) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-list (l-bump d k)) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    -- ★ (D833 option a) A PUSH FUNCTION'S ALLOCATION UNDER THE STACK POINTER: the arch's check and bump (`bumpt-step`),
    -- the region past it at the extended view, no credit, the frontier owed (`PushRegion.pb-bump`); or out of room
    region-fetch {hv} n ev env prog fs s (instr-list (l-bumpt d k)) cc pb wf h ftq fl =
      go (bumpt-step prog fs s d k cc h (PBudget.pb-started pb) ftq gk regs-real
            (wf-regs (inv-wf wf) Input1) (inv-closure wf) (λ i → wf-regs (inv-wf wf) (Gp i))
            (λ hl _ → wf-heap (inv-wf wf) hl) (wf-stack (inv-wf wf))
            (λ hl eq → wf-fresh (inv-wf wf) hl (≤-reflexive (sym eq)))
            (sp-range (dataCorr cc)))
      where
        I = instr-list (l-bumpt d k)
        gk = FlatMachine.straight-ok I fs (step-ok prog fs I (inv-run wf) h ftq)
        sp = FlatMachine.straight-pass I fs gk
        hpost : halted (floc (flat-exec-instr I prog fs)) ≡ false
        hpost = subst (λ t → halted (floc t) ≡ false) (sym sp) h
        -- (run out of room at its check: no event yet)
        out : ∀ c s' → exec c (compile-trace prog) s ≡ just s' → xhalted s' ≡ false
            → Exhausts (compile-trace prog) s' → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                   (event-of I fs ▹ flat-events n prog (flat-exec-instr I prog fs)) (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) M)
        out c s' ex hs' ft' =
          c + 1 , subst (λ o → AgreeAt o (flat-events n prog (flat-exec-instr I prog fs))
                                         (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) (c + 1))
                        (sym (trans (block-run-exec ev env (LocState.ev-log (floc fs)) c 1 (compile-trace prog) s ex hs')
                                    (RT.run-events-exhausted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s'
                                       (proj₁ ft') hs' (proj₁ (proj₂ ft')) (proj₂ (proj₂ ft')))))
                        (inj₂ (refl , proj₁ (flat-events n prog (flat-exec-instr I prog fs)) , refl))
        go : _ → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                   (event-of I fs ▹ flat-events n prog (flat-exec-instr I prog fs)) (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) M)
        go (inj₁ (rm , c , s′ , ex , cc′)) =
          ccc-step-c n (region-agree n) ev env prog fs s I c z≤n (s′ , ex , cc′)
            (λ _ → subst (PBudget _ prog) (sym sp)
                     (pb-bump-go pb ftq (pb-in-i pb ftq refl)
                        (subst (CFC.HeapView.hfront hv + slots k ≤_) (CFC.FlatCorr.sp-eq (dataCorr cc)) (CFC.Fresh.fr-room rm))
                        refl refl))
            wf ftq h refl tt tt hpost
        go (inj₂ (c , s' , ex , hs' , ft')) = out c s' ex hs' ft'
    -- ★ (D833 option a) …AND ITS LIMIT'S READ: the arch's compare (`fits-step`), the frontier below the limit again
    -- (`PushRegion.pb-fits`); or out of room
    region-fetch {hv} n ev env prog fs s (instr-list l-fits) cc pb wf h ftq fl =
      go (fits-step prog fs s cc h (PBudget.pb-started pb) ftq)
      where
        I = instr-list l-fits
        gk = FlatMachine.straight-ok I fs (step-ok prog fs I (inv-run wf) h ftq)
        sp = FlatMachine.straight-pass I fs gk
        hpost : halted (floc (flat-exec-instr I prog fs)) ≡ false
        hpost = subst (λ t → halted (floc t) ≡ false) (sym sp) h
        -- (run out of room at its check: no event yet)
        out : ∀ c s' → exec c (compile-trace prog) s ≡ just s' → xhalted s' ≡ false
            → Exhausts (compile-trace prog) s' → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                   (event-of I fs ▹ flat-events n prog (flat-exec-instr I prog fs)) (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) M)
        out c s' ex hs' ft' =
          c + 1 , subst (λ o → AgreeAt o (flat-events n prog (flat-exec-instr I prog fs))
                                         (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) (c + 1))
                        (sym (trans (block-run-exec ev env (LocState.ev-log (floc fs)) c 1 (compile-trace prog) s ex hs')
                                    (RT.run-events-exhausted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s'
                                       (proj₁ ft') hs' (proj₁ (proj₂ ft')) (proj₂ (proj₂ ft')))))
                        (inj₂ (refl , proj₁ (flat-events n prog (flat-exec-instr I prog fs)) , refl))
        go : _ → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                   (event-of I fs ▹ flat-events n prog (flat-exec-instr I prog fs)) (ctrl-of I + flat-ctrls n prog (flat-exec-instr I prog fs)) M)
        go (inj₁ (c , s′ , ex , cc′ , fit)) =
          ccc-step-c n (region-agree n) ev env prog fs s I c z≤n (s′ , ex , cc′)
            (λ _ → subst (PBudget hv prog) (sym sp) (pb-fits-go pb ftq (pb-in-i pb ftq refl) fit))
            wf ftq h refl tt tt hpost
        go (inj₂ (c , s' , ex , hs' , ft')) = out c s' ex hs' ft'
    region-fetch n ev env prog fs s (instr-ctrl (c-call-fn g)) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-ctrl (c-start b r)) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    region-fetch n ev env prog fs s (instr-ctrl c-leave) cc pb wf h ftq fl = ⊥-elim (not-plain (pb-in-i pb ftq refl))
    -- ★ OWED (the other tree walks W1, discharged by W2–W4): a walk's checked push in its region (`push-room` then the
    -- push; `PushRegion`'s step from the check, the arch's block step of `push-room ++ push`)
    -- (the other tree walks W2) a walk's checked push
    region-fetch n ev env prog fs s (instr-ctrl (c-push r)) cc pb wf h ftq fl =
      cpush-run n (region-agree n) ev env prog fs s I cp-push (pv-pushed v step-eq)
        (λ sl ln → cpush-step prog fs s r cc h ftq regs-real rd sl ln) cc pb wf h ftq
      where
        I = instr-ctrl (c-push r)
        v = readReg (regs (floc fs)) r
        rd-of : ∀ b → LocState.faulted (floc (push-if (just false) (ifRd b (just v)) fs)) ≡ false → b ≡ true
        rd-of true  _ = refl
        rd-of false ()
        rd : regRd (floc fs) r ≡ true
        rd = rd-of (regRd (floc fs) r) (step-ok prog fs I (inv-run wf) h ftq)
        step-eq : flat-exec-instr I prog fs ≡ push-word v fs
        step-eq = cong (λ b → push-if (just false) (ifRd b (just v)) fs) rd
    region-fetch n ev env prog fs s (instr-ctrl (c-push-at r k)) cc pb wf h ftq fl =
      cpush-run n (region-agree n) ev env prog fs s I cp-at pv
        (λ sl ln → cpush-at-step prog fs s r k pa cc h ftq sl ln) cc pb wf h ftq
      where
        I = instr-ctrl (c-push-at r k)
        pa = push-at-view prog fs s r k cc (inv-run wf) h ftq
        pv = pa-view pa

    -- Per-instruction dispatch (with-free constructor matching on `i`). c-label is a
    -- CCC step (event-of []; flat-exec-instr leaves `floc` unchanged so halted-post =
    -- h). All other `i` route to the residual for now.
    events-running-fetch : ∀ {hv : HeapView} n (ev : RT.EvExtractor) (env : RT.ArithEnv)
                             prog fs s i → CompiledCorr hv prog fs s → Budget hv prog fs → FlatInv ev env prog fs → halted (floc fs) ≡ false
                         → fetch prog (fpc fs) ≡ just i → RegsAt hv prog fs s
                         → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                               (event-of i fs ▹ flat-events n prog (flat-exec-instr i prog fs)) (ctrl-of i + flat-ctrls n prog (flat-exec-instr i prog fs)) M)
    -- The straight-line CCC cases: register moves / reg-ops / tag loads / c-label all
    -- leave `halted` untouched (exec-abstract is a `record {regs=…}` or flat-exec-instr
    -- just bumps fpc), so halted-post = h and event-of = [] (refl). Each feeds its PROVEN
    -- block-step lemma directly to ccc-step-bs (no block-step-any dispatcher — deleted).
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-reg r′) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-reg r′ r) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-reg-op out-nz) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-nz) cc bg wf h ftq fl
    -- (plan 0.159) `out-z` and the scratch drop: past their gates (the run's: `straight-ok`), the arch's step
    events-running-fetch {hv} n ev env prog fs s (instr-reg-op out-z) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-z) cc bg wf h ftq fl
    -- (a comparison's answer read as the tag it is: no code, past its gate the same word)
    events-running-fetch {hv} n ev env prog fs s (instr-reg-op (r-bit d)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-bit d) cc bg wf h ftq fl
    -- D813: the chain's link, past its gate, the arch's step
    events-running-fetch {hv} n ev env prog fs s (instr-list (l-link r w)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-link r w) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-list (l-next r w)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-next r w) cc bg wf h ftq fl
    -- (plan 0.159 P1) what the arch layer does not cover: no covered program holds one (`RunLow.covered-at`)
    events-running-fetch {hv} n ev env prog fs s (instr-list (l-take d k)) cc bg wf h ftq fl = ⊥-elim (covered-at prog fs (instr-list (l-take d k)) (inv-run wf) ftq)
    events-running-fetch {hv} n ev env prog fs s (instr-list (l-give d k)) cc bg wf h ftq fl = ⊥-elim (covered-at prog fs (instr-list (l-give d k)) (inv-run wf) ftq)
    events-running-fetch {hv} n ev env prog fs s (instr-list (l-bump d k)) cc bg wf h ftq fl = ⊥-elim (covered-at prog fs (instr-list (l-bump d k)) (inv-run wf) ftq)
    -- (D833 option a) a push function's own allocation and its limit's read: in a region only
    events-running-fetch {hv} n ev env prog fs s (instr-list (l-bumpt d k)) cc bg wf h ftq fl =
      ⊥-elim (PZR.out-push (Budget.bg-pc bg) (fpc fs) _ ftq refl (outZ-in (Budget.bg-out bg)))
    events-running-fetch {hv} n ev env prog fs s (instr-list l-fits) cc bg wf h ftq fl =
      ⊥-elim (PZR.out-push (Budget.bg-pc bg) (fpc fs) _ ftq refl (outZ-in (Budget.bg-out bg)))
    -- (plan 0.159 arm 2) the push mode's: owed (`FlatCore.PushOwed`)
    -- ★ (plan 0.159 C3) a push region entered: its check passed, its invariant (`PushRegion.pb-enter`)
    events-running-fetch {hv} n ev env prog fs s (instr-list (l-room k)) cc bg wf h ftq fl =
      lroom-run n (region-agree n) ev env prog fs s k cc wf h (Budget.bg-started bg) ftq
        (λ chk → pb-enter bg ftq refl refl refl chk refl refl refl refl refl)
    -- (the other tree walks W5) a checked push: in a region only (its steps `cpush-run`'s)
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-push r)) cc bg wf h ftq fl =
      ⊥-elim (PZR.out-push (Budget.bg-pc bg) (fpc fs) _ ftq refl (outZ-in (Budget.bg-out bg)))
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-pop r)) cc bg wf h ftq fl =
      ⊥-elim (PZR.out-push (Budget.bg-pc bg) (fpc fs) _ ftq refl (outZ-in (Budget.bg-out bg)))
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-push-at r k)) cc bg wf h ftq fl =
      ⊥-elim (PZR.out-push (Budget.bg-pc bg) (fpc fs) _ ftq refl (outZ-in (Budget.bg-out bg)))
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-keep r)) cc bg wf h ftq fl =
      ⊥-elim (PZR.out-push (Budget.bg-pc bg) (fpc fs) _ ftq refl (outZ-in (Budget.bg-out bg)))
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-call-top f)) cc bg wf h ftq fl =
      ⊥-elim (PZR.out-push (Budget.bg-pc bg) (fpc fs) _ ftq refl (outZ-in (Budget.bg-out bg)))
    events-running-fetch {hv} n ev env prog fs s (instr-reg-op (r-dead d)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-dead d) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-word (p-slot slot)) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-slot slot r) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-store r (p-slot slot)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-stsl r slot) cc bg wf h ftq fl
    -- THE FOUR FRAME OPS ARE UNREACHABLE (plan 0.54 rung D, item 2): `ir-to-trace`
    -- emits none of them, and `FlatInv` carries `Emitted prog`. See `FrameFree`.
    -- D470/D472: the allocator record's words. The record's gate is open (the
    -- record is mapped, so the counter is past it); a load reads a written cell
    -- (else it faults, and the run does not), a store one of the record's.
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-word (p-rec k)) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-lrec k r) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-store r (p-rec k)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-rec r k) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-alloc-heap ar k) cc bg wf h ftq fl =
      ccc-step-bs n (events-agree n) ev env prog fs s (instr-alloc-heap ar k)
        (bs-alloc-heap bss prog fs s ar k cc h ftq
           (FlatMachine.straight-ok (instr-alloc-heap ar k) fs (step-ok prog fs (instr-alloc-heap ar k) (inv-run wf) h ftq))
           regs-real
           (wf-regs (inv-wf wf) Input1)
           (inv-closure wf)
           (λ i → wf-regs (inv-wf wf) (Gp i))
           (λ hl _ → wf-heap (inv-wf wf) hl) (wf-stack (inv-wf wf))
           (λ hl eq → wf-fresh (inv-wf wf) hl (≤-reflexive (sym eq)))
           -- the allocation's room, from the budget (plan 0.123 A.4 step 5)
           (fresh-of bg (dataCorr cc) ftq)
           (sp-range (dataCorr cc)))
        -- (its destination past the gate, the run's: `straight-ok`, so the step is the plain one)
        (λ _ → bg-alloc bg ftq refl refl refl
                  (cong fpc (FlatMachine.straight-pass (instr-alloc-heap ar k) fs
                    (FlatMachine.straight-ok (instr-alloc-heap ar k) fs (step-ok prog fs (instr-alloc-heap ar k) (inv-run wf) h ftq))))
                  (straight-frame (instr-alloc-heap ar k) fs)
                  (fret-straight (instr-alloc-heap ar k) fs) (straight-saved (instr-alloc-heap ar k) fs)) wf ftq h refl tt tt
        (subst (λ t → halted (floc t) ≡ false)
               (sym (FlatMachine.straight-pass (instr-alloc-heap ar k) fs
                      (FlatMachine.straight-ok (instr-alloc-heap ar k) fs (step-ok prog fs (instr-alloc-heap ar k) (inv-run wf) h ftq))))
               h)
    -- a free (plan 0.146: the new image emits one), past its gate (D470, the run is sound): no code
    events-running-fetch {hv} n ev env prog fs s (instr-free-heap k) cc bg wf h ftq fl =
      ccc-step-bs n (events-agree n) ev env prog fs s (instr-free-heap k) (bs-free-heap bss prog fs s k cc h ftq gk)
        (λ _ → bg-str _ bg ftq refl refl refl refl) wf ftq h refl tt tt hpost
      where gk = free-gate prog fs k (inv-run wf) h ftq
            hpost : halted (floc (flat-exec-instr (instr-free-heap k) prog fs)) ≡ false
            hpost = subst (λ t → halted (floc t) ≡ false) (sym (FlatMachine.straight-pass (instr-free-heap k) fs gk)) h
    -- D642: the chain free: past its gate and not faulting (the run's), its block step
    events-running-fetch {hv} n ev env prog fs s (instr-free-chain k cf cl) cc bg wf h ftq fl =
      ccc-step-bs n (events-agree n) ev env prog fs s (instr-free-chain k cf cl) (bs-free-chain bss prog fs s k cc h ftq gk nf)
        (λ _ → bg-str _ bg ftq refl refl refl refl) wf ftq h refl tt tt hpost
      where ok = step-ok prog fs (instr-free-chain k cf cl) (inv-run wf) h ftq
            g-of : ∀ b → LocState.faulted (floc (FlatMachine.straight-at {FS} b (instr-free-chain k cf cl) fs)) ≡ false → b ≡ true
            g-of true  _ = refl
            g-of false ()
            gk = g-of (FlatMachine.gate-ok {FS} (instr-free-chain k cf cl) (floc fs) (falloc fs)) ok
            nf : LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-free-chain k cf cl) fs)) ≡ false
            nf = subst (λ t → LocState.faulted (floc t) ≡ false) (FlatMachine.straight-pass {FS} (instr-free-chain k cf cl) fs gk) ok
            hpost : halted (floc (flat-exec-instr (instr-free-chain k cf cl) prog fs)) ≡ false
            hpost = subst (λ t → halted (floc t) ≡ false) (sym (FlatMachine.straight-pass {FS} (instr-free-chain k cf cl) fs gk))
                      (trans (AbstractExec.chain-halt {FS} k (suc (next-heap-ref (falloc fs))) (readReg (regs (floc fs)) cf) (readReg (regs (floc fs)) cl) (floc fs) (falloc fs) nf) h)
    -- D643/D644: a register SigOp: past its gate (the run's), its block step
    events-running-fetch {hv} n ev env prog fs s (instr-reg-op (r-sigop si as d)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-sigop si as d) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-word (p-at r′ k)) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-at r′ k r) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-store r (p-at r′ k)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-st r r′ k) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-addr-at r′ k) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-addr r′ k r) cc bg wf h ftq fl
    -- (the other tree walks W1) a walk's last zero check opens its region (`PushRegion.pb-open`): no code (the arch's
    -- `zroom-step`), the region's engine on; every other check the main budget's
    events-running-fetch {hv} n ev env prog fs s (instr-room k) cc bg wf h ftq fl =
      opening (PZ.PushCert.zone (Budget.bg-pc bg) (suc (fpc fs))) refl
      where
        Ev : Set
        Ev = Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
               (event-of (instr-room k) fs ▹ flat-events n prog (flat-exec-instr (instr-room k) prog fs))
               (ctrl-of (instr-room k) + flat-ctrls n prog (flat-exec-instr (instr-room k) prog fs)) M)
        opened : k ≡ r0 → PZ.PushCert.zone (Budget.bg-pc bg) (suc (fpc fs)) ≡ PZ.z-in → fetch prog (fpc fs) ≡ just (instr-room k) → Ev
        opened refl zi f = ccc-step-c n (region-agree n) ev env prog fs s (instr-room r0) (proj₁ z) z≤n (proj₂ z)
                             (λ _ → pb-open bg f zi refl (straight-frame (instr-room r0) fs) refl
                                      (fret-straight (instr-room r0) fs) (straight-saved (instr-room r0) fs))
                             wf f h refl tt tt h
          where z = zroom-step prog fs s cc f
        shut : ∀ {z} → PZ.PushCert.zone (Budget.bg-pc bg) (suc (fpc fs)) ≡ z → (z ≡ PZ.z-in → ⊥) → PZ.PushCert.zone (Budget.bg-pc bg) (suc (fpc fs)) ≡ PZ.z-in → ⊥
        shut e ne zi = ne (trans (sym e) zi)
        opening : ∀ z → PZ.PushCert.zone (Budget.bg-pc bg) (suc (fpc fs)) ≡ z → Ev
        opening PZ.z-in  e = opened (open-r0 bg ftq e) e ftq
        opening PZ.z-out e = room-check-step n (events-agree n) ev env prog fs s k cc bg wf h ftq (shut e λ ())
        opening PZ.z-pro e = room-check-step n (events-agree n) ev env prog fs s k cc bg wf h ftq (shut e λ ())
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-const fits-int v) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-int v r) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-const fits-float v) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-flt v r) cc bg wf h ftq fl
    -- plan 0.61: a stack POINTER now has an address, so lea-slot routes.
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-addr-slot slot) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-lea slot r) cc bg wf h ftq fl
    -- D096: the code address is RESOLVED now, so this dispatches on the scan
    -- exactly as `cjmp-step` does — and the two scans agree by `find-thunk-corr`,
    -- which has been sitting in `FlatComposition` waiting for its consumer since
    -- Plan 0.63. The missing-body route is ruled out by the emitter.
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-code k) r) cc bg wf h ftq fl =
      go (find-thunk prog k) refl
      where
        go : ∀ (mj : Maybe ℕ) → find-thunk prog k ≡ mj
           → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                 (event-of (instr-load (s-code k) r) fs
                   ▹ flat-events n prog (flat-exec-instr (instr-load (s-code k) r) prog fs)) (ctrl-of (instr-load (s-code k) r) + flat-ctrls n prog (flat-exec-instr (instr-load (s-code k) r) prog fs)) M)
        go (just j) fteq =
          ccc-step-bs {hv} n (events-agree n) ev env prog fs s (instr-load (s-code k) r)
            (bs-load-code-addr bss prog fs s r k (blk-off prog j) cc h ftq
               (trans (find-label-def (compile-trace prog) (thunk k))
                      (find-thunk-corr prog (e-thunk k) 0 j fteq)) regs-real ok) {cp = cc , proj₂ fl}
            (λ _ → bg-str _ bg ftq refl refl refl refl) wf ftq h refl tt tt (load-halt (s-code k) r fs ok h)
          where ok = load-regs prog fs (s-code k) r (inv-run wf) h ftq refl
        go nothing fteq = ⊥-elim (no-body (proj₂ (has-body)))
          where
            has-body : Σ ℕ (λ j → find-thunk prog k ≡ just j)
            has-body = code-addr-has-body prog fs k r (inv-run wf) ftq
            no-body : ∀ {j : ℕ} → find-thunk prog k ≡ just j → ⊥
            no-body e = nj (trans (sym fteq) e)
              where nj : ∀ {A : Set} {j : ℕ} → nothing ≡ just j → A
                    nj ()
    -- (D769: past `Input1`'s check, the plain save)
    events-running-fetch {hv} n ev env prog fs s instr-save-closure-reg cc bg wf h ftq fl =
      ccc-step-bs {hv} n (events-agree n) ev env prog fs s instr-save-closure-reg (bs-save-closure-reg bss prog fs s cc h ftq io) {cp = cc , io}
        (λ _ → bg-plain bg ftq refl refl refl (cong fpc se) (cong (λ t → FrameSemantics.frame-base FS (current-frame (falloc t))) se) (cong fret se) (cong (λ t → saved-frames (falloc t)) se))
        wf ftq h refl tt tt (trans (cong (λ t → halted (floc t)) se) h)
      where io = save-closure-in1-ok prog fs (inv-run wf) h ftq
            se : flat-exec-instr instr-save-closure-reg prog fs ≡ FlatMachine.do-save-closure {FS} fs
            se = cong (λ b → FlatMachine.save-closure-at {FS} b fs) io
    -- Trivial cata bookkeeping (blk-len 0, flat identity): proven block-step ⇒ ccc-step-bs.
    events-running-fetch {hv} n ev env prog fs s (instr-load (s-tag k) r) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-tag k r) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-label m)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-label m) cc bg wf h ftq fl
    -- Plan 0.63 step 2a: NEITHER CLOSURE MARKER HAS A PRODUCER yet
    -- (`ir-to-trace` is main-only), and both now MOVE THE FRAME — the body's
    -- `subq`/`addq` reservation rides on them. So both route absurdly, via
    -- the same `Emitted`/`FrameFreeI` fence as the frame ops themselves.
    -- What replaces these when the bodies land (2b-2d): `c-thunk` composes a
    -- `step-label` fetch with `block-step-alloc-stack` (its freshness premises
    -- coming from `untouched` + the high-water mark, plus the honest
    -- `stack-room`); `c-ret` additionally needs the `FlatCorr` component
    -- relating the ghost `fret` to the machine stack.
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-entry m b)) cc bg wf h ftq fl =
      thunk-step n (events-agree n) ev env prog fs s m b cc bg wf h ftq
    -- plan 0.107: the START is at pc 0 only, and the correspondence runs after
    -- it — the per-arch start lemma is where its lowering is proved.
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-start b rsv)) cc bg wf h ftq fl =
      ⊥-elim (start-behind prog fs b rsv (inv-run wf) (inv-started wf) ftq)
    -- D320: the program LEAVES — both machines end the run, `returned`.
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl c-leave) cc bg wf h ftq fl =
      leave-step n ev env prog fs s cc h ftq
    -- D245: the direct call of a program function.
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-call-fn f)) cc bg wf h ftq fl =
      callfn-step n (events-agree n) ev env prog fs s f cc bg wf h ftq
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-ret b)) cc bg wf h ftq fl =
      ret-step n (events-agree n) ev env prog fs s b cc bg wf h ftq
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-jmp m)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-jmp m) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-branch-tag-zero m)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-btag m) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-ctrl (c-branch-reg r z m)) cc bg wf h ftq fl = shared-step budget-ops n (events-agree n) ev env prog fs s _ (sh-breg r z m) cc bg wf h ftq fl
    events-running-fetch {hv} n ev env prog fs s (instr-sigop si) cc bg wf h ftq fl = 
      sigop-step n (events-agree n) ev env prog fs s si cc (sigop-room bg (dataCorr cc) ftq) (bg-spent-str _ bg ftq refl refl refl) wf h ftq
    -- (`instr-loop`, `instr-case-on-tag` and `lea-indexed` had absurd routes
    -- here — no producer — until plan 0.135 deleted them from the machine.)
    -- `instr-call-closure` — GENUINELY EMITTED (`apply`), and a MODEL gap rather
    -- than a proof gap: the abstract semantics is the IDENTITY while the concrete
    -- `call *0x8(%r12)` transfers control. Closing it needs the abstract machine to
    -- model the call, not more proof effort here.
    events-running-fetch {hv} n ev env prog fs s instr-call-closure cc bg wf h ftq fl =
      call-step n (events-agree n) ev env prog fs s cc bg wf h ftq fl


  -- Plan 0.107, D488: THE START, THEN THE RUN. The correspondence's induction
  -- begins ONE STEP IN — after the start, which no step returns to
  -- (`inv-started`). The start checks for itself (`start-step`): with room it
  -- lands in the correspondence past it, where a check is next (it is a
  -- boundary), so the budget there is the layout's (`bg-boundary`) and the run
  -- from there is `events-agree`'s; without room the concrete run ends
  -- `exhausted` before any event — a run that RAN OUT of the flat one.
  events-agree-start : ∀ {hv : HeapView} N (ev : RT.EvExtractor) (env : RT.ArithEnv) prog fs s b rsv
    → CompiledCorr hv prog fs s
    → FlatWF fs → sv-below (next-heap-ref (falloc fs)) (fclosure fs) → ClosB fs
    → ev ≡ ev-arch → ArithTable prog env → RunAt prog fs
    → halted (floc fs) ≡ false
    → fetch prog (fpc fs) ≡ just (instr-ctrl (c-start b rsv))
    → CFC.HeapView.hfront hv ≡ heap-base + rec-size * slot-size
    → fret fs ≡ []
    → LocState.left (floc fs) ≡ false
    → CFC.HeapView.hstarted hv ≡ false
    → CFC.HeapView.lo hv ≡ rreg s sp-reg
    → Σ ℕ (λ M → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) M (compile-trace prog) s)
                 (flat-events (suc N) prog fs) (flat-ctrls (suc N) prog fs) M)
  events-agree-start {hv} N ev env prog fs s b rsv cc wf cl clb evq envq run h ftq h0 nf lf0 nst lo-eq
    with start-step prog fs s b rsv run cc h ftq h0 nf nst lo-eq
  ... | inj₁ (c , s′ , ex , hv′ , st′ , fl′ , lim′ , cc′) =
    suc c + proj₁ rec
    , subst (λ o → AgreeAt (RT.run-events ev env (LocState.ev-log (floc fs)) (suc c + proj₁ rec) (compile-trace prog) s)
                           o (flat-ctrls (suc N) prog fs) (suc c + proj₁ rec))
            (sym step-eq) (agree-pre [] pre-eq bound (proj₂ rec))
    where
      i = instr-ctrl (c-start b rsv)
      fs₁ = flat-exec-instr i prog fs
      -- the post-start invariant, from the flat-machine theorems; the start
      -- is behind it now (its pc is one past)
      nxt = low-step-image prog fs i run ftq h (λ _ ())
      inv₁ : FlatInv ev env prog fs₁
      inv₁ = record
        { inv-wf      = flat-wf-step i prog fs wf
        ; inv-closure = cl-step i prog fs wf cl
        ; inv-clb     = clb-step i prog fs (run-ptr-bounds prog fs run) cl clb
        ; inv-ev      = evq
        ; inv-env     = envq
        ; inv-run     = proj₁ nxt
        ; inv-started = proj₂ nxt
        ; inv-left    = trans (LL.flat-exec-instr-left i tt prog fs) lf0
        }
      -- the start is a boundary: its check comes next, where nothing is owed
      bg₁ : Budget hv′ prog fs₁
      bg₁ = bg-start run ftq st′ fl′ refl (dataCorr cc′) lim′ nf
      rec = events-agree N ev env prog fs₁ s′ cc′ bg₁ inv₁ (regs-post {hv′} prog fs i s′ run ftq tt tt)
      pre-eq : RT.run-events ev env (LocState.ev-log (floc fs)) (suc c + proj₁ rec) (compile-trace prog) s
             ≡ RT.run-events ev env (LocState.ev-log (floc fs₁)) (proj₁ rec) (compile-trace prog) s′
      pre-eq = block-run-exec ev env (LocState.ev-log (floc fs)) (suc c) (proj₁ rec) (compile-trace prog) s ex
                 (trans (CFC.FlatCorr.halt-eq (dataCorr cc′)) h)
      step-eq : flat-events (suc N) prog fs ≡ flat-events N prog fs₁
      step-eq rewrite h | ftq = refl
      step-ctrls : flat-ctrls (suc N) prog fs ≡ ctrl-of i + flat-ctrls N prog fs₁
      step-ctrls rewrite h | ftq = refl
      bound : flat-ctrls N prog fs₁ ≤ suc (proj₁ rec)
            → flat-ctrls (suc N) prog fs ≤ suc (suc c + proj₁ rec)
      bound b′ = ≤-trans (≤-reflexive step-ctrls) (s≤s (≤-trans b′ (s≤s (m≤n+m (proj₁ rec) c))))
  ... | inj₂ (c , s′ , ex , hs′ , ft′) =
    c + 1 , subst (λ o → AgreeAt o (flat-events (suc N) prog fs) (flat-ctrls (suc N) prog fs) (c + 1))
                  (sym (trans (block-run-exec ev env (LocState.ev-log (floc fs)) c 1 (compile-trace prog) s ex hs′)
                              (RT.run-events-exhausted ev env (LocState.ev-log (floc fs)) 0 (compile-trace prog) s′
                                 (proj₁ ft′) hs′ (proj₁ (proj₂ ft′)) (proj₂ (proj₂ ft′)))))
                  (inj₂ (refl , proj₁ (flat-events (suc N) prog fs) , refl))
