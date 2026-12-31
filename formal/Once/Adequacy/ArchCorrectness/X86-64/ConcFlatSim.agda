-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.ConcFlatSim  (Plan 0.54 rung D / D4.3)
--
-- Wiring the recovered flat↔x86-64 refinement cluster (FlatSimulation +
-- FlatCorrespondence + FlatComposition + StepLemmas) toward the apex
-- `x86-64-conc-flat-sim`. This module is the ASSEMBLY layer:
--
--   * `ccc-step-bs` — the CCC engine: given a `BlockStep` (one flat step ↔
--     `X.exec` of its compiled x86 block, preserving `CompiledCorr`), mirror it
--     into run-events (block-run-exec) and recurse (events-agree). Each fetched
--     AbstractInstr feeds its PROVEN `block-step-*` lemma directly (moves/reg-ops/
--     label straight through; c-jmp/load-store-indirect case their
--     witness then feed the proven lemma, WF/liveness bad-cases as named residuals).
--     No `block-step-any` dispatcher / `block-step-rest` catch-all — deleted.
--
-- Parameterised exactly like FlatSimulation (FS + the heap-address encoding),
-- so the concrete instantiation (x86-64-frame-semantics + the heap layout) is
-- supplied once, at the point this feeds `conc-flat-sim`.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Label using (once)
open import Once.CCC.Target.X86-64.Syntax using
  (slot-size; slots; reg; imm; mem; base+disp; mov; lea; add; sub; sbb; imul; imul3; imul1; sar; leax; leai; jb-fwd2; je-fwd3; local-3; cmp; test; jmp; je; jne; call; call-sym; ret; push; pop; nop; ud2; syscall; label; call-l; jbe-fwd; local-1; jbe-fwd2; local-2; cqto; idiv; setcc; movzb; jcc; clr; ja-sym; jae-sym)
open import Once.Target.X86-64.PhysReg using (Reg; rsp; rdi; rax; rsi)
import Once.Target.GpOrder
import Once.Target.X86-64.PhysReg
open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _≡ᵇ_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
-- …and the pieces the RESOURCE parameter's type needs. Imported UNAPPLIED, so
-- the module's own `FS`/`word-eq` can be threaded into them by Agda's
-- telescoping (`RC.RunAt o FS word-eq …`) — a parameter's type is elaborated
-- before the body, where the applied `open import … FS word-eq` has not run.
import Data.Maybe.Relation.Unary.All
open import Data.Maybe using (just)
-- …and the pieces the LITERAL parameters' types need (phase D), likewise
-- imported before the module header.
open import Once.Type using (fits-int; fits-float)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Float.Decimal using (Decimal)
open import Data.Integer.Base using (ℤ)
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; instr-ctrl; c-ret; instr-load; s-tag; s-const; AbstractReg; module Room)
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Once.CCC.Target.X86-64.Semantics as X
import Once.Adequacy.ArchCorrectness.X86-64.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.X86-64.FlatSimulation as FSim
import Once.Adequacy.ArchCorrectness.X86-64.RunContext as RC
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RL

-- Plan 0.63 (D089): parameterised by the DEFINITION'S identity, which keys its
-- labels. `o` is constant for a whole definition, so it belongs on the module
-- rather than on every lemma — which is what keeps the statements below
-- UNCHANGED: the emitter is imported APPLIED, so each call site reads as before.
open import Once.Spec.Name using (CanonicalName)

open import Once.SigOp.Declared using (DeclaredIn)
import Once.IR.Semantics.Trace
import Data.List.Relation.Unary.All
import Once.SigOp.Info
import Once.Arith.Machine.TwoAddr
import Once.CCC.Target.X86-64.RegSigop
import Once.CCC.Target.X86-64.AbstractToX86
import Data.Bool.Base
open import Data.Product.Base using (Σ)
import Once.Adequacy.CPU.X86-64.ABIMachine
import Once.Memory.RuntimeContract
import Once.CCC.Target.X86-64.RuntimeParams
import Once.Adequacy.CPU.Implements
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalDeclared
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalEvent
import Once.Target.ABI.Window
import Once.CCC.Codegen.StackDepth
open import Once.CCC.FrameSemantics using (fs-numerics)
open import Once.Target.Arch using (x86-64; arch-numerics)
import Data.Bool
module Once.Adequacy.ArchCorrectness.X86-64.ConcFlatSim (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  -- …and the float format pinned to this target's, the companion of `word-eq`
  -- (plan 0.73, D113). Passed straight through to `FlatSimulation`, which is
  -- where the emitter's `round binary64` and the machine's `float-format FS`
  -- have to be shown to be the same number.
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  -- …and its register count (plan 0.159 R4, D530): `fs-gp FS` is the `gp-k` of this
  -- target's roles, so every register the flat machine admits is one it has
  (gp-eq : FrameSemantics.fs-gp FS ≡ Once.Target.GpOrder.size Once.Target.X86-64.PhysReg.gp-order)
  -- …and its caller-saved block (plan 0.166 step 5, D791): a buffer SigOp may write the order's block
  (sclob-eq : FrameSemantics.fs-sclob FS ≡ Once.Target.GpOrder.sclob Once.Target.X86-64.PhysReg.gp-order)
  -- D643: the frame semantics computes inline the SigOps this arch does (`refl` at x86-64's)
  (rsig-eq : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B)
           → ∀ ls → FrameSemantics.fs-rsig FS si ls ≡ Data.Bool._∨_ (Once.Arith.Machine.TwoAddr.TwoAddr.inline? Once.CCC.Target.X86-64.RegSigop.arch si) (Once.Arith.Machine.TwoAddr.TwoAddr.inlineL Once.CCC.Target.X86-64.RegSigop.arch si ls))
  -- decision b: the frame semantics kills `Output`/`Input1` where this arch's chain divides (`refl` at x86-64's)
  (rkill-eq : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B)
           → ∀ ls → FrameSemantics.fs-rkill FS si ls ≡ Once.Arith.Machine.TwoAddr.TwoAddr.killsL Once.CCC.Target.X86-64.RegSigop.arch si ls)
  -- PLAN 0.70 PHASE C: the machine is finite. Spelled out against this
  -- module's own `FS`, as the bounds below are — the `…X86-64.ResourceBounds`
  -- copies pin `x86-64-frame-semantics` and are the types the APEX threads.
  -- D765: `reg-range` (every register, REFUTED: `RegRangeRefuted`) and
  -- `ret-no-wrap` stood here. What they gave — `%rsp`, `%r15` and a return's
  -- caller base in range — are frame bases by the correspondence
  -- (`CompiledCorrespondence.InSpace`), so this is all that is taken: a frame
  -- base is a word (`ResourceBounds.frame-range`, from the platform contract).
  (frame-range : ∀ (f : FrameSemantics.Frame FS) → FrameSemantics.frame-base FS f < X.W.modulus)
  -- plan 0.111 S4 (c): a frame is in the stack's region, and aligned as the convention asks
  (in-stack : ∀ f → FrameSemantics.frame-base FS f ≤ Once.Memory.RuntimeContract.RuntimeContract.stack-upper Once.CCC.Target.X86-64.RuntimeParams.x86-64-runtime)
  (align-eq : suc (FrameSemantics.frame-align FS) ≡ 2)
  -- …and its numerics are the target's
  (num-eq : fs-numerics FS ≡ arch-numerics x86-64)
  -- THE LITERAL SEAM (phase D): an emitted immediate fits in a machine word.
  -- Each a theorem now (D765, continued): `…ResourceBounds.{tag,lit,float}-fits`.
  (tag-fits : ∀ {hv : FC.FlatCorrespondence.HeapView FS word-eq}
                (prog : AbstractTrace) (fs : FlatMachine.FlatState {FS})
                (s : X.State) (n : ℕ) (r : AbstractReg)
            → RL.RunLow o FS slot-size word-eq prog fs
            → FSim.CompiledCorrespondence.CompiledCorr o FS word-eq fmt-eq hv prog fs s
            → FlatMachine.fetch {FS} prog (FlatMachine.FlatState.fpc {FS} fs)
                ≡ just (instr-load (s-tag n) r)
            → n < X.W.modulus)
  (lit-fits : ∀ {hv : FC.FlatCorrespondence.HeapView FS word-eq}
                (prog : AbstractTrace) (fs : FlatMachine.FlatState {FS})
                (s : X.State) (v : ℤ) (r : AbstractReg)
            → RL.RunLow o FS slot-size word-eq prog fs
            → FSim.CompiledCorrespondence.CompiledCorr o FS word-eq fmt-eq hv prog fs s
            → FlatMachine.fetch {FS} prog (FlatMachine.FlatState.fpc {FS} fs)
                ≡ just (instr-load (s-const fits-int v) r)
            → Once.CCC.Machine.SMCore.AbstractExec.lit-value {FS} fits-int v < X.W.modulus)
  (float-fits : ∀ {hv : FC.FlatCorrespondence.HeapView FS word-eq}
                  (prog : AbstractTrace) (fs : FlatMachine.FlatState {FS})
                  (s : X.State) (v : Decimal) (r : AbstractReg)
              → RL.RunLow o FS slot-size word-eq prog fs
              → FSim.CompiledCorrespondence.CompiledCorr o FS word-eq fmt-eq hv prog fs s
              → FlatMachine.fetch {FS} prog (FlatMachine.FlatState.fpc {FS} fs)
                  ≡ just (instr-load (s-const fits-float v) r)
              → Once.CCC.Machine.SMCore.AbstractExec.lit-value {FS} fits-float v < X.W.modulus)
  -- plan 0.111 S3c (D769): the implementation's callees, and that they implement
  -- the world this frame semantics runs in: an external call is the callee's.
  (callees : Once.Adequacy.CPU.X86-64.ABIMachine.Callees)
  (implements : Once.Adequacy.CPU.Implements.Implements (FrameSemantics.fs-interp FS) callees)
  -- …and the room checks ran at its callees' declared words (D797: `refl` at the arch's instance)
  (rooms-eq : FrameSemantics.fs-rooms FS ≡ Once.Target.ABI.Window.rooms-of x86-64 (Once.Adequacy.CPU.Implements.Implements.needs implements))
  where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Bool using (true; false)
import Data.Bool
import Data.Unit
import Data.Sum
import Data.Nat
import Data.Nat.Base
import Once.Spec.Numerics
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong; cong₂)

open import Once.CCC.Machine.SMCore
open LocState using (halted; regs)
open MemOps {FS} using (readLoc)
open import Once.CCC.Machine.Flat
open FlatMachine {FS} using (FlatState; fetch; fetch-All; find-label; flat-exec-instr; module FlatState)
open FlatState using (floc; fpc)
import Once.CCC.Target.X86-64.Semantics as X
open import Once.Adequacy.ArchCorrectness.X86-64.StepLemmas using (fetch-exec; exec-cmp; je-exec; jne-exec; land)

-- `using`: an unrestricted application copies all of the simulation (and
-- the correspondence it re-exports) into this interface.
import Once.Adequacy.ArchCorrectness.X86-64.FlatSimulation
module FlatSimulation = Once.Adequacy.ArchCorrectness.X86-64.FlatSimulation o FS word-eq fmt-eq
  using (ZeroFlag; b-cmp-reg-imm; room-step-x86; zroom-step-x86; lroom-step-x86; cpush-step-x86; cpush-at-null-x86; cpush-at-word-x86; brc-taken; mem-taken; zf-taken; start-step-x86; x86-64-block-steps; x86-64-link-claim; xrreg; module C; module CompiledCorrespondence)
open FlatSimulation
open FlatSimulation.CompiledCorrespondence using (CompiledCorr; module CompiledCorr)
-- (D833 option a) a push function's allocation and its limit's read
import Once.Adequacy.ArchCorrectness.X86-64.PushAlloc
module PushAlloc = Once.Adequacy.ArchCorrectness.X86-64.PushAlloc o FS word-eq fmt-eq using (bumpt-step-x86; fits-step-x86)
import Once.Adequacy.ArchCorrectness.X86-64.RSigopStep
module RSigopStep = Once.Adequacy.ArchCorrectness.X86-64.RSigopStep o FS word-eq fmt-eq rsig-eq rkill-eq using (block-step-r-sigop; block-step-r-sigop-zf)
open FlatSimulation.CompiledCorrespondence.CompiledCorr using (dataCorr; pc-off)
open import Once.CCC.Machine.FlatStoreWF FS using
  ()
open C using ()
open C.FlatCorrespondence using (HeapView)
open C.FlatCorrespondence.HeapView using (hfront)
open import Data.Product.Base using (Σ; _,_; _×_)
open import Once.Adequacy.ArchCorrectness.X86-64.FlatComposition FS
  using (is-label?; skip-law; label-hit; label-miss; headView; module FlatComposition)
open FlatComposition using (blk-off; blk-len; fetch-block-head; find-label-none-corr; fetch-block-2nd; blk-off-suc)
open import Once.CCC.Target.X86-64.AbstractToX86 using (compile-trace; compile-abstract; ext-move; sigop-code-int; sigop-code-ext)
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Once.CCC.Machine.FlatPtrBounds FS using
  ()

------------------------------------------------------------------------
-- Imports for the run-events event-trace correspondence (block-run-exec + the
-- events-agree induction below).
open import Once.Adequacy.CPU.X86-64 using (val-x86-64; ev-x86-64; block-env)
import Once.Compile.Emit as Emit
import Once.Adequacy.BlockTable as BT
open import Once.Target.Backend using (file-table)
import Once.Arith.Backend.X86-64.Emit as AE
open import Once.Adequacy.CPU.X86-64 using (block-env-hit; block-env-sound)
open import Once.Adequacy.RewriteOwned using (BlockOf; is-block; block-not-in-memory)
import Once.Adequacy.ArchCorrectness.X86-64.ArithFrame as AF
import Once.Adequacy.ArchCorrectness.X86-64.ExternalCall as XCall
open import Once.Adequacy.CPU.X86-64.ABIMachine using (machine)
open import Once.Target.X86-64.ABI using (sysv-x86-64)
open import Once.Adequacy.CPU.Callees using (module ImplCallees)
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMeant FS machine sysv-x86-64 (arch-numerics x86-64) using (Meant)
module XC = XCall o FS word-eq fmt-eq align-eq in-stack sclob-eq using (pre-at; external-call; external-held)
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalCodomain as Codomain
import Once.Spec.Signature as S
open import Once.Adequacy.CPU.Callees using (callee-at)
open import Once.IR.Semantics.Event using (toEvent)
import Once.Adequacy.ArchCorrectness.X86-64.ArithBlockValue o FS word-eq fmt-eq as ABV
open import Once.Arith.Backend.XInstr.SpillBound using (SpillsWF; block-spills)
open import Once.Arith.Backend.XInstr.CodeGen using (emit-program)
open import Once.Arith.Machine.Compile using (compile-abs; required-scratch; normalize)
open import Once.Arith.Machine.IR using (mk-block)
open import Once.Arith.Type using (NInt; NFloat)
open import Once.CCC.Codegen.StackDepth using (sigop-need; words-of; owner-need)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (role-sp; role-clos; role-heap; role-in1; role-out; role-gp; role-hd; outside-block)
open import Data.Nat.Properties using (*-distribʳ-+; *-comm; +-monoˡ-≤; m≤m+n; m+n≤o⇒n≤o; ≤-trans; +-monoʳ-≤)
open import Data.Nat using (_*_)
open import Data.Empty using (⊥-elim)
open import Once.Arith.Machine.IR using (ArithBlock)
open import Relation.Binary.PropositionalEquality.Core using (subst)
open import Data.String.Base using (String)
import Once.Arith.Backend.X86-64.RunTrace as RTx
open import Data.Empty using (⊥)
open import Once.SigOp.Info using (SigOpInfo; Internal; External; module SigOpInfo)
open SigOpInfo using (sem)
open import Once.Target.Symbol using (once-symbol-path)
open import Once.Arith.Backend.XInstr.Syntax using (XInstr)
open import Once.Arith.Backend.X86-64.Dispatch using (dispatch-arith)
-- plan 0.123 α′ (e): the arch-free frame lemma of an arith SigOp's run
open import Once.Adequacy.ArchCorrectness.X86-64.RegRoles using (x86-64-roles)
open import Once.Adequacy.ArchCorrectness.FlatCore.SigOpFrame
       o FS slot-size word-eq Reg x86-64-roles X.State xrreg X.State.memory X.State.halted X.heap-base
       x86-64-link-claim X.State.pc Once.CCC.Target.X86-64.Syntax.Program compile-trace X.find-label blk-off blk-len X.exec
       X.W.modulus
  using (ArithRun; sigop-arith-step)
open import Data.Nat.Properties using (+-comm)
open import Data.Product.Base using (uncurry)

-- NON-HALTING ⇒ NON-CALL: `call-sym` is the ONLY instruction `matchCall` accepts,
-- and `execInstr (call-sym _)` always sets `halted := true`. So any step that
-- leaves the machine running (`halted s₁ ≡ false`) cannot have been a `call-sym`,
-- i.e. `matchCall j ≡ nothing`. (The one absurd case is `call-sym`, ruled out by
-- the halt clash; every other instruction is `matchCall … = nothing` definitionally.)
private
  t≢f : true ≡ false → ⊥
  t≢f ()

-- (plan 0.159) a conditional jump to a symbol that leaves the machine running fell through: no call
nh-fires : ∀ s b lbl {s₁} → X.jump-fwd s b nothing ≡ just s₁ → X.State.halted s₁ ≡ false → RTx.fires b lbl ≡ nothing
nh-fires s true  lbl eq hnh = ⊥-elim (t≢f (trans (cong X.State.halted (just-injective eq)) hnh))
nh-fires s false lbl eq hnh = refl

nonhalt-noncall : ∀ prog s j {s₁} → X.execInstr prog s j ≡ just s₁
                → X.State.halted s₁ ≡ false → RTx.matchCall s j ≡ nothing
nonhalt-noncall prog s (call-sym lbl) eq hnh = ⊥-elim (t≢f (trans (cong X.State.halted (just-injective eq)) hnh))
nonhalt-noncall prog s (mov _ _)  eq hnh = refl
nonhalt-noncall prog s (lea _ _)  eq hnh = refl
nonhalt-noncall prog s (add _ _)  eq hnh = refl
nonhalt-noncall prog s (sub _ _)  eq hnh = refl
nonhalt-noncall prog s (sbb _ _)  eq hnh = refl
nonhalt-noncall prog s (imul _ _) eq hnh = refl
nonhalt-noncall prog s (imul3 _ _ _) eq hnh = refl
nonhalt-noncall prog s (imul1 _) eq hnh = refl
nonhalt-noncall prog s (sar _ _) eq hnh = refl
nonhalt-noncall prog s (leax _ _ _ _ _) eq hnh = refl
nonhalt-noncall prog s (leai _ _ _) eq hnh = refl
nonhalt-noncall prog s (clr _) eq hnh = refl
nonhalt-noncall prog s jb-fwd2 eq hnh = refl
nonhalt-noncall prog s je-fwd3 eq hnh = refl
nonhalt-noncall prog s local-3 eq hnh = refl
nonhalt-noncall prog s (ja-sym l) eq hnh = nh-fires s (X.ja-fires s) l eq hnh
nonhalt-noncall prog s (jae-sym l) eq hnh = nh-fires s (X.jae-fires s) l eq hnh
nonhalt-noncall prog s (cmp _ _)  eq hnh = refl
nonhalt-noncall prog s (test _ _) eq hnh = refl
nonhalt-noncall prog s (jmp _)    eq hnh = refl
nonhalt-noncall prog s (je _)     eq hnh = refl
nonhalt-noncall prog s (jne _)    eq hnh = refl
nonhalt-noncall prog s (call _)   eq hnh = refl
nonhalt-noncall prog s ret        eq hnh = refl
nonhalt-noncall prog s (push _)   eq hnh = refl
nonhalt-noncall prog s (pop _)    eq hnh = refl
nonhalt-noncall prog s nop        eq hnh = refl
nonhalt-noncall prog s ud2        eq hnh = refl
nonhalt-noncall prog s jbe-fwd    eq hnh = refl
nonhalt-noncall prog s local-1    eq hnh = refl
nonhalt-noncall prog s jbe-fwd2   eq hnh = refl
nonhalt-noncall prog s local-2    eq hnh = refl
nonhalt-noncall prog s syscall    eq hnh = refl
nonhalt-noncall prog s (label _)  eq hnh = refl
nonhalt-noncall prog s (call-l _) eq hnh = refl
nonhalt-noncall prog s cqto       eq hnh = refl
nonhalt-noncall prog s (idiv _)   eq hnh = refl
nonhalt-noncall prog s (setcc _ _) eq hnh = refl
nonhalt-noncall prog s (movzb _ _) eq hnh = refl
nonhalt-noncall prog s (jcc _ _)  eq hnh = refl

------------------------------------------------------------------------
-- HOW FUEL PEELS, as six premise-free readouts (plan 0.65 G2 item 4, slice 3).
--
-- The generic engine cannot compute with `exec` — to it that is an opaque
-- parameter — so the equations it needs come across as these. Each is `refl`
-- once the boolean and the fetch have been rewritten; what they say is exactly
-- `Semantics.exec`'s five clauses, read out one branch at a time.
------------------------------------------------------------------------
private
  -- a running machine's `exec` is its step's, continued
  exec-on : ∀ n prog s {m} → X.State.halted s ≡ false → X.step-not-halted prog s ≡ m → X.exec (suc n) prog s ≡ X.exec-cont n prog m
  exec-on n prog s h e = trans (cong (λ b → Data.Bool.if b then just s else X.exec-cont n prog (X.step-not-halted prog s)) h) (cong (X.exec-cont n prog) e)

  step-at : ∀ prog s {i m} → X.fetch prog (X.State.pc s) ≡ just i → X.execInstr prog s i ≡ m → X.step-not-halted prog s ≡ m
  step-at prog s ftq e = trans (fetch-exec {prog} {s} ftq) e

  off-end : ∀ prog s → X.fetch prog (X.State.pc s) ≡ nothing → X.step-not-halted prog s ≡ just (record s { halted = true })
  off-end prog s e rewrite e = refl

x-exec-zero : ∀ prog s → X.exec 0 prog s ≡ just s
x-exec-zero prog s = refl

x-exec-halted : ∀ n prog s → X.State.halted s ≡ true → X.exec (suc n) prog s ≡ just s
x-exec-halted n prog s h = cong (λ b → Data.Bool.if b then just s else X.exec-cont n prog (X.step-not-halted prog s)) h

-- past the end: the machine halts IN PLACE, so whatever `exec` lands on is halted
x-exec-end : ∀ n prog s {s'} → X.State.halted s ≡ false
           → X.fetch prog (X.State.pc s) ≡ nothing
           → X.exec (suc n) prog s ≡ just s' → X.State.halted s' ≡ true
x-exec-end n prog s h ftn eq = sym (cong X.State.halted (just-injective (trans (sym (exec-on n prog s h (off-end prog s ftn))) eq)))

x-exec-stuck : ∀ n prog s j → X.State.halted s ≡ false
             → X.fetch prog (X.State.pc s) ≡ just j
             → X.execInstr prog s j ≡ nothing → X.exec (suc n) prog s ≡ nothing
x-exec-stuck n prog s j h ftq exn = exec-on n prog s h (step-at prog s ftq exn)

x-exec-step-halt : ∀ n prog s j s₁ → X.State.halted s ≡ false
                 → X.fetch prog (X.State.pc s) ≡ just j
                 → X.execInstr prog s j ≡ just s₁ → X.State.halted s₁ ≡ true
                 → X.exec (suc n) prog s ≡ just s₁
x-exec-step-halt n prog s j s₁ h ftq exq h1 = trans (exec-on n prog s h (step-at prog s ftq exq)) (cong (λ b → Data.Bool.if b then just s₁ else X.exec n prog s₁) h1)

x-exec-step-run : ∀ n prog s j s₁ → X.State.halted s ≡ false
                → X.fetch prog (X.State.pc s) ≡ just j
                → X.execInstr prog s j ≡ just s₁ → X.State.halted s₁ ≡ false
                → X.exec (suc n) prog s ≡ X.exec n prog s₁
x-exec-step-run n prog s j s₁ h ftq exq h1 = trans (exec-on n prog s h (step-at prog s ftq exq)) (cong (λ b → Data.Bool.if b then just s₁ else X.exec n prog s₁) h1)


------------------------------------------------------------------------
-- THE FLAT-MACHINE INVARIANT carried through the event-trace induction.
--
-- The arch-neutral state invariant of the abstract machine carried by the
-- ~19 mutually recursive members below:
--
--   * `FlatWF`     — no forward pointers (`Once.CCC.Machine.FlatStoreWF`).
--
-- (Plan 0.135 retired the second, `FlatRegTag` — the counter registers held
-- tags — with the registers.) It is re-established ONCE per step, inside
-- `ccc-step-bs`, by its flat-machine theorem — no per-block-step obligation.
-- The apex exhibits the entry witness.
------------------------------------------------------------------------
open import Data.List using ()   -- for `EntryLike`'s empty frame stack

------------------------------------------------------------------------
-- THE RUN CONTEXT (2026-07-30, the vacuity fix).
--
-- Every residual below is a fact about a state the machine can REACH while
-- running a program the COMPILER emitted, with the REAL extractor and arith env.
-- Stated without those hypotheses they are not weak assumptions, they are FALSE:
-- `⊥` was derivable from six of them by hand-building a state that violates them
-- (probe, 2026-07-30). Site-conditioning (`fetch prog (fpc fs) ≡ just i`, the
-- 2026-07-28 pass) pins the INSTRUCTION and leaves the STATE arbitrary, so it did
-- not close the hole.
--
-- `Reachable` is DATA, so it is inhabited by construction: a postulated
-- predicate could be empty, which trades inconsistency for conditional
-- vacuity. `reach-start` admits any state a loader could hand `main`;
-- `reach-step` is one flat step.
------------------------------------------------------------------------

-- (The run context — `EntryLike`, `Reachable`, `Emitted`, `RunAt` — now
-- lives in `…X86-64.RunContext`, one layer down, so that the resource bounds
-- can be MODULE PARAMETERS here rather than postulates. See that module.)
import Once.Adequacy.ArchCorrectness.X86-64.RunContext
module RunContext′ = Once.Adequacy.ArchCorrectness.X86-64.RunContext o FS word-eq
  using (module RunContext)
-- D377: the LOWERED run, which the engine and the run-conditioned parameters speak of
open RL o FS slot-size word-eq using (RunLow)

------------------------------------------------------------------------
-- THE GENERIC EVENT ENGINE, instantiated (plan 0.65 G2 item 4, slice 3).
--
-- Everything below this line that USED to be written here and is now written
-- once, for every arch, comes through `EE`. What x86-64 supplies is the four
-- things the engine is generic OVER: the emitter's law surface (the same one
-- `FlatComposition` takes), the machine's step and how its fuel peels, the
-- trace loop's telescope (which `RunTrace` already had), and the one ISA
-- enumeration — `nonhalt-noncall`.
------------------------------------------------------------------------
import Once.Adequacy.ArchCorrectness.FlatCore.EventEngine as Engine
import Once.Adequacy.ArchCorrectness.FlatCore.EventDispatch as Dispatch
import Once.Adequacy.ArchCorrectness.FlatCore.EngineInterface as EI
import Once.CCC.Target.X86-64.Syntax as XS
open import Data.List using (List)
-- x86-64 filling `EngineInterface`'s three records. What was a 49-argument
-- module application is three values now, for the memory reason recorded in
-- `EngineInterface`; the contents are identical.

-- plan 0.119 D5: every control lowering is non-empty.
open import Data.List using (length; _++_; []; _∷_)
open import Data.Nat using (s≤s; z≤n)
-- (the return's stack adjustment `spAdj` may be empty; the `ret` is there)
private
  len-snoc : ∀ (xs : List XS.Instr) y → 1 ≤ length (xs ++ y ∷ [])
  len-snoc []       y = s≤s z≤n
  len-snoc (x ∷ xs) y = s≤s z≤n

ctrl-len-arch : ∀ (c : FlatCtrl) → 1 ≤ length (compile-abstract (instr-ctrl c))
ctrl-len-arch (c-label _) = s≤s z≤n
ctrl-len-arch (c-jmp _) = s≤s z≤n
ctrl-len-arch (c-branch-tag-zero _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-tag _) true _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-tag _) false _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-cmp _ _ _) _ _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-zf _) true _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-zf _) false _) = s≤s z≤n
ctrl-len-arch (c-entry _ _) = s≤s z≤n
ctrl-len-arch (c-ret b) = len-snoc (Once.CCC.Target.X86-64.AbstractToX86.spAdj (λ n → add (reg rsp) (imm n)) (slots b)) ret
ctrl-len-arch (c-call-fn _) = s≤s z≤n
ctrl-len-arch (c-start _ _) = s≤s z≤n
ctrl-len-arch c-leave = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-mem _ _) true _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-mem _ _) false _) = s≤s z≤n
ctrl-len-arch (c-push _) = s≤s z≤n
ctrl-len-arch (c-pop _) = s≤s z≤n
ctrl-len-arch (c-push-at _ _) = s≤s z≤n
ctrl-len-arch (c-keep _) = s≤s z≤n
ctrl-len-arch (c-call-top _) = s≤s z≤n

x86-64-emitter : EI.Emitter FS Reg
x86-64-emitter = record
  { Instr = XS.Instr
  ; compile-abstract = compile-abstract ; compile-trace = compile-trace
  ; ct-nil = refl ; ct-cons = λ _ _ → refl
  ; mfetch = X.fetch
  ; mfetch-nil = λ _ → refl ; mfetch-zero = λ _ _ → refl ; mfetch-suc = λ _ _ _ → refl
  ; is-label? = is-label? ; mk-label = label ; find-label-go = X.find-label-go
  ; find-label-nil = λ _ _ → refl ; skip-law = skip-law
  ; label-hit = label-hit ; label-miss = label-miss ; headView = headView
  ; find-label = X.find-label ; find-label-def = λ _ _ → refl
  ; ctrl-len = ctrl-len-arch
  }

x86-64-machine : EI.Machine FS Reg x86-64-emitter
x86-64-machine = record
  { State = X.State ; rreg = xrreg ; memory = X.State.memory
  ; xhalted = X.State.halted ; heap-base = X.heap-base ; xpc = X.State.pc
  -- x86-64's `call` PUSHES the return address, so an unspilled return is
  -- already in its stack cell: the link claim IS the memory claim.
  ; link-claim = x86-64-link-claim
  ; mexecInstr = X.execInstr ; exec = X.exec
  ; exec-zero = x-exec-zero ; exec-halted = x-exec-halted ; exec-end = x-exec-end
  ; exec-stuck = x-exec-stuck ; exec-step-halt = x-exec-step-halt
  ; exec-step-run = x-exec-step-run
  -- (decision B) the zero flag is the register's zero test (`FSim.ZeroFlag`)
  ; zf-ok         = λ s r → X.Flags.zf (X.State.flags s) ≡ (xrreg s r ≡ᵇ 0)
  }


-- Plan 0.107: THE ARITH TABLE IS THE FILE'S — the block table `Once.Compile`
-- emits for the program whose image this is. It was the postulated
-- `arith-env-x86-64`, "read off the code"; the code does not hold it, the file does.
-- D464: …or the table of a block list the program's calls name (`BlockTable.SigNamed`: the
-- linear core's image, `LinCore.ImageOwned`), whose externals miss it (what
-- `external-sigop-contract` assumes of master's file, owed by the new one).
x86-64-arith-table : AbstractTrace → (String → Maybe (List XInstr × ℕ)) → Set
x86-64-arith-table prog env =
  Σ (List ArithBlock) (λ bs → Data.List.Relation.Unary.All.All (BT.SigNamed bs) prog
                                × (env ≡ block-env (file-table AE.block-payload bs))
                                × (∀ {A B} (si : SigOpInfo A B) k → External (sem si) → fetch prog k ≡ just (instr-sigop si)
                                     → (env (once-symbol-path (SigOpInfo.name si)) ≡ nothing) × DeclaredIn (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp FS)) si))

------------------------------------------------------------------------
-- plan 0.111 S2.4 (D769): THE MOVE BEFORE AN EXTERNAL CALL, as the model runs
-- it (`AbstractToX86.ext-move`): a block answer's destination into `rsi`
-- (`Once.Target.X86-64.ABI`, D767 D4); the argument is already in `rdi`.
------------------------------------------------------------------------
ext-pre-at : Data.Bool.Bool → X.State → X.State
ext-pre-at = XC.pre-at

ext-pre-x86-64 : ∀ {A B} → SigOpInfo A B → X.State → X.State
ext-pre-x86-64 si = ext-pre-at (block-answer (SigOpInfo.conB si))

ext-moves-at : ∀ d prog s → X.State.halted s ≡ false
             → EI.Moves FS Reg RTx.matchCall (X.execInstr prog) X.State.halted X.State.pc (ext-move d) s (ext-pre-at d s)
ext-moves-at true  prog s h = EI.moves-one refl refl h (+-comm (X.State.pc s) 1) EI.moves-none
ext-moves-at false prog s h = EI.moves-none

x86-64-traceloop : EI.TraceLoop FS Reg x86-64-emitter x86-64-machine
x86-64-traceloop = record
  { Payload = List XInstr × ℕ
  ; matchCall = RTx.matchCall
  -- plan 0.105: an external call returns with the world's answer in `rax`, the
  -- world being the frame semantics' interpretation.
  ; ret-call = RTx.ret-call-by callees
  ; dispatchArith = uncurry (dispatch-arith val-x86-64)
  ; ev-arch = ev-x86-64 callees ; ArithTable = x86-64-arith-table
  ; sigop-call = call-sym
  -- plan 0.111 S2.4 (D769): an external call after its move (`ext-move`)
  ; sigop-lowering = λ si int → sigop-code-int int (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si))
  ; ext-setup = λ si → ext-move (block-answer (SigOpInfo.conB si))
  ; ext-pre = ext-pre-x86-64
  ; sigop-lowering-ext = λ si ext → sigop-code-ext ext (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si))
  ; ext-moves = λ si prog s h → ext-moves-at (block-answer (SigOpInfo.conB si)) prog s h
  ; sigop-matchCall = λ _ _ → refl
  ; leave-lowering = refl
  ; nonhalt-noncall = nonhalt-noncall
  }

-- `using`, for the same reason as the dispatch's application at the end.
module EE = Engine o FS slot-size word-eq Reg x86-64-roles X.W.modulus
                   x86-64-emitter x86-64-machine x86-64-traceloop
  using ( FlatInv; room-same; mkFlatInv; flat-inv-step; block-run-exec
        ; events-running-end; sigop-concrete-fetch; sigop-run-arith
        ; sigop-run-external; event-of-pure; StuckAt; StuckSteps; Supply; PushAt; pa-null; pa-word
        ; stuck-result )


-- (`FlatInv` and `flat-inv-step` moved to `FlatCore.EventEngine` — the two
-- invariants they bundle are the ABSTRACT machine's, and the run context was
-- already generic. Re-exported from `EE` above.)

-- THE SLOT AN INSTRUCTION ADDRESSES, if any. Enumerated (no catch-all, so it
-- reduces at the use sites). This is what ties a slot-liveness assumption to
-- the instruction actually fetched: a residual stated for an *arbitrary* slot
-- at a site is not a weaker assumption, it is an inconsistent one.
------------------------------------------------------------------------
-- HEAP/STACK DISJOINTNESS, DERIVED (plan 0.54 rung D).
--
-- The two regions grow towards each other, and `FlatCorr.sep` carries the one
-- fact that says so: the heap frontier is at or below `%rsp`. A LIVE heap cell
-- is strictly below the frontier (`HeapView.dom-below`), hence below any address
-- at or above `%rsp` — which is every stack slot the emitted code touches. So
-- the four disjointness residuals are now THEOREMS; what is assumed instead is
-- only that the allocating instructions have room (the `*-room` block below),
-- i.e. that the program does not exhaust memory.
------------------------------------------------------------------------

-- (`ptr-heap-disj` — the same fact with the heap stores' argument order —
-- DELETED with Plan 0.63's D085: a heap store no longer takes stack
-- disjointness as a premise, it derives it for EVERY live frame from the frame
-- list's floor (`C.windows-heap-store`).)


-- (`block-run-exec` moved to `FlatCore.EventEngine` with the six `exec`
-- readouts above: given how fuel peels, the argument is the same on every
-- machine, and `nonhalt-noncall` is the only ISA fact in it.)

------------------------------------------------------------------------
-- (3) events-agree: the fuel induction relating the concrete run-events event
-- trace to the abstract flat-events, threading CompiledCorr. Base + halted are
-- proven here; the running case dispatches each fetched abstract instruction to
-- its brick (block-run-1 / run-events-arith / run-events-external), accumulating
-- events on both sides (events-running, the per-instruction step).
------------------------------------------------------------------------
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatEventTrace {FS} using (event-of)

-- fetch prog k ≡ nothing (k past the trace) ⇒ dropping k blocks leaves []. The
-- abstract-side ingredient for the program-end boundary.

-- fetch prog k ≡ just i ⇒ dropping k blocks exposes i at the head. The abstract-
-- side ingredient for the per-instruction pc-alignment (concrete fetch = the
-- compiled head of the fetched abstract instruction).

-- (`sigop-concrete-fetch` / `sigop-run-arith` moved to `FlatCore.EventEngine`:
-- a SigOp lowers to ONE call-by-symbol on every target, which is the whole
-- content of the arith/external dispatch — see its `sigop-lowering`.)

-- STORE-GUARD, PROVEN UNCONDITIONALLY (2026-07-31): `writeLoc (AtDynamic hl) v ≡
-- writeLocToHeap hl v` for every StoredValue shape, the stack pointer included.
--
-- It used to hold for four shapes out of five, because `writeLoc` DROPPED a stack
-- pointer written into a heap cell (a silent no-op on lifetime grounds), and the
-- fifth route was ruled out by two residuals — `store-{,suc-}output-not-stackref`,
-- "the emitted code never has a stack pointer in Output at a store site". That was
-- a dataflow claim about codegen, unproved and not even expressible as a property
-- of the trace; and it was needed only to paper over a MODEL DEFECT, since the
-- hardware's `mov [rdi],rax` stores the address and continues. `writeLoc` now
-- writes (SMCore), so both residuals are DELETED rather than discharged.
-- (`store-guard` moved to FlatCore.CompiledCorrespondence — arch-free.)

-- `slot-empty-stop` DELETED (Plan 0.54 rung D). It read "the abstract slot is
-- empty ⇒ the concrete cell is unmapped ⇒ both machines stop", and that middle
-- step was exactly the direction of `C.Window` that had to go: on frame
-- re-entry the concrete cell holds the previous incarnation's data, so the two
-- machines would NOT stop together — a real divergence the old bidirectional
-- statement concealed.
--
-- The three routes that used it (load-from-slot, restore-input, worklist-pop)
-- are now UNREACHABLE instead: reading an unwritten slot FAULTS, and the
-- program's run never faults (D367). See `RunWF.slot-read-written`.
-- (`sigop-run-external` and `events-running-end` moved to the engine too.)


------------------------------------------------------------------------
-- THE STUCK ROUTES, x86-64's half (plan 0.65 G2 item 4, slice 3).
--
-- The engine asks only for the CONCRETE claim — that nothing more comes out
-- of this machine — and discharges the abstract half itself
-- (`EE.stuck-result`: the flat machine has halted, so `flat-events` is []).
-- These two are that concrete claim, and they are where the instruction
-- names live: a `jmp`/`je` to a label the compiled program does not contain.
-- (The empty-heap-cell loads were two more, until plan 0.123 A.4 step 4.)
------------------------------------------------------------------------
-- a concrete jump to a MISSING label HALTS (it does not get stuck), so the
-- trace takes one step and then emits nothing.
private
  -- what a step leads to, when it makes no call…
  steps-to : ∀ ev env cprog s i s' → X.State.halted s ≡ false → X.fetch cprog (X.State.pc s) ≡ just i → RTx.matchCall s i ≡ nothing
           → X.execInstr cprog s i ≡ just s' → EE.StuckAt ev env cprog s' → EE.StuckAt ev env cprog s
  steps-to ev env cprog s i s' hs ft mc ex stuck lg =
    let (n , e) = stuck lg in suc n , trans (RTx.RunTrace.run-events-noncall val-x86-64 (RTx.ret-call-by callees) ev env lg n cprog s i hs ft mc ex) e

  -- …and a halted machine: nothing more
  stops : ∀ ev env cprog s → X.State.halted s ≡ true → EE.StuckAt ev env cprog s
  stops ev env cprog s hd lg = 1 , RTx.RunTrace.run-events-halted val-x86-64 (RTx.ret-call-by callees) ev env lg 0 cprog s hd

  running : ∀ {hv : HeapView} {prog fs s} → CompiledCorr hv prog fs s → halted (floc fs) ≡ false → X.State.halted s ≡ false
  running cc h = trans (C.FlatCorrespondence.FlatCorr.halt-eq (dataCorr cc)) h

  jmp-missing : ∀ prog s n → X.find-label prog n ≡ nothing → X.execInstr prog s (jmp n) ≡ just (record s { halted = true })
  jmp-missing prog s n e rewrite e = refl

  not-t : ∀ b → just (Data.Bool.not b) ≡ just true → b ≡ false
  not-t false _ = refl
  not-t true  ()

  -- the register's zero test, at the machine's register
  areg-zf : ∀ (s : X.State) r z → FlatMachine.polar {FS} z (just (X.readReg (X.State.regs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg x86-64-roles r) ≡ᵇ 0)) ≡ just true
          → FlatMachine.polar {FS} z (just (X.readReg (X.State.regs s) (Once.CCC.Target.X86-64.AbstractToX86.reg-for r) ≡ᵇ 0)) ≡ just true
  areg-zf s r z = subst (λ q → FlatMachine.polar {FS} z (just (X.readReg (X.State.regs s) q ≡ᵇ 0)) ≡ just true) (sym (C.reg-for-areg r))

stuck-c-jmp : ∀ {hv : HeapView} ev env prog fs s m → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-jmp m))
  → find-label prog m ≡ nothing
  → EE.StuckAt ev env (compile-trace prog) s
stuck-c-jmp ev env prog fs s m cc h ftq fl-eq =
  steps-to ev env (compile-trace prog) s (jmp (once m)) (record s { halted = true }) (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-jmp m)) ftq)) refl
    (jmp-missing (compile-trace prog) s (once m) (find-label-none-corr prog m fl-eq))
    (stops ev env (compile-trace prog) (record s { halted = true }) refl)


-- the TAKEN tag branch whose label is absent: `cmp` then a `je` that halts.
stuck-c-branch-tag-zero : ∀ {hv : HeapView} ev env prog fs s m loc → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero m))
  → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
  → readLoc (floc fs) loc ≡ just (SV-Tag 0)
  → X.readMem (X.State.memory s) (X.readReg (X.State.regs s) rdi + 0) ≡ just 0
  → find-label prog m ≡ nothing
  → EE.StuckAt ev env (compile-trace prog) s
stuck-c-branch-tag-zero ev env prog fs s m loc cc h ftq i-eq r-eq rd fl-eq =
  let post = record s { flags = X.mkflags (0 ≡ᵇ 0) (0 X.<ᵇ 0) false ; pc = X.State.pc s + 1 } in
  steps-to ev env (compile-trace prog) s (cmp (mem (base+disp rdi 0)) (imm 0)) post (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-tag-zero m)) ftq)) refl
    (exec-cmp {compile-trace prog} {s} {mem (base+disp rdi 0)} {imm 0} rd refl)
    (steps-to ev env (compile-trace prog) post (je (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-tag-zero m)) ftq)) refl
      (trans (je-exec {compile-trace prog} {post} {once m} refl) (cong (land post) (find-label-none-corr prog m fl-eq)))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))


-- D641: THE REGISTER BRANCH, TAKEN TO A MISSING LABEL: `test r,r`, then the
-- jump halts the machine (`find-label-none-corr`), as the flat machine halts.
stuck-c-branch-reg : ∀ {hv : HeapView} ev env prog fs s c z m → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m))
  → FlatMachine.polar {FS} z (FlatSimulation.CompiledCorrespondence.condM s c) ≡ just true
  → FlatSimulation.CompiledCorrespondence.CondW s c
  → FlatSimulation.CompiledCorrespondence.CondF FlatSimulation.ZeroFlag s c
  → find-label prog m ≡ nothing
  → EE.StuckAt ev env (compile-trace prog) s
stuck-c-branch-reg ev env prog fs s (cd-tag r) true m cc h ftq w0 _ _ fl-eq =
  let R    = Once.CCC.Target.X86-64.AbstractToX86.reg-for r
      post = record s { pc = X.State.pc s + 1 ; flags = X.mkflags (X.readReg (X.State.regs s) R ≡ᵇ 0) false false } in
  steps-to ev env (compile-trace prog) s (test (reg R) (reg R)) post (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) true m)) ftq)) refl refl
    (steps-to ev env (compile-trace prog) post (je (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) true m)) ftq)) refl
      (trans (je-exec {compile-trace prog} {post} {once m} (just-injective (areg-zf s r true w0))) (cong (land post) (find-label-none-corr prog m fl-eq)))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))
stuck-c-branch-reg ev env prog fs s (cd-tag r) false m cc h ftq w0 _ _ fl-eq =
  let R    = Once.CCC.Target.X86-64.AbstractToX86.reg-for r
      post = record s { pc = X.State.pc s + 1 ; flags = X.mkflags (X.readReg (X.State.regs s) R ≡ᵇ 0) false false } in
  steps-to ev env (compile-trace prog) s (test (reg R) (reg R)) post (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) false m)) ftq)) refl refl
    (steps-to ev env (compile-trace prog) post (jne (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) false m)) ftq)) refl
      (trans (jne-exec {compile-trace prog} {post} {once m} (not-t _ (areg-zf s r false w0))) (cong (land post) (find-label-none-corr prog m fl-eq)))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))
-- (decision B) the compare with 0 taken to a missing label: the lone jump on the zero flag halts
stuck-c-branch-reg ev env prog fs s (cd-zf r) true m cc h ftq w0 _ zf fl-eq =
  steps-to ev env (compile-trace prog) s (jne (once m)) (record s { halted = true }) (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) true m)) ftq)) refl
    (trans (jne-exec {compile-trace prog} {s} {once m} (not-t _ (zf-taken s r true zf w0))) (cong (land s) (find-label-none-corr prog m fl-eq)))
    (stops ev env (compile-trace prog) (record s { halted = true }) refl)
stuck-c-branch-reg ev env prog fs s (cd-zf r) false m cc h ftq w0 _ zf fl-eq =
  steps-to ev env (compile-trace prog) s (je (once m)) (record s { halted = true }) (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) false m)) ftq)) refl
    (trans (je-exec {compile-trace prog} {s} {once m} (just-injective (zf-taken s r false zf w0))) (cong (land s) (find-label-none-corr prog m fl-eq)))
    (stops ev env (compile-trace prog) (record s { halted = true }) refl)
-- (plan 0.159 C13) the branch on a cell's word taken to a missing label
stuck-c-branch-reg ev env prog fs s (cd-mem r k) true m cc h ftq w0 _ _ fl-eq =
  let O    = Once.CCC.Target.X86-64.AbstractToX86.ropnd-of (ro-at r k)
      mt   = FlatSimulation.mem-taken s r k true w0
      v    = proj₁ mt
      post = record s { pc = X.State.pc s + 1 ; flags = X.mkflags (v ≡ᵇ 0) (v X.<ᵇ 0) (v X.W.<ˢ 0) } in
  steps-to ev env (compile-trace prog) s (cmp O (imm 0)) post (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) true m)) ftq)) refl
    (exec-cmp {compile-trace prog} {s} {O} {imm 0} (proj₁ (proj₂ mt)) refl)
    (steps-to ev env (compile-trace prog) post (je (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) true m)) ftq)) refl
      (trans (je-exec {compile-trace prog} {post} {once m} (just-injective (proj₂ (proj₂ mt)))) (cong (land post) (find-label-none-corr prog m fl-eq)))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))
stuck-c-branch-reg ev env prog fs s (cd-mem r k) false m cc h ftq w0 _ _ fl-eq =
  let O    = Once.CCC.Target.X86-64.AbstractToX86.ropnd-of (ro-at r k)
      mt   = FlatSimulation.mem-taken s r k false w0
      v    = proj₁ mt
      post = record s { pc = X.State.pc s + 1 ; flags = X.mkflags (v ≡ᵇ 0) (v X.<ᵇ 0) (v X.W.<ˢ 0) } in
  steps-to ev env (compile-trace prog) s (cmp O (imm 0)) post (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) false m)) ftq)) refl
    (exec-cmp {compile-trace prog} {s} {O} {imm 0} (proj₁ (proj₂ mt)) refl)
    (steps-to ev env (compile-trace prog) post (jne (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-mem r k) false m)) ftq)) refl
      (trans (jne-exec {compile-trace prog} {post} {once m} (not-t _ (proj₂ (proj₂ mt)))) (cong (land post) (find-label-none-corr prog m fl-eq)))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))
-- (plan 0.165 C1) the compare-and-branch taken to a missing label: `cmp`, then the `jcc` halts
stuck-c-branch-reg ev env prog fs s (cd-cmp o r x) z m cc h ftq w0 cw _ fl-eq =
  let R    = Once.CCC.Target.X86-64.AbstractToX86.reg-for r
      bt   = FlatSimulation.brc-taken s o r x z w0 cw
      v    = proj₁ bt
      a    = X.readReg (X.State.regs s) R
      post = record s { pc = X.State.pc s + 1 ; flags = X.mkflags (a ≡ᵇ v) (a X.<ᵇ v) (a X.W.<ˢ v) } in
  steps-to ev env (compile-trace prog) s (cmp (reg R) (Once.CCC.Target.X86-64.AbstractToX86.ropnd-of x)) post (running cc h)
    (trans (cong (X.fetch (compile-trace prog)) (pc-off cc)) (fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) ftq)) refl
    (exec-cmp {compile-trace prog} {s} {reg R} {Once.CCC.Target.X86-64.AbstractToX86.ropnd-of x} refl (proj₁ (proj₂ bt)))
    (steps-to ev env (compile-trace prog) post (jcc (Once.CCC.Target.X86-64.RegSigop.ccOf o z) (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → X.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) ftq)) refl
      (cong₂ (X.jump-fwd post) (proj₂ (proj₂ bt)) (find-label-none-corr prog m fl-eq))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))

-- …and the supply record itself. Same role as `x86-64-block-steps`: the field
-- types come FROM the record, so an interface weakened to fit one arch breaks
-- here rather than silently.
x86-64-stuck-steps : EE.StuckSteps
x86-64-stuck-steps = record
  { st-c-jmp                 = stuck-c-jmp
  ; st-c-branch-tag-zero     = stuck-c-branch-tag-zero
  ; st-c-branch-reg          = stuck-c-branch-reg
  }

------------------------------------------------------------------------
-- THE TWO SIGOP CONTRACTS (D061): theorems, no postulate (plan 0.111 S4).
------------------------------------------------------------------------
-- plan 0.111 S4 (c): the DECLARATION's half of the call (`ExternalMeant.Meant`): the
-- op is declared (the table's last conjunct), so the callee reached is the declared
-- one, and the abstract machine's answer is what it is declared to give
-- (`ExternalDeclared`, from `Implements`). The caller's half: `ExternalCaller`.
private
  module I = Once.Adequacy.CPU.Implements.Implements implements using (well-formed; meaning; distinct; words; at-meaning; conforms; within)
  module Decl64 = Once.Adequacy.ArchCorrectness.FlatCore.ExternalDeclared FS machine sysv-x86-64 (arch-numerics x86-64) num-eq
    (ImplCallees.signature callees) I.well-formed I.meaning I.distinct I.words I.at-meaning (ImplCallees.callees callees) I.conforms
    _ I.within (Once.Target.ABI.Window.reserved-at x86-64 (Once.Adequacy.CPU.Implements.Implements.needs implements) (FrameSemantics.fs-rooms FS) rooms-eq)
    using (Declared; declared; declared-meant)
  module Event = Once.Adequacy.ArchCorrectness.FlatCore.ExternalEvent FS machine sysv-x86-64 (arch-numerics x86-64) num-eq
    (ImplCallees.signature callees) I.well-formed I.meaning I.distinct I.words I.at-meaning (ImplCallees.callees callees) I.conforms
    _ I.within (Once.Target.ABI.Window.reserved-at x86-64 (Once.Adequacy.CPU.Implements.Implements.needs implements) (FrameSemantics.fs-rooms FS) rooms-eq)
    using (declared-event)

private
  op-declared : ∀ env prog fs {A B} (si : SigOpInfo A B) → x86-64-arith-table prog env → External (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si) → Decl64.Declared si
  op-declared env prog fs si (_ , _ , _ , ext-ops) ext ftq =
    Decl64.declared si (subst (λ i → DeclaredIn (Once.IR.Semantics.Trace.Interp.sig i) si) I.at-meaning (proj₂ (ext-ops si (fpc fs) ext ftq)))

external-sigop-declared : ∀ env prog fs s {A b} (si : SigOpInfo A (S.⌜_⌝ {0} b))
                        → x86-64-arith-table prog env
                        → External (sem si)
                        → fetch prog (fpc fs) ≡ just (instr-sigop si)
                        → ∀ x → Once.CCC.Machine.SMCore.AbstractExec.decode-at {FS} (SigOpInfo.baseA si) (readReg (regs (floc fs)) Input1) (floc fs) ≡ just x
                        → Meant (floc fs) (ext-pre-x86-64 si s) b si
                            (callee-at callees (Data.List.map (toEvent binary64) (LocState.ev-log (floc fs))) (once-symbol-path (SigOpInfo.name si))) x
external-sigop-declared env prog fs s si tab ext ftq = Decl64.declared-meant si (op-declared env prog fs si tab ext ftq)

-- plan 0.111 S4 (D769): the contract the engine asks for. (a) `env sym ≡
-- nothing` is the file's table at this SigOp (an external SigOp names no
-- arith block, `x86-64-arith-table`'s last conjunct, D262/D464); (b) and (c)
-- are `FlatCore.ExternalEvent`'s and `X86-64.ExternalCall`'s.
external-sigop-contract : ∀ {hv : HeapView} (ev : RTx.RunTrace.EvExtractor val-x86-64 (RTx.ret-call-by callees)) (env : RTx.RunTrace.ArithEnv val-x86-64 (RTx.ret-call-by callees))
                            prog fs s {A B} (si : SigOpInfo A B)
                        → RunLow prog fs
                        → ev ≡ ev-x86-64 callees → x86-64-arith-table prog env
                        → External (sem si)
                        → CompiledCorr hv prog fs s
                        → fetch prog (fpc fs) ≡ just (instr-sigop si)
                        → hfront hv + C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ xrreg s rsp
                        → LocState.halted (floc fs) ≡ false
                        → (env (once-symbol-path (SigOpInfo.name si)) ≡ nothing)
                          × (ev (once-symbol-path (SigOpInfo.name si)) (ext-pre-x86-64 si s) ≡ event-of (instr-sigop si) fs)
                          × Data.Maybe.Relation.Unary.All.All (CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs))
                              (RTx.ret-call-by callees
                                 (LocState.ev-log (FlatMachine.FlatState.floc {FS} fs)) (once-symbol-path (SigOpInfo.name si)) (ext-pre-x86-64 si s))
external-sigop-contract {hv} ev env prog fs s si rl e tab@(_ , _ , _ , miss) ext cc ftq rm run =
  proj₁ (miss si (fpc fs) ext ftq)
  , trans (cong (λ f → f (once-symbol-path (SigOpInfo.name si)) (ext-pre-x86-64 si s)) e) (event si (Codomain.typed (SigOpInfo.conB si)) ext ftq rm)
  , after-call si (Codomain.typed (SigOpInfo.conB si)) ext ftq rm
  where
    event : ∀ {A B} (si : SigOpInfo A B) → Σ S.BTy (λ b → S.⌜_⌝ {0} b ≡ B) → External (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si)
          → hfront hv + C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ xrreg s rsp
          → ev-x86-64 callees (once-symbol-path (SigOpInfo.name si)) (ext-pre-x86-64 si s) ≡ event-of (instr-sigop si) fs
    event si (b , refl) ext ftq rm =
      let (g , (x , d) , held) = XC.external-held si rl run ftq ext cc rm (external-sigop-declared env prog fs s si tab ext ftq)
      in Event.declared-event held si (op-declared env prog fs si tab ext ftq) g d
    after-call : ∀ {A B} (si : SigOpInfo A B) → Σ S.BTy (λ b → S.⌜_⌝ {0} b ≡ B) → External (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si)
       → hfront hv + C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ xrreg s rsp
       → Data.Maybe.Relation.Unary.All.All (CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs))
           (RTx.ret-call-by callees (LocState.ev-log (floc fs)) (once-symbol-path (SigOpInfo.name si)) (ext-pre-x86-64 si s))
    after-call si (b , refl) ext ftq rm = XC.external-call si rl run ftq ext cc rm (external-sigop-declared env prog fs s si tab ext ftq)

------------------------------------------------------------------------
-- Plan 0.129 B5: THE LOOKUP HALF IS A THEOREM. A compiler-owned SigOp of the
-- image names a block of the program (`BlockTable.image-owned`), the file's
-- table keeps that block's symbol (`table-has`), and `block-env` finds it.
------------------------------------------------------------------------
arith-sigop-lookup : ∀ (env : RTx.RunTrace.ArithEnv val-x86-64 (RTx.ret-call-by callees)) prog fs {A B} (si : SigOpInfo A B)
                   → x86-64-arith-table prog env → Internal (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si)
                   → Σ (List XInstr × ℕ) (λ pl → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl)
arith-sigop-lookup .(block-env (file-table AE.block-payload bs)) prog fs si (bs , nm , refl , _) int ftq =
  let (b , m , e , _) = fetch-All {P = BT.SigNamed bs} {k = fpc fs} nm ftq si refl int
  in subst (λ n → Σ (List XInstr × ℕ) (λ pl → block-env (file-table AE.block-payload bs) (once-symbol-path n) ≡ just pl)) (sym e)
           (block-env-hit (file-table AE.block-payload bs) _ (BT.table-has Emit.block-symbol AE.block-payload bs m))

-- plan 0.123 α′ (f1): …and what it finds is the SigOp's OWN block — the
-- table entry under its symbol is a program block with that symbol, and one
-- symbol is one block (`BlockTable.which-block`, D395).
arith-sigop-block : ∀ (env : RTx.RunTrace.ArithEnv val-x86-64 (RTx.ret-call-by callees)) prog fs {A B} (si : SigOpInfo A B)
                  → x86-64-arith-table prog env → Internal (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si)
                  → ∀ (pl : List XInstr × ℕ) → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl
                  → Σ ArithBlock (λ b → BlockOf si b × pl ≡ AE.block-payload b)
arith-sigop-block .(block-env (file-table AE.block-payload bs)) prog fs si (bs , nm , refl , _) int ftq pl hit =
  let (b , _ , bo , e) = BT.which-block AE.block-payload bs si
                           (fetch-All {P = BT.SigNamed bs} {k = fpc fs} nm ftq si refl int)
                           (block-env-sound (file-table AE.block-payload bs) _ hit)
  in b , bo , e

------------------------------------------------------------------------
-- Plan 0.123 α′ (f2): THE FRAME HALF of the block's run is a theorem
-- (`X86-64.ArithFrame`): the subroutine keeps every role register but the
-- result's, and writes only its return address and its spills — each slot
-- below what its tree asks for (`SpillBound`), which the room check charged
-- (D393).
------------------------------------------------------------------------
private
  fits-W : ∀ n → 8 + 8 * n ≤ (5 + n) * 8
  fits-W n = subst (8 + 8 * n ≤_) (sym (trans (*-distribʳ-+ 8 5 n) (cong (40 +_) (*-comm n 8))))
               (+-monoˡ-≤ (8 * n) (m≤m+n 8 32))

  frame-run : ∀ s (n : ℕ) (blk : List XInstr) (W v : ℕ)
            → SpillsWF n blk → 8 + 8 * n ≤ W → W ≤ xrreg s rsp
            → xrreg (dispatch-arith val-x86-64 blk n s) rax ≡ v
            → ArithRun s (dispatch-arith val-x86-64 blk n s) W v
  frame-run s n blk W v ok fits rm out = record
    { ar-out  = out
    ; ar-role = λ { role-sp _ _ → Sub.sub-rsp ; role-clos _ _ → Sub.sub-r12 ; role-heap _ _ → Sub.sub-r15 ; role-hd _ _ → Sub.sub-r14
                  ; role-in1 _ _ → Sub.sub-rdi ; role-out ne _ → ⊥-elim (ne refl)
                  ; (role-gp i) _ nc → Once.Target.GpOrder.kept-at Once.Target.X86-64.PhysReg.gp-order Sub.sub-kept i (outside-block sclob-eq i nc) }
    ; ar-mem  = Sub.sub-mem
    ; ar-halt = Sub.sub-halt }
    where module Sub = AF.Sub val-x86-64 n blk s W ok fits rm

-- Plan 0.129 B5 / plan 0.123 α′ (f3): THE VALUE half of the block's run — a
-- theorem (`X86-64.ArithBlockValue`): the decoded argument is the block's input
-- at its entry state (D391, D398), its `Int` leaves words (D397), so the
-- dispatch's `rax` is the block's meaning, which is the SigOp's output.
arith-block-value  : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B)
                   → RunLow prog fs
                   → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                   → hfront hv + C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ xrreg s rsp
                   → LocState.halted (floc fs) ≡ false
                   -- plan 0.123 α′ (f1): the block run is the SigOp's own (`arith-sigop-block`)
                   → ∀ (b : ArithBlock) → BlockOf si b
                   → xrreg (uncurry (dispatch-arith val-x86-64) (AE.block-payload b) s) rax
                     ≡ C.FlatCorrespondence.enc-sv hv (AbstractExec.exec-sigop-output {FS} si (floc fs))
arith-block-value {hv} prog fs s si r int cc ftq rm h .(mk-block _ NInt e) (is-block {n = NInt} e refl refl eq) =
  ABV.value-int prog fs s si e eq r int cc ftq h
    (≤-trans (+-monoʳ-≤ (hfront hv)
               (subst (8 + 8 * required-scratch (normalize e) ≤_) (sym (cong (λ x → words-of (FrameSemantics.fs-rooms FS) (owner-need (Once.SigOp.Info.SigOpInfo.name si) (Once.SigOp.Info.sigop-owner x)) * 8) eq))
                      (fits-W (required-scratch (normalize e)))))
             rm)
arith-block-value {hv} prog fs s si r int cc ftq rm h .(mk-block _ NFloat e) (is-block {n = NFloat} e refl refl eq) =
  ABV.value-flt prog fs s si e eq r int cc ftq h
    (≤-trans (+-monoʳ-≤ (hfront hv)
               (subst (8 + 8 * required-scratch e ≤_) (sym (cong (λ x → words-of (FrameSemantics.fs-rooms FS) (owner-need (Once.SigOp.Info.SigOpInfo.name si) (Once.SigOp.Info.sigop-owner x)) * 8) eq))
                      (fits-W (required-scratch e))))
             rm)

arith-dispatch-run : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B)
                   → RunLow prog fs
                   → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                   → hfront hv + C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ xrreg s rsp
                   → LocState.halted (floc fs) ≡ false
                   -- plan 0.123 α′ (f1): the block run is the SigOp's own (`arith-sigop-block`)
                   → ∀ (b : ArithBlock) → BlockOf si b
                   → ArithRun s (uncurry (dispatch-arith val-x86-64) (AE.block-payload b) s)
                              (C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si))
                              (C.FlatCorrespondence.enc-sv hv (AbstractExec.exec-sigop-output {FS} si (floc fs)))
arith-dispatch-run {hv} prog fs s si r int cc ftq rm h .(mk-block _ NInt e) bo@(is-block {n = NInt} e eA eB eq) =
  frame-run s (required-scratch (normalize e)) (emit-program (compile-abs (normalize e))) _ _
    (block-spills (normalize e))
    (subst (8 + 8 * required-scratch (normalize e) ≤_) (sym (cong (λ x → words-of (FrameSemantics.fs-rooms FS) (owner-need (Once.SigOp.Info.SigOpInfo.name si) (Once.SigOp.Info.sigop-owner x)) * 8) eq)) (fits-W (required-scratch (normalize e))))
    (m+n≤o⇒n≤o (hfront hv) rm)
    (arith-block-value {hv} prog fs s si r int cc ftq rm h _ bo)
arith-dispatch-run {hv} prog fs s si r int cc ftq rm h .(mk-block _ NFloat e) bo@(is-block {n = NFloat} e eA eB eq) =
  frame-run s (required-scratch e) (emit-program (compile-abs e)) _ _
    (block-spills e)
    (subst (8 + 8 * required-scratch e ≤_) (sym (cong (λ x → words-of (FrameSemantics.fs-rooms FS) (owner-need (Once.SigOp.Info.SigOpInfo.name si) (Once.SigOp.Info.sigop-owner x)) * 8) eq)) (fits-W (required-scratch e)))
    (m+n≤o⇒n≤o (hfront hv) rm)
    (arith-block-value {hv} prog fs s si r int cc ftq rm h _ bo)

------------------------------------------------------------------------
-- Plan 0.123 α′ (e): THE RUN HALF, from the frame lemma — the link, the halt
-- flag and the decode come from the run, the pc from the block offsets.
------------------------------------------------------------------------
private
  arith-block-run : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B)
                  → RunLow prog fs
                  → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                  → hfront hv + C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ xrreg s rsp
                  → LocState.halted (floc fs) ≡ false
                  → ∀ (b : ArithBlock) → BlockOf si b → ∀ {pl : List XInstr × ℕ} → pl ≡ AE.block-payload b
                  → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) (uncurry (dispatch-arith val-x86-64) pl s)
  arith-block-run {hv} prog fs s si r int cc ftq rm h b bo refl =
    sigop-arith-step prog fs s (uncurry (dispatch-arith val-x86-64) (AE.block-payload b) s) si r int (block-not-in-memory bo) cc ftq h rm
      (arith-dispatch-run {hv} prog fs s si r int cc ftq rm h b bo) refl
      (trans (cong suc (pc-off cc))
             (sym (trans (blk-off-suc prog (fpc fs) (instr-sigop si) ftq)
                         -- plan 0.111 S2.4: an internal SigOp's block is its one call
                         (trans (cong (blk-off prog (fpc fs) +_)
                                      (cong length (sigop-code-int int (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si)))))
                                (+-comm (blk-off prog (fpc fs)) 1)))))

arith-sigop-run : ∀ {hv : HeapView} (env : RTx.RunTrace.ArithEnv val-x86-64 (RTx.ret-call-by callees)) prog fs s {A B} (si : SigOpInfo A B)
                → RunLow prog fs
                → x86-64-arith-table prog env
                → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                → hfront hv + C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ xrreg s rsp
                → LocState.halted (floc fs) ≡ false
                → ∀ (pl : List XInstr × ℕ) → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl
                → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) (uncurry (dispatch-arith val-x86-64) pl s)
arith-sigop-run {hv} env prog fs s si r t int cc ftq rm h pl hit =
  let (b , bo , e) = arith-sigop-block env prog fs si t int ftq pl hit
  in arith-block-run {hv} prog fs s si r int cc ftq rm h b bo e

arith-sigop-contract : ∀ {hv : HeapView} (env : RTx.RunTrace.ArithEnv val-x86-64 (RTx.ret-call-by callees)) prog fs s {A B} (si : SigOpInfo A B)
                     → RunLow prog fs
                     → x86-64-arith-table prog env
                     → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                     → hfront hv + C.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ xrreg s rsp
                     → LocState.halted (floc fs) ≡ false
                     → Σ (List XInstr × ℕ) (λ pl → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl
                         × CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) (uncurry (dispatch-arith val-x86-64) pl s))
arith-sigop-contract {hv} env prog fs s si r t int cc ftq rm h =
  let (pl , hit) = arith-sigop-lookup env prog fs si t int ftq
  in pl , hit , arith-sigop-run {hv} env prog fs s si r t int cc ftq rm h pl hit

------------------------------------------------------------------------
-- THE FLAT MACHINE'S WELL-FORMEDNESS LAYER IS ARCH-GENERIC (Plan 0.65 G1d).
--
-- 1,099 lines lived here and mentioned the machine ZERO times — no `X.State`,
-- no register, no state literal, and not even the correspondence. They are
-- facts about the ABSTRACT machine and the EMITTER, which all three arches
-- share, so they now live in `FlatCore.RunWF`, which the event dispatch
-- instantiates (nothing here names them, so this module does not apply it).
-- Ten of the imports above are machine-specific and none of them is
-- needed there; that is the same statement, mechanically.
--
-- The three obligations it consumes stay HERE, as the residuals the ledger
-- already records, and are passed in.
------------------------------------------------------------------------
-- …and the seven ARCH-GENERIC RESIDUALS moved with them (G1d step 2). They are
-- assumed once in the core now, so riscv64 and x86-32 consume the same seven
-- instead of each declaring their own copy. What stayed here is the two that
-- really are x86-64s — arith-sigop-run and external-sigop-contract, both
-- quantified over HeapView and the x86-64 arith runtime.

-- The event-trace induction, fully with-FREE (J-style aux bridges for every case
-- split — no `with … in` goal-abstraction). `ccc-step` is the reusable CCC engine:
-- one abstract step ↦ its compiled block (block-step-any) mirrored into run-events
-- (the proven block-run-exec), then recurse (events-agree). Mutual on the fuel n.
------------------------------------------------------------------------
-- THE DISPATCH IS THE CORE'S NOW (plan 0.65 G2 item 4, slice 3).
--
-- What was ~900 lines here — `events-agree`, `events-running-fetch`,
-- `ccc-step-bs` and the fifteen per-instruction helpers — is written once in
-- `FlatCore.EventDispatch`. x86-64 supplies the record below and gets the
-- whole induction back.
------------------------------------------------------------------------
-- D765: `%rsp` is a frame base, so a word (`CompiledCorrespondence.InSpace`)
open import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
       o FS slot-size word-eq Reg x86-64-roles X.State xrreg X.State.memory X.State.halted X.heap-base
       x86-64-link-claim X.State.pc Once.CCC.Target.X86-64.Syntax.Program compile-trace X.find-label blk-off blk-len X.exec
       X.W.modulus
  using (module InSpace)
module InS = InSpace frame-range

x86-64-supply : EE.Supply
x86-64-supply = record
  { bss = x86-64-block-steps RSigopStep.block-step-r-sigop RSigopStep.block-step-r-sigop-zf ; sts = x86-64-stuck-steps
  ; room-step = λ prog fs s k run cc st ls fl h ft → room-step-x86 prog fs s k cc st ls fl h ft (InS.sp-range (dataCorr cc))
  ; zroom-step = zroom-step-x86
  ; lroom-step = λ prog fs s n cc h _ ft → lroom-step-x86 prog fs s n cc h ft
  ; cpush-step = cpush-step-x86
  ; cpush-at-step = λ { prog fs s r k (EE.pa-null om e) cc h ft sl ln →
                          Data.Sum.inj₁ (_ , refl , refl , refl , Data.Unit.tt , cpush-at-null-x86 prog fs s r k cc h ft om e)
                      ; prog fs s r k (EE.pa-word v om nz e) cc h ft sl ln → cpush-at-word-x86 prog fs s r k v cc h ft om nz e sl ln }
  ; bumpt-step = λ prog fs s r n cc h _ ft → PushAlloc.bumpt-step-x86 prog fs s r n cc h ft
  ; fits-step = PushAlloc.fits-step-x86
  ; start-step = λ prog fs s b rsv run cc h ft → start-step-x86 prog fs s b rsv cc h ft (InS.sp-range (dataCorr cc))
  ; frame-range = frame-range ; mod-eq = cong (λ n → 2 Data.Nat.Base.^ Once.Spec.Numerics.TargetNum.int-bits n) num-eq
  ; tag-fits = tag-fits ; lit-fits = lit-fits ; float-fits = float-fits
  ; arith-sigop-contract = arith-sigop-contract
  -- (D924: the closure has a register of its own)
  ; move-keeps = λ () ; save-sets = λ ()
  ; regs-real = λ { Input1 _ → Data.Unit.tt ; Output _ → Data.Unit.tt
                ; (Gp i) e → Data.Nat.Properties.<ᵇ⇒< i (Once.Target.GpOrder.size Once.Target.X86-64.PhysReg.gp-order) (subst Data.Bool.T (sym (trans (cong (i Data.Nat.<ᵇ_) (sym gp-eq)) e)) Data.Unit.tt) }
  ; external-sigop-contract = external-sigop-contract
  }

-- ONE application, of the nested module, restricted to what the arch
-- module consumes: a module application copies every definition it lets
-- through into this interface, and the unrestricted pair copied the whole
-- dispatch twice.
module Dispatch′ = Dispatch.Dispatch o FS slot-size word-eq Reg x86-64-roles X.W.modulus
                       x86-64-emitter x86-64-machine x86-64-traceloop x86-64-supply
  using (events-agree; events-agree-start; AgreeAt)
