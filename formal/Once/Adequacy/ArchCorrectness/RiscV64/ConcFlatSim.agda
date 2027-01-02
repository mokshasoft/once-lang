-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.ConcFlatSim
--
-- riscv64 FILLING THE ENGINE'S INTERFACES (plan 0.65 G2).
--
-- x86-64's copy of this file was 1,631 lines. This one is short because the
-- correspondence engine — the fuel induction, the per-instruction dispatch,
-- the invariant, the SigOp reductions — now lives in `FlatCore` and is written
-- once. What is left is exactly what a MACHINE owes, and this module is the
-- measurement of how much that is:
--
--   Emitter    how a trace lowers, and the label scans. Already proved in
--              `RiscV64/FlatComposition` — this only bundles it.
--   Machine    the state readouts plus six equations about `exec`, each `refl`
--              once the boolean is rewritten. riscv64's `exec` has the same
--              five clauses as x86-64's, so these are the same six proofs.
--   TraceLoop  `RiscV64/RunTrace`'s telescope, plus `nonhalt-noncall`.
--
-- `Supply` — the block-steps and the resource bounds — is NOT here yet: ten of
-- the 42 block-steps are still missing at riscv64, four of them behind the
-- CALL WINDOW. See the handoff for the measured list.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.RiscV64.Syntax using (slot-size)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Name using (CanonicalName)
-- imported UNAPPLIED, so the module's own `FS`/`word-eq` can be threaded into
-- the resource parameter's type — a parameter's type is elaborated before the
-- body, where the applied `open import … FS word-eq` has not run.
import Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation as FSimr
import Once.Adequacy.ArchCorrectness.RiscV64.FlatCorrespondence as FCr
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RLr
import Once.CCC.Target.RiscV64.Semantics as RS
open import Once.CCC.Machine.SMCore using
  (AbstractTrace; instr-load; s-addr-slot; s-addr-at; s-tag; s-const; AbstractReg; instr-ctrl; c-ret; c-start; start-stack-words; instr-room; instr-sigop; module Room)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Target.RiscV64.Syntax using (slots)
open import Once.Target.RiscV64.PhysReg using (sp; a0; a1; t0)
import Once.Target.GpOrder
import Once.Target.RiscV64.PhysReg
open import Once.Target.RiscV64.PhysReg using (Reg)
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (slot-to-disp)
open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
open import Once.Type using (fits-int; fits-float)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Float.Decimal using (Decimal)
open import Data.Integer.Base using (ℤ)
import Data.Maybe.Relation.Unary.All
open import Data.Maybe.Base using (just)

open import Once.SigOp.Declared using (DeclaredIn)
import Once.IR.Semantics.Trace
import Data.List.Relation.Unary.All
import Data.Bool
import Once.SigOp.Info
import Once.Arith.Machine.ThreeAddr
import Once.CCC.Target.RiscV64.RegSigop
open import Data.Product.Base using (Σ)
import Once.Adequacy.CPU.RiscV64.ABIMachine
import Once.Adequacy.CPU.Implements
import Once.Memory.RuntimeContract
import Once.CCC.Target.RiscV64.RuntimeParams
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalDeclared
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalEvent
import Once.Target.ABI.Window
import Once.CCC.Codegen.StackDepth
open import Once.CCC.FrameSemantics using (fs-numerics)
open import Once.Target.Arch using (riscv64; arch-numerics)
module Once.Adequacy.ArchCorrectness.RiscV64.ConcFlatSim
  (o : CanonicalName)
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  -- …and the float format pinned to this target's, the companion of `word-eq`
  -- (plan 0.73, D113). Passed straight through to `FlatSimulation`, which is
  -- where the emitter's `round binary64` and the machine's `float-format FS`
  -- have to be shown to be the same number.
  (fmt-eq : FrameSemantics.float-format FS ≡ binary64)
  -- …and its register count (plan 0.159 R4, D531): `fs-gp FS` is the `gp-k` of this
  -- target's roles, so every register the flat machine admits is one it has
  (gp-eq : FrameSemantics.fs-gp FS ≡ Once.Target.GpOrder.size Once.Target.RiscV64.PhysReg.gp-order)
  -- …and its caller-saved block (plan 0.166 step 5, D792): a buffer SigOp may write the order's block
  (sclob-eq : FrameSemantics.fs-sclob FS ≡ Once.Target.GpOrder.sclob Once.Target.RiscV64.PhysReg.gp-order)
  -- D644/D647: the frame semantics computes inline the SigOps this arch does (at the operands' literals, D918),
  -- and reads no operand from memory (`refl` at riscv64's)
  (rsig-eq : ∀ {A B} (si : Once.SigOp.Info.SigOpInfo A B)
           → ∀ ls → FrameSemantics.fs-rsig FS si ls ≡ Data.Bool._∨_ (Once.Arith.Machine.ThreeAddr.ThreeAddr.inline? Once.CCC.Target.RiscV64.RegSigop.arch si) (Once.Arith.Machine.ThreeAddr.ThreeAddr.inlineL Once.CCC.Target.RiscV64.RegSigop.arch si ls))
  (memop-eq : FrameSemantics.fs-memop FS ≡ Data.Bool.false)
  -- (THE SLOT ADDRESS DOES NOT WRAP — `slot-addr-no-wrap`, riscv64's `addi`
  -- computing a slot's address, a real add — STOOD HERE as a parameter, D087
  -- class. D766 continued: it is `InSpace.slot-range`, from the correspondence
  -- (a frame ends at the next frame's base) and the run (the outermost frame
  -- ends at a frame base, `FlatCore.OuterFrame`); see `riscv64-lea-slot`.)
  -- …AND THE REST OF THE FAMILY (plan 0.65 G2). Bundled as the two records
  -- `RiscV64/ResourceBounds` defines, exactly as x86-64 threads them (the three
  -- room bounds left with plan 0.123 A.4 step 5): resource bounds are PARAMETERS, never postulates
  -- (D087) — a linker that sizes the image discharges them, and a parameter is
  -- what leaves room for that.
  --
  -- SPELLED OUT, not named from `ResourceBounds` — that module IMPORTS this one
  -- (it is what keeps this file reachable from the four clusters), so naming
  -- its types here is a cycle. x86-64 does the same, and its apex is where the
  -- two meet.
  -- D766: `reg-range` (every register, REFUTED: `RegRangeRefuted`) and
  -- `ret-no-wrap` stood here. What they gave — `sp`, `s2` and a return's
  -- caller base in range — are frame bases by the correspondence
  -- (`CompiledCorrespondence.InSpace`), so this is all that is taken: a frame
  -- base is a word (`ResourceBounds.frame-range`, from the platform contract).
  (frame-range : ∀ (f : FrameSemantics.Frame FS) → FrameSemantics.frame-base FS f < RS.W.modulus)
  -- plan 0.111 S4 (c): a frame is in the stack's region, and aligned as the convention asks
  (in-stack : ∀ f → FrameSemantics.frame-base FS f ≤ Once.Memory.RuntimeContract.RuntimeContract.stack-upper Once.CCC.Target.RiscV64.RuntimeParams.rv64-runtime)
  (align-eq : suc (FrameSemantics.frame-align FS) ≡ 2)
  -- …and its numerics are the target's
  (num-eq : fs-numerics FS ≡ arch-numerics riscv64)
  (tag-fits : ∀ {hv : FCr.FlatCorrespondence.HeapView FS word-eq} (prog : AbstractTrace)
                (fs : FlatMachine.FlatState {FS}) (s : RS.State) (n : ℕ) (r : AbstractReg)
            → RLr.RunLow o FS slot-size word-eq prog fs
            → FSimr.CompiledCorrespondence.CompiledCorr o FS word-eq fmt-eq hv prog fs s
            → FlatMachine.fetch {FS} prog (FlatMachine.FlatState.fpc {FS} fs)
                ≡ just (instr-load (s-tag n) r)
            → n < RS.W.modulus)
  (lit-fits : ∀ {hv : FCr.FlatCorrespondence.HeapView FS word-eq} (prog : AbstractTrace)
                (fs : FlatMachine.FlatState {FS}) (s : RS.State) (v : ℤ) (r : AbstractReg)
            → RLr.RunLow o FS slot-size word-eq prog fs
            → FSimr.CompiledCorrespondence.CompiledCorr o FS word-eq fmt-eq hv prog fs s
            → FlatMachine.fetch {FS} prog (FlatMachine.FlatState.fpc {FS} fs)
                ≡ just (instr-load (s-const fits-int v) r)
            → Once.CCC.Machine.SMCore.AbstractExec.lit-value {FS} fits-int v < RS.W.modulus)
  (float-fits : ∀ {hv : FCr.FlatCorrespondence.HeapView FS word-eq} (prog : AbstractTrace)
                  (fs : FlatMachine.FlatState {FS}) (s : RS.State) (v : Decimal) (r : AbstractReg)
              → RLr.RunLow o FS slot-size word-eq prog fs
              → FSimr.CompiledCorrespondence.CompiledCorr o FS word-eq fmt-eq hv prog fs s
              → FlatMachine.fetch {FS} prog (FlatMachine.FlatState.fpc {FS} fs)
                  ≡ just (instr-load (s-const fits-float v) r)
              → Once.CCC.Machine.SMCore.AbstractExec.lit-value {FS} fits-float v < RS.W.modulus)
  -- plan 0.111 S3c (D770): the implementation's callees, and that they implement
  -- the world this frame semantics runs in: an external call is the callee's.
  (callees : Once.Adequacy.CPU.RiscV64.ABIMachine.Callees)
  (implements : Once.Adequacy.CPU.Implements.Implements (FrameSemantics.fs-interp FS) callees)
  -- …and the room checks ran at its callees' declared words (D798: `refl` at the arch's instance)
  (rooms-eq : FrameSemantics.fs-rooms FS ≡ Once.Target.ABI.Window.rooms-of riscv64 (Once.Adequacy.CPU.Implements.Implements.needs implements))
  where

open import Data.Nat using (ℕ; suc; _+_)
open import Data.Bool using (true; false)
import Data.Bool
import Data.Unit
import Data.Sum
import Once.Target.SymbolFresh
import Data.Nat
import Data.Nat.Base
import Once.Spec.Numerics
import Data.Nat.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List using (List)
open import Data.Product.Base using (_×_; _,_; uncurry)
open import Data.Maybe.Properties using (just-injective)
open import Data.Product.Base using (proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong)

open import Once.CCC.Target.RiscV64.Syntax using
  (Instr; label; ld; sd; add; sub; mul; divr; remr; slt; seqz; xori1; blt; bge; sltu; addi; li; auipc; lla; lla-sym; mv; beq; bne; jal; jalr; j; ret; call; call-sym; nop; unimp; bgeu-fwd; local-1; bgeu-fwd2; local-2; slli; bltu-fwd2; beqz-fwd3; local-3)
import Once.CCC.Target.RiscV64.Semantics as R
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (compile-abstract; compile-trace; ext-move; sigop-code-int; sigop-code-ext)
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Once.Adequacy.ArchCorrectness.RiscV64.RegRoles using (riscv64-roles)
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition FS using
  (is-label?; skip-law; label-hit; label-miss; headView)
open import Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas using (fetch-exec; execInstr-ld; jump-to-exec; land)
open import Once.Adequacy.CPU.RiscV64 using (ev-riscv64; block-env)
import Once.Compile.Emit as Emit
import Once.Adequacy.BlockTable as BT
open import Once.Target.Backend using (file-table)
import Once.Arith.Backend.RiscV64.Emit as AE
open import Once.Adequacy.CPU.RiscV64 using (block-env-hit; block-env-sound)
open import Once.Adequacy.RewriteOwned using (BlockOf; is-block; block-not-in-memory)
import Once.Adequacy.ArchCorrectness.RiscV64.ArithFrame as AF
import Once.Adequacy.ArchCorrectness.RiscV64.ExternalCall as XCall
open import Once.Adequacy.CPU.RiscV64.ABIMachine using (machine)
open import Once.Target.RiscV64.ABI using (lp64-riscv64)
open import Once.Adequacy.CPU.Callees using (module ImplCallees; callee-at)
open import Once.Adequacy.ArchCorrectness.FlatCore.ExternalMeant FS machine lp64-riscv64 (arch-numerics riscv64) using (Meant)
module XC = XCall o FS word-eq fmt-eq align-eq in-stack sclob-eq using (pre-at; external-call; external-held)
import Once.Adequacy.ArchCorrectness.FlatCore.ExternalCodomain as Codomain
import Once.Spec.Signature as S
open import Once.IR.Semantics.Event using (toEvent)
import Once.Adequacy.ArchCorrectness.RiscV64.ArithBlockValue o FS word-eq fmt-eq as ABV
open import Once.Arith.Backend.XInstr.SpillBound using (SpillsWF; block-spills)
open import Once.Arith.Backend.XInstr.CodeGen using (emit-program)
open import Once.Arith.Machine.Compile using (compile-abs; required-scratch; normalize)
open import Once.Arith.Machine.IR using (mk-block)
open import Once.Arith.Type using (NInt; NFloat)
open import Once.CCC.Codegen.StackDepth using (sigop-need; words-of; owner-need)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (role-sp; role-clos; role-heap; role-in1; role-out; role-gp; outside-block)
open import Data.Nat.Properties using (*-distribʳ-+; *-comm; m≤n+m; m+n≤o⇒n≤o; ≤-trans; +-monoʳ-≤; +-comm)
open import Data.Nat using (_*_)
open import Data.Empty using (⊥-elim)
import Data.Empty
open import Once.Arith.Machine.IR using (ArithBlock)
open import Relation.Binary.PropositionalEquality.Core using (subst)
open import Data.String.Base using (String)
open import Data.Product.Base using (Σ)
open import Once.CCC.Machine.SMCore using (LocState)
open import Once.Adequacy.ArchCorrectness.ArithSimRiscV64 using (val-riscv64)
open import Once.Arith.Backend.XInstr.Syntax using (XInstr)
open import Once.Arith.Backend.RiscV64.Dispatch using (dispatch-arith)
import Once.Arith.Backend.RiscV64.RunTrace as RTr
import Once.Adequacy.ArchCorrectness.FlatCore.EngineInterface as EI
import Once.Adequacy.ArchCorrectness.FlatCore.EventEngine as Engine
import Once.Adequacy.ArchCorrectness.FlatCore.EventDispatch as Dispatch

------------------------------------------------------------------------
-- HOW FUEL PEELS. Six premise-free readouts of `Semantics.exec`, one branch
-- at a time — the only thing the generic engine needs from its definition.
-- Identical to x86-64's, because the two `exec`s are written identically.
------------------------------------------------------------------------
private
  -- a running machine's `exec` is its step's, continued
  exec-on : ∀ n prog s {m} → R.State.halted s ≡ false → R.step-not-halted prog s ≡ m → R.exec (suc n) prog s ≡ R.exec-cont n prog m
  exec-on n prog s h e = trans (cong (λ b → Data.Bool.if b then just s else R.exec-cont n prog (R.step-not-halted prog s)) h) (cong (R.exec-cont n prog) e)

  step-at : ∀ prog s {i m} → R.fetch prog (R.State.pc s) ≡ just i → R.execInstr prog s i ≡ m → R.step-not-halted prog s ≡ m
  step-at prog s ftq e = trans (fetch-exec {prog} {s} ftq) e

  off-end : ∀ prog s → R.fetch prog (R.State.pc s) ≡ nothing → R.step-not-halted prog s ≡ just (record s { halted = true })
  off-end prog s e rewrite e = refl

r-exec-zero : ∀ prog s → R.exec 0 prog s ≡ just s
r-exec-zero prog s = refl

r-exec-halted : ∀ n prog s → R.State.halted s ≡ true → R.exec (suc n) prog s ≡ just s
r-exec-halted n prog s h = cong (λ b → Data.Bool.if b then just s else R.exec-cont n prog (R.step-not-halted prog s)) h

-- past the end: the machine halts IN PLACE, so whatever `exec` lands on is halted
r-exec-end : ∀ n prog s {s'} → R.State.halted s ≡ false
           → R.fetch prog (R.State.pc s) ≡ nothing
           → R.exec (suc n) prog s ≡ just s' → R.State.halted s' ≡ true
r-exec-end n prog s h ftn eq = sym (cong R.State.halted (just-injective (trans (sym (exec-on n prog s h (off-end prog s ftn))) eq)))

-- (`ins` rather than `j` for the fetched instruction: riscv64 HAS an
-- instruction constructor called `j`.)
r-exec-stuck : ∀ n prog s ins → R.State.halted s ≡ false
             → R.fetch prog (R.State.pc s) ≡ just ins
             → R.execInstr prog s ins ≡ nothing → R.exec (suc n) prog s ≡ nothing
r-exec-stuck n prog s ins h ftq exn = exec-on n prog s h (step-at prog s ftq exn)

r-exec-step-halt : ∀ n prog s ins s₁ → R.State.halted s ≡ false
                 → R.fetch prog (R.State.pc s) ≡ just ins
                 → R.execInstr prog s ins ≡ just s₁ → R.State.halted s₁ ≡ true
                 → R.exec (suc n) prog s ≡ just s₁
r-exec-step-halt n prog s ins s₁ h ftq exq h1 = trans (exec-on n prog s h (step-at prog s ftq exq)) (cong (λ b → Data.Bool.if b then just s₁ else R.exec n prog s₁) h1)

r-exec-step-run : ∀ n prog s ins s₁ → R.State.halted s ≡ false
                → R.fetch prog (R.State.pc s) ≡ just ins
                → R.execInstr prog s ins ≡ just s₁ → R.State.halted s₁ ≡ false
                → R.exec (suc n) prog s ≡ R.exec n prog s₁
r-exec-step-run n prog s ins s₁ h ftq exq h1 = trans (exec-on n prog s h (step-at prog s ftq exq)) (cong (λ b → Data.Bool.if b then just s₁ else R.exec n prog s₁) h1)

------------------------------------------------------------------------
-- THE ONE ISA ENUMERATION the trace backbone needs: a step that leaves the
-- machine RUNNING was not a `call-sym`, because `execInstr (call-sym _)`
-- always halts. One clause per instruction; the `call-sym` case is the absurd
-- one, ruled out by the halt clash.
------------------------------------------------------------------------
private
  t≢f : true ≡ false → Data.Empty.⊥
  t≢f ()

r-nonhalt-noncall : ∀ prog s ins {s₁} → R.execInstr prog s ins ≡ just s₁
                  → R.State.halted s₁ ≡ false → RTr.matchCall ins ≡ nothing
r-nonhalt-noncall prog s (call-sym lbl) eq hnh = ⊥-elim (t≢f (trans (cong R.State.halted (just-injective eq)) hnh))
r-nonhalt-noncall prog s (ld _ _ _)   eq hnh = refl
r-nonhalt-noncall prog s (sd _ _ _)   eq hnh = refl
r-nonhalt-noncall prog s (add _ _ _)  eq hnh = refl
r-nonhalt-noncall prog s (sub _ _ _)  eq hnh = refl
r-nonhalt-noncall prog s (sltu _ _ _)  eq hnh = refl
r-nonhalt-noncall prog s (mul _ _ _)   eq hnh = refl
r-nonhalt-noncall prog s (divr _ _ _)  eq hnh = refl
r-nonhalt-noncall prog s (remr _ _ _)  eq hnh = refl
r-nonhalt-noncall prog s (slt _ _ _)   eq hnh = refl
r-nonhalt-noncall prog s (seqz _ _)    eq hnh = refl
r-nonhalt-noncall prog s (xori1 _ _)   eq hnh = refl
r-nonhalt-noncall prog s (blt _ _ _)   eq hnh = refl
r-nonhalt-noncall prog s (bge _ _ _)   eq hnh = refl
r-nonhalt-noncall prog s (addi _ _ _) eq hnh = refl
r-nonhalt-noncall prog s (li _ _)     eq hnh = refl
r-nonhalt-noncall prog s (auipc _ _)  eq hnh = refl
r-nonhalt-noncall prog s (lla _ _)    eq hnh = refl
r-nonhalt-noncall prog s (lla-sym _ _) eq hnh = refl
r-nonhalt-noncall prog s (mv _ _)     eq hnh = refl
r-nonhalt-noncall prog s (beq _ _ _)  eq hnh = refl
r-nonhalt-noncall prog s (bne _ _ _)  eq hnh = refl
r-nonhalt-noncall prog s (jal _ _)    eq hnh = refl
r-nonhalt-noncall prog s (jalr _ _ _) eq hnh = refl
r-nonhalt-noncall prog s (j _)        eq hnh = refl
r-nonhalt-noncall prog s ret          eq hnh = refl
r-nonhalt-noncall prog s (call _)     eq hnh = refl
r-nonhalt-noncall prog s nop          eq hnh = refl
r-nonhalt-noncall prog s unimp        eq hnh = refl
r-nonhalt-noncall prog s (bgeu-fwd _ _) eq hnh = refl
r-nonhalt-noncall prog s local-1      eq hnh = refl
r-nonhalt-noncall prog s (bgeu-fwd2 _ _) eq hnh = refl
r-nonhalt-noncall prog s local-2      eq hnh = refl
r-nonhalt-noncall prog s (label _)    eq hnh = refl
r-nonhalt-noncall prog s (slli _ _ _)  eq hnh = refl
r-nonhalt-noncall prog s (bltu-fwd2 _ _) eq hnh = refl
r-nonhalt-noncall prog s (beqz-fwd3 _) eq hnh = refl
r-nonhalt-noncall prog s local-3      eq hnh = refl

------------------------------------------------------------------------
-- THE THREE INTERFACE RECORDS.
------------------------------------------------------------------------

-- plan 0.119 D5: every control lowering is non-empty.
open import Data.List using (length)
open import Data.Nat using (s≤s; z≤n)
open import Once.CCC.Machine.SMCore using (FlatCtrl; instr-ctrl; c-label; c-jmp; c-branch-tag-zero; c-branch-reg; c-entry; c-ret; c-call-fn; c-start; c-leave; cd-tag; cd-cmp; cd-zf; ro-reg; ro-at; ro-lit)
open import Once.Arith.CmpOp using (c-eq; c-ne; c-lt; c-ge; c-gt; c-le)
import Once.CCC.Target.RiscV64.AbstractToRiscV
import Once.CCC.Label
-- (plan 0.165 C1) the compare-and-branch: one `b<cc>`, or the trap
cmpBr-len : ∀ o z a b ℓ → length (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a b ℓ) ≡ 1
cmpBr-len c-eq Data.Bool.true a b ℓ = refl
cmpBr-len c-eq Data.Bool.false a b ℓ = refl
cmpBr-len c-ne Data.Bool.true a b ℓ = refl
cmpBr-len c-ne Data.Bool.false a b ℓ = refl
cmpBr-len c-lt Data.Bool.true a b ℓ = refl
cmpBr-len c-lt Data.Bool.false a b ℓ = refl
cmpBr-len c-ge Data.Bool.true a b ℓ = refl
cmpBr-len c-ge Data.Bool.false a b ℓ = refl
cmpBr-len c-gt Data.Bool.true a b ℓ = refl
cmpBr-len c-gt Data.Bool.false a b ℓ = refl
cmpBr-len c-le Data.Bool.true a b ℓ = refl
cmpBr-len c-le Data.Bool.false a b ℓ = refl
cmp-len : ∀ o z a x ℓ → 1 ≤ length (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBrO o z a x ℓ)
cmp-len o z a (ro-reg b)       ℓ = Data.Nat.Properties.≤-reflexive (sym (cmpBr-len o z a (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for b) ℓ))
cmp-len o z a (ro-lit 0)       ℓ = Data.Nat.Properties.≤-reflexive (sym (cmpBr-len o z a Once.Target.RiscV64.PhysReg.zero ℓ))
cmp-len o z a (ro-lit (suc n)) ℓ = s≤s z≤n
cmp-len o z a (ro-at _ _)      ℓ = s≤s z≤n

ctrl-len-arch : ∀ (c : FlatCtrl) → 1 ≤ length (compile-abstract (instr-ctrl c))
ctrl-len-arch (c-label _) = s≤s z≤n
ctrl-len-arch (c-jmp _) = s≤s z≤n
ctrl-len-arch (c-branch-tag-zero _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-tag _) Data.Bool.true _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-tag _) Data.Bool.false _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-zf _) Data.Bool.true _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-zf _) Data.Bool.false _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (cd-cmp o r x) z m) = cmp-len o z (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) x (Once.CCC.Label.once m)
ctrl-len-arch (c-entry _ _) = s≤s z≤n
ctrl-len-arch (c-ret _) = s≤s z≤n
ctrl-len-arch (c-call-fn _) = s≤s z≤n
ctrl-len-arch (c-start b rsv) = st-len (AC.room-fits? (rsv Data.Nat.+ b))
  where
    import Once.CCC.Target.RiscV64.AbstractToRiscV as AC
    import Data.Nat
    open import Data.Bool using (Bool; true; false)
    open import Data.List using (_++_)
    -- D488: the start's check is its code or its call
    st-len : ∀ (c : Bool) → 1 ≤ length (AC.fits-or-out c (AC.room-code (rsv Data.Nat.+ b)) ++ AC.start-tail b rsv)
    st-len true  = s≤s z≤n
    st-len false = s≤s z≤n
ctrl-len-arch c-leave = s≤s z≤n
ctrl-len-arch (c-branch-reg (Once.CCC.Machine.SMCore.cd-mem _ _) Data.Bool.true _) = s≤s z≤n
ctrl-len-arch (c-branch-reg (Once.CCC.Machine.SMCore.cd-mem _ _) Data.Bool.false _) = s≤s z≤n
ctrl-len-arch (Once.CCC.Machine.SMCore.c-push _) = s≤s z≤n
ctrl-len-arch (Once.CCC.Machine.SMCore.c-pop _) = s≤s z≤n
ctrl-len-arch (Once.CCC.Machine.SMCore.c-push-at _ _) = s≤s z≤n
ctrl-len-arch (Once.CCC.Machine.SMCore.c-keep _) = s≤s z≤n
ctrl-len-arch (Once.CCC.Machine.SMCore.c-call-top _) = s≤s z≤n

riscv64-emitter : EI.Emitter FS Reg
riscv64-emitter = record
  { Instr = Instr
  ; compile-abstract = compile-abstract ; compile-trace = compile-trace
  ; ct-nil = refl ; ct-cons = λ _ _ → refl
  ; mfetch = R.fetch
  ; mfetch-nil = λ _ → refl ; mfetch-zero = λ _ _ → refl ; mfetch-suc = λ _ _ _ → refl
  ; is-label? = is-label? ; mk-label = label ; find-label-go = R.find-label-go
  ; find-label-nil = λ _ _ → refl ; skip-law = skip-law
  ; label-hit = label-hit ; label-miss = label-miss ; headView = headView
  ; find-label = R.find-label ; find-label-def = λ _ _ → refl
  ; ctrl-len = ctrl-len-arch
  }

riscv64-machine : EI.Machine FS Reg riscv64-emitter
riscv64-machine = record
  { State = R.State ; rreg = λ s r → R.readReg (R.State.regs s) r
  ; memory = R.State.memory
  ; xhalted = R.State.halted ; heap-base = R.heap-base ; xpc = R.State.pc
  -- `jalr` writes the LINK REGISTER and nothing else: until the callee's
  -- `sd ra` there is no cell to point at, so the claim ignores the address.
  ; link-claim = FSimr.riscv64-link-claim o FS word-eq fmt-eq
  ; mexecInstr = R.execInstr ; exec = R.exec
  ; exec-zero = r-exec-zero ; exec-halted = r-exec-halted ; exec-end = r-exec-end
  ; exec-stuck = r-exec-stuck ; exec-step-halt = r-exec-step-halt
  ; exec-step-run = r-exec-step-run
  -- (decision B) riscv64 has no flags: a compare with 0 tests its register (`beqz`/`bnez`)
  ; zf-ok         = λ _ _ → Data.Unit.⊤   -- (`CompiledCorrespondence.NoFlags`)
  }


open import Once.SigOp.Info using (SigOpInfo; Internal; External; module SigOpInfo)
open SigOpInfo using (sem)
open import Once.Target.Symbol using (once-symbol-path)

-- Plan 0.107: THE ARITH TABLE IS THE FILE'S — the block table `Once.Compile`
-- emits for the program whose image this is. It was the postulated
-- `arith-env-riscv64`, "read off the code"; the code does not hold it, the file does.
riscv64-arith-table : AbstractTrace → (String → Maybe (List XInstr × ℕ)) → Set
riscv64-arith-table prog env =
  Σ (List ArithBlock) (λ bs → Data.List.Relation.Unary.All.All (BT.SigNamed bs) prog
                                × (env ≡ block-env (file-table AE.block-payload bs))
                                × (∀ {A B} (si : SigOpInfo A B) k → External (sem si) → FlatMachine.fetch {FS} prog k ≡ just (instr-sigop si)
                                     → (env (once-symbol-path (SigOpInfo.name si)) ≡ nothing) × DeclaredIn (Once.IR.Semantics.Trace.Interp.sig (FrameSemantics.fs-interp FS)) si))

------------------------------------------------------------------------
-- plan 0.111 S2.1 (D770): THE MOVES BEFORE AN EXTERNAL CALL, as the model runs
-- them (`AbstractToRiscV.ext-move`): a block answer's destination into `a1`,
-- then the argument into `a0` (`Once.Target.RiscV64.ABI.lp64-riscv64`).
------------------------------------------------------------------------
ext-pre-at : Data.Bool.Bool → R.State → R.State
ext-pre-at = XC.pre-at

ext-pre-riscv64 : ∀ {A B} → SigOpInfo A B → R.State → R.State
ext-pre-riscv64 si = ext-pre-at (block-answer (SigOpInfo.conB si))

ext-moves-at : ∀ d prog s → R.State.halted s ≡ Data.Bool.false
             → EI.Moves FS Reg RTr.matchCallS (R.execInstr prog) R.State.halted R.State.pc (ext-move d) s (ext-pre-at d s)
ext-moves-at Data.Bool.true  prog s h =
  EI.moves-one refl refl h (+-comm (R.State.pc s) 1) (EI.moves-one refl refl h (+-comm (R.State.pc s + 1) 1) EI.moves-none)
ext-moves-at Data.Bool.false prog s h = EI.moves-one refl refl h (+-comm (R.State.pc s) 1) EI.moves-none

riscv64-traceloop : EI.TraceLoop FS Reg riscv64-emitter riscv64-machine
riscv64-traceloop = record
  { Payload = List XInstr × ℕ
  ; matchCall = RTr.matchCallS
  -- plan 0.105: an external call returns with the world's answer in `a0`, the
  -- world being the frame semantics' interpretation.
  ; ret-call = RTr.ret-call-by callees
  ; dispatchArith = uncurry (dispatch-arith val-riscv64)
  ; ev-arch = ev-riscv64 callees ; ArithTable = riscv64-arith-table
  ; sigop-call = call-sym
  ; sigop-lowering = λ si int → sigop-code-int int (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si))
  ; ext-setup = λ si → ext-move (block-answer (SigOpInfo.conB si))
  ; ext-pre = ext-pre-riscv64
  ; sigop-lowering-ext = λ si ext → sigop-code-ext ext (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si))
  ; ext-moves = λ si prog s h → ext-moves-at (block-answer (SigOpInfo.conB si)) prog s h
  ; sigop-matchCall = λ _ _ → refl
  ; leave-lowering = refl
  ; nonhalt-noncall = r-nonhalt-noncall
  }

-- `using`, for the same reason as the dispatch's application at the end.
module EE = Engine o FS slot-size word-eq Reg riscv64-roles R.W.modulus
                   riscv64-emitter riscv64-machine riscv64-traceloop
  using ( FlatInv; room-same; mkFlatInv; flat-inv-step; block-run-exec
        ; events-running-end; sigop-concrete-fetch; sigop-run-arith
        ; sigop-run-external; event-of-pure; StuckAt; StuckSteps
        ; stuck-result; Supply; PushAt; pa-null; pa-word; Exhausts; exh-call
        ; module CFC; module RT; module FlatComposition; module RunContext′ )

open EE using (StuckAt; StuckSteps)

-- the ABSTRACT machine's own vocabulary, which the stuck routes state their
-- premises in (`hiding (Instr)`: this module's `Instr` is the CONCRETE one)
open import Once.CCC.Machine.SMCore hiding (Instr)
open import Once.Memory.HeapAddress using (offsetHL)
open LocState using (halted; regs)
open import Once.CCC.Machine.Locations using (AtDynamic)
open FlatMachine {FS} using (fetch; find-label; flat-exec-instr; module FlatState)
open FlatState using (floc; fpc; falloc)
open ExecFinal {FS} using (in-block?)
open AllocState using (block-size)
open MemOps {FS} using (readLoc)
open import Once.CCC.Label using (once)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatEventTrace {FS} using (event-of)
-- (`zero` is BOTH a riscv64 register and `ℕ`'s constructor; the register is
-- renamed so the two never collide in this module.)
open import Once.Target.RiscV64.PhysReg using (a0; t0; t1) renaming (zero to rzero)
open import Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition FS Instr
  compile-abstract compile-trace refl (λ _ _ → refl)
  R.fetch (λ _ → refl) (λ _ _ → refl) (λ _ _ _ → refl)
  is-label? label R.find-label-go (λ _ _ → refl) skip-law
  label-hit label-miss headView
  using (find-label-none-corr)

------------------------------------------------------------------------
-- …AND THE ONE BLOCK-STEP WHOSE SHAPE DIFFERED (plan 0.65 G2).
--
-- `bs-lea-slot` offers `(cc, h, ft, run)`. riscv64's block-step wants a range
-- fact instead of the run context, and this is the arch converting one into
-- the other — once through a resource parameter, since D766 continued through
-- a theorem (`InS.slot-range` over the run's `OFr.low-outer`). The pattern the
-- slice-2 note described: the field is the ENGINE's interface, and an arch
-- needing something else derives it here.
--
-- The `RunAt` is in that interface BECAUSE OF THIS ARCH (2026-08-16): without
-- it the bound below is refutable, and x86-64 — which pays nothing, its `lea`
-- needing no range fact — simply drops the argument.
--
-- Stated at exactly the field's type, so `Supply`'s `bs-lea-slot` is this.
------------------------------------------------------------------------
import Once.Adequacy.ArchCorrectness.RiscV64.PushAlloc
module PushAlloc = Once.Adequacy.ArchCorrectness.RiscV64.PushAlloc o FS word-eq fmt-eq
  using (cpush-step-riscv64; cpush-at-null-riscv64; cpush-at-word-riscv64; bumpt-step-riscv64; fits-step-riscv64)
import Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation
module FlatSimulation = Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation o FS word-eq fmt-eq using
  (block-step-lea-slot; w-lit; cmp-lit-step; block-step-link; block-step-next; block-step-r-bit; block-step-call-top; block-step-keep; block-step-pop; room-step-riscv64; zroom-step-riscv64; lroom-step-riscv64; start-step-riscv64; w-zf
  ; block-step-load-reg
  ; block-step-c-label; block-step-free-heap; block-step-free-chain; block-step-c-branch-reg; block-step-r-dead; block-step-out-z; br-step; w-cmp; ff
  ; block-step-save-closure-reg; block-step-load-tag
  ; block-step-load-slot; block-step-store-slot
  ; block-step-load-at; block-step-store-at; block-step-load-rec; block-step-load-rec-dead; block-step-store-rec; block-step-addr-at; addr-at-no-wrap; block-step-load-at-stack; block-step-store-at-stack
  ; block-step-c-jmp
  ; block-step-c-branch-tag-zero; block-step-c-branch-tag-nz
  ; block-step-c-thunk; block-step-out-nz; block-step-c-ret
  ; block-step-load-const; block-step-load-const-float
  ; block-step-load-code-addr; block-step-call; block-step-call-fn; block-step-alloc-heap
  -- `CompiledCorr`, `dataCorr`, `pc-off`, `BlockStep(s)` come from this copy's
  -- `CompiledCorrespondence` (opened below), not from `EE`: binding them from
  -- both would make every use ambiguous.
  --
  -- `HeapView` is NOT here: it is not exported by `FlatSimulation` at all. Its
  -- real source is the `FlatCorrespondence` import just below.
  ; module CompiledCorrespondence)
open FlatSimulation
open FlatSimulation.CompiledCorrespondence using (CompiledCorr; BlockStep; BlockSteps; condM; CondW; NoFlags; rsigop-zf-none; move-zf-none; store-zf-none)
import Once.Adequacy.ArchCorrectness.RiscV64.RSigopStep
module RSigopStep = Once.Adequacy.ArchCorrectness.RiscV64.RSigopStep o FS word-eq fmt-eq rsig-eq memop-eq using (block-step-r-sigop)
open FlatSimulation.CompiledCorrespondence.CompiledCorr using (dataCorr; pc-off)
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatCorrespondence FS word-eq using
  (module FlatCorrespondence)
open FlatCorrespondence using (HeapView)
-- plan 0.123 α′ (e): the arch-free frame lemma of an arith SigOp's run
module CFr = FCr FS word-eq
  using (module FlatCorrespondence)
open import Once.Adequacy.ArchCorrectness.RiscV64.FlatComposition FS using (module FlatComposition)
open FlatComposition using (blk-off; blk-len; blk-off-suc)
open import Once.Adequacy.ArchCorrectness.FlatCore.SigOpFrame
       o FS slot-size word-eq Reg riscv64-roles R.State (FSimr.rreg' o FS word-eq fmt-eq) R.State.memory R.State.halted R.heap-base
       (FSimr.riscv64-link-claim o FS word-eq fmt-eq) R.State.pc Once.CCC.Target.RiscV64.Syntax.Program compile-trace
       R.find-label blk-off blk-len R.exec R.W.modulus
  using (ArithRun; sigop-arith-step)
-- D766: `sp` is a frame base and `s2` below it, so words (`CompiledCorrespondence.InSpace`)
open import Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
       o FS slot-size word-eq Reg riscv64-roles R.State (FSimr.rreg' o FS word-eq fmt-eq) R.State.memory R.State.halted R.heap-base
       (FSimr.riscv64-link-claim o FS word-eq fmt-eq) R.State.pc Once.CCC.Target.RiscV64.Syntax.Program compile-trace
       R.find-label blk-off blk-len R.exec R.W.modulus
  using (module InSpace)
module InS = InSpace frame-range
import Once.Adequacy.ArchCorrectness.FlatCore.OuterFrame as OFr
open import Data.Nat.Properties using (+-comm)

riscv64-lea-slot : ∀ {hv : HeapView} prog fs s r slot → CompiledCorr hv prog fs s
                 → halted (floc fs) ≡ false
                 → fetch prog (fpc fs) ≡ just (instr-load (s-addr-slot slot) r)
                 → slot < AllocState.frame-slots (falloc fs)
                 → RLr.RunLow o FS slot-size word-eq prog fs
                 → FCr.FlatCorrespondence.RegsReal FS word-eq → AbstractExec.load-ok? {FS} (s-addr-slot slot) r (floc fs) ≡ true
                 → BlockStep hv prog fs s (instr-load (s-addr-slot slot) r)
riscv64-lea-slot prog fs s r slot cc h ft lt run rr ok =
  block-step-lea-slot prog fs s r slot cc h ft lt
    (InS.slot-range slot cc (OFr.low-outer o FS slot-size word-eq prog fs run) lt) rr ok

-- plan 0.123 B.4 α (D385): `addr-at k` is `addi t0, t0, 8k`; its no-wrap
-- fact comes from the target being a mapped cell (below the frontier, which
-- `InS.heap-range` bounds as the heap register's value, D766).
riscv64-addr-at : ∀ {hv : HeapView} prog fs s r′ r k hl → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r)
  → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
  → FCr.FlatCorrespondence.HeapView.HDom hv (offsetHL hl k)
  → in-block? (block-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
  → RLr.RunLow o FS slot-size word-eq prog fs
  → FCr.FlatCorrespondence.RegsReal FS word-eq → AbstractExec.load-ok? {FS} (s-addr-at r′ k) r (floc fs) ≡ true
  → BlockStep hv prog fs s (instr-load (s-addr-at r′ k) r)
riscv64-addr-at prog fs s r′ r k hl cc h ft i-eq live ib run rr ok =
  block-step-addr-at prog fs s r′ r k hl cc h ft i-eq ib
    (addr-at-no-wrap prog fs s r′ k hl {FCr.FlatCorrespondence.load-src-valid FS word-eq rr (s-addr-at r′ k) r (floc fs) ok r′ refl} cc i-eq live (InS.heap-range (dataCorr cc))) rr ok

------------------------------------------------------------------------
-- THE TWO STUCK ROUTES (plan 0.65 G2).
--
-- `EE.stuck-result` has already discharged the ABSTRACT half of each; what an
-- arch owes is only "nothing more comes out of the concrete machine". Both
-- HALT, because `jump-to` with a missing label sets `halted`, so they take
-- one more step and then emit nothing. (The two loads through a pointer to an
-- unwritten cell were stuck routes too, until plan 0.123 A.4 step 4.)
------------------------------------------------------------------------
-- A concrete jump to a MISSING label HALTS (`jump-to`'s `nothing` branch), so
-- it does not stick — it takes one step and then emits nothing.
private
  -- what a step leads to, when it makes no call…
  steps-to : ∀ ev env cprog s i s' → R.State.halted s ≡ false → R.fetch cprog (R.State.pc s) ≡ just i → RTr.matchCall i ≡ nothing
           → R.execInstr cprog s i ≡ just s' → StuckAt ev env cprog s' → StuckAt ev env cprog s
  steps-to ev env cprog s i s' hs ft mc ex stuck lg =
    let (n , e) = stuck lg in suc n , trans (EE.RT.run-events-noncall ev env lg n cprog s i hs ft mc ex) e

  -- …and a halted machine: nothing more
  stops : ∀ ev env cprog s → R.State.halted s ≡ true → StuckAt ev env cprog s
  stops ev env cprog s hd lg = 1 , EE.RT.run-events-halted ev env lg 0 cprog s hd

  running : ∀ {hv : HeapView} {prog fs s} → CompiledCorr hv prog fs s → halted (floc fs) ≡ false → R.State.halted s ≡ false
  running cc h = trans (EE.CFC.FlatCorr.halt-eq (dataCorr cc)) h

stuck-c-jmp : ∀ {hv : HeapView} ev env prog fs s m → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-jmp m))
  → find-label prog m ≡ nothing
  → StuckAt ev env (compile-trace prog) s
stuck-c-jmp ev env prog fs s m cc h ftq fl-eq =
  steps-to ev env (compile-trace prog) s (j (once m)) (record s { halted = true }) (running cc h)
    (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-jmp m)) ftq)) refl
    (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (land s) (find-label-none-corr prog m fl-eq)))
    (stops ev env (compile-trace prog) (record s { halted = true }) refl)


stuck-c-branch-tag-zero : ∀ {hv : HeapView} ev env prog fs s m loc → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero m))
  → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
  → readLoc (floc fs) loc ≡ just (SV-Tag 0)
  → R.State.memory s (R.readReg (R.State.regs s) t0 + 0) ≡ just 0
  → find-label prog m ≡ nothing
  → StuckAt ev env (compile-trace prog) s
stuck-c-branch-tag-zero ev env prog fs s m loc cc h ftq i-eq r-eq rd fl-eq =
  let post = record s { regs = R.writeReg (R.State.regs s) t1 0 ; pc = R.State.pc s + 1 } in
  steps-to ev env (compile-trace prog) s (ld t1 t0 0) post (running cc h)
    (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-tag-zero m)) ftq)) refl
    (execInstr-ld (compile-trace prog) s t1 t0 0 0 rd)
    (steps-to ev env (compile-trace prog) post (beq t1 rzero (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (EE.FlatComposition.fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-tag-zero m)) ftq)) refl
      (trans (jump-to-exec {compile-trace prog} {post} {once m}) (cong (land post) (find-label-none-corr prog m fl-eq)))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))

-- D642: THE REGISTER BRANCH, TAKEN TO A MISSING LABEL: the one `beq/bne` halts
-- the machine (`find-label-none-corr`), as the flat machine halts.
private
  rv-zf : ∀ (s : R.State) r z → FlatMachine.polar {FS} z (just (R.readReg (R.State.regs s) (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.RegRoles.areg riscv64-roles r) Data.Nat.≡ᵇ 0)) ≡ just true
        → FlatMachine.polar {FS} z (just (R.readReg (R.State.regs s) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) Data.Nat.≡ᵇ 0)) ≡ just true
  rv-zf s r z e = subst (λ q → FlatMachine.polar {FS} z (just (R.readReg (R.State.regs s) q Data.Nat.≡ᵇ 0)) ≡ just true) (sym (FCr.reg-for-areg FS word-eq r)) e

  not-t : ∀ b → just (Data.Bool.not b) ≡ just true → b ≡ false
  not-t false _ = refl
  not-t true  ()

-- (plan 0.165 C1) the compare-and-branch taken to a missing label: its one `b<cc>` (`FlatSimulation.br-step`)
-- halts the machine
private
  cmp-stuck : ∀ {hv : HeapView} ev env prog fs s o r r′ z m i rest → CompiledCorr hv prog fs s → halted (floc fs) ≡ false
    → R.fetch (compile-trace prog) (R.State.pc s)
      ≡ R.fetch (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m) Data.List.++ rest) 0
    → R.fetch (compile-trace prog) (R.State.pc s) ≡ just i → RTr.matchCall i ≡ nothing
    → FlatMachine.polar {FS} z (condM s (cd-cmp o r (ro-reg r′))) ≡ just true
    → find-label prog m ≡ nothing
    → StuckAt ev env (compile-trace prog) s
  cmp-stuck ev env prog fs s o r r′ z m i rest cc h fb ft mc w0 fl-eq =
    steps-to ev env (compile-trace prog) s i (record s { halted = true }) (running cc h) ft mc
      (trans (sym (fetch-exec {compile-trace prog} {s} ft))
        (trans (br-step (compile-trace prog) s o z (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m) rest true fb (w-cmp s o r r′ z true w0))
               (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (land s) (find-label-none-corr prog m fl-eq)))))
      (stops ev env (compile-trace prog) (record s { halted = true }) refl)

private
  -- (D918) a compare's code is one branch, no call
  cmpBr-one : ∀ o z a b ℓ → Σ Instr (λ i → (Once.CCC.Target.RiscV64.AbstractToRiscV.cmpBr o z a b ℓ ≡ i Data.List.∷ Data.List.[]) × (RTr.matchCall i ≡ nothing))
  cmpBr-one c-eq false a b ℓ = beq a b ℓ , refl , refl
  cmpBr-one c-ne false a b ℓ = bne a b ℓ , refl , refl
  cmpBr-one c-lt false a b ℓ = blt a b ℓ , refl , refl
  cmpBr-one c-ge false a b ℓ = bge a b ℓ , refl , refl
  cmpBr-one c-gt false a b ℓ = blt b a ℓ , refl , refl
  cmpBr-one c-le false a b ℓ = bge b a ℓ , refl , refl
  cmpBr-one c-eq true  a b ℓ = bne a b ℓ , refl , refl
  cmpBr-one c-ne true  a b ℓ = beq a b ℓ , refl , refl
  cmpBr-one c-lt true  a b ℓ = bge a b ℓ , refl , refl
  cmpBr-one c-ge true  a b ℓ = blt a b ℓ , refl , refl
  cmpBr-one c-gt true  a b ℓ = bge b a ℓ , refl , refl
  cmpBr-one c-le true  a b ℓ = blt b a ℓ , refl , refl

  -- (the operand split first, so the clauses are a case tree)
  stuck-cmp : ∀ {hv : HeapView} ev env prog fs s r x o z m → CompiledCorr hv prog fs s
    → halted (floc fs) ≡ false
    → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg (cd-cmp o r x) z m))
    → FlatMachine.polar {FS} z (condM s (cd-cmp o r x)) ≡ just true
    → CondW s (cd-cmp o r x)
    → find-label prog m ≡ nothing
    → StuckAt ev env (compile-trace prog) s
  stuck-cmp ev env prog fs s r (ro-reg r′) c-eq true m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-eq r r′ true m (bne (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-eq r (ro-reg r′)) true m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-eq r (ro-reg r′)) true m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-eq false m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-eq r r′ false m (beq (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-eq r (ro-reg r′)) false m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-eq r (ro-reg r′)) false m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-ne true m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-ne r r′ true m (beq (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-ne r (ro-reg r′)) true m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-ne r (ro-reg r′)) true m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-ne false m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-ne r r′ false m (bne (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-ne r (ro-reg r′)) false m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-ne r (ro-reg r′)) false m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-lt true m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-lt r r′ true m (bge (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-lt r (ro-reg r′)) true m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-lt r (ro-reg r′)) true m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-lt false m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-lt r r′ false m (blt (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-lt r (ro-reg r′)) false m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-lt r (ro-reg r′)) false m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-ge true m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-ge r r′ true m (blt (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-ge r (ro-reg r′)) true m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-ge r (ro-reg r′)) true m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-ge false m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-ge r r′ false m (bge (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-ge r (ro-reg r′)) false m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-ge r (ro-reg r′)) false m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-gt true m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-gt r r′ true m (bge (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-gt r (ro-reg r′)) true m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-gt r (ro-reg r′)) true m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-gt false m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-gt r r′ false m (blt (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-gt r (ro-reg r′)) false m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-gt r (ro-reg r′)) false m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-le true m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-le r r′ true m (blt (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-le r (ro-reg r′)) true m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-le r (ro-reg r′)) true m)) ftq)) refl w0 fl-eq
  stuck-cmp ev env prog fs s r (ro-reg r′) c-le false m cc h ftq w0 _ fl-eq =
    cmp-stuck ev env prog fs s c-le r r′ false m (bge (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r′) (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (once m)) (compile-trace (Data.List.drop (suc (fpc fs)) prog)) cc h (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-le r (ro-reg r′)) false m)) ftq)) (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp c-le r (ro-reg r′)) false m)) ftq)) refl w0 fl-eq
  -- (D918) a literal: 0 against the zero register, its one branch halting at the missing label
  stuck-cmp ev env prog fs s r (ro-lit 0) o z m cc h ftq w0 cw fl-eq =
    let ci = cmpBr-one o z (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) rzero (once m)
        fb = trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit 0)) z m)) ftq)
        fi = trans fb (cong (λ l → R.fetch (l Data.List.++ compile-trace (Data.List.drop (suc (fpc fs)) prog)) 0) (proj₁ (proj₂ ci)))
    in steps-to ev env (compile-trace prog) s (proj₁ ci) (record s { halted = true }) (running cc h) fi (proj₂ (proj₂ ci))
         (trans (sym (fetch-exec {compile-trace prog} {s} fi))
           (trans (br-step (compile-trace prog) s o z (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) rzero (once m) _ true fb (FlatSimulation.w-lit s o r 0 z true w0))
                  (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (land s) (find-label-none-corr prog m fl-eq)))))
         (stops ev env (compile-trace prog) (record s { halted = true }) refl)
  -- …another: `li t3`, then the branch halts at the missing label
  stuck-cmp ev env prog fs s r (ro-lit (suc k)) o z m cc h ftq w0 cw fl-eq =
    let post = record s { regs = R.writeReg (R.State.regs s) Once.Target.RiscV64.PhysReg.t3 (R.W.fromℤ (Data.Integer.Base.+ suc k)) ; pc = R.State.pc s + 1 }
        ci = cmpBr-one o z (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) Once.Target.RiscV64.PhysReg.t3 (once m)
        fb = trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) (pc-off cc))
                   (EE.FlatComposition.fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m)) ftq)
        fi = trans fb (cong (λ l → R.fetch (l Data.List.++ compile-trace (Data.List.drop (suc (fpc fs)) prog)) 0) (proj₁ (proj₂ ci)))
    in steps-to ev env (compile-trace prog) s (li Once.Target.RiscV64.PhysReg.t3 (Data.Integer.Base.+ suc k)) post (running cc h)
         (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-cmp o r (ro-lit (suc k))) z m)) ftq))
         refl refl
         (steps-to ev env (compile-trace prog) post (proj₁ ci) (record post { halted = true }) (running cc h) fi (proj₂ (proj₂ ci))
            (trans (sym (fetch-exec {compile-trace prog} {post} fi))
              (trans (FlatSimulation.cmp-lit-step prog fs s o r k z m true cc ftq w0)
                     (trans (jump-to-exec {compile-trace prog} {post} {once m}) (cong (land post) (find-label-none-corr prog m fl-eq)))))
            (stops ev env (compile-trace prog) (record post { halted = true }) refl))
  -- (D647) riscv64 reads no operand from memory: the run's fit check
  stuck-cmp ev env prog fs s r (ro-at r′ k) o z m cc h ftq w0 cw fl-eq =
    ⊥-elim (FlatSimulation.ff (subst (λ b → FlatMachine.opnds-fit {FS} b (FrameSemantics.fs-immop FS) (ro-at r′ k Data.List.∷ Data.List.[]) ≡ true) memop-eq (proj₂ (proj₂ cw))))

-- (plan 0.159 C13) the cell-word test's answer has its word
private
  mem-of : ∀ z (mo : Data.Maybe.Base.Maybe ℕ) → FlatMachine.polar {FS} z (Data.Maybe.Base.map (λ w → w Data.Nat.≡ᵇ 0) mo) ≡ just true
         → Σ ℕ (λ v → (mo ≡ just v) × (FlatMachine.polar {FS} z (just (v Data.Nat.≡ᵇ 0)) ≡ just true))
  mem-of z (just v) e = v , refl , e
  mem-of Data.Bool.true  nothing ()
  mem-of Data.Bool.false nothing ()

stuck-c-branch-reg : ∀ {hv : HeapView} ev env prog fs s c z m → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg c z m))
  → FlatMachine.polar {FS} z (condM s c) ≡ just true
  → CondW s c
  → find-label prog m ≡ nothing
  → StuckAt ev env (compile-trace prog) s
stuck-c-branch-reg ev env prog fs s (cd-tag r) true m cc h ftq w0 _ fl-eq =
  steps-to ev env (compile-trace prog) s (beq (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) rzero (once m)) (record s { halted = true }) (running cc h)
    (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) true m)) ftq)) refl
    (trans (cong (λ b → Data.Bool.if b then R.jump-to (compile-trace prog) s (once m) else just (record s { pc = R.State.pc s + 1 })) (just-injective (rv-zf s r true w0)))
           (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (land s) (find-label-none-corr prog m fl-eq))))
    (stops ev env (compile-trace prog) (record s { halted = true }) refl)
stuck-c-branch-reg ev env prog fs s (cd-tag r) false m cc h ftq w0 _ fl-eq =
  steps-to ev env (compile-trace prog) s (bne (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) rzero (once m)) (record s { halted = true }) (running cc h)
    (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-tag r) false m)) ftq)) refl
    (trans (cong (λ b → Data.Bool.if b then just (record s { pc = R.State.pc s + 1 }) else R.jump-to (compile-trace prog) s (once m)) (not-t _ (rv-zf s r false w0)))
           (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (land s) (find-label-none-corr prog m fl-eq))))
    (stops ev env (compile-trace prog) (record s { halted = true }) refl)
-- (decision B) the compare with 0: `beqz`/`bnez`, the tag test's code at the opposite polarity
stuck-c-branch-reg ev env prog fs s (cd-zf r) false m cc h ftq w0 _ fl-eq =
  steps-to ev env (compile-trace prog) s (beq (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) rzero (once m)) (record s { halted = true }) (running cc h)
    (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) false m)) ftq)) refl
    (trans (cong (λ b → Data.Bool.if b then R.jump-to (compile-trace prog) s (once m) else just (record s { pc = R.State.pc s + 1 })) (just-injective (FlatSimulation.w-zf s r false true w0)))
           (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (land s) (find-label-none-corr prog m fl-eq))))
    (stops ev env (compile-trace prog) (record s { halted = true }) refl)
stuck-c-branch-reg ev env prog fs s (cd-zf r) true m cc h ftq w0 _ fl-eq =
  steps-to ev env (compile-trace prog) s (bne (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) rzero (once m)) (record s { halted = true }) (running cc h)
    (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (cd-zf r) true m)) ftq)) refl
    (trans (cong (λ b → Data.Bool.if b then just (record s { pc = R.State.pc s + 1 }) else R.jump-to (compile-trace prog) s (once m)) (not-t _ (FlatSimulation.w-zf s r true true w0)))
           (trans (jump-to-exec {compile-trace prog} {s} {once m}) (cong (land s) (find-label-none-corr prog m fl-eq))))
    (stops ev env (compile-trace prog) (record s { halted = true }) refl)
stuck-c-branch-reg ev env prog fs s (cd-cmp o r x) z m cc h ftq w0 cw fl-eq = stuck-cmp ev env prog fs s r x o z m cc h ftq w0 cw fl-eq
-- (plan 0.159 C13) the branch on a cell's word taken to a missing label: `ld t3`, then the jump halts
stuck-c-branch-reg ev env prog fs s (Once.CCC.Machine.SMCore.cd-mem r k) Data.Bool.true m cc h ftq w0 _ fl-eq =
  let mt   = mem-of Data.Bool.true _ w0
      v    = proj₁ mt
      post = record s { regs = R.writeReg (R.State.regs s) Once.Target.RiscV64.PhysReg.t3 v ; pc = R.State.pc s + 1 } in
  steps-to ev env (compile-trace prog) s (ld Once.Target.RiscV64.PhysReg.t3 (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.slot-to-disp k)) post (running cc h)
    (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (Once.CCC.Machine.SMCore.cd-mem r k) Data.Bool.true m)) ftq)) refl
    (execInstr-ld (compile-trace prog) s Once.Target.RiscV64.PhysReg.t3 (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.slot-to-disp k) v
       (trans (cong (λ q → R.readMem (R.State.memory s) (R.readReg (R.State.regs s) q + Once.CCC.Target.RiscV64.AbstractToRiscV.slot-to-disp k)) (FCr.reg-for-areg FS word-eq r)) (proj₁ (proj₂ mt))))
    (steps-to ev env (compile-trace prog) post (beq Once.Target.RiscV64.PhysReg.t3 rzero (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (EE.FlatComposition.fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (Once.CCC.Machine.SMCore.cd-mem r k) Data.Bool.true m)) ftq)) refl
      (trans (cong (λ b → Data.Bool.if b then R.jump-to (compile-trace prog) post (once m) else just (record post { pc = R.State.pc post + 1 })) (just-injective (proj₂ (proj₂ mt))))
             (trans (jump-to-exec {compile-trace prog} {post} {once m}) (cong (land post) (find-label-none-corr prog m fl-eq))))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))
stuck-c-branch-reg ev env prog fs s (Once.CCC.Machine.SMCore.cd-mem r k) Data.Bool.false m cc h ftq w0 _ fl-eq =
  let mt   = mem-of Data.Bool.false _ w0
      v    = proj₁ mt
      post = record s { regs = R.writeReg (R.State.regs s) Once.Target.RiscV64.PhysReg.t3 v ; pc = R.State.pc s + 1 } in
  steps-to ev env (compile-trace prog) s (ld Once.Target.RiscV64.PhysReg.t3 (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.slot-to-disp k)) post (running cc h)
    (trans (cong (R.fetch (compile-trace prog)) (pc-off cc)) (EE.FlatComposition.fetch-block-head prog (fpc fs) (instr-ctrl (c-branch-reg (Once.CCC.Machine.SMCore.cd-mem r k) Data.Bool.false m)) ftq)) refl
    (execInstr-ld (compile-trace prog) s Once.Target.RiscV64.PhysReg.t3 (Once.CCC.Target.RiscV64.AbstractToRiscV.reg-for r) (Once.CCC.Target.RiscV64.AbstractToRiscV.slot-to-disp k) v
       (trans (cong (λ q → R.readMem (R.State.memory s) (R.readReg (R.State.regs s) q + Once.CCC.Target.RiscV64.AbstractToRiscV.slot-to-disp k)) (FCr.reg-for-areg FS word-eq r)) (proj₁ (proj₂ mt))))
    (steps-to ev env (compile-trace prog) post (bne Once.Target.RiscV64.PhysReg.t3 rzero (once m)) (record post { halted = true }) (running cc h)
      (trans (cong (λ p → R.fetch (compile-trace prog) (p + 1)) (pc-off cc)) (EE.FlatComposition.fetch-block-2nd prog (fpc fs) (instr-ctrl (c-branch-reg (Once.CCC.Machine.SMCore.cd-mem r k) Data.Bool.false m)) ftq)) refl
      (trans (cong (λ b → Data.Bool.if b then just (record post { pc = R.State.pc post + 1 }) else R.jump-to (compile-trace prog) post (once m)) (not-t _ (proj₂ (proj₂ mt))))
             (trans (jump-to-exec {compile-trace prog} {post} {once m}) (cong (land post) (find-label-none-corr prog m fl-eq))))
      (stops ev env (compile-trace prog) (record post { halted = true }) refl))

riscv64-stuck-steps : StuckSteps
riscv64-stuck-steps = record
  { st-c-jmp                = stuck-c-jmp
  ; st-c-branch-tag-zero     = stuck-c-branch-tag-zero
  ; st-c-branch-reg          = λ ev env prog fs s r z m cc h ft w cw _ nf → stuck-c-branch-reg ev env prog fs s r z m cc h ft w cw nf
  }

------------------------------------------------------------------------
-- THE BLOCK-STEP SUPPLY — all 35, and the gate that catches slack.
--
-- A field typechecks in isolation however weakly it is stated; only building
-- the record VALUE forces every one of them to line up with what the engine
-- passes. This is that gate for riscv64.
------------------------------------------------------------------------
riscv64-block-steps : BlockSteps NoFlags
riscv64-block-steps = record
  { bs-load-reg             = block-step-load-reg
  ; bs-r-sigop              = RSigopStep.block-step-r-sigop
  ; bs-r-sigop-zf           = rsigop-zf-none
  ; bs-store-zf             = store-zf-none
  ; bs-c-label              = block-step-c-label
  ; bs-free-heap            = block-step-free-heap
  ; bs-free-chain           = block-step-free-chain
  -- the ONE shape that differs: riscv64 computes a slot address with `addi`,
  -- so it converts the field's `RunAt` into its own range fact (see above)
  ; bs-lea-slot             = riscv64-lea-slot
  ; bs-save-closure-reg     = block-step-save-closure-reg
  ; bs-load-tag             = block-step-load-tag
  ; bs-load-slot                = block-step-load-slot
  ; bs-store-slot               = block-step-store-slot
  ; bs-load-at                  = block-step-load-at
  ; bs-store-at                 = block-step-store-at
  ; bs-load-rec                 = block-step-load-rec
  ; bs-load-rec-dead            = block-step-load-rec-dead
  ; bs-store-rec                = block-step-store-rec
  ; bs-addr-at                  = riscv64-addr-at
  ; bs-c-jmp                    = block-step-c-jmp
  ; bs-load-at-stack            = block-step-load-at-stack
  ; bs-store-at-stack           = block-step-store-at-stack
  ; bs-c-branch-tag-zero        = block-step-c-branch-tag-zero
  ; bs-c-branch-tag-nz          = block-step-c-branch-tag-nz
  ; bs-c-branch-reg             = λ prog fs s r z m t cc h ft a w cw _ lbl → block-step-c-branch-reg memop-eq prog fs s r z m t cc h ft a w cw lbl
  ; bs-out-nz                   = block-step-out-nz
  ; bs-out-z                    = block-step-out-z
  ; bs-r-dead                   = block-step-r-dead
  ; bs-r-bit                    = block-step-r-bit
  ; bs-load-reg-zf              = move-zf-none
  ; bs-link                     = block-step-link
  ; bs-next                     = block-step-next
  ; bs-call-top                 = block-step-call-top
  -- (plan 0.159 C3) riscv64's push and pop are `addi`s: the keep owes the stack pointer's range, the pop the frame
  -- base it returns to (a frame base, a word: `frame-range`)
  ; bs-keep                     = λ prog fs s r cc h ft rr er lo' lo'≤lo front-lo' lo'≤sp fits nl →
                                    block-step-keep prog fs s r cc h ft rr er lo' lo'≤lo front-lo' lo'≤sp fits nl (InS.sp-range (dataCorr cc))
  ; bs-pop                      = λ prog fs s r v cc h ft rr ok st rs →
                                    block-step-pop prog fs s r v cc h ft rr ok st rs (subst (_< RS.W.modulus) (sym rs) (frame-range _))
  ; bs-c-thunk                  = block-step-c-thunk
  ; bs-c-ret                    = block-step-c-ret
  ; bs-load-const               = block-step-load-const
  ; bs-load-const-float         = block-step-load-const-float
  ; bs-load-code-addr           = block-step-load-code-addr
  ; bs-call                     = block-step-call
  ; bs-call-fn                  = block-step-call-fn
  ; bs-alloc-heap               = block-step-alloc-heap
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
  module DeclR = Once.Adequacy.ArchCorrectness.FlatCore.ExternalDeclared FS machine lp64-riscv64 (arch-numerics riscv64) num-eq
    (ImplCallees.signature callees) I.well-formed I.meaning I.distinct I.words I.at-meaning (ImplCallees.callees callees) I.conforms
    _ I.within (Once.Target.ABI.Window.reserved-at riscv64 (Once.Adequacy.CPU.Implements.Implements.needs implements) (FrameSemantics.fs-rooms FS) rooms-eq)
    using (Declared; declared; declared-meant)
  module Event = Once.Adequacy.ArchCorrectness.FlatCore.ExternalEvent FS machine lp64-riscv64 (arch-numerics riscv64) num-eq
    (ImplCallees.signature callees) I.well-formed I.meaning I.distinct I.words I.at-meaning (ImplCallees.callees callees) I.conforms
    _ I.within (Once.Target.ABI.Window.reserved-at riscv64 (Once.Adequacy.CPU.Implements.Implements.needs implements) (FrameSemantics.fs-rooms FS) rooms-eq)
    using (declared-event)

private
  op-declared : ∀ env prog fs {A B} (si : SigOpInfo A B) → riscv64-arith-table prog env → External (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si) → DeclR.Declared si
  op-declared env prog fs si (_ , _ , _ , ext-ops) ext ftq =
    DeclR.declared si (subst (λ i → DeclaredIn (Once.IR.Semantics.Trace.Interp.sig i) si) I.at-meaning (proj₂ (ext-ops si (fpc fs) ext ftq)))

external-sigop-declared : ∀ env prog fs s {A b} (si : SigOpInfo A (S.⌜_⌝ {0} b))
                        → riscv64-arith-table prog env
                        → External (sem si)
                        → fetch prog (fpc fs) ≡ just (instr-sigop si)
                        → ∀ x → Once.CCC.Machine.SMCore.AbstractExec.decode-at {FS} (SigOpInfo.baseA si) (Once.CCC.Machine.SMCore.readReg (LocState.regs (FlatMachine.FlatState.floc {FS} fs)) Once.CCC.Machine.SMCore.Input1) (FlatMachine.FlatState.floc {FS} fs) ≡ just x
                        → Meant (FlatMachine.FlatState.floc {FS} fs) (ext-pre-riscv64 si s) b si
                            (callee-at callees (Data.List.map (toEvent binary64) (LocState.ev-log (FlatMachine.FlatState.floc {FS} fs))) (once-symbol-path (SigOpInfo.name si))) x
external-sigop-declared env prog fs s si tab ext ftq = DeclR.declared-meant si (op-declared env prog fs si tab ext ftq)

-- plan 0.111 S4 (D770): the contract the engine asks for. (a) `env sym ≡
-- nothing` is the file's table at this SigOp (an external SigOp names no
-- arith block, `riscv64-arith-table`'s last conjunct, D262/D464); (b) and (c)
-- are `FlatCore.ExternalEvent`'s and `RiscV64.ExternalCall`'s.
external-sigop-contract : ∀ {hv : HeapView} (ev : EE.RT.EvExtractor) (env : EE.RT.ArithEnv)
                            prog fs s {A B} (si : SigOpInfo A B)
                        → RLr.RunLow o FS slot-size word-eq prog fs
                        → ev ≡ ev-riscv64 callees
                        → riscv64-arith-table prog env
                        → External (sem si)
                        → CompiledCorr hv prog fs s
                        → fetch prog (fpc fs) ≡ just (instr-sigop si)
                        → CFr.FlatCorrespondence.HeapView.hfront hv + CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
                        → LocState.halted (FlatMachine.FlatState.floc {FS} fs) ≡ false
                        → (env (once-symbol-path (SigOpInfo.name si)) ≡ nothing)
                          × (ev (once-symbol-path (SigOpInfo.name si)) (ext-pre-riscv64 si s)
                              ≡ event-of (instr-sigop si) fs)
                          × Data.Maybe.Relation.Unary.All.All (CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs))
                              (RTr.ret-call-by callees
                                 (LocState.ev-log (FlatMachine.FlatState.floc {FS} fs)) (once-symbol-path (SigOpInfo.name si)) (ext-pre-riscv64 si s))
external-sigop-contract {hv} ev env prog fs s si rl e tab@(_ , _ , _ , miss) ext cc ftq rm run =
  proj₁ (miss si (fpc fs) ext ftq)
  , trans (cong (λ f → f (once-symbol-path (SigOpInfo.name si)) (ext-pre-riscv64 si s)) e) (event si (Codomain.typed (SigOpInfo.conB si)) ext ftq rm)
  , after-call si (Codomain.typed (SigOpInfo.conB si)) ext ftq rm
  where
    event : ∀ {A B} (si : SigOpInfo A B) → Σ S.BTy (λ b → S.⌜_⌝ {0} b ≡ B) → External (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si)
          → CFr.FlatCorrespondence.HeapView.hfront hv + CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
          → ev-riscv64 callees (once-symbol-path (SigOpInfo.name si)) (ext-pre-riscv64 si s) ≡ event-of (instr-sigop si) fs
    event si (b , refl) ext ftq rm =
      let (g , (x , d) , held) = XC.external-held si rl run ftq ext cc rm (external-sigop-declared env prog fs s si tab ext ftq)
      in Event.declared-event held si (op-declared env prog fs si tab ext ftq) g d
    after-call : ∀ {A B} (si : SigOpInfo A B) → Σ S.BTy (λ b → S.⌜_⌝ {0} b ≡ B) → External (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si)
       → CFr.FlatCorrespondence.HeapView.hfront hv + CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
       → Data.Maybe.Relation.Unary.All.All (CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs))
           (RTr.ret-call-by callees (LocState.ev-log (FlatMachine.FlatState.floc {FS} fs)) (once-symbol-path (SigOpInfo.name si)) (ext-pre-riscv64 si s))
    after-call si (b , refl) ext ftq rm = XC.external-call si rl run ftq ext cc rm (external-sigop-declared env prog fs s si tab ext ftq)

------------------------------------------------------------------------
-- Plan 0.129 B5: THE LOOKUP HALF IS A THEOREM. A compiler-owned SigOp of the
-- image names a block of the program (`BlockTable.image-owned`), the file's
-- table keeps that block's symbol (`table-has`), and `block-env` finds it.
------------------------------------------------------------------------
arith-sigop-lookup : ∀ (env : EE.RT.ArithEnv) prog fs {A B} (si : SigOpInfo A B)
                   → riscv64-arith-table prog env → Internal (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si)
                   → Σ (List XInstr × ℕ) (λ pl → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl)
arith-sigop-lookup .(block-env (file-table AE.block-payload bs)) prog fs si (bs , nm , refl , _) int ftq =
  let (b , m , e , _) = FlatMachine.fetch-All {FS} {P = BT.SigNamed bs} {k = fpc fs} nm ftq si refl int
  in subst (λ n → Σ (List XInstr × ℕ) (λ pl → block-env (file-table AE.block-payload bs) (once-symbol-path n) ≡ just pl)) (sym e)
           (block-env-hit (file-table AE.block-payload bs) _ (BT.table-has Emit.block-symbol AE.block-payload bs m))

-- plan 0.123 α′ (f1): …and what it finds is the SigOp's OWN block — the
-- table entry under its symbol is a program block with that symbol, and one
-- symbol is one block (`BlockTable.which-block`, D395).
arith-sigop-block : ∀ (env : EE.RT.ArithEnv) prog fs {A B} (si : SigOpInfo A B)
                  → riscv64-arith-table prog env → Internal (sem si) → fetch prog (fpc fs) ≡ just (instr-sigop si)
                  → ∀ (pl : List XInstr × ℕ) → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl
                  → Σ ArithBlock (λ b → BlockOf si b × pl ≡ AE.block-payload b)
arith-sigop-block .(block-env (file-table AE.block-payload bs)) prog fs si (bs , nm , refl , _) int ftq pl hit =
  let (b , _ , bo , e) = BT.which-block AE.block-payload bs si
                           (FlatMachine.fetch-All {FS} {P = BT.SigNamed bs} {k = fpc fs} nm ftq si refl int)
                           (block-env-sound (file-table AE.block-payload bs) _ hit)
  in b , bo , e

------------------------------------------------------------------------
-- Plan 0.123 α′ (f2): THE FRAME HALF of the block's run is a theorem
-- (`RiscV64.ArithFrame`): the subroutine keeps every role register but the
-- result's, and writes only what its call pushes and its spills — each slot
-- below what its tree asks for (`SpillBound`), which the room check charged
-- (D393).
------------------------------------------------------------------------
private
  fits-W : ∀ n → 8 * n ≤ (5 + n) * 8
  fits-W n = subst (8 * n ≤_) (sym (trans (*-distribʳ-+ 8 5 n) (cong (40 +_) (*-comm n 8)))) (m≤n+m (8 * n) 40)

  frame-run : ∀ s (n : ℕ) (blk : List XInstr) (W v : ℕ)
            → SpillsWF n blk → 8 * n ≤ W → W ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
            → FSimr.rreg' o FS word-eq fmt-eq (dispatch-arith val-riscv64 blk n s) a0 ≡ v
            → ArithRun s (dispatch-arith val-riscv64 blk n s) W v
  frame-run s n blk W v ok fits rm out = record
    { ar-out  = out
    ; ar-role = λ { role-sp _ _ → Sub.sub-sp ; role-clos _ _ → Sub.sub-s1 ; role-heap _ _ → Sub.sub-s2
                  ; role-in1 _ _ → Sub.sub-t0 ; role-out ne _ → ⊥-elim (ne refl)
                  ; (role-gp i) _ nc → Once.Target.GpOrder.kept-at Once.Target.RiscV64.PhysReg.gp-order Sub.sub-kept i (outside-block sclob-eq i nc) }
    ; ar-mem  = Sub.sub-mem
    ; ar-halt = Sub.sub-halt }
    where module Sub = AF.Sub val-riscv64 n blk s W ok fits rm

-- Plan 0.129 B5 / plan 0.123 α′ (f3): THE VALUE half of the block's run — a
-- theorem (`RiscV64.ArithBlockValue`, x86-64's twin): the decoded argument is
-- the block's input at its entry state (D391, D398), its `Int` leaves words
-- (D397), so the dispatch's `a0` is the block's meaning, the SigOp's output.
arith-block-value  : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B)
                   → RLr.RunLow o FS slot-size word-eq prog fs
                   → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                   → CFr.FlatCorrespondence.HeapView.hfront hv + CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
                   → LocState.halted (floc fs) ≡ false
                   → ∀ (b : ArithBlock) → BlockOf si b
                   → FSimr.rreg' o FS word-eq fmt-eq (uncurry (dispatch-arith val-riscv64) (AE.block-payload b) s) a0
                     ≡ CFr.FlatCorrespondence.enc-sv hv (AbstractExec.exec-sigop-output {FS} si (floc fs))
arith-block-value {hv} prog fs s si r int cc ftq rm h .(mk-block _ NInt e) (is-block {n = NInt} e refl refl eq) =
  ABV.value-int prog fs s si e eq r int cc ftq h
    (≤-trans (+-monoʳ-≤ (CFr.FlatCorrespondence.HeapView.hfront hv)
               (subst (8 * required-scratch (normalize e) ≤_) (sym (cong (λ x → words-of (FrameSemantics.fs-rooms FS) (owner-need (Once.SigOp.Info.SigOpInfo.name si) (Once.SigOp.Info.sigop-owner x)) * 8) eq))
                      (fits-W (required-scratch (normalize e)))))
             rm)
arith-block-value {hv} prog fs s si r int cc ftq rm h .(mk-block _ NFloat e) (is-block {n = NFloat} e refl refl eq) =
  ABV.value-flt prog fs s si e eq r int cc ftq h
    (≤-trans (+-monoʳ-≤ (CFr.FlatCorrespondence.HeapView.hfront hv)
               (subst (8 * required-scratch e ≤_) (sym (cong (λ x → words-of (FrameSemantics.fs-rooms FS) (owner-need (Once.SigOp.Info.SigOpInfo.name si) (Once.SigOp.Info.sigop-owner x)) * 8) eq))
                      (fits-W (required-scratch e))))
             rm)

arith-dispatch-run : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B)
                   → RLr.RunLow o FS slot-size word-eq prog fs
                   → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                   → CFr.FlatCorrespondence.HeapView.hfront hv + CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
                   → LocState.halted (floc fs) ≡ false
                   -- plan 0.123 α′ (f1): the block run is the SigOp's own (`arith-sigop-block`)
                   → ∀ (b : ArithBlock) → BlockOf si b
                   → ArithRun s (uncurry (dispatch-arith val-riscv64) (AE.block-payload b) s)
                              (CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si))
                              (CFr.FlatCorrespondence.enc-sv hv (AbstractExec.exec-sigop-output {FS} si (floc fs)))
arith-dispatch-run {hv} prog fs s si r int cc ftq rm h .(mk-block _ NInt e) bo@(is-block {n = NInt} e eA eB eq) =
  frame-run s (required-scratch (normalize e)) (emit-program (compile-abs (normalize e))) _ _
    (block-spills (normalize e))
    (subst (8 * required-scratch (normalize e) ≤_) (sym (cong (λ x → words-of (FrameSemantics.fs-rooms FS) (owner-need (Once.SigOp.Info.SigOpInfo.name si) (Once.SigOp.Info.sigop-owner x)) * 8) eq)) (fits-W (required-scratch (normalize e))))
    (m+n≤o⇒n≤o (CFr.FlatCorrespondence.HeapView.hfront hv) rm)
    (arith-block-value {hv} prog fs s si r int cc ftq rm h _ bo)
arith-dispatch-run {hv} prog fs s si r int cc ftq rm h .(mk-block _ NFloat e) bo@(is-block {n = NFloat} e eA eB eq) =
  frame-run s (required-scratch e) (emit-program (compile-abs e)) _ _
    (block-spills e)
    (subst (8 * required-scratch e ≤_) (sym (cong (λ x → words-of (FrameSemantics.fs-rooms FS) (owner-need (Once.SigOp.Info.SigOpInfo.name si) (Once.SigOp.Info.sigop-owner x)) * 8) eq)) (fits-W (required-scratch e)))
    (m+n≤o⇒n≤o (CFr.FlatCorrespondence.HeapView.hfront hv) rm)
    (arith-block-value {hv} prog fs s si r int cc ftq rm h _ bo)

------------------------------------------------------------------------
-- Plan 0.123 α′ (e): THE RUN HALF, from the frame lemma — the link, the halt
-- flag and the decode come from the run, the pc from the block offsets.
------------------------------------------------------------------------
private
  arith-block-run : ∀ {hv : HeapView} prog fs s {A B} (si : SigOpInfo A B)
                  → RLr.RunLow o FS slot-size word-eq prog fs
                  → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                  → CFr.FlatCorrespondence.HeapView.hfront hv + CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
                  → LocState.halted (floc fs) ≡ false
                  → ∀ (b : ArithBlock) → BlockOf si b → ∀ {pl : List XInstr × ℕ} → pl ≡ AE.block-payload b
                  → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) (uncurry (dispatch-arith val-riscv64) pl s)
  arith-block-run {hv} prog fs s si r int cc ftq rm h b bo refl =
    sigop-arith-step prog fs s (uncurry (dispatch-arith val-riscv64) (AE.block-payload b) s) si r int (block-not-in-memory bo) cc ftq h rm
      (arith-dispatch-run {hv} prog fs s si r int cc ftq rm h b bo) refl
      (trans (cong suc (pc-off cc))
             (sym (trans (blk-off-suc prog (fpc fs) (instr-sigop si) ftq)
                         -- plan 0.111 S2.1: an internal SigOp's block is its one call
                         (trans (cong (blk-off prog (fpc fs) +_)
                                      (cong length (sigop-code-int int (block-answer (SigOpInfo.conB si)) (once-symbol-path (SigOpInfo.name si)))))
                                (+-comm (blk-off prog (fpc fs)) 1)))))

arith-sigop-run : ∀ {hv : HeapView} (env : EE.RT.ArithEnv) prog fs s {A B} (si : SigOpInfo A B)
                → RLr.RunLow o FS slot-size word-eq prog fs
                → riscv64-arith-table prog env
                → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                → CFr.FlatCorrespondence.HeapView.hfront hv + CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
                → LocState.halted (floc fs) ≡ false
                → ∀ (pl : List XInstr × ℕ) → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl
                → CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) (uncurry (dispatch-arith val-riscv64) pl s)
arith-sigop-run {hv} env prog fs s si r t int cc ftq rm h pl hit =
  let (b , bo , e) = arith-sigop-block env prog fs si t int ftq pl hit
  in arith-block-run {hv} prog fs s si r int cc ftq rm h b bo e

arith-sigop-contract : ∀ {hv : HeapView} (env : EE.RT.ArithEnv) prog fs s {A B} (si : SigOpInfo A B)
                     → RLr.RunLow o FS slot-size word-eq prog fs
                     → riscv64-arith-table prog env
                     → Internal (sem si) → CompiledCorr hv prog fs s → fetch prog (fpc fs) ≡ just (instr-sigop si)
                     → CFr.FlatCorrespondence.HeapView.hfront hv + CFr.FlatCorrespondence.slots (sigop-need (FrameSemantics.fs-rooms FS) si) ≤ FSimr.rreg' o FS word-eq fmt-eq s sp
                     → LocState.halted (floc fs) ≡ false
                     → Σ (List XInstr × ℕ) (λ pl → env (once-symbol-path (SigOpInfo.name si)) ≡ just pl
                         × CompiledCorr hv prog (flat-exec-instr (instr-sigop si) prog fs) (uncurry (dispatch-arith val-riscv64) pl s))
arith-sigop-contract {hv} env prog fs s si r t int cc ftq rm h =
  let (pl , hit) = arith-sigop-lookup env prog fs si t int ftq
  in pl , hit , arith-sigop-run {hv} env prog fs s si r t int cc ftq rm h pl hit

------------------------------------------------------------------------
-- …AND THE WHOLE SUPPLY, which is what opens the dispatch.
------------------------------------------------------------------------
-- a check that fails reaches the call of the host's `once_exhausted`; the engine reads the call from the state
-- (`EventEngine.Exhausts`: x86-64's conditional jump is one too), riscv64's is always the call itself
to-exh : ∀ {ℓ} {A : Set ℓ} prog {s : RS.State}
  → A Data.Sum.⊎ Σ ℕ (λ c → Σ RS.State (λ s' → (RS.exec c (compile-trace prog) s ≡ just s') × RS.State.halted s' ≡ false
                       × RS.fetch (compile-trace prog) (RS.State.pc s') ≡ just (call-sym Once.Target.SymbolFresh.host-exhausted-symbol)))
  → A Data.Sum.⊎ Σ ℕ (λ c → Σ RS.State (λ s' → (RS.exec c (compile-trace prog) s ≡ just s') × RS.State.halted s' ≡ false
                       × EE.Exhausts (compile-trace prog) s'))
to-exh prog = Data.Sum.map₂ (λ { (c , s' , ex , hs , f) → c , s' , ex , hs , EE.exh-call {compile-trace prog} {s'} f })

riscv64-supply : EE.Supply
riscv64-supply = record
  { bss = riscv64-block-steps ; sts = riscv64-stuck-steps
  ; room-step = λ prog fs s k run cc st ls fl h ft → to-exh prog (room-step-riscv64 prog fs s k cc st ls fl h ft
      (InS.sp-range (dataCorr cc)))
  ; zroom-step = zroom-step-riscv64
  ; cpush-step = λ prog fs s r cc h ft rr er sl ln → to-exh prog (PushAlloc.cpush-step-riscv64 prog fs s r cc h ft rr er sl ln (InS.sp-range (dataCorr cc)))
  ; cpush-at-step = λ { prog fs s r k (EE.pa-null om e) cc h ft sl ln →
                          Data.Sum.inj₁ (_ , refl , refl , refl , Data.Unit.tt , PushAlloc.cpush-at-null-riscv64 prog fs s r k cc h ft om e)
                      ; prog fs s r k (EE.pa-word v om nz e) cc h ft sl ln →
                          to-exh prog (PushAlloc.cpush-at-word-riscv64 prog fs s r k v cc h ft om nz e sl ln (InS.sp-range (dataCorr cc))) }
  ; bumpt-step = λ prog fs s r n cc h _ ft gk rr w1 w2 w3 w4 w5 fr sf →
      to-exh prog (PushAlloc.bumpt-step-riscv64 prog fs s r n cc h ft gk rr w1 w2 w3 w4 w5 fr sf)
  ; fits-step = λ prog fs s cc h st ft → to-exh prog (PushAlloc.fits-step-riscv64 prog fs s cc h st ft)
  ; lroom-step = λ prog fs s n cc h _ ft → to-exh prog (lroom-step-riscv64 prog fs s n cc h ft (InS.sp-range (dataCorr cc)))
  ; start-step = λ prog fs s b rsv run cc h ft _ nf nst loq → to-exh prog (start-step-riscv64 prog fs s b rsv cc h ft
      (InS.sp-range (dataCorr cc)) nf nst loq)
  ; frame-range = frame-range ; mod-eq = cong (λ n → 2 Data.Nat.Base.^ Once.Spec.Numerics.TargetNum.int-bits n) num-eq
  ; tag-fits = tag-fits ; lit-fits = lit-fits ; float-fits = float-fits
  ; arith-sigop-contract = arith-sigop-contract
  -- (D925: the closure has a register of its own)
  ; move-keeps = λ () ; save-sets = λ ()
  ; regs-real = λ { Input1 _ → Data.Unit.tt ; Output _ → Data.Unit.tt
                ; (Gp i) e → Data.Nat.Properties.<ᵇ⇒< i (Once.Target.GpOrder.size Once.Target.RiscV64.PhysReg.gp-order) (subst Data.Bool.T (sym (trans (cong (i Data.Nat.<ᵇ_) (sym gp-eq)) e)) Data.Unit.tt) }
  ; external-sigop-contract = external-sigop-contract
  }

-- ONE application, of the nested module, restricted to what the arch
-- module consumes: a module application copies every definition it lets
-- through into this interface, and the unrestricted pair copied the whole
-- dispatch twice.
module Dispatch′ = Dispatch.Dispatch o FS slot-size word-eq Reg riscv64-roles RS.W.modulus
                       riscv64-emitter riscv64-machine riscv64-traceloop riscv64-supply
  using (events-agree; events-agree-start; AgreeAt)
