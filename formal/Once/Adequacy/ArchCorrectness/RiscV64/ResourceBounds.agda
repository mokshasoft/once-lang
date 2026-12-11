-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds
--
-- riscv64's three RESOURCE BOUNDS, as the types the apex threads (D087, and
-- plan 0.65's corrected ordering).
--
-- WHY THIS MODULE EXISTS AT ALL, and why it could not before today: all three
-- are CONDITIONED on `CompiledCorr` and `RunAt`. Unconditioned they are
-- REFUTABLE — a view with `lo ≡ hfront` kills `HeapRoom` — which is the
-- 2026-07-30 vacuity lesson and the reason `RunAt` moved to `RunContext`. So
-- riscv64 had no way to STATE its bounds until it had a correspondence, and
-- therefore no way to thread them from `Certified` down.
--
-- That ordering matters more than it looks. The plan originally built G2's
-- block-steps first and threaded the bounds afterwards (G3) — which means each
-- block-step invents the shape of its own resource premise and the thread then
-- has to match shapes already chosen. With the bounds threaded FIRST, the apex
-- constrains them and the block-steps receive their premises instead.
--
-- Same three, same shapes, same reasons as x86-64's — including the ADDITIVE
-- form of `StackRoom`/`CallRoom`, which is not stylistic: the block-step needs
-- both `slots b ≤ sp` (the reservation does not underflow) and
-- `hfront ≤ sp ∸ slots b` (it stays above the heap), and truncated subtraction
-- makes the second not imply the first.
------------------------------------------------------------------------

open import Once.Spec.Name using (CanonicalName)

open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

-- Plan 0.105: the machine runs against an interpretation, so these facts about
-- its states are stated at one.
module Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds (o : CanonicalName) (ι : Interp) where

open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

import Once.Adequacy.ArchCorrectness.RiscV64.FlatCorrespondence as FCr
import Once.Adequacy.ArchCorrectness.RiscV64.FlatSimulation as FSimr
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RLr
import Once.CCC.Target.RiscV64.Semantics as R
import Once.Word as W64L
module WL = W64L.WidthLaws 64
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; instr-load; s-addr-slot; s-tag; s-const; AbstractReg; instr-reg-op; out-nz; module LocState)
open import Data.Bool.Base using (false)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Nat.Properties using (≤-<-trans)
open import Once.CCC.Target.RiscV64.Layout using (module StackSlots)
open import Once.Memory.RuntimeContract using (module RuntimeContract)
open import Once.CCC.Target.RiscV64.RuntimeParams using (rv64-runtime)
open import Once.CCC.Target.RiscV64.Syntax using (slots; slot-size)
open import Once.Target.RiscV64.PhysReg using (sp; a0)
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (slot-to-disp)
open import Data.Nat.Base using (_<_; _≤_)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Target.RiscV64.FrameInstantiation using () renaming (rv64-frame-semantics to rv64-frame-semantics-at)

rv64-frame-semantics : FrameSemantics
rv64-frame-semantics = rv64-frame-semantics-at ι
open import Once.Type using (fits-int; fits-float)
open import Once.Spec.Float.Dyadic using (binary64)
open import Once.Spec.Float.Decimal using (Decimal)
open import Once.Float.Word using (round)
open import Once.Float.EncodingLaws using (round-fits)
open import Data.Integer.Base using (ℤ)
-- …and riscv64's ENGINE INTERFACES (plan 0.65 G2). Imported here for the same
-- reason this module's own siblings are: nothing else reaches them, and an
-- unimported module is invisible to the four clusters. The instantiation pins
-- the frame semantics exactly as the bounds above do.
-- (imported, not applied: the import alone is what makes it typechecked, and
-- it now takes a resource parameter the apex will thread — `SlotAddrNoWrap`
-- below.)

------------------------------------------------------------------------
-- (HEAP EXHAUSTION, STACK EXHAUSTION and CALL DEPTH — `HeapRoom`, `StackRoom`,
-- `CallRoom` — stood here as resource parameters. Plan 0.123 A.4 step 5 retired
-- them: the emitted room checks make running out observable, and the budget
-- they re-arm (`FlatCore.Budget`) gives every spending instruction its room.)

------------------------------------------------------------------------
-- THE SLOT ADDRESS DOES NOT WRAP (plan 0.65 G2, D087 class).
--
-- riscv64's fourth bound, and the one x86-64 has no counterpart for: it has no
-- `lea`, so a slot address is computed with `addi`, a real add, and `add`
-- computes `W.⊕` unconditionally (D054 — wraparound is DEFINED semantics, so
-- no no-overflow precondition may sit on the instruction). The range
-- obligation lands here instead.
--
-- CONDITIONED ON `RunAt`, like its three siblings — and it took a REFUTATION
-- to get there (2026-08-16). Written first without the run context, because
-- the engine's `bs-lea-slot` field handed an arch only the correspondence, the
-- non-halt and the fetch, the 2026-07-30 probe killed it outright:
--
--     the empty view (`HDom ≡ ⊥`, `hfront ≡ lo ≡ 0`), a current frame based at
--     address 0, every register zero, and `prog ≡ lea-slot modulus ∷ []`
--     satisfies `CompiledCorr` and the fetch — while the conclusion reads
--     `modulus * 8 < modulus`.
--
-- NOTHING IN A CORRESPONDENCE BOUNDS A SLOT INDEX. Bounding it is `RunAt`'s
-- job (`Emitted` ⇒ the shape check ⇒ `slot < frame-slots ≤ ir-stack-budget`),
-- which is precisely why the other three carry it. So the engine's field now
-- hands the `RunAt` down, and this bound has the family's shape.
------------------------------------------------------------------------
SlotAddrNoWrap : Set₁
SlotAddrNoWrap =
  ∀ {hv : FCr.FlatCorrespondence.HeapView rv64-frame-semantics refl}
    (prog : AbstractTrace) (fs : FlatMachine.FlatState {rv64-frame-semantics})
    (s : R.State) (slot : ℕ) (r : AbstractReg)
  → RLr.RunLow o rv64-frame-semantics slot-size refl prog fs
  → FSimr.CompiledCorrespondence.CompiledCorr o rv64-frame-semantics refl refl hv prog fs s
  → FlatMachine.fetch {rv64-frame-semantics} prog
      (FlatMachine.FlatState.fpc {rv64-frame-semantics} fs) ≡ just (instr-load (s-addr-slot slot) r)
  → R.readReg (R.State.regs s) sp + slot-to-disp slot < R.W.modulus

------------------------------------------------------------------------
-- THE MACHINE IS FINITE (plan 0.70 phase C; D765, plan 0.159).
--
-- (1) A FRAME BASE IS A WORD — a THEOREM. `RegRange` used to bound EVERY
-- register of EVERY model state the correspondence relates, and that is
-- REFUTABLE (`RegRangeRefuted`: a free register set to `modulus` keeps every
-- premise), so `Certified` was vacuous through it. What the engine read off it
-- was the stack pointer, the heap frontier and (with `AddrNoWrap.ret-no-wrap`,
-- which stood below) a return's caller base; all three are frame bases by the
-- correspondence (`FlatCore.CompiledCorrespondence.InSpace`), and a frame base
-- is a stack address by its type (`StackAddr.in-stack`), below the platform's
-- stack top, inside the address space (`RuntimeContract.in-space`, a clause of
-- the accepted platform contract). So this, and no premise:
in-stack : ∀ (f : FrameSemantics.Frame rv64-frame-semantics)
         → FrameSemantics.frame-base rv64-frame-semantics f ≤ RuntimeContract.stack-upper rv64-runtime
in-stack (sa , _) = proj₂ (StackSlots.StackAddr.in-stack sa)

frame-range : ∀ (f : FrameSemantics.Frame rv64-frame-semantics)
            → FrameSemantics.frame-base rv64-frame-semantics f < R.W.modulus
frame-range f = ≤-<-trans (in-stack f) (RuntimeContract.stack-in-space rv64-runtime)

-- (2) THE ONE VALUE PREMISE (D765): the Int word `out-nz` tests is a word.
-- `out-nz` is `sltu a0, zero, a0`, over the register as a machine word;
-- the flat machine tests the word itself (`sv-nz`), so they agree only on a
-- word. Site-conditioned (the fetched `out-nz`, a running reached state), so
-- a free register no longer refutes it. Its proof is the flat run's WORD
-- INVARIANT (every `Int` word a reached state holds is below `modulus`: the
-- literals by `lit-fits`, the internal SigOps' results by `Once.Word`'s
-- norming, copies by the store): its EXTERNAL step — an Interpretation's
-- answer — is plan 0.111 S3's (the external call leaves words in the
-- caller-saved registers, `Once.Spec.ABI`, D767); until then the premise stands.
RegRange : Set₁
RegRange =
  ∀ {hv : FCr.FlatCorrespondence.HeapView rv64-frame-semantics refl}
    (prog : AbstractTrace) (fs : FlatMachine.FlatState {rv64-frame-semantics})
    (s : R.State)
  → RLr.RunLow o rv64-frame-semantics slot-size refl prog fs
  → FSimr.CompiledCorrespondence.CompiledCorr o rv64-frame-semantics refl refl hv prog fs s
  → LocState.halted (FlatMachine.FlatState.floc {rv64-frame-semantics} fs) ≡ false
  → FlatMachine.fetch {rv64-frame-semantics} prog
      (FlatMachine.FlatState.fpc {rv64-frame-semantics} fs) ≡ just (instr-reg-op out-nz)
  → R.readReg (R.State.regs s) a0 < R.W.modulus

-- (`AddrNoWrap` — `ret-no-wrap`, "releasing the frame stays in range" —
-- STOOD HERE: the released address plus the slot the call spent is the
-- caller's frame base (`RetAddrs`' gap row), so `frame-range` gives it,
-- `CompiledCorrespondence.InSpace.ret-range`; D765.)

------------------------------------------------------------------------
-- (3) THE EMITTED LITERALS FIT IN A MACHINE WORD — plan 0.70 phase D.
--
-- THE `lit-word` SEAM. The machine NORMS an immediate, because an
-- instruction's immediate field holds a machine word and a wider value has no
-- encoding. `lit-word : Carrier → Word` is the identity, so it is faithful
-- exactly on literals that fit.
--
-- The user literal is DISCHARGED (D765): `lit-value fits-int` is `fromℤ` at
-- this target's width, which ends in `norm` (`WidthLaws.fromℤ-in-range`) — the
-- frontend's range (D054), carried by the machine's own literal semantics.
lit-fits :
  ∀ {hv : FCr.FlatCorrespondence.HeapView rv64-frame-semantics refl}
    (prog : AbstractTrace) (fs : FlatMachine.FlatState {rv64-frame-semantics})
    (s : R.State) (v : ℤ) (r : AbstractReg)
  → RLr.RunLow o rv64-frame-semantics slot-size refl prog fs
  → FSimr.CompiledCorrespondence.CompiledCorr o rv64-frame-semantics refl refl hv prog fs s
  → FlatMachine.fetch {rv64-frame-semantics} prog
      (FlatMachine.FlatState.fpc {rv64-frame-semantics} fs) ≡ just (instr-load (s-const fits-int v) r)
  → Once.CCC.Machine.SMCore.AbstractExec.lit-value {rv64-frame-semantics} fits-int v < R.W.modulus
lit-fits _ _ _ v _ _ _ _ = WL.fromℤ-in-range v

-- The tags are still a premise: `Emitted` does not bound a tag
-- (`FrameFree.SrcW (s-tag _) = ⊤`), though every tag the compiler emits is 0 or 1.
record LitFits : Set₁ where
  field
    -- `instr-load-tag-lit n` → `li a0, n`: sum/loop tags.
    tag-fits :
      ∀ {hv : FCr.FlatCorrespondence.HeapView rv64-frame-semantics refl}
        (prog : AbstractTrace) (fs : FlatMachine.FlatState {rv64-frame-semantics})
        (s : R.State) (n : ℕ) (r : AbstractReg)
      → RLr.RunLow o rv64-frame-semantics slot-size refl prog fs
      → FSimr.CompiledCorrespondence.CompiledCorr o rv64-frame-semantics refl refl hv prog fs s
      → FlatMachine.fetch {rv64-frame-semantics} prog
          (FlatMachine.FlatState.fpc {rv64-frame-semantics} fs) ≡ just (instr-load (s-tag n) r)
      → n < R.W.modulus

    -- (D488: `room-fits`/`start-fits` went: a need that is no word lowers to the call
    -- itself, `AbstractToRiscV.fits-or-out`, so no need is assumed to fit.)

------------------------------------------------------------------------
-- …and the float pattern, DISCHARGED (plan 0.72 P3) rather than assumed.
--
-- It was a parameter for as long as the encoder was `primFloatToWord`: the
-- image of a primitive has no stated bound, so the fact had to be borrowed.
-- With the encoder arithmetic on a dyadic (P1/P2) the bound is a THEOREM —
-- `round` is `exp * 2 ^ sig-bits + sig`, whose parts are residues, so it
-- lands below `2 ^ (1 + exp-bits + sig-bits)` = 2^63, and the register holds
-- 2^64. The premises are inherited from the family's shape and none of
-- them is used: the bound holds for EVERY dyadic, not merely the reachable
-- ones, which is the difference between a discharged residual and a
-- relocated one.
------------------------------------------------------------------------
float-fits :
  ∀ {hv : FCr.FlatCorrespondence.HeapView rv64-frame-semantics refl}
    (prog : AbstractTrace) (fs : FlatMachine.FlatState {rv64-frame-semantics})
    (s : R.State) (v : Decimal) (r : AbstractReg)
  → RLr.RunLow o rv64-frame-semantics slot-size refl prog fs
  → FSimr.CompiledCorrespondence.CompiledCorr o rv64-frame-semantics refl refl hv prog fs s
  → FlatMachine.fetch {rv64-frame-semantics} prog
      (FlatMachine.FlatState.fpc {rv64-frame-semantics} fs) ≡ just (instr-load (s-const fits-float v) r)
  → (round binary64) v < R.W.modulus
float-fits _ _ _ v _ _ _ _ = round-fits binary64 v

