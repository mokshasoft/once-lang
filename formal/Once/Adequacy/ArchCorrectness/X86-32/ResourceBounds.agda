-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds
--
-- The THIRD instance (plan 0.66 X2). Same family, same classes, same reasons —
-- the only differences are the register names, the modulus (2³²), and the float
-- encoder, all of which are exactly the things that SHOULD differ.
--
-- The x86-32 RESOURCE BOUNDS, given names so they can be threaded as
-- PARAMETERS instead of postulated (D087: resource bounds are parameters,
-- not postulates — and `--safe` rejects every postulate outright).
--
-- WHY A NAME AND NOT AN INLINE TELESCOPE: the bound has to be written in
-- TWO telescopes — `…ArchCorrectness.X86-32`'s, which consumes it, and
-- every module above that threads it (`ArchCorrectness`, `Compiler`,
-- `Certified`). A module parameter's type cannot mention that module's own
-- body, so the statement needs a home outside both. Naming it here also
-- means the bound is stated ONCE; the thread above is `HeapRoom o` at every
-- level and cannot drift.
------------------------------------------------------------------------

open import Once.Spec.Name using (CanonicalName)

open import Once.IR.Semantics.Trace using (Interp)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

-- Plan 0.105: the machine runs against an interpretation, so these facts about
-- its states are stated at one.
module Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds (o : CanonicalName) (ι : Interp) where

open import Data.Nat.Base using (ℕ; suc; _+_; _<_; _≤_)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

import Once.Adequacy.ArchCorrectness.X86-32.FlatCorrespondence as FCx
import Once.Adequacy.ArchCorrectness.X86-32.FlatSimulation as FSimx
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RLx
import Once.CCC.Target.X86-32.Semantics as X
import Once.Spec.Word as W32
import Once.Word as W32L
module W = W32.Width 32
  using (modulus)
module WL = W32L.WidthLaws 32
open import Once.CCC.Machine.SMCore
  using (AbstractTrace; instr-load; s-tag; s-const; AbstractReg; instr-reg-op; out-nz; module LocState)
open import Data.Bool.Base using (false)
open import Data.Product.Base using (_,_; proj₂)
open import Data.Nat.Properties using (≤-<-trans)
open import Once.CCC.Target.X86-32.Layout using (module StackSlots)
open import Once.Memory.RuntimeContract using (module RuntimeContract)
open import Once.CCC.Target.X86-32.RuntimeParams using (x86-32-runtime)
open import Once.Type using (fits-int; fits-float)
open import Once.Spec.Float.Dyadic using (binary32)
open import Once.Spec.Float.Decimal using (Decimal)
open import Once.Float.Word using (round)
open import Once.Float.EncodingLaws using (round-fits)
open import Data.Integer.Base using (ℤ)
open import Once.CCC.Target.X86-32.Syntax using (slots; slot-size)
open import Once.Target.X86-32.PhysReg using (eax)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Target.X86-32.FrameInstantiation using () renaming (x86-32-frame-semantics to x86-32-frame-semantics-at)

x86-32-frame-semantics : FrameSemantics
x86-32-frame-semantics = x86-32-frame-semantics-at ι

------------------------------------------------------------------------
-- (HEAP EXHAUSTION, STACK EXHAUSTION and CALL DEPTH — `HeapRoom`, `StackRoom`,
-- `CallRoom` — stood here as resource parameters. Plan 0.123 A.4 step 5 retired
-- them: the emitted room checks make running out observable, and the budget
-- they re-arm (`FlatCore.Budget`) gives every spending instruction its room.)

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
in-stack : ∀ (f : FrameSemantics.Frame x86-32-frame-semantics)
         → FrameSemantics.frame-base x86-32-frame-semantics f ≤ RuntimeContract.stack-upper x86-32-runtime
in-stack (sa , _) = proj₂ (StackSlots.StackAddr.in-stack sa)

frame-range : ∀ (f : FrameSemantics.Frame x86-32-frame-semantics)
            → FrameSemantics.frame-base x86-32-frame-semantics f < W.modulus
frame-range f = ≤-<-trans (in-stack f) (RuntimeContract.stack-in-space x86-32-runtime)

-- (2) THE ONE VALUE PREMISE (D765): the Int word `out-nz` tests is a word.
-- `out-nz` is `cmp eax, 1; sbb eax, eax; add eax, 1`, modular on the machine;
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
  ∀ {hv : FCx.FlatCorrespondence.HeapView x86-32-frame-semantics refl}
    (prog : AbstractTrace) (fs : FlatMachine.FlatState {x86-32-frame-semantics})
    (s : X.State)
  → RLx.RunLow o x86-32-frame-semantics slot-size refl prog fs
  → FSimx.CompiledCorrespondence.CompiledCorr o x86-32-frame-semantics refl refl hv prog fs s
  → LocState.halted (FlatMachine.FlatState.floc {x86-32-frame-semantics} fs) ≡ false
  → FlatMachine.fetch {x86-32-frame-semantics} prog
      (FlatMachine.FlatState.fpc {x86-32-frame-semantics} fs) ≡ just (instr-reg-op out-nz)
  → X.readReg (X.State.regs s) eax < W.modulus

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
  ∀ {hv : FCx.FlatCorrespondence.HeapView x86-32-frame-semantics refl}
    (prog : AbstractTrace) (fs : FlatMachine.FlatState {x86-32-frame-semantics})
    (s : X.State) (v : ℤ) (r : AbstractReg)
  → RLx.RunLow o x86-32-frame-semantics slot-size refl prog fs
  → FSimx.CompiledCorrespondence.CompiledCorr o x86-32-frame-semantics refl refl hv prog fs s
  → FlatMachine.fetch {x86-32-frame-semantics} prog
      (FlatMachine.FlatState.fpc {x86-32-frame-semantics} fs) ≡ just (instr-load (s-const fits-int v) r)
  → Once.CCC.Machine.SMCore.AbstractExec.lit-value {x86-32-frame-semantics} fits-int v < W.modulus
lit-fits _ _ _ v _ _ _ _ = WL.fromℤ-in-range v

-- The tags are still a premise: `Emitted` does not bound a tag
-- (`FrameFree.SrcW (s-tag _) = ⊤`), though every tag the compiler emits is 0 or 1.
record LitFits : Set₁ where
  field
    -- `instr-load-tag-lit n` → `mov eax, imm n`: sum/loop tags.
    tag-fits :
      ∀ {hv : FCx.FlatCorrespondence.HeapView x86-32-frame-semantics refl}
        (prog : AbstractTrace) (fs : FlatMachine.FlatState {x86-32-frame-semantics})
        (s : X.State) (n : ℕ) (r : AbstractReg)
      → RLx.RunLow o x86-32-frame-semantics slot-size refl prog fs
      → FSimx.CompiledCorrespondence.CompiledCorr o x86-32-frame-semantics refl refl hv prog fs s
      → FlatMachine.fetch {x86-32-frame-semantics} prog
          (FlatMachine.FlatState.fpc {x86-32-frame-semantics} fs) ≡ just (instr-load (s-tag n) r)
      → n < W.modulus

    -- (D488: `room-fits`/`start-fits` went: a need that is no word lowers to the call
    -- itself, `AbstractToX86-32.fits-or-out`, so no need is assumed to fit.)

------------------------------------------------------------------------
-- …and the float pattern, DISCHARGED (plan 0.72 P3) rather than assumed.
--
-- It was a parameter for as long as the encoder was `primFloatToWord`: the
-- image of a primitive has no stated bound, so the fact had to be borrowed.
-- With the encoder arithmetic on a dyadic (P1/P2) the bound is a THEOREM —
-- `round` is `exp * 2 ^ sig-bits + sig`, whose parts are residues, so it
-- lands below `2 ^ (1 + exp-bits + sig-bits)` = 2^31, and the register holds
-- 2^32. The premises are inherited from the family's shape and none of
-- them is used: the bound holds for EVERY dyadic, not merely the reachable
-- ones, which is the difference between a discharged residual and a
-- relocated one.
------------------------------------------------------------------------
float-fits :
  ∀ {hv : FCx.FlatCorrespondence.HeapView x86-32-frame-semantics refl}
    (prog : AbstractTrace) (fs : FlatMachine.FlatState {x86-32-frame-semantics})
    (s : X.State) (v : Decimal) (r : AbstractReg)
  → RLx.RunLow o x86-32-frame-semantics slot-size refl prog fs
  → FSimx.CompiledCorrespondence.CompiledCorr o x86-32-frame-semantics refl refl hv prog fs s
  → FlatMachine.fetch {x86-32-frame-semantics} prog
      (FlatMachine.FlatState.fpc {x86-32-frame-semantics} fs) ≡ just (instr-load (s-const fits-float v) r)
  → (round binary32) v < W.modulus
float-fits _ _ _ v _ _ _ _ = round-fits binary32 v

