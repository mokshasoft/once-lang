-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
--
-- `CompiledCorr` — the correspondence AT A COMPILED PROGRAM — stated once for
-- every arch (plan 0.65 G2, item 4's first slice).
--
-- WHY IT NEEDS ITS OWN MODULE. The record mentions BOTH layers: `FlatCorr` and
-- `RetAddrs` come from `FlatCorrespondence`, while `blk-off` and the compiled
-- program come from `FlatComposition`. Neither of those imports the other, so
-- the record has no home in either — it belongs one level above both, which is
-- also where the generic event engine will live when `ConcFlatSim` follows.
--
-- WHAT THE MEASUREMENT SHOWED. x86-64's and riscv64's copies were STRUCTURALLY
-- IDENTICAL — same four fields, same shapes, differing only in `X.State` versus
-- `R.State` and the corresponding projections. That is the evidence this layer
-- is generic in fact and not just in aspiration, and it is why the extraction
-- starts here rather than with the 1,661-line engine: a small piece that is
-- provably shared, moved first, so the engine's parameter surface is settled
-- before the engine moves.
--
-- The four fields, and why each lives HERE rather than in `FlatCorr`:
--
--   dataCorr  the data correspondence proper — that one IS `FlatCorr`.
--   pc-off    translating an abstract pc needs `prog`, which `FlatCorr` has no
--             access to. Same for the two below.
--   ret-eq    D093: every ghost `fret` entry is REALLY in the machine's memory,
--             at its frame's window end, under the same block-offset
--             translation the pc uses. This is what makes a return a
--             correspondence step rather than an assumption.
--   code-eq   D096: a `SV-Code ℓ` encodes to `caddr hv ℓ`, and that is the index
--             the compiled program's OWN label scan finds — the same scan the
--             concrete code-address load and jump use.
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; suc)
open import Data.Bool.Base using (Bool; false)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles)
open import Data.Nat.Base using (NonZero)
open import Once.CCC.Machine.ZeroFlag using (ZfKeep)
open import Once.CCC.Machine.SMCore
import Once.SigOp.Info
import Once.SigOp.Words
open import Data.Unit.Base using (⊤; tt)
open AllocState using (current-frame; frame-slots; saved-frames; next-heap-ref)
open LocState using (regs; halted; heapMem; stackMem)
open import Once.CCC.Machine.Locations using (AtDynamic; AtStack; Slot)
open import Once.CCC.Label using (Label)
open import Once.Spec.Name using (CanonicalName)

open import Once.Spec.Float.Decimal using (Decimal)
open import Data.Integer.Base using (ℤ)

module Once.Adequacy.ArchCorrectness.FlatCore.CompiledCorrespondence
  -- Plan 0.63 (D089): the DEFINITION'S identity, which keys its labels — and
  -- therefore what `RunContext` needs. Added 2026-08-16 for `bs-lea-slot`'s
  -- `RunAt` premise; see the field.
  (o : CanonicalName)
  (FS : FrameSemantics)
  (slot-size : ℕ)
  ⦃ slot-size-nz : NonZero slot-size ⦄
  (word-eq : frame-word FS ≡ slot-size)
  (Reg : Set)
  (roles : RegRoles Reg)
  (State : Set)
  (rreg : State → Reg → ℕ)
  (memory : State → (ℕ → Maybe ℕ))
  (xhalted : State → Bool)
  (heap-base : ℕ)            -- D472: the allocator record's address
  -- WHERE AN UNSPILLED RETURN ADDRESS LIVES (plan 0.65 G2, 2026-08-16). In the
  -- one-instruction window between a call and the callee's body marker the head
  -- pending return has not reached its stack cell yet, and where it IS is an ABI
  -- fact — memory on x86-64, the link register on RISC-V. This is what the
  -- machine claims there; `ret-eq` hands it to `RetAddrs` as the head row, which
  -- `FlatState.flink` selects. See `FlatCorrespondence.RetAddrs`.
  (link-claim : State → ℕ → ℕ → Set)
  -- …and the two things `FlatCorrespondence` does not see: where the machine's
  -- program counter is, and how a compiled program resolves a label. Both are
  -- about the COMPILED program, which is this layer's whole subject.
  (xpc : State → ℕ)
  (Program : Set)
  (compile-trace : AbstractTrace → Program)
  (find-label : Program → Label → Maybe ℕ)
  -- the block-offset translation and block LENGTH, from `FlatComposition`
  (blk-off : AbstractTrace → ℕ → ℕ)
  (blk-len : AbstractInstr → ℕ)
  -- …and fuel-bounded execution, the one machine operation a BLOCK step needs
  -- that a state correspondence does not.
  (exec : ℕ → Program → State → Maybe State)
  -- THE MACHINE'S WORD MODULUS (plan 0.65 G2 item 4, slice 2, group 2). Added
  -- for `bs-load-tag-lit`, whose engine call site passes a literal-fits premise
  -- `n < W.modulus` — the ONE group-2 field with a premise beyond the three.
  -- Not derivable from `slot-size`: x86-32 has 32-bit words and 4-byte slots,
  -- but the two are different facts, and the correspondence needs only this one.
  (modulus : ℕ)
  where

open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (fpc; flink; falloc; fret; fclosure)
open MemOps {FS} using (writeLoc; writeLocToHeap; readLoc)
open FlatMachine {FS} using (fetch)
open FlatState using (floc)
open import Once.Memory.HeapAddress using (HeapLocation; sucHL; offsetHL; heap-loc; mkHeapRef; module HeapRef; module HeapLocation)
open ExecFinal {FS} using (in-block?; live-size)
open AllocState using (block-size)
open import Data.Bool.Base using (true)
open HeapLocation using (heap-ref)
open HeapRef using (ref-id)
open import Data.Nat.Base using (zero; suc; _+_; _*_; _∸_; _≤_; _<_; _≡ᵇ_)
open import Data.Nat.Properties using (<-irrefl; <-≤-trans; ≤-trans; m≤m+n)
open import Data.List.Base using ([]; _∷_; drop)
open import Data.List.Properties using (drop-[])
open import Data.Maybe.Base using (nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality using (refl; sym; cong)
open import Once.CCC.Label using (LabelId; thunk)
-- …and the pieces the LAST FIVE fields' types need: the store-WF predicates
-- (arch-free, parameterised by `FS`) and the two literal shapes.
open import Once.CCC.Machine.FlatStoreWF FS using (sv-below; svm-below)
open import Once.Type using (fits-int; fits-float)
import Once.IR.Semantics.Boundary
import Once.CCC.FrameSemantics
import Once.Spec.Type
import Once.Arith.CmpOp
import Once.Spec.Numerics
import Data.Maybe.Base

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence as FC
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext as RC
import Once.Adequacy.ArchCorrectness.FlatCore.RunLow as RL
-- PRIVATE: an instance re-opened publicly would clash with the `C` every arch
-- already binds for its own `FlatCorrespondence` instance. Only the record
-- below is exported.
--
-- `RC` is private for a different reason: `EventEngine` opens `RunContext`
-- PUBLICLY at the same arguments, so re-exporting it here would make `RunAt`
-- ambiguous at every engine consumer. Same instance either way (module
-- application is by alias), so the two `RunAt`s are one type.
private
  module CFC = FC FS slot-size word-eq Reg roles State rreg memory xhalted heap-base
    using (chain-corr; FlatCorr; HeapView; RetAddrs; RowAt; mhd; mtl; call-mhd; descend-view; Floor; Fresh; extend-view; frames-of; sep; slots; RegsReal; RegsOff; InMem; StackWindows; amap; readMem; slot-to-disp; sim-dead; sim-set; same-role; reg-eq; reg-rd-valid; enc-sv; module FlatCorr; module HeapView)
  module CRC = RC o FS slot-size word-eq
  module CRL = RL o FS slot-size word-eq
    using (RunLow)

open CFC using (HeapView; FlatCorr; RetAddrs; frames-of; descend-view; Floor; Fresh; extend-view; slots)
open CFC.FlatCorr using (dom-fresh)
open CFC.HeapView using (caddr; HDom; haddr; lo; hfront)
open RegRoles roles using (sp-reg; in1-reg; out-reg)

------------------------------------------------------------------------
-- (plan 0.165 C1) A BRANCH'S CONDITION ON THE MACHINE: a register's word 0 (the tag test), or the
-- comparison of a register's word and an operand's FALSE (`Cond`'s "tag 0"), the operand read where the
-- arch reads it: a register, a word in memory at the slot's displacement, an immediate at the target.
------------------------------------------------------------------------
opndM : State → ROpnd → Maybe ℕ
opndM s (ro-reg r)  = just (rreg s (RegRoles.areg roles r))
opndM s (ro-at r k) = CFC.readMem (memory s) (rreg s (RegRoles.areg roles r) + CFC.slot-to-disp k)
opndM s (ro-lit n)  = just (Once.IR.Semantics.Boundary.atTarget (Once.CCC.FrameSemantics.fs-numerics FS) {0} Once.Spec.Type.Int n)

condM : State → Cond → Maybe Bool
condM s (cd-tag r)     = just (rreg s (RegRoles.areg roles r) ≡ᵇ 0)
condM s (cd-cmp o r x) =
  Data.Maybe.Base.map (λ w → Data.Bool.Base.not (Once.Arith.CmpOp.cmp-word (Once.Spec.Numerics.TargetNum.int-bits (Once.CCC.FrameSemantics.fs-numerics FS)) o (rreg s (RegRoles.areg roles r)) w))
                      (opndM s x)
-- (decision B) the compare with 0, as the machine reads it
condM s (cd-zf r)      = condM s (cd-cmp Once.Arith.CmpOp.c-eq r (ro-lit 0))
-- (plan 0.159 C13) the tag test of a word in memory
condM s (cd-mem r k)   = Data.Maybe.Base.map (_≡ᵇ 0) (opndM s (ro-at r k))

-- (decision 3) a comparison's two machine words are words of the target (the run's store invariant, D397):
-- what makes its flags' order total; and its operand one the target reads (`opnds-fit`, D647: on a
-- target that reads no word in memory, a register — the run's check)
CondW : State → Cond → Set
CondW s (cd-tag r)     = ⊤
CondW s (cd-cmp o r x) =
  (rreg s (RegRoles.areg roles r) < Once.SigOp.Words.IM (Once.CCC.FrameSemantics.fs-numerics FS))
  × (∀ w → opndM s x ≡ just w → w < Once.SigOp.Words.IM (Once.CCC.FrameSemantics.fs-numerics FS))
  × (FlatMachine.opnds-fit {FS} (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) (x ∷ []) ≡ true)
-- (bit equality with 0 needs no bound)
CondW s (cd-zf r)      = ⊤
CondW s (cd-mem r k)   = ⊤

-- (decision B) what a branch reads besides its words: at a compare with 0, the flags, which the
-- machine's `zf-ok` (`EngineInterface.Machine`) says hold its register's zero test
CondF : (State → Reg → Set) → State → Cond → Set
CondF Z s (cd-tag r)     = ⊤
CondF Z s (cd-cmp o r x) = ⊤
CondF Z s (cd-zf r)      = Z s (RegRoles.areg roles r)
CondF Z s (cd-mem r k)   = ⊤

------------------------------------------------------------------------
-- THE COMPILED CORRESPONDENCE.
------------------------------------------------------------------------
record CompiledCorr (hv : HeapView) (prog : AbstractTrace)
                    (fs : FlatState) (s : State) : Set where
  field
    dataCorr : FlatCorr hv fs s
    pc-off   : xpc s ≡ blk-off prog (fpc fs)
    ret-eq   : RetAddrs (blk-off prog) (memory s) (link-claim s) (flink fs)
                        (frames-of (falloc fs)) (AllocState.marks (falloc fs)) (fret fs)
    code-eq  : ∀ (ℓ : LabelId) (j : ℕ)
             → find-label (compile-trace prog) (thunk ℓ) ≡ just j
             → caddr hv ℓ ≡ j
open CompiledCorr

-- ★ D643: a chain free that did not fault keeps the correspondence at the same
-- machine state (no code), its pc the next block's
chain-compiled : ∀ {hv : HeapView} prog fs s n {cf cl : AbstractReg} → CompiledCorr hv prog fs s
               → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-free-chain n cf cl) fs)) ≡ false
               → xpc s ≡ blk-off prog (suc (fpc fs))
               → CompiledCorr hv prog (FlatMachine.straight-go {FS} (instr-free-chain n cf cl) fs) s
chain-compiled {hv} prog fs s n {cf} {cl} cc nf pc′ = record
  { dataCorr = CFC.chain-corr n {cf} {cl} (dataCorr cc) nf
  ; pc-off = pc′
  ; ret-eq = Relation.Binary.PropositionalEquality.subst
               (λ a → RetAddrs (blk-off prog) (memory s) (link-claim s) (flink fs) (frames-of a) (AllocState.marks a) (fret fs))
               (sym (Data.Product.proj₂ (AbstractExec.chain-alloc {FS} n (suc (next-heap-ref (falloc fs)))
                       (readReg (regs (floc fs)) cf) (readReg (regs (floc fs)) cl) (floc fs) (falloc fs))))
               (ret-eq cc)
  ; code-eq = code-eq cc }

-- (plan 0.159) the scratch drop: no code; the correspondence at the same machine state (`sim-dead`), its pc
-- the next block's
dead-compiled : ∀ {hv : HeapView} prog fs s d → CompiledCorr hv prog fs s
              → xpc s ≡ blk-off prog (suc (fpc fs))
              → CompiledCorr hv prog (FlatMachine.straight-go {FS} (instr-reg-op (r-dead d)) fs) s
dead-compiled {hv} prog fs s d cc pc′ = record
  { dataCorr = CFC.sim-dead fs s (suc (fpc fs)) d (dataCorr cc)
  ; pc-off = pc′
  ; ret-eq = ret-eq cc
  ; code-eq = code-eq cc }

-- (plan 0.159 C11) a comparison's answer read as the tag it is (`r-bit`): no code; the word 0 or 1 encodes both
bit-enc : ∀ (hv : CFC.HeapView) (v : StoredValue FS) → FlatMachine.bit-dom {FS} v ≡ true → CFC.enc-sv hv (Once.CCC.Machine.SMCore.sv-nz v) ≡ CFC.enc-sv hv v
bit-enc hv (SV-Lit fits-int zero)          _ = refl
bit-enc hv (SV-Lit fits-int (suc zero))    _ = refl
bit-enc hv (SV-Lit fits-int (suc (suc _))) ()
bit-enc hv (SV-Lit fits-float _) ()
bit-enc hv (SV-Tag _)            ()
bit-enc hv (SV-Ptr _)            ()
bit-enc hv (SV-Code _)           ()

bit-compiled : ∀ {hv : HeapView} prog fs s d → CompiledCorr hv prog fs s → CFC.RegsReal
             → FlatMachine.gate-ok {FS} (instr-reg-op (r-bit d)) (floc fs) (falloc fs) ≡ true
             → xpc s ≡ blk-off prog (suc (fpc fs))
             → CompiledCorr hv prog (FlatMachine.straight-go {FS} (instr-reg-op (r-bit d)) fs) s
bit-compiled {hv} prog fs s d cc rr gk pc′ = record
  { dataCorr = CFC.sim-set fs s s (suc (fpc fs)) d (Once.CCC.Machine.SMCore.sv-nz (readReg (LocState.regs (floc fs)) d)) (dataCorr cc)
                 (CFC.same-role s (Once.Adequacy.ArchCorrectness.FlatCore.RegRoles.role-of d))
                 (Relation.Binary.PropositionalEquality.trans (CFC.reg-eq (dataCorr cc) d {CFC.reg-rd-valid rr (floc fs) d (and-l {Once.CCC.Machine.SMCore.regRd {FS} (floc fs) d} gk)}) (Relation.Binary.PropositionalEquality.sym (bit-enc hv (readReg (LocState.regs (floc fs)) d) (and-r {Once.CCC.Machine.SMCore.regRd {FS} (floc fs) d} gk))))
  ; pc-off = pc′
  ; ret-eq = ret-eq cc
  ; code-eq = code-eq cc }
  where
    and-l : ∀ {a b} → (a Data.Bool.Base.∧ b) ≡ true → a ≡ true
    and-l {true}  _ = refl
    and-l {false} ()
    and-r : ∀ {a b} → (a Data.Bool.Base.∧ b) ≡ true → b ≡ true
    and-r {true}  e = e
    and-r {false} ()

------------------------------------------------------------------------
-- THE ARCH-FREE HELPERS from `ConcFlatSim` (plan 0.65 G2 item 4, slice 1).
--
-- Classifying that file's 14 top-level definitions showed three groups: some
-- mention no machine at all, some mention it only through `rreg`, and some
-- enumerate the ISA. The first two move here; only the third has to become a
-- parameter of the engine. These are the first two groups.
------------------------------------------------------------------------

-- Fetching past the end means nothing is left to drop.
fetch-nothing-drop : ∀ (prog : AbstractTrace) (k : ℕ)
                   → FlatMachine.fetch {FS} prog k ≡ nothing → drop k prog ≡ []
fetch-nothing-drop []       k       eq = drop-[] k
fetch-nothing-drop (i ∷ is) zero    ()
fetch-nothing-drop (i ∷ is) (suc k) eq = fetch-nothing-drop is k eq

-- …and fetching AT `k` exposes that instruction at the head of the drop. The
-- abstract-side ingredient for per-instruction pc-alignment.
fetch-just-drop : ∀ (prog : AbstractTrace) (k : ℕ) (i : AbstractInstr)
                → FlatMachine.fetch {FS} prog k ≡ just i
                → drop k prog ≡ i ∷ drop (suc k) prog
fetch-just-drop []       k       i ()
fetch-just-drop (x ∷ xs) zero    i eq = cong (_∷ xs) (just-injective eq)
fetch-just-drop (x ∷ xs) (suc k) i eq = fetch-just-drop xs k i eq

-- An address at or above the heap frontier aliases no LIVE heap cell — every
-- mapped cell is strictly below it (`dom-below`).
above-frontier-disj : ∀ {hv : CFC.HeapView} (a : ℕ) → CFC.HeapView.hfront hv ≤ a
                    → ∀ hl → CFC.HeapView.HDom hv hl → a ≡ CFC.HeapView.haddr hv hl → ⊥
above-frontier-disj {hv} a le hl live eq =
  <-irrefl (sym eq) (<-≤-trans (CFC.HeapView.dom-below hv live) le)

-- …and the instance every stack store needs: a current-frame slot address is at
-- or above the stack pointer, hence above every live heap cell. Stated through
-- `rreg`/`sp-reg`, which is why it is generic despite naming a register.
slot-heap-disj : ∀ {hv : CFC.HeapView} (fs : FlatState) (s : State) → CFC.FlatCorr hv fs s
               → (k : ℕ) → ∀ hl → CFC.HeapView.HDom hv hl
               → (rreg s (sp-reg) + k * slot-size ≡ CFC.HeapView.haddr hv hl) → ⊥
slot-heap-disj {hv} fs s corr k =
  above-frontier-disj {hv} (rreg s sp-reg + k * slot-size)
    (≤-trans (CFC.sep corr) (m≤m+n (rreg s sp-reg) (k * slot-size)))

-- A HEAP STORE THROUGH A DYNAMIC POINTER IS A HEAP STORE, for every value shape
-- a register can hold — the stack pointer included. Proven
-- unconditionally 2026-07-31 (it used to hold for four shapes of five, because
-- `writeLoc` dropped a stack pointer); arch-free, so it belongs here.
store-guard : ∀ (fs : FlatState) (r : AbstractReg) (hl : HeapLocation)
            → writeLoc (floc fs) (AtDynamic hl) (readReg (regs (floc fs)) r)
              ≡ writeLocToHeap (floc fs) hl (readReg (regs (floc fs)) r)
store-guard fs r hl = go (readReg (regs (floc fs)) r) refl
  where go : ∀ (v : StoredValue FS) → readReg (regs (floc fs)) r ≡ v
           → writeLoc (floc fs) (AtDynamic hl) (readReg (regs (floc fs)) r)
             ≡ writeLocToHeap (floc fs) hl (readReg (regs (floc fs)) r)
        go (SV-Tag t)             o-eq rewrite o-eq = refl
        go (SV-Lit p v)           o-eq rewrite o-eq = refl
        go (SV-Code c)            o-eq rewrite o-eq = refl
        go (SV-Ptr (AtDynamic w)) o-eq rewrite o-eq = refl
        go (SV-Ptr (AtStack f k)) o-eq rewrite o-eq = refl

------------------------------------------------------------------------
-- A BLOCK STEP — one abstract instruction, the whole block it compiles to.
--
-- Identical on both arches before this moved: same Σ, same three components,
-- differing only in the state type and which `exec`. `BlockStepAt` carries TWO
-- views because the view-EXTENDING instructions (`alloc-heap` extends it,
-- `alloc-stack`/`c-thunk`/`call` descend it) land their post-state in a
-- different one; `BlockStep` is the diagonal, which is most of them.
------------------------------------------------------------------------
BlockStepAt : HeapView → HeapView → AbstractTrace → FlatState → State → AbstractInstr → Set
BlockStepAt hv hv' prog fs s i =
  Σ State (λ s' → (exec (blk-len i) (compile-trace prog) s ≡ just s')
                × CompiledCorr hv' prog (FlatMachine.flat-exec-instr {FS} i prog fs) s')

BlockStep : HeapView → AbstractTrace → FlatState → State → AbstractInstr → Set
BlockStep hv = BlockStepAt hv hv

-- D644/D645/D646: a register SigOp past its gate (its own type: each arch proves it in a module of
-- its own, `RSigopStep`, which its `BlockSteps` takes)
RSigopStep : Set₁
RSigopStep =
  ∀ {hv : HeapView} prog fs s {A B} (si : Once.SigOp.Info.SigOpInfo A B) as d → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-reg-op (r-sigop si as d))
  → CRL.RunLow prog fs   -- (decision 3) the run: its store invariant bounds the operand words (D397)
  → CFC.RegsReal
  → FlatMachine.gate-ok {FS} (instr-reg-op (r-sigop si as d)) (floc fs) (falloc fs) ≡ true
  → BlockStep hv prog fs s (instr-reg-op (r-sigop si as d))

-- (decision B) …and one whose root writes the flags (`SMCore.ZfWriter`): past its block, the flags
-- hold its destination's zero test (the compare with 0 right after it reads them, `CondF`)
RSigopZf : (State → Reg → Set) → Set₁
RSigopZf Z =
  ∀ {hv : HeapView} prog fs s w r → ZfWriter w r → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just w
  → CRL.RunLow prog fs
  → CFC.RegsReal
  → FlatMachine.gate-ok {FS} w (floc fs) (falloc fs) ≡ true
  → ∀ s′ → exec (blk-len w) (compile-trace prog) s ≡ just s′
  → Z s′ (RegRoles.areg roles r)

-- …and a move between registers that writes another one keeps them
MoveZf : (State → Reg → Set) → Set₁
MoveZf Z =
  ∀ {hv : HeapView} prog fs s a d g → ZfKeep (instr-load (s-reg a) d) g → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-load (s-reg a) d)
  → CFC.RegsReal
  → AbstractExec.load-ok? {FS} (s-reg a) d (floc fs) ≡ true
  → regIn FS (Gp g) ≡ true   -- the kept register is one of the target's
  → ∀ s′ → exec (blk-len (instr-load (s-reg a) d)) (compile-trace prog) s ≡ just s′
  → Z s (RegRoles.areg roles (Gp g)) → Z s′ (RegRoles.areg roles (Gp g))

-- …and so does a store (it writes memory alone)
StoreZf : (State → Reg → Set) → Set₁
StoreZf Z =
  ∀ {hv : HeapView} prog fs s r p g → CompiledCorr hv prog fs s
  → halted (floc fs) ≡ false
  → fetch prog (fpc fs) ≡ just (instr-store r p)
  → ∀ s′ → exec (blk-len (instr-store r p)) (compile-trace prog) s ≡ just s′
  → Z s (RegRoles.areg roles (Gp g)) → Z s′ (RegRoles.areg roles (Gp g))

-- …which a target that reads no flags (`zf-ok` `⊤`) owes nothing
NoFlags : State → Reg → Set
NoFlags _ _ = ⊤

rsigop-zf-none : RSigopZf NoFlags
rsigop-zf-none _ _ _ _ _ _ _ _ _ _ _ _ _ _ = tt

move-zf-none : MoveZf NoFlags
move-zf-none _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ = tt

store-zf-none : StoreZf NoFlags
store-zf-none _ _ _ _ _ _ _ _ _ _ _ _ = tt

------------------------------------------------------------------------
-- THE BLOCK-STEP SUPPLY (plan 0.65 G2 item 4, slice 2).
--
-- One field per abstract instruction: what an ARCH owes the generic engine.
-- The engine dispatches on `AbstractInstr` and calls these; giving it this
-- record is what makes the event/trace layer — the largest single file — written
-- once rather than per target.
--
-- BUILT GROUP BY GROUP, BY PREMISE COUNT, because the 35 fields are not
-- uniform: 7 take only (cc, h, ft), and the tail runs to `alloc-heap`'s 14,
-- carrying view-descent and resource premises where a transcription slip would
-- typecheck but mean the wrong thing. This is also each arch's checklist.
--
-- WHERE THE FIELD SHAPES COME FROM, and it is NOT either arch's block-step
-- declaration. A field's premises are exactly what the ENGINE can supply at the
-- dispatch site: the correspondence, non-halt, the fetch, and whatever it
-- derives from `FlatInv`/`RunAt`. Anything an arch needs BEYOND that is that
-- arch's own business, closed over when it builds its record.
--
-- The case that forced this, and that a declaration-driven transcription would
-- have got wrong: `lea-slot` takes (cc, h, ft) on x86-64, which computes the
-- address with `lea`, but riscv64 has no `lea` and uses `addi` — a real add —
-- so ITS block-step also needs an address no-wrap premise (plan 0.70). Copying
-- either signature into the record would be wrong: x86-64's under-constrains
-- riscv64, riscv64's imposes on x86-64 a premise it cannot discharge. The field
-- is the ENGINE's interface; riscv64 supplies it by applying its block-step to
-- a bound from its own resource parameters.
--
-- GROUP 1 — the straight-line register moves and the two no-op controls: no
-- premises beyond the correspondence, non-halt, and the fetch.
--
-- GROUP 2 — `lea-slot`, `save-closure-reg`, `load-tag-lit`. `save-closure-reg`
-- is three-premise like group 1; `load-tag-lit` is where the engine passes a
-- fact it DERIVED rather than one it was handed, and it is why this module
-- takes the machine's word `modulus`. `lea-slot` sits between the two: the
-- engine hands over the `RunAt` itself and lets the arch derive from it (see
-- the field — the three-premise form was refutable).
------------------------------------------------------------------------
-- `Set₁`: the fields quantify over `HeapView`, which is itself `Set₁`.
-- (decision B: over what the machine's flags say, `zf-ok`, which a branch on
-- them reads and the flags' writer provides)
record BlockSteps (zf-ok : State → Reg → Set) : Set₁ where
  field
    -- D528: a register's value into another
    bs-load-reg :
      ∀ {hv : HeapView} prog fs s r′ r → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-reg r′) r)
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-reg r′) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-reg r′) r)
    bs-c-label :
      ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-label n))
      → BlockStep hv prog fs s (instr-ctrl (c-label n))
    -- a free past its gate (D470: `Input1` the base of a live block of `n` words):
    -- in the machine its cells are cleared and it is marked freed; no code yet on
    -- any arch (the free lists of D470 are plan 0.146 B1.6 item 3's next step)
    bs-free-heap :
      ∀ {hv : HeapView} prog fs s n → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-free-heap n)
      → (FlatMachine.block-base? {FS} n (readReg (regs (floc fs)) Input1) (falloc fs) Data.Bool.Base.∧ reg-ok (regs (floc fs)) Input1) ≡ true
      → BlockStep hv prog fs s (instr-free-heap n)
    -- D643: a chain free past its gate that did not fault (no code on any arch)
    bs-free-chain :
      ∀ {hv : HeapView} prog fs s n {cf cl} → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-free-chain n cf cl)
      → FlatMachine.gate-ok {FS} (instr-free-chain n cf cl) (floc fs) (falloc fs) ≡ true
      → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-free-chain n cf cl) fs)) ≡ false
      → BlockStep hv prog fs s (instr-free-chain n cf cl)
    -- D644/D645: a register SigOp past its gate: its operand words decode as its argument, its
    -- destination is a register the target has, and its body is a chain the target computes inline
    bs-r-sigop : RSigopStep
    -- (decision B) …past one that writes the flags, they hold its destination's zero test
    bs-r-sigop-zf : RSigopZf zf-ok
    bs-load-reg-zf : MoveZf zf-ok
    bs-store-zf    : StoreZf zf-ok
    ------------------------------------------------------------------
    -- GROUP 2 — the three that still take (cc, h, ft) at the DISPATCH SITE,
    -- read off the engine's calls rather than either arch's declaration.
    --
    -- `lea-slot` is the case that made the rule (see the header): x86-64's
    -- block-step takes (cc, h, ft) and riscv64's takes a fourth address
    -- no-wrap premise, because it computes the address with a real `addi`.
    -- riscv64 applies its own resource parameter when it builds this record,
    -- and x86-64 is not made to discharge a bound its `lea` never needed.
    --
    -- …AND THE `RunAt`, ADDED 2026-08-16 BECAUSE THE THREE-PREMISE FORM WAS
    -- REFUTABLE. riscv64's parameter was the ONE member of the D087 bound
    -- family not conditioned on the run context, and the 2026-07-30 probe
    -- killed it: `CompiledCorr` at the empty view, a frame based at 0 and
    -- `prog = lea-slot modulus ∷ []` satisfies every premise while the
    -- conclusion says `modulus < modulus`. Nothing in a CORRESPONDENCE bounds
    -- a slot INDEX — that is `RunAt`'s shape check, via `Emitted`.
    --
    -- So the engine passes `inv-run wf` here, exactly as it does when deriving
    -- `bs-load-tag-lit`'s range premise. x86-64 ignores the argument (its
    -- `lea` needs no bound); riscv64 feeds it to `slot-addr-no-wrap`, which
    -- now has the same shape as `HeapRoom`/`StackRoom`/`CallRoom`.
    ------------------------------------------------------------------
    bs-lea-slot :
      ∀ {hv : HeapView} prog fs s r slot → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-addr-slot slot) r)
      → slot < frame-slots (falloc fs)   -- B1.7b: the machine's slot gate, passed
      → CRL.RunLow prog fs
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-addr-slot slot) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-addr-slot slot) r)
    bs-save-closure-reg :
      ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just instr-save-closure-reg
      -- D770 (plan 0.111 S3a): `Input1` passed the register check
      → reg-ok (regs (floc fs)) Input1 ≡ true
      → BlockStep hv prog fs s instr-save-closure-reg
    -- …and the group's one FOUR-premise field. The engine does not merely
    -- forward `cc`/`h`/`ft` here: it applies its own literal-fits resource
    -- parameter (`tag-fits prog fs s n (inv-run wf) cc ft`) and passes the
    -- RESULT. So `n < modulus` is what the field takes — the applied fact, not
    -- the parameter that produced it, which stays the engine's business.
    -- Both arches' block-steps already take exactly this premise (D087 /
    -- plan 0.70 phase D: an elaborated tag is in range by construction, it is
    -- simply not threaded from the frontend yet).
    bs-load-tag :
      ∀ {hv : HeapView} prog fs s r n → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-tag n) r)
      → n < modulus
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-tag n) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-tag n) r)
    ------------------------------------------------------------------
    -- GROUP 3, the 5–8 band's first half — THE LOADS AND THE STORES.
    --
    -- Where the extra premises come from, and it is a DIFFERENT source than
    -- group 2's: the engine does not hand these down from its own parameters,
    -- it CASE-SPLITS to get them. `load-indirect` is dispatched by a helper
    -- that splits `Input1`'s value and then the target cell, and calls a
    -- different block-step per branch — which is why one abstract instruction
    -- takes TWO fields here (`…` and `…-stack`) and not one. The field list
    -- follows the branches, because the branches are what the engine has.
    --
    -- SO THE `nothing` BRANCHES ARE NOT FIELDS. An unwritten slot or an empty
    -- heap cell does not step: it either goes to `⊥` (the shape table forbids
    -- reading an unwritten slot) or to a STUCK route, where the engine shows
    -- both machines halt. The stuck routes name concrete instructions, so they
    -- are a separate per-arch supply the engine will need — NOT block-steps,
    -- and not this record. See the handoff.
    --
    -- The disjointness premise is spelled in the shape the core's own
    -- `slot-heap-disj` produces, since that is what the engine passes. Both
    -- arches' `slot-to-disp k` IS `k * slot-size`, definitionally.
    ------------------------------------------------------------------
    -- The three STACK READS. Same two premises each — the slot is inside the
    -- runtime frame, and it has been written — and they differ only in which
    -- register receives the value, which is the arch's business, not the
    -- engine's.
    bs-load-slot :
      ∀ {hv : HeapView} prog fs s r slot w → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-slot slot)) r)
      → slot < frame-slots (falloc fs)
      → stackMem (floc fs) (current-frame (falloc fs)) slot ≡ just w
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-slot slot)) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-word (p-slot slot)) r)
    -- The two STACK WRITES: in-frame (D085) plus the heap disjointness, which
    -- is where a slot store differs from a slot read — the abstract write goes
    -- to the stack and must be shown not to disturb a live heap cell.
    bs-store-slot :
      ∀ {hv : HeapView} prog fs s r slot → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-store r (p-slot slot))
      → slot < frame-slots (falloc fs)
      → (∀ hl' → HDom hv hl' → (rreg s sp-reg + slot * slot-size ≡ haddr hv hl') → ⊥)
      → CFC.RegsReal → AbstractExec.store-ok? {FS} r (p-slot slot) (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-store r (p-slot slot))
    -- …and the four INDIRECT WRITES. The heap branches take the `store-guard`
    -- equation (this module's own helper — the guard IS arch-free); the stack
    -- branches take the disjointness instead, at their own slot.
    -- plan 0.123 B.4 α: THE OFFSET FORMS, heap only (a register never holds a
    -- stack pointer, `StackPtrWF`). A load reads a written, so mapped, cell; a
    -- store writes a cell of its block (D385), so a mapped one, and the
    -- abstract step is the write (`in-block?` holds).
    bs-load-at :
      ∀ {hv : HeapView} prog fs s r′ r k hl w → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
      → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
      → HDom hv (offsetHL hl k)
      → CFC.InMem (offsetHL hl k)
      → heapMem (floc fs) (offsetHL hl k) ≡ just w
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-at r′ k)) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-word (p-at r′ k)) r)
    bs-store-at :
      ∀ {hv : HeapView} prog fs s r r′ k hl → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k))
      → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
      → HDom hv (offsetHL hl k)
      → CFC.InMem (offsetHL hl k)
      → in-block? (live-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
      → writeLoc (floc fs) (AtDynamic (offsetHL hl k)) (readReg (regs (floc fs)) r)
        ≡ writeLocToHeap (floc fs) (offsetHL hl k) (readReg (regs (floc fs)) r)
      → CFC.RegsReal → AbstractExec.store-ok? {FS} r (p-at r′ k) (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-store r (p-at r′ k))
    -- D470/D472: the allocator record's words — a load reads a written record
    -- cell, a store writes one of the record's `rec-size` (mapped: `rec-dom`)
    bs-load-rec :
      ∀ {hv : HeapView} prog fs s r k w → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
      → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ just w
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
    -- D770: …a word stored dead (`rdead`) reads whatever word the arch stored
    -- there (`FlatCorr.rdead-def`), the register's bit cleared
    bs-load-rec-dead :
      ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-rec k)) r)
      → heapMem (floc fs) (heap-loc (mkHeapRef 0) k) ≡ nothing
      → LocState.rdead (floc fs) k ≡ true
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-rec k)) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-word (p-rec k)) r)
    bs-store-rec :
      ∀ {hv : HeapView} prog fs s r k → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-store r (p-rec k))
      → RecW k
      → CFC.RegsReal → AbstractExec.store-ok? {FS} r (p-rec k) (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-store r (p-rec k))
    -- plan 0.123 B.4 α: an address at an offset, a cell of its block (D385),
    -- so a mapped one; the run is handed over for an arch whose address is a
    -- real add (riscv64's `addi`: its no-wrap is the frontier's register range).
    bs-addr-at :
      ∀ {hv : HeapView} prog fs s r′ r k hl → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-addr-at r′ k) r)
      → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtDynamic hl)
      → HDom hv (offsetHL hl k)
      → in-block? (block-size (falloc fs)) (AtDynamic (offsetHL hl k)) ≡ true
      → CRL.RunLow prog fs
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-addr-at r′ k) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-addr-at r′ k) r)
    -- D454: a load and a store through a STACK pointer — a slot inside a live
    -- frame's window, the gate's outcome (the instruction is the heap's; an
    -- offset ADDRESS is a heap block's only)
    bs-load-at-stack :
      ∀ {hv : HeapView} prog fs s r′ r k f j w → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-word (p-at r′ k)) r)
      → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
      → ExecFinal.frame-gate {FS} (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
      → LocState.stackMem (floc fs) f (k + j) ≡ just w
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-word (p-at r′ k)) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-word (p-at r′ k)) r)
    bs-store-at-stack :
      ∀ {hv : HeapView} prog fs s r r′ k f j → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-store r (p-at r′ k))
      → readReg (regs (floc fs)) r′ ≡ SV-Ptr (AtStack f j)
      → ExecFinal.frame-gate {FS} (falloc fs) k (just (AtStack f j)) ≡ just (AtStack f j)
      → CFC.RegsReal → AbstractExec.store-ok? {FS} r (p-at r′ k) (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-store r (p-at r′ k))
    ------------------------------------------------------------------
    -- GROUP 3b, the band's other half — CONTROL, `out-nz`, and the two frame
    -- markers.
    --
    -- THE LABEL PREMISE IS THE ABSTRACT SCAN ONLY. `FlatMachine.find-label`,
    -- qualified because this module's own `find-label` parameter is the
    -- CONCRETE program's scan — a different function over a different type,
    -- and confusing them is exactly the kind of slip the record exists to
    -- prevent. The engine passes the abstract one and nothing else, so that is
    -- the field. That the concrete scan AGREES is a theorem
    -- (`FlatComposition.find-label-corr`, already generic), which the arch
    -- applies inside its own block-step — x86-64 does; riscv64 currently takes
    -- it as a premise instead, which is riscv64's to fix, not the field's.
    --
    -- THREE CONTROL FIELDS FOR TWO INSTRUCTIONS, again because the engine
    -- splits: a branch whose label is MISSING but which is NOT TAKEN never
    -- consults the label, so it is an ordinary fall-through step with no label
    -- premise at all (`…-nz`). Only taken-and-missing halts, and that is a
    -- stuck route, not a block-step.
    ------------------------------------------------------------------
    bs-c-jmp :
      ∀ {hv : HeapView} prog fs s n j → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-jmp n))
      → FlatMachine.find-label {FS} prog n ≡ just j
      → BlockStep hv prog fs s (instr-ctrl (c-jmp n))
    -- The tag branch reads its condition THROUGH a pointer, so it carries the
    -- concrete read as well — at the address the Input1 register holds, which
    -- is the generic reading of both arches' `effectiveAddr … 0`.
    bs-c-branch-tag-zero :
      ∀ {hv : HeapView} prog fs s n loc k j → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero n))
      → reg-ok (regs (floc fs)) Input1 ≡ true
      → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
      → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
      → readLoc (floc fs) loc ≡ just (SV-Tag k)
      → memory s (rreg s in1-reg + 0) ≡ just k
      → FlatMachine.find-label {FS} prog n ≡ just j
      → BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
    bs-c-branch-tag-nz :
      ∀ {hv : HeapView} prog fs s n loc m → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-tag-zero n))
      → reg-ok (regs (floc fs)) Input1 ≡ true
      → readReg (regs (floc fs)) Input1 ≡ SV-Ptr loc
      → ExecFinal.frame-gate {FS} (falloc fs) 0 (just loc) ≡ just loc
      → FlatMachine.tag-test {FS} (readLoc (floc fs) loc) ≡ just false
      → memory s (rreg s in1-reg + 0) ≡ just (suc m)
      → BlockStep hv prog fs s (instr-ctrl (c-branch-tag-zero n))
    -- D642: THE REGISTER BRANCH, both ways: the abstract test's answer `t` at its
    -- polarity, the machine register's zero test the same, and, taken, the label
    bs-c-branch-reg :
      ∀ {hv : HeapView} prog fs s r z m t → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-branch-reg r z m))
      → FlatMachine.polar {FS} z (FlatMachine.reg-test {FS} (falloc fs) (floc fs) r) ≡ just t
      → FlatMachine.polar {FS} z (condM s r) ≡ just t
      → CondW s r
      → CondF zf-ok s r
      → (t ≡ true → Σ ℕ (λ j → FlatMachine.find-label {FS} prog m ≡ just j))
      → BlockStep hv prog fs s (instr-ctrl (c-branch-reg r z m))
    -- plan 0.108: a word's truth as a tag, given (from the shape discipline)
    -- that Output holds an `Int` word.
    bs-out-nz :
      ∀ {hv : HeapView} prog fs s w → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-reg-op out-nz)
      → readReg (regs (floc fs)) Output ≡ SV-Lit fits-int w
      -- D770 (plan 0.111 S3a): …written since the last external call, and a word (D774)
      → nz-gate (regs (floc fs)) ≡ true
      → rreg s out-reg < modulus
      → BlockStep hv prog fs s (instr-reg-op out-nz)
    -- (plan 0.159 bool L1) `out-z`: a tag flipped, past its gate (Output written, a tag or an `Int` word)
    bs-out-z :
      ∀ {hv : HeapView} prog fs s → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-reg-op out-z)
      → FlatMachine.gate-ok {FS} (instr-reg-op out-z) (floc fs) (falloc fs) ≡ true
      → BlockStep hv prog fs s (instr-reg-op out-z)
    -- D814: the chain's link — the record's word `w` (the free list's head) into the freed cell's link, past its gate
    -- (the cell's register read, D642)
    bs-link :
      ∀ {hv : HeapView} prog fs s r w → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-list (l-link r w))
      → FlatMachine.gate-ok {FS} (instr-list (l-link r w)) (floc fs) (falloc fs) ≡ true
      → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-list (l-link r w)) fs)) ≡ false
      → CFC.RegsReal
      → BlockStep hv prog fs s (instr-list (l-link r w))
    -- (plan 0.159, the hand-gap sweep S3) a list's head moved on: the popped block's link into the record's word `w`
    bs-next :
      ∀ {hv : HeapView} prog fs s r w → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-list (l-next r w))
      → FlatMachine.gate-ok {FS} (instr-list (l-next r w)) (floc fs) (falloc fs) ≡ true
      → LocState.faulted (floc (FlatMachine.straight-go {FS} (instr-list (l-next r w)) fs)) ≡ false
      → RecW w → CFC.RegsOff fs → CFC.RegsReal
      → BlockStep hv prog fs s (instr-list (l-next r w))
    -- (plan 0.159) the scratch registers other than `d` dropped: a ghost, no code (`dead-compiled`)
    bs-r-dead :
      ∀ {hv : HeapView} prog fs s d → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-reg-op (r-dead d))
      → BlockStep hv prog fs s (instr-reg-op (r-dead d))
    -- (plan 0.159 C11) …a comparison's answer read as a tag: a ghost, no code (`bit-compiled`)
    bs-r-bit :
      ∀ {hv : HeapView} prog fs s d → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-reg-op (r-bit d))
      → CFC.RegsReal → FlatMachine.gate-ok {FS} (instr-reg-op (r-bit d)) (floc fs) (falloc fs) ≡ true
      → BlockStep hv prog fs s (instr-reg-op (r-bit d))
    -- …AND THE TWO FRAME MARKERS, the band's top end.
    --
    -- `c-thunk` is the first field whose RESULT is not the diagonal: it
    -- DESCENDS the view, so it lands in `descend-view`, and the three
    -- ingredients of that view (`lo'` and its two bounds) are premises rather
    -- than derived — the engine computes `lo'` as a meet from the stack-room
    -- parameter and hands all three over. `frame-slots ≡ 0` is D093: a body
    -- entry is reached by a call, and `enter-call` reserves nothing.
    bs-c-thunk :
      ∀ {hv : HeapView} prog fs s n b r rpc rest → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-entry n b))
      → (lo' : ℕ) (lo'≤lo : lo' ≤ lo hv) (front-lo' : Floor hv lo')
      → lo' ≤ rreg s sp-reg ∸ b * slot-size
      → b * slot-size ≤ rreg s sp-reg
      → frame-slots (falloc fs) ≡ 0
      → rreg s sp-reg < modulus
      -- …AND A LIVE LINK (plan 0.65 G2, 2026-08-16). The marker is where the
      -- head row is CONVERTED — `just` to `nothing` — and on an arch whose
      -- conversion is a STORE (riscv64's `sd ra`) that store lands on the head
      -- pending return's own cell. Without a live link it would overwrite a
      -- saved return address. `RunWF.thunk-entry-link` is the engine's proof
      -- that it cannot happen: the only way to a body entry is a call.
      → flink fs ≡ just r
      -- …AND A PENDING RETURN. Same source (`RunWF.thunk-entry-ret`), and the
      -- spilling arch needs it for `RetAddrs`' HEAD ROW, which carries both the
      -- value it is about to store and the `GapNext` that puts the caller's
      -- base one slot ABOVE the cell — the half `StackWindows` cannot supply,
      -- since its floor is only a `≤`.
      → fret fs ≡ rpc ∷ rest
      → BlockStepAt hv (descend-view hv lo' lo'≤lo front-lo') prog fs s
                    (instr-ctrl (c-entry n b))
    -- (D488: THE START left the block steps: it branches — its own room check —
    -- so it is `EventEngine.Supply.start-step`, as the room check is.)
    -- `c-ret` (D095): the two shapes only the RUN knows — the return stack is
    -- a cons and the released budget IS the reservation in force — plus the
    -- frame it returns into, which `RetMatch` pairs with the return stack for
    -- free. Nine parameters before the correspondence, and every one of them
    -- is a witness the engine already had to produce to reach this branch.
    bs-c-ret :
      ∀ {hv : HeapView} prog fs s b rpc rest f₀ b₀ frs
      → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-ret b))
      → fret fs ≡ rpc ∷ rest
      → Once.CCC.Machine.Flat.FlatMachine.by-call {FS} (AllocState.marks (falloc fs)) ≡ true
      → b ≡ frame-slots (falloc fs)
      → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs
      -- the CALLER'S BASE is representable — `suc b`, not `b`; see
      -- `Resources.ret-no-wrap`
      → rreg s sp-reg + suc b * slot-size < modulus
      -- …and NO UNSPILLED RETURN (2026-08-16). A return READS the head cell, so
      -- it needs `ret-eq`'s memory row rather than the arch's link claim. The
      -- engine derives this from `run-link-at-thunk`: a live link means the
      -- fetched instruction is a `c-thunk`, and this branch fetched a `c-ret`.
      → flink fs ≡ nothing
      → BlockStep hv prog fs s (instr-ctrl (c-ret b))
    ------------------------------------------------------------------
    -- GROUP 4 — THE LAST FIVE, and the record closes at 35.
    --
    -- WHAT IS NOT HERE, which is how the count came out exact. Four abstract
    -- instructions have block-steps in `FlatSimulation` and NO field:
    -- `alloc-stack`, `dealloc-stack`, `push-frame`, `pop-frame`. (`lea-indexed`
    -- was a fifth until plan 0.135 deleted it.) The engine refutes every one of them (`frame-op-absurd`
    -- — the `Emitted`/`FrameFreeI` fence: `ir-to-trace` emits none). A
    -- block-step is a field only if the ENGINE CALLS IT. `instr-sigop` is
    -- absent for a different reason: it routes to the event layer, not to a
    -- block step.
    --
    -- The two literals take their range premise the way `load-tag-lit` does —
    -- the engine applies its own resource parameter and passes the result.
    ------------------------------------------------------------------
    bs-load-const :
      ∀ {hv : HeapView} prog fs s r (v : ℤ) → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-int v) r)
      → AbstractExec.lit-value {FS} fits-int v < modulus
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-const fits-int v) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-const fits-int v) r)
    bs-load-const-float :
      ∀ {hv : HeapView} prog fs s r (v : Decimal) → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-const fits-float v) r)
      → AbstractExec.lit-value {FS} fits-float v < modulus
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-const fits-float v) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-const fits-float v) r)
    -- READ THE CALL, NOT THE NAME: this field's label premise is the CONCRETE
    -- scan — this module's `find-label` parameter — where the jump family's is
    -- the abstract one. The engine supplies it from `find-thunk-corr` and
    -- instantiates `j` to `blk-off prog j₀`; `code-eq` is what turns it into
    -- the address the load must produce (D096).
    bs-load-code-addr :
      ∀ {hv : HeapView} prog fs s r n j → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-load (s-code n) r)
      → find-label (compile-trace prog) (thunk n) ≡ just j
      → CFC.RegsReal → AbstractExec.load-ok? {FS} (s-code n) r (floc fs) ≡ true
      → BlockStep hv prog fs s (instr-load (s-code n) r)
    -- THE CALL (D098). The site's dataflow shape — closure pointer, code cell,
    -- the body it names — plus the descend-view quartet, which here reserves
    -- ONE slot (the return address) where `c-thunk` reserves the body's
    -- budget. The code cell's liveness is `dom-written`: the abstract machine
    -- wrote it, so the view maps it.
    bs-call :
      ∀ {hv : HeapView} prog fs s hl ℓ j → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just instr-call-closure
      → fclosure fs ≡ SV-Ptr (AtDynamic hl)
      -- D925: the closure's register holds it here
      → rreg s (RegRoles.clos-reg roles) ≡ CFC.enc-sv hv (fclosure fs)
      → heapMem (floc fs) (sucHL hl) ≡ just (SV-Code ℓ)
      → HDom hv (sucHL hl)
      → CFC.InMem (sucHL hl)                     -- D819: not the record's head cell
      → FlatMachine.find-thunk {FS} prog ℓ ≡ just j
      → (lo' : ℕ) (lo'≤lo : lo' ≤ lo hv) (front-lo' : Floor hv lo')
      → lo' ≤ rreg s sp-reg ∸ slot-size
      → slot-size ≤ rreg s sp-reg
      -- THE MACHINE IS FINITE (plan 0.70 phase C). x86-64's `call` reserves the
      -- slot in HARDWARE and needs no range fact; riscv64 reserves it with an
      -- `addi`, which computes `W.⊕` unconditionally (D054), so the no-borrow
      -- side condition lands on the consumer. The engine already has it —
      -- `reg-range`, the same one `bs-c-thunk` takes.
      → rreg s sp-reg < modulus
      -- …and NO UNSPILLED RETURN, for the same reason `c-ret` needs it: the
      -- call PUSHES a new head, so the old head must already be the memory row
      -- this step preserves. Same engine derivation (this branch fetched a
      -- `call`, not a `c-thunk`).
      → flink fs ≡ nothing
      → BlockStepAt hv (descend-view hv lo' lo'≤lo front-lo') prog fs s
                    instr-call-closure
    -- D245: THE DIRECT CALL. `bs-call` without the closure record: the target
    -- is the function's entry, found by the static scan, so the only site
    -- premise is the scan itself. The frame and the pushed return address are
    -- the closure call's.
    bs-call-fn :
      ∀ {hv : HeapView} prog fs s (f : CanonicalName) j → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-fn f))
      → FlatMachine.find-fn {FS} prog f ≡ just j
      → (lo' : ℕ) (lo'≤lo : lo' ≤ lo hv) (front-lo' : Floor hv lo')
      → lo' ≤ rreg s sp-reg ∸ slot-size
      → slot-size ≤ rreg s sp-reg
      → rreg s sp-reg < modulus
      → flink fs ≡ nothing
      → BlockStepAt hv (descend-view hv lo' lo'≤lo front-lo') prog fs s
                    (instr-ctrl (c-call-fn f))
    -- (plan 0.159 C3) A PUSH FUNCTION'S OWN TOP CALL: the direct call's code and flat step, at its own instruction
    bs-call-top :
      ∀ {hv : HeapView} prog fs s (f : CanonicalName) j → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-call-top f))
      → FlatMachine.find-fn {FS} prog f ≡ just j
      → (lo' : ℕ) (lo'≤lo : lo' ≤ lo hv) (front-lo' : Floor hv lo')
      → lo' ≤ rreg s sp-reg ∸ slot-size
      → slot-size ≤ rreg s sp-reg
      → rreg s sp-reg < modulus
      → flink fs ≡ nothing
      → BlockStepAt hv (descend-view hv lo' lo'≤lo front-lo') prog fs s
                    (instr-ctrl (c-call-top f))
    -- (plan 0.159 C3) A WORD PUSHED (a frame of one word entered, the word its slot 0) and POPPED (the frame left, the
    -- frame under it one slot up: the push region's chain says so)
    bs-keep :
      ∀ {hv : HeapView} prog fs s r → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-keep r))
      → CFC.RegsReal → AbstractExec.reg-rd {FS} (floc fs) r ≡ true
      → (lo' : ℕ) (lo'≤lo : lo' ≤ lo hv) (front-lo' : Floor hv lo')
      → lo' ≤ rreg s sp-reg ∸ slot-size
      → slot-size ≤ rreg s sp-reg
      → flink fs ≡ nothing
      → BlockStepAt hv (descend-view hv lo' lo'≤lo front-lo') prog fs s (instr-ctrl (c-keep r))
    bs-pop :
      ∀ {hv : HeapView} prog fs s r v → CompiledCorr hv prog fs s
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-ctrl (c-pop r))
      → CFC.RegsReal → FlatMachine.pop-ok {FS} r (falloc fs) ≡ true
      → stackMem (floc fs) (current-frame (falloc fs)) 0 ≡ just v
      → rreg s sp-reg + slot-size ≡ FrameSemantics.frame-base FS (current-frame (FlatMachine.leave-frame {FS} (falloc fs)))
      → BlockStep hv prog fs s (instr-ctrl (c-pop r))
    -- ALLOCATION, the widest field and the one a transcription slip would
    -- quietly wreck. It is wide because it EXTENDS the view, and a view
    -- extension has to know that the new block's references are fresh and its
    -- cells unwritten — hence five register-side `sv-below`s (the four
    -- abstract registers plus the closure, D097), the heap and EVERY frame's
    -- stack (D085), and the unwritten-cell fact. `room` measures the bump
    -- against the stack's HIGH-WATER MARK rather than the live `sp`, which is
    -- what makes the fresh cells provably unwritten and what retired the old
    -- `alloc-heap-fresh` postulate.
    --
    -- `cc` is NAMED because the result type uses it: the extended view is
    -- built from the correspondence's own `dom-fresh`.
    bs-alloc-heap :
      ∀ {hv : HeapView} prog fs s ar n → (cc : CompiledCorr hv prog fs s)
      → halted (floc fs) ≡ false
      → fetch prog (fpc fs) ≡ just (instr-alloc-heap ar n)
      -- (plan 0.159) its destination past the gate, a register of the arch (`regIn`), realised
      → FlatMachine.gate-ok {FS} (instr-alloc-heap ar n) (floc fs) (falloc fs) ≡ true
      → CFC.RegsReal
      → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) Input1)
      → sv-below (next-heap-ref (falloc fs)) (fclosure fs)
      → (∀ i → sv-below (next-heap-ref (falloc fs)) (readReg (regs (floc fs)) (Gp i)))
      → (∀ hl → HDom hv hl → svm-below (next-heap-ref (falloc fs)) (heapMem (floc fs) hl))
      → (∀ (f : FrameSemantics.Frame FS) (k : Slot)
           → svm-below (next-heap-ref (falloc fs)) (stackMem (floc fs) f k))
      → (∀ hl → ref-id (heap-ref hl) ≡ next-heap-ref (falloc fs)
              → heapMem (floc fs) hl ≡ nothing)
      → (rm : Fresh hv n (rreg s sp-reg))
      → rreg s sp-reg < modulus
      → BlockStep (extend-view hv (next-heap-ref (falloc fs)) n
                               (dom-fresh (dataCorr cc)) rm)
                  prog fs s (instr-alloc-heap ar n)

------------------------------------------------------------------------
-- D766 (plan 0.159, "Certified has no unproved parameters"): THE STACK IS IN
-- THE ADDRESS SPACE, as theorems of the correspondence.
--
-- `RegRange` bounded EVERY register of EVERY model state the correspondence
-- relates, which a free register set to `modulus` refutes (`…RegRangeRefuted`).
-- What the engine read off it was only ever three registers: the stack
-- pointer, the heap frontier, and (at a return) the caller's frame base. All
-- three are pinned by the correspondence to a FRAME BASE, and a frame base is a
-- stack address (`StackAddr.in-stack`), below the platform's stack top, below
-- the address space (`RuntimeContract.in-space`): the arch supplies that one
-- fact as `frame-range`, and the rest follows here — no premise. (D766
-- continued: a SLOT address, `slot-range`, also reads the outermost frame's
-- end, a run invariant of the flat machine, `OuterFrame`.) (The word `out-nz`
-- reads is a VALUE, not an address: the flat machine's gate `SMCore.nz-gate`, D774.)
------------------------------------------------------------------------
open import Data.Nat.Properties using (≤-<-trans; +-comm; +-assoc; <-trans; +-monoʳ-<; *-monoˡ-<)
open import Relation.Binary.PropositionalEquality using (trans; subst; cong₂)
open import Data.Product using (proj₁; proj₂)
open import Data.List.Base using (List)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open RegRoles roles using (heap-reg)
import Once.Adequacy.ArchCorrectness.FlatCore.OuterFrame
private
  module OF = Once.Adequacy.ArchCorrectness.FlatCore.OuterFrame o FS slot-size word-eq
    using (OuterEnds; Ends; outer)

module InSpace
  (frame-range : ∀ (f : FrameSemantics.Frame FS) → FrameSemantics.frame-base FS f < modulus)
  where

  -- the stack pointer is the current frame's base
  sp-range : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s → rreg s sp-reg < modulus
  sp-range {fs = fs} dc =
    subst (_< modulus) (sym (FlatCorr.sp-eq dc)) (frame-range (current-frame (falloc fs)))

  -- the heap frontier is below the stack's high-water mark, below the stack pointer
  heap-range : ∀ {hv : HeapView} {fs : FlatState} {s : State} → FlatCorr hv fs s → rreg s heap-reg < modulus
  heap-range dc =
    subst (_< modulus) (sym (FlatCorr.frontier-eq dc)) (≤-<-trans (CFC.sep dc) (sp-range dc))

  -- at a return, the frame AND the slot the call spent end at the caller's
  -- frame base (`RetAddrs`' gap row, D093/D095): `suc b` slots above the stack
  -- pointer is a frame base, so representable
  ret-range : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {s : State}
                b rpc rest (f₀ : FrameSemantics.Frame FS) b₀ frs
            → CompiledCorr hv prog fs s
            → fret fs ≡ rpc ∷ rest → b ≡ frame-slots (falloc fs)
            → saved-frames (falloc fs) ≡ (f₀ , b₀) ∷ frs → flink fs ≡ nothing
            → Once.CCC.Machine.Flat.FlatMachine.by-call {FS} (AllocState.marks (falloc fs)) ≡ true
            → rreg s sp-reg + suc b * slot-size < modulus
  ret-range {prog = prog} {fs = fs} {s = s} b rpc rest f₀ b₀ frs cc req be feq lnk mk =
    subst (_< modulus) (sym eq) (frame-range f₀)
    where
      cur = current-frame (falloc fs)
      fsl = frame-slots (falloc fs)
      ms  = AllocState.marks (falloc fs)
      RA : Maybe ℕ → List (FrameSemantics.Frame FS × ℕ) → List ℕ → Set
      RA lk fr rs = RetAddrs (blk-off prog) (memory s) (link-claim s) lk fr ms rs
      ra₁ : RA nothing ((cur , fsl) ∷ saved-frames (falloc fs)) (fret fs)
      ra₁ = subst (λ lk → RA lk ((cur , fsl) ∷ saved-frames (falloc fs)) (fret fs)) lnk (ret-eq cc)
      ra₂ : RA nothing ((cur , fsl) ∷ (f₀ , b₀) ∷ frs) (fret fs)
      ra₂ = subst (λ fr → RA nothing ((cur , fsl) ∷ fr) (fret fs)) feq ra₁
      ra₃ : RA nothing ((cur , fsl) ∷ (f₀ , b₀) ∷ frs) (rpc ∷ rest)
      ra₃ = subst (RA nothing ((cur , fsl) ∷ (f₀ , b₀) ∷ frs)) req ra₂
      gap : FrameSemantics.frame-base FS cur + slots fsl + slot-size ≡ FrameSemantics.frame-base FS f₀
      gap = proj₁ (proj₂ (subst (λ c → CFC.RowAt c (blk-off prog) (memory s) (link-claim s) nothing cur fsl ((f₀ , b₀) ∷ frs) (CFC.mtl ms) rpc rest) (CFC.call-mhd ms mk) ra₃))
      x = FrameSemantics.frame-base FS cur
      eq : rreg s sp-reg + suc b * slot-size ≡ FrameSemantics.frame-base FS f₀
      eq = trans (cong₂ (λ y n → y + suc n * slot-size) (FlatCorr.sp-eq (dataCorr cc)) be)
             (trans (trans (cong (x +_) (+-comm slot-size (fsl * slot-size)))
                           (sym (+-assoc x (fsl * slot-size) slot-size)))
                    gap)

  -- D766 continued: A SLOT OF THE CURRENT FRAME IS A WORD (riscv64's `addi`
  -- computes its address, a real add). The slot is below the frame's top, and
  -- the top is at most the next frame's base (`StackWindows`' floor), or, for
  -- the outermost frame, the frame base it ends at (`OuterFrame.OuterEnds`, a
  -- run invariant): the other case, a base of 0, is not the stack pointer,
  -- which is above the heap frontier, which is above 0 (`front-pos`).
  slot-range : ∀ {hv : HeapView} {prog : AbstractTrace} {fs : FlatState} {s : State} (slot : ℕ)
             → CompiledCorr hv prog fs s
             → OF.OuterEnds (falloc fs)
             → slot < frame-slots (falloc fs)
             → rreg s sp-reg + slot * slot-size < modulus
  slot-range {hv} {fs = fs} {s = s} slot cc oe lt =
    subst (λ y → y + slot * slot-size < modulus) (sym (FlatCorr.sp-eq dc))
      (<-trans (+-monoʳ-< (FrameSemantics.frame-base FS cur) (*-monoˡ-< slot-size lt))
               (top (saved-frames (falloc fs)) (FlatCorr.stack-eq dc) oe))
    where
      dc  = dataCorr cc
      cur = current-frame (falloc fs)
      fsl = frame-slots (falloc fs)
      base-pos : 0 < FrameSemantics.frame-base FS cur
      base-pos = subst (0 <_) (FlatCorr.sp-eq dc) (<-≤-trans (CFC.HeapView.front-pos hv) (CFC.sep dc))
      top : ∀ (fl : List (FrameSemantics.Frame FS × ℕ))
          → CFC.StackWindows (CFC.amap hv) (memory s) (stackMem (floc fs)) (lo hv) ((cur , fsl) ∷ fl)
          → OF.Ends (OF.outer (cur , fsl) fl)
          → FrameSemantics.frame-base FS cur + slots fsl < modulus
      top []                (_ , _ , _) (inj₁ (F , e)) = subst (_< modulus) (sym e) (frame-range F)
      top []                (_ , _ , _) (inj₂ z)       = ⊥-elim (<-irrefl (sym z) base-pos)
      top ((f₀ , b₀) ∷ frs) (_ , _ , (le , _)) _       = ≤-<-trans le (frame-range f₀)
