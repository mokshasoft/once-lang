-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.FlatCorrespondence
--
-- x86-32's instance of `FlatCore.FlatCorrespondence` (plan 0.66 X2).
--
-- THE THIRD INSTANCE, and the cheapest of the three: x86-32's `State` has
-- x86-64's exact shape (`mkstate regs memory flags pc halted`), so this is
-- x86-64's file with the register file swapped — which is the strongest
-- evidence so far that plan 0.65's extraction actually generalised rather than
-- merely typechecked twice.
--
-- The correspondence itself — `FlatCorr`, the `sim-*` lemmas, the four
-- post-state records, the window and return-address machinery — is
-- arch-generic and comes back by instantiation. What is left here is what only
-- THIS register file can say: that a concrete state built by `mkstate` and
-- `writeReg` satisfies those records.
--
-- `writeReg` is the one thing that genuinely cannot cross into the core — a
-- record update on this arch's register file — which is exactly why the four
-- realisers below are the whole of x86-32's remaining share.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.X86-32.Syntax using (slot-size)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.Adequacy.ArchCorrectness.X86-32.FlatCorrespondence
  (FS : FrameSemantics)
  -- The frame semantics' slot size IS this target's (`refl` at instantiation).
  (word-eq : frame-word FS ≡ slot-size)
  where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality.Core using (refl; sym; trans; cong)
open import Relation.Nullary.Negation.Core using (¬_)

import Once.CCC.Target.X86-32.Semantics as X
-- NOT `writeMem`: the core defines it (same definition, no register file in
-- it), and importing both would make the name ambiguous.
open X using (mkstate) renaming (writeReg to xwriteReg)
open X.State using (memory) renaming (regs to xregs; halted to xhalted)
open import Once.Target.X86-32.PhysReg using (Reg; esi; edx)
open import Once.Adequacy.ArchCorrectness.X86-32.RegRoles using (x86-32-roles)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (RegRoles; Role; role-of; role-clos)
open import Once.CCC.Machine.SMCore using (AbstractReg; Output; Input1; Gp)
open import Once.CCC.Target.X86-32.AbstractToX86-32 using (reg-for)
open RegRoles x86-32-roles using (reg-of; Realised)
open import Once.Adequacy.ArchCorrectness.X86-32.RegFacts using (module OR; module RX; no-role-edx; read-ww; write-back)
open RX using (write-hit; write-miss)

-- ONE accessor per observation, which is the whole interface the core needs.
rreg : X.State → Reg → ℕ
rreg s r = X.readReg (X.State.regs s) r

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
module FlatCorrespondence = Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
       FS slot-size word-eq Reg x86-32-roles X.State rreg memory xhalted X.heap-base
  using (chain-corr; room-word; FlatCorr; sim-push-word; sim-pop-word; ret-push; ret-pop-at; pop-one; pop-reg; pop-push; sep; rec-cell; rec-cell-addr; sim-load-rec; sim-store-rec; sim-load-rec-dead; sim-store-rec-dead; InMem; sim-store-rec-hd; sim-store-rec-hd-dead; regs-off; LinkOK; link-ok; link-view; sim-link; NextOK; RegsOff; next-ok; next-view; sim-next; sim-next-hd; live-sized; reg-rd-valid; mv-src-valid; rec-val-valid; RecDef;  start-view; sim-set-lim; Floor; Fresh; mkFloor; mkFresh; module Floor; module Fresh; module KeepsRoles; GapNext; HeapView; KeepsRoles; RetAddrs; RowAt; mhd; mtl; call-mhd; Sets2Roles; SetsMem; SetsRole; SetsRoleMem; Word; corr-store-gap; descend-view; enc-sv; extend-view; frames-of; haddr-offset; keep-all; lit-word; read-write-hit; read-write-miss; ret-agree-above; ret-head; ret-unlink; ret-write-in-frame; sim-addr-at; sim-alloc-heap; sim-call-frame; sim-lea-slot; sim-load-at; sim-load-code-addr; sim-load-const; sim-load-const-float; sim-load-slot; sim-load-tag; sim-load-reg; sim-out-nz; sim-out-z; reg-eq; sim-ret; sim-save-closure-reg; sim-store-at; sim-store-slot; sim-thunk; slots; stack-eq-cur; windows-reanchor; writeMem; gate-win; ret-write-in-window; sim-load-at-stack; sim-store-at-stack; stack-addr; stack-read; range-win; stack-arg-read; Window; windows-leave; ValidReg; RegsReal; load-dst; load-src-valid; store-val-valid; store-at-valid; module FlatCorr; module HeapView; module SetsRole)
open FlatCorrespondence
open SetsRole using (at-role; off-role)


-- Plan 0.123 A.4: the room check borrows the frontier register `esi` for its
-- sum and writes it back; when the value written back is the one it had,
-- every register, so every role's, memory and the halt flag are as they were
-- (plan 0.166 §10 A: `RegFacts.read-ww`/`write-back`, no role enumerated).
keeps-esi-x86 : ∀ (s : X.State) (v w : Word) (fl : X.Flags) (p : ℕ) → w ≡ rreg s esi
  → KeepsRoles s (mkstate (xwriteReg (xwriteReg (xregs s) esi v) esi w) (memory s) fl p (xhalted s))
keeps-esi-x86 s v w fl p weq = record
  { kr-role = λ ρ → trans (read-ww (xregs s) esi v w (reg-of ρ)) (write-back (xregs s) esi w weq (reg-of ρ))
  ; kr-mem = refl ; kr-halt = refl }

-- D488: the start sets the limit through `edx`, no role's register (`RegFacts.no-role-edx`).
keeps-edx-x86 : ∀ (s : X.State) (v : Word) (fl : X.Flags) (p : ℕ)
  → KeepsRoles s (mkstate (xwriteReg (xregs s) edx v) (memory s) fl p (xhalted s))
keeps-edx-x86 s v fl p = record
  { kr-role = λ ρ {re} → OR.keep-other edx no-role-edx ρ re (xregs s) v ; kr-mem = refl ; kr-halt = refl }

-- D378: the wrap-free room check writes the frontier register four times
-- (the room's complement, then back); the last value is the frontier again.
keeps-esi4-x86 : ∀ (s : X.State) (v₁ v₂ v₃ w : Word) (fl : X.Flags) (p : ℕ) → w ≡ rreg s esi
  → KeepsRoles s (mkstate (xwriteReg (xwriteReg (xwriteReg (xwriteReg (xregs s) esi v₁) esi v₂) esi v₃) esi w)
                          (memory s) fl p (xhalted s))
keeps-esi4-x86 s v₁ v₂ v₃ w fl p weq = record
  { kr-role = λ ρ →
      trans (read-ww (xwriteReg (xwriteReg (xregs s) esi v₁) esi v₂) esi v₃ w (reg-of ρ))
        (trans (read-ww (xwriteReg (xregs s) esi v₁) esi v₂ w (reg-of ρ))
          (trans (read-ww (xregs s) esi v₁ w (reg-of ρ)) (write-back (xregs s) esi w weq (reg-of ρ))))
  ; kr-mem = refl ; kr-halt = refl }

------------------------------------------------------------------------
-- x86-32 REALISES `SetsRole`: the state that writes one role's register and
-- leaves memory, the halt flag and the other four roles alone.
--
-- While the post-state was a concrete `mkstate` literal, "writing eax leaves
-- ecx alone" was free — `readReg (writeReg rf eax v) ecx` reduces because
-- `eax` and `ecx` are distinct constructors of a record's fields. Making the
-- post-state abstract withdraws that, so the evidence has to be produced
-- somewhere. It was a clause per pair of realised roles; since plan 0.166
-- §10 A it is the generic `RegFacts.OnRoles.off` over `X86-32.RegFacts`
-- (registers indexed, the realised roles' distinctness computed), so the
-- proof no longer depends on how many `Gp` the arch realises.
------------------------------------------------------------------------
-- FLAGS-PARAMETRIC, and that is the point rather than an inconvenience: `add
-- edi, 1` really does set flags, so a realiser that fixed `flags s` would only
-- cover the moves. The core never learns there is such a field; the arch
-- quantifies over it and the proof below does not mention it once.
sets-role-x86 : ∀ (s : X.State) (ρ : Role) (v : Word) (fl : X.Flags) (p : ℕ) → {Realised ρ}
  → SetsRole s (mkstate (xwriteReg (xregs s) (reg-of ρ) v) (memory s) fl p (xhalted s)) ρ v
sets-role-x86 s ρ v fl p {re} = record
  { at-role = write-hit (xregs s) (reg-of ρ) v refl
  ; off-role = λ ρ' {re'} ne → OR.off ρ ρ' re re' ne (xregs s) v
  ; keeps-mem = refl ; keeps-halt = refl }

-- (D925) the closure's save: `edx`, no realised role's, so the write leaves every one of them
sets-clos-x86 : ∀ (s : X.State) (v : Word) (fl : X.Flags) (p : ℕ)
  → SetsRole s (mkstate (xwriteReg (xregs s) edx v) (memory s) fl p (xhalted s)) role-clos v
sets-clos-x86 s v fl p = record
  { at-role = write-hit (xregs s) edx v refl
  ; off-role = λ ρ' {re'} _ → OR.keep-other edx no-role-edx ρ' re' (xregs s) v
  ; keeps-mem = refl ; keeps-halt = refl }


-- …and x86-32 realises `SetsMem` the same way, out of `writeMem`'s two
-- equations: a memory write is indexed by an ADDRESS, and addresses already
-- have a decidable equality (registers get theirs from `RegFacts.regIx`).
sets-mem-x86 : ∀ (s : X.State) (a : ℕ) (v : Word) (fl : X.Flags) (p : ℕ)
  → SetsMem s (mkstate (xregs s) (writeMem (memory s) a v) fl p (xhalted s)) a v
sets-mem-x86 s a v fl p = record
  { at-addr  = read-write-hit (memory s) a v
  ; off-addr = λ a' ne → read-write-miss (memory s) a v a' ne
  ; mem-regs = λ _ → refl
  ; mem-halt = refl
  }

------------------------------------------------------------------------
-- D528: the compiler's register for an abstract one (`AbstractToX86-32.reg-for`)
-- IS its role's; a write to it sets that role.
------------------------------------------------------------------------
reg-for-areg : ∀ r → reg-for r ≡ RegRoles.areg x86-32-roles r
reg-for-areg Output = refl
reg-for-areg Input1 = refl
reg-for-areg (Gp _) = refl

sets-role-at : ∀ (s : X.State) (r : AbstractReg) (v : Word) (fl : X.Flags) (p : ℕ) → {Realised (role-of r)}
  → SetsRole s (mkstate (xwriteReg (xregs s) (reg-for r) v) (memory s) fl p (xhalted s)) (role-of r) v
sets-role-at s r v fl p {re} = record
  { at-role = trans (cong (X.readReg (xwriteReg (xregs s) (reg-for r) v)) (sym (reg-for-areg r))) (write-hit (xregs s) (reg-for r) v refl)
  ; off-role = λ ρ' {re'} ne → write-miss (xregs s) (reg-for r) (reg-of ρ') v
      (λ e → ne (OR.reg-of-inj ρ' (role-of r) re' re (trans e (reg-for-areg r))))
  ; keeps-mem = refl ; keeps-halt = refl }


-- The two combined shapes, realised the same way. `off-roles` reuses
-- `sets-role-x86` twice: a
-- double register write is two single writes, and the state it lands in is the
-- one the inner write's realiser already describes.
sets-role-mem-x86 : ∀ (s : X.State) (ρ : Role) (v : Word) (a : ℕ) (mv : Word) (fl : X.Flags) (p : ℕ) → {Realised ρ}
  → SetsRoleMem s (mkstate (xwriteReg (xregs s) (reg-of ρ) v)
                           (writeMem (memory s) a mv) fl p (xhalted s)) ρ v a mv
sets-role-mem-x86 s ρ v a mv fl p {re} = record
  { rm-at-role  = at-role (sets-role-x86 s ρ v fl p {re})
  ; rm-off-role = off-role (sets-role-x86 s ρ v fl p {re})
  ; rm-at-addr  = read-write-hit (memory s) a mv
  ; rm-off-addr = λ a' ne → read-write-miss (memory s) a mv a' ne
  ; rm-halt     = refl
  }


-- `ρ₁ ≢ ρ₂` IS A PREMISE, and it has to be: the first write's value must
-- survive the second, which is false if they name one register. The call site
-- passes literal constructors, so it discharges with `λ ()` — the same shape
-- every `keep-*` use has.
sets-2roles-x86 : ∀ (s : X.State) (ρ₁ ρ₂ : Role) (v₁ v₂ : Word) (fl : X.Flags) (p : ℕ) → {Realised ρ₁} → {Realised ρ₂}
  → ¬ (ρ₁ ≡ ρ₂)
  → Sets2Roles s (mkstate (xwriteReg (xwriteReg (xregs s) (reg-of ρ₁) v₁) (reg-of ρ₂) v₂)
                          (memory s) fl p (xhalted s)) ρ₁ ρ₂ v₁ v₂
sets-2roles-x86 s ρ₁ ρ₂ v₁ v₂ fl p {re₁} {re₂} ne = record
  { at-role₁ = trans (off-role (sets-role-x86 s' ρ₂ v₂ fl p {re₂}) ρ₁ {re₁} ne)
                     (at-role (sets-role-x86 s ρ₁ v₁ fl p {re₁}))
  ; at-role₂ = at-role (sets-role-x86 s' ρ₂ v₂ fl p {re₂})
  ; off-roles = λ ρ {re} ne₁ ne₂ →
      trans (off-role (sets-role-x86 s' ρ₂ v₂ fl p {re₂}) ρ {re} ne₂)
            (off-role (sets-role-x86 s ρ₁ v₁ fl p {re₁}) ρ {re} ne₁)
  ; keeps-mem₂ = refl ; keeps-halt₂ = refl
  }
  where
    s' : X.State
    s' = mkstate (xwriteReg (xregs s) (reg-of ρ₁) v₁) (memory s) fl p (xhalted s)
