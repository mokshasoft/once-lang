-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.FlatCorrespondence
--
-- x86-64's instance of `FlatCore.FlatCorrespondence` (plan 0.65 G1c step 4).
--
-- The correspondence itself — `FlatCorr`, the 33 `sim-*` lemmas, the four
-- post-state records, the window and return-address machinery — is
-- arch-generic and comes back by instantiation. What is left here is what only
-- THIS register file can say: that a concrete state built by `mkstate` and
-- `writeReg` satisfies those records.
--
-- Steps 1–3 are why this is now a wrapper rather than a move: the registers
-- became ROLES, and every `sim-*` stopped BUILDING a post-state and started
-- saying what must HOLD of one, so the only machine surface left to abstract
-- was a state type and three observations of it.
--
-- `writeReg` is the one thing that genuinely cannot cross into the core — a
-- record update on this arch's register file — which is exactly why the four
-- realisers below are the whole of x86-64's remaining share.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.X86-64.Syntax using (slot-size)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.Adequacy.ArchCorrectness.X86-64.FlatCorrespondence
  (FS : FrameSemantics)
  -- The frame semantics' slot size IS this target's (`refl` at instantiation).
  (word-eq : frame-word FS ≡ slot-size)
  where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Relation.Binary.PropositionalEquality.Core using (refl; trans; sym; subst)
open import Relation.Nullary.Negation.Core using (¬_)

import Once.CCC.Target.X86-64.Semantics as X
-- NOT `writeMem`: the core defines it (same definition, no register file in
-- it), and importing both would make the name ambiguous.
open X using (mkstate) renaming (writeReg to xwriteReg)
open X.State using (memory) renaming (regs to xregs; halted to xhalted)
open import Once.Target.X86-64.PhysReg using (Reg; r11)
open import Once.Adequacy.ArchCorrectness.X86-64.RegRoles using (x86-64-roles)
import Once.Adequacy.ArchCorrectness.X86-64.RegFacts as XF
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles using (RegRoles; Role; role-of)
open import Once.CCC.Machine.SMCore using (AbstractReg; Output; Input1; Gp)
open import Once.CCC.Target.X86-64.AbstractToX86 using (reg-for)
open RegRoles x86-64-roles using (reg-of; Realised)

-- ONE accessor per observation, which is the whole interface the core needs.
rreg : X.State → Reg → ℕ
rreg s r = X.readReg (X.State.regs s) r

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
module FlatCorrespondence = Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
       FS slot-size word-eq Reg x86-64-roles X.State rreg memory xhalted X.heap-base
  using (chain-corr; room-word; FlatCorr; sim-push-word; sim-pop-word; ret-push; ret-pop-at; pop-one; pop-reg; pop-push; sep; rec-cell; rec-cell-addr; sim-load-rec; sim-store-rec; sim-load-rec-dead; sim-store-rec-dead; InMem; sim-store-rec-hd; sim-store-rec-hd-dead; regs-off; LinkOK; link-ok; link-view; sim-link; NextOK; RegsOff; next-ok; next-view; sim-next; sim-next-hd; live-sized; reg-rd-valid; mv-src-valid; rec-val-valid; RecDef;  start-view; sim-set-lim; Floor; Fresh; mkFloor; mkFresh; module Floor; module Fresh; module KeepsRoles; GapNext; HeapView; KeepsRoles; RetAddrs; RowAt; mhd; mtl; call-mhd; Sets2Roles; SetsMem; SetsRole; SetsRoleMem; Word; corr-store-gap; descend-view; enc-sv; extend-view; frames-of; haddr-offset; keep-all; lit-word; read-write-hit; read-write-miss; ret-agree-above; ret-head; ret-unlink; ret-write-in-frame; sim-addr-at; sim-alloc-heap; sim-call-frame; sim-lea-slot; sim-load-at; sim-load-code-addr; sim-load-const; sim-load-const-float; sim-load-slot; sim-load-tag; sim-load-reg; sim-out-nz; sim-out-z; reg-eq; sim-ret; sim-save-closure-reg; sim-store-at; sim-store-slot; sim-thunk; slots; stack-eq-cur; windows-reanchor; writeMem; gate-win; ret-write-in-window; sim-load-at-stack; sim-store-at-stack; stack-addr; stack-read; range-win; stack-arg-read; Window; windows-leave; ValidReg; RegsReal; load-dst; load-src-valid; store-val-valid; store-at-valid; module FlatCorr; module HeapView; module SetsRole)
open FlatCorrespondence
open SetsRole using (at-role; off-role)


-- Plan 0.123 A.4: the room check writes `r11`, which no role holds, and the
-- flags; every role's register, memory and the halt flag are as they were.
keeps-r11-x86 : ∀ (s : X.State) (v : Word) (fl : X.Flags) (p : ℕ)
  → KeepsRoles s (mkstate (xwriteReg (xregs s) r11 v) (memory s) fl p (xhalted s))
keeps-r11-x86 s v fl p = record
  { kr-role = λ ρ {re} → XF.O.keep-other r11 XF.no-r11 ρ re (xregs s) v ; kr-mem = refl ; kr-halt = refl }

------------------------------------------------------------------------
-- x86-64 REALISES `SetsRole`: the state that writes one role's register and
-- leaves memory, the halt flag and the other four roles alone.
--
-- While the post-state was a concrete `mkstate` literal, "writing rax leaves
-- rdi alone" was free — `readReg (writeReg rf rax v) rdi` reduces because
-- `rax` and `rdi` are distinct constructors of a record's fields. Making the
-- post-state abstract withdrew that, so the evidence is produced here, next
-- to the register file. Plan 0.166 step 5 A (design §10 A): not by listing
-- role pairs (quadratic in the roles) but from `RegFacts` — `write-hit`, and
-- `off` out of `write-miss` and the realised roles' computed distinctness —
-- so the proof does not depend on how many `Gp` the arch realises.
------------------------------------------------------------------------
-- FLAGS-PARAMETRIC, and that is the point rather than an inconvenience: `add
-- r14, 1` really does set flags, so a realiser that fixed `flags s` would only
-- cover the moves. The core never learns there is such a field; the arch
-- quantifies over it and the proof below does not mention it once.
sets-role-x86 : ∀ (s : X.State) (ρ : Role) (v : Word) (fl : X.Flags) (p : ℕ) → {Realised ρ}
  → SetsRole s (mkstate (xwriteReg (xregs s) (reg-of ρ) v) (memory s) fl p (xhalted s)) ρ v
sets-role-x86 s ρ v fl p {re} = record
  { at-role    = XF.F.write-hit (xregs s) (reg-of ρ) v refl
  ; off-role   = λ ρ′ {re′} ne → XF.O.off ρ ρ′ re re′ ne (xregs s) v
  ; keeps-mem  = refl
  ; keeps-halt = refl }


-- …and x86-64 realises `SetsMem` the same way, out of `writeMem`'s two
-- equations: a memory write is indexed by an ADDRESS, and addresses have a
-- decidable equality (registers get theirs through `RegFacts.regIx`).
sets-mem-x86 : ∀ (s : X.State) (a : ℕ) (v : Word) (fl : X.Flags) (p : ℕ)
  → SetsMem s (mkstate (xregs s) (writeMem (memory s) a v) fl p (xhalted s)) a v
sets-mem-x86 s a v fl p = record
  { at-addr  = read-write-hit (memory s) a v
  ; off-addr = λ a' ne → read-write-miss (memory s) a v a' ne
  ; mem-regs = λ _ → refl
  ; mem-halt = refl
  }

------------------------------------------------------------------------
-- D527: the compiler's register for an abstract one (`AbstractToX86.reg-for`)
-- IS its role's; a write to it sets that role.
------------------------------------------------------------------------
reg-for-areg : ∀ r → reg-for r ≡ RegRoles.areg x86-64-roles r
reg-for-areg Output = refl
reg-for-areg Input1 = refl
reg-for-areg (Gp _) = refl

sets-role-at : ∀ (s : X.State) (r : AbstractReg) (v : Word) (fl : X.Flags) (p : ℕ) → {Realised (role-of r)}
  → SetsRole s (mkstate (xwriteReg (xregs s) (reg-for r) v) (memory s) fl p (xhalted s)) (role-of r) v
sets-role-at s r v fl p {re} =
  subst (λ x → SetsRole s (mkstate (xwriteReg (xregs s) x v) (memory s) fl p (xhalted s)) (role-of r) v)
        (sym (reg-for-areg r)) (sets-role-x86 s (role-of r) v fl p {re})


-- The two combined shapes, realised the same way. `off-roles` reuses
-- `sets-role-x86` twice: a double register write is two single writes, and the state it lands in is the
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
