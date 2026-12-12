-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.FlatCorrespondence
--
-- riscv64's instance of `FlatCore.FlatCorrespondence` (plan 0.65 G1c step 4,
-- second instance) — and the one that shows the extraction was real.
--
-- `FlatCorr`, the 33 `sim-*` lemmas, the four post-state records and the
-- window/return-address machinery arrive by instantiation with NO change to
-- the core. What riscv64 supplies is what only its register file can say.
--
-- THE POINT, stated where it can be checked: **riscv64's `State` has FOUR
-- fields — regs, memory, pc, halted — and NO FLAGS.** A correspondence that
-- built states could not be shared with x86-64's five-field record; this one
-- never builds a state, so the difference shows up in exactly one place, the
-- realisers below, where x86-64 writes `mkstate … fl p …` and riscv64 writes
-- `mkstate … p …`. `sets-role-riscv64` takes no flags parameter because there
-- is no field to fill. That is plan 0.65's finding 2 discharged rather than
-- asserted.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Target.RiscV64.Syntax using (slot-size)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.Adequacy.ArchCorrectness.RiscV64.FlatCorrespondence
  (FS : FrameSemantics)
  (word-eq : frame-word FS ≡ slot-size)
  where

open import Data.Nat.Base using (ℕ; zero; suc; s≤s)
open import Relation.Binary.PropositionalEquality.Core using (refl; trans)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Empty using (⊥-elim)

import Once.CCC.Target.RiscV64.Semantics as R
open R using (mkstate) renaming (writeReg to rwriteReg)
open R.State using (memory) renaming (regs to rregs; halted to rhalted)
open import Once.Target.RiscV64.PhysReg using (Reg; ra; t0; t1; t2; a0)
open import Once.Adequacy.ArchCorrectness.RiscV64.RegRoles using (riscv64-roles)
open import Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
  using (RegRoles; Role; role-sp; role-clos; role-heap; role-out; role-in1; role-gp; role-of)
open import Once.CCC.Machine.SMCore using (AbstractReg; Output; Input1; Gp)
open import Once.CCC.Target.RiscV64.AbstractToRiscV using (reg-for)
open RegRoles riscv64-roles using (reg-of; Realised)

rreg : R.State → Reg → ℕ
rreg s r = R.readReg (R.State.regs s) r

import Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
module FlatCorrespondence = Once.Adequacy.ArchCorrectness.FlatCore.FlatCorrespondence
       FS slot-size word-eq Reg riscv64-roles R.State rreg memory rhalted R.heap-base
  using (chain-corr; FlatCorr; rec-cell; rec-cell-addr; sim-load-rec; sim-store-rec; sim-load-rec-dead; sim-store-rec-dead; mv-src-valid; rec-val-valid; RecDef;  start-view; sim-set-lim; Floor; Fresh; mkFloor; mkFresh; module Floor; module Fresh; module KeepsRoles; GapNext; HeapView; KeepsRoles; Memory; RetAddrs; Sets2Roles; SetsMem; SetsRole; SetsRoleMem; Word; corr-regs-agree; corr-store-gap; descend-view; enc-sv; extend-view; frames-of; haddr-offset; keep-all; lit-word; read-write-hit; read-write-miss; ret-agree-above; ret-agree-nothing; ret-head; ret-relk; ret-spill; ret-write-in-frame; sep; sim-addr-at; sim-alloc-heap; sim-call-frame; sim-lea-slot; sim-load-at; sim-load-code-addr; sim-load-const; sim-load-const-float; sim-load-slot; sim-load-tag; sim-load-reg; reg-eq; sim-out-nz;  sim-ret; sim-save-closure-reg; sim-store-at; sim-store-slot; sim-thunk; slots; stack-eq-cur; writeMem; gate-win; ret-write-in-window; sim-load-at-stack; sim-store-at-stack; stack-addr; stack-read; range-win; stack-arg-read; ValidReg; RegsReal; load-dst; load-src-valid; store-val-valid; store-at-valid; module FlatCorr; module HeapView; module SetsRole)
open FlatCorrespondence
open SetsRole using (at-role; off-role)

------------------------------------------------------------------------
-- riscv64 REALISES the four post-state records. Compare with x86-64's: the
-- proofs are the same shape and the STATE LITERAL is one field shorter,
-- because this machine has no flags. Nothing in the core noticed.
--
-- The 64-clause `off-role` is riscv64's own — it is a fact about THIS register
-- file, the same way `skip-law` is a fact about this instruction set.
------------------------------------------------------------------------
------------------------------------------------------------------------
-- THE LINK REGISTER IS NOT A ROLE (plan 0.65 G2, 2026-08-16), and this is the
-- honest price of that. `SetsRole.off-role` speaks only about the five ROLE
-- registers, so a step that writes one of them says nothing about `ra` — and
-- `ra` is where riscv64's `link-claim` reads. Mapping `role-link` onto an
-- existing role to get this free is NOT available: x86-64 has no link register,
-- and pointing `role-link` at `rsp` there makes `off-role`'s own disjointness
-- clauses false. So: five clauses, each `refl`, once.
ra-off-role : ∀ (s : R.State) (ρ : Role) (v : Word)
            → R.readReg (rwriteReg (rregs s) (reg-of ρ) v) ra ≡ R.readReg (rregs s) ra
ra-off-role s role-sp      v = refl
ra-off-role s role-clos    v = refl
ra-off-role s role-heap    v = refl
ra-off-role s role-out     v = refl
ra-off-role s role-in1     v = refl
ra-off-role s (role-gp zero) v = refl
ra-off-role s (role-gp (suc _)) v = refl

-- …and the MIRROR, which riscv64's `ret` needs: writing the LINK register
-- leaves every role register alone. Eight clauses again, and again each `refl`.
role-off-ra : ∀ (s : R.State) (ρ : Role) (w : Word)
            → R.readReg (rwriteReg (rregs s) ra w) (reg-of ρ) ≡ R.readReg (rregs s) (reg-of ρ)
role-off-ra s role-sp      w = refl
role-off-ra s role-clos    w = refl
role-off-ra s role-heap    w = refl
role-off-ra s role-out     w = refl
role-off-ra s role-in1     w = refl
role-off-ra s (role-gp zero) w = refl
role-off-ra s (role-gp (suc _)) w = refl

-- …and the same for `t1`, the call's CODE-POINTER scratch. `AbstractToRiscV`
-- picks `t1` and not `t0` precisely because `t0` IS a role (Input1) that the
-- callee reads; this lemma is that choice made checkable.
role-off-t1 : ∀ (s : R.State) (ρ : Role) (w : Word)
            → R.readReg (rwriteReg (rregs s) t1 w) (reg-of ρ) ≡ R.readReg (rregs s) (reg-of ρ)
role-off-t1 s role-sp      w = refl
role-off-t1 s role-clos    w = refl
role-off-t1 s role-heap    w = refl
role-off-t1 s role-out     w = refl
role-off-t1 s role-in1     w = refl
role-off-t1 s (role-gp zero) w = refl
role-off-t1 s (role-gp (suc _)) w = refl

-- Plan 0.123 A.4: the room check writes `t1`, which no role holds (twice:
-- the immediate, then the sum); every role's register, memory and the halt
-- flag are as they were.
keeps-t1-riscv64 : ∀ (s : R.State) (v w : Word) (p : ℕ)
  → KeepsRoles s (mkstate (rwriteReg (rwriteReg (rregs s) t1 v) t1 w) (memory s) p (rhalted s))
keeps-t1-riscv64 s v w p = record { kr-role = kr ; kr-mem = refl ; kr-halt = refl }
  where
    kr : ∀ ρ → {Realised ρ} → R.readReg (rwriteReg (rwriteReg (rregs s) t1 v) t1 w) (reg-of ρ) ≡ rreg s (reg-of ρ)
    kr role-sp      = refl
    kr role-clos    = refl
    kr role-heap    = refl
    kr role-out     = refl
    kr role-in1     = refl
    kr (role-gp zero)    = refl
    kr (role-gp (suc _)) = refl

-- D378: the room check computes the room in `t1` and the need in `t2`, neither
-- a role's.
keeps-t1-t2-riscv64 : ∀ (s : R.State) (v w : Word) (p : ℕ)
  → KeepsRoles s (mkstate (rwriteReg (rwriteReg (rregs s) t1 v) t2 w) (memory s) p (rhalted s))
keeps-t1-t2-riscv64 s v w p = record { kr-role = kr ; kr-mem = refl ; kr-halt = refl }
  where
    kr : ∀ ρ → {Realised ρ} → R.readReg (rwriteReg (rwriteReg (rregs s) t1 v) t2 w) (reg-of ρ) ≡ rreg s (reg-of ρ)
    kr role-sp      = refl
    kr role-clos    = refl
    kr role-heap    = refl
    kr role-out     = refl
    kr role-in1     = refl
    kr (role-gp zero)    = refl
    kr (role-gp (suc _)) = refl

-- D488: the start computes the stack limit in `t2`, no role's (twice: the
-- reserved stack's size, then the limit).
keeps-t2-riscv64 : ∀ (s : R.State) (v w : Word) (p : ℕ)
  → KeepsRoles s (mkstate (rwriteReg (rwriteReg (rregs s) t2 v) t2 w) (memory s) p (rhalted s))
keeps-t2-riscv64 s v w p = record { kr-role = kr ; kr-mem = refl ; kr-halt = refl }
  where
    kr : ∀ ρ → {Realised ρ} → R.readReg (rwriteReg (rwriteReg (rregs s) t2 v) t2 w) (reg-of ρ) ≡ rreg s (reg-of ρ)
    kr role-sp      = refl
    kr role-clos    = refl
    kr role-heap    = refl
    kr role-out     = refl
    kr role-in1     = refl
    kr (role-gp zero)    = refl
    kr (role-gp (suc _)) = refl

-- D472: a record access puts the record's symbol (its address) in `t1` (no role's) first;
-- the load then sets Output, the store writes memory — roles as one write.
sets-out-t1-riscv64 : ∀ (s : R.State) (a w : Word) (p : ℕ)
  → SetsRole s (mkstate (rwriteReg (rwriteReg (rregs s) t1 a) a0 w) (memory s) p (rhalted s)) role-out w
sets-out-t1-riscv64 s a w p = record
  { at-role = refl ; off-role = off ; keeps-mem = refl ; keeps-halt = refl }
  where
    off : ∀ ρ' → {Realised ρ'} → ¬ (ρ' ≡ role-out)
        → R.readReg (rwriteReg (rwriteReg (rregs s) t1 a) a0 w) (reg-of ρ') ≡ R.readReg (rregs s) (reg-of ρ')
    off role-sp   _ = refl
    off role-clos _ = refl
    off role-heap _ = refl
    off role-out  ne = ⊥-elim (ne refl)
    off role-in1  _ = refl
    off (role-gp zero) _    = refl
    off (role-gp (suc _)) _ = refl

sets-mem-t1-riscv64 : ∀ (s : R.State) (a : Word) (ad : ℕ) (v : Word) (p : ℕ)
  → SetsMem s (mkstate (rwriteReg (rregs s) t1 a) (writeMem (memory s) ad v) p (rhalted s)) ad v
sets-mem-t1-riscv64 s a ad v p = record
  { at-addr  = read-write-hit (memory s) ad v
  ; off-addr = λ a' ne → read-write-miss (memory s) ad v a' ne
  ; mem-regs = regs-eq
  ; mem-halt = refl
  }
  where
    regs-eq : ∀ ρ → R.readReg (rwriteReg (rregs s) t1 a) (reg-of ρ) ≡ R.readReg (rregs s) (reg-of ρ)
    regs-eq role-sp   = refl
    regs-eq role-clos = refl
    regs-eq role-heap = refl
    regs-eq role-out  = refl
    regs-eq role-in1  = refl
    regs-eq (role-gp zero) = refl
    regs-eq (role-gp (suc _)) = refl

sets-role-riscv64 : ∀ (s : R.State) (ρ : Role) (v : Word) (p : ℕ) → {Realised ρ}
  → SetsRole s (mkstate (rwriteReg (rregs s) (reg-of ρ) v) (memory s) p (rhalted s)) ρ v
sets-role-riscv64 s ρ v p {re} = record
  { at-role = at ρ ; off-role = off ρ re ; keeps-mem = refl ; keeps-halt = refl }
  where
    at : ∀ ρ₀ → R.readReg (rwriteReg (rregs s) (reg-of ρ₀) v) (reg-of ρ₀) ≡ v
    at role-sp = refl
    at role-clos = refl
    at role-heap = refl
    at role-out = refl
    at role-in1 = refl
    at (role-gp zero) = refl
    at (role-gp (suc _)) = refl

    off : ∀ ρ₀ → Realised ρ₀ → ∀ ρ' → {Realised ρ'} → ¬ (ρ' ≡ ρ₀)
        → R.readReg (rwriteReg (rregs s) (reg-of ρ₀) v) (reg-of ρ')
          ≡ R.readReg (rregs s) (reg-of ρ')
    off role-sp _      role-sp      ne = ⊥-elim (ne refl)
    off role-sp _      role-clos    _  = refl
    off role-sp _      role-heap    _  = refl
    off role-sp _      role-out     _  = refl
    off role-sp _      role-in1     _  = refl
    off role-clos _    role-sp      _  = refl
    off role-clos _    role-clos    ne = ⊥-elim (ne refl)
    off role-clos _    role-heap    _  = refl
    off role-clos _    role-out     _  = refl
    off role-clos _    role-in1     _  = refl
    off role-heap _    role-sp      _  = refl
    off role-heap _    role-clos    _  = refl
    off role-heap _    role-heap    ne = ⊥-elim (ne refl)
    off role-heap _    role-out     _  = refl
    off role-heap _    role-in1     _  = refl
    off role-out _     role-sp      _  = refl
    off role-out _     role-clos    _  = refl
    off role-out _     role-heap    _  = refl
    off role-out _     role-out     ne = ⊥-elim (ne refl)
    off role-out _     role-in1     _  = refl
    off role-in1 _     role-sp      _  = refl
    off role-in1 _     role-clos    _  = refl
    off role-in1 _     role-heap    _  = refl
    off role-in1 _     role-out     _  = refl
    off role-in1 _     role-in1     ne = ⊥-elim (ne refl)
    off role-sp _ (role-gp zero) _ = refl
    off role-sp _ (role-gp (suc _)) _ = refl
    off (role-gp zero) _ role-sp _ = refl
    off (role-gp (suc _)) _ role-sp _ = refl
    off role-clos _ (role-gp zero) _ = refl
    off role-clos _ (role-gp (suc _)) _ = refl
    off (role-gp zero) _ role-clos _ = refl
    off (role-gp (suc _)) _ role-clos _ = refl
    off role-heap _ (role-gp zero) _ = refl
    off role-heap _ (role-gp (suc _)) _ = refl
    off (role-gp zero) _ role-heap _ = refl
    off (role-gp (suc _)) _ role-heap _ = refl
    off role-out _ (role-gp zero) _ = refl
    off role-out _ (role-gp (suc _)) _ = refl
    off (role-gp zero) _ role-out _ = refl
    off (role-gp (suc _)) _ role-out _ = refl
    off role-in1 _ (role-gp zero) _ = refl
    off role-in1 _ (role-gp (suc _)) _ = refl
    off (role-gp zero) _ role-in1 _ = refl
    off (role-gp (suc _)) _ role-in1 _ = refl
    off (role-gp zero) _ (role-gp zero) ne = ⊥-elim (ne refl)
    off (role-gp zero) _ (role-gp (suc zero)) _ = refl
    off (role-gp zero) _ (role-gp (suc (suc _))) {s≤s (s≤s ())} _
    off (role-gp (suc zero)) _ (role-gp zero) _ = refl
    off (role-gp (suc zero)) _ (role-gp (suc zero)) ne = ⊥-elim (ne refl)
    off (role-gp (suc zero)) _ (role-gp (suc (suc _))) {s≤s (s≤s ())} _
    off (role-gp (suc (suc _))) (s≤s (s≤s ())) _ _

------------------------------------------------------------------------
-- D527: the compiler's register for an abstract one (`AbstractToRiscV.reg-for`)
-- IS its role's; a write to it sets that role (after `t1`, for a record word);
-- `t1` is no role's.
------------------------------------------------------------------------
reg-for-areg : ∀ r → reg-for r ≡ RegRoles.areg riscv64-roles r
reg-for-areg Output = refl
reg-for-areg Input1 = refl
reg-for-areg (Gp zero)    = refl
reg-for-areg (Gp (suc _)) = refl

sets-role-at : ∀ (s : R.State) (r : AbstractReg) (v : Word) (p : ℕ) → {Realised (role-of r)}
  → SetsRole s (mkstate (rwriteReg (rregs s) (reg-for r) v) (memory s) p (rhalted s)) (role-of r) v
sets-role-at s Output v p = sets-role-riscv64 s role-out v p
sets-role-at s Input1 v p = sets-role-riscv64 s role-in1 v p
sets-role-at s (Gp zero) v p {re} = sets-role-riscv64 s (role-gp zero) v p {re}
sets-role-at s (Gp (suc i)) v p {re} = sets-role-riscv64 s (role-gp (suc i)) v p {re}

gp-after-t1 : ∀ (s : R.State) (ρ : Role) (a w : Word) (p : ℕ) → {Realised ρ}
  → SetsRole s (mkstate (rwriteReg (rwriteReg (rregs s) t1 a) (reg-of ρ) w) (memory s) p (rhalted s)) ρ w
gp-after-t1 s ρ a w p {re} = record
  { at-role = SetsRole.at-role S
  ; off-role = λ ρ′ {r′} ne → trans (SetsRole.off-role S ρ′ {r′} ne) (role-off-t1 s ρ′ a)
  ; keeps-mem = refl ; keeps-halt = refl }
  where S = sets-role-riscv64 (mkstate (rwriteReg (rregs s) t1 a) (memory s) p (rhalted s)) ρ w p {re}

sets-out-t1-at : ∀ (s : R.State) (r : AbstractReg) (a w : Word) (p : ℕ) → {Realised (role-of r)}
  → SetsRole s (mkstate (rwriteReg (rwriteReg (rregs s) t1 a) (reg-for r) w) (memory s) p (rhalted s)) (role-of r) w
sets-out-t1-at s Output a w p = sets-out-t1-riscv64 s a w p
-- D637: a register after `t1`: the register's write over the `t1` write's state, then `t1` no role's
sets-out-t1-at s (Gp zero) a w p {re} = gp-after-t1 s (role-gp zero) a w p {re}
sets-out-t1-at s (Gp (suc i)) a w p {re} = gp-after-t1 s (role-gp (suc i)) a w p {re}
sets-out-t1-at s Input1 a w p = record
  { at-role = refl ; off-role = off ; keeps-mem = refl ; keeps-halt = refl }
  where
    off : ∀ ρ' → {Realised ρ'} → ¬ (ρ' ≡ role-in1)
        → R.readReg (rwriteReg (rwriteReg (rregs s) t1 a) t0 w) (reg-of ρ') ≡ R.readReg (rregs s) (reg-of ρ')
    off role-sp   _ = refl
    off role-clos _ = refl
    off role-heap _ = refl
    off role-out  _ = refl
    off role-in1  ne = ⊥-elim (ne refl)
    off (role-gp zero) _    = refl
    off (role-gp (suc _)) _ = refl

t1-miss : ∀ rs (r : AbstractReg) a → R.readReg (rwriteReg rs t1 a) (reg-for r) ≡ R.readReg rs (reg-for r)
t1-miss rs Output a = refl
t1-miss rs Input1 a = refl
t1-miss rs (Gp zero) a = refl
t1-miss rs (Gp (suc _)) a = refl


sets-mem-riscv64 : ∀ (s : R.State) (a : ℕ) (v : Word) (p : ℕ)
  → SetsMem s (mkstate (rregs s) (writeMem (memory s) a v) p (rhalted s)) a v
sets-mem-riscv64 s a v p = record
  { at-addr  = read-write-hit (memory s) a v
  ; off-addr = λ a' ne → read-write-miss (memory s) a v a' ne
  ; mem-regs = λ _ → refl
  ; mem-halt = refl
  }

sets-role-mem-riscv64 : ∀ (s : R.State) (ρ : Role) (v : Word) (a : ℕ) (mv : Word) (p : ℕ) → {Realised ρ}
  → SetsRoleMem s (mkstate (rwriteReg (rregs s) (reg-of ρ) v)
                           (writeMem (memory s) a mv) p (rhalted s)) ρ v a mv
sets-role-mem-riscv64 s ρ v a mv p {re} = record
  { rm-at-role  = at-role (sets-role-riscv64 s ρ v p {re})
  ; rm-off-role = off-role (sets-role-riscv64 s ρ v p {re})
  ; rm-at-addr  = read-write-hit (memory s) a mv
  ; rm-off-addr = λ a' ne → read-write-miss (memory s) a mv a' ne
  ; rm-halt     = refl
  }

sets-2roles-riscv64 : ∀ (s : R.State) (ρ₁ ρ₂ : Role) (v₁ v₂ : Word) (p : ℕ) → {Realised ρ₁} → {Realised ρ₂}
  → ¬ (ρ₁ ≡ ρ₂)
  → Sets2Roles s (mkstate (rwriteReg (rwriteReg (rregs s) (reg-of ρ₁) v₁) (reg-of ρ₂) v₂)
                          (memory s) p (rhalted s)) ρ₁ ρ₂ v₁ v₂
sets-2roles-riscv64 s ρ₁ ρ₂ v₁ v₂ p {re₁} {re₂} ne = record
  { at-role₁ = trans (off-role (sets-role-riscv64 s' ρ₂ v₂ p {re₂}) ρ₁ {re₁} ne)
                     (at-role (sets-role-riscv64 s ρ₁ v₁ p {re₁}))
  ; at-role₂ = at-role (sets-role-riscv64 s' ρ₂ v₂ p {re₂})
  ; off-roles = λ ρ {re} ne₁ ne₂ →
      trans (off-role (sets-role-riscv64 s' ρ₂ v₂ p {re₂}) ρ {re} ne₂)
            (off-role (sets-role-riscv64 s ρ₁ v₁ p {re₁}) ρ {re} ne₁)
  ; keeps-mem₂ = refl ; keeps-halt₂ = refl
  }
  where
    s' : R.State
    s' = mkstate (rwriteReg (rregs s) (reg-of ρ₁) v₁) (memory s) p (rhalted s)
