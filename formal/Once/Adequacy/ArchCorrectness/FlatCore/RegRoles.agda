-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.RegRoles
--
-- THE ROLE MAP (Plan 0.65 G1c, 2026-08-11).
--
-- The abstract machine has a fixed set of registers — Output, Input1 (plan
-- 0.135 retired Scratch and Count) — plus three the flat machine owns: the stack pointer, the
-- closure pointer and the heap frontier. `FlatCorrespondence` named x86-64's
-- physical registers for these **799 times**, and every one of those mentions
-- is a ROLE, not an x86 fact. This record is that observation, made a type.
--
-- WHY A RECORD OF NAMED ROLES rather than `Reg` + `sp-reg`. A `sp-reg`-only
-- parameterisation was the original guess; measuring showed it would leave 587
-- concrete register mentions behind, i.e. most of the module. The roles are
-- what the correspondence's fields are ABOUT — `rax-eq` is the claim that the
-- Output register agrees — so naming them is what lets the statements survive
-- a change of arch.
--
-- INDEXED BY A `Role` ENUM, not eight independent fields — and that is step 2
-- talking. Once the post-state is abstract, "a write to Output leaves Input1
-- alone" stops being free (it used to be `writeReg`/`readReg` reduction on two
-- distinct constructors) and has to be stated. Stated over eight fields it is
-- 28 inequalities; stated over a `Role` enum it is `ρ' ≢ ρ`, ONE premise, and
-- the arch discharges it by an eight-way case split where the constructors
-- make every case `refl` or absurd. The eight names below are DERIVED, so the
-- 120 sites G1c step 1 renamed did not have to move again.
--
-- THE CAVEAT G1c MEASURED IS NOW CLOSED (plan 0.66, 2026-08-17). x86-32 could
-- not fill this record injectively: eight GPRs, nine roles counting the frame
-- pointer, `Input2` and `Scratch` both `edx`. There was no LOCAL fix — `ebp` is
-- the live frame anchor, so reassigning it is a SIGSEGV, not a fix. The fix was
-- to delete the role: `Input2` had no producer on any arch, so it is RETIRED
-- (see `SMCore.AbstractReg`), and x86-32's seven realised roles fit its seven
-- available registers exactly. (Plan 0.135 retired `Scratch` and `Count` too,
-- leaving five roles.)
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.FlatCore.RegRoles where

open import Data.Nat.Base using (ℕ; _<_; _≤_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (Bool; true; T; _∧_)
open import Data.Nat.Properties using (<⇒≱; ≤ᵇ⇒≤; ≮⇒≥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Data.Empty using (⊥)
open import Once.CCC.Machine.SMCore using (AbstractReg; Output; Input1; Gp; sclob-ok)

data Role : Set where
  -- the flat machine's own three
  role-sp      : Role   -- stack pointer: IS the current frame's base (plan 0.61)
  role-clos    : Role   -- closure pointer, mirroring the flat `fclosure` (D097)
  role-heap    : Role   -- heap frontier, the bump allocator's top
  -- the abstract machine's registers
  role-out     : Role
  role-in1     : Role
  -- plan 0.159 R4 (D529, D530): the register file's `Gp i`
  role-gp      : ℕ → Role
  -- D818: the allocator record's word an arch keeps in a register (`RegRoles.hd-on`/`hd-word`; x86-64's `%r14`)
  role-hd      : Role

-- D527: the role an abstract register plays (the moves are generic in it)
role-of : AbstractReg → Role
role-of Output = role-out
role-of Input1 = role-in1
role-of (Gp i) = role-gp i

-- a general register's role is no other register's
role-of-gp : ∀ d i → role-of d ≡ role-gp i → d ≡ Gp i
role-of-gp Output i ()
role-of-gp Input1 i ()
role-of-gp (Gp j) i refl = refl

-- …and no register's role is the stack's or the closure's
sp≢role : ∀ d → ¬ (role-sp ≡ role-of d)
sp≢role Output ()
sp≢role Input1 ()
sp≢role (Gp _) ()

-- D818: …nor the record head's
hd≢role : ∀ d → ¬ (role-hd ≡ role-of d)
hd≢role Output ()
hd≢role Input1 ()
hd≢role (Gp _) ()

clos≢role : ∀ d → ¬ (role-clos ≡ role-of d)
clos≢role Output ()
clos≢role Input1 ()
clos≢role (Gp _) ()

-- Plan 0.166 step 5 B (D790): the roles a buffer SigOp's code may write besides `Output`, for a caller-saved
-- block of `n` registers (the arch's `sig-clob`, the frame semantics' `fs-sclob`): `Gp i` below `n`. Their bits
-- are cleared after the SigOp (D788), so its run (`SigOpFrame.ArithRun`, `ExternalMove.Saved`) keeps the rest only.
Clob : ℕ → Role → Set
Clob n (role-gp i) = i < n
Clob n role-sp     = ⊥
Clob n role-clos   = ⊥
Clob n role-heap   = ⊥
Clob n role-out    = ⊥
Clob n role-in1    = ⊥
Clob n role-hd     = ⊥

-- a bit still set after a buffer SigOp is above the block (`SMCore.sclob-ok`), so its role is not clobbered
and-true-l : ∀ a b → (a ∧ b) ≡ true → a ≡ true
and-true-l true _ _ = refl

above-block : ∀ {FS} (g : ℕ → Bool) i → sclob-ok {FS} g i ≡ true → ¬ Clob (FrameSemantics.fs-sclob FS) (role-gp i)
above-block {FS} g i ok lt =
  <⇒≱ lt (≤ᵇ⇒≤ (FrameSemantics.fs-sclob FS) i (subst T (sym (and-true-l _ (g i) ok)) tt))

-- a `Gp` a run must keep is at or above the block (`fs-sclob FS ≡ m`, the arch's `GpOrder.sclob`),
-- so it is one of the kept registers (`GpOrder.kept-at`)
outside-block : ∀ {n m} → n ≡ m → ∀ i → ¬ Clob n (role-gp i) → m ≤ i
outside-block e i nc = ≮⇒≥ (λ lt → nc (subst (i <_) (sym e) lt))

record RegRoles (Reg : Set) : Set where
  field
    reg-of : Role → Reg
    -- D530: how many `Gp`s the arch realises (`reg-of (role-gp i)` for
    -- `i < gp-k` are its allocatable registers, distinct from every other
    -- role's and each other's; a larger `i` maps somewhere, unrelated)
    gp-k   : ℕ
    -- D818: whether the arch keeps a word of the allocator record in a register (`reg-of role-hd`), and which
    hd-on   : Bool
    hd-word : ℕ
    -- D924: whether the arch keeps the flat closure in a register of its own at every step (`reg-of role-clos`); if not,
    -- the closure pointer lives in a scratch register from its save to the call only (`CompiledCorr.clos-at`)
    clos-on : Bool

  sp-reg      = reg-of role-sp
  clos-reg    = reg-of role-clos
  heap-reg    = reg-of role-heap
  out-reg     = reg-of role-out
  in1-reg     = reg-of role-in1
  hd-reg      = reg-of role-hd

  -- a role the arch realises: every fixed role (the closure's when `clos-on`), and `Gp i` below `gp-k`
  Realised : Role → Set
  Realised (role-gp i) = i < gp-k
  Realised role-sp     = ⊤
  Realised role-clos   = T clos-on
  Realised role-heap   = ⊤
  Realised role-out    = ⊤
  Realised role-in1    = ⊤
  Realised role-hd     = T hd-on

  -- the machine register an abstract one lives in
  areg : AbstractReg → Reg
  areg r = reg-of (role-of r)
