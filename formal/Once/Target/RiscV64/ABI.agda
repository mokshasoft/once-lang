-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Target.RiscV64.ABI — riscv64's calling convention at an external call
-- (`Once.Spec.ABI.Convention`, plan 0.111 S1, D767).
--
-- RISC-V LP64's integer registers, by D767's placement: the argument in `a0`,
-- the answer's destination in `a1`, the answer in `a0`. Callee-saved: `s0`–`s11`
-- and `sp`; `gp` and `tp` are not allocatable and are kept as well. The
-- callee may use 64 words (512 bytes) below `sp` at the call, and `sp` is
-- 16-byte aligned there (2 words). (LP64 without D: no FP state, as the model
-- has none; `fs0`–`fs11` join `others` when it does.)
--
-- The convention is over the WHOLE integer file (`GPR`); the model's register
-- file (`PhysReg.Reg`) is a part of it, embedded by `fromPhys` (`fp` is `s0`).
-- The registers the model lacks (`gp tp s5`–`s11 t5 t6`) are never written by
-- compiled code; that a real stub keeps `gp tp s5`–`s11` is checked by the stub
-- sweep (plan 0.111 S2), not by the model.
------------------------------------------------------------------------

module Once.Target.RiscV64.ABI where

open import Data.List using ([]; _∷_; head; drop)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.ABI using (Convention)
import Once.Target.RiscV64.PhysReg as P

-- the integer registers, by their ABI names
data GPR : Set where
  zero ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : GPR

-- an index per register and its left inverse (D793): `Once.Target.RegIndex` decides
-- equality and membership by them, so facts about the convention's lists are computed
gprIx : GPR → ℕ
gprIx zero = 0
gprIx ra   = 1
gprIx sp   = 2
gprIx gp   = 3
gprIx tp   = 4
gprIx t0   = 5
gprIx t1   = 6
gprIx t2   = 7
gprIx s0   = 8
gprIx s1   = 9
gprIx a0   = 10
gprIx a1   = 11
gprIx a2   = 12
gprIx a3   = 13
gprIx a4   = 14
gprIx a5   = 15
gprIx a6   = 16
gprIx a7   = 17
gprIx s2   = 18
gprIx s3   = 19
gprIx s4   = 20
gprIx s5   = 21
gprIx s6   = 22
gprIx s7   = 23
gprIx s8   = 24
gprIx s9   = 25
gprIx s10  = 26
gprIx s11  = 27
gprIx t3   = 28
gprIx t4   = 29
gprIx t5   = 30
gprIx t6   = 31

fromGprIx : ℕ → Maybe GPR
fromGprIx n = head (drop n (zero ∷ ra ∷ sp ∷ gp ∷ tp ∷ t0 ∷ t1 ∷ t2 ∷ s0 ∷ s1 ∷ a0 ∷ a1 ∷ a2 ∷ a3 ∷ a4 ∷ a5 ∷ a6 ∷ a7 ∷ s2 ∷ s3 ∷ s4 ∷ s5 ∷ s6 ∷ s7 ∷ s8 ∷ s9 ∷ s10 ∷ s11 ∷ t3 ∷ t4 ∷ t5 ∷ t6 ∷ []))

gprIx-from : ∀ g → fromGprIx (gprIx g) ≡ just g
gprIx-from zero = refl
gprIx-from ra   = refl
gprIx-from sp   = refl
gprIx-from gp   = refl
gprIx-from tp   = refl
gprIx-from t0   = refl
gprIx-from t1   = refl
gprIx-from t2   = refl
gprIx-from s0   = refl
gprIx-from s1   = refl
gprIx-from a0   = refl
gprIx-from a1   = refl
gprIx-from a2   = refl
gprIx-from a3   = refl
gprIx-from a4   = refl
gprIx-from a5   = refl
gprIx-from a6   = refl
gprIx-from a7   = refl
gprIx-from s2   = refl
gprIx-from s3   = refl
gprIx-from s4   = refl
gprIx-from s5   = refl
gprIx-from s6   = refl
gprIx-from s7   = refl
gprIx-from s8   = refl
gprIx-from s9   = refl
gprIx-from s10  = refl
gprIx-from s11  = refl
gprIx-from t3   = refl
gprIx-from t4   = refl
gprIx-from t5   = refl
gprIx-from t6   = refl

-- the model's registers among them
fromPhys : P.Reg → GPR
fromPhys P.zero = zero
fromPhys P.ra   = ra
fromPhys P.sp   = sp
fromPhys P.fp   = s0
fromPhys P.a0   = a0
fromPhys P.a1   = a1
fromPhys P.a2   = a2
fromPhys P.a3   = a3
fromPhys P.a4   = a4
fromPhys P.a5   = a5
fromPhys P.a6   = a6
fromPhys P.a7   = a7
fromPhys P.s1   = s1
fromPhys P.s2   = s2
fromPhys P.s3   = s3
fromPhys P.s4   = s4
fromPhys P.t0   = t0
fromPhys P.t1   = t1
fromPhys P.t2   = t2
fromPhys P.t3   = t3
fromPhys P.t4   = t4

lp64-riscv64 : Convention GPR
lp64-riscv64 = record
  { word-bytes     = 8
  ; arg            = a0
  ; dst            = a1
  ; ret            = a0
  ; sp             = sp
  ; others         = gp ∷ tp ∷ s0 ∷ s1 ∷ s2 ∷ s3 ∷ s4 ∷ s5 ∷ s6 ∷ s7 ∷ s8 ∷ s9 ∷ s10 ∷ s11 ∷ []
  ; stack-words    = 64
  ; sp-align-words = 2
  }
