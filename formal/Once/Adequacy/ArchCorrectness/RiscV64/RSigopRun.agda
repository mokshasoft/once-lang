-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.RiscV64.RSigopRun — D643 (plan 0.159): riscv64's machine as the
-- three-address run proof reads it (`ThreeAddrRun.ThreeAddrSem`). This module gives the registers
-- (`readReg` after `writeReg`, a write to a register other than `zero`: `Dst`), a run of a list of
-- instructions at the pc (`StepsAt`), and `add`/`sub`/`mul` (D762)/`addi`/`li`/`mv`. `subN` is `addi` of the
-- negated literal, which is `⊖` (`sub-imm`). ★ `riscv64-chain`: `ThreeAddrRun.Run`'s `chain-run` at
-- riscv64.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.RiscV64.RSigopRun where

import Data.Nat as ℕ
open import Data.Nat using (ℕ; suc; _+_; _∸_)
open import Data.Nat.Properties using (+-assoc; +-identityʳ)
import Data.Nat.DivMod
open import Data.Integer.Base using (+_; -_)
open import Data.Bool using (true; false; if_then_else_; T)
open import Data.Unit.Base using (⊤; tt)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String using (String)
import Data.String
import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; sym; trans; subst)
import Once.Spec.Word as OnceWord
open import Once.Target.RiscV64.PhysReg
  using (Reg; zero; ra; sp; fp; a0; a1; a2; a3; a4; a5; a6; a7; s1; s2; s3; s4; t0; t1; t2; t3; t4; showReg)
open import Once.CCC.Target.RiscV64.Syntax
open import Once.CCC.Target.RiscV64.Semantics
open State
open import Once.Adequacy.ArchCorrectness.RiscV64.StepLemmas using (fetch-exec)
open import Once.CCC.Target.RiscV64.RegSigop using (eqR; arch)
open import Once.Arith.Machine.ThreeAddrRun using (ThreeAddrSem; module Run)

module W64 = OnceWord.Width 64

------------------------------------------------------------------------
-- the registers

eqR-refl : ∀ a → eqR a a ≡ true
eqR-refl zero = refl
eqR-refl ra = refl
eqR-refl sp = refl
eqR-refl fp = refl
eqR-refl a0 = refl
eqR-refl a1 = refl
eqR-refl a2 = refl
eqR-refl a3 = refl
eqR-refl a4 = refl
eqR-refl a5 = refl
eqR-refl a6 = refl
eqR-refl a7 = refl
eqR-refl s1 = refl
eqR-refl s2 = refl
eqR-refl s3 = refl
eqR-refl s4 = refl
eqR-refl t0 = refl
eqR-refl t1 = refl
eqR-refl t2 = refl
eqR-refl t3 = refl
eqR-refl t4 = refl

-- a register read after a write to one but `zero`
rw : ∀ rf t v r → eqR t zero ≡ false → readReg (writeReg rf t v) r ≡ (if eqR r t then v else readReg rf r)
rw rf zero v r ()
rw rf ra v zero _ = refl
rw rf ra v ra _ = refl
rw rf ra v sp _ = refl
rw rf ra v fp _ = refl
rw rf ra v a0 _ = refl
rw rf ra v a1 _ = refl
rw rf ra v a2 _ = refl
rw rf ra v a3 _ = refl
rw rf ra v a4 _ = refl
rw rf ra v a5 _ = refl
rw rf ra v a6 _ = refl
rw rf ra v a7 _ = refl
rw rf ra v s1 _ = refl
rw rf ra v s2 _ = refl
rw rf ra v s3 _ = refl
rw rf ra v s4 _ = refl
rw rf ra v t0 _ = refl
rw rf ra v t1 _ = refl
rw rf ra v t2 _ = refl
rw rf ra v t3 _ = refl
rw rf ra v t4 _ = refl
rw rf sp v zero _ = refl
rw rf sp v ra _ = refl
rw rf sp v sp _ = refl
rw rf sp v fp _ = refl
rw rf sp v a0 _ = refl
rw rf sp v a1 _ = refl
rw rf sp v a2 _ = refl
rw rf sp v a3 _ = refl
rw rf sp v a4 _ = refl
rw rf sp v a5 _ = refl
rw rf sp v a6 _ = refl
rw rf sp v a7 _ = refl
rw rf sp v s1 _ = refl
rw rf sp v s2 _ = refl
rw rf sp v s3 _ = refl
rw rf sp v s4 _ = refl
rw rf sp v t0 _ = refl
rw rf sp v t1 _ = refl
rw rf sp v t2 _ = refl
rw rf sp v t3 _ = refl
rw rf sp v t4 _ = refl
rw rf fp v zero _ = refl
rw rf fp v ra _ = refl
rw rf fp v sp _ = refl
rw rf fp v fp _ = refl
rw rf fp v a0 _ = refl
rw rf fp v a1 _ = refl
rw rf fp v a2 _ = refl
rw rf fp v a3 _ = refl
rw rf fp v a4 _ = refl
rw rf fp v a5 _ = refl
rw rf fp v a6 _ = refl
rw rf fp v a7 _ = refl
rw rf fp v s1 _ = refl
rw rf fp v s2 _ = refl
rw rf fp v s3 _ = refl
rw rf fp v s4 _ = refl
rw rf fp v t0 _ = refl
rw rf fp v t1 _ = refl
rw rf fp v t2 _ = refl
rw rf fp v t3 _ = refl
rw rf fp v t4 _ = refl
rw rf a0 v zero _ = refl
rw rf a0 v ra _ = refl
rw rf a0 v sp _ = refl
rw rf a0 v fp _ = refl
rw rf a0 v a0 _ = refl
rw rf a0 v a1 _ = refl
rw rf a0 v a2 _ = refl
rw rf a0 v a3 _ = refl
rw rf a0 v a4 _ = refl
rw rf a0 v a5 _ = refl
rw rf a0 v a6 _ = refl
rw rf a0 v a7 _ = refl
rw rf a0 v s1 _ = refl
rw rf a0 v s2 _ = refl
rw rf a0 v s3 _ = refl
rw rf a0 v s4 _ = refl
rw rf a0 v t0 _ = refl
rw rf a0 v t1 _ = refl
rw rf a0 v t2 _ = refl
rw rf a0 v t3 _ = refl
rw rf a0 v t4 _ = refl
rw rf a1 v zero _ = refl
rw rf a1 v ra _ = refl
rw rf a1 v sp _ = refl
rw rf a1 v fp _ = refl
rw rf a1 v a0 _ = refl
rw rf a1 v a1 _ = refl
rw rf a1 v a2 _ = refl
rw rf a1 v a3 _ = refl
rw rf a1 v a4 _ = refl
rw rf a1 v a5 _ = refl
rw rf a1 v a6 _ = refl
rw rf a1 v a7 _ = refl
rw rf a1 v s1 _ = refl
rw rf a1 v s2 _ = refl
rw rf a1 v s3 _ = refl
rw rf a1 v s4 _ = refl
rw rf a1 v t0 _ = refl
rw rf a1 v t1 _ = refl
rw rf a1 v t2 _ = refl
rw rf a1 v t3 _ = refl
rw rf a1 v t4 _ = refl
rw rf a2 v zero _ = refl
rw rf a2 v ra _ = refl
rw rf a2 v sp _ = refl
rw rf a2 v fp _ = refl
rw rf a2 v a0 _ = refl
rw rf a2 v a1 _ = refl
rw rf a2 v a2 _ = refl
rw rf a2 v a3 _ = refl
rw rf a2 v a4 _ = refl
rw rf a2 v a5 _ = refl
rw rf a2 v a6 _ = refl
rw rf a2 v a7 _ = refl
rw rf a2 v s1 _ = refl
rw rf a2 v s2 _ = refl
rw rf a2 v s3 _ = refl
rw rf a2 v s4 _ = refl
rw rf a2 v t0 _ = refl
rw rf a2 v t1 _ = refl
rw rf a2 v t2 _ = refl
rw rf a2 v t3 _ = refl
rw rf a2 v t4 _ = refl
rw rf a3 v zero _ = refl
rw rf a3 v ra _ = refl
rw rf a3 v sp _ = refl
rw rf a3 v fp _ = refl
rw rf a3 v a0 _ = refl
rw rf a3 v a1 _ = refl
rw rf a3 v a2 _ = refl
rw rf a3 v a3 _ = refl
rw rf a3 v a4 _ = refl
rw rf a3 v a5 _ = refl
rw rf a3 v a6 _ = refl
rw rf a3 v a7 _ = refl
rw rf a3 v s1 _ = refl
rw rf a3 v s2 _ = refl
rw rf a3 v s3 _ = refl
rw rf a3 v s4 _ = refl
rw rf a3 v t0 _ = refl
rw rf a3 v t1 _ = refl
rw rf a3 v t2 _ = refl
rw rf a3 v t3 _ = refl
rw rf a3 v t4 _ = refl
rw rf a4 v zero _ = refl
rw rf a4 v ra _ = refl
rw rf a4 v sp _ = refl
rw rf a4 v fp _ = refl
rw rf a4 v a0 _ = refl
rw rf a4 v a1 _ = refl
rw rf a4 v a2 _ = refl
rw rf a4 v a3 _ = refl
rw rf a4 v a4 _ = refl
rw rf a4 v a5 _ = refl
rw rf a4 v a6 _ = refl
rw rf a4 v a7 _ = refl
rw rf a4 v s1 _ = refl
rw rf a4 v s2 _ = refl
rw rf a4 v s3 _ = refl
rw rf a4 v s4 _ = refl
rw rf a4 v t0 _ = refl
rw rf a4 v t1 _ = refl
rw rf a4 v t2 _ = refl
rw rf a4 v t3 _ = refl
rw rf a4 v t4 _ = refl
rw rf a5 v zero _ = refl
rw rf a5 v ra _ = refl
rw rf a5 v sp _ = refl
rw rf a5 v fp _ = refl
rw rf a5 v a0 _ = refl
rw rf a5 v a1 _ = refl
rw rf a5 v a2 _ = refl
rw rf a5 v a3 _ = refl
rw rf a5 v a4 _ = refl
rw rf a5 v a5 _ = refl
rw rf a5 v a6 _ = refl
rw rf a5 v a7 _ = refl
rw rf a5 v s1 _ = refl
rw rf a5 v s2 _ = refl
rw rf a5 v s3 _ = refl
rw rf a5 v s4 _ = refl
rw rf a5 v t0 _ = refl
rw rf a5 v t1 _ = refl
rw rf a5 v t2 _ = refl
rw rf a5 v t3 _ = refl
rw rf a5 v t4 _ = refl
rw rf a6 v zero _ = refl
rw rf a6 v ra _ = refl
rw rf a6 v sp _ = refl
rw rf a6 v fp _ = refl
rw rf a6 v a0 _ = refl
rw rf a6 v a1 _ = refl
rw rf a6 v a2 _ = refl
rw rf a6 v a3 _ = refl
rw rf a6 v a4 _ = refl
rw rf a6 v a5 _ = refl
rw rf a6 v a6 _ = refl
rw rf a6 v a7 _ = refl
rw rf a6 v s1 _ = refl
rw rf a6 v s2 _ = refl
rw rf a6 v s3 _ = refl
rw rf a6 v s4 _ = refl
rw rf a6 v t0 _ = refl
rw rf a6 v t1 _ = refl
rw rf a6 v t2 _ = refl
rw rf a6 v t3 _ = refl
rw rf a6 v t4 _ = refl
rw rf a7 v zero _ = refl
rw rf a7 v ra _ = refl
rw rf a7 v sp _ = refl
rw rf a7 v fp _ = refl
rw rf a7 v a0 _ = refl
rw rf a7 v a1 _ = refl
rw rf a7 v a2 _ = refl
rw rf a7 v a3 _ = refl
rw rf a7 v a4 _ = refl
rw rf a7 v a5 _ = refl
rw rf a7 v a6 _ = refl
rw rf a7 v a7 _ = refl
rw rf a7 v s1 _ = refl
rw rf a7 v s2 _ = refl
rw rf a7 v s3 _ = refl
rw rf a7 v s4 _ = refl
rw rf a7 v t0 _ = refl
rw rf a7 v t1 _ = refl
rw rf a7 v t2 _ = refl
rw rf a7 v t3 _ = refl
rw rf a7 v t4 _ = refl
rw rf s1 v zero _ = refl
rw rf s1 v ra _ = refl
rw rf s1 v sp _ = refl
rw rf s1 v fp _ = refl
rw rf s1 v a0 _ = refl
rw rf s1 v a1 _ = refl
rw rf s1 v a2 _ = refl
rw rf s1 v a3 _ = refl
rw rf s1 v a4 _ = refl
rw rf s1 v a5 _ = refl
rw rf s1 v a6 _ = refl
rw rf s1 v a7 _ = refl
rw rf s1 v s1 _ = refl
rw rf s1 v s2 _ = refl
rw rf s1 v s3 _ = refl
rw rf s1 v s4 _ = refl
rw rf s1 v t0 _ = refl
rw rf s1 v t1 _ = refl
rw rf s1 v t2 _ = refl
rw rf s1 v t3 _ = refl
rw rf s1 v t4 _ = refl
rw rf s2 v zero _ = refl
rw rf s2 v ra _ = refl
rw rf s2 v sp _ = refl
rw rf s2 v fp _ = refl
rw rf s2 v a0 _ = refl
rw rf s2 v a1 _ = refl
rw rf s2 v a2 _ = refl
rw rf s2 v a3 _ = refl
rw rf s2 v a4 _ = refl
rw rf s2 v a5 _ = refl
rw rf s2 v a6 _ = refl
rw rf s2 v a7 _ = refl
rw rf s2 v s1 _ = refl
rw rf s2 v s2 _ = refl
rw rf s2 v s3 _ = refl
rw rf s2 v s4 _ = refl
rw rf s2 v t0 _ = refl
rw rf s2 v t1 _ = refl
rw rf s2 v t2 _ = refl
rw rf s2 v t3 _ = refl
rw rf s2 v t4 _ = refl
rw rf s3 v zero _ = refl
rw rf s3 v ra _ = refl
rw rf s3 v sp _ = refl
rw rf s3 v fp _ = refl
rw rf s3 v a0 _ = refl
rw rf s3 v a1 _ = refl
rw rf s3 v a2 _ = refl
rw rf s3 v a3 _ = refl
rw rf s3 v a4 _ = refl
rw rf s3 v a5 _ = refl
rw rf s3 v a6 _ = refl
rw rf s3 v a7 _ = refl
rw rf s3 v s1 _ = refl
rw rf s3 v s2 _ = refl
rw rf s3 v s3 _ = refl
rw rf s3 v s4 _ = refl
rw rf s3 v t0 _ = refl
rw rf s3 v t1 _ = refl
rw rf s3 v t2 _ = refl
rw rf s3 v t3 _ = refl
rw rf s3 v t4 _ = refl
rw rf s4 v zero _ = refl
rw rf s4 v ra _ = refl
rw rf s4 v sp _ = refl
rw rf s4 v fp _ = refl
rw rf s4 v a0 _ = refl
rw rf s4 v a1 _ = refl
rw rf s4 v a2 _ = refl
rw rf s4 v a3 _ = refl
rw rf s4 v a4 _ = refl
rw rf s4 v a5 _ = refl
rw rf s4 v a6 _ = refl
rw rf s4 v a7 _ = refl
rw rf s4 v s1 _ = refl
rw rf s4 v s2 _ = refl
rw rf s4 v s3 _ = refl
rw rf s4 v s4 _ = refl
rw rf s4 v t0 _ = refl
rw rf s4 v t1 _ = refl
rw rf s4 v t2 _ = refl
rw rf s4 v t3 _ = refl
rw rf s4 v t4 _ = refl
rw rf t0 v zero _ = refl
rw rf t0 v ra _ = refl
rw rf t0 v sp _ = refl
rw rf t0 v fp _ = refl
rw rf t0 v a0 _ = refl
rw rf t0 v a1 _ = refl
rw rf t0 v a2 _ = refl
rw rf t0 v a3 _ = refl
rw rf t0 v a4 _ = refl
rw rf t0 v a5 _ = refl
rw rf t0 v a6 _ = refl
rw rf t0 v a7 _ = refl
rw rf t0 v s1 _ = refl
rw rf t0 v s2 _ = refl
rw rf t0 v s3 _ = refl
rw rf t0 v s4 _ = refl
rw rf t0 v t0 _ = refl
rw rf t0 v t1 _ = refl
rw rf t0 v t2 _ = refl
rw rf t0 v t3 _ = refl
rw rf t0 v t4 _ = refl
rw rf t1 v zero _ = refl
rw rf t1 v ra _ = refl
rw rf t1 v sp _ = refl
rw rf t1 v fp _ = refl
rw rf t1 v a0 _ = refl
rw rf t1 v a1 _ = refl
rw rf t1 v a2 _ = refl
rw rf t1 v a3 _ = refl
rw rf t1 v a4 _ = refl
rw rf t1 v a5 _ = refl
rw rf t1 v a6 _ = refl
rw rf t1 v a7 _ = refl
rw rf t1 v s1 _ = refl
rw rf t1 v s2 _ = refl
rw rf t1 v s3 _ = refl
rw rf t1 v s4 _ = refl
rw rf t1 v t0 _ = refl
rw rf t1 v t1 _ = refl
rw rf t1 v t2 _ = refl
rw rf t1 v t3 _ = refl
rw rf t1 v t4 _ = refl
rw rf t2 v zero _ = refl
rw rf t2 v ra _ = refl
rw rf t2 v sp _ = refl
rw rf t2 v fp _ = refl
rw rf t2 v a0 _ = refl
rw rf t2 v a1 _ = refl
rw rf t2 v a2 _ = refl
rw rf t2 v a3 _ = refl
rw rf t2 v a4 _ = refl
rw rf t2 v a5 _ = refl
rw rf t2 v a6 _ = refl
rw rf t2 v a7 _ = refl
rw rf t2 v s1 _ = refl
rw rf t2 v s2 _ = refl
rw rf t2 v s3 _ = refl
rw rf t2 v s4 _ = refl
rw rf t2 v t0 _ = refl
rw rf t2 v t1 _ = refl
rw rf t2 v t2 _ = refl
rw rf t2 v t3 _ = refl
rw rf t2 v t4 _ = refl
rw rf t3 v zero _ = refl
rw rf t3 v ra _ = refl
rw rf t3 v sp _ = refl
rw rf t3 v fp _ = refl
rw rf t3 v a0 _ = refl
rw rf t3 v a1 _ = refl
rw rf t3 v a2 _ = refl
rw rf t3 v a3 _ = refl
rw rf t3 v a4 _ = refl
rw rf t3 v a5 _ = refl
rw rf t3 v a6 _ = refl
rw rf t3 v a7 _ = refl
rw rf t3 v s1 _ = refl
rw rf t3 v s2 _ = refl
rw rf t3 v s3 _ = refl
rw rf t3 v s4 _ = refl
rw rf t3 v t0 _ = refl
rw rf t3 v t1 _ = refl
rw rf t3 v t2 _ = refl
rw rf t3 v t3 _ = refl
rw rf t3 v t4 _ = refl
rw rf t4 v zero _ = refl
rw rf t4 v ra _ = refl
rw rf t4 v sp _ = refl
rw rf t4 v fp _ = refl
rw rf t4 v a0 _ = refl
rw rf t4 v a1 _ = refl
rw rf t4 v a2 _ = refl
rw rf t4 v a3 _ = refl
rw rf t4 v a4 _ = refl
rw rf t4 v a5 _ = refl
rw rf t4 v a6 _ = refl
rw rf t4 v a7 _ = refl
rw rf t4 v s1 _ = refl
rw rf t4 v s2 _ = refl
rw rf t4 v s3 _ = refl
rw rf t4 v s4 _ = refl
rw rf t4 v t0 _ = refl
rw rf t4 v t1 _ = refl
rw rf t4 v t2 _ = refl
rw rf t4 v t3 _ = refl
rw rf t4 v t4 _ = refl

private
  if-t : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  if-t refl = refl

  if-f : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
  if-f refl = refl

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

wr-same : ∀ rf t v → eqR t zero ≡ false → readReg (writeReg rf t v) t ≡ v
wr-same rf t v dt = trans (rw rf t v t dt) (if-t (eqR-refl t))

wr-other : ∀ rf t v r → eqR t zero ≡ false → eqR r t ≡ false → readReg (writeReg rf t v) r ≡ readReg rf r
wr-other rf t v r dt e = trans (rw rf t v r dt) (if-f e)

parseReg : String → Maybe Reg
parseReg "zero" = just zero
parseReg "ra" = just ra
parseReg "sp" = just sp
parseReg "fp" = just fp
parseReg "a0" = just a0
parseReg "a1" = just a1
parseReg "a2" = just a2
parseReg "a3" = just a3
parseReg "a4" = just a4
parseReg "a5" = just a5
parseReg "a6" = just a6
parseReg "a7" = just a7
parseReg "s1" = just s1
parseReg "s2" = just s2
parseReg "s3" = just s3
parseReg "s4" = just s4
parseReg "t0" = just t0
parseReg "t1" = just t1
parseReg "t2" = just t2
parseReg "t3" = just t3
parseReg "t4" = just t4
parseReg _ = nothing

parse-show : ∀ r → parseReg (showReg r) ≡ just r
parse-show zero = refl
parse-show ra = refl
parse-show sp = refl
parse-show fp = refl
parse-show a0 = refl
parse-show a1 = refl
parse-show a2 = refl
parse-show a3 = refl
parse-show a4 = refl
parse-show a5 = refl
parse-show a6 = refl
parse-show a7 = refl
parse-show s1 = refl
parse-show s2 = refl
parse-show s3 = refl
parse-show s4 = refl
parse-show t0 = refl
parse-show t1 = refl
parse-show t2 = refl
parse-show t3 = refl
parse-show t4 = refl

eqR-true : ∀ {a b} → eqR a b ≡ true → a ≡ b
eqR-true {a} {b} e =
  just-inj (trans (sym (parse-show a)) (trans (cong parseReg shows) (parse-show b)))
  where
    shows : showReg a ≡ showReg b
    shows = Relation.Nullary.Decidable.toWitness {a? = showReg a Data.String.≟ showReg b} (subst T (sym e) tt)

-- `addi` of the negated literal subtracts it
sub-imm : ∀ x n → x W64.⊕ W64.fromℤ (- (+ n)) ≡ x W64.⊖ W64.fromℤ (+ n)
sub-imm x ℕ.zero    = trans (cong (W64.norm) (+-identityʳ x)) (sym (Data.Nat.DivMod.[m+n]%n≡m%n x W64.modulus))
sub-imm x (suc k)   = WL.⊕-normʳ x (W64.modulus ∸ W64.norm (suc k))

------------------------------------------------------------------------
-- a run of a list of instructions at the pc

data Steps (prog : Program) : ℕ → State → State → Set where
  [] : ∀ {s} → Steps prog 0 s s
  _∷_ : ∀ {k s s′ s″} → (halted s ≡ false × step-not-halted prog s ≡ just s′ × halted s′ ≡ false)
      → Steps prog k s′ s″ → Steps prog (suc k) s s″

AtPC : Program → ℕ → List Instr → Set
AtPC prog p []       = ⊤
AtPC prog p (i ∷ is) = fetch prog p ≡ just i × AtPC prog (p + 1) is

at-split : ∀ prog p is js → AtPC prog p (is ++ js) → AtPC prog p is × AtPC prog (p + length is) js
at-split prog p []       js a       = tt , subst (λ q → AtPC prog q js) (sym (+-identityʳ p)) a
at-split prog p (i ∷ is) js (f , a) =
  (f , proj₁ r) , subst (λ q → AtPC prog q js) (trans (+-assoc p 1 (length is)) refl) (proj₂ r)
  where r = at-split prog (p + 1) is js a

steps-cat : ∀ {prog k₁ k₂ a b c} → Steps prog k₁ a b → Steps prog k₂ b c → Steps prog (k₁ + k₂) a c
steps-cat []       t = t
steps-cat (x ∷ st) t = x ∷ steps-cat st t

StepsAt : Program → State → List Instr → State → Set
StepsAt prog s is s′ = halted s ≡ false → AtPC prog (pc s) is
                     → Steps prog (length is) s s′ × (pc s′ ≡ pc s + length is) × (halted s′ ≡ false)

steps-at-[] : ∀ {prog s} → StepsAt prog s [] s
steps-at-[] {s = s} h _ = [] , sym (+-identityʳ (pc s)) , h

steps-at-++ : ∀ {prog s₁ s₂ s₃ is js} → StepsAt prog s₁ is s₂ → StepsAt prog s₂ js s₃ → StepsAt prog s₁ (is ++ js) s₃
steps-at-++ {prog} {s₁} {s₂} {s₃} {is} {js} f₁ f₂ h a =
  subst (λ k → Steps prog k s₁ s₃) (sym (length-++ is)) (steps-cat (proj₁ r₁) (proj₁ r₂))
  , trans (proj₁ (proj₂ r₂)) (trans (cong (_+ length js) (proj₁ (proj₂ r₁)))
      (trans (+-assoc (pc s₁) (length is) (length js)) (cong (λ q → pc s₁ + q) (sym (length-++ is)))))
  , proj₂ (proj₂ r₂)
  where
    sp′ = at-split prog (pc s₁) is js a
    r₁ = f₁ h (proj₁ sp′)
    r₂ = f₂ (proj₂ (proj₂ r₁)) (subst (λ q → AtPC prog q js) (sym (proj₁ (proj₂ r₁))) (proj₂ sp′))

step-at : ∀ {prog s s′ i} → (fetch prog (pc s) ≡ just i → step-not-halted prog s ≡ just s′)
        → halted s′ ≡ halted s → pc s′ ≡ pc s + 1 → StepsAt prog s (i ∷ []) s′
step-at st hh pp h (f , _) = ((h , st f , trans hh h) ∷ []) , pp , trans hh h

------------------------------------------------------------------------
-- the instructions, writing `t`

private
  post : State → Reg → ℕ → State
  post s t v = record s { regs = writeReg (regs s) t v ; pc = pc s + 1 }

  st-add : ∀ {prog s t a b} → fetch prog (pc s) ≡ just (add t a b) → step-not-halted prog s ≡ just (post s t (readReg (regs s) a W.⊕ readReg (regs s) b))
  st-add {prog} ft = fetch-exec {prog} ft
  st-sub : ∀ {prog s t a b} → fetch prog (pc s) ≡ just (sub t a b) → step-not-halted prog s ≡ just (post s t (readReg (regs s) a W.⊖ readReg (regs s) b))
  st-sub {prog} ft = fetch-exec {prog} ft
  st-mul : ∀ {prog s t a b} → fetch prog (pc s) ≡ just (mul t a b) → step-not-halted prog s ≡ just (post s t (readReg (regs s) a W.⊗ readReg (regs s) b))
  st-mul {prog} ft = fetch-exec {prog} ft
  st-addi : ∀ {prog s t a z} → fetch prog (pc s) ≡ just (addi t a z) → step-not-halted prog s ≡ just (post s t (readReg (regs s) a W.⊕ W.fromℤ z))
  st-addi {prog} ft = fetch-exec {prog} ft
  st-li : ∀ {prog s t z} → fetch prog (pc s) ≡ just (li t z) → step-not-halted prog s ≡ just (post s t (W.fromℤ z))
  st-li {prog} ft = fetch-exec {prog} ft
  st-mv : ∀ {prog s t a} → fetch prog (pc s) ≡ just (mv t a) → step-not-halted prog s ≡ just (post s t (readReg (regs s) a))
  st-mv {prog} ft = fetch-exec {prog} ft

  -- the post-state of a write of `v` to `t`
  wrote : ∀ {prog} (s : State) t v {i} → eqR t zero ≡ false → (∀ {w} → v ≡ w → fetch prog (pc s) ≡ just i → step-not-halted prog s ≡ just (post s t v))
        → ∀ w → v ≡ w
        → Σ State (λ s′ → StepsAt prog s (i ∷ []) s′ × (readReg (regs s′) t ≡ w)
                        × (∀ r → eqR r t ≡ false → readReg (regs s′) r ≡ readReg (regs s) r) × (memory s′ ≡ memory s))
  wrote {prog} s t v dt st w e =
    post s t v , step-at {prog} (st e) refl refl , trans (wr-same (regs s) t v dt) e , (λ r e′ → wr-other (regs s) t v r dt e′) , refl

------------------------------------------------------------------------
-- ★ riscv64 as the three-address machine, running `prog`

riscv64-sem : Program → ThreeAddrSem arch
riscv64-sem prog = record
  { bits = 64
  ; S = State
  ; get = λ s r → readReg (regs s) r
  ; Dst = λ t → eqR t zero ≡ false
  ; Same = λ s s′ → memory s′ ≡ memory s
  ; same-refl = refl
  ; same-trans = λ e₁ e₂ → trans e₂ e₁
  ; Steps = StepsAt prog
  ; steps-[] = steps-at-[]
  ; steps-++ = steps-at-++
  ; eqR-true = eqR-true
  ; addR-step = λ s t a b dt → wrote {prog} s t _ dt (λ _ f → st-add {prog} f) _ refl
  ; subR-step = λ s t a b dt → wrote {prog} s t _ dt (λ _ f → st-sub {prog} f) _ refl
  ; addN-step = λ s t a n dt → wrote {prog} s t _ dt (λ _ f → st-addi {prog} f) _ refl
  ; subN-step = λ s t a n dt → wrote {prog} s t _ dt (λ _ f → st-addi {prog} f) _ (sub-imm (readReg (regs s) a) n)
  ; liN-step  = λ s t n dt → wrote {prog} s t _ dt (λ _ f → st-li {prog} f) _ refl
  ; mvR-step  = λ s t a dt → wrote {prog} s t _ dt (λ _ f → st-mv {prog} f) _ refl
  ; mulR-step = λ s t a b dt → wrote {prog} s t _ dt (λ _ f → st-mul {prog} f) _ refl
  ; dst-spareL   = refl
  ; spare-spareL = refl
  }

module riscv64-chain (prog : Program) = Run (riscv64-sem prog)
