-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.RSigopRun — D643 (plan 0.159): x86-64's machine as the
-- two-address run proof reads it (`TwoAddrRun.TwoAddrSem`). This module gives the registers
-- (`readReg` after `writeReg`), the operands (`readOperand`; a stable one is a register, an immediate,
-- or a word through a base register), a run of a list of instructions at the pc (`StepsAt`: the
-- consecutive steps of `StepLemmas.Steps`, the pc past them), and the `mov`/`add`/`sub`/`imul` (D762)
-- into a register. ★ `x86-64-chain`: `TwoAddrRun.Run`'s `chain-run` at x86-64.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.X86-64.RSigopRun where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Properties using (+-assoc; +-identityʳ)
open import Data.Bool using (true; false; if_then_else_; T)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String)
import Data.String
import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Once.Target.X86-64.PhysReg using (Reg; rax; rbx; rcx; rdx; rsi; rdi; rbp; rsp; r8; r9; r10; r11; r12; r13; r14; r15; showReg)
open import Once.CCC.Target.X86-64.Syntax
open import Once.CCC.Target.X86-64.Semantics
open State
open import Once.Adequacy.ArchCorrectness.X86-64.StepLemmas using (Steps; []; _∷_; fetch-exec; exec-mov; exec-add; exec-sub)
open import Once.CCC.Target.X86-64.RegSigop using (eqR; arch; readsO; regOf)
open import Once.Arith.Machine.TwoAddrRun using (TwoAddrSem; module Run)

------------------------------------------------------------------------
-- the registers

eqR-refl : ∀ a → eqR a a ≡ true
eqR-refl rax = refl
eqR-refl rbx = refl
eqR-refl rcx = refl
eqR-refl rdx = refl
eqR-refl rsi = refl
eqR-refl rdi = refl
eqR-refl rbp = refl
eqR-refl rsp = refl
eqR-refl r8 = refl
eqR-refl r9 = refl
eqR-refl r10 = refl
eqR-refl r11 = refl
eqR-refl r12 = refl
eqR-refl r13 = refl
eqR-refl r14 = refl
eqR-refl r15 = refl

-- a register read after a write
rw : ∀ rf t v r → readReg (writeReg rf t v) r ≡ (if eqR r t then v else readReg rf r)
rw rf rax v rax = refl
rw rf rax v rbx = refl
rw rf rax v rcx = refl
rw rf rax v rdx = refl
rw rf rax v rsi = refl
rw rf rax v rdi = refl
rw rf rax v rbp = refl
rw rf rax v rsp = refl
rw rf rax v r8 = refl
rw rf rax v r9 = refl
rw rf rax v r10 = refl
rw rf rax v r11 = refl
rw rf rax v r12 = refl
rw rf rax v r13 = refl
rw rf rax v r14 = refl
rw rf rax v r15 = refl
rw rf rbx v rax = refl
rw rf rbx v rbx = refl
rw rf rbx v rcx = refl
rw rf rbx v rdx = refl
rw rf rbx v rsi = refl
rw rf rbx v rdi = refl
rw rf rbx v rbp = refl
rw rf rbx v rsp = refl
rw rf rbx v r8 = refl
rw rf rbx v r9 = refl
rw rf rbx v r10 = refl
rw rf rbx v r11 = refl
rw rf rbx v r12 = refl
rw rf rbx v r13 = refl
rw rf rbx v r14 = refl
rw rf rbx v r15 = refl
rw rf rcx v rax = refl
rw rf rcx v rbx = refl
rw rf rcx v rcx = refl
rw rf rcx v rdx = refl
rw rf rcx v rsi = refl
rw rf rcx v rdi = refl
rw rf rcx v rbp = refl
rw rf rcx v rsp = refl
rw rf rcx v r8 = refl
rw rf rcx v r9 = refl
rw rf rcx v r10 = refl
rw rf rcx v r11 = refl
rw rf rcx v r12 = refl
rw rf rcx v r13 = refl
rw rf rcx v r14 = refl
rw rf rcx v r15 = refl
rw rf rdx v rax = refl
rw rf rdx v rbx = refl
rw rf rdx v rcx = refl
rw rf rdx v rdx = refl
rw rf rdx v rsi = refl
rw rf rdx v rdi = refl
rw rf rdx v rbp = refl
rw rf rdx v rsp = refl
rw rf rdx v r8 = refl
rw rf rdx v r9 = refl
rw rf rdx v r10 = refl
rw rf rdx v r11 = refl
rw rf rdx v r12 = refl
rw rf rdx v r13 = refl
rw rf rdx v r14 = refl
rw rf rdx v r15 = refl
rw rf rsi v rax = refl
rw rf rsi v rbx = refl
rw rf rsi v rcx = refl
rw rf rsi v rdx = refl
rw rf rsi v rsi = refl
rw rf rsi v rdi = refl
rw rf rsi v rbp = refl
rw rf rsi v rsp = refl
rw rf rsi v r8 = refl
rw rf rsi v r9 = refl
rw rf rsi v r10 = refl
rw rf rsi v r11 = refl
rw rf rsi v r12 = refl
rw rf rsi v r13 = refl
rw rf rsi v r14 = refl
rw rf rsi v r15 = refl
rw rf rdi v rax = refl
rw rf rdi v rbx = refl
rw rf rdi v rcx = refl
rw rf rdi v rdx = refl
rw rf rdi v rsi = refl
rw rf rdi v rdi = refl
rw rf rdi v rbp = refl
rw rf rdi v rsp = refl
rw rf rdi v r8 = refl
rw rf rdi v r9 = refl
rw rf rdi v r10 = refl
rw rf rdi v r11 = refl
rw rf rdi v r12 = refl
rw rf rdi v r13 = refl
rw rf rdi v r14 = refl
rw rf rdi v r15 = refl
rw rf rbp v rax = refl
rw rf rbp v rbx = refl
rw rf rbp v rcx = refl
rw rf rbp v rdx = refl
rw rf rbp v rsi = refl
rw rf rbp v rdi = refl
rw rf rbp v rbp = refl
rw rf rbp v rsp = refl
rw rf rbp v r8 = refl
rw rf rbp v r9 = refl
rw rf rbp v r10 = refl
rw rf rbp v r11 = refl
rw rf rbp v r12 = refl
rw rf rbp v r13 = refl
rw rf rbp v r14 = refl
rw rf rbp v r15 = refl
rw rf rsp v rax = refl
rw rf rsp v rbx = refl
rw rf rsp v rcx = refl
rw rf rsp v rdx = refl
rw rf rsp v rsi = refl
rw rf rsp v rdi = refl
rw rf rsp v rbp = refl
rw rf rsp v rsp = refl
rw rf rsp v r8 = refl
rw rf rsp v r9 = refl
rw rf rsp v r10 = refl
rw rf rsp v r11 = refl
rw rf rsp v r12 = refl
rw rf rsp v r13 = refl
rw rf rsp v r14 = refl
rw rf rsp v r15 = refl
rw rf r8 v rax = refl
rw rf r8 v rbx = refl
rw rf r8 v rcx = refl
rw rf r8 v rdx = refl
rw rf r8 v rsi = refl
rw rf r8 v rdi = refl
rw rf r8 v rbp = refl
rw rf r8 v rsp = refl
rw rf r8 v r8 = refl
rw rf r8 v r9 = refl
rw rf r8 v r10 = refl
rw rf r8 v r11 = refl
rw rf r8 v r12 = refl
rw rf r8 v r13 = refl
rw rf r8 v r14 = refl
rw rf r8 v r15 = refl
rw rf r9 v rax = refl
rw rf r9 v rbx = refl
rw rf r9 v rcx = refl
rw rf r9 v rdx = refl
rw rf r9 v rsi = refl
rw rf r9 v rdi = refl
rw rf r9 v rbp = refl
rw rf r9 v rsp = refl
rw rf r9 v r8 = refl
rw rf r9 v r9 = refl
rw rf r9 v r10 = refl
rw rf r9 v r11 = refl
rw rf r9 v r12 = refl
rw rf r9 v r13 = refl
rw rf r9 v r14 = refl
rw rf r9 v r15 = refl
rw rf r10 v rax = refl
rw rf r10 v rbx = refl
rw rf r10 v rcx = refl
rw rf r10 v rdx = refl
rw rf r10 v rsi = refl
rw rf r10 v rdi = refl
rw rf r10 v rbp = refl
rw rf r10 v rsp = refl
rw rf r10 v r8 = refl
rw rf r10 v r9 = refl
rw rf r10 v r10 = refl
rw rf r10 v r11 = refl
rw rf r10 v r12 = refl
rw rf r10 v r13 = refl
rw rf r10 v r14 = refl
rw rf r10 v r15 = refl
rw rf r11 v rax = refl
rw rf r11 v rbx = refl
rw rf r11 v rcx = refl
rw rf r11 v rdx = refl
rw rf r11 v rsi = refl
rw rf r11 v rdi = refl
rw rf r11 v rbp = refl
rw rf r11 v rsp = refl
rw rf r11 v r8 = refl
rw rf r11 v r9 = refl
rw rf r11 v r10 = refl
rw rf r11 v r11 = refl
rw rf r11 v r12 = refl
rw rf r11 v r13 = refl
rw rf r11 v r14 = refl
rw rf r11 v r15 = refl
rw rf r12 v rax = refl
rw rf r12 v rbx = refl
rw rf r12 v rcx = refl
rw rf r12 v rdx = refl
rw rf r12 v rsi = refl
rw rf r12 v rdi = refl
rw rf r12 v rbp = refl
rw rf r12 v rsp = refl
rw rf r12 v r8 = refl
rw rf r12 v r9 = refl
rw rf r12 v r10 = refl
rw rf r12 v r11 = refl
rw rf r12 v r12 = refl
rw rf r12 v r13 = refl
rw rf r12 v r14 = refl
rw rf r12 v r15 = refl
rw rf r13 v rax = refl
rw rf r13 v rbx = refl
rw rf r13 v rcx = refl
rw rf r13 v rdx = refl
rw rf r13 v rsi = refl
rw rf r13 v rdi = refl
rw rf r13 v rbp = refl
rw rf r13 v rsp = refl
rw rf r13 v r8 = refl
rw rf r13 v r9 = refl
rw rf r13 v r10 = refl
rw rf r13 v r11 = refl
rw rf r13 v r12 = refl
rw rf r13 v r13 = refl
rw rf r13 v r14 = refl
rw rf r13 v r15 = refl
rw rf r14 v rax = refl
rw rf r14 v rbx = refl
rw rf r14 v rcx = refl
rw rf r14 v rdx = refl
rw rf r14 v rsi = refl
rw rf r14 v rdi = refl
rw rf r14 v rbp = refl
rw rf r14 v rsp = refl
rw rf r14 v r8 = refl
rw rf r14 v r9 = refl
rw rf r14 v r10 = refl
rw rf r14 v r11 = refl
rw rf r14 v r12 = refl
rw rf r14 v r13 = refl
rw rf r14 v r14 = refl
rw rf r14 v r15 = refl
rw rf r15 v rax = refl
rw rf r15 v rbx = refl
rw rf r15 v rcx = refl
rw rf r15 v rdx = refl
rw rf r15 v rsi = refl
rw rf r15 v rdi = refl
rw rf r15 v rbp = refl
rw rf r15 v rsp = refl
rw rf r15 v r8 = refl
rw rf r15 v r9 = refl
rw rf r15 v r10 = refl
rw rf r15 v r11 = refl
rw rf r15 v r12 = refl
rw rf r15 v r13 = refl
rw rf r15 v r14 = refl
rw rf r15 v r15 = refl

private
  if-t : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
  if-t refl = refl

  if-f : ∀ {A : Set} {b} {x y : A} → b ≡ false → (if b then x else y) ≡ y
  if-f refl = refl

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

wr-same : ∀ rf t v → readReg (writeReg rf t v) t ≡ v
wr-same rf t v = trans (rw rf t v t) (if-t (eqR-refl t))

wr-other : ∀ rf t v r → eqR r t ≡ false → readReg (writeReg rf t v) r ≡ readReg rf r
wr-other rf t v r e = trans (rw rf t v r) (if-f e)

parseReg : String → Maybe Reg
parseReg "%rax" = just rax
parseReg "%rbx" = just rbx
parseReg "%rcx" = just rcx
parseReg "%rdx" = just rdx
parseReg "%rsi" = just rsi
parseReg "%rdi" = just rdi
parseReg "%rbp" = just rbp
parseReg "%rsp" = just rsp
parseReg "%r8" = just r8
parseReg "%r9" = just r9
parseReg "%r10" = just r10
parseReg "%r11" = just r11
parseReg "%r12" = just r12
parseReg "%r13" = just r13
parseReg "%r14" = just r14
parseReg "%r15" = just r15
parseReg _ = nothing

parse-show : ∀ r → parseReg (showReg r) ≡ just r
parse-show rax = refl
parse-show rbx = refl
parse-show rcx = refl
parse-show rdx = refl
parse-show rsi = refl
parse-show rdi = refl
parse-show rbp = refl
parse-show rsp = refl
parse-show r8 = refl
parse-show r9 = refl
parse-show r10 = refl
parse-show r11 = refl
parse-show r12 = refl
parse-show r13 = refl
parse-show r14 = refl
parse-show r15 = refl

eqR-true : ∀ {a b} → eqR a b ≡ true → a ≡ b
eqR-true {a} {b} e =
  just-inj (trans (sym (parse-show a)) (trans (cong parseReg shows) (parse-show b)))
  where
    shows : showReg a ≡ showReg b
    shows = Relation.Nullary.Decidable.toWitness {a? = showReg a Data.String.≟ showReg b} (subst T (sym e) tt)

------------------------------------------------------------------------
-- a run of a list of instructions at the pc

-- the instructions at `p` on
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

-- from a running state, the code at the pc runs to `s′`, the pc past it, running
StepsAt : Program → State → List Instr → State → Set
StepsAt prog s is s′ = halted s ≡ false → AtPC prog (pc s) is
                     → Steps prog (length is) s s′ × (pc s′ ≡ pc s + length is) × (halted s′ ≡ false)

steps-at-[] : ∀ {prog s} → StepsAt prog s [] s
steps-at-[] {s = s} h _ = [] , sym (+-identityʳ (pc s)) , h

steps-at-++ : ∀ {prog s₁ s₂ s₃ is js} → StepsAt prog s₁ is s₂ → StepsAt prog s₂ js s₃ → StepsAt prog s₁ (is ++ js) s₃
steps-at-++ {prog} {s₁} {s₂} {s₃} {is} {js} f₁ f₂ h a =
  subst (λ k → Steps prog k s₁ s₃) (sym (length-++ is)) (steps-cat (proj₁ r₁) (proj₁ r₂))
  , trans (proj₁ (proj₂ r₂)) (trans (cong (_+ length js) (proj₁ (proj₂ r₁)))
      (trans (+-assoc (pc s₁) (length is) (length js)) (cong (pc s₁ +_) (sym (length-++ is)))))
  , proj₂ (proj₂ r₂)
  where
    sp = at-split prog (pc s₁) is js a
    r₁ = f₁ h (proj₁ sp)
    r₂ = f₂ (proj₂ (proj₂ r₁)) (subst (λ q → AtPC prog q js) (sym (proj₁ (proj₂ r₁))) (proj₂ sp))

-- one non-halting step
step-at : ∀ {prog s s′ i} → (fetch prog (pc s) ≡ just i → step-not-halted prog s ≡ just s′)
        → halted s′ ≡ halted s → pc s′ ≡ pc s + 1 → StepsAt prog s (i ∷ []) s′
step-at st hh pp h (f , _) = ((h , st f , trans hh h) ∷ []) , pp , trans hh h

------------------------------------------------------------------------
-- the three instructions into a register

step-mov-ro : ∀ {prog s t o v} → fetch prog (pc s) ≡ just (mov (reg t) o) → readOperand s o ≡ just v
            → step-not-halted prog s ≡ just (record s { regs = writeReg (regs s) t v ; pc = pc s + 1 })
step-mov-ro {prog} {s} {t} {o} ft rv = trans (fetch-exec {prog} ft) (exec-mov {prog} {s} {reg t} {o} rv)

step-add-ro : ∀ {prog s t o v} → fetch prog (pc s) ≡ just (add (reg t) o) → readOperand s o ≡ just v
            → step-not-halted prog s ≡ just (record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊕ v) ; pc = pc s + 1
                                                       ; flags = updateFlags (readReg (regs s) t W.⊕ v) (readReg (regs s) t) })
step-add-ro {prog} {s} {t} {o} ft rv = trans (fetch-exec {prog} ft) (exec-add {prog} {s} {reg t} {o} refl rv)

step-sub-ro : ∀ {prog s t o v} → fetch prog (pc s) ≡ just (sub (reg t) o) → readOperand s o ≡ just v
            → step-not-halted prog s ≡ just (record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊖ v) ; pc = pc s + 1
                                                       ; flags = updateFlags (readReg (regs s) t W.⊖ v) (readReg (regs s) t) })
step-sub-ro {prog} {s} {t} {o} ft rv = trans (fetch-exec {prog} ft) (exec-sub {prog} {s} {reg t} {o} refl rv)

-- D762
step-imul-ro : ∀ {prog s t o v} → fetch prog (pc s) ≡ just (imul t o) → readOperand s o ≡ just v
             → step-not-halted prog s ≡ just (record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊗ v) ; pc = pc s + 1
                                                        ; flags = updateFlags (readReg (regs s) t W.⊗ v) (readReg (regs s) t) })
step-imul-ro {prog} {s} {t} {o} ft rv = trans (fetch-exec {prog} ft) (cong (imul-on s t) rv)

------------------------------------------------------------------------
-- the operands

Stable : Operand → Set
Stable (reg _)                = ⊤
Stable (imm _)                = ⊤
Stable (mem (base _))         = ⊤
Stable (mem (base+disp _ _))  = ⊤
{-# CATCHALL #-}
Stable (mem _)                = ⊥

val-keep : ∀ {s s′ : State} o r → Stable o → readsO o r ≡ false → memory s′ ≡ memory s
         → (∀ r′ → eqR r′ r ≡ false → readReg (regs s′) r′ ≡ readReg (regs s) r′) → readOperand s′ o ≡ readOperand s o
val-keep (reg r′)               r _ rd sm kp = cong just (kp r′ rd)
val-keep (imm n)                r _ rd sm kp = refl
val-keep (mem (base b))         r _ rd sm kp = cong₂ readMem sm (kp b rd)
val-keep (mem (base+disp b d))  r _ rd sm kp = cong₂ readMem sm (cong (_+ d) (kp b rd))

regOf-just : ∀ {o r} → regOf o ≡ just r → o ≡ reg r
regOf-just {reg r} refl = refl
regOf-just {mem _} ()
regOf-just {imm _} ()

------------------------------------------------------------------------
-- ★ x86-64 as the two-address machine, running `prog`

x86-64-sem : Program → TwoAddrSem arch
x86-64-sem prog = record
  { bits = 64
  ; S = State
  ; get = λ s r → readReg (regs s) r
  ; val = readOperand
  ; Same = λ s s′ → memory s′ ≡ memory s
  ; same-refl = refl
  ; same-trans = λ e₁ e₂ → trans e₂ e₁
  ; Steps = StepsAt prog
  ; steps-[] = steps-at-[]
  ; steps-++ = steps-at-++
  ; eqR-true = eqR-true
  ; regOf-just = regOf-just
  ; val-reg = λ s r → refl
  ; val-imm = λ s n → refl
  ; Stable = Stable
  ; val-keep = val-keep
  ; mov-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t v ; pc = pc s + 1 }
      , step-at {prog} (λ f → step-mov-ro {prog} f rv) refl refl , wr-same (regs s) t v , (λ r e → wr-other (regs s) t v r e) , refl
  ; add-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊕ v) ; pc = pc s + 1
               ; flags = updateFlags (readReg (regs s) t W.⊕ v) (readReg (regs s) t) }
      , step-at {prog} (λ f → step-add-ro {prog} f rv) refl refl , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  ; sub-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊖ v) ; pc = pc s + 1
               ; flags = updateFlags (readReg (regs s) t W.⊖ v) (readReg (regs s) t) }
      , step-at {prog} (λ f → step-sub-ro {prog} f rv) refl refl , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  ; mul-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊗ v) ; pc = pc s + 1
               ; flags = updateFlags (readReg (regs s) t W.⊗ v) (readReg (regs s) t) }
      , step-at {prog} (λ f → step-imul-ro {prog} f rv) refl refl , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  }

module x86-64-chain (prog : Program) = Run (x86-64-sem prog)
