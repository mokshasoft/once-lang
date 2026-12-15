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
open import Data.Bool using (Bool; true; false; T)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary.Negation.Core using (¬_)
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
open import Once.Adequacy.ArchCorrectness.X86-64.StepLemmas using (Steps; []; _∷_; fetch-exec; exec-mov; exec-add; exec-sub; exec-cmp; low-set)
open import Once.CCC.Target.X86-64.RegSigop using (eqR; arch; readsO; regOf; mvR; divI; cmpI; imm32-bound; ccOf)
open import Once.Arith.Machine.TwoAddrRun using (TwoAddrSem; module Run; module Regs)
open Regs arch using (inR; readsK; readsK-eq; divOp)
open import Once.Arith.Machine.Chain using (COp; cadd; csub; cmul; cdiv; crem; ccmp)
open import Once.Arith.Machine.ChainSem using (opW)
open import Once.Arith.CmpOp using (c-eq; c-ne; c-lt; c-ge; c-gt; c-le)
import Once.Arith.CmpOp
import Once.Arith.Machine.CmpFlags
import Once.Arith.Machine.RegModel
import Once.Word
import Once.Spec.Word
import Data.Nat
import Data.Integer.Base
open import Data.Bool using (if_then_else_)
open import Data.Bool.Properties using (not-involutive)
open import Data.Product.Base using (Σ)
import Once.Adequacy.ArchCorrectness.X86-64.RegFacts as XF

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

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

-- a register read after a write (plan 0.166 step 5 A: `RegFacts`, linear, not a 16 × 16 table)
wr-same : ∀ rf t v → readReg (writeReg rf t v) t ≡ v
wr-same rf t v = XF.F.write-hit rf t v refl

wr-other : ∀ rf t v r → eqR r t ≡ false → readReg (writeReg rf t v) r ≡ readReg rf r
wr-other rf t v r e = XF.F.write-miss rf t r v (λ q → true≢false (trans (sym (eqR-refl r)) (trans (cong (eqR r) q) e)))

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

eqR-false′ : ∀ a b (x : Bool) → eqR a b ≡ x → ¬ (a ≡ b) → eqR a b ≡ false
eqR-false′ a b false e ne = e
eqR-false′ a b true  e ne = ⊥-elim (ne (eqR-true e))

-- two registers apart compare false
eqR-false : ∀ a b → ¬ (a ≡ b) → eqR a b ≡ false
eqR-false a b ne = eqR-false′ a b (eqR a b) refl ne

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

-- (plan 0.165) a stable operand that reads none of `K` keeps its word through a run that keeps the
-- registers outside `K` (the operand reads exactly its register or its base: `readsK-eq`)
val-keep : ∀ {s s′ : State} o K → Stable o → readsK o K ≡ false → memory s′ ≡ memory s
         → (∀ r′ → inR r′ K ≡ false → readReg (regs s′) r′ ≡ readReg (regs s) r′) → readOperand s′ o ≡ readOperand s o
val-keep (reg r′)               K _ rd sm kp = cong just (kp r′ (trans (sym (readsK-eq (reg r′) r′ (λ _ → refl) K)) rd))
val-keep (imm n)                K _ rd sm kp = refl
val-keep (mem (base b))         K _ rd sm kp = cong₂ readMem sm (kp b (trans (sym (readsK-eq (mem (base b)) b (λ _ → refl) K)) rd))
val-keep (mem (base+disp b d))  K _ rd sm kp = cong₂ readMem sm (cong (_+ d) (kp b (trans (sym (readsK-eq (mem (base+disp b d)) b (λ _ → refl) K)) rd)))

regOf-just : ∀ {o r} → regOf o ≡ just r → o ≡ reg r
regOf-just {reg r} refl = refl
regOf-just {mem _} ()
regOf-just {imm _} ()

------------------------------------------------------------------------
-- (plan 0.165, prototype) the divide's and the compare's sequences, over the registers as a model
-- (`Arith.Machine.RegModel`): each instruction a write, the answer and the kept registers facts about
-- `upd` chains

-- a register read after a write, in the model's `if` form
private
  rd-wr′ : ∀ rf a v r (b : Bool) → eqR r a ≡ b → readReg (writeReg rf a v) r ≡ (if b then v else readReg rf r)
  rd-wr′ rf a v r true  e = trans (cong (readReg (writeReg rf a v)) (eqR-true {r} {a} e)) (wr-same rf a v)
  rd-wr′ rf a v r false e = wr-other rf a v r e

rd-wr : ∀ rf a v r → readReg (writeReg rf a v) r ≡ (if eqR r a then v else readReg rf r)
rd-wr rf a v r = rd-wr′ rf a v r (eqR r a) refl

module M (prog : Program) = Once.Arith.Machine.RegModel eqR eqR-true (λ s r → readReg (regs s) r)
                              (λ s s′ → memory s′ ≡ memory s) (λ e₁ e₂ → trans e₂ e₁) (StepsAt prog) steps-at-++

-- one instruction writing `vs s` to `a`, its word `vf` in the model
wr-blk : ∀ prog i a (vs : State → ℕ) f vf
       → (∀ s → fetch prog (pc s) ≡ just i → step-not-halted prog s ≡ just (record s { regs = writeReg (regs s) a (vs s) ; pc = pc s + 1 }))
       → (∀ s → M.Rel prog s f → vs s ≡ vf)
       → M.Blk prog (i ∷ []) f (M.upd prog f a vf)
wr-blk prog i a vs f vf st ve s R =
  let post = record s { regs = writeReg (regs s) a (vs s) ; pc = pc s + 1 }
  in post
  , step-at {prog} (st s) refl refl
  , M.rel-upd prog {s} {post} {f} a vf R (λ r → trans (rd-wr (regs s) a (vs s) r) (cong (λ q → if eqR r a then q else readReg (regs s) r) (ve s R)))
  , refl

mov-rr : ∀ prog d x f → M.Blk prog (mov (reg d) (reg x) ∷ []) f (M.upd prog f d (f x))
mov-rr prog d x f = wr-blk prog _ d (λ s → readReg (regs s) x) f (f x) (λ s ft → step-mov-ro {prog} ft refl) (λ s R → R x)

mov-ri : ∀ prog d n f → M.Blk prog (mov (reg d) (imm n) ∷ []) f (M.upd prog f d (W.norm n))
mov-ri prog d n f = wr-blk prog _ d (λ s → W.norm n) f (W.norm n) (λ s ft → step-mov-ro {prog} ft refl) (λ s R → refl)

cqto-blk : ∀ prog f → M.Blk prog (cqto ∷ []) f (M.upd prog f rdx (if f rax W.<ˢ 0 then W.negOne else 0))
cqto-blk prog f = wr-blk prog _ rdx (λ s → if readReg (regs s) rax W.<ˢ 0 then W.negOne else 0) f _ (λ s ft → fetch-exec {prog} ft)
                    (λ s R → cong (λ q → if q W.<ˢ 0 then W.negOne else 0) (R rax))

-- a move, nothing where the registers are one
private
  mv-blk′ : ∀ prog d x f (b : Bool) → eqR d x ≡ b → M.Blk prog (if b then [] else mov (reg d) (reg x) ∷ []) f (M.upd prog f d (f x))
  mv-blk′ prog d x f true  e s R = s , steps-at-[] , (λ r → trans (R r) (M.upd-self prog f d x e r)) , refl
  mv-blk′ prog d x f false e = mov-rr prog d x f

mv-blk : ∀ prog d x f → M.Blk prog (mvR d x) f (M.upd prog f d (f x))
mv-blk prog d x f = mv-blk′ prog d x f (eqR d x) refl

-- the divide: past its guard (a divisor neither 0 nor −1), the quotient to `rax`, the remainder to `rdx`
private
  ∧-false-r : ∀ x → (x Data.Bool.∧ false) ≡ false
  ∧-false-r true  = refl
  ∧-false-r false = refl

idiv-blk : ∀ prog f → (f r11 Data.Nat.≡ᵇ 0) ≡ false → (f r11 Data.Nat.≡ᵇ W.negOne) ≡ false
         → M.Blk prog (idiv (reg r11) ∷ []) f
                 (M.upd prog (M.upd prog f rax (f rax W./ˢ f r11)) rdx (f rax W.%ˢ f r11))
idiv-blk prog f z0 z1 s R =
  let a = readReg (regs s) rax
      v = readReg (regs s) r11
      post = record s { regs = writeReg (writeReg (regs s) rax (a W./ˢ v)) rdx (a W.%ˢ v) ; pc = pc s + 1 }
      g = trans (cong₂ (λ p q → p Data.Bool.∨ ((a Data.Nat.≡ᵇ W.intMin) Data.Bool.∧ q))
                       (trans (cong (Data.Nat._≡ᵇ 0) (R r11)) z0) (trans (cong (Data.Nat._≡ᵇ W.negOne) (R r11)) z1))
                (∧-false-r (a Data.Nat.≡ᵇ W.intMin))
  in post
   , step-at {prog} (λ ft → trans (fetch-exec {prog} ft) (cong (λ c → if c then nothing else just post) g)) refl refl
   , (λ r → trans (rd-wr _ rdx _ r)
                  (cong₂ (λ p q → if eqR r rdx then p else q) (cong₂ W._%ˢ_ (R rax) (R r11))
                         (trans (rd-wr _ rax _ r) (cong₂ (λ p q → if eqR r rax then p else q) (cong₂ W._/ˢ_ (R rax) (R r11)) (R r)))))
   , refl

-- the divisor literal: neither 0 nor −1 (it is below the immediate bound, far below the modulus)
private
  ≡ᵇ-false′ : ∀ m n (b : Bool) → (m Data.Nat.≡ᵇ n) ≡ b → m Data.Nat.< n → (m Data.Nat.≡ᵇ n) ≡ false
  ≡ᵇ-false′ m n false e lt = e
  ≡ᵇ-false′ m n true  e lt = ⊥-elim (Data.Nat.Properties.<-irrefl (Data.Nat.Properties.≡ᵇ⇒≡ m n (subst T (sym e) tt)) lt)

  ≡ᵇ-false : ∀ m n → m Data.Nat.< n → (m Data.Nat.≡ᵇ n) ≡ false
  ≡ᵇ-false m n lt = ≡ᵇ-false′ m n (m Data.Nat.≡ᵇ n) refl lt

  bound-neg : imm32-bound Data.Nat.≤ W.negOne
  bound-neg = Data.Nat.Properties.≤ᵇ⇒≤ imm32-bound W.negOne tt

  lit-norm : ∀ k → Data.Nat.suc k Data.Nat.< imm32-bound → W.norm (Data.Nat.suc k) ≡ Data.Nat.suc k
  lit-norm k b = Once.Word.WidthLaws.norm-id 64 (Data.Nat.Properties.<-≤-trans b (Data.Nat.Properties.≤-trans bound-neg (Data.Nat.Properties.m∸n≤m W.modulus 1)))

  lit-0 : ∀ k → Data.Nat.suc k Data.Nat.< imm32-bound → (W.norm (Data.Nat.suc k) Data.Nat.≡ᵇ 0) ≡ false
  lit-0 k b = cong (Data.Nat._≡ᵇ 0) (lit-norm k b)

  lit-1 : ∀ k → Data.Nat.suc k Data.Nat.< imm32-bound → (W.norm (Data.Nat.suc k) Data.Nat.≡ᵇ W.negOne) ≡ false
  lit-1 k b = trans (cong (Data.Nat._≡ᵇ W.negOne) (lit-norm k b)) (≡ᵇ-false (Data.Nat.suc k) W.negOne (Data.Nat.Properties.<-≤-trans b bound-neg))

-- the registers the divide writes besides `t` (its dividend, the saved `rdx`, the divisor; `rdx` itself only where `t`
-- is `rdi`, which the restore then copies) and the compare's (`r8`)
rdxIf : Reg → List Reg
rdxIf t = if eqR rdi t then rdx ∷ [] else []

clob : COp → Reg → List Reg
clob cdiv     t = rax ∷ rdi ∷ r11 ∷ rdxIf t
clob crem     t = rax ∷ rdi ∷ r11 ∷ rdxIf t
clob (ccmp o) t = r8 ∷ []
clob cadd     t = []
clob csub     t = []
clob cmul     t = []

private
  ∨-false : ∀ {a b} → (a Data.Bool.∨ b) ≡ false → (a ≡ false) × (b ≡ false)
  ∨-false {false} e = refl , e
  ∨-false {true}  ()

  -- out of the divide's registers
  Out3 : Reg → Set
  Out3 r = (eqR r rax ≡ false) × (eqR r rdi ≡ false) × (eqR r r11 ≡ false)

  out3 : ∀ r t → inR r (rax ∷ rdi ∷ r11 ∷ rdxIf t) ≡ false → Out3 r × (inR r (rdxIf t) ≡ false)
  out3 r t e =
    let a = ∨-false e
        b = ∨-false (proj₂ a)
        c = ∨-false (proj₂ b)
    in (proj₁ a , proj₁ b , proj₁ c) , proj₂ c

  -- `rdx` out of the list: `t` is no `rdi`
  rdx-in : ∀ c r → eqR r rdx ≡ true → inR r (if c then rdx ∷ [] else []) ≡ false → c ≡ false
  rdx-in false r e i = refl
  rdx-in true  r e i = ⊥-elim (true≢false (trans (sym (cong (λ q → q Data.Bool.∨ false) e)) i))

  clob-div : ∀ b t → clob (divOp b) t ≡ rax ∷ rdi ∷ r11 ∷ rdxIf t
  clob-div false t = refl
  clob-div true  t = refl

  sgn : ℕ → ℕ
  sgn a = if a W.<ˢ 0 then W.negOne else 0

-- what the divide leaves: the run, `t`'s word, the registers kept (outside its four and `t`)
DivPost : Program → State → Reg → ℕ → Bool → Set
DivPost prog s t k b =
  Σ State (λ s′ → StepsAt prog s (divI t (Data.Nat.suc k) b) s′
                × (readReg (regs s′) t ≡ opW 64 (divOp b) (readReg (regs s) t) (Once.Spec.Word.Width.fromℤ 64 (Data.Integer.Base.+_ (Data.Nat.suc k))))
                × (∀ r → eqR r t ≡ false → inR r (clob (divOp b) t) ≡ false → readReg (regs s′) r ≡ readReg (regs s) r)
                × (memory s′ ≡ memory s))

-- `t` is `rdx`: the dividend moved out of it, the answer back. The models, in order:
rdx-f3 : Program → State → ℕ → (Reg → ℕ)
rdx-f3 prog s n =
  let f0 = λ r → readReg (regs s) r
      f1 = M.upd prog f0 rax (f0 rdx)
      f2 = M.upd prog f1 rdx (sgn (f1 rax))
  in M.upd prog f2 r11 (W.norm n)

rdx-f4 : Program → State → ℕ → (Reg → ℕ)
rdx-f4 prog s n = M.upd prog (M.upd prog (rdx-f3 prog s n) rax (rdx-f3 prog s n rax W./ˢ rdx-f3 prog s n r11)) rdx (rdx-f3 prog s n rax W.%ˢ rdx-f3 prog s n r11)

rdx-f5 : Program → State → ℕ → Bool → (Reg → ℕ)
rdx-f5 prog s n b = M.upd prog (rdx-f4 prog s n) rdx (rdx-f4 prog s n (if b then rdx else rax))

private
  div-rdx-run : ∀ prog s k b → Data.Nat.suc k Data.Nat.< imm32-bound
              → Σ State (λ s′ → StepsAt prog s (mvR rax rdx ++ cqto ∷ mov (reg r11) (imm (Data.Nat.suc k)) ∷ idiv (reg r11) ∷ mvR rdx (if b then rdx else rax)) s′
                                × M.Rel prog s′ (rdx-f5 prog s (Data.Nat.suc k) b) × (memory s′ ≡ memory s))
  div-rdx-run prog s k b bd =
    let f0 = λ r → readReg (regs s) r
    in M.blk-++ prog (mv-blk prog rax rdx f0) (M.blk-++ prog (cqto-blk prog _) (M.blk-++ prog (mov-ri prog r11 (Data.Nat.suc k) _)
         (M.blk-++ prog (idiv-blk prog (rdx-f3 prog s (Data.Nat.suc k)) (lit-0 k bd) (lit-1 k bd)) (mv-blk prog rdx (if b then rdx else rax) (rdx-f4 prog s (Data.Nat.suc k)))))) s (λ r → refl)

  rdx-kept : ∀ prog s n b r → eqR r rdx ≡ false → Out3 r → rdx-f5 prog s n b r ≡ readReg (regs s) r
  rdx-kept prog s n b r erdx o =
    let f0 = λ r → readReg (regs s) r
        f1 = M.upd prog f0 rax (f0 rdx)
        f2 = M.upd prog f1 rdx (sgn (f1 rax))
        f3 = rdx-f3 prog s n
        f4′ = M.upd prog f3 rax (f3 rax W./ˢ f3 r11)
    in trans (M.upd-miss prog (rdx-f4 prog s n) rdx _ r erdx) (trans (M.upd-miss prog f4′ rdx _ r erdx) (trans (M.upd-miss prog f3 rax _ r (proj₁ o))
         (trans (M.upd-miss prog f2 r11 _ r (proj₂ (proj₂ o))) (trans (M.upd-miss prog f1 rdx _ r erdx) (M.upd-miss prog f0 rax _ r (proj₁ o))))))

  rdx-val : ∀ prog s n b → rdx-f5 prog s n b rdx ≡ opW 64 (divOp b) (readReg (regs s) rdx) (W.norm n)
  rdx-val prog s n false = refl
  rdx-val prog s n true  = refl

-- any other `t`: the dividend moved to `rax`, `rdx` saved in `rdi` and restored, the answer to `t`
oth-f4 : Program → State → Reg → ℕ → (Reg → ℕ)
oth-f4 prog s t n =
  let f0 = λ r → readReg (regs s) r
      f1 = M.upd prog f0 rax (f0 t)
      f2 = M.upd prog f1 rdi (f1 rdx)
      f3 = M.upd prog f2 rdx (sgn (f2 rax))
  in M.upd prog f3 r11 (W.norm n)

oth-f5 : Program → State → Reg → ℕ → (Reg → ℕ)
oth-f5 prog s t n = M.upd prog (M.upd prog (oth-f4 prog s t n) rax (oth-f4 prog s t n rax W./ˢ oth-f4 prog s t n r11)) rdx (oth-f4 prog s t n rax W.%ˢ oth-f4 prog s t n r11)

oth-f7 : Program → State → Reg → ℕ → Bool → (Reg → ℕ)
oth-f7 prog s t n b =
  let f6 = M.upd prog (oth-f5 prog s t n) t (oth-f5 prog s t n (if b then rdx else rax))
  in M.upd prog f6 rdx (f6 rdi)

private
  div-oth-run : ∀ prog s t k b → Data.Nat.suc k Data.Nat.< imm32-bound
              → Σ State (λ s′ → StepsAt prog s (mvR rax t ++ mov (reg rdi) (reg rdx) ∷ cqto ∷ mov (reg r11) (imm (Data.Nat.suc k)) ∷ idiv (reg r11)
                                                 ∷ mvR t (if b then rdx else rax) ++ mov (reg rdx) (reg rdi) ∷ []) s′
                                × M.Rel prog s′ (oth-f7 prog s t (Data.Nat.suc k) b) × (memory s′ ≡ memory s))
  div-oth-run prog s t k b bd =
    let f0 = λ r → readReg (regs s) r
    in M.blk-++ prog (mv-blk prog rax t f0) (M.blk-++ prog (mov-rr prog rdi rdx _) (M.blk-++ prog (cqto-blk prog _) (M.blk-++ prog (mov-ri prog r11 (Data.Nat.suc k) _)
         (M.blk-++ prog (idiv-blk prog (oth-f4 prog s t (Data.Nat.suc k)) (lit-0 k bd) (lit-1 k bd))
            (M.blk-++ prog (mv-blk prog t (if b then rdx else rax) (oth-f5 prog s t (Data.Nat.suc k))) (mov-rr prog rdx rdi _)))))) s (λ r → refl)

  oth-kept : ∀ prog s t n b r → eqR r t ≡ false → eqR r rdx ≡ false → Out3 r → oth-f7 prog s t n b r ≡ readReg (regs s) r
  oth-kept prog s t n b r et erdx o =
    let f0 = λ r → readReg (regs s) r
        f1 = M.upd prog f0 rax (f0 t)
        f2 = M.upd prog f1 rdi (f1 rdx)
        f3 = M.upd prog f2 rdx (sgn (f2 rax))
        f4 = oth-f4 prog s t n
        f5′ = M.upd prog f4 rax (f4 rax W./ˢ f4 r11)
        f5 = oth-f5 prog s t n
        f6 = M.upd prog f5 t (f5 (if b then rdx else rax))
    in trans (M.upd-miss prog f6 rdx _ r erdx) (trans (M.upd-miss prog f5 t _ r et)
         (trans (M.upd-miss prog f5′ rdx _ r erdx) (trans (M.upd-miss prog f4 rax _ r (proj₁ o))
         (trans (M.upd-miss prog f3 r11 _ r (proj₂ (proj₂ o))) (trans (M.upd-miss prog f2 rdx _ r erdx)
         (trans (M.upd-miss prog f1 rdi _ r (proj₁ (proj₂ o))) (M.upd-miss prog f0 rax _ r (proj₁ o))))))))

  -- `rdx` restored from `rdi`, which kept it where `t` is no `rdi`
  oth-kept-rdx : ∀ prog s t n b → eqR rdi t ≡ false → oth-f7 prog s t n b rdx ≡ readReg (regs s) rdx
  oth-kept-rdx prog s t n b e = M.upd-miss prog (oth-f5 prog s t n) t (oth-f5 prog s t n (if b then rdx else rax)) rdi e

  oth-kept-at : ∀ prog s t n b r → eqR r t ≡ false → Out3 r → inR r (rdxIf t) ≡ false → (c : Bool) → eqR r rdx ≡ c
              → oth-f7 prog s t n b r ≡ readReg (regs s) r
  oth-kept-at prog s t n b r et o tl false e = oth-kept prog s t n b r et e o
  oth-kept-at prog s t n b r et o tl true  e =
    subst (λ q → oth-f7 prog s t n b q ≡ readReg (regs s) q) (sym (eqR-true {r} {rdx} e))
          (oth-kept-rdx prog s t n b (rdx-in (eqR rdi t) r e tl))

  oth-val′ : ∀ prog s t n b → oth-f5 prog s t n (if b then rdx else rax) ≡ opW 64 (divOp b) (readReg (regs s) t) (W.norm n)
  oth-val′ prog s t n false = refl
  oth-val′ prog s t n true  = refl

  oth-val : ∀ prog s t n b → eqR t rdx ≡ false → oth-f7 prog s t n b t ≡ opW 64 (divOp b) (readReg (regs s) t) (W.norm n)
  oth-val prog s t n b e =
    let f5 = oth-f5 prog s t n
        f6 = M.upd prog f5 t (f5 (if b then rdx else rax))
    in trans (M.upd-miss prog f6 rdx _ t e) (trans (M.upd-hit prog f5 t _ t (eqR-refl t)) (oth-val′ prog s t n b))

  -- the two cases of `divI`
  div-at : ∀ prog s t k b → Data.Nat.suc k Data.Nat.< imm32-bound → (c : Bool) → eqR t rdx ≡ c
         → Σ State (λ s′ → StepsAt prog s (if c then mvR rax rdx ++ cqto ∷ mov (reg r11) (imm (Data.Nat.suc k)) ∷ idiv (reg r11) ∷ mvR rdx (if b then rdx else rax)
                                          else mvR rax t ++ mov (reg rdi) (reg rdx) ∷ cqto ∷ mov (reg r11) (imm (Data.Nat.suc k)) ∷ idiv (reg r11)
                                               ∷ mvR t (if b then rdx else rax) ++ mov (reg rdx) (reg rdi) ∷ []) s′
                × (readReg (regs s′) t ≡ opW 64 (divOp b) (readReg (regs s) t) (Once.Spec.Word.Width.fromℤ 64 (Data.Integer.Base.+_ (Data.Nat.suc k))))
                × (∀ r → eqR r t ≡ false → Out3 r → inR r (rdxIf t) ≡ false → readReg (regs s′) r ≡ readReg (regs s) r)
                × (memory s′ ≡ memory s))
  div-at prog s t k b bd true e =
    let x = div-rdx-run prog s k b bd
        T = eqR-true {t} {rdx} e
    in proj₁ x , proj₁ (proj₂ x)
     , subst (λ q → readReg (regs (proj₁ x)) q ≡ opW 64 (divOp b) (readReg (regs s) q) (Once.Spec.Word.Width.fromℤ 64 (Data.Integer.Base.+_ (Data.Nat.suc k)))) (sym T)
             (trans (proj₁ (proj₂ (proj₂ x)) rdx) (rdx-val prog s (Data.Nat.suc k) b))
     , (λ r et o tl → trans (proj₁ (proj₂ (proj₂ x)) r) (rdx-kept prog s (Data.Nat.suc k) b r (subst (λ q → eqR r q ≡ false) T et) o))
     , proj₂ (proj₂ (proj₂ x))
  div-at prog s t k b bd false e =
    let x = div-oth-run prog s t k b bd
    in proj₁ x , proj₁ (proj₂ x)
     , trans (proj₁ (proj₂ (proj₂ x)) t) (oth-val prog s t (Data.Nat.suc k) b e)
     , (λ r et o tl → trans (proj₁ (proj₂ (proj₂ x)) r) (oth-kept-at prog s t (Data.Nat.suc k) b r et o tl (eqR r rdx) refl))
     , proj₂ (proj₂ (proj₂ x))

-- ★ the divide by a literal
div-step : ∀ prog s t k b → Data.Nat.suc k Data.Nat.< imm32-bound → DivPost prog s t k b
div-step prog s t k b bd =
  let x = div-at prog s t k b bd (eqR t rdx) refl
  in proj₁ x , proj₁ (proj₂ x) , proj₁ (proj₂ (proj₂ x))
   , (λ r et ic → let p = out3 r t (subst (λ K → inR r K ≡ false) (clob-div b t) ic)
                  in proj₁ (proj₂ (proj₂ (proj₂ x))) r et (proj₁ p) (proj₂ p))
   , proj₂ (proj₂ (proj₂ (proj₂ x)))

-- the compare: `cmp t, src` sets ZF and SF, `setcc` writes the condition to `r8`'s low byte, `movzb` widens it into `t`
private
  cc-false : ∀ o a v → a Data.Nat.< W.modulus → v Data.Nat.< W.modulus → ∀ c
           → ccHolds (ccOf o false) (mkflags (a Data.Nat.≡ᵇ v) c (a W.<ˢ v)) ≡ Once.Arith.CmpOp.cmp-word 64 o a v
  cc-false c-eq a v va vv c = refl
  cc-false c-ne a v va vv c = refl
  cc-false c-lt a v va vv c = refl
  cc-false c-ge a v va vv c = refl
  cc-false c-gt a v va vv c = sym (Once.Arith.Machine.CmpFlags.gt-flags 64 a v va vv)
  cc-false c-le a v va vv c = trans (sym (not-involutive _)) (cong Data.Bool.not (sym (Once.Arith.Machine.CmpFlags.gt-flags 64 a v va vv)))

  bit≡ : ∀ {c d} → c ≡ d → (if c then 1 else 0) ≡ (if d then 1 else 0)
  bit≡ e = cong (λ c → if c then 1 else 0) e

cmp-step : ∀ prog s t o src v → readOperand s src ≡ just v → readReg (regs s) t Data.Nat.< W.modulus → v Data.Nat.< W.modulus
         → Σ State (λ s′ → StepsAt prog s (cmpI o t src) s′ × (readReg (regs s′) t ≡ Once.Arith.CmpOp.cmp-bit 64 o (readReg (regs s) t) v)
                         × (∀ r → eqR r t ≡ false → inR r (clob (ccmp o) t) ≡ false → readReg (regs s′) r ≡ readReg (regs s) r)
                         × (memory s′ ≡ memory s))
cmp-step prog s t o src v rv ta vb =
  let a = readReg (regs s) t
      F = mkflags (a Data.Nat.≡ᵇ v) (a <ᵇ v) (a W.<ˢ v)
      s₁ = record s { pc = pc s + 1 ; flags = F }
      w = setLow (readReg (regs s) r8) (ccHolds (ccOf o false) F)
      s₂ = record s₁ { regs = writeReg (regs s) r8 w ; pc = pc s + 1 + 1 }
      s₃ = record s₂ { regs = writeReg (regs s₂) t (lowByte (readReg (regs s₂) r8)) ; pc = pc s + 1 + 1 + 1 }
  in s₃
   , steps-at-++ {prog} {s} {s₁} {s₃} {cmp (reg t) src ∷ []}
       (step-at {prog} (λ ft → trans (fetch-exec {prog} ft) (exec-cmp {prog} {s} {reg t} {src} refl rv)) refl refl)
       (steps-at-++ {prog} {s₁} {s₂} {s₃} {setcc (ccOf o false) r8 ∷ []}
          (step-at {prog} (λ ft → fetch-exec {prog} ft) refl refl)
          (step-at {prog} (λ ft → fetch-exec {prog} ft) refl refl))
   , trans (wr-same (regs s₂) t _)
       (trans (cong lowByte (wr-same (regs s) r8 w))
         (trans (low-set (readReg (regs s) r8) (ccHolds (ccOf o false) F)) (bit≡ (cc-false o a v ta vb (a <ᵇ v)))))
   , (λ r et ic → trans (wr-other (regs s₂) t _ r et) (wr-other (regs s) r8 w r (proj₁ (∨-false ic))))
   , refl

------------------------------------------------------------------------
-- ★ x86-64 as the two-address machine, running `prog`

x86-64-sem : Program → TwoAddrSem arch
x86-64-sem prog = record
  { bits = 64
  ; bits-wide = 63 , refl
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
  ; clob = clob
  ; div-step = div-step prog
  ; cmp-step = cmp-step prog
  }

module x86-64-chain (prog : Program) = Run (x86-64-sem prog)
