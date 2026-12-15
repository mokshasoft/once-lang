-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.RSigopRun — D643 (plan 0.159): x86-32's machine as the
-- two-address run proof reads it (`TwoAddrRun.TwoAddrSem`). This module gives the registers
-- (`readReg` after `writeReg`), the operands (`readOperand`; a stable one is a register, an immediate,
-- or a word through a base register), a run of a list of instructions at the pc (`StepsAt`: the
-- consecutive steps of `StepLemmas.Steps`, the pc past them), and the `mov`/`add`/`sub`/`imul` (D762) into a
-- register. ★ `x86-32-chain`: `TwoAddrRun.Run`'s `chain-run` at x86-32.
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.X86-32.RSigopRun where

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Nat.Properties using (+-assoc; +-identityʳ)
open import Data.Bool using (Bool; true; false; if_then_else_; T)
import Data.Bool
open import Data.Bool.Properties using (not-involutive)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Properties using (length-++)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String using (String)
import Data.String
import Relation.Nullary.Decidable
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; sym; trans; subst)
open import Once.Target.X86-32.PhysReg using (Reg; eax; ebx; ecx; edx; esi; edi; ebp; esp; showReg)
open import Once.CCC.Target.X86-32.Syntax
open import Once.CCC.Target.X86-32.Semantics
open State
open import Once.Adequacy.ArchCorrectness.X86-32.StepLemmas using (Steps; []; _∷_; fetch-exec; exec-mov; exec-add; exec-sub; exec-cmp; low-set)
open import Once.CCC.Target.X86-32.RegSigop using (eqR; arch; readsO; regOf; mvR; divI; cmpI; imm32-bound; ccOf)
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
import Data.Nat.Properties
import Data.Integer.Base

------------------------------------------------------------------------
-- the registers

eqR-refl : ∀ a → eqR a a ≡ true
eqR-refl eax = refl
eqR-refl ebx = refl
eqR-refl ecx = refl
eqR-refl edx = refl
eqR-refl esi = refl
eqR-refl edi = refl
eqR-refl ebp = refl
eqR-refl esp = refl

-- a register read after a write
rw : ∀ rf t v r → readReg (writeReg rf t v) r ≡ (if eqR r t then v else readReg rf r)
rw rf eax v eax = refl
rw rf eax v ebx = refl
rw rf eax v ecx = refl
rw rf eax v edx = refl
rw rf eax v esi = refl
rw rf eax v edi = refl
rw rf eax v ebp = refl
rw rf eax v esp = refl
rw rf ebx v eax = refl
rw rf ebx v ebx = refl
rw rf ebx v ecx = refl
rw rf ebx v edx = refl
rw rf ebx v esi = refl
rw rf ebx v edi = refl
rw rf ebx v ebp = refl
rw rf ebx v esp = refl
rw rf ecx v eax = refl
rw rf ecx v ebx = refl
rw rf ecx v ecx = refl
rw rf ecx v edx = refl
rw rf ecx v esi = refl
rw rf ecx v edi = refl
rw rf ecx v ebp = refl
rw rf ecx v esp = refl
rw rf edx v eax = refl
rw rf edx v ebx = refl
rw rf edx v ecx = refl
rw rf edx v edx = refl
rw rf edx v esi = refl
rw rf edx v edi = refl
rw rf edx v ebp = refl
rw rf edx v esp = refl
rw rf esi v eax = refl
rw rf esi v ebx = refl
rw rf esi v ecx = refl
rw rf esi v edx = refl
rw rf esi v esi = refl
rw rf esi v edi = refl
rw rf esi v ebp = refl
rw rf esi v esp = refl
rw rf edi v eax = refl
rw rf edi v ebx = refl
rw rf edi v ecx = refl
rw rf edi v edx = refl
rw rf edi v esi = refl
rw rf edi v edi = refl
rw rf edi v ebp = refl
rw rf edi v esp = refl
rw rf ebp v eax = refl
rw rf ebp v ebx = refl
rw rf ebp v ecx = refl
rw rf ebp v edx = refl
rw rf ebp v esi = refl
rw rf ebp v edi = refl
rw rf ebp v ebp = refl
rw rf ebp v esp = refl
rw rf esp v eax = refl
rw rf esp v ebx = refl
rw rf esp v ecx = refl
rw rf esp v edx = refl
rw rf esp v esi = refl
rw rf esp v edi = refl
rw rf esp v ebp = refl
rw rf esp v esp = refl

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
parseReg "%eax" = just eax
parseReg "%ebx" = just ebx
parseReg "%ecx" = just ecx
parseReg "%edx" = just edx
parseReg "%esi" = just esi
parseReg "%edi" = just edi
parseReg "%ebp" = just ebp
parseReg "%esp" = just esp
parseReg _ = nothing

parse-show : ∀ r → parseReg (showReg r) ≡ just r
parse-show eax = refl
parse-show ebx = refl
parse-show ecx = refl
parse-show edx = refl
parse-show esi = refl
parse-show edi = refl
parse-show ebp = refl
parse-show esp = refl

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
                                                       ; flags = updateFlags (readReg (regs s) t W.⊕ v) })
step-add-ro {prog} {s} {t} {o} ft rv = trans (fetch-exec {prog} ft) (exec-add {prog} {s} {reg t} {o} refl rv)

step-sub-ro : ∀ {prog s t o v} → fetch prog (pc s) ≡ just (sub (reg t) o) → readOperand s o ≡ just v
            → step-not-halted prog s ≡ just (record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊖ v) ; pc = pc s + 1
                                                       ; flags = updateFlags (readReg (regs s) t W.⊖ v) })
step-sub-ro {prog} {s} {t} {o} ft rv = trans (fetch-exec {prog} ft) (exec-sub {prog} {s} {reg t} {o} refl rv)

-- D762
step-imul-ro : ∀ {prog s t o v} → fetch prog (pc s) ≡ just (imul t o) → readOperand s o ≡ just v
             → step-not-halted prog s ≡ just (record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊗ v) ; pc = pc s + 1
                                                        ; flags = updateFlags (readReg (regs s) t W.⊗ v) })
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
  , M.rel-upd prog {s} {post} {f} a vf R (λ r → trans (rw (regs s) a (vs s) r) (cong (λ q → if eqR r a then q else readReg (regs s) r) (ve s R)))
  , refl

mov-rr : ∀ prog d x f → M.Blk prog (mov (reg d) (reg x) ∷ []) f (M.upd prog f d (f x))
mov-rr prog d x f = wr-blk prog _ d (λ s → readReg (regs s) x) f (f x) (λ s ft → step-mov-ro {prog} ft refl) (λ s R → R x)

mov-ri : ∀ prog d n f → M.Blk prog (mov (reg d) (imm n) ∷ []) f (M.upd prog f d (W.norm n))
mov-ri prog d n f = wr-blk prog _ d (λ s → W.norm n) f (W.norm n) (λ s ft → step-mov-ro {prog} ft refl) (λ s R → refl)

private
  sgn : ℕ → ℕ
  sgn a = if a W.<ˢ 0 then W.negOne else 0

cltd-blk : ∀ prog f → M.Blk prog (cltd ∷ []) f (M.upd prog f edx (sgn (f eax)))
cltd-blk prog f = wr-blk prog _ edx (λ s → sgn (readReg (regs s) eax)) f _ (λ s ft → fetch-exec {prog} ft) (λ s R → cong sgn (R eax))

-- a move, nothing where the registers are one
private
  mv-blk′ : ∀ prog d x f (b : Bool) → eqR d x ≡ b → M.Blk prog (if b then [] else mov (reg d) (reg x) ∷ []) f (M.upd prog f d (f x))
  mv-blk′ prog d x f true  e s R = s , steps-at-[] , (λ r → trans (R r) (M.upd-self prog f d x e r)) , refl
  mv-blk′ prog d x f false e = mov-rr prog d x f

mv-blk : ∀ prog d x f → M.Blk prog (mvR d x) f (M.upd prog f d (f x))
mv-blk prog d x f = mv-blk′ prog d x f (eqR d x) refl

-- the divide: past its guard (a divisor neither 0 nor −1), the quotient to `eax`, the remainder to `edx`
private
  ∧-false-r : ∀ x → (x Data.Bool.∧ false) ≡ false
  ∧-false-r true  = refl
  ∧-false-r false = refl

idiv-blk : ∀ prog f → (f ecx Data.Nat.≡ᵇ 0) ≡ false → (f ecx Data.Nat.≡ᵇ W.negOne) ≡ false
         → M.Blk prog (idiv (reg ecx) ∷ []) f
                 (M.upd prog (M.upd prog f eax (f eax W./ˢ f ecx)) edx (f eax W.%ˢ f ecx))
idiv-blk prog f z0 z1 s R =
  let a = readReg (regs s) eax
      v = readReg (regs s) ecx
      post = record s { regs = writeReg (writeReg (regs s) eax (a W./ˢ v)) edx (a W.%ˢ v) ; pc = pc s + 1 }
      g = trans (cong₂ (λ p q → p Data.Bool.∨ ((a Data.Nat.≡ᵇ W.intMin) Data.Bool.∧ q))
                       (trans (cong (Data.Nat._≡ᵇ 0) (R ecx)) z0) (trans (cong (Data.Nat._≡ᵇ W.negOne) (R ecx)) z1))
                (∧-false-r (a Data.Nat.≡ᵇ W.intMin))
  in post
   , step-at {prog} (λ ft → trans (fetch-exec {prog} ft) (cong (λ c → if c then nothing else just post) g)) refl refl
   , (λ r → trans (rw _ edx _ r)
                  (cong₂ (λ p q → if eqR r edx then p else q) (cong₂ W._%ˢ_ (R eax) (R ecx))
                         (trans (rw _ eax _ r) (cong₂ (λ p q → if eqR r eax then p else q) (cong₂ W._/ˢ_ (R eax) (R ecx)) (R r)))))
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
  lit-norm k b = Once.Word.WidthLaws.norm-id 32 (Data.Nat.Properties.<-≤-trans b (Data.Nat.Properties.≤-trans bound-neg (Data.Nat.Properties.m∸n≤m W.modulus 1)))

  lit-0 : ∀ k → Data.Nat.suc k Data.Nat.< imm32-bound → (W.norm (Data.Nat.suc k) Data.Nat.≡ᵇ 0) ≡ false
  lit-0 k b = cong (Data.Nat._≡ᵇ 0) (lit-norm k b)

  lit-1 : ∀ k → Data.Nat.suc k Data.Nat.< imm32-bound → (W.norm (Data.Nat.suc k) Data.Nat.≡ᵇ W.negOne) ≡ false
  lit-1 k b = trans (cong (Data.Nat._≡ᵇ W.negOne) (lit-norm k b)) (≡ᵇ-false (Data.Nat.suc k) W.negOne (Data.Nat.Properties.<-≤-trans b bound-neg))

-- the registers the divide writes besides `t` (its dividend pair, the divisor) and the compare's (`edx`)
clob : COp → Reg → List Reg
clob cdiv     t = eax ∷ edx ∷ ecx ∷ []
clob crem     t = eax ∷ edx ∷ ecx ∷ []
clob (ccmp o) t = edx ∷ []
clob cadd     t = []
clob csub     t = []
clob cmul     t = []

private
  ∨-false : ∀ {a b} → (a Data.Bool.∨ b) ≡ false → (a ≡ false) × (b ≡ false)
  ∨-false {false} e = refl , e
  ∨-false {true}  ()

  -- out of the divide's registers
  Out3 : Reg → Set
  Out3 r = (eqR r eax ≡ false) × (eqR r edx ≡ false) × (eqR r ecx ≡ false)

  out3 : ∀ r → inR r (eax ∷ edx ∷ ecx ∷ []) ≡ false → Out3 r
  out3 r e =
    let a = ∨-false e
        b = ∨-false (proj₂ a)
        c = ∨-false (proj₂ b)
    in proj₁ a , proj₁ b , proj₁ c

  clob-div : ∀ b t → clob (divOp b) t ≡ eax ∷ edx ∷ ecx ∷ []
  clob-div false t = refl
  clob-div true  t = refl

-- the dividend to `eax`, its sign to `edx`, the divisor to `ecx`, the divide, the answer to `t`. The models:
div-f3 : Program → State → Reg → ℕ → (Reg → ℕ)
div-f3 prog s t n =
  let f0 = λ r → readReg (regs s) r
      f1 = M.upd prog f0 eax (f0 t)
      f2 = M.upd prog f1 edx (sgn (f1 eax))
  in M.upd prog f2 ecx (W.norm n)

div-f4 : Program → State → Reg → ℕ → (Reg → ℕ)
div-f4 prog s t n = M.upd prog (M.upd prog (div-f3 prog s t n) eax (div-f3 prog s t n eax W./ˢ div-f3 prog s t n ecx)) edx (div-f3 prog s t n eax W.%ˢ div-f3 prog s t n ecx)

div-f5 : Program → State → Reg → ℕ → Bool → (Reg → ℕ)
div-f5 prog s t n b = M.upd prog (div-f4 prog s t n) t (div-f4 prog s t n (if b then edx else eax))

private
  div-run : ∀ prog s t k b → Data.Nat.suc k Data.Nat.< imm32-bound
          → Σ State (λ s′ → StepsAt prog s (divI t (Data.Nat.suc k) b) s′ × M.Rel prog s′ (div-f5 prog s t (Data.Nat.suc k) b) × (memory s′ ≡ memory s))
  div-run prog s t k b bd =
    let f0 = λ r → readReg (regs s) r
    in M.blk-++ prog (mv-blk prog eax t f0) (M.blk-++ prog (cltd-blk prog _) (M.blk-++ prog (mov-ri prog ecx (Data.Nat.suc k) _)
         (M.blk-++ prog (idiv-blk prog (div-f3 prog s t (Data.Nat.suc k)) (lit-0 k bd) (lit-1 k bd)) (mv-blk prog t (if b then edx else eax) (div-f4 prog s t (Data.Nat.suc k)))))) s (λ r → refl)

  div-kept : ∀ prog s t n b r → eqR r t ≡ false → Out3 r → div-f5 prog s t n b r ≡ readReg (regs s) r
  div-kept prog s t n b r et o =
    let f0 = λ r → readReg (regs s) r
        f1 = M.upd prog f0 eax (f0 t)
        f2 = M.upd prog f1 edx (sgn (f1 eax))
        f3 = div-f3 prog s t n
        f4′ = M.upd prog f3 eax (f3 eax W./ˢ f3 ecx)
    in trans (M.upd-miss prog (div-f4 prog s t n) t _ r et) (trans (M.upd-miss prog f4′ edx _ r (proj₁ (proj₂ o))) (trans (M.upd-miss prog f3 eax _ r (proj₁ o))
         (trans (M.upd-miss prog f2 ecx _ r (proj₂ (proj₂ o))) (trans (M.upd-miss prog f1 edx _ r (proj₁ (proj₂ o))) (M.upd-miss prog f0 eax _ r (proj₁ o))))))

  div-val′ : ∀ prog s t n b → div-f4 prog s t n (if b then edx else eax) ≡ opW 32 (divOp b) (readReg (regs s) t) (W.norm n)
  div-val′ prog s t n false = refl
  div-val′ prog s t n true  = refl

-- ★ the divide by a literal
div-step : ∀ prog s t k b → Data.Nat.suc k Data.Nat.< imm32-bound
         → Σ State (λ s′ → StepsAt prog s (divI t (Data.Nat.suc k) b) s′
                × (readReg (regs s′) t ≡ opW 32 (divOp b) (readReg (regs s) t) (Once.Spec.Word.Width.fromℤ 32 (Data.Integer.Base.+_ (Data.Nat.suc k))))
                × (∀ r → eqR r t ≡ false → inR r (clob (divOp b) t) ≡ false → readReg (regs s′) r ≡ readReg (regs s) r)
                × (memory s′ ≡ memory s))
div-step prog s t k b bd =
  let x = div-run prog s t k b bd
      R = proj₁ (proj₂ (proj₂ x))
  in proj₁ x , proj₁ (proj₂ x)
   , trans (R t) (trans (M.upd-hit prog (div-f4 prog s t (Data.Nat.suc k)) t _ t (eqR-refl t)) (div-val′ prog s t (Data.Nat.suc k) b))
   , (λ r et ic → trans (R r) (div-kept prog s t (Data.Nat.suc k) b r et (out3 r (subst (λ K → inR r K ≡ false) (clob-div b t) ic))))
   , proj₂ (proj₂ (proj₂ x))

-- the compare: `cmp t, src` sets ZF and SF, `setcc` writes the condition to `edx`'s low byte (`dl`),
-- `movzb` widens it into `t`
private
  cc-false : ∀ o a v → a Data.Nat.< W.modulus → v Data.Nat.< W.modulus → ∀ c
           → ccHolds (ccOf o false) (mkflags (a Data.Nat.≡ᵇ v) c (a W.<ˢ v)) ≡ Once.Arith.CmpOp.cmp-word 32 o a v
  cc-false c-eq a v va vv c = refl
  cc-false c-ne a v va vv c = refl
  cc-false c-lt a v va vv c = refl
  cc-false c-ge a v va vv c = refl
  cc-false c-gt a v va vv c = sym (Once.Arith.Machine.CmpFlags.gt-flags 32 a v va vv)
  cc-false c-le a v va vv c = trans (sym (not-involutive _)) (cong Data.Bool.not (sym (Once.Arith.Machine.CmpFlags.gt-flags 32 a v va vv)))

  bit≡ : ∀ {c d} → c ≡ d → (if c then 1 else 0) ≡ (if d then 1 else 0)
  bit≡ e = cong (λ c → if c then 1 else 0) e

cmp-step : ∀ prog s t o src v → readOperand s src ≡ just v → readReg (regs s) t Data.Nat.< W.modulus → v Data.Nat.< W.modulus
         → Σ State (λ s′ → StepsAt prog s (cmpI o t src) s′ × (readReg (regs s′) t ≡ Once.Arith.CmpOp.cmp-bit 32 o (readReg (regs s) t) v)
                         × (∀ r → eqR r t ≡ false → inR r (clob (ccmp o) t) ≡ false → readReg (regs s′) r ≡ readReg (regs s) r)
                         × (memory s′ ≡ memory s))
cmp-step prog s t o src v rv ta vb =
  let a = readReg (regs s) t
      F = mkflags (a Data.Nat.≡ᵇ v) (a <ᵇ v) (a W.<ˢ v)
      s₁ = record s { pc = pc s + 1 ; flags = F }
      w = setLow (readReg (regs s) edx) (ccHolds (ccOf o false) F)
      s₂ = record s₁ { regs = writeReg (regs s) edx w ; pc = pc s + 1 + 1 }
      s₃ = record s₂ { regs = writeReg (regs s₂) t (lowByte (readReg (regs s₂) edx)) ; pc = pc s + 1 + 1 + 1 }
  in s₃
   , steps-at-++ {prog} {s} {s₁} {s₃} {cmp (reg t) src ∷ []}
       (step-at {prog} (λ ft → trans (fetch-exec {prog} ft) (exec-cmp {prog} {s} {reg t} {src} refl rv)) refl refl)
       (steps-at-++ {prog} {s₁} {s₂} {s₃} {setcc (ccOf o false) edx ∷ []}
          (step-at {prog} (λ ft → fetch-exec {prog} ft) refl refl)
          (step-at {prog} (λ ft → fetch-exec {prog} ft) refl refl))
   , trans (wr-same (regs s₂) t _)
       (trans (cong lowByte (wr-same (regs s) edx w))
         (trans (low-set (readReg (regs s) edx) (ccHolds (ccOf o false) F)) (bit≡ (cc-false o a v ta vb (a <ᵇ v)))))
   , (λ r et ic → trans (wr-other (regs s₂) t _ r et) (wr-other (regs s) edx w r (proj₁ (∨-false ic))))
   , refl

------------------------------------------------------------------------
-- ★ x86-32 as the two-address machine, running `prog`

x86-32-sem : Program → TwoAddrSem arch
x86-32-sem prog = record
  { bits = 32
  ; bits-wide = 31 , refl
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
               ; flags = updateFlags (readReg (regs s) t W.⊕ v) }
      , step-at {prog} (λ f → step-add-ro {prog} f rv) refl refl , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  ; sub-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊖ v) ; pc = pc s + 1
               ; flags = updateFlags (readReg (regs s) t W.⊖ v) }
      , step-at {prog} (λ f → step-sub-ro {prog} f rv) refl refl , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  ; mul-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊗ v) ; pc = pc s + 1
               ; flags = updateFlags (readReg (regs s) t W.⊗ v) }
      , step-at {prog} (λ f → step-imul-ro {prog} f rv) refl refl , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  ; clob = clob
  ; div-step = div-step prog
  ; cmp-step = cmp-step prog
  }

module x86-32-chain (prog : Program) = Run (x86-32-sem prog)
