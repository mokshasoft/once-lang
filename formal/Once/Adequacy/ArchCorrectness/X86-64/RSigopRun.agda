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

open import Data.Nat.Base using (ℕ; _+_; _≡ᵇ_)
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
open import Once.CCC.Target.X86-64.RegSigop using (eqR; arch; div-arch; readsO; regOf; immOf; cmpI; imm32-bound; ccOf; scaled; scaleN3; mulN)
open import Once.Arith.Machine.TwoAddr using (TwoAddrArch)
open TwoAddrArch arch using (divI)
open import Once.Arith.Machine.ReciprocalRun using (ReciprocalSem)
import Once.Arith.Machine.ReciprocalLaws
import Once.Arith.Machine.AddressWords
open import Once.Arith.Machine.TwoAddrRun using (TwoAddrSem; module Run; module Regs)
open Regs arch using (inR; readsK; readsK-eq; divOp)
open import Once.Arith.Machine.Chain using (COp; cadd; csub; cmul; cdiv; crem; ccmp)
open import Once.Arith.Machine.ChainSem using (opW)
open import Once.Arith.CmpOp using (c-eq; c-ne; c-lt; c-ge; c-gt; c-le)
import Once.Arith.CmpOp
import Once.Arith.Machine.CmpFlags
import Once.Arith.Machine.RegModel
import Once.Arith.Machine.ZeroWalk
open Once.Arith.Machine.ZeroWalk using (ZeroAct; sets; moves; clears)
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

regOf-just : ∀ {o r} → regOf o ≡ just r → o ≡ reg r
regOf-just {reg r} refl = refl
regOf-just {mem _} ()
regOf-just {imm _} ()

-- (plan 0.159) what an instruction does to whose zero test the flag holds (`Arith.Machine.ZeroWalk`)
zero-act : Instr → ZeroAct Reg
zero-act (mov (reg d) o) = moves d (regOf o)
zero-act (sub (reg d) o) = sets d
{-# CATCHALL #-}
zero-act i               = clears

open Once.Arith.Machine.ZeroWalk.Walk eqR zero-act using (walk; walk-++; moved)

-- the zero flag is register `r`'s zero test
ZeroOf : State → Reg → Set
ZeroOf s r = Flags.zf (flags s) ≡ (readReg (regs s) r ≡ᵇ 0)

ZeroM : Maybe Reg → State → Set
ZeroM nothing  s = ⊤
ZeroM (just r) s = ZeroOf s r

-- the code at the pc runs, from a running state, to `s′`, the pc past it, running
RunsAt : Program → State → List Instr → State → Set
RunsAt prog s is s′ = halted s ≡ false → AtPC prog (pc s) is
                    → Steps prog (length is) s s′ × (pc s′ ≡ pc s + length is) × (halted s′ ≡ false)

-- …and the flag holds the zero test the walk says
StepsAt : Program → State → List Instr → State → Set
StepsAt prog s is s′ = RunsAt prog s is s′ × (∀ m → ZeroM m s → ZeroM (walk m is) s′)

steps-at-[] : ∀ {prog s} → StepsAt prog s [] s
steps-at-[] {s = s} = (λ h _ → [] , sym (+-identityʳ (pc s)) , h) , (λ m z → z)

steps-at-++ : ∀ {prog s₁ s₂ s₃ is js} → StepsAt prog s₁ is s₂ → StepsAt prog s₂ js s₃ → StepsAt prog s₁ (is ++ js) s₃
steps-at-++ {prog} {s₁} {s₂} {s₃} {is} {js} (f₁ , z₁) (f₂ , z₂) =
  (λ h a →
    let sp = at-split prog (pc s₁) is js a
        r₁ = f₁ h (proj₁ sp)
        r₂ = f₂ (proj₂ (proj₂ r₁)) (subst (λ q → AtPC prog q js) (sym (proj₁ (proj₂ r₁))) (proj₂ sp))
    in subst (λ k → Steps prog k s₁ s₃) (sym (length-++ is)) (steps-cat (proj₁ r₁) (proj₁ r₂))
       , trans (proj₁ (proj₂ r₂)) (trans (cong (_+ length js) (proj₁ (proj₂ r₁)))
           (trans (+-assoc (pc s₁) (length is) (length js)) (cong (pc s₁ +_) (sym (length-++ is)))))
       , proj₂ (proj₂ r₂))
  , (λ m z → subst (λ q → ZeroM q s₃) (sym (walk-++ m is js)) (z₂ (walk m is) (z₁ m z)))

-- one non-halting step, and what it does to the flag
step-at : ∀ {prog s s′ i} → (fetch prog (pc s) ≡ just i → step-not-halted prog s ≡ just s′)
        → halted s′ ≡ halted s → pc s′ ≡ pc s + 1 → (∀ m → ZeroM m s → ZeroM (walk m (i ∷ [])) s′) → StepsAt prog s (i ∷ []) s′
step-at st hh pp z = (λ h (f , _) → ((h , st f , trans hh h) ∷ []) , pp , trans hh h) , z

-- a move: from the register the flag is of, the fact moves along
zero-mov : ∀ s t o v p → readOperand s o ≡ just v → ∀ m → ZeroM m s
         → ZeroM (walk m (mov (reg t) o ∷ [])) (record s { regs = writeReg (regs s) t v ; pc = p })
zero-mov s t o v p rv m z = go (regOf o) m refl z
  where
    from : ∀ x r b → regOf o ≡ just x → eqR x r ≡ b → ZeroOf s r
         → ZeroM (if b then just t else nothing) (record s { regs = writeReg (regs s) t v ; pc = p })
    from x r false e q z = tt
    from x r true  e q z = trans z (cong (_≡ᵇ 0) (sym (trans (wr-same (regs s) t v)
      (trans (just-inj (trans (sym rv) (cong (readOperand s) (regOf-just e)))) (cong (readReg (regs s)) (eqR-true {x} {r} q))))))

    go : ∀ mx m → regOf o ≡ mx → ZeroM m s → ZeroM (moved t mx m) (record s { regs = writeReg (regs s) t v ; pc = p })
    go (just x) (just r) e z = from x r (eqR x r) e refl z
    go (just x) nothing  e z = tt
    go nothing  m        e z = tt

-- a subtraction sets it
zero-sub : ∀ s t w d p → ZeroOf (record s { regs = writeReg (regs s) t w ; pc = p ; flags = updateFlags w d }) t
zero-sub s t w d p = cong (_≡ᵇ 0) (sym (wr-same (regs s) t w))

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

immOf-just : ∀ {o n} → immOf o ≡ just n → o ≡ imm n
immOf-just {imm n} refl = refl
immOf-just {reg _} ()
immOf-just {mem _} ()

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

-- one instruction writing `vs s` to `a`, its word `vf` in the model (and the flags as it leaves them)
wr-blk : ∀ prog i a (vs : State → ℕ) (fl : State → Flags) f vf
       → (∀ s → fetch prog (pc s) ≡ just i → step-not-halted prog s ≡ just (record s { regs = writeReg (regs s) a (vs s) ; pc = pc s + 1 ; flags = fl s }))
       → (∀ s → M.Rel prog s f → vs s ≡ vf)
       → (∀ s m → ZeroM m s → ZeroM (walk m (i ∷ [])) (record s { regs = writeReg (regs s) a (vs s) ; pc = pc s + 1 ; flags = fl s }))
       → M.Blk prog (i ∷ []) f (M.upd prog f a vf)
wr-blk prog i a vs fl f vf st ve z s R =
  let post = record s { regs = writeReg (regs s) a (vs s) ; pc = pc s + 1 ; flags = fl s }
  in post
  , step-at {prog} (st s) refl refl (z s)
  , M.rel-upd prog {s} {post} {f} a vf R (λ r → trans (rd-wr (regs s) a (vs s) r) (cong (λ q → if eqR r a then q else readReg (regs s) r) (ve s R)))
  , refl

-- an instruction whose word is a function of the registers it reads
module Blocks (prog : Program) where
  private
    module AW = Once.Arith.Machine.AddressWords 64
    module RL = Once.Arith.Machine.ReciprocalLaws 64 63 refl

    -- the same model, the written word spelled otherwise
    to : ∀ d {is f v w} → v ≡ w → M.Blk prog is f (M.upd prog f d v) → M.Blk prog is f (M.upd prog f d w)
    to d {is} {f} e b = subst (λ q → M.Blk prog is f (M.upd prog f d q)) e b

  mov-rr : ∀ d x f → M.Blk prog (mov (reg d) (reg x) ∷ []) f (M.upd prog f d (f x))
  mov-rr d x f = wr-blk prog _ d (λ s → readReg (regs s) x) flags f (f x) (λ s ft → step-mov-ro {prog} ft refl) (λ s R → R x) (λ s → zero-mov s d (reg x) (readReg (regs s) x) (pc s + 1) refl)

  mov-ri : ∀ d n f → M.Blk prog (mov (reg d) (imm n) ∷ []) f (M.upd prog f d (W.norm n))
  mov-ri d n f = wr-blk prog _ d (λ s → W.norm n) flags f (W.norm n) (λ s ft → step-mov-ro {prog} ft refl) (λ s R → refl) (λ s → zero-mov s d (imm n) (W.norm n) (pc s + 1) refl)

  sub-rr : ∀ d x f → M.Blk prog (sub (reg d) (reg x) ∷ []) f (M.upd prog f d (f d W.⊖ f x))
  sub-rr d x f = wr-blk prog _ d (λ s → readReg (regs s) d W.⊖ readReg (regs s) x) (λ s → updateFlags (readReg (regs s) d W.⊖ readReg (regs s) x) (readReg (regs s) d))
                   f _ (λ s ft → step-sub-ro {prog} ft refl) (λ s R → cong₂ W._⊖_ (R d) (R x))
                   (λ s m _ → zero-sub s d (readReg (regs s) d W.⊖ readReg (regs s) x) (readReg (regs s) d) (pc s + 1))

  sar-r : ∀ d n f → M.Blk prog (sar d n ∷ []) f (M.upd prog f d (RL.sarW (f d) n))
  sar-r d n f = wr-blk prog _ d (λ s → RL.sarW (readReg (regs s) d) n) flags f _ (λ s ft → fetch-exec {prog} ft) (λ s R → cong (λ w → RL.sarW w n) (R d)) (λ _ _ _ → tt)

  lea-r : ∀ d x y c k f → M.Blk prog (leax d x y c k ∷ []) f (M.upd prog f d (f x W.⊕ f y W.⊗ W.norm c W.⊕ W.norm k))
  lea-r d x y c k f = wr-blk prog _ d (λ s → readReg (regs s) x W.⊕ readReg (regs s) y W.⊗ W.norm c W.⊕ W.norm k) flags f _ (λ s ft → fetch-exec {prog} ft)
                        (λ s R → cong₂ (λ u v → u W.⊕ v W.⊗ W.norm c W.⊕ W.norm k) (R x) (R y)) (λ _ _ _ → tt)

  -- a sum in a third register
  add-r3 : ∀ d x y f → M.Blk prog (leax d x y 1 0 ∷ []) f (M.upd prog f d (f x W.⊕ f y))
  add-r3 d x y f = to d (AW.sum-form (f x) (f y)) (lea-r d x y 1 0 f)

  -- a sum and a literal in a third register
  add-rk3 : ∀ d x y k f → M.Blk prog (leax d x y 1 k ∷ []) f (M.upd prog f d (f x W.⊕ f y W.⊕ W.norm k))
  add-rk3 d x y k f = to d (AW.sum-k-form (f x) (f y) k) (lea-r d x y 1 k f)

  add-n3 : ∀ d x k f → M.Blk prog (leai d x k ∷ []) f (M.upd prog f d (f x W.⊕ W.norm k))
  add-n3 d x k f = wr-blk prog _ d (λ s → readReg (regs s) x W.⊕ W.norm k) flags f _ (λ s ft → fetch-exec {prog} ft) (λ s R → cong (W._⊕ W.norm k) (R x)) (λ _ _ _ → tt)

  -- `x · n + k`, `n` a factor an address takes
  scale-r : ∀ d x n k f → scaled n ≡ true → M.Blk prog (scaleN3 d x n k ∷ []) f (M.upd prog f d (f x W.⊗ W.norm n W.⊕ W.norm k))
  scale-r d x 0                   k f ()
  scale-r d x (Data.Nat.suc p) k f e = to d (cong (W._⊕ W.norm k) (AW.scale-form (f x) p)) (lea-r d x x p k f)

  mul-rn : ∀ d x n f → M.Blk prog (mulN d x n ∷ []) f (M.upd prog f d (f x W.⊗ W.norm n))
  mul-rn d x n f = go (scaled n) refl
    where
      go : ∀ c → scaled n ≡ c → M.Blk prog ((if c then scaleN3 d x n 0 else imul3 d x n) ∷ []) f (M.upd prog f d (f x W.⊗ W.norm n))
      go true  e = to d (AW.⊕-0 (f x W.⊗ W.norm n) (Once.Word.WidthLaws.norm-range 64 (f x Data.Nat.* W.norm n))) (scale-r d x n 0 f e)
      go false e = wr-blk prog _ d (λ s → readReg (regs s) x W.⊗ W.norm n) flags f _ (λ s ft → fetch-exec {prog} ft) (λ s R → cong (W._⊗ W.norm n) (R x)) (λ _ _ _ → tt)

  -- the signed product's two words, to `rax` and `rdx`
  mul-hi : ∀ a f → Σ ℕ (λ l → M.Blk prog (imul1 a ∷ []) f (M.upd prog (M.upd prog f rax l) rdx (RL.highW (f rax) (f a))))
  mul-hi a f = low (f rax) (f a) , λ s R →
      let u = readReg (regs s) rax
          v = readReg (regs s) a
      in record s { regs = writeReg (writeReg (regs s) rax (low u v)) rdx (RL.highW u v) ; pc = pc s + 1 }
       , step-at {prog} (λ ft → fetch-exec {prog} ft) refl refl (λ _ _ → tt)
       , (λ r → trans (rd-wr _ rdx _ r)
                  (cong₂ (λ p q → if eqR r rdx then p else q) (cong₂ RL.highW (R rax) (R a))
                     (trans (rd-wr _ rax _ r) (cong₂ (λ p q → if eqR r rax then p else q) (cong₂ low (R rax) (R a)) (R r)))))
       , refl
    where
      low : ℕ → ℕ → ℕ
      low u v = W.fromℤ (W.toℤ u Data.Integer.Base.* W.toℤ v)

-- ★ x86-64 as the machine the reciprocal's division runs on
recip-sem : (prog : Program) → ReciprocalSem div-arch
recip-sem prog = record
  { b = 63 ; bits-wide = refl ; S = State ; get = λ s r → readReg (regs s) r
  ; Same = λ s s′ → memory s′ ≡ memory s ; same-refl = refl ; same-trans = λ e₁ e₂ → trans e₂ e₁
  ; Steps = StepsAt prog ; steps-[] = steps-at-[] ; steps-++ = steps-at-++
  ; eqR-true = eqR-true ; eqR-refl = eqR-refl ; lo-hi = refl ; tmp-lo = refl ; tmp-hi = refl
  ; movR-blk = mov-rr ; movN-blk = mov-ri ; mulHi-blk = mul-hi ; subR-blk = sub-rr ; addR-blk = add-r3 ; sarN-blk = sar-r ; mulN-blk = mul-rn }
  where open Blocks prog

-- the registers an op's code writes besides its target: the divide's three, the compare's spare
clob : COp → Reg → List Reg
clob cdiv     t = rax ∷ rdx ∷ r11 ∷ []
clob crem     t = rax ∷ rdx ∷ r11 ∷ []
clob (ccmp o) t = rdx ∷ []
clob cadd     t = []
clob csub     t = []
clob cmul     t = []

private
  ∨-false : ∀ {a b} → (a Data.Bool.∨ b) ≡ false → (a ≡ false) × (b ≡ false)
  ∨-false {false} e = refl , e
  ∨-false {true}  ()

-- ★ one written register, as the chain's run reads a step
WrPost : Program → State → List Instr → Reg → ℕ → Set
WrPost prog s is t v = Σ State (λ s′ → StepsAt prog s is s′ × (readReg (regs s′) t ≡ v)
                                     × (∀ r → eqR r t ≡ false → readReg (regs s′) r ≡ readReg (regs s) r) × (memory s′ ≡ memory s))

wr-post : ∀ prog s t {is v} → M.Blk prog is (readReg (regs s)) (M.upd prog (readReg (regs s)) t v) → WrPost prog s is t v
wr-post prog s t {is} {v} b =
  let f = λ r → readReg (regs s) r
      x = b s (λ r → refl)
      R = proj₁ (proj₂ (proj₂ x))
  in proj₁ x , proj₁ (proj₂ x) , trans (R t) (M.upd-hit prog f t v t (eqR-refl t)) , (λ r e → trans (R r) (M.upd-miss prog f t v r e)) , proj₂ (proj₂ (proj₂ x))

-- ★ the divide by a literal
div-step : ∀ prog s t a k b → Data.Nat.suc k Data.Nat.< imm32-bound → readReg (regs s) a Data.Nat.< W.modulus
         → Σ State (λ s′ → StepsAt prog s (divI t a (Data.Nat.suc k) b) s′
                × (readReg (regs s′) t ≡ opW 64 (divOp b) (readReg (regs s) a) (W.fromℤ (Data.Integer.Base.+_ (Data.Nat.suc k))))
                × (∀ r → eqR r t ≡ false → inR r (clob (divOp b) t) ≡ false → readReg (regs s′) r ≡ readReg (regs s) r)
                × (memory s′ ≡ memory s))
div-step prog s t a k b bd ab =
  let (g , bl , gt , kp) = Once.Arith.Machine.ReciprocalRun.Run.divide-blk (recip-sem prog) t a k b (λ r → readReg (regs s) r) (Data.Nat.Properties.<-≤-trans bd below-half) ab
      (s′ , st , R , sm) = bl s (λ r → refl)
  in s′ , st , trans (R t) (trans gt (ans-op b)) , (λ r et ic → trans (R r) (kp r et (out b r ic))) , sm
  where
    below-half : imm32-bound Data.Nat.≤ (Once.Spec.Word.Width.half 64)
    below-half = Data.Nat.Properties.≤ᵇ⇒≤ imm32-bound (Once.Spec.Word.Width.half 64) tt

    ans-op : ∀ b → Once.Arith.Machine.ReciprocalRun.Run.ans (recip-sem prog) b (readReg (regs s) a) (Data.Nat.suc k)
                 ≡ opW 64 (divOp b) (readReg (regs s) a) (W.fromℤ (Data.Integer.Base.+_ (Data.Nat.suc k)))
    ans-op false = refl
    ans-op true  = refl

    three : ∀ r → inR r (rax ∷ rdx ∷ r11 ∷ []) ≡ false → (eqR r rax ≡ false) × (eqR r rdx ≡ false) × (eqR r r11 ≡ false)
    three r e = let x = ∨-false e ; y = ∨-false (proj₂ x) ; z = ∨-false (proj₂ y) in proj₁ x , proj₁ y , proj₁ z

    out : ∀ b r → inR r (clob (divOp b) t) ≡ false → (eqR r rax ≡ false) × (eqR r rdx ≡ false) × (eqR r r11 ≡ false)
    out false r e = three r e
    out true  r e = three r e

-- the compare: `cmp t, src` sets ZF and SF, `setcc` writes the condition to `rdx`'s low byte, `movzb` widens it into `t`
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
      w = setLow (readReg (regs s) rdx) (ccHolds (ccOf o false) F)
      s₂ = record s₁ { regs = writeReg (regs s) rdx w ; pc = pc s + 1 + 1 }
      s₃ = record s₂ { regs = writeReg (regs s₂) t (lowByte (readReg (regs s₂) rdx)) ; pc = pc s + 1 + 1 + 1 }
  in s₃
   , steps-at-++ {prog} {s} {s₁} {s₃} {cmp (reg t) src ∷ []}
       (step-at {prog} (λ ft → trans (fetch-exec {prog} ft) (exec-cmp {prog} {s} {reg t} {src} refl rv)) refl refl (λ _ _ → tt))
       (steps-at-++ {prog} {s₁} {s₂} {s₃} {setcc (ccOf o false) rdx ∷ []}
          (step-at {prog} (λ ft → fetch-exec {prog} ft) refl refl (λ _ _ → tt))
          (step-at {prog} (λ ft → fetch-exec {prog} ft) refl refl (λ _ _ → tt)))
   , trans (wr-same (regs s₂) t _)
       (trans (cong lowByte (wr-same (regs s) rdx w))
         (trans (low-set (readReg (regs s) rdx) (ccHolds (ccOf o false) F)) (bit≡ (cc-false o a v ta vb (a <ᵇ v)))))
   , (λ r et ic → trans (wr-other (regs s₂) t _ r et) (wr-other (regs s) rdx w r (proj₁ (∨-false ic))))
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
      , step-at {prog} (λ f → step-mov-ro {prog} f rv) refl refl (zero-mov s t o v (pc s + 1) rv) , wr-same (regs s) t v , (λ r e → wr-other (regs s) t v r e) , refl
  ; add-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊕ v) ; pc = pc s + 1
               ; flags = updateFlags (readReg (regs s) t W.⊕ v) (readReg (regs s) t) }
      , step-at {prog} (λ f → step-add-ro {prog} f rv) refl refl (λ _ _ → tt) , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  ; sub-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊖ v) ; pc = pc s + 1
               ; flags = updateFlags (readReg (regs s) t W.⊖ v) (readReg (regs s) t) }
      , step-at {prog} (λ f → step-sub-ro {prog} f rv) refl refl (λ _ _ → zero-sub s t (readReg (regs s) t W.⊖ v) (readReg (regs s) t) (pc s + 1)) , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  ; mul-step = λ s t o v rv →
      record s { regs = writeReg (regs s) t (readReg (regs s) t W.⊗ v) ; pc = pc s + 1
               ; flags = updateFlags (readReg (regs s) t W.⊗ v) (readReg (regs s) t) }
      , step-at {prog} (λ f → step-imul-ro {prog} f rv) refl refl (λ _ _ → tt) , wr-same (regs s) t _ , (λ r e → wr-other (regs s) t _ r e) , refl
  ; immOf-just = immOf-just
  ; addR3-step = λ s t a b → wr-post prog s t (Blocks.add-r3 prog t a b _)
  ; addN3-step = λ s t a k → wr-post prog s t (Blocks.add-n3 prog t a k _)
  ; mulN3-step = λ s t a n → wr-post prog s t (Blocks.mul-rn prog t a n _)
  ; scaleN3-step = λ s t a n k e → wr-post prog s t (Blocks.scale-r prog t a n k _ e)
  ; addRK3-step = λ s t a b k → wr-post prog s t (Blocks.add-rk3 prog t a b k _)
  ; clob = clob
  ; div-step = div-step prog
  ; cmp-step = cmp-step prog
  }

module x86-64-chain (prog : Program) = Run (x86-64-sem prog)

-- ★ (plan 0.159) past the code of a chain whose last operation subtracts, the zero flag is the answer's zero test
chain-zero : ∀ prog rs d c → Once.Arith.Machine.ZeroWalk.LastZ (Once.Arith.Machine.Chain.Chain.rest c)
           → walk nothing (Once.Arith.Machine.TwoAddr.TwoAddr.chainCode arch rs d c) ≡ just d
chain-zero prog = CZ.chainCode-zero
  where
    module DZ = Once.Arith.Machine.ZeroWalk.DivideZero.Ends div-arch zero-act eqR-refl (λ {a} {b} → eqR-true {a} {b}) (λ _ _ → refl) (λ _ _ → refl)
    module CZ = Once.Arith.Machine.ZeroWalk.ChainZero.Ends (x86-64-sem prog) zero-act eqR-refl (λ _ → refl) (λ _ _ → refl) (λ _ _ → refl) DZ.divide-zero
