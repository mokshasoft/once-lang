-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Machine.ReadLocal (was `ReadLocal`, T4b) — plan 0.159 R4 (f) (D543): ★ THE FLAT READER
-- IS LOCAL.
--
-- `readTyped A loc` follows no pointer (a base value holds none, plan 0.123
-- B.4 α): it reads the `tsize A` words from `loc`. So two states that agree
-- on those words read the same value. This is the core of the sigop's
-- locality for R4: the VCode machine and the emitted image run the same
-- sigop on states that agree on its argument's buffer words (both just
-- wrote them) but not on the rest of the frame (the names' slots).
--
-- From it (`Sig`, `SigStep`): a sigop step on states agreeing on `Input1`,
-- `Output`, the log, the fault flag and the argument's window leaves the
-- same `Output` word, halt, fault and log, and keeps ANY agreement of the
-- memory (`Agree P`: the same answer is stored at the same place; a write
-- changes a location as a function of its own old word, `write-agree`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _⊔_; s≤s; z≤n)
import Data.Nat
open import Data.Nat.Properties using (+-assoc; +-comm; m≤m+n; m≤m⊔n; m≤n⊔m; <-≤-trans)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; subst; sym; trans)
open import Once.Spec.Type using (Ty; var; Unit; Void; _*_; _⇒[_]_; μ; ν; Int; Float)
import Once.Spec.Type
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.SMCore using (LocState; offsetLoc; sucLoc; StoredValue; SV-Tag; SV-Ptr; SV-Lit; SV-Code; module AbstractExec; module MemOps)
open import Once.Memory.HeapAddress using (heap-loc)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)

module Once.LinCore.Machine.ReadLocal {FS : FrameSemantics} where

open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (readTyped; tsize; readTyped-sum; readTyped-int; readTyped-float; combine-typed)

-- offsets compose
offset-+ : ∀ (loc : ValueLocation FS) a b → offsetLoc (offsetLoc loc a) b ≡ offsetLoc loc (b + a)
offset-+ (AtStack f k)              a b = cong (AtStack f) (sym (+-assoc b a k))
offset-+ (AtDynamic (heap-loc r o)) a b = cong (λ n → AtDynamic (heap-loc r n)) (sym (+-assoc b a o))

-- the `n` words from `loc` agree in two states
Win : LocState FS → LocState FS → ValueLocation FS → ℕ → Set
Win s₁ s₂ loc n = ∀ i → i < n → readLoc s₁ (offsetLoc loc i) ≡ readLoc s₂ (offsetLoc loc i)

-- a window's part: its first `m` words, the words past its first `a`
win-≤ : ∀ s₁ s₂ loc {m n} → m Data.Nat.≤ n → Win s₁ s₂ loc n → Win s₁ s₂ loc m
win-≤ s₁ s₂ loc le w i lt = w i (<-≤-trans lt le)

win-past : ∀ s₁ s₂ loc a n → Win s₁ s₂ loc (a + n) → Win s₁ s₂ (offsetLoc loc a) n
win-past s₁ s₂ loc a n w i lt =
  subst (λ l → readLoc s₁ l ≡ readLoc s₂ l) (sym (offset-+ loc a i))
        (w (i + a) (subst (i + a <_) (+-comm n a) (+-monoˡ lt)))
  where
    open import Data.Nat.Properties using (+-monoˡ-<)
    +-monoˡ : i < n → i + a < n + a
    +-monoˡ l = +-monoˡ-< a l

-- the first word (`offsetLoc loc 0` is `loc`)
offset-0 : ∀ (loc : ValueLocation FS) → offsetLoc loc 0 ≡ loc
offset-0 (AtStack f k)              = refl
offset-0 (AtDynamic (heap-loc r o)) = refl

win-0 : ∀ s₁ s₂ loc {n} → Win s₁ s₂ loc (suc n) → readLoc s₁ loc ≡ readLoc s₂ loc
win-0 s₁ s₂ loc w = subst (λ l → readLoc s₁ l ≡ readLoc s₂ l) (offset-0 loc) (w 0 (s≤s z≤n))

offset-1 : ∀ (loc : ValueLocation FS) → offsetLoc loc 1 ≡ sucLoc loc
offset-1 (AtStack f k)              = refl
offset-1 (AtDynamic (heap-loc r o)) = refl

cong₃ : ∀ {X Y Z W : Set} (f : X → Y → Z → W) {x x′ y y′ z z′} → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
cong₃ f refl refl refl = refl

-- a sum's payload readers are given the payload word, and these ignore it
sum-p : ∀ {A B : Ty 0} (x : Maybe (⟦ A ⟧)) (y : Maybe (⟦ B ⟧)) t p p′
      → readTyped-sum (λ _ → x) (λ _ → y) t p ≡ readTyped-sum (λ _ → x) (λ _ → y) t p′
sum-p x y (just (SV-Tag zero))          p p′ = refl
sum-p x y (just (SV-Tag (suc zero)))    p p′ = refl
sum-p x y (just (SV-Tag (suc (suc _)))) p p′ = refl
sum-p x y (just (SV-Ptr _))             p p′ = refl
sum-p x y (just (SV-Lit _ _))           p p′ = refl
sum-p x y (just (SV-Code _))            p p′ = refl
sum-p x y nothing                       p p′ = refl

-- ★★ THE READER IS LOCAL
readTyped-local : ∀ (A : Ty 0) {s₁ s₂ : LocState FS} (loc : ValueLocation FS)
                → Win s₁ s₂ loc (tsize A) → readTyped A loc s₁ ≡ readTyped A loc s₂
readTyped-local (var ())
readTyped-local Unit          loc w = refl
readTyped-local Void          loc w = refl
readTyped-local Int   {s₁} {s₂} loc w = cong readTyped-int (win-0 s₁ s₂ loc w)
readTyped-local Float {s₁} {s₂} loc w = cong readTyped-float (win-0 s₁ s₂ loc w)
readTyped-local (A * B) {s₁} {s₂} loc w =
  cong₂ combine-typed (readTyped-local A loc (win-≤ s₁ s₂ loc (m≤m+n (tsize A) (tsize B)) w))
                      (readTyped-local B (offsetLoc loc (tsize A)) (win-past s₁ s₂ loc (tsize A) (tsize B) w))
readTyped-local (A Once.Spec.Type.+ B) {s₁} {s₂} loc w =
  trans (sum-p (readTyped A (sucLoc loc) s₁) (readTyped B (sucLoc loc) s₁) (readLoc s₁ loc) (readLoc s₁ (sucLoc loc)) (readLoc s₂ (sucLoc loc)))
        (cong₃ (λ x y t → readTyped-sum (λ _ → x) (λ _ → y) t (readLoc s₂ (sucLoc loc)))
               (readTyped-local A (sucLoc loc) (win-≤ s₁ s₂ (sucLoc loc) (m≤m⊔n (tsize A) (tsize B)) w₁))
               (readTyped-local B (sucLoc loc) (win-≤ s₁ s₂ (sucLoc loc) (m≤n⊔m (tsize A) (tsize B)) w₁))
               (win-0 s₁ s₂ loc w))
  where
    w₁ : Win s₁ s₂ (sucLoc loc) (tsize A ⊔ tsize B)
    w₁ = subst (λ l → Win s₁ s₂ l (tsize A ⊔ tsize B)) (offset-1 loc) (win-past s₁ s₂ loc 1 (tsize A ⊔ tsize B) w)
readTyped-local (A ⇒[ k ] B)  loc w = refl
readTyped-local (μ F)         loc w = refl
readTyped-local (ν F n)       loc w = refl

------------------------------------------------------------------------
-- ★ AN ARGUMENT DECODES THE SAME from states agreeing on its window
------------------------------------------------------------------------

open import Once.Spec.Type using (Base; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+; ∅ₖ)
open import Once.Type using (fits-int; fits-float)
open AbstractExec {FS} using (decode-at)

decode-local : ∀ {A} (b : Base ∅ₖ A) (v : StoredValue FS) (s₁ s₂ : LocState FS)
             → (∀ loc → v ≡ SV-Ptr loc → Win s₁ s₂ loc (tsize A)) → decode-at b v s₁ ≡ decode-at b v s₂
decode-local (b-var {i = ()} _)
decode-local b-Unit                         v                      s₁ s₂ w = refl
decode-local b-Void                         v                      s₁ s₂ w = refl
decode-local b-Int                          (SV-Lit fits-int x)    s₁ s₂ w = refl
decode-local b-Int                          (SV-Lit fits-float x)  s₁ s₂ w = refl
decode-local b-Int                          (SV-Ptr l)             s₁ s₂ w = refl
decode-local b-Int                          (SV-Tag t)             s₁ s₂ w = refl
decode-local b-Int                          (SV-Code c)            s₁ s₂ w = refl
decode-local b-Float                        (SV-Lit fits-int x)    s₁ s₂ w = refl
decode-local b-Float                        (SV-Lit fits-float x)  s₁ s₂ w = refl
decode-local b-Float                        (SV-Ptr l)             s₁ s₂ w = refl
decode-local b-Float                        (SV-Tag t)             s₁ s₂ w = refl
decode-local b-Float                        (SV-Code c)            s₁ s₂ w = refl
decode-local {A} (b-* p q)                  (SV-Ptr l)             s₁ s₂ w = readTyped-local A l (w l refl)
decode-local (b-* p q)                      (SV-Lit f x)           s₁ s₂ w = refl
decode-local (b-* p q)                      (SV-Tag t)             s₁ s₂ w = refl
decode-local (b-* p q)                      (SV-Code c)            s₁ s₂ w = refl
decode-local {A} (b-+ p q)                  (SV-Ptr l)             s₁ s₂ w = readTyped-local A l (w l refl)
decode-local (b-+ p q)                      (SV-Lit f x)           s₁ s₂ w = refl
decode-local (b-+ p q)                      (SV-Tag t)             s₁ s₂ w = refl
decode-local (b-+ p q)                      (SV-Code c)            s₁ s₂ w = refl

------------------------------------------------------------------------
-- ★★ A SIGOP IS LOCAL: on states agreeing on `Input1`, `Output`, the log,
-- and the argument's window, it gives the same output, events, halt and
-- fault, answer, and gate (its store writes the same words: `sigop-answer`
-- at the same `Output`).
------------------------------------------------------------------------

open import Once.SigOp.Info using (SigOpInfo; EffectShape; Pure; Emits; Halts; Answers; module SigOpInfo)
open import Once.CCC.Machine.SMCore using (readReg; Input1; Output; sv-as-loc; module LocState; AllocState)
open import Relation.Nullary using (yes; no)
open AbstractExec {FS}
  using ( exec-sigop-output-of; sigop-events-of; exec-sigop-halts-of; exec-sigop-faults-of; sigop-answer-of
        ; pure-sigop-out-aux; pure-sigop-out-val; call-sigop-val; call-sigop-ans; call-sigop-ans-at; call-sigop-dec
        ; call-ans-at; pure-ans-at; events-at-arg; unread?; machine-events; sigop-gate; arg-words; ans-words; ans-had )
open Once.CCC.Machine.SMCore.ExecFinal {FS} using (range-ok; ans-ok; after-arg; live-frames)
open import Data.Bool using (Bool; _∧_; _∨_; not; true; false; if_then_else_)
open import Once.Type using (fits-in-reg?)

module Sig {A B : Ty 0} (si : SigOpInfo A B) (s₁ s₂ : LocState FS)
           (i1 : readReg (LocState.regs s₁) Input1 ≡ readReg (LocState.regs s₂) Input1)
           (o1 : Once.CCC.Machine.SMCore.in-memory? B ≡ true → readReg (LocState.regs s₁) Output ≡ readReg (LocState.regs s₂) Output)
           (lg : LocState.ev-log s₁ ≡ LocState.ev-log s₂)
           (win : ∀ loc → readReg (LocState.regs s₁) Input1 ≡ SV-Ptr loc → Win s₁ s₂ loc (tsize A))
           -- D770: the gate's register checks alike
           (rk : AbstractExec.sigop-regs-ok {FS} B s₁ ≡ AbstractExec.sigop-regs-ok {FS} B s₂) where
  open SigOpInfo si using (baseA)

  r₁ r₂ : StoredValue FS
  r₁ = readReg (LocState.regs s₁) Input1
  r₂ = readReg (LocState.regs s₂) Input1

  -- ★ the argument
  dec : decode-at baseA r₁ s₁ ≡ decode-at baseA r₂ s₂
  dec = trans (decode-local baseA r₁ s₁ s₂ win) (cong (λ v → decode-at baseA v s₂) i1)

  -- ★ the events, the halt and the fault
  events : ∀ (e : EffectShape B) → sigop-events-of e si s₁ ≡ sigop-events-of e si s₂
  events Pure        = refl
  events (Emits x)   = cong (events-at-arg si) dec
  events (Halts x)   = cong (events-at-arg si) dec
  events Answers     = cong (events-at-arg si) dec

  faults : ∀ (e : EffectShape B) → exec-sigop-faults-of e si s₁ ≡ exec-sigop-faults-of e si s₂
  faults Pure      = cong unread? dec
  faults (Emits x) = cong unread? dec
  faults (Halts x) = cong unread? dec
  faults Answers   = cong unread? dec

  halts : ∀ (e : EffectShape B) → exec-sigop-halts-of e si s₁ ≡ exec-sigop-halts-of e si s₂
  halts Pure      = faults Pure
  halts (Emits x) = faults (Emits x)
  halts (Halts x) = refl
  halts Answers   = faults Answers

  -- ★ the answer (an answering sigop's reads the log)
  call-at : ∀ d x → call-ans-at si s₁ d x ≡ call-ans-at si s₂ d x
  call-at (yes p) (just a) = cong (λ l → call-ans-at si (record s₁ { ev-log = l }) (yes p) (just a)) lg
  call-at (yes p) nothing  = refl
  call-at (no q)  x        = refl

  answer : ∀ (e : EffectShape B) → sigop-answer-of e si s₁ ≡ sigop-answer-of e si s₂
  answer Pure      = cong (pure-ans-at si) dec
  answer Answers   = trans (call-at (call-sigop-dec si) _) (cong (call-ans-at si s₂ (call-sigop-dec si)) dec)
  answer (Emits x) = refl
  answer (Halts x) = refl

  -- ★ the output register's word
  -- (D562) the output register is read only for an answer no register holds; then it is in memory
  OutOK : Set
  OutOK = fits-in-reg? B ≡ nothing → Once.CCC.Machine.SMCore.in-memory? B ≡ true

  pure-out : OutOK → ∀ fit → fits-in-reg? B ≡ fit → ∀ (v : StoredValue FS) → v ≡ r₁
           → pure-sigop-out-aux si s₁ fit (sv-as-loc v) ≡ pure-sigop-out-aux si s₂ fit (sv-as-loc v)
  pure-out ok nothing  fe v            e = o1 (ok fe)
  pure-out ok (just f) fe (SV-Ptr l)    e = cong (pure-sigop-out-val si f) (readTyped-local A l (win l (sym e)))
  pure-out ok (just f) fe (SV-Lit p x)  e = cong (λ r → pure-sigop-out-val si f (Once.CCC.Machine.SMCore.AbstractExec.readReg-typed A r)) i1
  pure-out ok (just f) fe (SV-Tag t)    e = cong (λ r → pure-sigop-out-val si f (Once.CCC.Machine.SMCore.AbstractExec.readReg-typed A r)) i1
  pure-out ok (just f) fe (SV-Code c)   e = cong (λ r → pure-sigop-out-val si f (Once.CCC.Machine.SMCore.AbstractExec.readReg-typed A r)) i1

  call-out : OutOK → ∀ fit → fits-in-reg? B ≡ fit → call-sigop-val si s₁ fit ≡ call-sigop-val si s₂ fit
  call-out ok nothing  fe = o1 (ok fe)
  call-out ok (just f) fe = go (call-sigop-dec si)
    where
      go : ∀ d → call-sigop-ans si s₁ f d ≡ call-sigop-ans si s₂ f d
      at : ∀ p x → call-sigop-ans-at si s₁ f p x ≡ call-sigop-ans-at si s₂ f p x
      at p (just a) = cong (λ l → call-sigop-ans-at si (record s₁ { ev-log = l }) f p (just a)) lg
      at p nothing  = refl
      go (yes p) = trans (at p (decode-at baseA r₁ s₁)) (cong (call-sigop-ans-at si s₂ f p) dec)
      go (no q)  = refl

  output : OutOK → ∀ (e : EffectShape B) → exec-sigop-output-of e si s₁ ≡ exec-sigop-output-of e si s₂
  output ok Pure      = trans (pure-out ok (fits-in-reg? B) refl r₁ refl) (cong (λ v → pure-sigop-out-aux si s₂ (fits-in-reg? B) (sv-as-loc v)) i1)
  output ok (Emits x) = refl
  output ok (Halts x) = refl
  output ok Answers   = call-out ok (fits-in-reg? B) refl

  -- ★ the gate
  gate : ∀ (al : AllocState {FS}) → sigop-gate al si s₁ ≡ sigop-gate al si s₂
  gate al = cong₂ _∧_ rk (go (Once.CCC.Machine.SMCore.in-memory? B) refl)
    where
      fr = live-frames al
      O₁ O₂ : StoredValue FS
      O₁ = readReg (LocState.regs s₁) Output
      O₂ = readReg (LocState.regs s₂) Output
      a₁ = AbstractExec.sigop-answer {FS} si s₁
      a₂ = AbstractExec.sigop-answer {FS} si s₂
      G : Bool → Set
      G b = range-ok fr (arg-words baseA) r₁ ∧ (ans-ok fr (if b then tsize B else 0) O₁ ∧ (not b ∨ after-arg (arg-words baseA) r₁ O₁) ∧ ans-had {B} b (sv-as-loc O₁) a₁)
          ≡ range-ok fr (arg-words baseA) r₂ ∧ (ans-ok fr (if b then tsize B else 0) O₂ ∧ (not b ∨ after-arg (arg-words baseA) r₂ O₂) ∧ ans-had {B} b (sv-as-loc O₂) a₂)
      go : ∀ b → Once.CCC.Machine.SMCore.in-memory? B ≡ b
         → range-ok fr (arg-words baseA) r₁ ∧ (ans-ok fr (ans-words B) O₁ ∧ (not (Once.CCC.Machine.SMCore.in-memory? B) ∨ after-arg (arg-words baseA) r₁ O₁) ∧ ans-had {B} (Once.CCC.Machine.SMCore.in-memory? B) (sv-as-loc O₁) a₁)
         ≡ range-ok fr (arg-words baseA) r₂ ∧ (ans-ok fr (ans-words B) O₂ ∧ (not (Once.CCC.Machine.SMCore.in-memory? B) ∨ after-arg (arg-words baseA) r₂ O₂) ∧ ans-had {B} (Once.CCC.Machine.SMCore.in-memory? B) (sv-as-loc O₂) a₂)
      -- the answer in memory: the output register alike, and (D752) the answer alike
      go true  e = subst G (sym e)
                     (trans (cong₂ (λ x y → range-ok fr (arg-words baseA) x ∧ (ans-ok fr (tsize B) y ∧ after-arg (arg-words baseA) x y ∧ ans-had {B} true (sv-as-loc y) a₁)) i1 (o1 e))
                            (cong (λ a → range-ok fr (arg-words baseA) r₂ ∧ (ans-ok fr (tsize B) O₂ ∧ after-arg (arg-words baseA) r₂ O₂ ∧ ans-had {B} true (sv-as-loc O₂) a))
                                  (answer (Once.SigOp.Info.effect si))))
      -- no answer in memory: no answer words, the output register unread
      go false e = subst G (sym e) (cong (λ x → range-ok fr (arg-words baseA) x ∧ true) i1)

------------------------------------------------------------------------
-- ★ THE SAME WRITES KEEP ANY AGREEMENT: a write changes each location as a
-- function of that location's old word alone
------------------------------------------------------------------------

open MemOps {FS} using (writeLoc; writeLocToStack; writeLocToHeap; writeStackMem-aux; writeHeapMem-aux)
open AbstractExec {FS} using (writeZeros; writeTyped; zero-word; sigop-store-at)
open import Data.Product.Base using (_,_)
open import Data.Sum.Base using (inj₁; inj₂)

-- two states agree at the locations `P` holds of
Agree : (ValueLocation FS → Set) → LocState FS → LocState FS → Set
Agree P s₁ s₂ = ∀ l → P l → readLoc s₁ l ≡ readLoc s₂ l

module _ {P : ValueLocation FS → Set} where
  stack-agree : ∀ {s₁ s₂} f k w → Agree P s₁ s₂ → Agree P (writeLocToStack s₁ f k w) (writeLocToStack s₂ f k w)
  stack-agree f k w a (AtStack f′ k′) p =
    cong (λ o → writeStackMem-aux (FrameSemantics._≟F_ FS f f′) (Data.Nat._≟_ k k′) o w) (a (AtStack f′ k′) p)
    where import Data.Nat
  stack-agree f k w a (AtDynamic hl) p = a (AtDynamic hl) p

  heap-agree : ∀ {s₁ s₂} hl w → Agree P s₁ s₂ → Agree P (writeLocToHeap s₁ hl w) (writeLocToHeap s₂ hl w)
  heap-agree hl w a (AtStack f k)    p = a (AtStack f k) p
  heap-agree hl w a (AtDynamic hl′)  p =
    cong (λ o → writeHeapMem-aux (Once.Memory.HeapAddress._≟HL_ hl hl′) o w) (a (AtDynamic hl′) p)

  write-agree : ∀ {s₁ s₂} l w → Agree P s₁ s₂ → Agree P (writeLoc s₁ l w) (writeLoc s₂ l w)
  write-agree (AtStack f k)  w                       a = stack-agree f k w a
  write-agree (AtDynamic hl) (SV-Ptr (AtStack f k))  a = heap-agree hl _ a
  write-agree (AtDynamic hl) (SV-Ptr (AtDynamic v))  a = heap-agree hl _ a
  write-agree (AtDynamic hl) (SV-Tag t)              a = heap-agree hl _ a
  write-agree (AtDynamic hl) (SV-Lit p v)            a = heap-agree hl _ a
  write-agree (AtDynamic hl) (SV-Code c)             a = heap-agree hl _ a

-- ★ a relation each write keeps, a sigop's store at the same place and answer keeps: any agreement (`write-agree`), the
-- memories equal (`Once.LinCore.VCode.Machine.OpRegs`)
module WriteRel (R : LocState FS → LocState FS → Set)
                (wr : ∀ {s₁ s₂} l w → R s₁ s₂ → R (writeLoc s₁ l w) (writeLoc s₂ l w)) where
  zeros-rel : ∀ {s₁ s₂} n l → R s₁ s₂ → R (writeZeros n l s₁) (writeZeros n l s₂)
  zeros-rel zero    l a = a
  zeros-rel (suc n) l a = zeros-rel n (sucLoc l) (wr l zero-word a)

  typed-rel : ∀ {s₁ s₂} (A : Ty 0) v l → R s₁ s₂ → R (writeTyped A v l s₁) (writeTyped A v l s₂)
  typed-rel (var ())
  typed-rel Unit                 v        l a = a
  typed-rel Void                 v        l a = a
  typed-rel Int                  v        l a = wr l _ a
  typed-rel Float                v        l a = wr l _ a
  typed-rel (A * B)              (x , y)  l a = typed-rel B y (offsetLoc l (tsize A)) (typed-rel A x l a)
  typed-rel (A Once.Spec.Type.+ B) (inj₁ x) l a =
    zeros-rel ((tsize A ⊔ tsize B) Data.Nat.∸ tsize A) (offsetLoc l (suc (tsize A))) (typed-rel A x (sucLoc l) (wr l (SV-Tag 0) a))
  typed-rel (A Once.Spec.Type.+ B) (inj₂ y) l a =
    zeros-rel ((tsize A ⊔ tsize B) Data.Nat.∸ tsize B) (offsetLoc l (suc (tsize B))) (typed-rel B y (sucLoc l) (wr l (SV-Tag 1) a))
  typed-rel (A ⇒[ k ] B)         v        l a = a
  typed-rel (μ F)                v        l a = a
  typed-rel (ν F n)              v        l a = a

  store-rel : ∀ {s₁ s₂} {B} m (l : Maybe (ValueLocation FS)) (v : Maybe (⟦ B ⟧)) → R s₁ s₂
            → R (sigop-store-at {B = B} m l v s₁) (sigop-store-at {B = B} m l v s₂)
  store-rel               false l        v        a = a
  store-rel {B = B}       true  (just l) (just v) a = typed-rel B v l a
  store-rel               true  (just l) nothing  a = a
  store-rel               true  nothing  v        a = a

------------------------------------------------------------------------
-- ★ (D563) A STACK STORE KEEPS WHAT LIES ABOVE IT: the heap, and every slot
-- at or past its last word
------------------------------------------------------------------------

open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary.Decidable.Core using (Dec)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; +-suc; +-monoˡ-≤; m≤n+m; <⇒≢; m∸n+n≡m; ≤-antisym; ≤-pred; <-irrefl; ≮⇒≥; n≤1+n)
open import Data.Nat using (_<?_)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_)
open import Data.Product.Base using (Σ; _×_)

Hi : ℕ → ValueLocation FS → Set
Hi n (AtStack f j)  = n Data.Nat.≤ j
Hi n (AtDynamic hl) = ⊤

hi-≤ : ∀ {m n} l → m Data.Nat.≤ n → Hi n l → Hi m l
hi-≤ (AtStack f j)  le h = ≤-trans le h
hi-≤ (AtDynamic hl) le h = tt

write-hi : ∀ s f j w l → Hi (suc j) l → readLoc (writeLoc s (AtStack f j) w) l ≡ readLoc s l
write-hi s f j w (AtStack f′ j′) h = aux (FrameSemantics._≟F_ FS f f′) (Data.Nat._≟_ j j′)
  where
    aux : ∀ (df : Dec (f ≡ f′)) (dk : Dec (j ≡ j′)) → writeStackMem-aux df dk (LocState.stackMem s f′ j′) w ≡ LocState.stackMem s f′ j′
    aux (no _)  _        = refl
    aux (yes _) (yes e)  = ⊥-elim (<⇒≢ h e)
    aux (yes _) (no _)   = refl
write-hi s f j w (AtDynamic hl) h = refl

zeros-hi : ∀ n f j s l → Hi (n + j) l → readLoc (writeZeros n (AtStack f j) s) l ≡ readLoc s l
zeros-hi zero    f j s l h = refl
zeros-hi (suc n) f j s l h =
  trans (zeros-hi n f (suc j) _ l (subst (λ x → Hi x l) (sym (+-suc n j)) h))
        (write-hi s f j _ l (hi-≤ l (s≤s (m≤n+m j n)) h))

typed-hi : ∀ (A : Ty 0) v f j s l → Hi (tsize A + j) l → readLoc (writeTyped A v (AtStack f j) s) l ≡ readLoc s l
typed-hi (var ())
typed-hi Unit     v       f j s l h = refl
typed-hi Void     v       f j s l h = refl
typed-hi Int      v       f j s l h = write-hi s f j _ l h
typed-hi Float    v       f j s l h = write-hi s f j _ l h
typed-hi (A * B)  (x , y) f j s l h =
  trans (typed-hi B y f (tsize A + j) _ l (hi-≤ l (≤-reflexive (sym (trans (cong (_+ j) (+-comm (tsize A) (tsize B))) (+-assoc (tsize B) (tsize A) j)))) h))
        (typed-hi A x f j s l (hi-≤ l (+-monoˡ-≤ j (m≤m+n (tsize A) (tsize B))) h))
typed-hi (A Once.Spec.Type.+ B) (inj₁ x) f j s l h =
  trans (zeros-hi ((tsize A ⊔ tsize B) Data.Nat.∸ tsize A) f (suc (tsize A + j)) _ l
                  (hi-≤ l (≤-reflexive (pad (tsize A) (tsize B) (m≤m⊔n (tsize A) (tsize B)))) h))
        (trans (typed-hi A x f (suc j) _ l (hi-≤ l (≤-trans (≤-reflexive (+-suc (tsize A) j)) (s≤s (+-monoˡ-≤ j (m≤m⊔n (tsize A) (tsize B))))) h))
               (write-hi s f j _ l (hi-≤ l (s≤s (m≤n+m j (tsize A ⊔ tsize B))) h)))
  where
    pad : ∀ a b → a Data.Nat.≤ a ⊔ b → ((a ⊔ b) Data.Nat.∸ a) + suc (a + j) ≡ suc ((a ⊔ b) + j)
    pad a b le = trans (+-suc ((a ⊔ b) Data.Nat.∸ a) (a + j))
                       (cong suc (trans (sym (+-assoc ((a ⊔ b) Data.Nat.∸ a) a j)) (cong (_+ j) (m∸n+n≡m le))))
typed-hi (A Once.Spec.Type.+ B) (inj₂ y) f j s l h =
  trans (zeros-hi ((tsize A ⊔ tsize B) Data.Nat.∸ tsize B) f (suc (tsize B + j)) _ l
                  (hi-≤ l (≤-reflexive (pad (tsize B) (m≤n⊔m (tsize A) (tsize B)))) h))
        (trans (typed-hi B y f (suc j) _ l (hi-≤ l (≤-trans (≤-reflexive (+-suc (tsize B) j)) (s≤s (+-monoˡ-≤ j (m≤n⊔m (tsize A) (tsize B))))) h))
               (write-hi s f j _ l (hi-≤ l (s≤s (m≤n+m j (tsize A ⊔ tsize B))) h)))
  where
    pad : ∀ b → b Data.Nat.≤ tsize A ⊔ tsize B → ((tsize A ⊔ tsize B) Data.Nat.∸ b) + suc (b + j) ≡ suc ((tsize A ⊔ tsize B) + j)
    pad b le = trans (+-suc ((tsize A ⊔ tsize B) Data.Nat.∸ b) (b + j))
                     (cong suc (trans (sym (+-assoc ((tsize A ⊔ tsize B) Data.Nat.∸ b) b j)) (cong (_+ j) (m∸n+n≡m le))))
typed-hi (A ⇒[ k ] B) v f j s l h = refl
typed-hi (μ F)        v f j s l h = refl
typed-hi (ν F n)      v f j s l h = refl

-- ★ a sigop's store at a stack slot keeps what lies above its answer
store-hi : ∀ {B} m f a (v : Maybe (⟦ B ⟧)) s l → Hi (tsize B + a) l
         → readLoc (sigop-store-at {B = B} m (just (AtStack f a)) v s) l ≡ readLoc s l
store-hi         false f a v        s l h = refl
store-hi {B = B} true  f a (just v) s l h = typed-hi B v f a s l h
store-hi         true  f a nothing  s l h = refl

------------------------------------------------------------------------
-- ★ (D563) A STACK STORE FILLS ITS WINDOW ALIKE: after the same typed write
-- two states agree on the words it wrote, whatever they held before
------------------------------------------------------------------------

-- the window: `n` slots of frame `f` from `j`
InW : FrameSemantics.Frame FS → ℕ → ℕ → ValueLocation FS → Set
InW f j n (AtStack f′ j′) = f ≡ f′ × j Data.Nat.≤ j′ × j′ < n + j
InW f j n (AtDynamic hl)  = ⊥

Or : (ValueLocation FS → Set) → (ValueLocation FS → Set) → ValueLocation FS → Set
Or P Q l = P l ⊎ Q l

agree-mono : ∀ {P Q s₁ s₂} → (∀ l → Q l → P l) → Agree P s₁ s₂ → Agree Q s₁ s₂
agree-mono f a l q = a l (f l q)

inw-0 : ∀ f j l → InW f j 0 l → ⊥
inw-0 f j (AtStack f′ j′) (e , le , lt) = <-irrefl refl (≤-trans lt le)
inw-0 f j (AtDynamic hl)  ()

-- a window in two parts
inw-split : ∀ f j n m l → InW f j (n + m) l → InW f j n l ⊎ InW f (n + j) m l
inw-split f j n m (AtStack f′ j′) (e , le , lt) = go (j′ <? n + j)
  where
    go : Dec (j′ < n + j) → InW f j n (AtStack f′ j′) ⊎ InW f (n + j) m (AtStack f′ j′)
    go (yes p) = inj₁ (e , le , p)
    go (no ¬p) = inj₂ (e , ≮⇒≥ ¬p , subst (j′ <_) (trans (cong (_+ j) (+-comm n m)) (+-assoc m n j)) lt)
inw-split f j n m (AtDynamic hl) ()

stack-same′ : ∀ s f j w → readLoc (writeLocToStack s f j w) (AtStack f j) ≡ just w
stack-same′ s f j w = aux (FrameSemantics._≟F_ FS f f) (Data.Nat._≟_ j j)
  where
    aux : ∀ (df : Dec (f ≡ f)) (dk : Dec (j ≡ j)) → writeStackMem-aux df dk (LocState.stackMem s f j) w ≡ just w
    aux (yes _) (yes _)  = refl
    aux (yes _) (no ¬e)  = ⊥-elim (¬e refl)
    aux (no ¬e) _        = ⊥-elim (¬e refl)

write-fill : ∀ P {s₁ s₂} f j w → Agree P s₁ s₂ → Agree (Or P (InW f j 1)) (writeLoc s₁ (AtStack f j) w) (writeLoc s₂ (AtStack f j) w)
write-fill P f j w a l (inj₁ p) = write-agree {P = P} (AtStack f j) w a l p
write-fill P {s₁} {s₂} f j w a (AtStack .f j′) (inj₂ (refl , le , lt)) =
  subst (λ x → readLoc (writeLocToStack s₁ f j w) (AtStack f x) ≡ readLoc (writeLocToStack s₂ f j w) (AtStack f x))
        (≤-antisym le (≤-pred lt)) (trans (stack-same′ s₁ f j w) (sym (stack-same′ s₂ f j w)))

zeros-fill : ∀ P n f j {s₁ s₂} → Agree P s₁ s₂ → Agree (Or P (InW f j n)) (writeZeros n (AtStack f j) s₁) (writeZeros n (AtStack f j) s₂)
zeros-fill P zero    f j a l (inj₁ p) = a l p
zeros-fill P zero    f j a l (inj₂ q) = ⊥-elim (inw-0 f j l q)
zeros-fill P (suc n) f j a =
  agree-mono cover (zeros-fill (Or P (InW f j 1)) n f (suc j) (write-fill P f j zero-word a))
  where
    cover : ∀ l → Or P (InW f j (suc n)) l → Or (Or P (InW f j 1)) (InW f (suc j) n) l
    cover l (inj₁ p) = inj₁ (inj₁ p)
    cover l (inj₂ q) = go (inw-split f j 1 n l q)
      where
        go : InW f j 1 l ⊎ InW f (1 + j) n l → Or (Or P (InW f j 1)) (InW f (suc j) n) l
        go (inj₁ r) = inj₁ (inj₂ r)
        go (inj₂ r) = inj₂ r

-- a base's write fills its words
typed-fill : ∀ P {A} (b : Base ∅ₖ A) v f j {s₁ s₂} → Agree P s₁ s₂
           → Agree (Or P (InW f j (tsize A))) (writeTyped A v (AtStack f j) s₁) (writeTyped A v (AtStack f j) s₂)
sum-fill : ∀ P {C} (bc : Base ∅ₖ C) c M k f j {s₁ s₂} → tsize C Data.Nat.≤ M → Agree P s₁ s₂
         → Agree (Or P (InW f j (suc M)))
                 (writeZeros (M Data.Nat.∸ tsize C) (AtStack f (suc (tsize C + j))) (writeTyped C c (AtStack f (suc j)) (writeLoc s₁ (AtStack f j) (SV-Tag k))))
                 (writeZeros (M Data.Nat.∸ tsize C) (AtStack f (suc (tsize C + j))) (writeTyped C c (AtStack f (suc j)) (writeLoc s₂ (AtStack f j) (SV-Tag k))))
prod-fill : ∀ P {A B} (ba : Base ∅ₖ A) (bb : Base ∅ₖ B) x y f j {s₁ s₂} → Agree P s₁ s₂
          → Agree (Or P (InW f j (tsize A + tsize B)))
                  (writeTyped B y (AtStack f (tsize A + j)) (writeTyped A x (AtStack f j) s₁))
                  (writeTyped B y (AtStack f (tsize A + j)) (writeTyped A x (AtStack f j) s₂))

empty-fill : ∀ P f j {s₁ s₂} → Agree P s₁ s₂ → Agree (Or P (InW f j 0)) s₁ s₂
empty-fill P f j a = agree-mono cover a
  where
    cover : ∀ l → Or P (InW f j 0) l → P l
    cover l (inj₁ p) = p
    cover l (inj₂ q) = ⊥-elim (inw-0 f j l q)

typed-fill P (b-var {i = ()} _)
typed-fill P b-Unit    v       f j a = empty-fill P f j a
typed-fill P b-Void    v       f j a = empty-fill P f j a
typed-fill P b-Int     v       f j a = write-fill P f j _ a
typed-fill P b-Float   v       f j a = write-fill P f j _ a
typed-fill P (b-* ba bb) (x , y) f j a = prod-fill P ba bb x y f j a
typed-fill P (b-+ ba bb) (inj₁ x) f j a = sum-fill P ba x _ 0 f j (m≤m⊔n _ _) a
typed-fill P (b-+ ba bb) (inj₂ y) f j a = sum-fill P bb y _ 1 f j (m≤n⊔m _ _) a

prod-fill P {A} {B} ba bb x y f j a =
  agree-mono cover (typed-fill (Or P (InW f j (tsize A))) bb y f (tsize A + j) (typed-fill P ba x f j a))
  where
    go : ∀ l → InW f j (tsize A) l ⊎ InW f (tsize A + j) (tsize B) l → Or (Or P (InW f j (tsize A))) (InW f (tsize A + j) (tsize B)) l
    go l (inj₁ r) = inj₁ (inj₂ r)
    go l (inj₂ r) = inj₂ r
    cover : ∀ l → Or P (InW f j (tsize A + tsize B)) l → Or (Or P (InW f j (tsize A))) (InW f (tsize A + j) (tsize B)) l
    cover l (inj₁ p) = inj₁ (inj₁ p)
    cover l (inj₂ q) = go l (inw-split f j (tsize A) (tsize B) l q)

sum-fill P {C} bc c M k f j le a =
  agree-mono cover
    (zeros-fill (Or (Or P (InW f j 1)) (InW f (suc j) t)) z f (suc (t + j))
      (typed-fill (Or P (InW f j 1)) bc c f (suc j) (write-fill P f j (SV-Tag k) a)))
  where
    t = tsize C
    z = M Data.Nat.∸ t
    Goal : ValueLocation FS → Set
    Goal = Or (Or (Or P (InW f j 1)) (InW f (suc j) t)) (InW f (suc (t + j)) z)
    sz : M ≡ t + z
    sz = trans (sym (m∸n+n≡m le)) (+-comm z t)
    pay : ∀ l → InW f (suc j) t l ⊎ InW f (t + suc j) z l → Goal l
    pay l (inj₁ r) = inj₁ (inj₂ r)
    pay l (inj₂ r) = inj₂ (subst (λ x → InW f x z l) (+-suc t j) r)
    rest : ∀ l → InW f j 1 l ⊎ InW f (1 + j) M l → Goal l
    rest l (inj₁ r) = inj₁ (inj₁ (inj₂ r))
    rest l (inj₂ r) = pay l (inw-split f (suc j) t z l (subst (λ n → InW f (suc j) n l) sz r))
    cover : ∀ l → Or P (InW f j (suc M)) l → Goal l
    cover l (inj₁ p) = inj₁ (inj₁ (inj₁ p))
    cover l (inj₂ q) = rest l (inw-split f j 1 M l q)

-- ★ a sigop's store of a base answer at a stack slot fills its window alike
store-fill : ∀ P {B} (b : Base ∅ₖ B) f a (v : ⟦ B ⟧) {s₁ s₂} → Agree P s₁ s₂
           → Agree (Or P (InW f a (tsize B))) (sigop-store-at {B = B} true (just (AtStack f a)) (just v) s₁)
                                              (sigop-store-at {B = B} true (just (AtStack f a)) (just v) s₂)
store-fill P b f a v ag = typed-fill P b v f a ag

------------------------------------------------------------------------
-- ★ (D565) A STACK STORE KEEPS WHAT LIES BELOW IT; A BASE'S STORE LEAVES
-- PLAIN WORDS (literals, tags) in every slot of its window
------------------------------------------------------------------------

open AbstractExec {FS} using (PlainWord; pw-lit; pw-tag)

Lo : ℕ → ValueLocation FS → Set
Lo q (AtStack f j)  = j < q
Lo q (AtDynamic hl) = ⊤

lo-≤ : ∀ {m n} l → m Data.Nat.≤ n → Lo m l → Lo n l
lo-≤ (AtStack f j)  le h = ≤-trans h le
lo-≤ (AtDynamic hl) le h = tt

write-lo : ∀ s f j w l → Lo j l → readLoc (writeLoc s (AtStack f j) w) l ≡ readLoc s l
write-lo s f j w (AtStack f′ j′) h = aux (FrameSemantics._≟F_ FS f f′) (Data.Nat._≟_ j j′)
  where
    aux : ∀ (df : Dec (f ≡ f′)) (dk : Dec (j ≡ j′)) → writeStackMem-aux df dk (LocState.stackMem s f′ j′) w ≡ LocState.stackMem s f′ j′
    aux (no _)  _        = refl
    aux (yes _) (yes e)  = ⊥-elim (<⇒≢ h (sym e))
    aux (yes _) (no _)   = refl
write-lo s f j w (AtDynamic hl) h = refl

zeros-lo : ∀ n f j s l → Lo j l → readLoc (writeZeros n (AtStack f j) s) l ≡ readLoc s l
zeros-lo zero    f j s l h = refl
zeros-lo (suc n) f j s l h = trans (zeros-lo n f (suc j) _ l (lo-≤ l (n≤1+n j) h)) (write-lo s f j _ l h)

typed-lo : ∀ (A : Ty 0) v f j s l → Lo j l → readLoc (writeTyped A v (AtStack f j) s) l ≡ readLoc s l
typed-lo (var ())
typed-lo Unit     v       f j s l h = refl
typed-lo Void     v       f j s l h = refl
typed-lo Int      v       f j s l h = write-lo s f j _ l h
typed-lo Float    v       f j s l h = write-lo s f j _ l h
typed-lo (A * B)  (x , y) f j s l h =
  trans (typed-lo B y f (tsize A + j) _ l (lo-≤ l (m≤n+m j (tsize A)) h)) (typed-lo A x f j s l h)
typed-lo (A Once.Spec.Type.+ B) (inj₁ x) f j s l h =
  trans (zeros-lo ((tsize A ⊔ tsize B) Data.Nat.∸ tsize A) f (suc (tsize A + j)) _ l (lo-≤ l (n≤1+n _ ) (lo-≤ l (m≤n+m j (tsize A)) h)))
        (trans (typed-lo A x f (suc j) _ l (lo-≤ l (n≤1+n j) h)) (write-lo s f j _ l h))
typed-lo (A Once.Spec.Type.+ B) (inj₂ y) f j s l h =
  trans (zeros-lo ((tsize A ⊔ tsize B) Data.Nat.∸ tsize B) f (suc (tsize B + j)) _ l (lo-≤ l (n≤1+n _ ) (lo-≤ l (m≤n+m j (tsize B)) h)))
        (trans (typed-lo B y f (suc j) _ l (lo-≤ l (n≤1+n j) h)) (write-lo s f j _ l h))
typed-lo (A ⇒[ k ] B) v f j s l h = refl
typed-lo (μ F)        v f j s l h = refl
typed-lo (ν F n)      v f j s l h = refl

-- every slot of the window `[j, n + j)` holds a plain word
Plain : LocState FS → FrameSemantics.Frame FS → ℕ → ℕ → Set
Plain s f j n = ∀ j′ → j Data.Nat.≤ j′ → j′ < n + j → Σ (StoredValue FS) λ w → readLoc s (AtStack f j′) ≡ just w × PlainWord w

-- kept by what keeps the window's slots
plain-keep : ∀ s s′ f j n → (∀ j′ → j Data.Nat.≤ j′ → j′ < n + j → readLoc s′ (AtStack f j′) ≡ readLoc s (AtStack f j′)) → Plain s f j n → Plain s′ f j n
plain-keep s s′ f j n e p j′ le lt = let (w , r , pw) = p j′ le lt in w , trans (e j′ le lt) r , pw

plain-0 : ∀ s f j → Plain s f j 0
plain-0 s f j j′ le lt = ⊥-elim (<-irrefl refl (≤-trans lt le))

write-plain : ∀ s f j w → PlainWord w → Plain (writeLoc s (AtStack f j) w) f j 1
write-plain s f j w pw j′ le lt =
  w , subst (λ x → readLoc (writeLocToStack s f j w) (AtStack f x) ≡ just w) (≤-antisym le (≤-pred lt)) (stack-same′ s f j w) , pw

-- the window in two parts, as `inw-split`
plain-join : ∀ s f j n m → Plain s f j n → Plain s f (n + j) m → Plain s f j (n + m)
plain-join s f j n m p q j′ le lt = go (j′ <? n + j)
  where
    go : Dec (j′ < n + j) → Σ (StoredValue FS) λ w → readLoc s (AtStack f j′) ≡ just w × PlainWord w
    go (yes l) = p j′ le l
    go (no ¬l) = q j′ (≮⇒≥ ¬l) (subst (j′ <_) (trans (cong (_+ j) (+-comm n m)) (+-assoc m n j)) lt)

zeros-plain : ∀ n f j s → Plain (writeZeros n (AtStack f j) s) f j n
zeros-plain zero    f j s = plain-0 s f j
zeros-plain (suc n) f j s =
  plain-join (writeZeros n (AtStack f (suc j)) (writeLoc s (AtStack f j) zero-word)) f j 1 n (plain-keep (writeLoc s (AtStack f j) zero-word) (writeZeros n (AtStack f (suc j)) (writeLoc s (AtStack f j) zero-word)) f j 1
                              (λ j′ le lt → zeros-lo n f (suc j) (writeLoc s (AtStack f j) zero-word) (AtStack f j′) lt) (write-plain s f j zero-word pw-lit))
                 (zeros-plain n f (suc j) (writeLoc s (AtStack f j) zero-word))

typed-plain : ∀ {A} (b : Base ∅ₖ A) v f j s → Plain (writeTyped A v (AtStack f j) s) f j (tsize A)
sum-plain : ∀ {C} (bc : Base ∅ₖ C) c M k f j s → tsize C Data.Nat.≤ M
          → Plain (writeZeros (M Data.Nat.∸ tsize C) (AtStack f (suc (tsize C + j))) (writeTyped C c (AtStack f (suc j)) (writeLoc s (AtStack f j) (SV-Tag k)))) f j (suc M)

typed-plain (b-var {i = ()} _)
typed-plain b-Unit    v f j s = plain-0 s f j
typed-plain b-Void    v f j s = plain-0 s f j
typed-plain b-Int     v f j s = write-plain s f j _ pw-lit
typed-plain b-Float   v f j s = write-plain s f j _ pw-lit
typed-plain (b-* {A = A} {B = B} ba bb) (x , y) f j s =
  plain-join (writeTyped B y (AtStack f (tsize A + j)) (writeTyped A x (AtStack f j) s)) f j (tsize A) (tsize B)
    (plain-keep (writeTyped A x (AtStack f j) s) (writeTyped B y (AtStack f (tsize A + j)) (writeTyped A x (AtStack f j) s)) f j (tsize A)
                (λ j′ le lt → typed-lo B y f (tsize A + j) (writeTyped A x (AtStack f j) s) (AtStack f j′) lt) (typed-plain ba x f j s))
    (typed-plain bb y f (tsize A + j) (writeTyped A x (AtStack f j) s))
typed-plain (b-+ {A = A} {B = B} ba bb) (inj₁ x) f j s = sum-plain ba x (tsize A ⊔ tsize B) 0 f j s (m≤m⊔n (tsize A) (tsize B))
typed-plain (b-+ {A = A} {B = B} ba bb) (inj₂ y) f j s = sum-plain bb y (tsize A ⊔ tsize B) 1 f j s (m≤n⊔m (tsize A) (tsize B))

sum-plain {C} bc c M k f j s le =
  subst (λ n → Plain S2 f j (suc n)) (sym sz) (plain-join S2 f j 1 (t + z) tagP (plain-join S2 f (suc j) t z payP zerP))
  where
    t = tsize C
    z = M Data.Nat.∸ t
    S0 = writeLoc s (AtStack f j) (SV-Tag k)
    S1 = writeTyped C c (AtStack f (suc j)) S0
    S2 = writeZeros z (AtStack f (suc (t + j))) S1
    sz : M ≡ t + z
    sz = trans (sym (m∸n+n≡m le)) (+-comm z t)
    tagP : Plain S2 f j 1
    tagP = plain-keep S0 S2 f j 1 (λ j′ le′ lt → trans (zeros-lo z f (suc (t + j)) S1 (AtStack f j′) (≤-trans lt (s≤s (m≤n+m j t))))
                                          (typed-lo C c f (suc j) S0 (AtStack f j′) lt))
                      (write-plain s f j (SV-Tag k) pw-tag)
    payP : Plain S2 f (suc j) t
    payP = plain-keep S1 S2 f (suc j) t (λ j′ le′ lt → zeros-lo z f (suc (t + j)) S1 (AtStack f j′) (subst (j′ <_) (+-suc t j) lt))
                      (typed-plain bc c f (suc j) S0)
    zerP : Plain S2 f (t + suc j) z
    zerP = subst (λ x → Plain S2 f x z) (sym (+-suc t j)) (zeros-plain z f (suc (t + j)) S1)

------------------------------------------------------------------------
-- ★★ THE SIGOP STEP IS LOCAL: what `exec-abstract (instr-sigop si)` leaves
------------------------------------------------------------------------

open import Once.SigOp.Info using (effect)
open AbstractExec {FS} using (exec-abstract; sigop-store; sigop-answer)
open import Once.CCC.Machine.SMCore using (instr-sigop)
open import Data.Product.Base using (proj₁)

module SigStep {A B : Ty 0} (si : SigOpInfo A B) (s₁ s₂ : LocState FS) (al : AllocState {FS})
               (i1 : readReg (LocState.regs s₁) Input1 ≡ readReg (LocState.regs s₂) Input1)
               (o1 : Once.CCC.Machine.SMCore.in-memory? B ≡ true → readReg (LocState.regs s₁) Output ≡ readReg (LocState.regs s₂) Output)
               (lg : LocState.ev-log s₁ ≡ LocState.ev-log s₂)
               (fl : LocState.faulted s₁ ≡ LocState.faulted s₂)
               (win : ∀ loc → readReg (LocState.regs s₁) Input1 ≡ SV-Ptr loc → Win s₁ s₂ loc (tsize A))
               (rk : AbstractExec.sigop-regs-ok {FS} B s₁ ≡ AbstractExec.sigop-regs-ok {FS} B s₂) where
  module S = Sig si s₁ s₂ i1 o1 lg win rk
  t₁ t₂ : LocState FS
  t₁ = proj₁ (exec-abstract (instr-sigop si) s₁ al)
  t₂ = proj₁ (exec-abstract (instr-sigop si) s₂ al)

  out : S.OutOK → readReg (LocState.regs t₁) Output ≡ readReg (LocState.regs t₂) Output
  out ok = S.output ok (effect si)

  halted : LocState.halted t₁ ≡ LocState.halted t₂
  halted = cong₂ (λ h g → h ∨ not g) (S.halts (effect si)) (S.gate al)

  faulted : LocState.faulted t₁ ≡ LocState.faulted t₂
  faulted = cong₃ (λ x g f → x ∨ (not g ∨ f)) (S.faults (effect si)) (S.gate al) fl

  log : LocState.ev-log t₁ ≡ LocState.ev-log t₂
  log = cong₂ Data.List._++_ lg (S.events (effect si))
    where import Data.List

  -- the store: any relation each write keeps (the same answer stored at the same place)
  store : ∀ (R : LocState FS → LocState FS → Set) → (∀ {u₁ u₂} l w → R u₁ u₂ → R (writeLoc u₁ l w) (writeLoc u₂ l w))
        → R s₁ s₂ → R (sigop-store si s₁) (sigop-store si s₂)
  store R wr a = st (Once.CCC.Machine.SMCore.in-memory? B) refl
    where
      open import Relation.Binary.PropositionalEquality.Core using (subst₂)
      M = Once.CCC.Machine.SMCore.in-memory? B
      L₁ = sv-as-loc (readReg (LocState.regs s₁) Output)
      L₂ = sv-as-loc (readReg (LocState.regs s₂) Output)
      -- an answer in memory: at the same place; none: no store
      st : ∀ b → M ≡ b → R (sigop-store-at {B = B} M L₁ (sigop-answer si s₁) s₁) (sigop-store-at {B = B} M L₂ (sigop-answer si s₂) s₂)
      st true  e = subst₂ (λ x y → R (sigop-store-at {B = B} M x y s₁) (sigop-store-at {B = B} M L₂ (sigop-answer si s₂) s₂))
                          (sym (cong sv-as-loc (o1 e))) (sym (S.answer (effect si)))
                          (WriteRel.store-rel R wr {B = B} M L₂ (sigop-answer si s₂) a)
      st false e = subst (λ b → R (sigop-store-at {B = B} b L₁ (sigop-answer si s₁) s₁) (sigop-store-at {B = B} b L₂ (sigop-answer si s₂) s₂))
                         (sym e) a

  -- the memory: any agreement kept
  mem : ∀ {P} → Agree P s₁ s₂ → Agree P t₁ t₂
  mem {P} a l p = to-t l (store (Agree P) (λ {u₁} {u₂} → write-agree {P} {u₁} {u₂}) a l p)
    where
      -- `t`'s memory is the store's
      to-t : ∀ l → readLoc (sigop-store si s₁) l ≡ readLoc (sigop-store si s₂) l → readLoc t₁ l ≡ readLoc t₂ l
      to-t (AtStack f k) e = e
      to-t (AtDynamic h) e = e
