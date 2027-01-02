-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.OpRegs — plan 0.159 ana B4: ★ A SIGOP'S RUN READS NO REGISTER IT DID NOT WRITE
-- (`RegsOff.OpOff`). Its argument is put in `Input1` and, for an answer in memory, its buffer's address in `Output`
-- (`argM`/`ansM`); the step is then local (`ReadLocal.SigStep`); the answer's words are read back through `Output`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _<ᵇ_)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Empty using (⊥-elim)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.SigOp.Info using (module SigOpInfo; effect)
open import Once.Type using (fits-in-reg?)

import Once.LinCore.Machine.ReadLocal

module Once.LinCore.VCode.Machine.OpRegs (fmt : TargetNum) where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
import Once.LinCore.VCode.Machine.RegsOff fmt as RegsOff

module OR {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst
  open RegsOff.RO {FS} ldConst
  open ExecFinal {FS}
  open MemOps {FS} using (readLoc; writeLoc)
  open FlatMachine {FS} using (present)
  open import Once.LinCore.VCode.Machine.AnswerKind fmt {FS} ldConst using (kind-reg; mem-kind)
  open import Once.LinCore.Machine.ReadLocal {FS} using (Win; module SigStep)

  regsM : Mem → Registers FS
  regsM m = LocState.regs (Mem.loc m)

  -- memories equal but for the registers: the second is the first at its registers
  form : ∀ {m m′} → Off m m′ → m′ ≡ mem (record (Mem.loc m) { regs = regsM m′ }) (Mem.alloc m)
  form {m′ = mem s′ al′} (off a s h t l f u r) = go a s h t l f u r
    where
      go : ∀ {al st hp hl lg lf fl rd} → al ≡ al′ → st ≡ LocState.stackMem s′ → hp ≡ LocState.heapMem s′ → hl ≡ LocState.halted s′
         → lg ≡ LocState.ev-log s′ → lf ≡ LocState.left s′ → fl ≡ LocState.faulted s′ → rd ≡ LocState.rdead s′
         → mem s′ al′ ≡ mem (record { regs = LocState.regs s′ ; stackMem = st ; heapMem = hp ; halted = hl ; ev-log = lg ; left = lf ; faulted = fl ; rdead = rd }) al
      go refl refl refl refl refl refl refl refl = refl

  -- a property of the second from the first at any registers
  lift : ∀ (P : Mem → Set) {m m′} → Off m m′ → P (mem (record (Mem.loc m) { regs = regsM m′ }) (Mem.alloc m)) → P m′
  lift P o p = subst P (sym (form o)) p

  -- ★ the argument's words stored
  storeOff : ∀ k w s r al → Off (run (store-at-slot k) (withO w (mem s al))) (run (store-at-slot k) (withO w (mem (record s { regs = r }) al)))
  storeOff k w s r al = go (k <ᵇ AllocState.frame-slots al)
    where
      go : ∀ b → Off (if b then mem (proj₁ (AbstractExec.exec-abstract {FS} (store-at-slot k) (record s { regs = writeReg (LocState.regs s) Output w }) al)) al
                      else faultM (withO w (mem s al)))
                     (if b then mem (proj₁ (AbstractExec.exec-abstract {FS} (store-at-slot k) (record s { regs = writeReg r Output w }) al)) al
                      else faultM (withO w (mem (record s { regs = r }) al)))
      go true  = same
      go false = same

  bufOff : ∀ k ws {m m′} → Off m m′ → Off (bufIn k ws m) (bufIn k ws m′)
  bufOff k []       o = o
  bufOff k (w ∷ ws) {m} {m′} o =
    bufOff (suc k) ws (lift (λ x → Off (run (store-at-slot k) (withO w m)) (run (store-at-slot k) (withO w x))) o (storeOff k w (Mem.loc m) (regsM m′) (Mem.alloc m)))

  storeAl : ∀ k w s al → Mem.alloc (run (store-at-slot k) (withO w (mem s al))) ≡ al
  storeAl k w s al = go (k <ᵇ AllocState.frame-slots al)
    where
      go : ∀ b → Mem.alloc (if b then mem (proj₁ (AbstractExec.exec-abstract {FS} (store-at-slot k) (record s { regs = writeReg (LocState.regs s) Output w }) al)) al
                            else faultM (withO w (mem s al))) ≡ al
      go true  = refl
      go false = refl

  bufAl : ∀ k ws m → Mem.alloc (bufIn k ws m) ≡ Mem.alloc m
  bufAl k []       m = refl
  bufAl k (w ∷ ws) m = trans (bufAl (suc k) ws (run (store-at-slot k) (withO w m))) (storeAl k w (Mem.loc m) (Mem.alloc m))

  -- ★ …and `Input1` equal, its word and its bit; `Output` for an answer in memory
  record In (m m′ : Mem) : Set where
    constructor inn
    field
      i-off : Off m m′
      i-in  : readReg (regsM m) Input1 ≡ readReg (regsM m′) Input1
      i-ok  : reg-ok (regsM m) Input1 ≡ reg-ok (regsM m′) Input1

  record At (kB : Kind) (m m′ : Mem) : Set where
    constructor att
    field
      a-in  : In m m′
      a-out : kB ≡ k-mem → (readReg (regsM m) Output ≡ readReg (regsM m′) Output) × (reg-ok (regsM m) Output ≡ reg-ok (regsM m′) Output)

  private
    leaR : ℕ → LocState FS → AllocState {FS} → Bool → Mem
    leaR k s al b = if b then mem (record s { regs = writeReg (LocState.regs s) Output (SV-Ptr (AtStack (AllocState.current-frame al) k)) }) al else faultM (mem s al)

    leaIn : ∀ b s r al → b ≡ true → In (run mov-to-input (leaR 0 s al b)) (run mov-to-input (leaR 0 (record s { regs = r }) al b))
    leaIn true s r al _ = inn same refl refl

  argIn : ∀ kd ws s r al → ArgOK kd ws → (0 <ᵇ AllocState.frame-slots al) ≡ true → In (argM kd ws (mem s al)) (argM kd ws (mem (record s { regs = r }) al))
  argIn k-reg  []       s r al () _
  argIn k-reg  (w ∷ ws) s r al _ f = inn same refl refl
  argIn k-mem  ws       s r al _ f = leaIn (0 <ᵇ AllocState.frame-slots al) s r al f
  argIn k-none ws       s r al _ f = leaIn (0 <ᵇ AllocState.frame-slots al) s r al f

  leaAl : ∀ m → Mem.alloc (run mov-to-input (run (lea-slot 0) m)) ≡ Mem.alloc m
  leaAl (mem s al) = go (0 <ᵇ AllocState.frame-slots al)
    where go : ∀ b → Mem.alloc (run mov-to-input (leaR 0 s al b)) ≡ al
          go true  = refl
          go false = refl

  argAl : ∀ kd ws m → Mem.alloc (argM kd ws m) ≡ Mem.alloc m
  argAl k-reg  []       m = refl
  argAl k-reg  (w ∷ ws) m = refl
  argAl k-mem  ws       m = leaAl m
  argAl k-none ws       m = leaAl m

  ansAt : ∀ kB a {m m′} → In m m′ → (kB ≡ k-mem → (a <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true) → At kB (ansM kB a m) (ansM kB a m′)
  ansAt k-reg  a i f = att i (λ ())
  ansAt k-none a i f = att i (λ ())
  ansAt k-mem  a {m} {m′} (inn o e k) f = lift (λ x → readReg (regsM m) Input1 ≡ readReg (regsM x) Input1 → reg-ok (regsM m) Input1 ≡ reg-ok (regsM x) Input1
                                                → At k-mem (run (lea-slot a) m) (run (lea-slot a) x)) o
                                               (go (a <ᵇ AllocState.frame-slots (Mem.alloc m)) (f refl)) e k
    where
      s = Mem.loc m
      al = Mem.alloc m
      go : ∀ b → b ≡ true → readReg (regsM m) Input1 ≡ readReg (regsM m′) Input1 → reg-ok (regsM m) Input1 ≡ reg-ok (regsM m′) Input1
         → At k-mem (leaR a s al b) (leaR a (record s { regs = regsM m′ }) al b)
      go true _ e k = att (inn same e k) (λ _ → refl , refl)

  -- ★ the memory the sigop runs at: its words in the buffer, `Input1` its argument, `Output` its answer's address
  atOp : Sig → List W → Mem → Mem
  atOp σ ws m = ansM (kind (SigOpInfo.conB (Sig.info σ))) (length ws) (argM (kind (SigOpInfo.baseA (Sig.info σ))) ws (bufIn 0 ws m))

  opAt : ∀ σ ws {m m′} → Off m m′ → Fit σ ws (Mem.alloc m) → At (kind (SigOpInfo.conB (Sig.info σ))) (atOp σ ws m) (atOp σ ws m′)
  opAt σ ws {m} {m′} o ft = ansAt kB (length ws) I (λ q → slots (length ws) (trans (argAl kA ws m₁) b-al) (Fit.f-out ft q))
    where
      kA = kind (SigOpInfo.baseA (Sig.info σ))
      kB = kind (SigOpInfo.conB (Sig.info σ))
      m₁ = bufIn 0 ws m
      m₁′ = bufIn 0 ws m′
      b-al : Mem.alloc m₁ ≡ Mem.alloc m
      b-al = bufAl 0 ws m
      slots : ∀ k {x} → x ≡ Mem.alloc m → (k <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true → (k <ᵇ AllocState.frame-slots x) ≡ true
      slots k e q = subst (λ z → (k <ᵇ AllocState.frame-slots z) ≡ true) (sym e) q
      I : In (argM kA ws m₁) (argM kA ws m₁′)
      I = lift (λ x → In (argM kA ws m₁) (argM kA ws x)) (bufOff 0 ws o)
               (argIn kA ws (Mem.loc m₁) (regsM m₁′) (Mem.alloc m₁) (Fit.f-arg ft) (slots 0 b-al (Fit.f-in ft)))

  -- ★ the step: the memory, and the answer's word when a register holds it
  private
    SameM : LocState FS → LocState FS → Set
    SameM u v = (LocState.stackMem u ≡ LocState.stackMem v) × (LocState.heapMem u ≡ LocState.heapMem v)

    sameM-wr : ∀ {u v} l w → SameM u v → SameM (writeLoc u l w) (writeLoc v l w)
    sameM-wr (AtStack f k)  w                      (refl , refl) = refl , refl
    sameM-wr (AtDynamic hl) (SV-Ptr (AtStack f k)) (refl , refl) = refl , refl
    sameM-wr (AtDynamic hl) (SV-Ptr (AtDynamic v)) (refl , refl) = refl , refl
    sameM-wr (AtDynamic hl) (SV-Tag t)             (refl , refl) = refl , refl
    sameM-wr (AtDynamic hl) (SV-Lit p v)           (refl , refl) = refl , refl
    sameM-wr (AtDynamic hl) (SV-Code c)            (refl , refl) = refl , refl

    rdR : ∀ (s : LocState FS) r l → readLoc s l ≡ readLoc (record s { regs = r }) l
    rdR s r (AtStack f k)  = refl
    rdR s r (AtDynamic hl) = refl

  sigAt : ∀ σ {m m′} → At (kind (SigOpInfo.conB (Sig.info σ))) m m′
        → Off (run (instr-sigop (Sig.info σ)) m) (run (instr-sigop (Sig.info σ)) m′)
          × (kind (SigOpInfo.conB (Sig.info σ)) ≡ k-reg → outOf (run (instr-sigop (Sig.info σ)) m) ≡ outOf (run (instr-sigop (Sig.info σ)) m′))
  sigAt σ {m} {m′} (att (inn o e k) f) =
    lift (λ x → At (kind conB) m x → Off (run (instr-sigop si) m) (run (instr-sigop si) x) × (kind conB ≡ k-reg → outOf (run (instr-sigop si) m) ≡ outOf (run (instr-sigop si) x)))
         o (go (regsM m′)) (att (inn o e k) f)
    where
      si = Sig.info σ
      open SigOpInfo si using (conB)
      s = Mem.loc m
      al = Mem.alloc m
      B = Sig.sB σ
      go : ∀ r → At (kind conB) m (mem (record s { regs = r }) al)
         → Off (run (instr-sigop si) m) (run (instr-sigop si) (mem (record s { regs = r }) al))
           × (kind conB ≡ k-reg → outOf (run (instr-sigop si) m) ≡ outOf (run (instr-sigop si) (mem (record s { regs = r }) al)))
      go r (att (inn _ e k) f) = off refl (proj₁ M) (proj₂ M) S.halted S.log refl S.faulted refl
                               , (λ q → S.out (λ n → ⊥-elim (proj₂ (kind-reg conB q) n)))
        where
          rk : ∀ b → in-memory? B ≡ b
             → (reg-ok (LocState.regs s) Input1 ∧ (not b ∨ reg-ok (LocState.regs s) Output)) ≡ (reg-ok r Input1 ∧ (not b ∨ reg-ok r Output))
          rk true  q = cong₂ _∧_ k (proj₂ (f (mem-kind conB q)))
          rk false q = cong (_∧ true) k
          module S = SigStep si s (record s { regs = r }) al e (λ q → proj₁ (f (mem-kind conB q))) refl refl
                             (λ loc _ i _ → rdR s r (offsetLoc loc i)) (rk (in-memory? B) refl)
          M : SameM (AbstractExec.sigop-store {FS} si s) (AbstractExec.sigop-store {FS} si (record s { regs = r }))
          M = S.store SameM (λ {u} {v} → sameM-wr {u} {v}) (refl , refl)

  -- …and the answer it stores, one in memory: read off the same argument
  answerAt : ∀ σ {m m′} → At (kind (SigOpInfo.conB (Sig.info σ))) m m′
           → AbstractExec.sigop-answer {FS} (Sig.info σ) (Mem.loc m) ≡ AbstractExec.sigop-answer {FS} (Sig.info σ) (Mem.loc m′)
  answerAt σ {m} {m′} (att (inn o e k) f) =
    lift (λ x → At (kind conB) m x → AbstractExec.sigop-answer {FS} si s ≡ AbstractExec.sigop-answer {FS} si (Mem.loc x)) o
         (go (regsM m′)) (att (inn o e k) f)
    where
      si = Sig.info σ
      open SigOpInfo si using (conB)
      s = Mem.loc m
      B = Sig.sB σ
      go : ∀ r → At (kind conB) m (mem (record s { regs = r }) (Mem.alloc m)) → AbstractExec.sigop-answer {FS} si s ≡ AbstractExec.sigop-answer {FS} si (record s { regs = r })
      go r (att (inn _ e k) f) = SA.answer (effect si)
        where
          rk : ∀ b → in-memory? B ≡ b
             → (reg-ok (LocState.regs s) Input1 ∧ (not b ∨ reg-ok (LocState.regs s) Output)) ≡ (reg-ok r Input1 ∧ (not b ∨ reg-ok r Output))
          rk true  q = cong₂ _∧_ k (proj₂ (f (mem-kind conB q)))
          rk false q = cong (_∧ true) k
          module SA = Once.LinCore.Machine.ReadLocal.Sig {FS} si s (record s { regs = r }) e (λ q → proj₁ (f (mem-kind conB q))) refl
                        (λ loc _ i _ → rdR s r (offsetLoc loc i)) (rk (in-memory? B) refl) using (answer)

  answerOff : ∀ σ ws {m m′} → Off m m′ → Fit σ ws (Mem.alloc m)
            → AbstractExec.sigop-answer {FS} (Sig.info σ) (Mem.loc (atOp σ ws m)) ≡ AbstractExec.sigop-answer {FS} (Sig.info σ) (Mem.loc (atOp σ ws m′))
  answerOff σ ws o ft = answerAt σ (opAt σ ws o ft)

  -- ★ the answer's words read back
  loadO : ∀ k s r al → OffO (run (load-from-slot k) (mem s al)) (run (load-from-slot k) (mem (record s { regs = r }) al))
  loadO k s r al = go (k <ᵇ AllocState.frame-slots al) (LocState.stackMem s (AllocState.current-frame al) k)
    where
      go : ∀ b mv → OffO (if b then mem (exec-load-with-value Output mv s) al else faultM (mem s al))
                         (if b then mem (exec-load-with-value Output mv (record s { regs = r })) al else faultM (mem (record s { regs = r }) al))
      go true  (just w) = offO same (λ _ → refl)
      go true  nothing  = offO same (λ ())
      go false mv       = offO same (λ ())

  loadBack : ∀ k m → running (run (load-from-slot k) m) → running m
  loadBack k (mem s al) = go (k <ᵇ AllocState.frame-slots al) (LocState.stackMem s (AllocState.current-frame al) k)
    where
      go : ∀ b mv → running (if b then mem (exec-load-with-value Output mv s) al else faultM (mem s al)) → LocState.halted s ≡ false
      go true  (just w) h = h
      go true  nothing  ()
      go false mv       ()

  outBack : ∀ k n m → running (proj₂ (bufOut k n m)) → running m
  outBack k zero    m h = h
  outBack k (suc n) m h = loadBack k m (outBack (suc k) n (run (load-from-slot k) m) h)

  outOff : ∀ k n {m m′} → Off m m′ → OpRes (bufOut k n m) (bufOut k n m′)
  outOff k zero    o = opres o (λ _ → refl)
  outOff k (suc n) {m} {m′} o = opres (OpRes.o-off R) (λ h → cong₂ _∷_ (OffO.out L (outBack (suc k) n (run (load-from-slot k) m) h)) (OpRes.o-ws R h))
    where
      L : OffO (run (load-from-slot k) m) (run (load-from-slot k) m′)
      L = lift (λ x → OffO (run (load-from-slot k) m) (run (load-from-slot k) x)) o (loadO k (Mem.loc m) (regsM m′) (Mem.alloc m))
      R = outOff (suc k) n (OffO.offm L)

  ansOff : ∀ kB a n {m m′} → Off m m′ → (kB ≡ k-reg → outOf m ≡ outOf m′) → OpRes (ansOut kB a n m) (ansOut kB a n m′)
  ansOff k-reg  a n o q = opres o (λ _ → cong (_∷ []) (q refl))
  ansOff k-mem  a n o q = outOff a n o
  ansOff k-none a n o q = opres o (λ _ → refl)

  -- ★★ A SIGOP'S RUN
  opOff : OpOff
  opOff σ ws n s r al = go (pureW σ)
    where
      kB = kind (SigOpInfo.conB (Sig.info σ))
      m₀ = mem s al
      m₀′ = mem (record s { regs = r }) al
      word : ∀ b → Off (if b then m₀ else faultM m₀) (if b then m₀′ else faultM m₀′)
      word true  = same
      word false = same
      buf : Fit σ ws al → OpRes (opRun σ ws n m₀) (opRun σ ws n m₀′)
      buf ft = ansOff kB (length ws) n (proj₁ S) (proj₂ S)
        where S = sigAt σ (opAt σ ws {m₀} {m₀′} same ft)
      go : ∀ b → (b ≡ false → Fit σ ws al) → OpRes (if b then wordRun σ ws m₀ else opRun σ ws n m₀) (if b then wordRun σ ws m₀′ else opRun σ ws n m₀′)
      go true  _  = opres (word (present (decodeWs (SigOpInfo.baseA (Sig.info σ)) ws))) (λ _ → refl)
      go false ft = buf (ft refl)

  -- ★★ a step, from any two memories equal but for the registers
  stepOff : LitOff → ∀ j e {m m′} → Off m m′ → FitI j e (Mem.alloc m) → Res (stepI j e m) (stepI j e m′)
  stepOff L j e {m} {m′} o ft = lift (λ x → Res (stepI j e m) (stepI j e x)) o (offS L opOff j e (Mem.loc m) (regsM m′) (Mem.alloc m) ft)
