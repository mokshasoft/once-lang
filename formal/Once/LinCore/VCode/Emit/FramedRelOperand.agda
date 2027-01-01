-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedRelOperand — plan 0.159 step 4a (3e): ★ A PUSH'S OPERAND, WITH THE PUSHED FRAMES ON. An instruction that
-- pushes first has its name's word in a register: the name's own, or a scratch register loaded from the name's slot, the emitted program
-- through the frame register (`opC`, `opR`). `ready`: that code run from the relation, the instruction that follows it next.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_; _<ᵇ_)
open import Data.List.Base using (List; []; _∷_; length; _++_)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Bool.Base using (true; false; _∧_; if_then_else_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Emit.FramedChain

module Once.LinCore.VCode.Emit.FramedRelOperand (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C R : AbstractTrace) (owner : EntryId)
  -- the framed function that runs: itself, its frame, its body's pcs in both programs
  (F : Once.LinCore.VCode.Syntax.VFun fmt ℕ) (FR : ℕ) (In : ℕ → Set)
  (tw : ∀ A → Once.LinCore.VCode.Emit.FramedChain.Twin fmt {FS} ldConst k ro H FR A C R In)
  -- what is asked of the return addresses: the function calls nothing
  (Bk : List ℕ → Set) where

import Data.Nat
import Data.Maybe.Base
import Once.LinCore.VCode.Emit.FramedPush
import Once.LinCore.VCode.Emit.FramedCells
import Data.Nat.Properties
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; none; module Walk)
open import Once.LinCore.VCode.Compile.Slot using (slot)
open import Once.LinCore.VCode.Emit.Straight {FS} using (fetch-++ˡ)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (Kept; kept-refl; above-write)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames; module Frames; onto)
open import Once.LinCore.VCode.Emit.Steady {FS} using (shifts)
open import Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H FR using (At; module At; carry-one)
open import Once.LinCore.VCode.Emit.FramedRel fmt ans bw {FS} ldConst fr VP k ro H C R owner F FR In tw Bk using (in-FR)
open import Once.LinCore.VCode.Emit.FramedLive fmt {FS} ldConst fr VP k ro H C using (module FJ)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (rF)
open import Once.CCC.Machine.Locations using (AtStack)
open AbstractExec {FS} using (reg-rd)
open MemOps {FS} using (readLoc)
open FlatStepsAPI {FS} using (FlatSteps; []; _∷_)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; straight-at; flat-step-straight)
open FlatState using (floc; falloc; fpc)
open AllocState using (current-frame; frame-slots)
open Assemble ldConst fr VP k ro H C using (Live; module Live; module CJ; module CFu; module CE)
open Calls ldConst fr VP k ro H C using (FunP; module FunP)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate)
module PL = Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP

-- the registers as an operand's code leaves them: the names' and the frame register's as they were
record Left (P : FunP) (fs : FlatState) (r : Registers FS) : Set where
  field
    gpk  : FJ.GpKept P r (LocState.regs (floc fs))
    kept : Kept k (FunP.h P) (LocState.regs (floc fs)) r
    word : readReg r rF ≡ readReg (LocState.regs (floc fs)) rF
    rd   : reg-rd (record (floc fs) { regs = r }) rF ≡ reg-rd (floc fs) rF

-- the operand's code and its register, `r₀` the scratch register
opC : FunP → ℕ → AbstractReg → AbstractTrace
opC P s r₀ = if FunP.col P s <ᵇ k then [] else instr-load (s-word (p-slot (slot k (FunP.B P) (FunP.col P s)))) r₀ ∷ []

opR : FunP → ℕ → AbstractReg → AbstractReg
opR P s r₀ = if FunP.col P s <ᵇ k then Gp (FunP.col P s) else r₀

data Scratch : AbstractReg → Set where
  s-out : Scratch Output
  s-in  : Scratch Input1

-- `fs` past `n` instructions that change the registers alone
rd-at : Registers FS → ℕ → FlatState → FlatState
rd-at rs n fs = record fs { floc = record (floc fs) { regs = rs } ; fpc = fpc fs + n }

record Loaded (P : FunP) (A : Frames) (fs₀ : FlatState) (x : StoredValue FS) (n : ℕ) (r : AbstractReg) : Set where
  field
    rs   : Registers FS
    left : Left P fs₀ rs
    ch   : FlatSteps R n (onto A fs₀) (onto A (rd-at rs n fs₀))
    at   : At A C R In (rd-at rs n fs₀)
    still : shifts ch ≡ 0
    rdd  : regRd (record (floc fs₀) { regs = rs }) r ≡ true
    wrd  : readReg rs r ≡ x

private
  ifRd-just : ∀ {X : Set} b {v w : X} → (if b then just v else nothing) ≡ just w → (b ≡ true) × (v ≡ w)
  ifRd-just true  refl = refl , refl
  ifRd-just false ()

  scratch : ∀ {r₀} → Scratch r₀ → ∀ (P : FunP) (fs : FlatState) x → Left P fs (writeReg (LocState.regs (floc fs)) r₀ x)
          × (regRd (record (floc fs) { regs = writeReg (LocState.regs (floc fs)) r₀ x }) r₀ ≡ true) × (readReg (writeReg (LocState.regs (floc fs)) r₀ x) r₀ ≡ x)
  scratch s-out P fs x = record { gpk = λ _ → refl ; kept = λ _ → above-write (LocState.regs (floc fs)) Output x tt ; word = refl ; rd = refl } , refl , refl
  scratch s-in  P fs x = record { gpk = λ _ → refl ; kept = λ _ → above-write (LocState.regs (floc fs)) Input1 x tt ; word = refl ; rd = refl } , refl , refl

  mid : ∀ t (I : AbstractInstr) → fetch (t ++ I ∷ []) (length t) ≡ just I
  mid []      I = refl
  mid (_ ∷ t) I = mid t I

  len : ∀ t (I : AbstractInstr) → length (t ++ I ∷ []) ≡ suc (length t)
  len []      I = refl
  len (_ ∷ t) I = cong suc (len t I)

  scr-load : ∀ {r₀} → Scratch r₀ → ∀ j x A fs₀ → At A C R In fs₀ → fetch C (fpc fs₀) ≡ just (instr-load (s-word (p-slot j)) r₀)
           → readLoc (floc fs₀) (AtStack (current-frame (falloc fs₀)) j) ≡ just x
           → flat-step-straight (instr-load (s-word (p-slot j)) r₀) fs₀ ≡ rd-at (writeReg (LocState.regs (floc fs₀)) r₀ x) 1 fs₀
  scr-load {r₀} sc j x A fs₀ S f₀ rd = trans (cong (λ b → straight-at b I₁ fs₀) in?) (go sc)
    where
      I₁ = instr-load (s-word (p-slot j)) r₀
      in? : (j <ᵇ frame-slots (falloc fs₀)) ≡ true
      in? = subst (λ n → (j <ᵇ n) ≡ true) (sym (At.slots S)) (in-FR (tw A (fpc fs₀) (At.here S) f₀))
      go : ∀ {r} → Scratch r → straight-at true (instr-load (s-word (p-slot j)) r) fs₀ ≡ rd-at (writeReg (LocState.regs (floc fs₀)) r x) 1 fs₀
      go s-out = cong₂ (λ o z → record fs₀ { floc = ExecFinal.exec-load-with-value {FS} Output o (floc fs₀) ; fpc = z }) rd (Data.Nat.Properties.+-comm 1 (fpc fs₀))
      go s-in  = cong₂ (λ o z → record fs₀ { floc = ExecFinal.exec-load-with-value {FS} Input1 o (floc fs₀) ; fpc = z }) rd (Data.Nat.Properties.+-comm 1 (fpc fs₀))

-- ★ an instruction that is its operand's code and then `I`, at the relation's plain pair
record Ready (P : FunP) (A : Frames) (fs₀ : FlatState) (i : VIns ℕ) (s : ℕ) (r₀ : AbstractReg) (x : StoredValue FS) (I : AbstractInstr) : Set where
  n = length (opC P s r₀)
  field
    op  : Loaded P A fs₀ x n (opR P s r₀)
    got : fetch C (fpc fs₀ + n) ≡ just I
    end : suc (fpc fs₀ + n) ≡ fpc fs₀ + length (CE.insC P i)

ready : ∀ (i : VIns ℕ) s {r₀} I x → Scratch r₀ → ∀ {c frm bl e m st A fs₀} (L : Live (vstate frm bl (i ⨾ c) e m st) fs₀)
      → CFu.seqI (Live.P L) i c ≡ true → CE.insC (Live.P L) i ≡ opC (Live.P L) s r₀ ++ I ∷ []
      → memN s (proj₁ (Walk.walk none (FunP.LI (Live.P L)) (FunP.Pm (Live.P L)) (i ⨾ c))) ≡ true → e s ≡ just x
      → At A C R In fs₀ → Ready (Live.P L) A fs₀ i s r₀ x I
ready i s {r₀} I x sc {c} {frm} {bl} {e} {m} {st} {A} {fs₀} L sq ins lv es S = record
  { op  = by (FunP.col P s <ᵇ k) refl (CJ.Run.names {P} Rn s lv x es) (λ j {i′} f → code j (fetch-++ˡ (opC P s r₀) (I ∷ []) j i′ f))
  ; got = code (length (opC P s r₀)) (mid (opC P s r₀) I)
  ; end = trans (sym (Data.Nat.Properties.+-suc (fpc fs₀) (length (opC P s r₀)))) (cong (fpc fs₀ +_) (sym (trans (cong length ins) (len (opC P s r₀) I)))) }
  where
    P  = Live.P L
    Rn = Live.run L
    rgs = LocState.regs (floc fs₀)
    hf : LocState.halted (floc fs₀) ≡ false
    hf = CJ.Run.runs {P} Rn
    rest = proj₁ (CE.codeC P (FunP.ps P) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) c)
    -- its code in the plain program
    code : ∀ j {i′} → fetch (opC P s r₀ ++ I ∷ []) j ≡ just i′ → fetch C (fpc fs₀ + j) ≡ just i′
    code j {i′} f = CJ.at-seq P (fpc fs₀) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) i c sq (CJ.Run.at {P} Rn) j i′
                      (subst (λ t → fetch (t ++ rest) j ≡ just i′) (sym ins) (fetch-++ˡ (opC P s r₀ ++ I ∷ []) rest j i′ f))
    cs = FunP.col P s
    js = slot k (FunP.B P) cs
    by : ∀ b → (cs <ᵇ k) ≡ b → (if b then (if reg-ok rgs (Gp cs) then just (readReg rgs (Gp cs)) else nothing) else readLoc (floc fs₀) (AtStack (current-frame (falloc fs₀)) js)) ≡ just x
       → (∀ j {i′} → fetch (if b then [] else instr-load (s-word (p-slot js)) r₀ ∷ []) j ≡ just i′ → fetch C (fpc fs₀ + j) ≡ just i′)
       → Loaded P A fs₀ x (length (if b then [] else instr-load (s-word (p-slot js)) r₀ ∷ [])) (if b then Gp cs else r₀)
    by true  q nm at = record { rs = rgs ; left = record { gpk = λ _ → refl ; kept = kept-refl (FunP.h P) rgs ; word = refl ; rd = refl }
      ; ch = subst (λ z → FlatSteps R 0 (onto A fs₀) (onto A (record fs₀ { fpc = z }))) pc₀ []
      ; at = subst (λ z → At A C R In (record fs₀ { fpc = z })) pc₀ S
      ; still = stood pc₀
      ; rdd = trans (cong (λ b → b ∧ reg-ok rgs (Gp cs)) (FunP.gpfit P s q)) (proj₁ (ifRd-just (reg-ok rgs (Gp cs)) nm))
      ; wrd = proj₂ (ifRd-just (reg-ok rgs (Gp cs)) nm) }
      where
        pc₀ = sym (Data.Nat.Properties.+-identityʳ (fpc fs₀))
        stood : ∀ {z} (eq : fpc fs₀ ≡ z) → shifts (subst (λ z → FlatSteps R 0 (onto A fs₀) (onto A (record fs₀ { fpc = z }))) eq []) ≡ 0
        stood refl = refl
    by false q nm at = record { rs = writeReg rgs r₀ x ; left = proj₁ sc′ ; ch = proj₁ X ; at = proj₁ (proj₂ X) ; still = proj₂ (proj₂ X) ; rdd = proj₁ (proj₂ sc′) ; wrd = proj₂ (proj₂ sc′) }
      where
        sc′ = scratch sc P fs₀ x
        f₀ = subst (λ z → fetch C z ≡ just (instr-load (s-word (p-slot js)) r₀)) (Data.Nat.Properties.+-identityʳ (fpc fs₀)) (at 0 refl)
        X = carry-one A C R In (tw A) S hf hf f₀ refl (scr-load sc js x A fs₀ S f₀ nm)
