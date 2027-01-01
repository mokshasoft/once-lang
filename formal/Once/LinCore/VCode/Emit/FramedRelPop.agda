-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedRelPop — plan 0.159 step 4a (3e): ★ A FRAMED FUNCTION'S POP, IN ITS RELATION. Where a word was pushed
-- (`Pushed`), `vpop d` takes the last off: both machines read the same word (`FramedCells.Cell`), one frame less on, the plain pair past
-- the instruction with the word `d`'s (`FramedLive.pop-live-reg`, `pop-live-slot`). The emitted program pops into the name's register, or
-- into the scratch register and stores it through the frame register (`step-pop`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_; _<ᵇ_)
open import Data.List.Base using (List; []; _∷_; length; _++_)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Data.Bool.Base using (true; false; _∧_)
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

module Once.LinCore.VCode.Emit.FramedRelPop (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics}
  (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ))
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (C R : AbstractTrace) (owner : EntryId)
  -- the framed function that runs: itself, its frame, its body's pcs in both programs
  (F : Once.LinCore.VCode.Syntax.VFun fmt ℕ) (FR : ℕ) (In : ℕ → Set)
  (tw : ∀ A → Once.LinCore.VCode.Emit.FramedChain.Twin fmt {FS} ldConst k ro H FR A C R In)
  -- what is asked of the return addresses: the function calls nothing
  (Bk : List ℕ → Set) where

import Data.Nat
import Data.Maybe.Base
import Data.Nat.Properties
open import Data.Sum.Base using (inj₁)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open Once.LinCore.VCode.Syntax fmt using (VFun; VCode; vpop; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Alloc fmt using (none)
open import Once.LinCore.VCode.Compile.Slot using (slot)
open import Once.LinCore.VCode.Emit.Steady {FS} using (enters; in-++; in-one; steady-in)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (Seg; one; Anywhere)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (Kept; above-write)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (onto)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (Grown; none; more; over)
open import Once.LinCore.VCode.Emit.FramedCells fmt {FS} using (next; cells-keep; ≺-≢)
open import Once.LinCore.VCode.Emit.FramedMove fmt {FS} ldConst using (pop-flat)
open import Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H FR using (At; module At; carry-one)
open import Once.LinCore.VCode.Emit.FramedMem fmt {FS} ldConst using (ontoV; ontoM)
open import Once.LinCore.VCode.Emit.FramedRel fmt ans bw {FS} ldConst fr VP k ro H C R owner F FR In tw Bk using (FRel; FLive; module FLive; flive; at-past; free-ctl; moved-pop; put-FR; ite; itf)
open import Once.LinCore.VCode.Emit.FramedCode fmt {FS} ldConst k ro H FR using (Low)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (stack-frame)
open import Once.LinCore.VCode.Emit.FramedLive fmt {FS} ldConst fr VP k ro H C using (module FJ; pop-live-reg; pop-live-slot)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (rF)
open AbstractExec {FS} using (reg-rd)
open MemOps {FS} using (writeLocToStack)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; straight-at; flat-step-straight)
open FlatState using (floc; falloc; fpc)
open AllocState using (current-frame; frame-slots)
open Assemble ldConst fr VP k ro H C using (Live; module Live; AtO; stays; after; module CJ; module CFu; module CE)
open Calls ldConst fr VP k ro H C using (FunP; module FunP)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (mem; set; outOf)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
open Once.LinCore.VCode.Emit.Placed fmt using (pos-tail)
module PL = Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP

-- a word was pushed since the function's entry
Pushed : ∀ {al A} → Grown al A → Set
Pushed none     = ⊥
Pushed (more _) = ⊤

private
  -- the VCode machine's pop, the frames on
  vpop-eq : ∀ d B s al {c frm bl e st v} → LocState.halted s ≡ false → LocState.stackMem s (next B) 0 ≡ just v
          → stepS VP (vstate frm bl (vpop d ⨾ c) e (ontoM (over B) (mem s al)) st)
            ≡ vstate frm bl c (set e d v) (ontoM B (mem (FlatMachine.pop-mem {FS} Output (just v) s) al)) st
  vpop-eq d B s al {c} {frm} {bl} {e} {st} h q =
    trans (itf h) (cong (λ o → vstate frm bl c (set e d (outOf (ontoM B (mem (FlatMachine.pop-mem {FS} Output o s) al)))) (ontoM B (mem (FlatMachine.pop-mem {FS} Output o s) al)) st) q)

  -- the frame's register, another written
  word-kept : ∀ rgs r (v : StoredValue FS) → Low r → readReg (writeReg rgs r v) rF ≡ readReg rgs rF
  word-kept rgs r v l = proj₁ (above-write {k Data.Nat.∸ 1} rgs r v l (k Data.Nat.∸ 1) Data.Nat.Properties.≤-refl)

  rd-kept : ∀ (s : LocState FS) r (v : StoredValue FS) → Low r → reg-rd (record s { regs = writeReg (LocState.regs s) r v }) rF ≡ reg-rd s rF
  rd-kept s r v l = cong (λ b → (k Data.Nat.∸ 1 <ᵇ FrameSemantics.fs-gp FS) ∧ b)
                         (proj₂ (above-write {k Data.Nat.∸ 1} (LocState.regs s) r v l (k Data.Nat.∸ 1) Data.Nat.Properties.≤-refl))

-- ★★ THE STEP OF `vpop d`
step-pop : ∀ d {c σ fs} (f : FLive σ fs) → Pushed (FLive.grown f) → VState.code (FLive.σ₀ f) ≡ vpop d ⨾ c → CFu.seqI (Live.P (FLive.live f)) (vpop d) c ≡ true
         → Seg {FS} ldConst fr VP R FRel (Anywhere {FS} ldConst fr) σ fs
step-pop d (flive _ _ _ _ _ _ none _ _ _ _ _) () _ _
step-pop d {c} (flive _ (vstate frm bl _ e m@(mem ms mal) st) fs₀ refl refl L (more {B} G) a ((v , vv , vf , nsv) , cl) S (q₀ , p) bk) _ refl sq = by (FunP.col P d <ᵇ k) refl
  where
    P  = Live.P L
    Rn = Live.run L
    σ₀ = vstate frm bl (vpop d ⨾ c) e m st
    σ  = ontoV fr VP (over B) σ₀
    al = falloc fs₀
    rgs = LocState.regs (floc fs₀)
    hv : LocState.halted ms ≡ false
    hv = CJ.vm-runs P Rn
    hf : LocState.halted (floc fs₀) ≡ false
    hf = CJ.Run.runs {P} Rn
    st-eq = CJ.step-eq P {σ₀} refl hv
    ow : AtO P st (stepS VP σ₀)
    ow = stays L tt (after P (just (vpop d)) (λ _ _ _ → refl) c)
    eqA : stepS VP σ ≡ vstate frm bl c (set e d v) (ontoM B (FJ.popM′ P v m)) st
    eqA = vpop-eq d B ms mal hv vv
    rest = proj₁ (CE.codeC P (FunP.ps P) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) c)
    code : ∀ j {i} → fetch (CE.insC P (vpop d) ++ rest) j ≡ just i → fetch C (fpc fs₀ + j) ≡ just i
    code j {i} = CJ.at-seq P (fpc fs₀) (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) (vpop d) c sq (CJ.Run.at {P} Rn) j i
    bounds : All (FunP.Bl P) (CE.insC P (vpop d))
    bounds = CJ.bel-hd P (CJ.Run.nx {P} Rn) (CJ.Run.lab {P} Rn) (vpop d) c sq (CJ.Run.bel {P} Rn)
    seg : ∀ {M fs₁} (ch : FlatSteps R M (onto (over B) fs₀) (onto B fs₁)) → enters ch ≡ 0 → FLive (vstate frm bl c (set e d v) (ontoM B (FJ.popM′ P v m)) st) (onto B fs₁)
        → Seg {FS} ldConst fr VP R FRel (Anywhere {FS} ldConst fr) σ (onto (over B) fs₀)
    seg ch t F′ = one {FS} ldConst fr (_ , _ , ch , subst (λ τ → FRel τ _) (sym eqA) (inj₁ F′) , free-ctl {σ} refl , t , _)
    by : ∀ b → (FunP.col P d <ᵇ k) ≡ b → Seg {FS} ldConst fr VP R FRel (Anywhere {FS} ldConst fr) σ (onto (over B) fs₀)
    -- … into a register
    by true q = seg {1} {F₁} ch₁ (in-one ch₁ (proj₁ mv) refl)
                    (flive B (vstate frm bl c (set e d v) (FJ.popM′ P v m) st) F₁ refl refl
                           (pop-live-reg (vpop d) d v L st-eq ow sq refl refl q nsv kp) G a
                           (cells-keep {s = ms} {t = floc fs₀} G (λ _ _ → refl) (λ _ _ → refl) cl)
                           (at-past _ _ a G S (word-kept rgs r v lo) (rd-kept (floc fs₀) r v lo) (subst In pc′ (proj₁ (proj₂ mv))))
                           (q₀ , pos-tail {F = F} p) bk)
      where
        cd = FunP.col P d
        r  = Gp cd
        F₁ = FJ.popR P v cd (length (CE.insC P (vpop d))) fs₀
        ins : CE.insC P (vpop d) ≡ instr-ctrl (c-pop r) ∷ []
        ins = ite q
        f₀ : fetch C (fpc fs₀) ≡ just (instr-ctrl (c-pop r))
        f₀ = subst (λ z → fetch C z ≡ just (instr-ctrl (c-pop r))) (Data.Nat.Properties.+-identityʳ (fpc fs₀)) (code 0 (cong (λ t → fetch (t ++ rest) 0) ins))
        mv = moved-pop (tw (over B) (fpc fs₀) (At.here S) f₀)
        lo : Low r
        lo = proj₂ (proj₂ mv)
        pc′ : suc (fpc fs₀) ≡ fpc fs₀ + length (CE.insC P (vpop d))
        pc′ = trans (Data.Nat.Properties.+-comm 1 (fpc fs₀)) (cong (λ t → fpc fs₀ + length t) (sym ins))
        kp : Kept k (FunP.h P) rgs (writeReg rgs r v)
        kp lt = above-write rgs r v (proj₁ (proj₁ (hd (subst (All (FunP.Bl P)) ins bounds)) lt))
          where
            hd : ∀ {i} → All (FunP.Bl P) (i ∷ []) → FunP.Bl P i
            hd (b ∷ []) = b
        ch : FlatSteps R 1 (onto (over B) fs₀) (onto B (FJ.popR P v cd 1 fs₀))
        ch = subst (λ z → FlatSteps R 1 (onto (over B) fs₀) (onto B (record fs₀ { floc = FlatMachine.pop-mem {FS} r (just v) (floc fs₀) ; fpc = z }))) (Data.Nat.Properties.+-comm 1 (fpc fs₀))
                   (subst (λ o → FlatSteps R 1 (onto (over B) fs₀) (onto B (record fs₀ { floc = FlatMachine.pop-mem {FS} r o (floc fs₀) ; fpc = suc (fpc fs₀) }))) vf
                          (pop-flat R B r fs₀ hf (proj₁ mv) (FunP.gpfit P d q)))
        ch₁ : FlatSteps R 1 (onto (over B) fs₀) (onto B F₁)
        ch₁ = subst (λ n → FlatSteps R 1 (onto (over B) fs₀) (onto B (FJ.popR P v cd n fs₀))) (sym (cong length ins)) ch
    -- … into a slot: the scratch register popped, then stored through the frame register (`carry-one`)
    by false q = seg {2} {F₂} (subst (λ n → FlatSteps R 2 (onto (over B) fs₀) (onto B (FJ.popS P v j n fs₀))) (sym (cong length ins)) (FlatSteps-++ ch (proj₁ X)))
                     (in-end (sym (cong length ins)) (FlatSteps-++ ch (proj₁ X)) (in-++ ch (proj₁ X) (in-one ch (proj₁ mv) refl) (steady-in (proj₁ X) (proj₂ (proj₂ X)))))
                     (flive B (vstate frm bl c (set e d v) (FJ.popM′ P v m) st) F₂ refl refl
                            (pop-live-slot (vpop d) d v L st-eq ow sq refl refl q nsv (λ _ → above-write rgs Output v tt)) G a
                            (cells-keep {s = ms} {t = floc fs₀} G (λ _ _ → refl) (λ g l → stack-frame s₁ cur j v g 0 (λ e′ → ≺-≢ l (sym e′))) cl)
                            (at-past _ _ a G S refl refl (subst In pc′ (At.here (proj₁ (proj₂ X)))))
                            (q₀ , pos-tail {F = F} p) bk)
      where
        j   = slot k (FunP.B P) (FunP.col P d)
        -- a chain's end written otherwise
        in-end : ∀ {M m n} (eq : m ≡ n) (c : FlatSteps R M (onto (over B) fs₀) (onto B (FJ.popS P v j m fs₀))) → enters c ≡ 0
                 → enters (subst (λ n → FlatSteps R M (onto (over B) fs₀) (onto B (FJ.popS P v j n fs₀))) eq c) ≡ 0
        in-end refl c t = t
        cur = current-frame al
        I₂  = instr-store Output (p-slot j)
        s₁  = FlatMachine.pop-mem {FS} Output (just v) (floc fs₀)
        F₂  = FJ.popS P v j (length (CE.insC P (vpop d))) fs₀
        ins : CE.insC P (vpop d) ≡ instr-ctrl (c-pop Output) ∷ I₂ ∷ []
        ins = itf q
        f₀ : fetch C (fpc fs₀) ≡ just (instr-ctrl (c-pop Output))
        f₀ = subst (λ z → fetch C z ≡ just (instr-ctrl (c-pop Output))) (Data.Nat.Properties.+-identityʳ (fpc fs₀)) (code 0 (cong (λ t → fetch (t ++ rest) 0) ins))
        f₁ : fetch C (suc (fpc fs₀)) ≡ just I₂
        f₁ = subst (λ z → fetch C z ≡ just I₂) (Data.Nat.Properties.+-comm (fpc fs₀) 1) (code 1 (cong (λ t → fetch (t ++ rest) 1) ins))
        mv = moved-pop (tw (over B) (fpc fs₀) (At.here S) f₀)
        -- the scratch register popped
        Fₘ = record fs₀ { floc = s₁ ; fpc = suc (fpc fs₀) }
        Sₘ : At B C R In Fₘ
        Sₘ = at-past s₁ (suc (fpc fs₀)) a G S refl refl (proj₁ (proj₂ mv))
        ch : FlatSteps R 1 (onto (over B) fs₀) (onto B Fₘ)
        ch = subst (λ o → FlatSteps R 1 (onto (over B) fs₀) (onto B (record fs₀ { floc = FlatMachine.pop-mem {FS} Output o (floc fs₀) ; fpc = suc (fpc fs₀) }))) vf
                   (pop-flat R B Output fs₀ hf (proj₁ mv) refl)
        in? : (j <ᵇ frame-slots al) ≡ true
        in? = subst (λ n → (j <ᵇ n) ≡ true) (sym (At.slots S)) (put-FR (tw B (suc (fpc fs₀)) (At.here Sₘ) f₁))
        ex : flat-step-straight I₂ Fₘ ≡ FJ.popS P v j 2 fs₀
        ex = trans (cong (λ b → straight-at b I₂ Fₘ) in?) (cong (λ z → record fs₀ { floc = writeLocToStack s₁ cur j v ; fpc = z }) (Data.Nat.Properties.+-comm 2 (fpc fs₀)))
        X = carry-one B C R In (tw B) Sₘ hf hf f₁ refl ex
        pc′ : fpc fs₀ + 2 ≡ fpc fs₀ + length (CE.insC P (vpop d))
        pc′ = cong (λ t → fpc fs₀ + length t) (sym ins)
