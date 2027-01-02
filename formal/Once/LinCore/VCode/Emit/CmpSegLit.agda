-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.CmpSegLit — plan 0.159 (plan 0.165 C1): the segment of a literal folded into the
-- comparison cased at once after it (`vlit d n ⨾ vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁`, one
-- compare-and-branch with the literal its immediate), for `VCode.Emit.Step`.
--
-- Four VCode steps: the literal's (`AssembleLit.LitStep`'s operand facts), then the three of the comparison
-- (`AssembleCmp.StepCmp`), run at the literal's state against the flat machine not yet moved (`CmpLit.ofLit`).
-- The program's facts are `CmpSeg.CmpFacts` with the operands found by `atH d (ro-lit n)`; the literal's name
-- is dead past the SigOp (used once there, `UsedOnce.dead-seq`), so no arm reads it.
------------------------------------------------------------------------

import Once.Spec.Name
open import Data.Nat using (ℕ; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Maybe.Base using (just)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (+_)
import Data.Nat
import Once.LinCore.VCode.Emit.Op
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Arith.CmpOp using (CmpOp)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit; int)

module Once.LinCore.VCode.Emit.CmpSegLit (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.Placed
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; module VFun; vlit; vop; vnz; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; none; module Walk)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ; mem-unionʳ; mem-minus; not-one)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt {FS} using (module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleCmp fmt {FS} using (module AssembleCmpJ)
open import Once.LinCore.VCode.Emit.AssembleLit fmt {FS} using (module AssembleLitJ)
open import Once.LinCore.VCode.Emit.CmpSeg fmt {FS} using (module CmpSegJ; unF-r)
open import Once.LinCore.VCode.Emit.CmpLit fmt {FS} using (module JointCmpL)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (Inst; module Inst)

private
  ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
  ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt

  t≢f : true ≡ false → ⊥
  t≢f ()

module CmpSegLitJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image using (Live; module Live; module CE; module CJ; module CFu; LitC)
  open AssembleOp ldConst fr VP k ro H image using (module CFz)
  open AssembleCmpJ ldConst fr VP k ro H image using (module StepCmp; CmpOut; module CC)
  open AssembleLitJ ldConst fr VP k ro H image using (module LitStep)
  open CmpSegJ ldConst fr VP k ro H image using (module CmpFacts; module UO; module CW)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS)
  module CL (P : FunP) = JointCmpL ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.Bl P) (FunP.gpfit P) (FunP.slfit P) (FunP.bufit P)

  module CmpSegL (I : Inst ro) (lc : LitC) {d n s as a t a′ t′ l₀ a₀ l₁ a₁ frm bl e m st fs}
                 (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) fs)
                 (cd : CFu.litOk (Live.P L) d n as ≡ true)
                 {o : CmpOp} {pre : AbstractTrace} {r : AbstractReg} {x : ROpnd}
                 (oq : CFu.cmpOk (Live.P L) a t a′ t′ ≡ true) (co : CFu.semOf (Live.P L) s ≡ just o)
                 (oe : CE.opRegs (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) (CE.spillRegs (Live.P L)) as ≡ just (pre , ro-reg r ∷ x ∷ []))
                 (E : CC.Cmp (Live.P L) (vlit {b = int} d (+ n)) (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) o pre r x l₀ a₀ l₁ a₁)
                 (Z : CFz.LitEx (Live.P L) e d n (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁)) where
    P  = Live.P L
    Rn = Live.run L
    mf = CE.atH P d (ro-lit n)
    pos = proj₂ (Live.place L)
    pos₁ = Once.LinCore.VCode.Emit.Placed.pos-tail fmt {ℕ} {FunP.fn P} {vlit {b = int} d (+ n)} {vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁} pos
    open CmpFacts P {s} {as} {a} {t} {a′} {t′} {l₀} {a₀} {l₁} {a₁} oq co pos₁
    -- the operands' words at the literal's state
    private
      module LS = LitStep I lc L using (G; K; e₁; k0; m₁; ws)
    X : RegAns.RegD ldConst s LS.ws
    X = Z (proj₂ LS.G)
    pw : Step.pureW {FS} {ℕ} Data.Nat._≟_ ldConst s ≡ true
    pw = trans (sym (Once.LinCore.VCode.Emit.Op.Kinds.shape-eq fmt {FS} ldConst k ro s)) shp

    -- the literal's name dead past the SigOp: in no arm (the flag's name is dead there too)
    W₂ = unionN (t′ ∷ []) (unionN (JL l₀ a₀) (JL l₁ a₁))
    dW : memN d (minusN W₂ (t ∷ [])) ≡ false
    dW = unF-r d (a′ ∷ []) (minusN W₂ (t ∷ []))
           (UO.H.dead-seq d fn pos (cnt d (∧-l {CE.once P d} cd)) (one d) (∧-l {memN d as} (∧-r {CE.once P d} cd)))
    inU : ∀ b → memN d (JL (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ true → memN d W₂ ≡ true
    inU true  q = mem-unionʳ d (t′ ∷ []) (unionN (JL l₀ a₀) (JL l₁ a₁)) (mem-unionˡ d (JL l₀ a₀) (JL l₁ a₁) q)
    inU false q = mem-unionʳ d (t′ ∷ []) (unionN (JL l₀ a₀) (JL l₁ a₁)) (mem-unionʳ d (JL l₀ a₀) (JL l₁ a₁) q)
    deadJ : ∀ b z → memN d (JL (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ z → d ≢ t → z ≡ false
    deadJ b false q nt = refl
    deadJ b true  q nt = ⊥-elim (t≢f (trans (sym (mem-minus d W₂ (t ∷ []) (inU b q) (not-one nt))) dW))
    deadD′ : ∀ b → Dec (d ≡ t) → memN d (CW.jlive P (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false
    deadD′ b (yes p) = subst (λ y → memN y (CW.jlive P (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false) (sym p) (deadT b)
    deadD′ b (no nt) = trN d (if b then l₀ else l₁) (if b then a₀ else a₁) (deadJ b _ refl nt)
    deadD : ∀ b → memN d (CW.jlive P (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false
    deadD b = deadD′ b (d Data.Nat.≟ t)

    -- the literal's step, then the comparison's segment at its state
    σ₁ = vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) LS.e₁ LS.m₁ st
    s₀ : stepS VP (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) ≡ σ₁
    s₀ = CFz.Known.k-step {P} LS.K frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) st
    out : CmpOut P σ₁ frm bl st fs t a′ t′ l₀ a₀ l₁ a₁ (CJ.Run.lab {P} Rn)
    out = StepCmp.out L (proj₁ (Live.place L) , pos₁) mf o pre r x
            (CL.ofLit P Rn LS.K refl E (proj₂ LS.G) deadD) oq co oe (proj₂ LS.G) pw X deadA deadT LS.k0
