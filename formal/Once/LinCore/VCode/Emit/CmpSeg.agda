-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.CmpSeg — plan 0.159 (plan 0.165 C1): the compare-and-branch segment's facts
-- at a related state, for `VCode.Emit.Step`.
--
-- At `vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁` whose code is not its own (`Fusion.seqI`
-- false: the emission's `cmpD` taken), the decision taken apart (`cmpK-inv`, `ite-inv`), the
-- SigOp's operands' words (the run's definedness), its residue (`RegEx` by the register shape,
-- `CmpShape.cmp-reg`, and the words' decoding the step's hypothesis gives at that shape), and the
-- names `a`, `t` dead in both arms (`UsedOnce.dead-seq`, `dead-brt`: each used once). With them,
-- `AssembleCmp.StepCmp`. Step adds the arms and the segment's record (`Layers`' counts).
-- What only the program gives (the decision, the shape, the deadness) is `CmpFacts`, over the operands' places
-- `mf`: shared with the literal folded into the comparison (`VCode.Emit.CmpSegLit`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; _≤_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Arith.CmpOp using (CmpOp)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.CmpSeg (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Check.UsedOnce
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; module VFun; vop; vnz; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; lookupL; livesF; paramsOf; loud; module Walk)
open import Once.LinCore.VCode.Compile.Check fmt using (subN)
open import Once.LinCore.VCode.Emit.Names fmt using (≡ᵇ⇒≡′; refl-ᵇ; mem-unionˡ; mem-unionʳ)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (subN-mem)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble; module AssembleOp; gets-total)
open import Once.LinCore.VCode.Emit.AssembleCmp fmt {FS} using (module AssembleCmpJ)
open import Once.LinCore.VCode.Emit.CmpShape fmt {FS} using (module CmpInv)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)

private
  ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
  ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt

  t≢f : true ≡ false → ⊥
  t≢f ()

  -- a name in neither side of a union: in neither part
  unF-r′ : ∀ n xs ys b → memN n ys ≡ b → memN n (unionN xs ys) ≡ false → memN n ys ≡ false
  unF-r′ n xs ys true  e q = ⊥-elim (t≢f (trans (sym (mem-unionʳ n xs ys e)) q))
  unF-r′ n xs ys false e q = e

  unF-l′ : ∀ n xs ys b → memN n xs ≡ b → memN n (unionN xs ys) ≡ false → memN n xs ≡ false
  unF-l′ n xs ys true  e q = ⊥-elim (t≢f (trans (sym (mem-unionˡ n xs ys e)) q))
  unF-l′ n xs ys false e q = e

unF-r : ∀ n xs ys → memN n (unionN xs ys) ≡ false → memN n ys ≡ false
unF-r n xs ys = unF-r′ n xs ys (memN n ys) refl

unF-l : ∀ n xs ys → memN n (unionN xs ys) ≡ false → memN n xs ≡ false
unF-l n xs ys = unF-l′ n xs ys (memN n xs) refl

-- the emission's conditional comparison, taken
ite-inv : ∀ b (X : Maybe CmpOp) {o} → (if b then X else nothing) ≡ just o → b ≡ true × X ≡ just o
ite-inv true  X q = refl , q
ite-inv false X ()

module CmpSegJ (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro image using (Live; module Live; module CE; module CJ; module CFu)
  open AssembleOp ldConst fr VP k ro image using (regXby; module CRX)
  open AssembleCmpJ ldConst fr VP k ro image using (module StepCmp; module CC; CmpOut)
  open Calls ldConst fr VP k ro image using (FunP; module FunP)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; Env; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (pureE; wordsB; regK; kind; sizeC; bufI; countN; usesF)
  module UO = Once.LinCore.VCode.Check.UsedOnce.Gen fmt {FS} ldConst k ro
  module CI (P : FunP) = CmpInv ldConst k ro (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  module CW (P : FunP) = Walk loud (FunP.LI P) (FunP.Pm P)

  -- the register shape (no arch part): pure, argument words, its answer a register's
  RShape : Sig → Bool
  RShape s = pureE (effect (Sig.info s)) ∧ wordsB (SigOpInfo.baseA (Sig.info s)) ∧ regK (kind (SigOpInfo.conB (Sig.info s)))

  -- the emission's test taken apart: one comparison, the operands a register and one more
  cmpK-inv : ∀ P O M → CFu.cmpK P O M ≡ true
           → Σ CmpOp λ o → Σ AbstractTrace λ pre → Σ AbstractReg λ r → Σ ROpnd λ x → O ≡ just o × M ≡ just (pre , ro-reg r ∷ x ∷ [])
  cmpK-inv P (just o) (just (pre , ro-reg r ∷ x ∷ [])) _ = o , pre , r , x , refl , refl
  cmpK-inv P nothing  M ()
  cmpK-inv P (just o) nothing ()
  cmpK-inv P (just o) (just (pre , [])) ()
  cmpK-inv P (just o) (just (pre , ro-reg r ∷ [])) ()
  cmpK-inv P (just o) (just (pre , ro-reg r ∷ x ∷ y ∷ xs)) ()
  cmpK-inv P (just o) (just (pre , ro-at r j ∷ xs)) ()
  cmpK-inv P (just o) (just (pre , ro-lit n ∷ xs)) ()

  -- ★ the segment's facts of the program: the operands found by `mf`
  module CmpFacts (P : FunP) {s : Sig} {as : List ℕ} {a t a′ t′ l₀ : ℕ} {a₀ : List ℕ} {l₁ : ℕ} {a₁ : List ℕ}
                  (mf : ℕ → CE.Mem′ P) (cq : CFu.cmpD P mf s as a t a′ t′ ≡ true)
                  (pos : Once.LinCore.VCode.Emit.Placed.Pos fmt (FunP.fn P) (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁)) where
    fn  = FunP.fn P
    bls = VFun.blocks fn
    si  = Sig.info s

    cnd = (a ≡ᵇ a′) ∧ (t ≡ᵇ t′) ∧ CE.once P a ∧ CE.once P t
    K   = cmpK-inv P (if cnd then CE.cmpOfE P (SigOpInfo.sem si) else nothing) (CE.opRegs P mf (CE.spillRegs P) as) cq
    o   = proj₁ K
    pre = proj₁ (proj₂ K)
    r   = proj₁ (proj₂ (proj₂ K))
    x   = proj₁ (proj₂ (proj₂ (proj₂ K)))
    oe : CE.opRegs P mf (CE.spillRegs P) as ≡ just (pre , ro-reg r ∷ x ∷ [])
    oe = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ K))))
    IT  = ite-inv cnd (CE.cmpOfE P (SigOpInfo.sem si)) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ K)))))
    oq : cnd ≡ true
    oq = proj₁ IT
    co : CE.cmpOfE P (SigOpInfo.sem si) ≡ just o
    co = proj₂ IT

    -- the register shape
    shp : RShape s ≡ true
    shp = CI.cmp-reg P (SigOpInfo.name si) (SigOpInfo.sem si) (SigOpInfo.baseA si) (SigOpInfo.conB si) o
            (CI.cmp-inv P (SigOpInfo.sem si) o co)
    la : length as ≤ FunP.B P
    la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) 1)
           (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (bufI (vop s as (a ∷ []))) (proj₂ (sizeC (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁))))
             (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.Placed.Sizes.code-buf fmt ldConst k ro fn pos) (FunP.fnbuf P)))

    -- a and t used once: dead in both arms
    aa′ : a ≡ a′
    aa′ = ≡ᵇ⇒≡′ (∧-l {a ≡ᵇ a′} oq)
    tt′ : t ≡ t′
    tt′ = ≡ᵇ⇒≡′ (∧-l {t ≡ᵇ t′} (∧-r {a ≡ᵇ a′} oq))
    onA : CE.once P a ≡ true
    onA = ∧-l {CE.once P a} (∧-r {t ≡ᵇ t′} (∧-r {a ≡ᵇ a′} oq))
    onT : CE.once P t ≡ true
    onT = ∧-r {CE.once P a} (∧-r {t ≡ᵇ t′} (∧-r {a ≡ᵇ a′} oq))
    cnt : ∀ n → CE.once P n ≡ true → countN n (usesF fn) ≡ 1
    cnt n q = subst (λ u → countN n u ≡ 1) (FunP.usE P) (≡ᵇ⇒≡′ q)
    one : ∀ n → memN n (n ∷ []) ≡ true
    one n = cong (λ b → b ∨ false) (refl-ᵇ n)

    JL = Walk.jlive loud (lookupL (livesF fn)) (paramsOf bls)
    trN : ∀ n l′ a″ → memN n (JL l′ a″) ≡ false → memN n (CW.jlive P l′ a″) ≡ false
    trN n l′ a″ q = subst₂ (λ LI′ Pm′ → memN n (Walk.jlive loud LI′ Pm′ l′ a″) ≡ false) (sym (FunP.liE P)) (sym (FunP.pmE P)) q

    dA : memN a (unionN (JL l₀ a₀) (JL l₁ a₁)) ≡ false
    dA = unF-r a (t′ ∷ []) (unionN (JL l₀ a₀) (JL l₁ a₁))
           (UO.H.dead-seq a fn pos (cnt a onA) (one a) (subst (λ y → memN a (y ∷ []) ≡ true) aa′ (one a)))
    deadA : ∀ b → memN a (CW.jlive P (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false
    deadA true  = trN a l₀ a₀ (unF-l a (JL l₀ a₀) (JL l₁ a₁) dA)
    deadA false = trN a l₁ a₁ (unF-r a (JL l₀ a₀) (JL l₁ a₁) dA)

    posT : Once.LinCore.VCode.Emit.Placed.Pos fmt fn (vnz t a′ ⨾ brt t l₀ a₀ l₁ a₁)
    posT = subst (λ z → Once.LinCore.VCode.Emit.Placed.Pos fmt fn (vnz t a′ ⨾ brt z l₀ a₀ l₁ a₁)) (sym tt′)
             (Once.LinCore.VCode.Emit.Placed.pos-tail fmt {ℕ} {fn} {vop s as (a ∷ [])} {vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁} pos)
    DT : (memN t (JL l₀ a₀) ≡ false) × (memN t (JL l₁ a₁) ≡ false)
    DT = UO.H.dead-brt t fn {vnz t a′} {l₀} {a₀} {l₁} {a₁} posT (cnt t onT) (one t)
    deadT : ∀ b → memN t (CW.jlive P (if b then l₀ else l₁) (if b then a₀ else a₁)) ≡ false
    deadT true  = trN t l₀ a₀ (proj₁ DT)
    deadT false = trN t l₁ a₁ (proj₂ DT)

  -- ★ the segment's facts at a related state
  module CmpSeg {s as a t a′ t′ l₀ a₀ l₁ a₁ frm bl e m st fs}
                (L : Live (vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) fs)
                (cq : CFu.cmpD (Live.P L) (CE.noMem (Live.P L)) s as a t a′ t′ ≡ true)
                (RI : RShape s ≡ true → ∀ {ws} → gets e as ≡ just ws → CRX.RegIn (Live.P L) s ws) where
    P   = Live.P L
    Rn  = Live.run L
    open CmpFacts P {s} {as} {a} {t} {a′} {t′} {l₀} {a₀} {l₁} {a₁} (CE.noMem P) cq (proj₂ (Live.place L))

    -- the residue: the words decode at the register shape
    G   = gets-total {ldConst = ldConst} e as (λ n mn → CJ.Run.dfn {P} Rn n
            (subN-mem n as (CJ.Run.D {P} Rn) (∧-l {subN as (CJ.Run.D {P} Rn)} (CJ.Run.defd {P} Rn)) mn))
    ws  = proj₁ G
    g : gets e as ≡ just ws
    g   = proj₂ G
    X : RegAns.RegEx ldConst s ws m
    X = regXby L s as ws e m shp g (RI shp g) (CJ.vm-runs P Rn) refl la

    -- ★ the segment at the relation
    out : CmpOut P (vstate frm bl (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) frm bl st fs t a′ t′ l₀ a₀ l₁ a₁ (CJ.Run.lab {P} Rn)
    out = StepCmp.out L (Live.place L) (CE.noMem P) o pre r x (CC.ofRun P Rn oq co oe g) oq co oe g X deadA deadT
