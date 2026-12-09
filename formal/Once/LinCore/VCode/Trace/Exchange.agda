-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.Exchange (was `VXchgTr`, T4b) — plan 0.159 R4 (D744): the traces of the
-- exchange's straight stretches (`VCode.Sim.Exchange.Runs`, `VCode.Sim.Exchange.BuildNode`, `VCode.Sim.Step.Exchange`):
-- tag words (`vtag`), a cell's loads (`ldN`, before no sigop), its stores
-- (`stN`). Each stretch owes nothing (`VCode.Trace.Residue.VR.Str`); stated at the same
-- state shapes as `VCode.Machine.LoadCell`'s runs, the lengths the names' own.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
open import Data.List using (List; []; _∷_; length)
import Data.List
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)

module Once.LinCore.VCode.Trace.Exchange (fmt : TargetNum) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt using (VFun; vtag; module Machine)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; ldN; stN; module Lowering)
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.ResidueLowering

module XT {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ))
          (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (seqI)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Str; NotVop; Tr; VResR; tr-step; tr-+)
  open Once.LinCore.VCode.Trace.ResidueLowering.SL fmt bw {FS} ldConst fr P U ncty using (tr-seq)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)

  str-tags : ∀ (t : ℕ) ds K → Str (Data.List.map (λ n → vtag n t) ds) K
  str-tags t []       K = tt
  str-tags t (d ∷ ds) K = tt , str-tags t ds K

  str-st : ∀ p o (ns : Nm) K → Str (stN p o ns) K
  str-st p o []       K = tt
  str-st p o (n ∷ ns) K = tt , str-st p (suc o) ns K

  -- loads before no sigop
  str-ld : ∀ p o (ds : Nm) K → NotVop K → Str (ldN p o ds) K
  str-ld p o []            K nv = tt
  str-ld p o (d ∷ [])      K nv = nv , tt
  str-ld p o (d ∷ d′ ∷ ds) K nv = tt , str-ld p (suc o) (d′ ∷ ds) K nv

  -- a cell's loads, then as many stores into it
  str-ldst : ∀ p (ds ns : Nm) K → length ds ≡ length ns → Str (ldN p 0 ds) (seqI (stN p 0 ns) K)
  str-ldst p []       ns       K _  = tt
  str-ldst p (d ∷ ds) (n ∷ ns) K _  = str-ld p 0 (d ∷ ds) (seqI (stN p 0 (n ∷ ns)) K) tt
  str-ldst p (d ∷ ds) []       K ()

  len-ldN : ∀ p o (ns : Nm) → length (ldN p o ns) ≡ length ns
  len-ldN p o []       = refl
  len-ldN p o (n ∷ ns) = cong suc (len-ldN p (suc o) ns)

  len-stN : ∀ p o (ns : Nm) → length (stN p o ns) ≡ length ns
  len-stN p o []       = refl
  len-stN p o (n ∷ ns) = cong suc (len-stN p (suc o) ns)

  -- ★ the stretches' traces, at `VCode.Machine.LoadCell`'s state shapes
  tr-tags : ∀ frm bl c st ds t e m → Tr (length ds) (vstate frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) e m st)
  tr-tags frm bl c st ds t e m =
    subst (λ q → Tr q (vstate frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) e m st)) (Data.List.Properties.length-map (λ n → vtag n t) ds)
      (tr-seq (Data.List.map (λ n → vtag n t) ds) c (vstate frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) e m st) refl (str-tags t ds c))

  tr-ldN : ∀ frm bl c st p o ds e m → NotVop c → Tr (length ds) (vstate frm bl (seqI (ldN p o ds) c) e m st)
  tr-ldN frm bl c st p o ds e m nv =
    subst (λ q → Tr q (vstate frm bl (seqI (ldN p o ds) c) e m st)) (len-ldN p o ds)
      (tr-seq (ldN p o ds) c (vstate frm bl (seqI (ldN p o ds) c) e m st) refl (str-ld p o ds c nv))

  tr-stN : ∀ frm bl c st p o ns e m → Tr (length ns) (vstate frm bl (seqI (stN p o ns) c) e m st)
  tr-stN frm bl c st p o ns e m =
    subst (λ q → Tr q (vstate frm bl (seqI (stN p o ns) c) e m st)) (len-stN p o ns)
      (tr-seq (stN p o ns) c (vstate frm bl (seqI (stN p o ns) c) e m st) refl (str-st p o ns c))

  -- a cell's loads before its stores, at any state whose code is theirs
  tr-ldst : ∀ σ p (ds ns : Nm) K → VState.code σ ≡ seqI (ldN p 0 ds) (seqI (stN p 0 ns) K) → length ds ≡ length ns
          → Tr (length ds) σ
  tr-ldst σ p ds ns K ce le =
    subst (λ q → Tr q σ) (len-ldN p 0 ds) (tr-seq (ldN p 0 ds) (seqI (stN p 0 ns) K) σ ce (str-ldst p ds ns K le))

  -- ★ traces along a run's equations
  tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
  tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

  tr-plus : ∀ {a b σ σ₁} → stepsS P a σ ≡ σ₁ → Tr a σ → Tr b σ₁ → Tr (a + b) σ
  tr-plus {a} {b} e t₁ t₂ = tr-+ {a} {b} t₁ (subst (Tr b) (sym e) t₂)
