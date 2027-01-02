-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyFn — plan 0.159, the other tree walks, map B48: ★ THE LENT COPY'S FUNCTION AT
-- ITS CALL. The lowering's function (`Lowering.TreeWrite.copyFun`, read by `CopyCode.CC.MB`) is the copy's code
-- (`CopyMeaning.CMap.copyCode`, from the lent cover) at its blocks (`CopySetup.CSU.CSetup`: the pop, take, head and node
-- blocks, the waits' read in place), so its call is `CopyCall.CC.Call`'s, as `MapCall.MCl.Run` for the owned map.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
import Data.Nat
open import Data.List using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.CopyFn (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VIns; vblock; ret; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyMeaning fmt ans bw using (module CMap)
import Once.LinCore.VCode.Arm.TreeWrite.CopyCode
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCallNode fmt ans bw using (module CCN)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyOut fmt ans bw using (module CO)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr

module CF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ))
          {G : LF} {x : ℕ}
          (CB : CR.CovCp U ncty G x) {E′} {e : MV E′} (Mc : MapCore (CR.CovR.fG (CR.CovCp.rd CB)) e (CR.CovR.c (CR.CovCp.rd CB)))
          (nA : NotFn (μt (Kone ⊕f G))) where
  open CR.CovR (CR.CovCp.rd CB) using (p; qs; fs)
  open CR.CopyCode (CR.CovCp.cc CB) using (is)
  open Lowering U ncty using (module TreeWrite; seqI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup)
  open CMap {FS} U ncty wordOf ldConst fr P CB Mc nA using (copyCode)
  module K = Once.LinCore.VCode.Arm.TreeWrite.CopyCode.CC fmt ans bw U ncty x (wCT G) p qs fs [] []

  module Fn (lok : LitOK) (oV : OpC) (j : ℕ) (ps : List ℕ)
            (fF : findFn P (e-fn (nameOf j)) ≡ just (TreeWrite.copyFun x (wCT G) p qs fs j ps (is , CR.CopyCode.fr (CR.CovCp.cc CB)))) where
    F : VFun ℕ
    F = TreeWrite.copyFun x (wCT G) p qs fs j ps (is , CR.CopyCode.fr (CR.CovCp.cc CB))

    Cd : CCode
    Cd = copyCode lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) K.popL K.takeL K.endL

    module B (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) = K.MB {FS} wordOf ldConst fr P {G} (fr F) st is using (b0; b1; b2; ba; be; bh; bp; bt; next-eq; wbW)

    -- ★ the function's blocks: the copy's (opaque: a record of block proofs, compared by name — PruneBCode.SC's note)
    opaque
      SC : ∀ st → CSetup Cd (fr F) (VFun.blocks F) st
      SC st = record { bp = B.bp st ; bt = B.bt st ; b1 = B.b1 st ; bh = B.bh st
                     ; b2 = trans (B.b2 st) (cong (λ k → just (vblock [] (seqI is k))) (B.next-eq st))
                     ; wb = B.wbW st }

    -- ★ the visit the head's, the root's run the start block's (every node kept)
    vr : ∀ st θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF → CO.Run.At.VRun {FS} U ncty wordOf ldConst fr P (SC st) θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
    vr st θ hp₀ al₀ φ ansOf Good alF Mn csK M N₀ NF =
      CO.Run.At.vrun-head {FS} U ncty wordOf ldConst fr P (SC st) θ hp₀ al₀ φ ansOf Good alF Mn csK M N₀ NF (λ _ _ _ → refl) refl refl
    rr : ∀ st θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
       → CO.Run.At.VRunAt {FS} U ncty wordOf ldConst fr P (SC st) θ hp₀ al₀ {B} φ ansOf Good alF Mn csK M N₀ NF
           (CCN.startOf {FS} U ncty wordOf ldConst fr P Cd) (CCN.startOf {FS} U ncty wordOf ldConst fr P Cd) (ret (x ∷ []))
    rr st θ hp₀ al₀ φ ansOf Good alF Mn csK M N₀ NF =
      CO.Run.At.vrun-0 {FS} U ncty wordOf ldConst fr P (SC st) θ hp₀ al₀ φ ansOf Good alF Mn csK M N₀ NF (λ _ _ _ → refl)
        (CCN.startOf {FS} U ncty wordOf ldConst fr P Cd) (ret (x ∷ [])) refl
