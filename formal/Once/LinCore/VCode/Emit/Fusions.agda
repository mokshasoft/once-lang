-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Fusions — plan 0.159: ★ WHAT THE EMISSION FUSES, in the relation. An instruction whose
-- code is not its own (`View.own` false) starts a segment of several VCode steps against one flat stretch. One
-- case on the emission's view (`VCode.Emit.View.SegV`): a load, or a literal, and the register SigOp reading it
-- (D652); a comparison kept as a tag (`VCode.Emit.FusedTag`); a comparison, a tag or a word in memory and the
-- branch on it (`VCode.Emit.FusedBranch`, `FusedLoadBranch`). The name that goes away is used once: dead past the
-- fold (`VCode.Emit.OnceDead`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; _⊔_; _+_)
open import Data.Bool using (true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Maybe.Base using (just)
open import Data.Integer using (+_)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Emit.Fusions (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Emit.Segment
import Once.LinCore.VCode.Emit.FusedBranch
import Once.LinCore.VCode.Emit.FusedLoadBranch
import Once.LinCore.VCode.Emit.FusedTag
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; module Step; module Machine; vld; vlit; vop; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
open import Once.LinCore.VCode.Emit.Assemble fmt using (module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt using (module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleLit fmt using (module AssembleLitJ)
open import Once.LinCore.VCode.Emit.CmpSeg fmt using (module CmpSegJ)
open import Once.LinCore.VCode.Emit.LitSeg fmt using (module LitSegJ)
open import Once.LinCore.VCode.Emit.OnceDead fmt using (self; module OnceDeadJ)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)

private
  ∧-l = Once.LinCore.VCode.Check.Soundness.∧-l fmt
  ∧-r = Once.LinCore.VCode.Check.Soundness.∧-r fmt

module Fused {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open FlatMachine {FS} using (FlatState)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate)
  open Calls {FS} ldConst fr VP k ro H image using (module FunP)
  open Assemble {FS} ldConst fr VP k ro H image
  open AssembleOp {FS} ldConst fr VP k ro H image using (step-fused; module CFz; module CL; module CRS)
  open AssembleLitJ {FS} ldConst fr VP k ro H image using (module LitStep)
  open CmpSegJ {FS} ldConst fr VP k ro H image using (module CmpSeg)
  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro H image I
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; regSig)
  open Once.LinCore.VCode.Emit.FusedBranch.FusedBranches fmt ans bw {FS} ldConst fr VP k ro H image I using (module TgAt; module CmpS; cmpLSeg)
  open Once.LinCore.VCode.Emit.FusedLoadBranch.FusedLoadBranches fmt ans bw {FS} ldConst fr VP k ro H image I using (module LdBr)
  open Once.LinCore.VCode.Emit.FusedTag.FusedTags fmt ans bw {FS} ldConst fr VP k ro H image I using (tagRSeg; tagLSeg)
  private
    module LG = LitSegJ {FS} ldConst fr VP k ro H image
    module OD = OnceDeadJ {FS} ldConst fr VP k ro H image

  -- ★ (D652) the load and the SigOp reading the word in memory: two VCode steps (K = 1) over one flat stretch; the
  -- loaded state's observation the SigOp's (the residue keeps it)
  fzSeg : ∀ {h p j s as r c′ c₀ ars frm bl e m st fs} (L : Live (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
        → CE.fuse? (Live.P L) h p s as ≡ true
        → CE.opRegs (Live.P L) (CE.atH (Live.P L) h (ro-at (CE.gp (Live.P L) p) j))
            (CE.spillFor (Live.P L) s (CE.litsM (Live.P L) (CE.atH (Live.P L) h (ro-at (CE.gp (Live.P L) p) j)) as)) as ≡ just (c₀ , ars)
        → CFz.Folded (Live.P L) (vld h p j) s as r c′ c₀ ars
        → CFz.FzEx (Live.P L) e m h p j (vop s as (r ∷ []) ⨾ c′)
        → ArmSeg (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs
  fzSeg {h} {p} {j} {s} {as} {r} {c′} {c₀} {ars} {frm} {bl} {e} {m} {st} {fs} L fq oe E Z =
    seg2 {vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st} (proj₁ (proj₂ F′)) (proj₁ (proj₂ (proj₂ F′)))
      (obsR s (proj₁ (proj₂ (proj₂ F))) m₁ (proj₁ F′)) (ite0 (LocState.halted (Mem.loc m))) (ite0 (LocState.halted (Mem.loc m₁)))
      (proj₁ G , proj₁ (proj₂ G) , proj₁ (proj₂ (proj₂ G)) , proj₂ (proj₂ (proj₂ (proj₂ G))))
    where
      P  = Live.P L
      f₂ = ∧-r {regSig s} fq
      f₃ = ∧-r {CE.inReg P p} f₂
      -- the loaded name read by the SigOp alone
      dead = OD.dead-past P (∧-l {CE.once P h} f₃) (proj₂ (Live.place L)) (self {FS} h) (∧-r {CE.once P h} f₃)
      -- the SigOp's operands in the buffer (its `bufI`, within the code's)
      la = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (length as) 1)
             (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m⊔n (length as + 1) (proj₂ (sizeC c′))) (codeB L))
      F  = step-fused I L fq oe E dead Z la
      F′ = proj₂ (proj₂ (proj₂ F))
      G  = proj₂ (proj₂ (proj₂ F′))
      m₁ = CL.vldM P (proj₁ F) j m

  module _ (lc : LitC) where
    -- ★ the literal and the register SigOp it is folded into: two VCode steps (K = 1)
    regSeg : ∀ {d n s as r c₀ ars c′ frm bl e m st fs} (L : Live (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
           → CFu.litOk (Live.P L) d n as ≡ true
           → CRS.E.regSigL (Live.P L) s (CE.litsM (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) as) ≡ true
           → CE.opRegs (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) (CE.spillFor (Live.P L) s (CE.litsM (Live.P L) (CE.atH (Live.P L) d (ro-lit n)) as)) as ≡ just (c₀ , ars)
           → CFz.Folded (Live.P L) (vlit {b = int} d (+ n)) s as r c′ c₀ ars
           → CFz.LitEx (Live.P L) e d n (vop s as (r ∷ []) ⨾ c′)
           → ArmSeg (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs
    regSeg {d} {n} {s} {as} {r} {c₀} {ars} {c′} {frm} {bl} {e} {m} {st} {fs} L cd rg oe E Z =
      seg2 {vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c′) e m st} (proj₁ (proj₂ F)) (proj₁ (proj₂ (proj₂ F)))
        (obsR s LS.ws LS.m₁ (proj₁ F)) (ite0 (LocState.halted (Mem.loc m))) (ite0 (LocState.halted (Mem.loc LS.m₁)))
        (proj₁ G , _ , proj₁ (proj₂ G) , proj₂ (proj₂ (proj₂ G)))
      where
        module LS = LitStep I lc L
        F = LS.step-lit rg oe E (LG.dead (Live.P L) {d} {n} {s} {as} {r ∷ []} {c′} (proj₂ (Live.place L)) cd) Z
              (LG.buf (Live.P L) {d} {n} {s} {as} {r ∷ []} {c′} (proj₂ (Live.place L)))
        G = proj₂ (proj₂ (proj₂ F))

    -- ★★ the segment of a fold, by the view
    fuse : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → HypI (Live.P L) i c e m fs
         → CFu.seqI (Live.P L) i c ≡ false
         → (v : CFu.SegV (Live.P L) i c) → CFu.own (Live.P L) v ≡ false → ArmSeg (vstate frm bl (i ⨾ c) e m st) fs
    fuse L H q (CFu.v-seq E)                                         ()
    fuse L H q (CFu.v-ld fq oe E)                                    _ = fzSeg L fq oe E (H q)
    fuse L H q (CFu.v-im cd rg oe E)                                 _ = regSeg L cd rg oe E (H q)
    fuse L H q (CFu.v-tag CFu.l-none TI tq rg oe E)                  _ = tagRSeg L TI tq rg oe E (proj₂ H)
    fuse L H q (CFu.v-tag (CFu.l-lit cd) TI tq rg oe E)              _ = tagLSeg lc L cd TI tq rg oe E (H q)
    fuse L H q (CFu.v-brk CFu.l-none oq co oe E)                     _ = CmpS.seg L (proj₂ (Live.place L)) (CmpSeg.out L oq co oe E (proj₂ H))
    fuse L H q (CFu.v-brk (CFu.l-lit cd) oq co oe E)                 _ = cmpLSeg lc L cd oq co oe E (H q)
    fuse L H q (CFu.v-mem ok E)                                      _ = LdBr.seg L ok E
    fuse L H q (CFu.v-jmp dd E)                                      _ = TgAt.seg L dd

    -- an instruction whose code is not its own
    unseq : ∀ i {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → HypI (Live.P L) i c e m fs
          → CFu.seqI (Live.P L) i c ≡ false → ArmSeg (vstate frm bl (i ⨾ c) e m st) fs
    unseq i {c} L H q = fuse L H q (CFu.segV (Live.P L) i c) q
