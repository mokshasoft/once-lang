-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.StepImageFacts (was `EmitStepSimI`, T4b) — plan 0.159 R4 (g): the image facts half of
-- EmitStepSim (`Steps.ImageFacts`: a function's layout facts, the jump's
-- block, the residue `HypR` and `stepSimR`), split off for the module time
-- cap (EmitStepSim was 130 s fresh; now 44 s + 36 s, D744). Same parameters as `VCode.Emit.Step.Steps`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; _⊔_; _∸_)
import Data.Bool
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Compile.Check
import Once.LinCore.VCode.Compile.Slot
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.ImageFacts
import Once.LinCore.Machine.LabelCount
import Data.List.Properties
import Once.LinCore.VCode.Emit.Op
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Emit.Jump
import Once.LinCore.VCode.Emit.Straight
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Maybe.Base using (just; nothing)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
import Relation.Nullary
import Relation.Nullary
import Once.CCC.Label
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.CCC.Label using (EntryId; e-fn; _≟ᴱ_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.Nat
import Data.Nat.Properties

import Once.LinCore.VCode.Emit.Step

module Once.LinCore.VCode.Emit.StepImageFacts (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode.Syntax fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vst; vop; vcall; vcallc)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (StepSim; one; Seg; module Seg)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Compile.FrameSize
open import Once.LinCore.VCode.Emit.Assemble fmt using (module Assemble; module AssembleSt; module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt using (module AssembleJmp; module AssembleBrt; module AssembleRet; module AssembleCall)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.Stop fmt using (module Stopped)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt using (module RegAns)

module Steps {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (free : EntryId → Bool) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open Once.LinCore.VCode.Emit.Step.Steps fmt ans bw {FS} ldConst fr VP k ro free image I
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps; [])
  open FlatEventTrace {FS} using (chain-ctrls)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; Susp; module Susp)
  open Calls {FS} ldConst fr VP k ro image using (FunP; module FunP; module Top; chain-inv)
  open Stopped {FS} ldConst using (Stop; module Stop)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro image
  open AssembleSt {FS} ldConst fr VP k ro image using (step-vst)
  open AssembleOp {FS} ldConst fr VP k ro image using (step-vop; step-vopR; step-fused; regX; module CVS; module CFz; module CL; module CRX)
  open AssembleJmp {FS} ldConst fr VP k ro image using (step-jmp; module CJm)
  open AssembleBrt {FS} ldConst fr VP k ro image using (step-brt; step-leave; module CB)
  open AssembleRet {FS} ldConst fr VP k ro image using (step-ret)
  open AssembleCall {FS} ldConst fr VP k ro image using (step-vcall; step-vcallc; Cross; module CC)
  open Once.LinCore.VCode.Emit.Placed.Sizes fmt ldConst k ro using (buf-suffix; buf-head; entry-buf; block-buf; buf-pos; code-buf; ins-buf)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; bufI)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; colOf; usesF; module InFun; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (frOf)
  open Once.LinCore.VCode.Compile.Check fmt using (allocV)

  module ImageFacts (kg : k Data.Nat.≤ FrameSemantics.fs-gp FS) (lc : LitC) (mainF : VFun ℕ)
                    (img : image ≡ Once.LinCore.VCode.Compile.Emit.Emit.Prog.progC fmt ldConst k ro free mainF VP)
                    (nu : Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} (mainF ∷ VP))
                    (frq : ∀ f → fr f ≡ Once.LinCore.VCode.Compile.Emit.Emit.Prog.frOf fmt ldConst k ro free f)
                    (pv : All (λ f → Once.LinCore.VCode.Check.Soundness.Valid.validF fmt ldConst k ro f ≡ true
                                     × Once.LinCore.VCode.Check.Soundness.callsF fmt VP f ≡ true
                                     × Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) f ≡ true
                                     × Once.LinCore.VCode.Check.Soundness.allSF fmt (FzD f) f ≡ true) VP) where
    open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
    open Once.LinCore.VCode.Check.Soundness.Valid fmt ldConst k ro using (validF; module OfValid)

    -- where the image holds a function: main's body first, the called ones after (main named apart)
    Home : VFun ℕ → Set
    Home f = f ≡ mainF ⊎ ((VFun.name mainF ≡ VFun.name f → ⊥) × findFn VP (VFun.name f) ≡ just f)

    private
      lit-nl : ∀ {b} (v : Lit b) → FlatMachine.label-of? {FS} (ldConst v) ≡ nothing
      lit-nl v = cong (FlatMachine.label-of? {FS}) (proj₂ (proj₂ (proj₂ (lcEx lc v))))

      module FL = Once.LinCore.VCode.Emit.ImageFacts.FunLabels fmt {FS} ldConst k ro free lit-nl fr

      ps-at : ∀ o B′ fb′ col′ us′ bs l {b} → Once.LinCore.VCode.Compile.Alloc.blockAt fmt bs l ≡ just b
            → Once.LinCore.VCode.Compile.Emit.Emit.InFun.paramsAt fmt ldConst k ro o B′ fb′ col′ us′ bs l ≡ VBlock.params b
      ps-at o B′ fb′ col′ us′ (b ∷ bs) zero    refl = refl
      ps-at o B′ fb′ col′ us′ (b ∷ bs) (suc l) e    = ps-at o B′ fb′ col′ us′ bs l e

      not-t : ∀ {b} → Data.Bool.not b ≡ true → b ≡ false
      not-t {false} _ = refl

      uniq-of : ∀ o B′ fb′ col′ us′ ps → Once.LinCore.VCode.Check.Soundness.uniqB fmt ps ≡ true
              → Once.LinCore.VCode.Emit.Jump.JumpStep.Uniq fmt {FS} ldConst k ro B′ o fb′ col′ us′ ps
      uniq-of o B′ fb′ col′ us′ []       _ = tt
      uniq-of o B′ fb′ col′ us′ (p ∷ ps) q =
        not-t (Once.LinCore.VCode.Check.Soundness.∧-l fmt {Data.Bool.not (Once.LinCore.VCode.Compile.Alloc.memN fmt p ps)} q)
        , uniq-of o B′ fb′ col′ us′ ps (Once.LinCore.VCode.Check.Soundness.∧-r fmt {Data.Bool.not (Once.LinCore.VCode.Compile.Alloc.memN fmt p ps)} q)

      -- the label's facts, over an image
      LabAtIn : AbstractTrace → VFun ℕ → ℕ → VBlock ℕ → Set
      LabAtIn image f l b = Σ ℕ λ pcB → Σ ℕ λ labB → FlatMachine.find-label {FS} image (Once.LinCore.VCode.Compile.Emit.labOf fmt (VFun.name f) l) ≡ just pcB
                    × FL.LabTail image f (VFun.name f) l b pcB labB

      -- a function's labels: each once in the image
      cntOf : ∀ (f : VFun ℕ) j → Once.LinCore.Machine.LabelCount.cnt {FS} (Once.LinCore.VCode.Compile.Emit.labOf fmt (VFun.name f) j) image Data.Nat.≤ 1
      cntOf f j = subst (λ im → Once.LinCore.Machine.LabelCount.cnt {FS} (Once.LinCore.VCode.Compile.Emit.labOf fmt (VFun.name f) j) im Data.Nat.≤ 1) (sym img)
                        (Once.LinCore.VCode.Emit.ImageFacts.ImageCnt.imageCnt fmt {FS} ldConst k ro free lit-nl fr mainF VP (VFun.name f) j nu)

      just-inj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
      just-inj refl = refl

      labAt : ∀ f → Home f → ∀ l {b} → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks f) l ≡ just b → LabAtIn image f l b
      labAt f (inj₁ refl) l {b} eb = subst (λ im → LabAtIn im f l b) (sym img) r
        where
          r : LabAtIn (Once.LinCore.VCode.Compile.Emit.Emit.Prog.progC fmt ldConst k ro free mainF VP) mainF l b
          r = FL.labelAt-main mainF VP l eb
      labAt f (inj₂ (ne , fe)) l {b} eb = subst (λ im → LabAtIn im f l b) (sym img) r
        where
          r : LabAtIn (Once.LinCore.VCode.Compile.Emit.Emit.Prog.progC fmt ldConst k ro free mainF VP) f l b
          r = FL.labelAt mainF VP (VFun.name f) {f} l {b} ne fe eb

    -- ★ the jump's block, from the program
    blockAtOf : ∀ f → validF f ≡ true → Home f → ∀ l {b} → blockAt (VFun.blocks f) l ≡ just b
              → Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro (bufOf f) (VFun.name f) (frOf f) (colOf f) (usesF f)
                  (Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt f)) (Once.LinCore.VCode.Compile.Alloc.paramsOf fmt (VFun.blocks f))
                  (InFun.paramsAt (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f)) (length (VFun.blocks f)) image l b
    blockAtOf f ok h l {b} e =
      let eb = trans (sym (Once.LinCore.VCode.Check.Soundness.blockAt-eq fmt {FS} Data.Nat._≟_ ldConst fr (VFun.blocks f) l)) e
          la = labAt f h l eb
          module V = OfValid f ok
      in record
        { ps-eq  = ps-at (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f) l eb
        ; pm-eq  = V.S.pm-eq eb
        ; sub    = V.S.subB eb
        ; apartB = V.S.apartB eb
        ; head   = V.S.headB eb
        ; uniq   = uniq-of (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VBlock.params b) (V.uniqAt eb)
        ; defdB  = V.S.defdB eb
        ; labB   = proj₁ (proj₂ la)
        ; pcB    = proj₁ la
        ; found  = proj₁ (proj₂ (proj₂ la))
        ; atB    = proj₁ (proj₂ (proj₂ (proj₂ la)))
        ; ltB    = Once.LinCore.VCode.Emit.ImageFacts.blockAt-< fmt {FS} (VFun.blocks f) l eb
        ; onlyB  = λ p fq → just-inj (trans (sym (Once.LinCore.Machine.LabelCount.cnt-find {FS} _ image 0 p (cntOf f l) fq)) (proj₁ (proj₂ (proj₂ la))))
        ; fallB  = proj₂ (proj₂ (proj₂ (proj₂ la))) }

    -- (plan 0.111 S2.4b) the rounded frame holds the buffer and the name slots
    need-≤ : ∀ f → suc (bufOf f) Data.Nat.+ ((proj₂ (allocV k (RegOps.sig-clob ro) f) ⊔ (1 ∸ k)) ∸ k) Data.Nat.≤ frOf f
    need-≤ f = Once.LinCore.VCode.Compile.FrameSize.round-≥ (Once.LinCore.VCode.Compile.Emit.Emit.Prog.alignOf fmt ldConst k ro free f) (VFun.retw f) _

    -- plan 0.166 (D788): a colour the checker keeps at or above `cs ⊓ k` (`cross-sig`), when a register, is at or
    -- above the block the machine's buffer SigOp clears (`fs-sclob ≤ cs`, the arch's `Inst.sclob`)
    sclob-at : ∀ c → ((RegOps.sig-clob ro Data.Nat.⊓ k) Data.Nat.≤ᵇ c) ≡ true → (c Data.Nat.<ᵇ k) ≡ true
             → (FrameSemantics.fs-sclob FS Data.Nat.≤ᵇ c) ≡ true
    sclob-at c le lt =
      t-true (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I)
                                         (cs≤ (Data.Nat.Properties.≤-total (RegOps.sig-clob ro) k))))
      where
        m≤c : RegOps.sig-clob ro Data.Nat.⊓ k ≤ c
        m≤c = Data.Nat.Properties.≤ᵇ⇒≤ (RegOps.sig-clob ro Data.Nat.⊓ k) c (subst Data.Bool.T (sym le) tt)
        cs≤ : (RegOps.sig-clob ro ≤ k) ⊎ (k ≤ RegOps.sig-clob ro) → RegOps.sig-clob ro ≤ c
        cs≤ (inj₁ a) = subst (_≤ c) (Data.Nat.Properties.m≤n⇒m⊓n≡m a) m≤c
        cs≤ (inj₂ b) = Data.Empty.⊥-elim (Data.Nat.Properties.<⇒≱ (ltb lt) (subst (_≤ c) (Data.Nat.Properties.m≥n⇒m⊓n≡n b) m≤c))

    -- ★ the running function's parameters, from its layout (the target's registers no more than its own), its blocks
    -- placed and checked (D598)
    funP : ∀ f → validF f ≡ true → Home f → Once.LinCore.VCode.Check.Soundness.callsF fmt VP f ≡ true
         → Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) f ≡ true
         → Once.LinCore.VCode.Check.Soundness.allSF fmt (FzD f) f ≡ true → FunP
    funP f ok h cf vf zf = record
      { B = bufOf f ; fb = frOf f ; FR = frOf f ; owner = VFun.name f ; col = colOf f ; us = usesF f ; nb = length (VFun.blocks f)
      ; LI = Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt f) ; Pm = Once.LinCore.VCode.Compile.Alloc.paramsOf fmt (VFun.blocks f)
      ; ps = InFun.paramsAt (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f)
      ; gpfit = λ n q → btl (Data.Nat.Properties.<-≤-trans (ltb q) kg)
      ; slfit = λ n q → btl (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Compile.Slot.slot-fit k (bufOf f) q (clamp-< k (proj₁ (allocV k (RegOps.sig-clob ro) f) n) (proj₂ (allocV k (RegOps.sig-clob ro) f)) q)) (need-≤ f))
      ; bufit = λ j lt → btl (Data.Nat.Properties.≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (suc (bufOf f)) ((proj₂ (allocV k (RegOps.sig-clob ro) f) ⊔ (1 ∸ k)) ∸ k)) (need-≤ f)))
      ; kgp = kg
      ; fbfr = refl ; fn = f ; fnbuf = Data.Nat.Properties.≤-refl
      ; blk = blockAtOf f ok h ; tgts = OfValid.targetsOK f ok
      ; labU = cntOf f
      ; crossC = OfValid.S.cross-call f ok ; crossCc = OfValid.S.cross-callc f ok
      ; crossS = λ p n q → sclob-at (colOf f n) (OfValid.S.cross-sig f ok p n q)
      ; callT = λ p → let r = Once.LinCore.VCode.Check.Soundness.call-at fmt VP f p cf
                      in proj₁ r , trans (Once.LinCore.VCode.Check.Soundness.lookupF-eq fmt {FS} Data.Nat._≟_ ldConst fr VP _) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)
      ; vopT = vf ; fzT = zf ; usE = refl ; liE = refl ; pmE = refl }

    ----------------------------------------------------------------------
    -- ★★ (D605) THE CALLEE of a direct call, from the program: found by `findFn`, its code where the call's scan lands
    ----------------------------------------------------------------------

    private
      -- what holds of every function holds of the one found
      found-all : ∀ {Q : VFun ℕ → Set} fs q {F} → All Q fs → findFn fs q ≡ just F → Q F
      found-all {Q} (f ∷ fs) q {F} (a ∷ as) e = go (Relation.Nullary.does (VFun.name f ≟ᴱ q)) refl e
        where
          go : ∀ b → Relation.Nullary.does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F → Q F
          go true  d refl = a
          go false d e′   = found-all fs q as e′

      found-name : ∀ fs q {F} → findFn fs q ≡ just F → VFun.name F ≡ q
      found-name (f ∷ fs) q {F} e = go (Relation.Nullary.does (VFun.name f ≟ᴱ q)) refl e
        where
          go : ∀ b → Relation.Nullary.does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F → VFun.name F ≡ q
          go true  d refl = Once.CCC.Label.≡ᵇᴱ-true (VFun.name f) q d
          go false d e′   = found-name fs q e′

      lit-ne : ∀ {b} (v : Lit b) → FlatMachine.entry-of? {FS} (ldConst v) ≡ nothing
      lit-ne v = cong (FlatMachine.entry-of? {FS}) (proj₂ (proj₂ (proj₂ (lcEx lc v))))

    -- a function `findFn` finds: at home
    homeOf : ∀ q {F} → findFn VP q ≡ just F → Home F
    homeOf q {F} e =
      inj₂ ( (λ eq → found-all {λ g → VFun.name mainF ≡ VFun.name g → ⊥} VP q (proj₁ nu) e eq)
           , trans (cong (findFn VP) (found-name VP q e)) e )

    funOf : ∀ q {F} → findFn VP q ≡ just F → FunP
    funOf q {F} e = let v = found-all VP q pv e in funP F (proj₁ v) (homeOf q e) (proj₁ (proj₂ v)) (proj₁ (proj₂ (proj₂ v))) (proj₂ (proj₂ (proj₂ v)))


    private
      -- (D627) block 0's label first in the blocks
      lab0 : ∀ F ps bs m → 0 < length bs
           → FlatMachine.fetch {FS} (InFun.blocksC (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) ps 0 m bs) 0
             ≡ just (instr-ctrl (c-label (Once.LinCore.VCode.Compile.Emit.labOf fmt (VFun.name F) 0)))
      lab0 F ps (b ∷ bs) m _ = refl

    -- ★ (D744) a call's callee by its entry (a function's or a thunk's): its record, from the program (found, valid,
    -- at home; its code where the scan lands)
    calleeOfE : ∀ (Pc : FunP) (q : EntryId) {as : List ℕ} {ws rs F} → findFn VP q ≡ just F → length as ≡ length (VFun.params F) → length as ≡ length ws
              → Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true
              → CC.Callee Pc q ws rs
    calleeOfE Pc q {as} {ws} {rs} {F} e ar lw rt =
      let v   = found-all VP q pv e
          ok  = proj₁ v
          P   = funOf q e
          EA  = Once.LinCore.VCode.Emit.ImageFacts.Entries.entryAt fmt {FS} ldConst k ro free lit-ne fr mainF VP q e
          j   = proj₁ EA
          IF  = if Once.LinCore.VCode.Compile.Emit.Emit.inRegsN fmt ldConst k ro (length (VFun.params F))
                then InFun.regsToNames (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) (VFun.params F)
                else InFun.paramsIn (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) 0 (VFun.params F)
          ps  = InFun.paramsAt (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) (VFun.blocks F)
          E   = proj₁ (InFun.codeC (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) ps 0 (length (VFun.blocks F)) (VFun.entry F))
          Bk  = InFun.blocksC (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) ps 0
                  (proj₂ (InFun.codeC (VFun.name F) (bufOf F) (frOf F) (colOf F) (usesF F) ps 0 (length (VFun.blocks F)) (VFun.entry F))) (VFun.blocks F)
          ce  = instr-ctrl (c-entry (VFun.name F) (frOf F))
          S   = saveIf (inRegsN (retsF F)) (bufOf F)
          X   = (S ++ IF) ++ E
          eqX : X ++ Bk ≡ S ++ (IF ++ (E ++ Bk))
          eqX = trans (Data.List.Properties.++-assoc (S ++ IF) E Bk) (Data.List.Properties.++-assoc S IF (E ++ Bk))
          atA : Once.LinCore.VCode.Emit.Straight.At {FS} image j ((ce ∷ X) ++ Bk)
          atA = subst (λ z → Once.LinCore.VCode.Emit.Straight.At {FS} image j (ce ∷ z)) (sym eqX)
                      (subst (λ im → Once.LinCore.VCode.Emit.Straight.At {FS} im j (Once.LinCore.VCode.Compile.Emit.Emit.Prog.funC fmt ldConst k ro free F)) (sym img) (proj₂ (proj₂ EA)))
          atP : Once.LinCore.VCode.Emit.Straight.At {FS} image j (ce ∷ X)
          atP = Once.LinCore.VCode.Emit.Straight.At-++ˡ {FS} image j (ce ∷ X) Bk atA
          -- (D627) block 0's label after the entry's code
          fallE : 0 < length (VFun.blocks F)
                → FlatMachine.fetch {FS} image (suc j + length X)
                  ≡ just (instr-ctrl (c-label (Once.LinCore.VCode.Compile.Emit.labOf fmt (VFun.name F) 0)))
          fallE lt = subst (λ q → FlatMachine.fetch {FS} image q ≡ just (instr-ctrl (c-label (Once.LinCore.VCode.Compile.Emit.labOf fmt (VFun.name F) 0))))
                           (trans (Data.Nat.Properties.+-identityʳ _) (Data.Nat.Properties.+-suc j _))
                           (Once.LinCore.VCode.Emit.Straight.At-++ʳ {FS} image j (ce ∷ X) Bk atA 0 _ (lab0 F ps (VFun.blocks F) _ lt))
      in record
        { F = F ; P = P ; j = j ; o = VFun.name F ; labE = length (VFun.blocks F)
        ; found = e
        ; entry = subst (λ im → FlatMachine.find-entry {FS} im q ≡ just j) (sym img) (proj₁ (proj₂ EA))
        ; frF = frq F ; fnF = refl ; code = atP ; fallE = fallE
        ; arity = trans (sym ar) lw
        ; pdist = OfValid.S.pdist F ok ; apE = OfValid.S.apE F ok ; dfE = OfValid.S.dfE F ok ; rets = rt }

    -- ★ a direct call's callee
    calleeOf : ∀ (Pc : FunP) g {as : List ℕ} {ws rs F} → findFn VP (e-fn g) ≡ just F → length as ≡ length (VFun.params F) → length as ≡ length ws
             → Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true
             → CC.Callee Pc (e-fn g) ws rs
    calleeOf Pc g {as} = calleeOfE Pc (e-fn g) {as}

    -- ★ Hyp's direct call, discharged: the target from the caller's check (FunP.callT), its callee from the program
    hypCall : ∀ {g as rs c frm bl e m st fs} (L : Live (vstate frm bl (vcall g as rs ⨾ c) e m st) fs)
            → HypI (Live.P L) (vcall g as rs) c e m fs
    hypCall {g} {as} {rs} {e = e} L {ws} q =
      let t = FunP.callT (Live.P L) (proj₂ (Live.place L))
      in calleeOf (Live.P L) g {as} (proj₁ (proj₂ t)) (proj₁ (proj₂ (proj₂ t)))
           (Once.LinCore.VCode.Emit.Op.OpStep.gets-len fmt {FS} ldConst k ro 0 (e-fn g) 0 (λ _ → 0) [] e as q) (proj₂ (proj₂ (proj₂ t)))

    ----------------------------------------------------------------------
    -- ★★ (D607) WHAT IS LEFT TO ASSUME, from the program: a sigop's argument/answer facts, a closure call's
    -- (the heap's closure, its callee); every other case of `Hyp` proved
    ----------------------------------------------------------------------

    HypRI : FunP → VIns ℕ → VCode ℕ → Env → Mem → FlatState → Set
    HypRI P (vcall g as rs) c e m fs = ⊤
    {-# CATCHALL #-}
    HypRI P i               c e m fs = HypI P i c e m fs

    HypR : ∀ {σ fs} → Live σ fs → Set
    HypR {vstate frm bl (i ⨾ c) e m st} {fs} L = HypRI (Live.P L) i c e m fs
    HypR {vstate frm bl (jmp l as) e m st} L          = ⊤
    HypR {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L = ⊤
    HypR {vstate frm bl (ret xs) e m st} L            = ⊤
    HypR {vstate frm bl leave e m st} L               = ⊤

    hypOf : ∀ {σ fs} (L : Live σ fs) → HypR L → Hyp L
    hypOf {vstate frm bl (vcall g as rs ⨾ c) e m st} L _ = hypCall L
    hypOf {vstate frm bl (vmov d s ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vld d p j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vaddr d p j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (valloc d j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vfree p j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vlit d v ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vtag d t ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vcode d ℓ ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vnz d s ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vst p j s ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vop s as rs ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vcallc x w as rs ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (vfreec f l j ⨾ c) e m st} L h = h
    hypOf {vstate frm bl (jmp l as) e m st} L h          = tt
    hypOf {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L h = tt
    hypOf {vstate frm bl (ret xs) e m []} L h            = tt
    hypOf {vstate frm bl (ret xs) e m (sp ∷ st)} L h     = tt
    hypOf {vstate frm bl leave e m st} L h               = tt

    -- ★★ the step simulation over the program, only the residue assumed
    stepSimP : ∀ {v₀ fs₀ fs₁} → (∀ {σ fs} (L : Live σ fs) → HypR L)
             → ending (FlatState.floc fs₀) ≡ (false , false) → LocState.ev-log (FlatState.floc fs₀) ≡ []
             → FlatSteps image 1 fs₀ fs₁ → Rel v₀ fs₁
             → StepSim {FS} ldConst fr VP v₀ image fs₀
    stepSimP ob = stepSim lc (λ L → hypOf L (ob L))

    ----------------------------------------------------------------------
    -- ★★ (D609) REACHABLE STATES: the relation paired with "σ is reached from the start", so the residue's dynamic
    -- facts (a sigop's answer, a closure's heap word and callee) are asked only of states the program reaches —
    -- R2b's typing gives them there (D607's flaw fixed)
    ----------------------------------------------------------------------


    Reach : VState → VState → Set
    Reach v₀ σ = Σ ℕ λ N → stepsS VP N v₀ ≡ σ

    private
      steps-suc : ∀ N v → stepsS VP (suc N) v ≡ stepS VP (stepsS VP N v)
      steps-suc zero    v = refl
      steps-suc (suc N) v = steps-suc N (stepS VP v)

    reach-step : ∀ {v₀ σ} → Reach v₀ σ → Reach v₀ (stepS VP σ)
    reach-step (N , e) = suc N , trans (steps-suc N _) (cong (stepS VP) e)

    reach-steps : ∀ {v₀ σ} n → Reach v₀ σ → Reach v₀ (stepsS VP n σ)
    reach-steps zero    r = r
    reach-steps (suc n) r = reach-steps n (reach-step r)

    RelR : VState → VState → FlatState → Set
    RelR v₀ σ fs = Rel σ fs × Reach v₀ σ

    -- ★★ the step simulation over the program: the residue asked only of reached states
    stepSimR : ∀ {v₀ fs₀ fs₁} → (∀ {σ fs} (L : Live σ fs) → Reach v₀ σ → HypR L)
             → ending (FlatState.floc fs₀) ≡ (false , false) → LocState.ev-log (FlatState.floc fs₀) ≡ []
             → FlatSteps image 1 fs₀ fs₁ → Rel v₀ fs₁
             → StepSim {FS} ldConst fr VP v₀ image fs₀
    stepSimR {v₀} {fs₁ = fs₁} ob se sl fst ini = record
      { R = RelR v₀ ; start-ending = se ; start-log = sl ; fs₁ = fs₁ ; first = fst ; init = ini , (0 , refl)
      ; obs = λ r → obsRel (proj₁ r) ; step = st }
      where
        -- a segment from a reached state: its end reached
        reached : ∀ {σ fs} → Reach v₀ σ → ArmSeg σ fs → Seg {FS} ldConst fr VP image (RelR v₀) σ fs
        reached {σ} r g = record
          { K = Seg.K g ; M = Seg.M g ; fs′ = Seg.fs′ g ; ch = Seg.ch g
          ; rel = Seg.rel g , reach-steps (suc (Seg.K g)) r ; ctl = Seg.ctl g ; qt = Seg.qt g }
        st : ∀ {σ fs} → RelR v₀ σ fs → Seg {FS} ldConst fr VP image (RelR v₀) σ fs
        st (inj₁ L , r) = reached r (stepLive lc L (hypOf L (ob L r)))
        st (inj₂ S , r) = reached r (one {FS} ldConst fr (stepStop S))
