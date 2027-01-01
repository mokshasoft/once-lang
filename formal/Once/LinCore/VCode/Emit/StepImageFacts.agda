-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.StepImageFacts (was `EmitStepSimI`, T4b) — plan 0.159 R4 (g): the image facts half of
-- EmitStepSim (`Steps.ImageFacts`: a function's layout facts, the jump's
-- block, what is left to assume `HypR`, `hypOf`), split off for the module time
-- cap (EmitStepSim was 130 s fresh; now 44 s + 36 s, D744). Same parameters as `VCode.Emit.Step.Steps`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; _⊔_; _∸_)
import Data.Bool
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Compile.EntryCode
import Once.LinCore.VCode.Compile.Check
import Once.LinCore.VCode.Compile.Slot
import Once.LinCore.VCode.Emit.Placed
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.ImageFacts
import Once.LinCore.VCode.Emit.ImageBounds
import Once.LinCore.VCode.Emit.NoPush
import Once.LinCore.VCode.Check.FrameRegister
import Once.LinCore.VCode.Emit.RegsKept
import Once.LinCore.VCode.Emit.Absorbed
import Once.LinCore.VCode.Check.QuietOps
import Once.LinCore.VCode.Compile.Bounds
import Once.LinCore.VCode.Compile.High
import Data.Bool.ListAction
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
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
import Once.CCC.Label
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; Lit; int)
open import Data.Integer using (+_)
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
import Once.LinCore.VCode.Emit.Segment

module Once.LinCore.VCode.Emit.StepImageFacts (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos; PlacedIn; prevP)

open import Once.LinCore.VCode.Syntax fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vlit; vld; vop; vcall; vcallc; vcallt)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls; ctrlC; Obs; locOf)
open import Once.LinCore.VCode.Emit.Lit fmt using (module Rel)
open import Once.LinCore.VCode.Emit.StepSimulation fmt ans bw using (StepSim; one; Seg; module Seg)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Compile.FrameSize
open import Once.LinCore.VCode.Emit.Assemble fmt using (module Assemble)
open import Once.LinCore.VCode.Emit.AssembleWords fmt using (module AssembleSt; module AssembleOp)
open import Once.LinCore.VCode.Emit.AssembleCtrl fmt using (module AssembleJmp; module AssembleBrt; module AssembleRet; module AssembleCall)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt using (module Calls)
open import Once.LinCore.VCode.Emit.Stop fmt using (module Stopped)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt using (module RegAns)

module Steps {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) (image : AbstractTrace)
             -- (D656) the instantiation: what the emission inlines and where it reads, the arch computes and reads
             (I : Once.LinCore.VCode.Emit.RegisterResidue.Inst fmt {FS} ro) where
  open Once.LinCore.VCode.Emit.Step.Steps fmt ans bw {FS} ldConst fr VP k ro H free image I using (btl; clamp-<; ltb; t-true)
  open Once.LinCore.VCode.Emit.Segment.Segments fmt ans bw {FS} ldConst fr VP k ro H image I using (HypI; Hyp; HypV; hypV; hv-op; hv-call; hv-callt; hv-callc; hv-ld; hv-lit; hv-bare; hv-no; Bare; module Bare)
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps; [])
  open FlatEventTrace {FS} using (chain-ctrls)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; Susp; module Susp)
  open Calls {FS} ldConst fr VP k ro H image using (FunP; module FunP; module Top; chain-inv)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k ro H image using (LitC; Live; module Live; Rel; lcEx; module CJ)
  open AssembleCall {FS} ldConst fr VP k ro H image using (step-vcall; step-vcallc; Cross; module CC)
  open Once.LinCore.VCode.Emit.Placed.Sizes fmt ldConst k ro using (buf-suffix; buf-head; entry-buf; block-buf; buf-pos; code-buf; ins-buf)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; bufI)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; usesF; module InFun; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; allocOf; writesAt)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (frOf)
  open Once.LinCore.VCode.Compile.Bounds.Held H k using (boundE)
  open Once.LinCore.VCode.Emit.RegsKept {FS} using (module Bounded)

  module ImageFacts (kg : k Data.Nat.≤ FrameSemantics.fs-gp FS) (lc : LitC) (mainF : VFun ℕ)
                    (img : image ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC fmt ldConst k ro H free mainF VP)
                    (nu : Once.LinCore.VCode.Emit.ImageFacts.NamesU fmt {FS} (mainF ∷ VP))
                    (frq : ∀ f → fr f ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf fmt ldConst k ro H free f)
                    (pv : All (λ f → Once.LinCore.VCode.Check.Soundness.Valid.validF fmt ldConst k ro H f ≡ true
                                     × Once.LinCore.VCode.Check.Soundness.callsF fmt VP f ≡ true
                                     × Once.LinCore.VCode.Emit.Vop.PushCover.CovF fmt {FS} ldConst k ro H free f) VP)
                    -- plan 0.159 C12.4: the bounds hold of it (`Compile.High.progH`)
                    (hp : Once.LinCore.VCode.Compile.High.Search.heldP fmt ldConst k ro H mainF VP image ≡ true) where
    open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
    open Once.LinCore.VCode.Check.Soundness.Valid fmt ldConst k ro H using (validF; module OfValid)
    module IBh = Once.LinCore.VCode.Emit.ImageBounds.ImageHeld fmt {FS} ldConst (lcEx lc) k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I)

    -- where the image holds a function: main's body first, the called ones after (main named apart)
    Home : VFun ℕ → Set
    Home f = f ≡ mainF ⊎ ((VFun.name mainF ≡ VFun.name f → ⊥) × findFn VP (VFun.name f) ≡ just f)

    private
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

      -- what holds of every function holds of the one found
      found-all : ∀ {Q : VFun ℕ → Set} fs q {F} → All Q fs → findFn fs q ≡ just F → Q F
      found-all {Q} (f ∷ fs) q {F} (a ∷ as) e = go (Relation.Nullary.does (VFun.name f ≟ᴱ q)) refl e
        where
          go : ∀ b → Relation.Nullary.does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F → Q F
          go true  d refl = a
          go false d e′   = found-all fs q as e′

      -- a function's labels: each once in the image
      cntOf : ∀ (f : VFun ℕ) j → Once.LinCore.Machine.LabelCount.cnt {FS} (Once.LinCore.VCode.Compile.Emit.labOf fmt (VFun.name f) j) image Data.Nat.≤ 1
      cntOf f j = Once.LinCore.VCode.Emit.ImageFacts.ImageCnt.cnt-in fmt {FS} ldConst (lcEx lc) k ro H free fr image mainF VP (VFun.name f) j img nu

      just-inj : ∀ {a b : ℕ} → just a ≡ just b → a ≡ b
      just-inj refl = refl

      labAt : ∀ f → Home f → ∀ l {b} → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks f) l ≡ just b
            → Once.LinCore.VCode.Emit.ImageFacts.FunLabels.LabelIn fmt {FS} ldConst (lcEx lc) k ro H free fr image f l b
      labAt f h l {b} eb = Once.LinCore.VCode.Emit.ImageFacts.FunLabels.label-home fmt {FS} ldConst (lcEx lc) k ro H free fr image mainF VP f l b img h eb

    private
      -- ★ a function's code within its bound, and the words passed to it
      body-in : ∀ f → Home f → Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.BodyIn fmt {FS} ldConst (lcEx lc) k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) f
      body-in f h = Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.body-home fmt {FS} ldConst (lcEx lc) k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) mainF VP image img hp f h

      rest-in : ∀ q F → findFn VP q ≡ just F → Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.RestIn fmt {FS} ldConst (lcEx lc) k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) F
      rest-in q F e = Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.rest-found fmt {FS} ldConst (lcEx lc) k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) mainF VP image img hp q F e

      params-in : ∀ q {F} → findFn VP q ≡ just F → (Once.LinCore.VCode.Compile.Alloc.argBase fmt Data.Nat.+ length (VFun.params F)) Data.Nat.⊓ k ≤ boundE (VFun.name F)
      params-in q {F} e =
        Data.Nat.Properties.≤ᵇ⇒≤ ((Once.LinCore.VCode.Compile.Alloc.argBase fmt Data.Nat.+ length (VFun.params F)) Data.Nat.⊓ k) (boundE (VFun.name F))
          (found-all {λ f → Data.Bool.T (Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.fits fmt {FS} ldConst (lcEx lc) k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) f)} VP q {F} (Data.List.Relation.Unary.All.Properties.all⁺ (Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.fits fmt {FS} ldConst (lcEx lc) k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I)) VP
            (subst Data.Bool.T (sym (Once.LinCore.VCode.Emit.ImageBounds.ImageHeld.params-of fmt {FS} ldConst (lcEx lc) k ro H free fr (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I) mainF VP image hp)) tt)) e)

    -- ★ the jump's block, from the program
    blockAtOf : ∀ f → validF f ≡ true → Home f → ∀ l {b} → blockAt (VFun.blocks f) l ≡ just b
              → Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro (bufOf f) (VFun.name f) (frOf f) (colOf f) (usesF f)
                  (Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt f)) (Once.LinCore.VCode.Compile.Alloc.paramsOf fmt (VFun.blocks f))
                  (InFun.paramsAt (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f)) (length (VFun.blocks f)) image
                  (Bounded.Fl H k (boundE (VFun.name f)) (frOf f)) l b
    blockAtOf f ok h l {b} e =
      let eb = trans (sym (Once.LinCore.VCode.Check.Soundness.blockAt-eq fmt {FS} Data.Nat._≟_ ldConst fr (VFun.blocks f) l)) e
          module La = Once.LinCore.VCode.Emit.ImageFacts.Landed
            (Once.LinCore.VCode.Emit.ImageFacts.FunLabels.landedOf fmt {FS} ldConst (lcEx lc) k ro H free fr image f l b (labAt f h l eb))
          module V = OfValid f ok
      in record
        { ps-eq  = ps-at (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f) l eb
        ; pm-eq  = V.S.pm-eq eb
        ; sub    = V.S.subB eb
        ; apartB = V.S.apartB eb
        ; head   = V.S.headB eb
        ; uniq   = uniq-of (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VBlock.params b) (V.uniqAt eb)
        ; defdB  = V.S.defdB eb
        ; labB   = La.labB
        ; pcB    = La.pcB
        ; found  = La.found
        ; atB    = proj₁ La.tail
        ; belB   = Data.List.Relation.Unary.All.Properties.anti-mono (proj₂ (proj₂ La.tail))
                     (Bounded.fl-zip H k _ (IBh.bodyIn f (body-in f h)) (IBh.body-bare f))
        ; ltB    = Once.LinCore.VCode.Emit.ImageFacts.blockAt-< fmt {FS} (VFun.blocks f) l eb
        ; onlyB  = λ p fq → just-inj (trans (sym (Once.LinCore.Machine.LabelCount.cnt-find {FS} _ image 0 p (cntOf f l) fq)) La.found)
        ; fallB  = proj₁ (proj₂ La.tail) }

    -- (plan 0.111 S2.4b) the rounded frame holds the buffer and the name slots — of a function that is not bare (D812: a
    -- bare one has a frame of 0, reaches no slot, its colours registers: `ImageBounds.bare-of`)
    need-≤ : ∀ f → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f ≡ false
           → suc (bufOf f) Data.Nat.+ ((proj₂ (allocOf f) ⊔ (1 ∸ k)) ∸ k) Data.Nat.≤ frOf f
    need-≤ f nb =
      subst (λ b → need Data.Nat.≤ (if b then 0 else full)) (sym nb)
            (Once.LinCore.VCode.Compile.FrameSize.round-≥ (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.alignOf fmt ldConst k ro H free f) (VFun.retw f) need)
      where
        need full : ℕ
        need = suc (bufOf f) Data.Nat.+ ((proj₂ (allocOf f) ⊔ (1 ∸ k)) ∸ k)
        full = Once.LinCore.VCode.Compile.FrameSize.round (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.alignOf fmt ldConst k ro H free f) (VFun.retw f) need

    private
      t≢f : true ≡ false → ⊥
      t≢f ()

    -- (plan 0.159 arm 2) a bare function has no frame
    bare-fr : ∀ f → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f ≡ true → frOf f ≡ 0
    bare-fr f d = cong (λ b → if b then 0 else Once.LinCore.VCode.Compile.FrameSize.round (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.alignOf fmt ldConst k ro H free f) (VFun.retw f) (suc (bufOf f) Data.Nat.+ ((proj₂ (allocOf f) ⊔ (1 ∸ k)) ∸ k))) d

    -- (D812) an instruction that reaches the frame, of a function's code (frameless at a frame of 0): not bare
    framed-nb : ∀ f {i} → (frOf f ≡ 0 → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true) → Once.LinCore.VCode.Compile.Bounds.frameless i ≡ false
              → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f ≡ false
    framed-nb f {i} z fl = go (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f) refl
      where
        go : ∀ b → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f ≡ b → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f ≡ false
        go false d = d
        go true  d = Data.Empty.⊥-elim (t≢f (trans (sym (z (cong (λ b → if b then 0 else Once.LinCore.VCode.Compile.FrameSize.round (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.alignOf fmt ldConst k ro H free f) (VFun.retw f) (suc (bufOf f) Data.Nat.+ ((proj₂ (allocOf f) ⊔ (1 ∸ k)) ∸ k))) d))) fl))

    -- (D812) a slot colour's slot within the frame: a bare function has no slot colour (`bare-cols`)
    slfit-of : ∀ f b → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f ≡ b → ∀ n → (colOf f n Data.Nat.<ᵇ k) ≡ false
             → (Once.LinCore.VCode.Compile.Slot.slot k (bufOf f) (colOf f n) Data.Nat.<ᵇ frOf f) ≡ true
    slfit-of f false d n q = btl (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Compile.Slot.slot-fit k (bufOf f) q (clamp-< k (proj₁ (allocOf f) n) (proj₂ (allocOf f)) q)) (need-≤ f d))
    slfit-of f true  d n q =
      Data.Empty.⊥-elim (t≢f (trans (sym (btl (Data.Nat.Properties.<-≤-trans (clamp-< k (proj₁ (allocOf f) n) (proj₂ (allocOf f)) q)
                                                                  (Data.Nat.Properties.≤ᵇ⇒≤ _ k (subst Data.Bool.T (sym (IBh.bare-cols f (IBh.bare-at f d))) tt))))) q))

    -- plan 0.166 (D788): a colour the checker keeps at or above `cs ⊓ k`, when a register, is at or above the block the
    -- machine's buffer SigOp clears (`fs-sclob ≤ cs`, the arch's `Inst.sclob`)
    sclob-at : ∀ c → RegOps.sig-clob ro Data.Nat.⊓ k ≤ c → (c Data.Nat.<ᵇ k) ≡ true → (FrameSemantics.fs-sclob FS Data.Nat.≤ᵇ c) ≡ true
    sclob-at c le lt =
      t-true (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-trans (Once.LinCore.VCode.Emit.RegisterResidue.Inst.sclob I)
                                         (cs≤ (Data.Nat.Properties.≤-total (RegOps.sig-clob ro) k))))
      where
        cs≤ : (RegOps.sig-clob ro ≤ k) ⊎ (k ≤ RegOps.sig-clob ro) → RegOps.sig-clob ro ≤ c
        cs≤ (inj₁ a) = subst (_≤ c) (Data.Nat.Properties.m≤n⇒m⊓n≡m a) le
        cs≤ (inj₂ b) = Data.Empty.⊥-elim (Data.Nat.Properties.<⇒≱ (ltb lt) (subst (_≤ c) (Data.Nat.Properties.m≥n⇒m⊓n≡n b) le))

    -- ★ what a SigOp that is called writes, at a place a step starts (`Absorbed.not-quiet`)
    called-writes : ∀ f p s as rs c
                  → Once.LinCore.VCode.Compile.Emit.Emit.quiet fmt ldConst k ro (usesF f) (λ n → colOf f n Data.Nat.<ᵇ k) nothing (vop s as rs ⨾ c) ≡ false
                  → Once.LinCore.VCode.Check.QuietOps.Regs.absorbed fmt ldConst k ro H (usesF f) (λ n → colOf f n Data.Nat.<ᵇ k) p (vop s as rs ⨾ c) ≡ false
                  → writesAt (Once.LinCore.VCode.Compile.Emit.Emit.quiet fmt ldConst k ro (usesF f) (λ n → colOf f n Data.Nat.<ᵇ k)) p (vop s as rs ⨾ c) ≡ RegOps.sig-clob ro
    called-writes f p s as rs c nq ab =
      cong (λ b → if b then 0 else RegOps.sig-clob ro)
        (Once.LinCore.VCode.Emit.Absorbed.Ops.not-quiet fmt {FS} ldConst k ro H (usesF f) (λ n → colOf f n Data.Nat.<ᵇ k) p s as rs c nq ab)

    -- ★ the running function's parameters, from its layout (the target's registers no more than its own), its blocks
    -- placed and checked (D598)
    private
      found-name : ∀ fs q {F} → findFn fs q ≡ just F → VFun.name F ≡ q
      found-name (f ∷ fs) q {F} e = go (Relation.Nullary.does (VFun.name f ≟ᴱ q)) refl e
        where
          go : ∀ b → Relation.Nullary.does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F → VFun.name F ≡ q
          go true  d refl = Once.CCC.Label.≡ᵇᴱ-true (VFun.name f) q d
          go false d e′   = found-name fs q e′

    -- (plan 0.159 arm 2, the top call) a push function's top call (`Vop.pushOK`): itself — main's has none (its
    -- name apart, `NamesU`)
    topOf : ∀ f → Home f → Once.LinCore.VCode.Emit.Vop.PushCover.CovF fmt {FS} ldConst k ro H free f → Once.LinCore.VCode.Check.Soundness.callsF fmt VP f ≡ true
          → ∀ {g as rs c} → Pos f (vcallt g as rs ⨾ c)
          → findFn VP (e-fn g) ≡ just f × length as ≡ length (VFun.params f) × Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) f ≡ true
    topOf f h vf cf {g} {as} {rs} {c} p =
      subst (λ F → findFn VP (e-fn g) ≡ just F × length as ≡ length (VFun.params F) × Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true)
            (same h) (fq , proj₂ (proj₂ r))
      where
        r = Once.LinCore.VCode.Check.Soundness.callt-at fmt VP f p cf
        F = proj₁ r
        fq : findFn VP (e-fn g) ≡ just F
        fq = trans (Once.LinCore.VCode.Check.Soundness.lookupF-eq fmt {FS} Data.Nat._≟_ ldConst fr VP _) (proj₁ (proj₂ r))
        f≢t′ : false ≡ true → ⊥
        f≢t′ ()
        nv : ∀ b → Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) f ≡ b → b ≡ false
        nv true  q = Data.Empty.⊥-elim (f≢t′ (Once.LinCore.VCode.Check.Soundness.allI-at fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) f p q))
        nv false q = refl
        own : e-fn g ≡ VFun.name f
        own = Once.CCC.Label.≡ᵇᴱ-true (e-fn g) (VFun.name f)
                (Once.LinCore.VCode.Check.Soundness.allI-at fmt (Once.LinCore.VCode.Emit.Vop.VopShape.pushOK fmt {FS} ldConst (VFun.name f)) f p (proj₂ (proj₂ vf) (nv _ refl)))
        same : Home f → F ≡ f
        same (inj₁ e) = Data.Empty.⊥-elim (found-all {λ g′ → VFun.name mainF ≡ VFun.name g′ → ⊥} VP (e-fn g) (proj₁ nu) fq
                                  (sym (trans (found-name VP (e-fn g) fq) (trans own (cong VFun.name e)))))
        same (inj₂ (_ , e)) = just-injF (trans (sym fq) (trans (cong (findFn VP) own) e))
          where just-injF : ∀ {a b : VFun ℕ} → just a ≡ just b → a ≡ b
                just-injF refl = refl

    -- (plan 0.159 step 4a (3d)) a function with a frame register has others: of a covered one, which has none (its push mode is
    -- bare, `NoPush`)
    two-regs : ∀ f → Once.LinCore.VCode.Emit.Vop.PushCover.CovF fmt {FS} ldConst k ro H free f
             → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ true → 1 Data.Nat.< k
    two-regs f vf q = by (Once.LinCore.VCode.Emit.NoPush.Covered.regFramed-cov fmt {FS} ldConst k ro H free f (proj₁ (proj₂ vf)))
      where
        by : Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false ⊎ Once.LinCore.VCode.Emit.Vop.PushCover.FramedF fmt {FS} ldConst k ro H free f → 1 Data.Nat.< k
        by (inj₁ n)           = Data.Empty.⊥-elim (t≢f (trans (sym q) n))
        by (inj₂ (_ , _ , l)) = l

    funP : ∀ f → validF f ≡ true → Home f → Once.LinCore.VCode.Check.Soundness.callsF fmt VP f ≡ true
         → Once.LinCore.VCode.Emit.Vop.PushCover.CovF fmt {FS} ldConst k ro H free f → FunP
    funP f ok h cf vf = record
      { B = bufOf f ; fb = frOf f ; FR = frOf f ; owner = VFun.name f ; col = colOf f ; us = usesF f ; nb = length (VFun.blocks f)
      ; LI = Once.LinCore.VCode.Compile.Alloc.lookupL fmt (Once.LinCore.VCode.Compile.Alloc.livesF fmt f) ; Pm = Once.LinCore.VCode.Compile.Alloc.paramsOf fmt (VFun.blocks f)
      ; ps = InFun.paramsAt (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) (VFun.blocks f)
      ; gpfit = λ n q → btl (Data.Nat.Properties.<-≤-trans (ltb q) kg)
      ; slfit = slfit-of f _ refl
      ; bufit = λ b fl j lt → btl (Data.Nat.Properties.≤-trans lt (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (suc (bufOf f)) ((proj₂ (allocOf f) ⊔ (1 ∸ k)) ∸ k)) (need-≤ f (framed-nb f (proj₂ b) fl))))
      ; kgp = kg
      ; fbfr = refl ; fn = f ; fnbuf = Data.Nat.Properties.≤-refl
      ; blk = blockAtOf f ok h ; tgts = OfValid.targetsOK f ok
      ; labU = cntOf f
      ; h = boundE (VFun.name f)
      ; setr = Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ; setE = refl ; setk = two-regs f vf
      ; offr = λ q → Once.LinCore.VCode.Check.FrameRegister.Col.off fmt ldConst k ro H f q (two-regs f vf q)
      ; crossC = OfValid.S.across f ok ; crossCc = OfValid.S.across f ok
      ; crossS = λ {s} {as} {rs} {c} p nq ab n q →
          sclob-at (colOf f n) (subst (λ w → w Data.Nat.⊓ k ≤ colOf f n) (called-writes f (prevP {F = f} p) s as rs c nq ab) (OfValid.S.across f ok p n q))
      ; callT = λ p → let r = Once.LinCore.VCode.Check.Soundness.call-at fmt VP f p cf
                      in proj₁ r , trans (Once.LinCore.VCode.Check.Soundness.lookupF-eq fmt {FS} Data.Nat._≟_ ldConst fr VP _) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)
      ; callTT = topOf f h vf cf ; crossT = OfValid.S.across f ok
      ; vopT = proj₁ vf
      ; usE = refl ; liE = refl ; pmE = refl }

    ----------------------------------------------------------------------
    -- ★★ (D605) THE CALLEE of a direct call, from the program: found by `findFn`, its code where the call's scan lands
    ----------------------------------------------------------------------

    -- a function `findFn` finds: at home
    homeOf : ∀ q {F} → findFn VP q ≡ just F → Home F
    homeOf q {F} e =
      inj₂ ( (λ eq → found-all {λ g → VFun.name mainF ≡ VFun.name g → ⊥} VP q (proj₁ nu) e eq)
           , trans (cong (findFn VP) (found-name VP q e)) e )

    funOf : ∀ q {F} → findFn VP q ≡ just F → FunP
    funOf q {F} e = let v = found-all VP q pv e in funP F (proj₁ v) (homeOf q e) (proj₁ (proj₂ v)) (proj₂ (proj₂ v))


    ----------------------------------------------------------------------
    -- ★ a function of the program; the state it runs in: a push instruction's function has no frame, nor the one a top call calls
    ----------------------------------------------------------------------

    Own : VFun ℕ → Set
    Own f = Home f × (validF f ≡ true) × (Once.LinCore.VCode.Check.Soundness.callsF fmt VP f ≡ true) × Once.LinCore.VCode.Emit.Vop.PushCover.CovF fmt {FS} ldConst k ro H free f

    own-found : ∀ q {F} → findFn VP q ≡ just F → Own F
    own-found q e = homeOf q e , found-all VP q pv e

    -- … with no frame register
    Plain : VFun ℕ → Set
    Plain f = Own f × (Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false)

    plain-found : All (λ f → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false) VP → ∀ q {F} → findFn VP q ≡ just F → Plain F
    plain-found nr q e = own-found q e , found-all VP q nr e

    bareOf : ∀ {f} → Plain f → ∀ {σ} → PlacedIn f (VState.blocks σ) (VState.code σ) → VState.frame σ ≡ fr f → Bare σ
    bareOf {f} ((h , ok , cf , vf) , nr) {σ} (_ , p) q = record
      { frame0 = λ {i} e _ v → trans q (bare0 (subst (Pos f) e p) v)
      ; top0   = λ {g} {as} {rs} e → let p′ = subst (Pos f) e p in trans q (bare0 p′ refl) , λ fq →
                   trans (cong fr (just-in (trans (sym fq) (proj₁ (topOf f h vf cf {g} {as} {rs} p′))))) (bare0 p′ refl) }
      where
        just-in : ∀ {a b : VFun ℕ} → just a ≡ just b → a ≡ b
        just-in refl = refl
        bare0 : ∀ {i c} → Pos f (i ⨾ c) → Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst i ≡ false → fr f ≡ 0
        bare0 {i} {c} p v = trans (frq f) (by (proj₁ (proj₂ vf) (nv _ refl)))
          where
            nv : ∀ b → Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) f ≡ b → b ≡ false
            nv true  z = Data.Empty.⊥-elim (t≢f (trans (sym (Once.LinCore.VCode.Check.Soundness.allI-at fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) f p z)) v))
            nv false z = refl
            by : Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.bare fmt ldConst k ro H free f ≡ true ⊎ Once.LinCore.VCode.Emit.Vop.PushCover.FramedF fmt {FS} ldConst k ro H free f
               → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.frOf fmt ldConst k ro H free f ≡ 0
            by (inj₁ b)       = bare-fr f b
            by (inj₂ (r , _)) = Data.Empty.⊥-elim (t≢f (trans (sym r) nr))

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
          EA  = Once.LinCore.VCode.Emit.ImageFacts.Entries.entry-in fmt {FS} ldConst (lcEx lc) k ro H free fr image mainF VP q {F} img e
          j   = proj₁ EA
          nm  = found-name VP q {F} e
          IF  = (if Once.LinCore.VCode.Compile.Emit.Emit.argsInRegs fmt ldConst k ro (length (VFun.params F))
                then InFun.regsToNames (VFun.name F) (bufOf F) (frOf F) (colOf F) [] (Once.LinCore.VCode.Compile.Alloc.argBase fmt) (VFun.params F)
                else InFun.paramsIn (VFun.name F) (bufOf F) (frOf F) (colOf F) [] 0 (VFun.params F))
                ++ Once.LinCore.VCode.Compile.Emit.EmitAt.setF fmt ldConst k ro H (Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H F)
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
                      (proj₂ (proj₂ EA))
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
        ; entry = proj₁ (proj₂ EA)
        ; frF = frq F ; fnF = refl ; code = atP ; preE = cong (λ b → length (Once.LinCore.VCode.Compile.EntryCode.entryR fmt ldConst k ro H b F)) (sym (frq F)) ; fallE = fallE
        ; bnd = cong boundE nm ; parsh = params-in q {F} e
        ; belE = Data.List.Relation.Unary.All.Properties.++⁻ˡ X (subst (All (Bounded.Fl H k (boundE (VFun.name F)) (frOf F))) (sym eqX)
                   (Bounded.fl-zip H k _ (IBh.restIn F (rest-in q F e)) (IBh.rest-bare F)))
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

    -- (the top call) Hyp's top call, discharged: the function itself (FunP.callTT), its callee from the program
    hypCallT : ∀ {g as rs c frm bl e m st fs} (L : Live (vstate frm bl (vcallt g as rs ⨾ c) e m st) fs)
             → FunP.FR (Live.P L) ≡ 0 × (∀ {F} → findFn VP (e-fn g) ≡ just F → fr F ≡ 0) → HypI (Live.P L) (vcallt g as rs) c e m fs
    hypCallT {g} {as} {rs} {e = e} L (z , z′) = z , z′ , λ {ws} q →
      let t = FunP.callTT (Live.P L) (proj₂ (Live.place L))
      in calleeOf (Live.P L) g {as} (proj₁ t) (proj₁ (proj₂ t))
           (Once.LinCore.VCode.Emit.Op.OpStep.gets-len fmt {FS} ldConst k ro 0 (e-fn g) 0 (λ _ → 0) [] e as q) (proj₂ (proj₂ t))

    ----------------------------------------------------------------------
    -- ★★ (D607) WHAT IS LEFT TO ASSUME, from the program: a sigop's argument/answer facts, a closure call's
    -- (the heap's closure, its callee); every other case of `Hyp` proved
    ----------------------------------------------------------------------

    Left : ∀ {i} → HypV i → FunP → VCode ℕ → Env → Mem → FlatState → Set
    Left hv-call           P c e m fs = ⊤
    Left (hv-callt {g})    P c e m fs = FunP.FR P ≡ 0 × (∀ {F} → findFn VP (e-fn g) ≡ just F → fr F ≡ 0)
    Left (hv-bare _ _ _)     P c e m fs = FunP.FR P ≡ 0
    Left (hv-no _)         P c e m fs = ⊤
    Left (hv-op {s} {as} {rs}) P c e m fs = HypI P (vop s as rs) c e m fs
    Left (hv-callc {x} {w} {as} {rs}) P c e m fs = HypI P (vcallc x w as rs) c e m fs
    Left (hv-ld {h} {p} {j}) P c e m fs = HypI P (vld h p j) c e m fs
    Left (hv-lit {d} {n})  P c e m fs = HypI P (vlit {b = int} d (+ n)) c e m fs

    HypR : ∀ {σ fs} → Live σ fs → Set
    HypR {vstate frm bl (i ⨾ c) e m st} {fs} L = Left (hypV i) (Live.P L) c e m fs
    HypR {vstate frm bl (jmp l as) e m st} L          = ⊤
    HypR {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L = ⊤
    HypR {vstate frm bl (ret xs) e m st} L            = ⊤
    HypR {vstate frm bl leave e m st} L               = ⊤

    private
      hypI : ∀ {i} (v : HypV i) {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → Left v (Live.P L) c e m fs → HypI (Live.P L) i c e m fs
      hypI hv-call   L _ = hypCall L
      hypI hv-callt  L h = hypCallT L h
      hypI (hv-bare _ _ t) L h = t h
      hypI (hv-no t) L _ = t
      hypI hv-op     L h = h
      hypI hv-callc  L h = h
      hypI hv-ld     L h = h
      hypI hv-lit    L h = h

    hypOf : ∀ {σ fs} (L : Live σ fs) → HypR L → Hyp L
    hypOf {vstate frm bl (i ⨾ c) e m st} L h             = hypI (hypV i) L h
    hypOf {vstate frm bl (jmp l as) e m st} L h          = tt
    hypOf {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L h = tt
    hypOf {vstate frm bl (ret xs) e m []} L h            = tt
    hypOf {vstate frm bl (ret xs) e m (sp ∷ st)} L h     = tt
    hypOf {vstate frm bl leave e m st} L h               = tt
