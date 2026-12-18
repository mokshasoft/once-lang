-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.OwedInstance (was `VOwedApex`, T4b) — plan 0.159 R2b: ★ THE INSTANCE'S FACTS that
-- `VCode.Sim.Base.Assembly.BB.Owed` asks at the apex, for the concrete instance: the program
-- `VCode.Lowering.FindFunction.FB.Prog` (main, then `ProgramV.funsOf`'s functions), the lowering's own
-- sizing `Fr.frL` (plan 0.159 P1: not the emission's), and main's start memory after the emission's
-- first instruction (`c-start`, over master's start state).
--
--   * `o-made` (D736): every function of the program is `mkFun`'s
--     (`made-prog`), by refl per builder.
--   * `o-fr` (D541/D736): the sizing covers every function's reservation (`frL-covers`).
--   * `o-run₀`, `o-start-log`, `o-fs₀` (D721/D722/D728/D729): at the start
--     memory `Start.m₀`, by refl.
--   * `arch`'s register add (`MonoidArch.rx`) at a frame of two slots or more
--     (`Rx.rx2`); every `frL` frame has two (`frL-2`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _+_; _≤_; _<_; _⊔_; _<ᵇ_; z≤n; s≤s)
import Data.Nat
import Data.Bool
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; ⊔-lub; m≤m⊔n; m≤n⊔m; m≤m+n; n≤1+n; <⇒<ᵇ; 1+n≰n)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (e-fn; EntryId)
open import Once.SigOp.Info using (SigOpSem; mk-info')
open import Once.Type using (fits-int)
open import Data.List.Membership.Propositional using (_∈_)
import Once.Spec.Type as ST
open import Once.Arith.Type using (NInt)
open import Once.Arith.Machine.IR using (numtype-as-type)

module Once.LinCore.VCode.Apex.OwedInstance
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Sig; sig; LF∙; μt)
open import Once.LinCore.Core.Values fmt bw using (wsz)
import Once.LinCore.VCode.Compile.FrameSize
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfun; module VFun; VBlock; module VBlock; _⨾_; jmp; brt; ret; leave; vmov; vld; vst; vaddr; valloc; vfree; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc; vfreec; module Step; vcallt; vpush; vpop; vpushz; vkeep; vtake; vgive; vbump; vbumpt; vfits; vroom)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (needC; needB; needOp; module Lowering; module ProgramV; cellW; muLay; flatK?)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW; module In; Univ; module Univ; cty)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw using (Key; bsig; kbody1; kbodyω; kfold; kbfold; kobs; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf)
open import Once.LinCore.Lower fmt bw using (nameOf)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold; mcase)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp; isOp-inv)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Image.FunctionsWalk
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.MainEnd
import Once.LinCore.VCode.Emit.RegisterResidue
import Once.LinCore.VCode.Emit.RegisterSigop
import Once.LinCore.VCode.Arm.Monoid.Op
import Once.LinCore.VCode.Arm.Monoid.Loop

------------------------------------------------------------------------
-- ★ o-fr: the lowering's sizing covers every function's reservation, and has the two slots the register add reads
------------------------------------------------------------------------

-- (plan 0.159 P1) the lowering's machine runs at its own sizing, not the emission's: the machine is frame-polymorphic,
-- and the emission's sizing (`VCode.Compile.Emit.EmitAt.Prog.frOf`) gives a function that pushes no frame at all, so it
-- covers no reservation. The emitted program's run is related to this one by the passes' `VCode.Passes.Follow.PassSim`,
-- each at its own sizing.
module Fr where
  frL : VFun ℕ → ℕ
  frL g = 2 ⊔ VFun.frame g

  frL-2 : ∀ g → 2 ≤ frL g
  frL-2 g = m≤m⊔n 2 (VFun.frame g)

  frL-covers : ∀ g → VFun.frame g ≤ frL g
  frL-covers g = m≤n⊔m 2 (VFun.frame g)

------------------------------------------------------------------------
-- ★ o-made: the program's functions are `mkFun`'s
------------------------------------------------------------------------

module Made {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
            (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-all)
  open ProgramV ds f (univ ds f) refl using (funsOf; mainV)
  open In U using (BIn)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (Made)

  -- (the walk over the program's functions: `VCode.Image.FunctionsWalk`)
  made-funs : ∀ ks (es : All BIn ks) j → All Made (funsOf ks es j)
  made-funs = Once.LinCore.VCode.Image.FunctionsWalk.Walk.q-funs fmt bw ds f Made (λ _ _ _ _ → refl)

  -- ★★ o-made, at `Pv = VCode.Lowering.FindFunction.FB.Prog` (= `mainV ∷ funsOf (allK U) blocks-all 0`)
  made-prog : All Made (mainV ∷ funsOf (allK U) blocks-all 0)
  made-prog = refl ∷ made-funs (allK U) blocks-all 0

------------------------------------------------------------------------
-- ★ o-run₀, o-start-log, o-fs₀: main's start memory
------------------------------------------------------------------------

module Start {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
             (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
             (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ))
             (entry-frame : FrameSemantics.Frame FS) (entry-regs : Registers FS) (image : AbstractTrace) where
  open ProgramV ds f (univ ds f) refl using (mainV)
  open FlatMachine {FS} using (FlatState; module FlatState; mkFlat; flat-exec-instr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem)
  open Once.LinCore.VCode.Sim.Base.MainEnd.EB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (vstart)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (FrameOK; Ctr)

  -- master's start (`Start.StartR.start-fs`): outside every frame, nothing in the heap or the log,
  -- the heap counter past the one ref master reserves
  start-fs : FlatState
  start-fs = mkFlat (mkLocState entry-regs (λ _ _ → nothing) (λ _ → nothing) false [] false false (λ _ → false))
                    (mkAllocState entry-frame [] 0 0 1 (λ _ → 0) (λ _ → false) []) 0

  -- the emission's first instruction (`VCode.Compile.Emit.Emit.progC`: `c-start (frOf mainF) start-stack-words`), at the sizing
  fs₁ : FlatState
  fs₁ = flat-exec-instr (instr-ctrl (c-start (fr mainV) start-stack-words)) image start-fs

  -- ★ the VCode machine's start memory: the flat machine's after its first step
  m₀ : Mem
  m₀ = mem (FlatState.floc fs₁) (FlatState.falloc fs₁)

  o-run₀ : LocState.halted (locOf {FS} ldConst fr (vstart m₀)) ≡ false
  o-run₀ = refl

  o-start-log : LocState.ev-log (locOf {FS} ldConst fr (vstart m₀)) ≡ []
  o-start-log = refl

  o-fs₀ : FrameOK (vstart m₀)
  o-fs₀ = (s≤s z≤n , λ x _ → refl) , refl , tt

  -- the same of any start memory with these facts
  fs₀-of : ∀ (m : Mem) → Ctr (Mem.alloc m) → AllocState.frame-slots (Mem.alloc m) ≡ fr mainV
         → AllocState.saved-frames (Mem.alloc m) ≡ [] → FrameOK (vstart m)
  fs₀-of m c e s = c , e , tt

------------------------------------------------------------------------
-- ★ arch's register add (`VCode.Sim.Step.FoldCall.MonoidArch.rx`) at a frame of two slots or more
------------------------------------------------------------------------

module Rx {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (argsOf)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; kind; k-reg)
  open Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (module RegExOf)
  open RegExOf ldConst k ro 1 (e-fn (nameOf 0)) 0 (λ _ → 0) [] using (regEx)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx)

  IntW : StoredValue FS → Set
  IntW = Once.LinCore.VCode.Arm.Monoid.Op.IntW fmt {FS} ldConst

  private
    T-true : ∀ b → Data.Bool.T b → b ≡ true
    T-true true _ = refl

    kind-int : (cB : ST.Base ST.∅ₖ (numtype-as-type NInt)) → kind cB ≡ k-reg
    kind-int ST.b-Int = refl

    win : ∀ (m : Mem) fsF → 2 ≤ fsF → AllocState.frame-slots (Mem.alloc m) ≡ fsF
        → ∀ j′ → j′ < 2 → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true
    win m fsF le refl j′ lt = T-true (j′ <ᵇ fsF) (<⇒<ᵇ (≤-trans lt le))

    -- the add, by its two forms, either operand order
    rx-add : ∀ {A B} n (e : SigOpSem A B) bA cB → IsAdd e
           → ∀ (hf : Bool) x y (m : Mem) → LocState.halted (Mem.loc m) ≡ false
           → (∀ j′ → j′ < 2 → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true)
           → RegEx (sig (mk-info' n e bA cB)) (argsOf hf (SV-Lit fits-int x) (SV-Lit fits-int y)) m
    rx-add n _ (ST.b-* ST.b-Int ST.b-Int) cB add-01 true  x y m hm bf = regEx _ _ m refl (kind-int cB) refl hm bf ≤-refl
    rx-add n _ (ST.b-* ST.b-Int ST.b-Int) cB add-01 false x y m hm bf = regEx _ _ m refl (kind-int cB) refl hm bf ≤-refl
    rx-add n _ (ST.b-* ST.b-Int ST.b-Int) cB add-10 true  x y m hm bf = regEx _ _ m refl (kind-int cB) refl hm bf ≤-refl
    rx-add n _ (ST.b-* ST.b-Int ST.b-Int) cB add-10 false x y m hm bf = regEx _ _ m refl (kind-int cB) refl hm bf ≤-refl

  -- ★ `MonoidArch.rx` with the frame's two slots assumed (the arch's fact: it computes the add inline)
  rx2 : ∀ e (s : Sig) (hf : Bool) (fsF : ℕ) (h a : StoredValue FS) (m : Mem) → 2 ≤ fsF → isOp e s ≡ true → IntW h → IntW a
      → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF → RegEx s (argsOf hf h a) m
  rx2 plus (sig (mk-info' n e bA cB)) hf fsF h a m le iso (x , refl) (y , refl) hm fs =
    rx-add n e bA cB (isOp-inv plus (sig (mk-info' n e bA cB)) iso) hf x y m hm (win m fsF le fs)
