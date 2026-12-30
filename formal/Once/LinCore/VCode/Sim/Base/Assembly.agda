-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.Assembly (was `VBase`, T4b) — plan 0.159 R2b (D706/D707): ★ THE BASE SIMULATION'S
-- ASSEMBLY. The relation is `VCode.Sim.Base.Relation.BaseR`; each step case lands in a light
-- record (`VCode.Sim.Base.Relation.BR.L.Land`, made in its own module: `VCode.Sim.Base.Shuffle` shuffles,
-- `VCode.Sim.Base.FoldCall` the fold call); here a landing becomes `BaseSim.step₀`'s
-- result (`toAhead`), the one place the simulation module is applied.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat.Properties
import Data.Nat
open import Data.Bool.Base using (false; true)
import Data.Bool.Base
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; Interp)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Sim.Base.Assembly
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Sig; sdom; scod; ⌜_⌝; toF; _⊗t_; _⊕t_; shapeF; lentOn)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (lentRead)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Insᴵ; _⨾_; case; halted; kfold; kbfold; bsig; Key; BSig; prim; _⊳_; call; unpair; loop)
open import Once.SourcePath using (SrcPath)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; Shuffle; Xchg)
open import Once.LinCore.Apex.Lowered fmt ans bw using (mainᴵ)
open import Once.LinCore.VCode.Sim.Step.Eliminator fmt ans bw using (StepCases; step-elim)
open import Once.LinCore.VCode.Sim.Base.WhichCall fmt ans bw using (NotSum; ArmKey; NotArm)
open import Once.LinCore.VCode.Sim.Base.Shuffle fmt ans bw using (plumb?; NpCases; np-elim)
import Once.LinCore.VCode.Sim.Base.Shuffle
import Once.LinCore.VCode.Sim.Step.Shuffle
import Once.LinCore.VCode.Sim.Base.FoldCall
import Once.LinCore.VCode.Sim.Base.Prim
import Once.LinCore.VCode.Sim.Base.LayerOut
import Once.LinCore.VCode.Sim.Step.Exchange
import Once.LinCore.VCode.Sim.PrimNull
import Once.LinCore.VCode.Sim.Exchange.NullNil
import Once.LinCore.VCode.Sim.Land.Oncify
import Once.LinCore.VCode.Sim.Land.OneShotCall
import Once.LinCore.VCode.Sim.Land.ManyUseCall
import Once.LinCore.VCode.Sim.Land.ListCopy
import Once.LinCore.VCode.Sim.Land.CellCopy
import Once.LinCore.VCode.Sim.Land.NuCopy
import Once.LinCore.VCode.Sim.Land.Observation
import Once.LinCore.VCode.Sim.Land.CellFree
import Once.LinCore.VCode.Sim.Land.NuFree
import Once.LinCore.VCode.Sim.Land.Reclose
import Once.LinCore.VCode.Sim.Land.FlatCall
import Once.LinCore.VCode.Sim.Step.PrimDone
import Once.LinCore.VCode.Sim.Step.InjFuse
import Once.LinCore.VCode.Machine.LoadCell
open import Once.LinCore.VCode.Sim.PrimDone fmt bw using (PrimDone; primDone?)
import Once.LinCore.VCode.Sim.Base.Case
import Once.LinCore.VCode.Sim.Base.MainEnd
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Sim.Step.LoopDispatch
import Once.LinCore.VCode.Sim.Step.BlockReturn
import Once.LinCore.VCode.Sim.Land.NullCall
import Once.LinCore.VCode.Sim.Step.FoldCall
open import Once.LinCore.Image.Simulation fmt ans bw using (isLoop)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; _∷ˢ_; Cfg; Slots; Stk)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; Univ; module Univ; module In; module Program; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mvF; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; OpPath; halted; Run; gives)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.VCode.Sim.ShuffleRenaming fmt ans bw using (Plumb)
open import Once.LinCore.Events.Semantics fmt ans bw using (ios)
open import Once.LinCore.Events.Total fmt ans bw using (WTr)
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree; evsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; MuLay; muLay; lay-cell; lay-null; flatK?)
open import Once.LinCore.Lower fmt bw using (nameOf; idx; tl)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.CCC.Label using (e-fn; e-thunk)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (HFree; hf-nh)
import Once.LinCore.VCode.Sim.Contract
import Once.LinCore.VCode.Sim.AheadSimulation
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Sim.HaltingOp
import Once.LinCore.VCode.Trace.HaltingOp
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.LoweredWithTrace
open import Data.List.Relation.Unary.All using (All)
import Once.LinCore.VCode.Layers

------------------------------------------------------------------------
-- ★ THE ASSEMBLY
------------------------------------------------------------------------

module BB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ι : Interp)
          (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀) → WTr (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpVal {FS} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
          (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted) → WTr (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpHalt {FS} (Program.U ds f) wordOf s x (evsOf tp) fs)
          (Pv : List (VFun ℕ)) (m₀ : Step.Mem {FS} {ℕ} Data.Nat._≟_ ldConst)
          (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                  (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
              → monoidFold? ds′ F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (cellW (muLay F) (wsz (LF∙ F (μt F)))) r))
          (fL : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (p : lentOn ≡ true) (alg : Tm Γ′ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A)
                  (q : (bsig (just (μt F ⊗t E)) One A , kbfold {at = pa} ds′ F p alg) ∈ allK (univ ds f)) {r}
              → lentRead ds′ F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx q)))
                ≡ just (Lowering.lentFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx q) (wsz E) r)) where
  open In (Program.U ds f) using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameOK; rootFun; r-blk; r-main; PlainP)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; stepsS)
  open Once.LinCore.VCode.Sim.Base.MainEnd.EB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (end-out; vstart; start-base)

  -- (D721) the start: main's function at its entry over the memory `m₀`
  v₀ : VState
  v₀ = vstart m₀
  open Once.LinCore.VCode.Sim.Contract.VR fmt ans bw {FS} ds f ldConst fr wordOf ι
         (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
         (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (lo; VHalt; flatOf; AgAt; KIn; module Whole)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (FitS; FitF; fit-all; start-fit)
  open Agree {FS} (Program.U ds f) wordOf using (Agrees)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)
  open Once.LinCore.VCode.Sim.AheadSimulation.VA fmt ans bw {FS} ds f ldConst fr wordOf ι
         (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
         (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (module Ahead)
  open Ahead {P = Pv} {v₀ = v₀} BaseR using (AheadR; ahead; BaseSim; aheadSim)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (no-halted₀)
  open Once.LinCore.VCode.Sim.Base.Shuffle.SB fmt ans bw {FS} ds f ldConst fr wordOf using (module LS)
  open LS Pv using (land-shuffle)
  open Once.LinCore.VCode.Sim.Step.Shuffle.SS fmt ans bw {FS} ds f ldConst fr wordOf using (SiteOnV; SiteAt; site-up; shuffle-straight; StraightV)
  open Once.LinCore.VCode.Sim.Base.Prim.PB fmt ans bw {FS} ds f ldConst fr wordOf using (PrimCode; module LP)
  open LP Pv using (land-prim)
  open Once.LinCore.VCode.Sim.Base.LayerOut.OB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-eout-any; land-eoutq-any)
  open Once.LinCore.VCode.Sim.Step.Exchange.SX fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-xchg-cell)
  open Once.LinCore.VCode.Sim.Step.PrimDone.SP fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-done)
  open Once.LinCore.VCode.Sim.Step.InjFuse.IF fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-fuse)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Sim.Base.Case.CB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (Disp; land-case₁; land-case₂; land-ecase₁; land-ecase₂)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-loop; land-reti; land-disp₂)
  open Once.LinCore.VCode.Sim.Step.LoopDispatch.SD fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-disp₁)
  open Once.LinCore.VCode.Sim.Step.BlockReturn.SR fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-ret)
  open Once.LinCore.VCode.Sim.Land.NullCall.LN fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-callT)
  open Once.LinCore.VCode.Sim.Step.FoldCall.SS fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (MonoidArch)
  open Once.LinCore.VCode.Sim.Base.FoldCall.SM fmt ans bw {FS} ds f ldConst fr wordOf Pv fP fL using (land-call)
  open Once.LinCore.VCode.Sim.Land.FlatCall.LF fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-flatOr)

  -- ★ a case's landing, as `BaseSim.step₀` gives it
  toAhead : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ σ k}
            {st : StepI c r m n t c′ r′ m′ n′}
          → Land st σ k
          → Σ ℕ λ N → Σ ℕ λ k′ → (AheadR c′ r′ m′ n′ (stepsS Pv N σ) k′ ⊎ VHalt Pv c′ σ N)
              × LocState.ev-log (lo (stepsS Pv N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t
              × isLoop st + k′ ≤ Once.LinCore.VCode.Layers.vctrls fmt ans bw {FS} ldConst fr Pv N σ + k
              × Tr N σ
  toAhead (land N k′ path nio b cred log bound tr) = N , k′ , inj₁ (ahead path nio b cred) , log , bound , tr

  ----------------------------------------------------------------------
  -- ★★ THE TARGET (D710): step₀ by the one split of a step
  -- (`VCode.Sim.Step.Eliminator.step-elim`), each case landed here or owed (`Owed`: the
  -- lowering's cases not yet proved, by constructor, at their premises:
  -- a prim lowered to code, a call that is no sum fold, a null layer's
  -- read …); with the owed cases, a base simulation, so `VLowered`.
  ----------------------------------------------------------------------

  -- a step's case, landing; and as step₀ gives it
  Case : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n : ℕ} {t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀}
           {m′ : Cfg sh′} {n′ : ℕ} → StepI c r m n t c′ r′ m′ n′ → Set
  Case {c = c} {r = r} {m = m} {n = n} st =
    ∀ {h σ k} → InvI m r n h → KIn c r m → BaseR c r m n σ k → Agrees st (flatOf σ) → Land st σ k

  Step : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n : ℕ} {t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀}
           {m′ : Cfg sh′} {n′ : ℕ} → StepI c r m n t c′ r′ m′ n′ → Set
  Step {c = c} {r = r} {m = m} {n = n} {t = t} {c′ = c′} {r′ = r′} {m′ = m′} {n′ = n′} st =
    ∀ {h σ k} → InvI m r n h → KIn c r m → BaseR c r m n σ k → AgAt st σ → FitS σ
    → Σ ℕ λ N → Σ ℕ λ k′ → (AheadR c′ r′ m′ n′ (stepsS Pv N σ) k′ ⊎ VHalt Pv c′ σ N)
        × LocState.ev-log (lo (stepsS Pv N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t
        × isLoop st + k′ ≤ Once.LinCore.VCode.Layers.vctrls fmt ans bw {FS} ldConst fr Pv N σ + k
        × Tr N σ

  lift : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n : ℕ} {t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀}
           {m′ : Cfg sh′} {n′ : ℕ} {st : StepI c r m n t c′ r′ m′ n′} → Case st → Step st
  lift o {σ = σ} inv kin b ag _ = toAhead (o inv kin b (ag (flatOf σ) refl))

  -- `VCode.Shape.OwedArmLands`)
  -- `VCode.Shape.OwedArms.Lands`)
  ArmLands : Set
  ArmLands = ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
           → ArmKey κ → InvI (es ∥ a ∷ˢ os) r n h → CIn (call κ ⨾ k) → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
           → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀

  -- (plan 0.159 arm 3, foldl) an `unpair` whose accumulator site is on (`Lowering.siteOn?`): the machine's one call of
  -- the key's entry runs the walk whole, the image's path the fold's block, the pair and the closure's call
  AccLands : Set
  AccLands = ∀ {Es A B S U′} {k : Codeᴵ (Es ∣ A ∷ B ∷ S) U′} {r : Ret U′ T₀} {m m′ t n σ h k₀}
               (s : Shuffle (unpair {Es = Es} {A = A} {B = B} {S = S}) m m′ t)
           → InvI m r n h → (b : BaseR (unpair ⨾ k) r m n σ k₀) → SiteOnV (BaseR.rel b)
           → Land (StepI.i-shuffle {k = k} {r = r} {n = n} s) σ k₀

  -- ★ the cases owed
  record Owed : Set₁ where
    field
      arch : MonoidArch
      -- (D732) the instance's literal load writes the literal's word (`Machine.Literals.ld` is the flat machine's)
      o-lit : LitOK
      o-run₀      : LocState.halted (lo v₀) ≡ false
      -- (D722) the start's reservation is main's frame
      o-fs₀       : FrameOK v₀
      o-start-log : LocState.ev-log (lo v₀) ≡ []
      -- (route 1) the sizing covers every function's code (the emitted one: `VCode.Machine.FrameOf.fit-frOf`)
      o-fit       : ∀ g → FitF g
      o-arm : ArmLands
      o-acc : AccLands
      -- (D724) a key no recognised sum fold's, nor another arm's: the functions hold its block's own lowering under its index's name
      o-fn : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) → NotSum κ → NotArm κ
           → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p))
      -- (D740) a key's trampoline (`Lowering.tramp`, made by `tfun j`): the functions hold it under its index's thunk name
      o-tfn : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) {g}
            → Lowering.tramp (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) κ ≡ g ∷ []
            → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-thunk (tl (idx p))) ≡ just g

  module Sim (O : Owed) where
    open Owed O

    -- the reads through the top view's cell
    ShQ : ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} → Shuffle i m m′ t → Set
    ShQ {sh′ = sh′} {i = i} {m = m} s = ∀ {U} {k : Codeᴵ sh′ U} {r : Ret U T₀} {n} → Case (StepI.i-shuffle {k = k} {r = r} {n = n} s)

    reads : NpCases
    reads = record
      { Q = ShQ
      ; n-eout   = λ eq inv kin b ag → land-eout-any eq inv b
      ; n-eoutq  = λ eq inv kin b ag → land-eoutq-any eq inv b
      ; n-openω  = λ eq inv kin b ag → ⊥-elim (proj₁ (BaseR.hf b))
      ; n-copen  = λ eq inv kin b ag → ⊥-elim (proj₁ (BaseR.hf b))
      ; n-copenν = λ eq inv kin b ag → ⊥-elim (proj₁ (BaseR.hf b)) }

    -- a plumbing shuffle straight, or the accumulator site's `unpair`
    st-dec : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ h k₀}
               (s : Shuffle i m m′ t) (pl : Plumb i) → InvI m r n h → (b : BaseR (i ⨾ k) r m n σ k₀)
           → StraightV (BaseR.rel b) ⊎ SiteAt s (BaseR.rel b) → Land (StepI.i-shuffle {k = k} {r = r} {n = n} s) σ k₀
    st-dec s pl inv b (inj₁ sg)          = land-shuffle s pl inv b sg
    st-dec s pl inv b (inj₂ (site-up e)) = o-acc s inv b e

    sh-case : ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} (s : Shuffle i m m′ t) → ShQ s
    sh-case s = sh-dec s (plumb? s)
      where
        sh-dec : ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} (s : Shuffle i m m′ t) → Plumb i ⊎ (Plumb i → ⊥) → ShQ s
        sh-dec s (inj₁ pl) inv kin b ag = st-dec s pl inv b (shuffle-straight s pl (BaseR.rel b))
        sh-dec s (inj₂ np) = np-elim reads s np

    -- a prim's code: proved (VPrimDone: a node in a tagged cell D730, a sum D731), else owed
    prim-code : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T₀} {es v w os n n′ t}
                  (run : Run ds′ g mone v n (gives w n′) t) {h σ k₀}
              → InvI (es ∥ v ∷ˢ os) r n h → KIn (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os)
              → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → PrimCode b
              → AgAt (StepI.i-prim {k = k} {r = r} {es = es} {os = os} run) σ → FitS σ
              → PlainP (VRelated.v-pt (BaseR.rel b)) → Dec (PrimDone g)
              → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} run) σ k₀
    prim-code run inv kin b pc ag fσ pp (yes c) = land-done o-lit c run ag fσ inv b pp
    -- (D739) a prim not landed by VPrimDone: lIn/lOutμ at a null layout (VPrimNull), the rest refuted
    prim-code run inv kin b pc ag fσ pp (no nc) = Once.LinCore.VCode.Sim.PrimNull.PN.prim-code-null fmt ans bw {FS} ds f ldConst fr wordOf Pv run inv b pc nc

    -- (plan 0.159, ana Part B, B2) OWED TO B3: a loop lowered as a while (`Lower.whileL`): its entry, proved there
    postulate
      owed-while-entry : ∀ {E Es A B S U′} {cnt} {body : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
                           {k : Codeᴵ (E ∷ Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {m n σ h k₀}
                       → InvI m r n h → BaseR (loop {cnt = cnt} body ⨾ k) r m n σ k₀
                       → (cnt Data.Bool.Base.∧ Lowering.canWhile (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) body) ≡ Data.Bool.Base.true
                       → Land (StepI.i-loop {cnt = cnt} {body = body} {k = k} {r = r} {m = m} {n = n}) σ k₀

    -- ★ (plan 0.159, ana Part B) a loop: the plain loop's entry (LoopEntry), else a while (B3: owed)
    loop-dec : ∀ {E Es A B S U′} {cnt} {body : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
                 {k : Codeᴵ (E ∷ Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {m n σ h k₀}
             → InvI m r n h → BaseR (loop {cnt = cnt} body ⨾ k) r m n σ k₀
             → (c : Data.Bool.Base.Bool) → (cnt Data.Bool.Base.∧ Lowering.canWhile (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) body) ≡ c
             → Land (StepI.i-loop {cnt = cnt} {body = body} {k = k} {r = r} {m = m} {n = n}) σ k₀
    loop-dec inv b false pl = land-loop pl inv b
    loop-dec inv b true  wl = owed-while-entry inv b wl

    -- (D738) an op whose block halts: the machine's one step halts it, the contract's events logged (VHaltOp)
    halt-case : ∀ {Δ} {ds′ : Defs Δ} {Es} {s : Sig} {S U} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U} {r : Ret U T₀} {es}
                  {x : MV ⌜ sdom s ⌝} {os n t}
              → (p : OpPath (opF s (toF (sdom s) (er x))) t (inj₂ halted))
              → Step (StepI.i-opend {ds = ds′} {s = s} {k = k} {r = r} {es = es} {x = x} {os = os} {n = n} p)
    halt-case p {k = k} inv kin (base V _ _ _ fok) ag fσ =
      1 , k , inj₂ (refl , proj₁ H , 0 , VRelated.v-run V , proj₁ (proj₂ H)) , proj₂ (proj₂ H) , Data.Nat.Properties.m≤n+m k _
      , Once.LinCore.VCode.Trace.HaltingOp.HT.halt-tr fmt ans bw {FS} ds f ldConst fr wordOf Pv V fσ fok ag
      where H = Once.LinCore.VCode.Sim.HaltingOp.HO.halt-step fmt ans bw {FS} ds f ldConst fr wordOf Pv V fσ fok ag

    -- the exchange, by the node's layout
    xchg-dec : ∀ {Es F S U} {k : Codeᴵ (Es ∣ μt F ∷ LF∙ F (μt F) ∷ S) U} {r : Ret U T₀} {es}
                 {x x′ : MV (μt F)} {a a′ : MV (LF∙ F (μt F))} {os n}
             → (g : Xchg refl x a x′ a′) → (l : MuLay) → muLay F ≡ l → Case (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g)
    xchg-dec g lay-cell q inv kin b ag = land-xchg-cell q g inv b
    xchg-dec g lay-null q inv kin b ag = Once.LinCore.VCode.Sim.Exchange.NullNil.XN.land-xchg-null fmt ans bw {FS} ds f ldConst fr wordOf Pv q g inv b

    xchg-case : ∀ {Es F L S U} {e : LF∙ F (μt F) ≡ L} {k : Codeᴵ (Es ∣ μt F ∷ L ∷ S) U} {r : Ret U T₀} {es}
                  {x x′ : MV (μt F)} {a a′ : MV L} {os n}
              → (g : Xchg e x a x′ a′) → Case (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g)
    xchg-case {F = F} {e = refl} g = xchg-dec g (muLay F) refl

    -- ★ step₀'s cases
    cases : StepCases
    cases = record
      { P         = Step
      ; s-shuffle = λ s → lift (sh-case s)
      ; s-xchg    = λ g → lift (xchg-case g)
      ; s-prim    = λ run inv kin b ag fσ → toAhead (land-fuse run inv b (λ pp → land-prim run inv b (λ pc → prim-code run inv kin b pc ag fσ pp (primDone? _))))
      ; s-opend   = λ p → halt-case p
      ; s-case₁   = lift (λ inv kin b ag → land-case₁ inv b (land-disp₁ inv b))
      ; s-case₂   = lift (λ inv kin b ag → land-case₂ inv b (land-disp₂ inv b))
      ; s-ecase₁  = λ q → lift (λ inv kin b ag → land-ecase₁ q inv b)
      ; s-ecase₂  = λ q → lift (λ inv kin b ag → land-ecase₂ q inv b)
      ; s-call    = lift (λ inv kin b ag → land-call arch
                       (λ a → o-arm a inv (proj₁ kin) b)
                       (λ ns na → land-flatOr (flatK? _) refl (λ nf → land-callT nf (λ p → o-fn p ns na) inv (proj₁ kin) b) inv (proj₁ kin) b)
                       inv (proj₁ kin) b)
      ; s-ret     = lift (λ inv kin b ag → land-ret inv b)
      ; s-reti    = lift (λ inv kin b ag → land-reti inv b)
      ; s-loop    = lift (λ inv kin b ag → loop-dec inv b _ refl)
      ; s-icall   = lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.OneShotCall.LI.land-icall fmt ans bw {FS} ds f ldConst fr wordOf Pv o-tfn inv b)
      ; s-oncify  = lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.Oncify.LO.land-oncify fmt ans bw {FS} ds f ldConst fr wordOf Pv inv b)
      ; s-icallω  = λ q → lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.ManyUseCall.LW.land-icallω fmt ans bw {FS} ds f ldConst fr wordOf Pv o-tfn (proj₁ (proj₁ kin)) q inv b)
      ; s-iobs    = lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.Observation.LO.land-iobs fmt ans bw {FS} ds f ldConst fr wordOf Pv o-tfn inv b)
      ; s-ccopy   = λ q → lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.CellCopy.LC.land-ccopy fmt ans bw {FS} ds f ldConst fr wordOf Pv o-tfn q inv b)
      ; s-ncopy   = λ q → lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.NuCopy.LN.land-ncopy fmt ans bw {FS} ds f ldConst fr wordOf Pv o-tfn q inv b)
      ; s-lcopy   = λ q → lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.ListCopy.LL.land-lcopy fmt ans bw {FS} ds f ldConst fr wordOf Pv q inv b)
      ; s-cfree   = lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.CellFree.LF.land-cfree fmt ans bw {FS} ds f ldConst fr wordOf Pv o-tfn inv b)
      ; s-nfree   = lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.NuFree.LN.land-nfree fmt ans bw {FS} ds f ldConst fr wordOf Pv o-tfn inv b)
      ; s-open1   = (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b)))
      ; s-nopen   = (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b)))
      ; s-reclose = λ q → lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.Reclose.LR.land-reclose fmt ans bw {FS} ds f ldConst fr wordOf Pv q inv b)
      ; s-recloseν = λ q → lift (λ inv kin b ag → Once.LinCore.VCode.Sim.Land.Reclose.LR.land-recloseν fmt ans bw {FS} ds f ldConst fr wordOf Pv q inv b)
      ; s-fopen   = (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b)))
      ; s-fopenν  = (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b))) }

    -- ★★ the base simulation
    baseSim : BaseSim
    baseSim = record
      { start₀     = start-base m₀ o-run₀ o-fs₀
      ; start-log₀ = o-start-log
      ; start-fit₀ = start-fit (rootFun r-main) (o-fit (rootFun r-main))
      ; prog-fit₀  = fit-all o-fit Pv
      ; step₀      = λ st inv kin b ag fσ → step-elim cases st inv kin b ag fσ
      ; end-out₀   = end-out
      ; no-halted₀ = no-halted₀ }

    -- ★★ the lowering's run, as LayerSim takes it
    vlowered : Once.LinCore.VCode.Layers.VLowered fmt ans bw {FS} ldConst fr ds f (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) []
    vlowered = Whole.vlowered {P = Pv} {v₀ = v₀} (aheadSim baseSim)

    -- ★★ (D744) with the residue's traces, as the windowed emission takes it
    vloweredT : Once.LinCore.VCode.Trace.LoweredWithTrace.T.VLoweredT fmt ans bw {FS} ldConst fr ds f (Once.LinCore.Events.BudgetSound.W.Wι fmt ans bw ι) []
    vloweredT = Once.LinCore.VCode.Trace.LoweredWithTrace.VT.vloweredT fmt ans bw {FS} ds f ldConst fr wordOf ι
                  (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
                  (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) {P = Pv} {v₀ = v₀} (aheadSim baseSim)
