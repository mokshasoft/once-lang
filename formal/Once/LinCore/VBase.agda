-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VBase — plan 0.159 R2b (D706/D707): ★ THE BASE SIMULATION'S
-- ASSEMBLY. The relation is `VBaseR.BaseR`; each step case lands in a light
-- record (`VBaseR.BR.L.Land`, made in its own module: `VBaseS` shuffles,
-- `VBaseSum` the fold call); here a landing becomes `BaseSim.step₀`'s
-- result (`toAhead`), the one place the simulation module is applied.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; z≤n)
open import Data.Nat.Properties using (≤-refl)
import Data.Nat
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; Interp)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VBase
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Sig; sdom; scod; ⌜_⌝; toF; _⊕t_; _⊗t_; Fn; many; once; Nu; Coalg; LoopL; copyPick)
open import Once.LinCore.CoreOpt fmt using (sumFold?)
open import Once.LinCore.NbEPLinCore fmt ans using (opF)
open import Once.LinCore.Image fmt bw using (Codeᴵ; Insᴵ; end; _⨾_; case; ecase; halted; loop; call; kfold; bsig; Key; BSig; _⊳_;
  prim; eout; eoutq)
open BSig using (top; dom; cod)
open import Once.LinCore.ImageRun fmt ans bw using (Ret; StepI; Shuffle; Xchg; []ʳ; sh-eout; sh-eoutq; sh-openω; sh-copen; sh-copenν)
open import Once.LinCore.Lowered fmt ans bw using (mainᴵ)
open import Once.LinCore.VStepElim fmt ans bw using (StepCases; step-elim)
open import Once.LinCore.VBaseCall fmt ans bw using (NotSum)
open import Once.LinCore.VBaseS fmt ans bw using (plumb?; NpCases; np-elim)
import Once.LinCore.VBaseS
import Once.LinCore.VBaseSum
import Once.LinCore.VBaseP
import Once.LinCore.VBaseO
import Once.LinCore.VStepXchg
import Once.LinCore.VStepPrimD
import Once.LinCore.VLoad
open import Once.LinCore.VPrimDone fmt bw using (PrimDone; primDone?)
import Once.LinCore.VBaseC
import Once.LinCore.VBaseE
import Once.LinCore.VStepLoop
import Once.LinCore.VStepDisp
import Once.LinCore.VStepRet
import Once.LinCore.VStepCallB
import Once.LinCore.VStepSum
open import Once.LinCore.ImageSim fmt ans bw using (loops; isLoop; done)
open import Once.LinCore.Code fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; Cfg; Sh; see; start)
open import Once.LinCore.Keys fmt bw using (allK; univ; Univ; module Univ; module In; module Program; module ProgramW)
open import Once.LinCore.Values fmt bw using (MV; mbase; mvF; mone; minl; minr; mfn; mnu; mmu; mpair; Lam)
open import Once.LinCore.Events fmt ans bw using (er; OpPath; halted; Run; gives)
open import Once.LinCore.HeldI fmt ans bw using (InvH; InvI; module InvI)
open import Once.LinCore.VShuffle fmt ans bw using (Plumb)
open import Once.LinCore.Events fmt ans bw using (ios)
open import Once.LinCore.Total fmt ans bw using (WTr)
open import Once.LinCore.StepOp fmt ans bw using (module Agree; evsOf; ioEvent)
open import Once.LinCore.VCode fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VLower fmt bw using (module Lowering; cellW; MuLay; muLay; lay-cell; lay-null)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.SumFoldRun fmt ans bw using (LIST)
open import Once.LinCore.VOff fmt ans bw using (Inj)
open import Once.CCC.Label using (e-fn)
import Once.LinCore.BudgetSound
import Once.LinCore.VRel
import Once.LinCore.VBaseR
open import Once.LinCore.VBaseR fmt ans bw using (HFree; hf-nh)
import Once.LinCore.VRun
import Once.LinCore.VRunAhead
import Once.LinCore.VFit
import Once.LinCore.VHaltOp
open import Data.List.Relation.Unary.All using (All)
import Once.LinCore.Lower
import Once.LinCore.LayerSim
import Once.LinCore.Keys

------------------------------------------------------------------------
-- ★ THE ASSEMBLY
------------------------------------------------------------------------

module BB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ι : Interp)
          (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀) → WTr (Once.LinCore.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpVal {FS} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
          (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted) → WTr (Once.LinCore.BudgetSound.W.Wι fmt ans bw ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpHalt {FS} (Program.U ds f) wordOf s x (evsOf tp) fs)
          (Pv : List (VFun ℕ)) (m₀ : Step.Mem {FS} {ℕ} Data.Nat._≟_ ldConst)
          (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A)
                  (p : (bsig (just E) (μt F) A , kfold ds′ F alg) ∈ allK (univ ds f)) {r}
              → sumFold? F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                ≡ just (Lowering.sumFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)) where
  open In (Program.U ds f) using (CIn)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameOK; rootFun; r-blk; r-main)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; stepsS)
  open Once.LinCore.VBaseE.EB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (end-out; vstart; start-base)

  -- (D721) the start: main's function at its entry over the memory `m₀`
  v₀ : VState
  v₀ = vstart m₀
  open Once.LinCore.VRun.VR fmt ans bw {FS} ds f ldConst fr wordOf ι
         (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
         (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (lo; VHalt; flatOf; AgAt; KIn; module Whole)
  open Once.LinCore.VFit.F fmt bw {FS} ldConst fr using (FitS; FitF; Made; made-fit; all-fit; start-fit)
  open Agree {FS} (Program.U ds f) wordOf using (Agrees)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; land)
  open Once.LinCore.VRunAhead.VA fmt ans bw {FS} ds f ldConst fr wordOf ι
         (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
         (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (module Ahead)
  open Ahead {P = Pv} {v₀ = v₀} BaseR using (AheadR; ahead; BaseSim; aheadSim)
  open Once.LinCore.VBaseR.BR fmt ans bw {FS} ds f ldConst fr wordOf using (no-halted₀)
  open Once.LinCore.VBaseS.SB fmt ans bw {FS} ds f ldConst fr wordOf using (module LS)
  open LS Pv using (land-shuffle)
  open Once.LinCore.VBaseP.PB fmt ans bw {FS} ds f ldConst fr wordOf using (PrimCode; module LP)
  open LP Pv using (land-prim)
  open Once.LinCore.VBaseO.OB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-eout-any; land-eoutq-any)
  open Once.LinCore.VStepXchg.SX fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-xchg-cell)
  open Once.LinCore.VStepPrimD.SP fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-done)
  open Once.LinCore.VLoad.L fmt ans bw {FS} (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VBaseC.CB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (Disp; land-case₁; land-case₂; land-ecase₁; land-ecase₂)
  open Once.LinCore.VStepLoop.SL fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-loop; land-reti; land-disp₂)
  open Once.LinCore.VStepDisp.SD fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-disp₁)
  open Once.LinCore.VStepRet.SR fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-ret)
  open Once.LinCore.VStepCallB.SB fmt ans bw {FS} ds f ldConst fr wordOf Pv using (land-callB)
  open Once.LinCore.VStepSum.SS fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (SumArch)
  open Once.LinCore.VBaseSum.SM fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (land-call)

  -- ★ a case's landing, as `BaseSim.step₀` gives it
  toAhead : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ σ k}
            {st : StepI c r m n t c′ r′ m′ n′}
          → Land st σ k
          → Σ ℕ λ N → Σ ℕ λ k′ → (AheadR c′ r′ m′ n′ (stepsS Pv N σ) k′ ⊎ VHalt Pv c′ σ N)
              × LocState.ev-log (lo (stepsS Pv N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t
              × isLoop st + k′ ≤ Once.LinCore.LayerSim.vctrls fmt ans bw {FS} ldConst fr Pv N σ + k
  toAhead (land N k′ path nio b cred log bound) = N , k′ , inj₁ (ahead path nio b cred) , log , bound

  ----------------------------------------------------------------------
  -- ★★ THE TARGET (D710): step₀ by the one split of a step
  -- (`VStepElim.step-elim`), each case landed here or owed (`Owed`: the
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
        × isLoop st + k′ ≤ Once.LinCore.LayerSim.vctrls fmt ans bw {FS} ldConst fr Pv N σ + k

  lift : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n : ℕ} {t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀}
           {m′ : Cfg sh′} {n′ : ℕ} {st : StepI c r m n t c′ r′ m′ n′} → Case st → Step st
  lift o {σ = σ} inv kin b ag _ = toAhead (o inv kin b (ag (flatOf σ) refl))

  -- ★ the cases owed
  record Owed : Set₁ where
    field
      arch : SumArch
      -- (D732) the instance's literal load writes the literal's word (`MachineLit.ld` is the flat machine's)
      o-lit : LitOK
      o-run₀      : LocState.halted (lo v₀) ≡ false
      -- (D722) the start's reservation is main's frame
      o-fs₀       : FrameOK v₀
      o-start-log : LocState.ev-log (lo v₀) ≡ []
      -- (D736/D541) the sizing gives each function at least its own reservation, and the program's
      -- functions are the lowering's (`mkFun`: the reservation their code's need), so the frame covers the code
      o-fr        : ∀ g → VFun.frame g ≤ fr g
      o-made      : All Made Pv
      o-prim-code : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T₀} {es v w os n n′ t}
                      (run : Run ds′ g mone v n (gives w n′) t) {h σ k₀}
                  → InvI (es ∥ v ∷ˢ os) r n h → KIn (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os)
                  → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → PrimCode b
                  → AgAt (StepI.i-prim {k = k} {r = r} {es = es} {os = os} run) σ → FitS σ
                  → ¬ PrimDone g
                  → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} run) σ k₀
      -- (D724) a key no recognised sum fold's: the functions hold its block's own lowering under its index's name
      o-fn : ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK (univ ds f)) → NotSum κ
           → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p))
      -- an exchange of a null-laid μ (a cell's: VStepXchg, D726)
      o-xchg-null : ∀ {Es F S U} {k : Codeᴵ (Es ∣ μt F ∷ LF∙ F (μt F) ∷ S) U} {r : Ret U T₀} {es}
                      {x x′ : MV (μt F)} {a a′ : MV (LF∙ F (μt F))} {os n}
                  → muLay F ≡ lay-null → (g : Xchg refl x a x′ a′) → Case (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g)
      -- a case at a loop's dispatch
      o-icall : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T₀} {es : Slots Es} {i}
                {lam : Lam once g X A B} {x a} {os : Stk S} {n}
            → Case (StepI.i-icall {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n})
      o-oncify : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) U} {r : Ret U T₀} {es : Slots Es} {i}
                 {lam : Lam many g X A B} {x a} {os : Stk S} {n}
             → Case (StepI.i-oncify {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n})
      o-icallω : ∀ {Es g X A B S U} {k : Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) U} {r : Ret U T₀}
                 {lam : Lam many g X A B} {i x} {es : Slots (Fn many g A B ∷ Es)} {a} {os : Stk S} {n}
             → (q : see es ≡ mfn i lam x) → Case (StepI.i-icallω {k = k} {r = r} {es = es} {a = a} {os = os} {n = n} q)
      o-iobs : ∀ {Γ} {ds : Defs Γ} {Es F S S′ U} {k : Codeᴵ (Es ∣ LF∙ F (Nu F) ∷ S′) U} {r : Ret U T₀} {es : Slots Es} {i}
               {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
           → Case (StepI.i-iobs {ds = ds} {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})
      o-ccopy : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U T₀}
                {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S} {n}
            → (q : see es ≡ mfn i lam x) → Case (StepI.i-ccopy {k = k} {r = r} {es = es} {os = os} {n = n} q)
      o-ncopy : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U T₀} {i} {p : MV (Coalg F S ⊗t S)}
                {es : Slots (Nu F ∷ Es)} {os : Stk S′} {n}
            → (q : see es ≡ mnu i p) → Case (StepI.i-ncopy {k = k} {r = r} {es = es} {os = os} {n = n} q)
      o-lcopy : ∀ {Es F S U} {l : LoopL F} {k : Codeᴵ (μt F ∷ Es ∣ μt F ∷ S) U} {r : Ret U T₀}
                {es : Slots (μt F ∷ Es)} {os : Stk S} {n}
            → (q : copyPick F ≡ just l) → Case (StepI.i-lcopy {k = k} {r = r} {es = es} {os = os} {n = n} q)
      o-cfree : ∀ {Es kd g X A B S U} {c : Codeᴵ (Es ∣ One ∷ S) U} {r : Ret U T₀} {es : Slots Es} {i}
                {lam : Lam kd g X A B} {x : MV X} {os : Stk S} {n}
            → Case (StepI.i-cfree {c = c} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n})
      o-nfree : ∀ {Es F S S′ U} {c : Codeᴵ (Es ∣ One ∷ S′) U} {r : Ret U T₀} {es : Slots Es} {i}
                {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
            → Case (StepI.i-nfree {c = c} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})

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

    sh-case : ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} (s : Shuffle i m m′ t) → ShQ s
    sh-case s = sh-dec s (plumb? s)
      where
        sh-dec : ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} (s : Shuffle i m m′ t) → Plumb i ⊎ (Plumb i → ⊥) → ShQ s
        sh-dec s (inj₁ pl) inv kin b ag = land-shuffle s pl inv b
        sh-dec s (inj₂ np) = np-elim reads s np

    -- a prim's code: proved (VPrimDone: a node in a tagged cell D730, a sum D731), else owed
    prim-code : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U T₀} {es v w os n n′ t}
                  (run : Run ds′ g mone v n (gives w n′) t) {h σ k₀}
              → InvI (es ∥ v ∷ˢ os) r n h → KIn (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os)
              → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀) → PrimCode b
              → AgAt (StepI.i-prim {k = k} {r = r} {es = es} {os = os} run) σ → FitS σ
              → Dec (PrimDone g)
              → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} run) σ k₀
    prim-code run inv kin b pc ag fσ (yes c) = land-done o-lit c run ag fσ inv b
    prim-code run inv kin b pc ag fσ (no nc) = o-prim-code run inv kin b pc ag fσ nc

    -- (D738) an op whose block halts: the machine's one step halts it, the contract's events logged (VHaltOp)
    halt-case : ∀ {Δ} {ds′ : Defs Δ} {Es} {s : Sig} {S U} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U} {r : Ret U T₀} {es}
                  {x : MV ⌜ sdom s ⌝} {os n t}
              → (p : OpPath (opF s (toF (sdom s) (er x))) t (inj₂ halted))
              → Step (StepI.i-opend {ds = ds′} {s = s} {k = k} {r = r} {es = es} {x = x} {os = os} {n = n} p)
    halt-case p {k = k} inv kin (base V _ _ _ fok) ag fσ =
      1 , k , inj₂ (refl , proj₁ H , 0 , VRelated.v-run V , proj₁ (proj₂ H)) , proj₂ (proj₂ H) , Data.Nat.Properties.m≤n+m k _
      where H = Once.LinCore.VHaltOp.HO.halt-step fmt ans bw {FS} ds f ldConst fr wordOf Pv V fσ fok ag

    -- the exchange, by the node's layout
    xchg-dec : ∀ {Es F S U} {k : Codeᴵ (Es ∣ μt F ∷ LF∙ F (μt F) ∷ S) U} {r : Ret U T₀} {es}
                 {x x′ : MV (μt F)} {a a′ : MV (LF∙ F (μt F))} {os n}
             → (g : Xchg refl x a x′ a′) → (l : MuLay) → muLay F ≡ l → Case (StepI.i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g)
    xchg-dec g lay-cell q inv kin b ag = land-xchg-cell q g inv b
    xchg-dec g lay-null q = o-xchg-null q g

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
      ; s-prim    = λ run inv kin b ag fσ → toAhead (land-prim run inv b (λ pc → prim-code run inv kin b pc ag fσ (primDone? _)))
      ; s-opend   = λ p → halt-case p
      ; s-case₁   = lift (λ inv kin b ag → land-case₁ inv b (land-disp₁ inv b))
      ; s-case₂   = lift (λ inv kin b ag → land-case₂ inv b (land-disp₂ inv b))
      ; s-ecase₁  = λ q → lift (λ inv kin b ag → land-ecase₁ q inv b)
      ; s-ecase₂  = λ q → lift (λ inv kin b ag → land-ecase₂ q inv b)
      ; s-call    = lift (λ inv kin b ag → land-call arch (λ ns → land-callB (λ p → o-fn p ns) inv b) inv (proj₁ kin) b)
      ; s-ret     = lift (λ inv kin b ag → land-ret inv b)
      ; s-reti    = lift (λ inv kin b ag → land-reti inv b)
      ; s-loop    = lift (λ inv kin b ag → land-loop inv b)
      ; s-icall   = lift o-icall
      ; s-oncify  = lift o-oncify
      ; s-icallω  = λ q → lift (o-icallω q)
      ; s-iobs    = lift o-iobs
      ; s-ccopy   = λ q → lift (o-ccopy q)
      ; s-ncopy   = λ q → lift (o-ncopy q)
      ; s-lcopy   = λ q → lift (o-lcopy q)
      ; s-cfree   = lift o-cfree
      ; s-nfree   = lift o-nfree
      ; s-open1   = (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b)))
      ; s-nopen   = (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b)))
      ; s-reclose = λ q → (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b)))
      ; s-recloseν = λ q → (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b)))
      ; s-fopen   = (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b)))
      ; s-fopenν  = (λ inv kin b ag _ → ⊥-elim (proj₁ (BaseR.hf b))) }

    -- ★★ the base simulation
    baseSim : BaseSim
    baseSim = record
      { start₀     = start-base m₀ o-run₀ o-fs₀
      ; start-log₀ = o-start-log
      ; start-fit₀ = start-fit (rootFun r-main) (made-fit (rootFun r-main) refl (o-fr (rootFun r-main)))
      ; prog-fit₀  = all-fit Pv o-made o-fr
      ; step₀      = λ st inv kin b ag fσ → step-elim cases st inv kin b ag fσ
      ; end-out₀   = end-out
      ; no-halted₀ = no-halted₀ }

    -- ★★ the lowering's run, as LayerSim takes it
    vlowered : Once.LinCore.LayerSim.VLowered fmt ans bw {FS} ldConst fr ds f (Once.LinCore.BudgetSound.W.Wι fmt ans bw ι) []
    vlowered = Whole.vlowered {P = Pv} {v₀ = v₀} (aheadSim baseSim)
