-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.AheadSimulation (was `VRunAhead`, T4b) — plan 0.159 R2b (D684): ★ THE MACHINE AHEAD OF
-- THE IMAGE, as a simulation. A base relation whose step may run a block
-- whole on the machine (the sum fold's loop) and hold the image's predicted
-- path to where they meet again (`AheadR`) is a `VCode.Sim.Contract.VStepSim`: along the
-- path the image steps alone (N = 0, nothing shown, `VCode.Sim.AheadRun.ahead-step`),
-- each loop entry paid from the credit the block's run left (D679).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
open import Data.Nat.Properties using (+-assoc; ≤-reflexive)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; Interp)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Data.Nat

module Once.LinCore.VCode.Sim.AheadSimulation
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where


open import Once.LinCore.Core.Syntax fmt using (Sig; sdom; scod; ⌜_⌝; toF; LTm; One; Defs)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; OpPath; ios; halted)
open import Once.LinCore.Core.Values fmt bw using (MV; mvF; Trace)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; Cfg; start)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; halted; end)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; _⟫_; loops; isLoop)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI)
open import Once.LinCore.Events.Total fmt ans bw using (WTr)
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree; evsOf; ioEvent)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; module In; module Program)
open import Once.LinCore.Image.UniverseRun fmt ans bw using (module Keep)
open Univ using (ops)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Trace.Residue
module BudgetSound = Once.LinCore.Events.BudgetSound fmt ans bw
open import Once.LinCore.Image.NoHalt fmt ans bw using (NoHalt; gives-nh; op-elim)
open import Once.LinCore.Events.RunLog fmt ans bw using (log-join; log-halt)
open import Once.LinCore.Apex.Lowered fmt ans bw using (mainᴵ)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrls)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)

open import Once.LinCore.VCode.Sim.Contract fmt ans bw using (module VR)
open import Once.LinCore.VCode.Sim.AheadRun fmt ans bw using (ahead-step; path-nh)

module VA {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ι : Interp)
          (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀) → WTr (BudgetSound.W.Wι ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpVal {FS} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
          (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ ops (Program.U ds f)
                → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted) → WTr (BudgetSound.W.Wι ι) L tp L′
                → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {FS} fs) ≡ L
                → Agree.OpHalt {FS} (Program.U ds f) wordOf s x (evsOf tp) fs) where
  open BudgetSound.W ι using (Wι; answered; wtr-split; wtr-weave; op-ret-run; WTrIo; to-io)
  open Agree {FS} (Program.U ds f) wordOf using (PrimOk; Agrees; OpVal; OpHalt; StepCase; sc-prim; sc-opend; sc-quiet; step-case)
  open In (Program.U ds f) using (PrimIn; CIn; IIn)
  open Keep (Program.U ds f) using (RIn; MIn; module Steps)
  open Steps (Program.blocks-in ds f) (Program.ncty ds f) using (keep)

  open FlatMachine {FS} using (FlatState; module FlatState; mkFlatFull)
  open FlatState using (floc)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; module VState; stepS; stepsS)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (module Mem)

  open VR {FS} ds f ldConst fr wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′})
           (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) using (lo; flatOf; AgAt; KIn; T₀; VHalt; VStepSim; TrP)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (FitS; FitF)

  ----------------------------------------------------------------------
  -- ★ THE MACHINE AHEAD (D684): a base relation whose step may run a
  -- block whole on the machine (the sum fold's loop) and hold the image's
  -- predicted path to where they meet again; along it the image steps alone
  -- (N = 0, nothing shown, `VCode.Sim.AheadRun.ahead-step`), each loop entry paid from
  -- the credit the block's run left (D679)
  ----------------------------------------------------------------------

  module Ahead {P : VProg} {v₀ : VState}
    (R₀ : ∀ {sh U′} → Codeᴵ sh U′ → Ret U′ T₀ → Cfg sh → ℕ → VState → ℕ → Set) where
    open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-0)

    -- the image on its predicted io-free path to a base-related point; the credit, the path's entries
    -- and the base's
    record AheadR {sh U′} (c : Codeᴵ sh U′) (r : Ret U′ T₀) (m : Cfg sh) (n : ℕ) (σ : VState) (k : ℕ) : Set where
      constructor ahead
      field
        {sh* U*} : Sh
        {c*}     : Codeᴵ sh* U*
        {r*}     : Ret U* T₀
        {m*}     : Cfg sh*
        {n* k₀}  : ℕ
        {mt}     : Trace
        path : StepsI c r m n mt c* r* m* n*
        nio  : ios mt ≡ []
        base : R₀ c* r* m* n* σ k₀
        cred : k ≡ loops path + k₀

    -- the base relation's own obligations; its step may land ahead
    record BaseSim : Set₁ where
      field
        start₀     : R₀ (mainᴵ ds f) []ʳ start 1 v₀ 1
        start-log₀ : LocState.ev-log (lo v₀) ≡ []
        start-nf₀  : LocState.faulted (lo v₀) ≡ false
        runs₀      : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n σ k} → R₀ c r m n σ k → LocState.halted (lo σ) ≡ false
        start-fit₀ : FitS v₀
        prog-fit₀  : All FitF P
        step₀ : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ h σ k}
              → (st : StepI c r m n t c′ r′ m′ n′) → InvI m r n h → KIn c r m → R₀ c r m n σ k → AgAt st σ → FitS σ
              → Σ ℕ λ N → Σ ℕ λ k′ → (AheadR c′ r′ m′ n′ (stepsS P N σ) k′ ⊎ VHalt P c′ σ N)
                  × LocState.ev-log (lo (stepsS P N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t
                  × isLoop st + k′ ≤ vctrls {FS} ldConst fr P N σ + k
                  -- ★ (D744) the residue along the machine's `N` steps
                  × TrP P N σ
        end-out₀ : ∀ {m n σ k} → R₀ (end {sh = T₀}) []ʳ m n σ k
                 → Σ ℕ λ N → LocState.halted (lo (stepsS P N σ)) ≡ true
                     × ending (lo (stepsS P N σ)) ≡ (true , LocState.faulted (lo σ))
                     × LocState.ev-log (lo (stepsS P N σ)) ≡ LocState.ev-log (lo σ)
                     × LocState.halted (lo σ) ≡ false
                     × TrP P N σ
        no-halted₀ : ∀ {sh U′} {r : Ret U′ T₀} {m n σ k} → R₀ (halted {sh} {U′}) r m n σ k → ⊥

    private
      end-stuck : ∀ {sh′ U″} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′}
                → StepI (end {sh = T₀}) []ʳ m n t c′ r′ m′ n′ → ⊥
      end-stuck ()

    -- ★★ a base simulation, with the machine allowed ahead, is a simulation
    aheadSim : BaseSim → VStepSim P v₀
    aheadSim B = record
      { R = AheadR
      ; start-rel = ahead done refl start₀ refl
      ; start-log = start-log₀
      ; start-nf = start-nf₀
      ; runs = λ { (ahead _ _ b _) → runs₀ b }
      ; start-fit = start-fit₀
      ; prog-fit = prog-fit₀
      ; step = stepA
      ; end-out = endA
      ; no-halted = λ { (ahead path _ b _) → path-nh path (nh-of b) refl } }
      where
        open BaseSim B

        nh-of : ∀ {sh U′} {c : Codeᴵ sh U′} {r m n σ k} → R₀ c r m n σ k → c ≡ halted → ⊥
        nh-of b refl = no-halted₀ b

        stepA : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ h σ k}
              → (st : StepI c r m n t c′ r′ m′ n′) → InvI m r n h → KIn c r m → AheadR c r m n σ k → AgAt st σ → FitS σ
              → Σ ℕ λ N → Σ ℕ λ k′ → (AheadR c′ r′ m′ n′ (stepsS P N σ) k′ ⊎ VHalt P c′ σ N)
                  × LocState.ev-log (lo (stepsS P N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t
                  × isLoop st + k′ ≤ vctrls {FS} ldConst fr P N σ + k
                  × TrP P N σ
        stepA st inv K (ahead done _ b refl) ag fσ = step₀ st inv K b ag fσ
        stepA {t = t} {σ = σ} st inv K (ahead {k₀ = k₀} (st₀ ⟫ rest) e b refl) ag _ =
          let (rest′ , ll , e₂ , et) = ahead-step (Program.U ds f) (proj₁ K) st₀ rest e (nh-of b) st
          in 0 , loops rest′ + k₀ , inj₁ (ahead rest′ e₂ b refl)
             , sym (trans (cong (λ z → LocState.ev-log (lo σ) ++ map ioEvent z) et) (++-identityʳ _))
             , ≤-reflexive (trans (cong (λ z → isLoop st + (z + k₀)) ll) (sym (+-assoc (isLoop st₀) (loops rest) k₀)))
             , tr-0 {σ}

        endA : ∀ {m n σ k} → AheadR (end {sh = T₀}) []ʳ m n σ k
             → Σ ℕ λ N → LocState.halted (lo (stepsS P N σ)) ≡ true
                 × ending (lo (stepsS P N σ)) ≡ (true , LocState.faulted (lo σ))
                 × LocState.ev-log (lo (stepsS P N σ)) ≡ LocState.ev-log (lo σ)
                 × LocState.halted (lo σ) ≡ false
                 × TrP P N σ
        endA (ahead done _ b refl)       = end-out₀ b
        endA (ahead (st ⟫ _) _ _ _)      = ⊥-elim (end-stuck st)

