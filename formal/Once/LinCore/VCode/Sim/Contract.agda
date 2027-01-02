-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Contract (was `VRun`, T4b) — plan 0.159 R2b (D611): ★ VLOWER'S SIMULATION, ITS
-- CONTRACT STATED AND ITS JOINT PROVED (top-down, as D541 did for the
-- emission: `VCode.Emit.StepSimulation.StepSim → EmitSim`).
--
-- `VStepSim P v₀`: a relation `R c r m n σ` between the image's
-- configurations and the VCode machine's states, from the start, with
-- what ONE image step owes: from a related state, in the machine's world
-- (`Agrees`, the flat contract of a sigop, read off the VCode memory as a
-- flat state: `flatOf`), some VCode steps land related (or halted), the
-- log grown by the step's events, a control step for each loop entry; at
-- main's `end` the machine leaves; no related state is at `halted`.
--
-- `VR.vlowered : VStepSim P v₀ → VLowered ds f Wι []`: the whole run, by
-- induction on the image's run, with the world's agreement along it
-- (`agrees-allV`: `AgreeRun`'s, over any relation that knows a prim is
-- the program's, `PrimAt`). The slot path's `AgreeRun.AR` is the same over
-- its `Related`; it goes with the slot path at R5.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
open import Data.Nat.Properties using (+-assoc; +-identityʳ; +-comm; +-monoʳ-≤; +-monoˡ-≤; ≤-trans; ≤-refl; ≤-reflexive; m≤m+n; *-identityˡ)
open import Data.Bool.Base using (true; false)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ; ++-assoc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (FFIAnswers; Interp; callEvent)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
import Data.Nat

module Once.LinCore.VCode.Sim.Contract
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; sdom; scod; ⌜_⌝; toF; LTm; One; Defs; lid; _∘l_; _⊗l_; ρl; ρl⁻; lul; lul⁻; lassoc; lassoc⁻; lswap; dup; drop; linl; linr; lcase; lzero; ldist; lIn; lOutμ; lcata; lclo; lapp; lend; blift; bcopy; llam; llamω; llamωᶜ; levω; lev; lunf; lout; lconst; lop; liter)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; OpPath; Run; gives; ios; ios-weave; halted)
open import Once.LinCore.Core.Values fmt bw using (MV; mvF; mone; Trace; alloc; free; peek; tmp; io; stp)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; Cfg; _∣_; start)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; halted; end; _⨾_; case; ecase)
open import Once.LinCore.Image.Run fmt ans bw using (halted-stuck; Ret; []ʳ; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; _⟫_; loops; isLoop)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; inv-stepI; start-invI)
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
open import Once.LinCore.Apex.Lowered fmt ans bw using (Final; f-end; f-halt; mainᴵ)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; vctrl; vctrls; VLowered; VEndLeft)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)

module VR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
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

  -- ★ D682: the keys invariant (the image stays inside the program's universe: code, returns, values),
  -- given to each step beside `InvI`, so a relation need not carry it
  KIn : ∀ {sh U′} → Codeᴵ sh U′ → Ret U′ (One ∷ [] ∣ One ∷ []) → Cfg sh → Set
  KIn c r m = CIn c × RIn r × MIn m
  open FlatMachine {FS} using (FlatState; module FlatState; mkFlatFull)
  open FlatState using (floc)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VProg; VState; module VState; stepS; stepsS)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (module Mem)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst fr using (FitS; FitF; fit-steps)

  -- ★ (D745) the residue's trace over a program's run (`VCode.Trace.Residue.VR.Tr`)
  TrP : VProg → ℕ → VState → Set
  TrP P = Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr P

  ----------------------------------------------------------------------
  -- 1. the VCode machine's memory as a flat state (what `Agrees` reads: the locals, the frames)
  ----------------------------------------------------------------------

  lo : VState → LocState FS
  lo = locOf {FS} ldConst fr

  flatOf : VState → FlatState
  flatOf σ = mkFlatFull (Mem.loc (VState.vmem σ)) (Mem.alloc (VState.vmem σ)) 0 []
                        (readReg (LocState.regs (Mem.loc (VState.vmem σ))) Output) nothing

  -- a prim of the image is the program's (an op's block, declared: `o-opend`'s premise)
  -- (D685: through the keys invariant's instruction fact, `IIn (prim ds′ g) = PrimIn ds′ g`, so the keys
  -- invariant gives it: `primAt`)
  PrimAt : ∀ {sh U′} → Codeᴵ sh U′ → Set
  PrimAt (i ⨾ k)     = IIn i
  PrimAt end         = ⊤
  PrimAt (case _ _)  = ⊤
  PrimAt (ecase _ _) = ⊤
  PrimAt halted      = ⊤

  primAt : ∀ {sh U′} (c : Codeᴵ sh U′) → CIn c → PrimAt c
  primAt (i ⨾ k) (ii , _) = ii
  primAt end _            = tt
  primAt (case _ _) _     = tt
  primAt (ecase _ _) _    = tt
  primAt halted _         = tt

  -- main's shape
  T₀ : Sh
  T₀ = One ∷ [] ∣ One ∷ []

  -- ★ (D736) the world's agreement at a step: at every flat state whose events are the machine's so far
  -- (the world answers by the history: a sigop's agreement is read where the sigop runs, after its
  -- buffer, not at the step's start)
  AgAt : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′}
       → StepI c r m n t c′ r′ m′ n′ → VState → Set
  AgAt st σ = ∀ fs → LocState.ev-log (floc fs) ≡ LocState.ev-log (lo σ) → Agrees st fs

  ----------------------------------------------------------------------
  -- 2. ★ THE CONTRACT: one image step, simulated
  ----------------------------------------------------------------------

  -- a halting landing, `N` steps from `σ`: the image halted, the machine too, by an op that left `left` as a
  -- running state `N₀` steps from `σ` had it
  VHalt : VProg → ∀ {sh U′} → Codeᴵ sh U′ → VState → ℕ → Set
  VHalt P c σ N = (c ≡ halted) × (LocState.halted (lo (stepsS P N σ)) ≡ true)
                  × Σ ℕ λ N₀ → (LocState.halted (lo (stepsS P N₀ σ)) ≡ false)
                      × ending (lo (stepsS P N σ)) ≡ ending (lo (stepsS P N₀ σ))

  record VStepSim (P : VProg) (v₀ : VState) : Set₁ where
    field
      -- ★ D680: the last index is a CREDIT: control steps the machine made ahead of the image's loop
      -- entries (a block it ran whole while the image follows its predicted path), spent one per entry
      R         : ∀ {sh U′} → Codeᴵ sh U′ → Ret U′ T₀ → Cfg sh → ℕ → VState → ℕ → Set
      -- (plan 0.159 B3) one round's credit at the start: a while's round pays at its test's `brt`, after it has started
      start-rel : R (mainᴵ ds f) []ʳ start 1 v₀ 1
      start-log : LocState.ev-log (lo v₀) ≡ []
      -- (4a, 3f) the machine has not faulted at the start, and runs at every related state
      start-nf  : LocState.faulted (lo v₀) ≡ false
      runs      : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n σ k} → R c r m n σ k → LocState.halted (lo σ) ≡ false
      -- ★ (D737) the frame covers the code: at the start, and in every function (so at every state)
      start-fit : FitS v₀
      prog-fit  : All FitF P
      -- ★ one image step, from a related state in the machine's world
      step : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ h σ k}
           → (st : StepI c r m n t c′ r′ m′ n′) → InvI m r n h → KIn c r m → R c r m n σ k → AgAt st σ → FitS σ
           → Σ ℕ λ N → Σ ℕ λ k′ → (R c′ r′ m′ n′ (stepsS P N σ) k′ ⊎ VHalt P c′ σ N)
               × LocState.ev-log (lo (stepsS P N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t
               × isLoop st + k′ ≤ vctrls {FS} ldConst fr P N σ + k
               -- ★ (D745) the residue along the machine's `N` steps
               × TrP P N σ
      -- ★ main's `end`, nothing to return to: the machine leaves, its log kept
      end-out : ∀ {m n σ k} → R (end {sh = T₀}) []ʳ m n σ k
              → Σ ℕ λ N → LocState.halted (lo (stepsS P N σ)) ≡ true
                  × ending (lo (stepsS P N σ)) ≡ (true , LocState.faulted (lo σ))
                  × LocState.ev-log (lo (stepsS P N σ)) ≡ LocState.ev-log (lo σ)
                  × LocState.halted (lo σ) ≡ false
                  × TrP P N σ
      -- ★ no related state is at `halted`
      no-halted : ∀ {sh U′} {r : Ret U′ T₀} {m n σ k} → R (halted {sh} {U′}) r m n σ k → ⊥

  ----------------------------------------------------------------------
  -- 3. the world's agreement along an image run (`AgreeRun`'s, over `PrimAt`)
  ----------------------------------------------------------------------

  -- a trace with no halt: the history after it is the history and its events
  wtr-hist : ∀ {L L₁} t → WTr Wι L t L₁ → NoHalt t → L₁ ≡ L ++ evsOf t
  wtr-hist {L} []             refl _  = sym (++-identityʳ L)
  wtr-hist (alloc _ ∷ t)      w    nh = wtr-hist t w nh
  wtr-hist (free _ ∷ t)       w    nh = wtr-hist t w nh
  wtr-hist (peek _ ∷ t)       w    nh = wtr-hist t w nh
  wtr-hist (tmp _ ∷ t)        w    nh = wtr-hist t w nh
  wtr-hist {L} (io o a y ∷ t) (h₁ , e , w) (_ ∷ nh) = at (answered e)
    where
      at : _ → _
      at (ca , refl) = trans (wtr-hist t w nh) (++-assoc L (callEvent o a ∷ []) (evsOf t))
  wtr-hist (stp _ _ ∷ t)      w    (() ∷ _)

  -- an op's run: its contract path, the machine's agreement, the history after
  prim-op : ∀ {Γ′} {ds′ : Defs Γ′} {s : Sig} {x : MV ⌜ sdom s ⌝} {y n n′ t L L₁}
          → Run ds′ (lop s) mone x n (gives y n′) t → WTr Wι L t L₁
          → (∀ fs → LocState.ev-log (floc fs) ≡ L → OpVal s x y (evsOf t) fs) × (L₁ ≡ L ++ evsOf t)
  prim-op {s = s} {x = x} run w = op-elim Goal
      (λ p w → (λ fs lg → o-op {s = s} {x = x} p w fs lg) , proj₂ (op-ret-run p w))
      (λ {y} {t = t} {t′ = t′} r ih wv _ {L} w →
         let (A , H) = ih (wtr-weave wv w)
             e = cong (map ioEvent) (sym (ios-weave wv))
         in (λ fs lg → subst (λ E → OpVal s x y E fs) e (A fs lg)) , trans H (cong (L ++_) e))
      run w
    where
      Goal : MV ⌜ scod s ⌝ → ℕ → ℕ → Trace → Set
      Goal y n n′ t = ∀ {L L₁} → WTr Wι L t L₁ → (∀ fs → LocState.ev-log (floc fs) ≡ L → OpVal s x y (evsOf t) fs) × (L₁ ≡ L ++ evsOf t)

  private
    quiet : ∀ {L L₁ : List SigOpEvent} → L₁ ≡ L → L₁ ≡ L ++ []
    quiet {L} w = trans w (sym (++-identityʳ L))

  module _ {T : Sh} where
    -- the machine's world agrees at every step of a run (D448: an answer depends on the history)
    AgreesAllV : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′}
               → List SigOpEvent → StepsI c r m n t c′ r′ m′ n′ → Set
    AgreesAllV L done = ⊤
    AgreesAllV L (_⟫_ {c = c} {t₁ = t₁} st rest) =
      (∀ fs → PrimAt c → LocState.ev-log (floc fs) ≡ L → Agrees st fs) × AgreesAllV (L ++ evsOf t₁) rest

    private
      prim-ok : ∀ {Γ′} {ds′ : Defs Γ′} {A B} {g : LTm Γ′ A B} {v w n n′ t}
                (run : Run ds′ g mone v n (gives w n′) t) {L L₁} → WTr Wι L t L₁
              → ∀ fs → LocState.ev-log (floc fs) ≡ L → PrimOk g v w t fs
      prim-ok {g = lop s} run w fs lg = proj₁ (prim-op run w) fs lg
      prim-ok {g = lid} _ _ _ _ = tt
      prim-ok {g = _ ∘l _} _ _ _ _ = tt
      prim-ok {g = _ ⊗l _} _ _ _ _ = tt
      prim-ok {g = ρl} _ _ _ _ = tt
      prim-ok {g = ρl⁻} _ _ _ _ = tt
      prim-ok {g = lul} _ _ _ _ = tt
      prim-ok {g = lul⁻} _ _ _ _ = tt
      prim-ok {g = lassoc} _ _ _ _ = tt
      prim-ok {g = lassoc⁻} _ _ _ _ = tt
      prim-ok {g = lswap} _ _ _ _ = tt
      prim-ok {g = ldist} _ _ _ _ = tt
      prim-ok {g = dup} _ _ _ _ = tt
      prim-ok {g = drop} _ _ _ _ = tt
      prim-ok {g = linl} _ _ _ _ = tt
      prim-ok {g = linr} _ _ _ _ = tt
      prim-ok {g = lcase _ _} _ _ _ _ = tt
      prim-ok {g = lzero} _ _ _ _ = tt
      prim-ok {g = lIn} _ _ _ _ = tt
      prim-ok {g = lOutμ} _ _ _ _ = tt
      prim-ok {g = lcata _ _ _} _ _ _ _ = tt
      prim-ok {g = lclo _ _} _ _ _ _ = tt
      prim-ok {g = lapp _} _ _ _ _ = tt
      prim-ok {g = lend _} _ _ _ _ = tt
      prim-ok {g = blift _} _ _ _ _ = tt
      prim-ok {g = bcopy} _ _ _ _ = tt
      prim-ok {g = llam _ _} _ _ _ _ = tt
      prim-ok {g = llamω _ _} _ _ _ _ = tt
      prim-ok {g = llamωᶜ _ _} _ _ _ _ = tt
      prim-ok {g = lev} _ _ _ _ = tt
      prim-ok {g = levω} _ _ _ _ = tt
      prim-ok {g = lunf} _ _ _ _ = tt
      prim-ok {g = lout} _ _ _ _ = tt
      prim-ok {g = lconst _} _ _ _ _ = tt
      prim-ok {g = liter _ _} _ _ _ _ = tt

      quiet-io : ∀ {L L₁} t → ios t ≡ [] → WTr Wι L t L₁ → L₁ ≡ L ++ evsOf t
      quiet-io {L} t q w = trans (quiet (subst (λ p → WTrIo L p _) q (to-io t w))) (cong (λ p → L ++ map ioEvent p) (sym q))

      by-case : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′}
                {st : StepI c r m n t c′ r′ m′ n′} → StepCase st → ∀ {L L₁} → WTr Wι L t L₁
              → (∀ fs → PrimAt c → LocState.ev-log (floc fs) ≡ L → Agrees st fs) × ((c′ ≡ halted) ⊎ (L₁ ≡ L ++ evsOf t))
      by-case (sc-prim {t = t} {run = run}) w = (λ fs _ lg → prim-ok run w fs lg) , inj₂ (wtr-hist t w (gives-nh run))
      by-case (sc-opend {s = s} {x = x} {p = p}) w = (λ fs pa lg → o-opend {s = s} {x = x} pa p w fs lg) , inj₁ refl
      by-case (sc-quiet {t = t} q a) w = (λ fs _ _ → a fs) , inj₂ (quiet-io t q w)

    -- ★ one step: the machine agrees, and the history goes on (or the run halted)
    agree-stepV : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′}
                  (st : StepI c r m n t c′ r′ m′ n′) {L L₁} → WTr Wι L t L₁
                → (∀ fs → PrimAt c → LocState.ev-log (floc fs) ≡ L → Agrees st fs) × ((c′ ≡ halted) ⊎ (L₁ ≡ L ++ evsOf t))
    agree-stepV st = by-case (step-case st)

    -- a run from a halted image has no step, shows nothing and enters no loop
    rest-halt : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′}
              → (rest : StepsI c r m n t c′ r′ m′ n′) → c ≡ halted → (c′ ≡ halted) × (t ≡ []) × (loops rest ≡ 0)
    rest-halt done e = e , refl , refl
    rest-halt (st ⟫ _) e = ⊥-elim (halted-stuck e st)

    private
      no-more : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′} {L}
           → c ≡ halted → (rest : StepsI c r m n t c′ r′ m′ n′) → AgreesAllV L rest
      no-more _ done       = tt
      no-more e (st ⟫ _) = ⊥-elim (halted-stuck e st)

    -- ★★ along the whole run
    agrees-allV : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m′ n′}
                  (st : StepsI c r m n t c′ r′ m′ n′) {L L′} → WTr Wι L t L′ → AgreesAllV L st
    agrees-allV done w = tt
    agrees-allV (_⟫_ {t₁ = t₁} {t₂} st rest) {L} {L′} w =
      let (L₁ , w₁ , w₂) = wtr-split t₁ w
          (A , h) = agree-stepV st w₁
      in A , after h rest w₂
      where
        after : ∀ {L₁ sh″ U‴} {c₁ : Codeᴵ _ _} {r₁ m₁ n₁} {c″ : Codeᴵ sh″ U‴} {r″ m″ n″}
              → (c₁ ≡ halted) ⊎ (L₁ ≡ L ++ evsOf t₁) → (rest : StepsI c₁ r₁ m₁ n₁ t₂ c″ r″ m″ n″) → WTr Wι L₁ t₂ L′
              → AgreesAllV (L ++ evsOf t₁) rest
        after (inj₁ e) rest w₂ = no-more e rest
        after (inj₂ h) rest w₂ = agrees-allV rest (subst (λ z → WTr Wι z t₂ L′) h w₂)

  ----------------------------------------------------------------------
  -- 4. ★★ THE JOINT: a `VStepSim` gives `VLowered`
  ----------------------------------------------------------------------

  module Whole {P : VProg} {v₀ : VState} (S : VStepSim P v₀) where
    open VStepSim S
    open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-0; tr-+)

    steps-+ : ∀ A B σ → stepsS P (A + B) σ ≡ stepsS P B (stepsS P A σ)
    steps-+ zero    B σ = refl
    steps-+ (suc A) B σ = steps-+ A B (stepS P σ)

    vctrls-+ : ∀ A B σ → vctrls {FS} ldConst fr P (A + B) σ
                         ≡ vctrls {FS} ldConst fr P A σ + vctrls {FS} ldConst fr P B (stepsS P A σ)
    vctrls-+ zero    B σ = refl
    vctrls-+ (suc A) B σ = trans (cong (vctrl {FS} ldConst fr σ +_) (vctrls-+ A B (stepS P σ)))
                                 (sym (+-assoc (vctrl {FS} ldConst fr σ) _ _))

    -- where a run lands from `σ`
    Lands : ∀ {sh U′} → List SigOpEvent → Codeᴵ sh U′ → Ret U′ T₀ → Cfg sh → ℕ → VState → Set
    Lands E c r m n σ = Σ ℕ λ N → Σ ℕ λ k′ → (R c r m n (stepsS P N σ) k′ ⊎ VHalt P c σ N)
                          × LocState.ev-log (lo (stepsS P N σ)) ≡ LocState.ev-log (lo σ) ++ E

    private
      -- a landing seen from `A` steps earlier
      shift : ∀ {sh U′} {c : Codeᴵ sh U′} {r m n k} A B σ
            → (R c r m n (stepsS P B (stepsS P A σ)) k ⊎ VHalt P c (stepsS P A σ) B) → (R c r m n (stepsS P (A + B) σ) k ⊎ VHalt P c σ (A + B))
      shift {c = c} {r} {m} {n} {k} A B σ (inj₁ G) = inj₁ (subst (λ z → R c r m n z k) (sym (steps-+ A B σ)) G)
      shift A B σ (inj₂ (e , h , N₀ , h₀ , en)) =
        inj₂ (e , subst (λ z → LocState.halted (lo z) ≡ true) (sym (steps-+ A B σ)) h
             , A + N₀ , subst (λ z → LocState.halted (lo z) ≡ false) (sym (steps-+ A N₀ σ)) h₀
             , subst₂′ (sym (steps-+ A B σ)) (sym (steps-+ A N₀ σ)) en)
        where
          subst₂′ : ∀ {x x′ y y′} → x ≡ x′ → y ≡ y′ → ending (lo x) ≡ ending (lo y) → ending (lo x′) ≡ ending (lo y′)
          subst₂′ refl refl e = e

    -- the credit's arithmetic: a step's entries and what it leaves, then the rest's
    amort : ∀ a b k k₁ k₂ V₁ V₂ → a + k₁ ≤ V₁ + k → b + k₂ ≤ V₂ + k₁ → (a + b) + k₂ ≤ (V₁ + V₂) + k
    amort a b k k₁ k₂ V₁ V₂ c₁ c₂ =
      ≤-trans (≤-reflexive (+-assoc a b k₂))
      (≤-trans (+-monoʳ-≤ a c₂)
      (≤-trans (≤-reflexive (trans (cong (a +_) (+-comm V₂ k₁)) (sym (+-assoc a k₁ V₂))))
      (≤-trans (+-monoˡ-≤ V₂ c₁)
               (≤-reflexive (trans (+-assoc V₁ k V₂) (trans (cong (V₁ +_) (+-comm k V₂)) (sym (+-assoc V₁ V₂ k))))))))

    -- ★ a whole run from a related state, with a control step for every loop entry, less the credit
    -- held at the start, plus the credit left
    wholeC : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ h σ L k}
           → (run : StepsI c r m n t c′ r′ m′ n′) → InvI m r n h → KIn c r m → AgreesAllV L run → R c r m n σ k
           → LocState.ev-log (lo σ) ≡ L → FitS σ
           → Σ (Lands (evsOf t) c′ r′ m′ n′ σ) λ La → (loops run + proj₁ (proj₂ La) ≤ vctrls {FS} ldConst fr P (proj₁ La) σ + k)
                                                      × TrP P (proj₁ La) σ
    wholeC {σ = σ} {k = k} done inv K ag G _ _ = (0 , k , inj₁ G , sym (++-identityʳ (LocState.ev-log (lo σ)))) , ≤-refl , tr-0 {σ}
    wholeC {c′ = c″} {r′ = r″} {m′ = m″} {n′ = n″} {σ = σ} {k = k}
           (_⟫_ {c′ = c₁} {r′ = r₁} {m′ = m₁} {n′ = n₁} {t₁ = t₁} {t₂ = t₂} st rest) inv (C , Rk , M) (a₁ , ag) G lL fσ =
      go (step st inv (C , Rk , M) G (λ fs l → a₁ fs (primAt _ C) (trans l lL)) fσ)
      where
        go : (Σ ℕ λ N → Σ ℕ λ k₁ → (R c₁ r₁ m₁ n₁ (stepsS P N σ) k₁ ⊎ VHalt P c₁ σ N)
                × LocState.ev-log (lo (stepsS P N σ)) ≡ LocState.ev-log (lo σ) ++ evsOf t₁
                × isLoop st + k₁ ≤ vctrls {FS} ldConst fr P N σ + k
                × TrP P N σ)
           → Σ (Lands (evsOf (t₁ ++ t₂)) c″ r″ m″ n″ σ) λ La
               → (loops (st ⟫ rest) + proj₁ (proj₂ La) ≤ vctrls {FS} ldConst fr P (proj₁ La) σ + k) × TrP P (proj₁ La) σ
        go (N₁ , k₁ , inj₁ G₁ , lg₁ , c₁ , T₁) =
          let ((N₂ , k₂ , L₂ , lg₂) , c₂ , T₂) = wholeC rest (proj₂ (inv-stepI st inv)) (keep st C Rk M) ag G₁ (trans lg₁ (cong (_++ evsOf t₁) lL)) (fit-steps P prog-fit N₁ σ fσ)
          in (N₁ + N₂ , k₂ , shift N₁ N₂ σ L₂
             , log-join t₁ t₂ lg₁ (subst (λ z → LocState.ev-log (lo z) ≡ LocState.ev-log (lo (stepsS P N₁ σ)) ++ evsOf t₂)
                                         (sym (steps-+ N₁ N₂ σ)) lg₂))
             , subst (λ z → loops (st ⟫ rest) + k₂ ≤ z + k) (sym (vctrls-+ N₁ N₂ σ))
                     (amort (isLoop st) (loops rest) k k₁ k₂ _ _ c₁ c₂)
             , tr-+ {N₁} {N₂} {σ} T₁ T₂
        go (N₁ , k₁ , inj₂ (e , hlt , pre) , lg₁ , c₁ , T₁) =
          let (e′ , t0 , l0) = rest-halt rest e
          in (N₁ , k₁ , inj₂ (e′ , hlt , pre) , log-halt t₁ lg₁ t0)
             , subst (λ z → (isLoop st + z) + k₁ ≤ _) (sym l0) (subst (λ z → z + k₁ ≤ _) (sym (+-identityʳ (isLoop st))) c₁)
             , T₁

    -- ★ from the start: one round's credit, so every loop entry has its control step but the last round's
    from-start : ∀ {sh U′ t} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T₀} {m′ n′}
               → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → AgreesAllV [] run
               → Σ (Lands (evsOf t) c′ r′ m′ n′ v₀) λ La → (loops run ≤ suc (vctrls {FS} ldConst fr P (proj₁ La) v₀)) × TrP P (proj₁ La) v₀
    from-start run ag =
      let W = wholeC run start-invI (Program.start-in ds f tt , tt , ((tt , tt) , tt , tt)) ag start-rel start-log start-fit
          La = proj₁ W
      in La , ≤-trans (m≤m+n (loops run) (proj₁ (proj₂ La))) (≤-trans (proj₁ (proj₂ W)) (≤-reflexive (+-comm _ 1))) , proj₂ (proj₂ W)

    private
      fin-case : ∀ {sh U′ t} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T₀} {m′ n′} → (fin : Final c′ r′)
               → (La : Lands (evsOf t) c′ r′ m′ n′ v₀) → TrP P (proj₁ La) v₀
               → Σ ℕ λ N → LocState.halted (lo (stepsS P N v₀)) ≡ true
                   × LocState.ev-log (lo (stepsS P N v₀)) ≡ evsOf t × VEndLeft {FS} ldConst fr P v₀ fin N × TrP P N v₀
      fin-case {t = t} f-end (N , _ , inj₁ G , lg) T =
        let (M , hlt , en , lg₂ , run₀ , TM) = end-out G
            σN = stepsS P N v₀
        in N + M , subst (λ z → LocState.halted (lo z) ≡ true) (sym (steps-+ N M v₀)) hlt
           , subst (λ z → LocState.ev-log (lo z) ≡ evsOf t) (sym (steps-+ N M v₀))
                   (trans lg₂ (trans lg (cong (_++ evsOf t) start-log)))
           , (N , run₀ , subst (λ z → ending (lo z) ≡ (true , LocState.faulted (lo σN))) (sym (steps-+ N M v₀)) en)
           , tr-+ {N} {M} {v₀} T TM
      fin-case f-end (_ , _ , inj₂ (() , _) , _) _
      fin-case f-halt (_ , _ , inj₁ G , _) _ = ⊥-elim (no-halted G)
      fin-case {t = t} f-halt (N , _ , inj₂ (_ , hlt , pre) , lg) T = N , hlt , trans lg (cong (_++ evsOf t) start-log) , pre , T

    -- a whole run's end, with its trace
    endsT : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T₀} {m′ n′}
          → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → WTr Wι [] t L′ → (fin : Final c′ r′)
          → Σ ℕ λ N → LocState.halted (lo (stepsS P N v₀)) ≡ true
              × LocState.ev-log (lo (stepsS P N v₀)) ≡ evsOf t × VEndLeft {FS} ldConst fr P v₀ fin N × TrP P N v₀
    endsT {t = t} run w fin =
      let F = from-start run (agrees-allV run w)
      in fin-case {t = t} fin (proj₁ F) (proj₂ (proj₂ F))

    -- ★★ VLower's simulation's joint: the VCode machine's runs are the core's
    vlowered : VLowered {FS} ldConst fr ds f Wι []
    vlowered = record
      { vprog = P ; v-start = v₀
      ; ends = λ {t = t} run w fin →
          let X = endsT {t = t} run w fin
          in proj₁ X , proj₁ (proj₂ X) , proj₁ (proj₂ (proj₂ X)) , proj₁ (proj₂ (proj₂ (proj₂ X)))
      ; rate = 0
      ; from-startC = λ {t = t} run w →
          let F = from-start run (agrees-allV run w)
          in proj₁ (proj₁ F) , trans (proj₂ (proj₂ (proj₂ (proj₁ F)))) (cong (_++ evsOf t) start-log)
             , ≤-trans (proj₁ (proj₂ F)) (≤-reflexive (sym (*-identityˡ _))) }

    -- ★★ (D745) the traces of the runs `vlowered` gives: a whole run's, a cut run's
    ends-tr : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T₀} {m′ n′}
            → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr Wι [] t L′) → (fin : Final c′ r′)
            → TrP P (proj₁ (VLowered.ends vlowered run w fin)) v₀
    ends-tr run w fin = proj₂ (proj₂ (proj₂ (proj₂ (endsT run w fin))))

    from-tr : ∀ {sh U′ t L′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T₀} {m′ n′}
            → (run : StepsI (mainᴵ ds f) []ʳ start 1 t c′ r′ m′ n′) → (w : WTr Wι [] t L′)
            → TrP P (proj₁ (VLowered.from-startC vlowered run w)) v₀
    from-tr run w = proj₂ (proj₂ (from-start run (agrees-allV run w)))
