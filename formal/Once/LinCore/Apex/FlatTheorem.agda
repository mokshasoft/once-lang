-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Apex.FlatTheorem (was `FlatGen`, T4b) — plan 0.146 B1.5 (D448), plan 0.159 RT (D524): ★ THE
-- FLAT THEOREM OVER ANY LOWERING (`Gen`), the program linked (`Linked`), and
-- the compiled program's flat theorem at master's meaning from any `Lowered`
-- (`ExprApexL`). Moved out of `FlatTop` (plan 0.159, slimming the VCode tops'
-- cone): nothing here is the slot lowering's, so its word simulation (`End`,
-- `RunWord`, `Start`, `WordStep`, `Global*`) is not loaded. `FlatTop` keeps
-- the slot lowering's `Top`/`ExprTop`/`ExprApex` and names these back.
-- Meaning unchanged. Measured with `Events.RunLog`'s move (the then VFlat
-- cone): 615 → 542 modules, 302 → 229 MB, 57 → 45 s, peak 2.55 → 2.0 GB
-- (D750).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≤_; _+_; _*_; s≤s⁻¹)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
import Data.Bool
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Maybe.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Function.Base using (case_of_)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
import Once.IR.Semantics.Trace as TM
open import Once.IR.Semantics.Out using (end-of-left; _▹_)
open import Data.Nat.Properties using (+-comm; +-identityʳ; ≤-trans; m≤m+n; m≤n*m; *-cancelˡ-≤; n≤1+n)
open import Data.List.Properties using (++-identityʳ)
open import Once.Spec.Trace using (End; returned)
import Once.Spec.Trace
open import Once.Denotation.Approx using (approx; endAp)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
import Once.IR
import Once.IRTy
open import Once.Denotation.Program using (IRFun; tableEnv)
import Once.LinCore.Events.RunOps
import Once.Denotation.DenotTrace as DT
import Once.LinCore.Bridge.Program.Table
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Bridge.Program.OpsDeclared

module Once.LinCore.Apex.FlatTheorem (Mach : FrameSemantics) (bw : Base → ℕ) where

private
  fmt = fs-numerics Mach
  ans = fs-ffi Mach
  ι   = FrameSemantics.fs-interp Mach

open import Once.LinCore.Core.Syntax fmt using (Defs; LTm; One; Sig; sig; module Defs; module Sig)
open import Once.LinCore.Core.FlatTypes using (Base; int; float; ⟦_⟧b)
open Sig using (info)
open import Once.LinCore.Core.Meaning fmt ans using (⟦_⟧D; module Sem)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; ios; Outcome; gives; stop)
open import Once.LinCore.Core.Values fmt bw using (mone; Trace)
import Once.LinCore.Events.Semantics
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; start)
open import Once.LinCore.Events.Total fmt ans bw using (World; exec; Ran; module Ran)
open import Once.LinCore.Bridge.IR.PassMeaning fmt ans using (⟦_⟧P; ev; pass-okᶠ; pass-okP)
open import Once.LinCore.Bridge.IR.PassSyntax fmt using (IR)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.Machine.Op
open import Once.LinCore.Events.Total fmt ans bw using (WTr)
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree)
open import Once.LinCore.Image.Universe fmt bw using (module Program; ps; tmGot; dls; reachD; tabOps; module Univ)
open Univ using (ops)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.Denotation.Program using (Declared-at)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Events.Spends fmt ans bw using (module Budget; UnCut; CutsIn; rounds)
open import Once.LinCore.Events.Total fmt ans bw using (CutOp)
private
  module BudgetSound = Once.LinCore.Events.BudgetSound fmt ans bw
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; halted)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; []ʳ)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (image-noleak; image-halts; image-cut)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf; ioEvent)
open import Once.LinCore.Apex.Lowered fmt ans bw using (Lowered; module Lowered; f-end; f-halt; mainᴵ)
open import Once.LinCore.Events.RunBisimilar fmt ans using (run-≈)
import Once.Adequacy.ElaborateLinked
import Once.LinCore.Bridge.Expr.Now.SigOp
import Once.Metatheory.EffectSoundness.World
private
  module RunOps = Once.LinCore.Events.RunOps fmt ans bw


-- ★ the world the machine's interpretation is: its state the log so far, its answer the
-- interpretation's given that history (D448)
Wι : World
Wι = BudgetSound.W.Wι ι

open Budget (λ {s} {x} {t} p → CutOp Wι {s} {x} {t} p) using (spends-plain; spends-uncut; spent-rounds; cut-zero; Exh)

-- how a run's outcome is observed to end
endO : ∀ {B} → Outcome B → Maybe (End Data.Unit.⊤)
endO (gives _ _)                               = just (returned tt)
endO (stop Once.LinCore.Events.Semantics.halted)         = just Once.Spec.Trace.halted
endO (stop Once.LinCore.Events.Semantics.exhausted)      = nothing

-- the meaning of program `f₀` over `ds`, and what it shows at a budget from the empty log
obsP : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) → ℕ → TM.Run (Once.Denotation.Approx.Ap Data.Unit.⊤)
obsP ds f₀ k = TM.run ι [] (approx k (Sem.Lᶜ ⟦ ds ⟧D f₀ tt tt))

-- the compiled program's run in the world, at a budget (D449)
RP : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) (K : ℕ) → Ran Wι ds f₀ mone mone 1 K []
RP ds f₀ K = exec Wι ds K f₀ mone mone 1 []

------------------------------------------------------------------------
-- ★★ R0 (D524): THE FLAT THEOREM OVER ANY LOWERING. Of the lowering, what
-- follows uses only its flat code, its first state and its two runs
-- (`Lowered`); the world's run cut only at the program's ops is a premise
-- (`o-uncut`, the program's linking).
------------------------------------------------------------------------

module Gen {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) (Lw : Lowered {Mach} ds f₀ Wι [])
           (o-uncut : ∀ k → UnCut (Ran.run (RP ds f₀ k))) where
  open FlatMachine {Mach} using (FlatState; module FlatState)
  open FlatState using (floc)
  open FlatStepsAPI {Mach} using (FlatSteps; Sound)
  open FlatEventTrace {Mach} using (flat-events; flat-ctrls; flat-events-steps; flat-events-step; chain-events; chain-log; chain-left; chain-ctrls; flat-ctrls-steps; chain-ctrls-≤)
  open Lowered Lw using (image; start-fs; start-ending; start-log; ends; rate; from-startC)

  obs : ℕ → TM.Run (Once.Denotation.Approx.Ap Data.Unit.⊤)
  obs = obsP ds f₀

  R : (K : ℕ) → Ran Wι ds f₀ mone mone 1 K []
  R = RP ds f₀


  private
    just≢nothing : ∀ {A : Set} {a : A} → just a ≡ nothing → ⊥
    just≢nothing ()

  -- ★ THE MACHINE: a running state the start reaches has not left (only `c-leave` leaves, and it
  -- halts: master's `chain-left`)
  o-running : ∀ {M fs₀} → FlatSteps image M start-fs fs₀ → LocState.halted (floc fs₀) ≡ Data.Bool.false
            → LocState.left (floc fs₀) ≡ Data.Bool.false
  o-running st₀ r₀ = cong proj₁ (trans (chain-left st₀ r₀) start-ending)

  -- ★ THE MACHINE: flat steps from the start to a halted machine are its log and its end
  -- (master's `flat-events-steps`, `chain-log`; the start's log empty)
  o-flat : ∀ {N fs′} → FlatSteps image N start-fs fs′ → LocState.halted (floc fs′) ≡ Data.Bool.true
         → flat-events (suc N) image start-fs ≡ (LocState.ev-log (floc fs′) , just (end-of-left (LocState.left (floc fs′))))
  o-flat {N} {fs′} st hlt =
    trans (cong (λ z → flat-events z image start-fs) (+-comm 1 N))
      (trans (flat-events-steps st 1)
        (trans (cong (λ b → chain-events st ▹ flat-events-step b 0 image fs′) hlt)
          (cong (λ z → (z , just (end-of-left (LocState.left (floc fs′))))) (trans (++-identityʳ (chain-events st)) (sym (trans (chain-log st) (cong (_++ chain-events st) start-log)))))))

  -- how an outcome's observation ends
  private
    end-out : ∀ {B} (o : Outcome B) l → endO o ≡ endAp (BudgetSound.W.outAp ι o l)
    end-out (gives _ _)                          l = refl
    end-out (stop Once.LinCore.Events.Semantics.halted)    l = refl
    end-out (stop Once.LinCore.Events.Semantics.exhausted) l = refl

  -- ★ THE WORLD'S RUN SHOWS THE MEANING at its budget (D448, D449): the budgeted soundness on the
  -- evaluator's own run (`Events.BudgetSound.soundₖ`: its spends and the world's answers), the core's meaning
  -- the pass's (`Bridge.IR.PassMeaning.pass-okᶠ`, bisimilar computations run alike)
  run-shows : ∀ k → (evsOf (Ran.trace (R k)) ≡ proj₁ (obs k)) × (endO (Ran.out (R k)) ≡ endAp (proj₂ (obs k)))
  run-shows k = sym (cong proj₁ eq) , trans (end-out (Ran.out (R k)) (Ran.left (R k))) (sym (cong (λ r → endAp (proj₂ r)) eq))
    where
      eq : obs k ≡ (evsOf (Ran.trace (R k)) , BudgetSound.W.outAp ι (Ran.out (R k)) (Ran.left (R k)))
      eq = proj₁ (BudgetSound.S.soundₖ ι (Ran.run (R k)) (Ran.spends (R k)) (o-uncut k) (Ran.world (R k)))
  -- ★★ THE FLAT THEOREM, relative to what is owed: at some fuel the flat run shows the meaning's
  -- events and end at the budget, and, where the budget cut it, a control step per unit
  -- (master's `flat-ends` and `flat-cut`, at one fuel)
  Shows : ℕ → ℕ → ℕ → Set
  Shows j k N = (flat-events (suc N) image start-fs ≡ (proj₁ (obs j) , endAp (proj₂ (obs j))))
              × (endAp (proj₂ (obs j)) ≡ nothing → k ≤ flat-ctrls (suc N) image start-fs)

  -- the flat run at a chain's length: its events, cut; its control steps
  private
    cut-events : ∀ {N fs′} (fl : FlatSteps image N start-fs fs′) → flat-events N image start-fs ≡ (LocState.ev-log (floc fs′) , nothing)
    cut-events {N} {fs′} fl =
      trans (cong (λ z → flat-events z image start-fs) (sym (+-identityʳ N)))
        (trans (flat-events-steps fl 0) (cong (λ z → (z , nothing)) (trans (++-identityʳ (chain-events fl)) (sym (trans (chain-log fl) (cong (_++ chain-events fl) start-log))))))

    cut-ctrls : ∀ {N fs′} (fl : FlatSteps image N start-fs fs′) → chain-ctrls fl ≤ flat-ctrls N image start-fs
    cut-ctrls {N} {fs′} fl =
      subst (chain-ctrls fl ≤_) (trans (sym (flat-ctrls-steps fl 0)) (cong (λ z → flat-ctrls z image start-fs) (+-identityʳ N)))
            (m≤m+n (chain-ctrls fl) 0)

  -- (the budget the machine is to run for, at the lowering's rate, one round more: plan 0.159 B3, a while's round pays
  -- at its test's `brt`, after it has started)
  scaled : ℕ → ℕ
  scaled k = suc rate * suc k

  flat-top : ∀ k → Σ ℕ λ j → k ≤ j × Σ ℕ (Shows j k)
  flat-top k = scaled k , ≤-trans (n≤1+n k) (m≤n*m (suc k) (suc rate)) , by (Ran.run (R K)) refl (spends-plain (Ran.run (R K)) (Ran.spends (R K)) (o-uncut K)) (λ {mt} st e → BudgetSound.W.wtr-ios ι (Ran.trace (R K)) mt (sym e) (Ran.world (R K))) eE eO
                    (λ ex → subst (K ≤_) (trans (cong (rounds (Ran.run (R K)) +_) (cut-zero (Ran.run (R K)) (Ran.spends (R K)) (o-uncut K) ex)) (+-identityʳ _))
                                  (spent-rounds (Ran.run (R K)) (Ran.spends (R K))))
    where
      K  = scaled k
      eE = proj₁ (run-shows K)
      eO = proj₂ (run-shows K)
      by : ∀ {o t} (run : Run ds f₀ mone mone 1 o t) → Ran.out (R K) ≡ o → Plain run
         → (∀ {mt sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
              (st : StepsI (mainᴵ ds f₀) []ʳ start 1 mt c′ r′ m′ n′) → ios mt ≡ ios t → WTr Wι [] mt (Ran.after (R K)))
         → evsOf t ≡ proj₁ (obs K) → endO o ≡ endAp (proj₂ (obs K)) → (Exh o → K ≤ rounds run)
         → Σ ℕ (Shows K k)
      -- (each `let` a record pattern: projections, no pattern-λ to infer — `case … of λ where` here cost ~8 s a clause)
      by {gives mone n′} {t} run _ pl ag ee eo _ =
        let (mt , st , _ , _ , _ , eio)       = image-noleak run pl
            (N , fs′ , fst , hlt , lg , lft) = ends st (ag st eio) f-end
        in N , trans (o-flat fst hlt)
                     (cong₂ _,_ (trans lg (trans (cong (map ioEvent) eio) ee))
                                (trans (cong (λ b → just (end-of-left b)) (cong proj₁ (proj₂ (proj₂ (proj₂ (proj₂ lft)))))) eo)) ,
           λ e → ⊥-elim (just≢nothing (trans eo e))
      by {stop Once.LinCore.Events.Semantics.halted} {t} run _ pl ag ee eo _ =
        let (mt , sh , U′ , r′ , m′ , n′ , st , eio)              = image-halts run pl
            (N , fs′ , fst , hlt , lg , (fs₀ , M , st₀ , r₀ , l₀)) = ends st (ag st eio) f-halt
        in N , trans (o-flat fst hlt)
                     (cong₂ _,_ (trans lg (trans (cong (map ioEvent) eio) ee))
                                (trans (cong (λ b → just (end-of-left b)) (trans (cong proj₁ l₀) (o-running st₀ r₀))) eo)) ,
           λ e → ⊥-elim (just≢nothing (trans eo e))
      -- ★ the budget's cut (D449): the image pauses with exactly the run's events, a loop entry for each
      -- round the run started, at least one per unit of the budget (`image-cut`, `spent-rounds`)
      by {stop Once.LinCore.Events.Semantics.exhausted} {t} run eq pl ag ee eo kr =
        let (mt , sh , U′ , c′ , r′ , m′ , n′ , st , eio , rl) = image-cut run pl
            (N , fs′ , fl , lg , cc)                         = from-startC st (ag st eio)
        in N , trans (cut-events fl) (cong₂ _,_ (trans lg (trans (cong (map ioEvent) eio) ee)) eo) ,
           λ _ → ≤-trans (s≤s⁻¹ (*-cancelˡ-≤ (suc rate) (≤-trans (kr tt) (≤-trans rl cc)))) (cut-ctrls fl)

  -- ★★ THE MACHINE NEVER FAULTS (master's `start-sound`): a running state the start reaches has not
  -- (`chain-left`); a halted one is where the world's run at a budget past it ends, unfaulted — were that
  -- run cut, the machine would have taken more control steps than it had steps to that state

  private
    true≢false : Data.Bool.true ≡ Data.Bool.false → ⊥
    true≢false ()

    -- the machine is deterministic: the shorter chain is the longer's start
    mutual
      meet : ∀ {n N a b c} → FlatSteps image n a b → FlatSteps image N a c → n ≤ N
           → Σ ℕ λ k → FlatSteps image k b c × N ≡ n + k
      meet FlatStepsAPI.[] W le = _ , W , refl
      meet (FlatStepsAPI._∷_ (h , f) p) (FlatStepsAPI._∷_ (h′ , f′) w) (Data.Nat.s≤s le) =
        meet-at (Data.Maybe.Properties.just-injective (trans (sym f) f′)) p w le

      meet-at : ∀ {n N a b c i i′} → i ≡ i′
              → FlatSteps image n (FlatMachine.flat-exec-instr {Mach} i image a) b
              → FlatSteps image N (FlatMachine.flat-exec-instr {Mach} i′ image a) c → n ≤ N
              → Σ ℕ λ k → FlatSteps image k b c × suc N ≡ suc n + k
      meet-at refl p w le = let (k , q , e) = meet p w le in k , q , cong suc e

    stuck-at : ∀ {k b c} → FlatSteps image k b c → LocState.halted (floc b) ≡ Data.Bool.true → b ≡ c
    stuck-at FlatStepsAPI.[] h = refl
    stuck-at (FlatStepsAPI._∷_ (h′ , _) _) h = ⊥-elim (true≢false (trans (sym h) h′))

    same-end : ∀ {n N b c} → FlatSteps image n start-fs b → FlatSteps image N start-fs c
             → LocState.halted (floc b) ≡ Data.Bool.true → LocState.halted (floc c) ≡ Data.Bool.true → b ≡ c
    same-end {n} {N} P W h h′ = by (Data.Nat.Properties.≤-total n N)
      where
        by : _ → _
        by (inj₁ le) = let (k , Q , _) = meet P W le in stuck-at Q h
        by (inj₂ le) = let (k , Q , _) = meet W P le in sym (stuck-at Q h′)

    cut-past : ∀ {n N b c} → FlatSteps image n start-fs b → FlatSteps image N start-fs c
             → LocState.halted (floc b) ≡ Data.Bool.true → suc n ≤ N → ⊥
    cut-past {n} P W h le = at (meet P W (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n n) le))
      where
        at : _ → ⊥
        at (zero , FlatStepsAPI.[] , e) =
          Data.Nat.Properties.1+n≰n (subst (suc n ≤_) (trans e (+-identityʳ n)) le)
        at (suc _ , FlatStepsAPI._∷_ (h′ , _) _ , _) = true≢false (trans (sym h) h′)

    unfaulted : ∀ {M fs₀ fs′} → FlatSteps image M start-fs fs₀ → LocState.halted (floc fs₀) ≡ Data.Bool.false
              → LocState.faulted (floc fs′) ≡ LocState.faulted (floc fs₀) → LocState.faulted (floc fs′) ≡ Data.Bool.false
    unfaulted st₀ r₀ e = trans e (cong proj₂ (trans (chain-left st₀ r₀) start-ending))

    -- what the world's run at a budget leaves the machine: halted unfaulted, or cut a control step a unit
    Witness : ℕ → Set
    Witness K = (Σ ℕ λ N → Σ FlatState λ fs → FlatSteps image N start-fs fs
                   × LocState.halted (floc fs) ≡ Data.Bool.true × LocState.faulted (floc fs) ≡ Data.Bool.false)
              ⊎ (Σ ℕ λ N → Σ FlatState λ fs → Σ (FlatSteps image N start-fs fs) λ W → K ≤ chain-ctrls W)

    witness : ∀ K → Witness K
    witness k = wb (Ran.run (R K)) (spends-plain (Ran.run (R K)) (Ran.spends (R K)) (o-uncut K))
                    (λ {mt} st e → BudgetSound.W.wtr-ios ι (Ran.trace (R K)) mt (sym e) (Ran.world (R K)))
                    (λ ex → subst (K ≤_) (trans (cong (rounds (Ran.run (R K)) +_) (cut-zero (Ran.run (R K)) (Ran.spends (R K)) (o-uncut K) ex)) (+-identityʳ _))
                                  (spent-rounds (Ran.run (R K)) (Ran.spends (R K))))
      where
        K = scaled k
        wb : ∀ {o t} (run : Run ds f₀ mone mone 1 o t) → Plain run
           → (∀ {mt sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′}
                (st : StepsI (mainᴵ ds f₀) []ʳ start 1 mt c′ r′ m′ n′) → ios mt ≡ ios t → WTr Wι [] mt (Ran.after (R K)))
           → (Exh o → K ≤ rounds run) → Witness k
        wb {gives mone n′} run pl ag kr = case image-noleak run pl of λ where
          (mt , st , _ , _ , _ , eio) → case ends st (ag st eio) f-end of λ where
            (N , fs′ , fst , hlt , lg , (fs₀ , M , st₀ , r₀ , e)) → inj₁ (N , fs′ , fst , hlt , unfaulted {fs′ = fs′} st₀ r₀ (cong proj₂ e))
        wb {stop Once.LinCore.Events.Semantics.halted} run pl ag kr = case image-halts run pl of λ where
          (mt , sh , U′ , r′ , m′ , n′ , st , eio) → case ends st (ag st eio) f-halt of λ where
            (N , fs′ , fst , hlt , lg , (fs₀ , M , st₀ , r₀ , l₀)) → inj₁ (N , fs′ , fst , hlt , unfaulted {fs′ = fs′} st₀ r₀ (cong proj₂ l₀))
        wb {stop Once.LinCore.Events.Semantics.exhausted} run pl ag kr = case image-cut run pl of λ where
          (mt , sh , U′ , c′ , r′ , m′ , n′ , st , eio , rl) →
            case from-startC st (ag st eio) of λ where
              (N , fs′ , fl , lg , cc) → inj₂ (suc N , fs′ , fl , s≤s⁻¹ (*-cancelˡ-≤ (suc rate) (≤-trans (kr tt) (≤-trans rl cc))))

  o-sound : Sound image start-fs
  o-sound {n} {fs′} P = by-halt (LocState.halted (floc fs′)) refl
    where
      on : LocState.halted (floc fs′) ≡ Data.Bool.true → Witness (suc n) → LocState.faulted (floc fs′) ≡ Data.Bool.false
      on h (inj₁ (N , fsₑ , W , he , fe)) = subst (λ z → LocState.faulted (floc z) ≡ Data.Bool.false) (sym (same-end P W h he)) fe
      on h (inj₂ (N , fsₑ , W , c)) = ⊥-elim (cut-past P W h (≤-trans c (chain-ctrls-≤ W)))

      by-halt : ∀ b → LocState.halted (floc fs′) ≡ b → LocState.faulted (floc fs′) ≡ Data.Bool.false
      by-halt Data.Bool.false h = cong proj₂ (trans (chain-left P h) start-ending)
      by-halt Data.Bool.true  h = on h (witness (suc n))

------------------------------------------------------------------------
-- ★ LINKED (D450), of any program: the world's run cuts only at the program's
-- ops, each declared, whose calls the world answers — what `Gen` takes beside
-- a lowering (plan 0.159 RT: lowering-independent, so any `Lowered` meets it)
------------------------------------------------------------------------

module Linked {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One)
              (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue Mach)
              (w-int   : ∀ (n : ⟦ int ⟧b)   → wordOf {int} n ≡ SV-Lit fits-int n)
              (w-float : ∀ (n : ⟦ float ⟧b) → wordOf {float} n ≡ SV-Lit fits-float n)
              (decl : ∀ {s} → s ∈ ops (Program.U ds f₀) → Declared-at (TM.Interp.sig ι) (info s) (SigOpInfo.sem (info s))) where
  private
    module OM = Once.LinCore.Machine.Op.OM Mach bw (Program.U ds f₀) wordOf w-int w-float using (module Linked)

  -- the world's run cuts only at the program's ops: it stays inside the universe (`Events.RunOps.run-ok`)
  o-cutsin : ∀ k → CutsIn (λ s → s ∈ ops (Program.U ds f₀)) (Ran.run (RP ds f₀ k))
  o-cutsin k = proj₁ (RunOps.run-ok (λ s → s ∈ ops (Program.U ds f₀)) (Ran.run (RP ds f₀ k))
                       ((λ m → ∈-++⁺ʳ (ps (reachD ds (dls (tmGot ds f₀)))) m) , (λ m → ∈-++⁺ˡ m)) tt tt)

  -- …and meets no call the interpretation leaves unanswered (`Machine.Op.Linked.no-cut`)
  o-uncut : ∀ k → UnCut (Ran.run (RP ds f₀ k))
  o-uncut k = spends-uncut (λ {s} {x} {t} {p} → OM.Linked.no-cut decl {s} {x} {t} {p}) (Ran.run (RP ds f₀ k)) (Ran.spends (RP ds f₀ k)) (o-cutsin k)

------------------------------------------------------------------------
-- ★★ plan 0.159 RT: THE COMPILED PROGRAM'S FLAT THEOREM FROM ANY LOWERING —
-- a bridged program and a `Lowered` of its core give the flat theorem at
-- master's meaning (what `Apex.ImageInterface.flat-sound`/`flat-ir` ask): `Gen`, the
-- program linked (`Linked`), the bridge's meaning master's. Nothing here is
-- the slot lowering's: today's (`ApexSlot`) and the register lowering's go
-- through it.
------------------------------------------------------------------------

module ExprApexL (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
                 (bf : Once.LinCore.Bridge.Program.Build.Bridged fmt (TM.Interp.sig ι) tbl ir)
                 (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue Mach)
                 (w-int   : ∀ (n : ⟦ int ⟧b)   → wordOf {int} n ≡ SV-Lit fits-int n)
                 (w-float : ∀ (n : ⟦ float ⟧b) → wordOf {float} n ≡ SV-Lit fits-float n) where
  private
    module BF = Once.LinCore.Bridge.Program.Build.Bridged bf
    module EB = Once.LinCore.Bridge.Program.Build fmt
    module ET = Once.LinCore.Bridge.Program.Table fmt ans
  ds = EB.ETProg.defs (EB.exprTable BF.tl)
  f₀ = EB.mainCore (EB.ETProg.rs (EB.exprTable BF.tl)) BF.mpm

  -- its ops are declared (`Bridge.Program.OpsDeclared`)
  decl : ∀ {s} → s ∈ ops (Program.U ds f₀) → Declared-at (TM.Interp.sig ι) (info s) (SigOpInfo.sem (info s))
  decl m = proj₁ (Once.LinCore.Bridge.Program.OpsDeclared.Table.decl-ok fmt bw (TM.Interp.sig ι) BF.tl BF.sd BF.mpm m)

  -- (D809) …and its table's: what the core passes keep (`CoreOpt.AtApex.decl-opt`)
  declT : ∀ {s} → s ∈ tabOps ds f₀ → Declared-at (TM.Interp.sig ι) (info s) (SigOpInfo.sem (info s))
  declT m = proj₁ (Once.LinCore.Bridge.Program.OpsDeclared.Table.decl-tab fmt bw (TM.Interp.sig ι) BF.tl BF.sd BF.mpm m)

  -- (plan 0.159 imf-cl) the world answers each declared FFI value at once: its pure half answers its own
  -- signatures' value keys (`EffectSoundness.World.pureHalf-ok`), and `ans` is that half
  pv : ∀ {name A} → Once.Adequacy.ElaborateLinked.DeclIn (TM.Interp.sig ι) name A → Once.LinCore.Bridge.Expr.Now.SigOp.SigNow fmt ans ans name A
  pv {name} {A} d = Once.LinCore.Bridge.Expr.Now.SigOp.sigNow-decl fmt ans {σ = TM.Interp.sig ι} {φ = ans} {name = name} {A = A}
    (Once.Metatheory.EffectSoundness.World.pureHalf-ok fmt (tableEnv fmt ans tbl) ι) (proj₁ d)

  -- master's meaning of the program, at a budget from the empty log
  obsᴹ : ℕ → TM.Run (Once.Denotation.Approx.Ap Data.Unit.⊤)
  obsᴹ k = TM.run ι [] (approx k (DT.evalᴰ fmt (tableEnv fmt ans tbl) ir tt))

  -- the core's meaning is master's (the bridge, its table master's, its main master's entry)
  o-bridge : ∀ k → obsP ds f₀ k ≡ obsᴹ k
  o-bridge k = trans (run-≈ ι k (ET.rel-main-at (TM.Interp.sig ι) (λ {name} {A} → pv {name} {A}) BF.tl BF.gb BF.nd BF.tb BF.mpm BF.mg) [])
                     (cong₂ (λ t i → TM.run ι [] (approx k (DT.evalᴰ fmt (tableEnv fmt ans t) i tt))) BF.tbl-eq (sym BF.mir))

  module _ (Lw : Lowered {Mach} ds f₀ Wι []) where
    open FlatEventTrace {Mach} using (flat-events; flat-ctrls)
    private
      module G = Gen ds f₀ Lw (Linked.o-uncut ds f₀ wordOf w-int w-float decl)

    -- ★★ THE FLAT THEOREM AT MASTER'S MEANING, of the lowering's image from its start
    flat-ir : ∀ k → Σ ℕ λ j → k ≤ j × Σ ℕ λ N →
                             (flat-events (suc N) (Lowered.image Lw) (Lowered.start-fs Lw) ≡ (proj₁ (obsᴹ j) , endAp (proj₂ (obsᴹ j))))
                             × (endAp (proj₂ (obsᴹ j)) ≡ nothing → k ≤ flat-ctrls (suc N) (Lowered.image Lw) (Lowered.start-fs Lw))
    flat-ir k = case G.flat-top k of λ where
      (j , kj , N , e , c) → j , kj , N , trans e (cong (λ r → (proj₁ r , endAp (proj₂ r))) (o-bridge j))
                      , λ z → c (trans (cong (λ r → endAp (proj₂ r)) (o-bridge j)) z)

    -- ★ the machine never faults
    flat-sound : FlatStepsAPI.Sound {Mach} (Lowered.image Lw) (Lowered.start-fs Lw)
    flat-sound = G.o-sound

