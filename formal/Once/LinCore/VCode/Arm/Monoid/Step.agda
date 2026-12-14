-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Step (was `ListSum.Step`, `VSumStep`, T4b) — plan 0.159 R2b (D703): ★★ THE FOLD CALL AS A STEP
-- OF THE BASE SIMULATION. At a related call of a recognised list fold, the
-- image's actual step (whatever it is: `Image.StepFunction` makes it the predicted
-- path's first) leaves the image on the rest of the predicted path
-- (`VCode.Arm.Monoid.ImagePath.foldPath`, transported by `VCode.Sim.AheadRun.ahead-step`); the machine
-- runs the arm whole (`VCode.Sim.Step.FoldCall.sum-call`) and is related at the path's end,
-- the fold's value on top, its log unchanged; the placement stays injective
-- on what is held there (the list's ids left).
--
-- What `VCode.Sim.AheadSimulation.BaseSim.step₀` takes from here (`VCode.Sim.Base.Assembly.base-sum`): the
-- rest as `AheadR`'s path; it enters no counted loop (`zl`, D704: `simI`'s
-- count is exact and the fold's run has no rounds), so the credit is free.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Nat.Properties using (≤-trans; +-monoˡ-≤; +-monoʳ-≤; m≤n+m)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (Bool)
open import Data.Integer.Base using (ℤ)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.Monoid.Step
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Sig)
open import Once.LinCore.CoreOpt.Recognise.Entry using (plus; Gen)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; NAT; MonoidAlg; module MonoidAlg; module NatAlg; monoid-inv; monoid-nat; monoidFold-inv)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; _⟫_; loops; isLoop; OutI; module OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (ctx)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; Cfg; Sh)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; Id; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; ios; er; Heap)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; OwnR)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; muLay)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (FOut; module FOut; FoldR)
open import Once.LinCore.VCode.Arm.Monoid.ImagePath fmt ans bw using (FoldPath; module FoldPath; foldPath; foldNatPath)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.AheadRun fmt ans bw using (ahead-step)
open import Once.CCC.Label using (e-fn)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Step.FoldCall
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.ImageRun

-- the placement stays injective on fewer held ids
inj-less : ∀ {θ : Id → ℕ} {h h′ : Heap} → Inj θ h → (∀ i → h′ i ≤ h i) → Inj θ h′
inj-less inj le i j hi hj pos e = inj i j (≤-trans hi (le i)) (≤-trans hj (le j)) pos e

-- an `Int` value is its base
eta-int : ∀ (w : MV (Bt int)) → w ≡ mbase (er w)
eta-int (mbase x) = refl

-- the held counts after the top (the list) is replaced by an `Int`: fewer
held-drop : ∀ {Es S U′ T} (es : Slots Es) {A} (v : MV A) (x : ⟦ int ⟧b) (os : Stk S) (r : Ret U′ T) {n n″ h h″}
          → InvH (es ∥ (v ∷ˢ os)) r n h → InvH (es ∥ (mbase {b = int} x ∷ˢ os)) r n″ h″ → ∀ i → h″ i ≤ h i
held-drop es v x os r {h = h} {h″ = h″} inv inv″ i =
  subst (_≤ h i) (sym (InvH.i-exact inv″ i))
    (subst ((own es i + held os i) + OwnR r i ≤_) (sym (InvH.i-exact inv i))
      (+-monoˡ-≤ (OwnR r i) (+-monoʳ-≤ (own es i) (m≤n+m (held os i) (cnt v i)))))

-- a code's length (its instructions before the end): a stretch to a shorter code is not empty
clen : ∀ {sh U} → Codeᴵ sh U → ℕ
clen (i ⨾ k) = suc (clen k)
{-# CATCHALL #-}
clen _       = 0

-- ★ a stretch's first step, over plain indices (matching a stretch at a built configuration crashes
-- Agda's unifier, Unify.hs:656, as `Image.Run`'s `Xchg` records)
record Uncons {T sh U sh* U*} (c : Codeᴵ sh U) (r : Ret U T) (m : Cfg sh) (n : ℕ) (t : Trace)
              (c* : Codeᴵ sh* U*) (r* : Ret U* T) (m* : Cfg sh*) (n* : ℕ) (ps : StepsI c r m n t c* r* m* n*) : Set where
  constructor uc
  field
    {sh₁ U₁} : Sh
    {c₁} : Codeᴵ sh₁ U₁
    {r₁} : Ret U₁ T
    {m₁} : Cfg sh₁
    {n₁} : ℕ
    {t₀ t₂} : Trace
    first : StepI c r m n t₀ c₁ r₁ m₁ n₁
    rest  : StepsI c₁ r₁ m₁ n₁ t₂ c* r* m* n*
    tr    : t ≡ t₀ ++ t₂
    lps   : loops ps ≡ isLoop first + loops rest

uncons : ∀ {T sh U sh* U*} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c* : Codeᴵ sh* U*} {r* m* n*}
       → (ps : StepsI c r m n t c* r* m* n*) → clen c* Data.Nat.< clen c → Uncons c r m n t c* r* m* n* ps
uncons done       lt = ⊥-elim (Data.Nat.Properties.<-irrefl refl lt)
uncons (x ⟫ rest) lt = uc x rest refl refl

-- a stretch's count, its end configuration rewritten
loops-tr : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m₁ m₂ : Cfg sh′} {n′}
           (e : m₁ ≡ m₂) (p : StepsI c r m n t c′ r′ m₁ n′) → loops (subst (λ z → StepsI c r m n t c′ r′ z n′) e p) ≡ loops p
loops-tr refl p = refl

module ST {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ))
          (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                  (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
              → monoidFold? ds′ F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)) where
  open ProgramW ds f (univ ds f) refl using (U)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; FrameKeep; keep-by)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Step.FoldCall.SS fmt ans bw {FS} ds f ldConst fr wordOf Pv fP using (MonoidArch; sum-call; nat-call)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  -- ★ what the step leaves: the image on the rest of the predicted path, the machine related at its end
  record SumStep {E Es S U′} (k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′) (r : Ret U′ T₀) (es : Slots (E ∷ Es)) (os : Stk S)
                 {sh′ U″} (c′ : Codeᴵ sh′ U″) (r′ : Ret U″ T₀) (m′ : Cfg sh′) (n′ : ℕ) (t : Trace) (σ : VState) : Set where
    field
      N    : ℕ
      x    : ⟦ int ⟧b
      n″   : ℕ
      {t₂} : Trace
      rest : StepsI c′ r′ m′ n′ t₂ k r (es ∥ mbase x ∷ˢ os) n″
      nio  : ios t₂ ≡ []
      zl   : loops rest ≡ 0     -- ★ D704: the fold's image enters no counted loop
      iot  : ios t ≡ []
      base : VRelated k r (es ∥ mbase x ∷ˢ os) n″ (stepsS Pv N σ)
      log  : LocState.ev-log (Mem.loc (VState.vmem (stepsS Pv N σ))) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
      -- (D705) the ids' places stay one-to-one on what the end holds
      inj′ : ∀ {h″} → InvH (es ∥ (mbase {b = int} x ∷ˢ os)) r n″ h″ → Inj (VRelated.v-θ base) h″
      -- (D722) a call in and out: the frames in force as they were
      keep : FrameKeep σ (stepsS Pv N σ)
      -- (D744) the residue along the machine's `N` steps
      tr   : Tr N σ

  -- a relation's places, its state rewritten
  θ-subst : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ₁ σ₂ : VState} (e : σ₁ ≡ σ₂) (W : VRelated c r m n σ₁)
          → VRelated.v-θ (subst (VRelated c r m n) e W) ≡ VRelated.v-θ W
  θ-subst refl W = refl

  module _ (A : MonoidArch) where
    -- ★★ THE FOLD CALL, A STEP, at any layer (D798): from the image's path over the elements `xs` and the
    -- machine's call at any value `FoldR` names over them
    own-step : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h} {g : Gen} {s : Sig} {hf : Bool} {c : ℤ} {b} {xs : List ⟦ b ⟧b}
                 {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
             → (V : VRelated (call (kfold {at = pa} ds′ F alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
             → CIn (call (kfold {at = pa} ds′ F alg) ⨾ k) → (k ≡ halted → ⊥)
             → StepI (call (kfold {at = pa} ds′ F alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
             → FoldPath ds′ pa alg g s hf c xs (see es) v n (ctx es refl os k r)
             → (∀ {x} → FoldR g s hf c xs x → ∀ n″ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                   × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n″ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                   × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                   × FrameKeep σ σ′
                   × Tr N σ)
             → SumStep k r es os c′ r′ m′ n′ t σ
    own-step {ds′ = ds′} {pa = pa} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} {σ = σ}
             {g = g} {s = s} {hf = hf} {c = c} {xs = xs} {c′ = c′} {r′ = r′} {m′ = m′} {n′ = n′} {t = t}
             V inv inj C nh st sp lc =
      split (OutI.steps (FoldPath.path sp)) (FoldPath.nio sp) (FOut.fr (FoldPath.fo sp))
            (trans (OutI.lp (FoldPath.path sp)) (FOut.r0 (FoldPath.fo sp)))
      where
        κ = kfold {at = pa} ds′ _ alg

        -- the predicted path split at its first step, its trace a variable
        split : ∀ {w : MV (Bt int)} {n″ mt}
              → (ps : StepsI (call κ ⨾ k) r (es ∥ v ∷ˢ os) n mt k r (es ∥ w ∷ˢ os) n″) → ios mt ≡ []
              → FoldR g s hf c xs (er w) → loops ps ≡ 0
              → SumStep k r es os c′ r′ m′ n′ t σ
        split {w} {n″} ps nio fR lz =
          case uncons ps (Data.Nat.Properties.n<1+n (clen k)) of λ where
            (uc st₀ rest refl lps) →
              case ahead-step U C st₀ rest nio nh st of λ where
                (rest′ , el , e₂ , et) →
                  case lc fR n″ of λ where
                    (N , σ′ , STEPS , (REL , TH) , LOG , KP , T) → record
                      { N = N ; x = er w ; n″ = n″
                      ; rest = subst (λ z → StepsI c′ r′ m′ n′ _ k r z n″) (cong (λ z → es ∥ z ∷ˢ os) (eta-int w)) rest′
                      ; nio = e₂ ; iot = et
                      ; zl = trans (loops-tr (cong (λ z → es ∥ z ∷ˢ os) (eta-int w)) rest′) (trans el (trans (sym lps) lz))
                      ; base = subst (VRelated k r (es ∥ mbase (er w) ∷ˢ os) n″) (sym STEPS) REL
                      ; keep = keep-by {σ = σ} STEPS KP
                      ; tr = T
                      ; log = subst (λ σ₁ → LocState.ev-log (Mem.loc (VState.vmem σ₁)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))) (sym STEPS) LOG
                      ; inj′ = λ {h″} inv″ → subst (λ θ → Inj θ h″) (sym (trans (θ-subst (sym STEPS) REL) TH))
                                               (inj-less inj (held-drop es v (er w) os r inv inv″)) }

    -- ★★ A LIST'S: any image step from the related call
    sum-step : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′ b} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (LIST b) (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt (LIST b))} {os : Stk S} {n σ h} {c g s hf}
                 {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
             → (V : VRelated (call (kfold {at = pa} ds′ (LIST b) alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
             → monoidFold? ds′ (LIST b) alg ≡ just (mfold c g s hf)
             → CIn (call (kfold {at = pa} ds′ (LIST b) alg) ⨾ k) → (k ≡ halted → ⊥)
             → StepI (call (kfold {at = pa} ds′ (LIST b) alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
             → SumStep k r es os c′ r′ m′ n′ t σ
    sum-step {ds′ = ds′} {b = b} {pa = pa} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} V inv inj sf C nh st =
      case monoidFold-inv ds′ (LIST b) alg sf of λ where
        (monoid-inv sa) → own-step V inv inj C nh st (foldPath {ds = ds′} {at = pa} sa (see es) v n (ctx es refl os k r))
                            (λ fR → sum-call A V inv inj sf plus (MonoidAlg.addS sa) (MonoidAlg.genS sa) fR)

    -- ★★ (D798) A COUNTER'S
    nat-step : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ NAT (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt NAT)} {os : Stk S} {n σ h} {c g s hf}
                 {sh′ U″} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ t}
             → (V : VRelated (call (kfold {at = pa} ds′ NAT alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
             → monoidFold? ds′ NAT alg ≡ just (mfold c g s hf)
             → CIn (call (kfold {at = pa} ds′ NAT alg) ⨾ k) → (k ≡ halted → ⊥)
             → StepI (call (kfold {at = pa} ds′ NAT alg) ⨾ k) r (es ∥ v ∷ˢ os) n t c′ r′ m′ n′
             → SumStep k r es os c′ r′ m′ n′ t σ
    nat-step {ds′ = ds′} {pa = pa} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {n = n} V inv inj sf C nh st =
      case monoidFold-inv ds′ NAT alg sf of λ where
        (monoid-nat na) → own-step V inv inj C nh st (foldNatPath {ds = ds′} {at = pa} na (see es) v n (ctx es refl os k r))
                            (λ fR → nat-call A V inv inj sf plus (NatAlg.addS na) fR)
