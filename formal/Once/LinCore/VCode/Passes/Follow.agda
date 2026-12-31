-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Follow — plan 0.159 P1, the pass layer: ★ WHAT A PASS OWES, AND THE JOINT.
--
-- `PassSim P P′ v₀ v₀′`: a VCode run of `P` from `v₀` is one of `P′` from `v₀′` (each at its own frame sizes):
-- for every `N` whose residue's trace (`VCode.Trace.Residue`) is given an `M` with the same observables (halted, ending,
-- event log), the old control steps within a factor `suc K` of the new ones, and the new run's trace. (Given the trace: a
-- pass that moves an instruction is right only on a run in which it does not fault, B4.) A pass may join blocks (fewer jumps: the factor) and drop a load nothing reads (the old run, which the
-- source's run gives, does not fault there).
--
-- `follow`: a `VLoweredT` of `P` and a `PassSim` give a `VLoweredT` of `P′`. So the passes owe one `PassSim`,
-- VCode to VCode, and no statement about the source.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _*_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-trans; *-monoʳ-≤; *-assoc; +-monoʳ-≤; n≤1+n)
open import Data.Bool using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.List.Base using (List)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; LocState; ending)
import Data.Nat
import Data.Nat.Properties

module Once.LinCore.VCode.Passes.Follow (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; LTm; One)
open import Once.LinCore.Events.Total fmt ans bw using (World; module World)
open import Once.LinCore.Apex.Lowered fmt ans bw using (Final; f-end; f-halt)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
import Once.LinCore.VCode.Layers
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.LoweredWithTrace

-- (plan 0.159 B3) a pass's control steps, a round more on each side
ctrl-suc : ∀ K {a b} → a ≤ suc K * b → suc a ≤ suc K * suc b
ctrl-suc K {a} {b} c = s≤s (≤-trans c (+-monoʳ-≤ b (*-monoʳ-≤ K (n≤1+n b))))

module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  private
    module L = Once.LinCore.VCode.Layers fmt ans bw
    St : (VFun ℕ → ℕ) → Set
    St fr = Machine.VState {FS} {ℕ} Data.Nat._≟_ ldConst fr

  -- the observables, the control steps and the residue's trace of `N` steps, at frame sizes `fr`
  ObsAt : ∀ fr → List (VFun ℕ) → ℕ → St fr → Bool × (Bool × Bool) × List SigOpEvent
  ObsAt fr P N v = L.Obs {FS} ldConst fr (L.locOf {FS} ldConst fr (Machine.stepsS {FS} {ℕ} Data.Nat._≟_ ldConst fr P N v))

  CtrlsAt : ∀ fr → List (VFun ℕ) → ℕ → St fr → ℕ
  CtrlsAt fr P N v = L.vctrls {FS} ldConst fr P N v

  TrAt : ∀ fr → List (VFun ℕ) → ℕ → St fr → Set
  TrAt fr P N v = Once.LinCore.VCode.Trace.Residue.VR.Tr fmt {FS} ldConst fr P N v

  -- ★★ what a pass owes: for a run whose residue's trace is given (the source's runs have it, `VLoweredT`), one of the
  -- passed program to the same observables, its control steps no fewer than within the factor, its trace
  record Matched (fr fr′ : VFun ℕ → ℕ) (P P′ : List (VFun ℕ)) (v₀ : St fr) (v₀′ : St fr′) (K N : ℕ) : Set where
    constructor matched
    field
      M    : ℕ
      obs  : ObsAt fr′ P′ M v₀′ ≡ ObsAt fr P N v₀
      ctrl : CtrlsAt fr P N v₀ ≤ suc K * CtrlsAt fr′ P′ M v₀′
      tr   : TrAt fr′ P′ M v₀′

  record PassSim (fr fr′ : VFun ℕ → ℕ) (P P′ : List (VFun ℕ)) (v₀ : St fr) (v₀′ : St fr′) : Set where
    field
      K     : ℕ
      match : ∀ N → TrAt fr P N v₀ → Matched fr fr′ P P′ v₀ v₀′ K N

  -- ★ passes compose: the factors multiply
  pass-trans : ∀ {fr₁ fr₂ fr₃ P₁ P₂ P₃ v₁ v₂ v₃} → PassSim fr₁ fr₂ P₁ P₂ v₁ v₂ → PassSim fr₂ fr₃ P₂ P₃ v₂ v₃ → PassSim fr₁ fr₃ P₁ P₃ v₁ v₃
  pass-trans {fr₁} {fr₂} {fr₃} {P₁} {P₂} {P₃} {v₁} {v₂} {v₃} A B = record { K = K₂ + K₁ * suc K₂ ; match = go }
    where
      K₁ = PassSim.K A
      K₂ = PassSim.K B
      go : ∀ N → TrAt fr₁ P₁ N v₁ → Matched fr₁ fr₃ P₁ P₃ v₁ v₃ (K₂ + K₁ * suc K₂) N
      go N t = matched (Matched.M b) (trans (Matched.obs b) (Matched.obs a))
                 (≤-trans (Matched.ctrl a)
                   (subst (λ x → suc K₁ * CtrlsAt fr₂ P₂ (Matched.M a) v₂ ≤ x) (sym (*-assoc (suc K₁) (suc K₂) (CtrlsAt fr₃ P₃ (Matched.M b) v₃)))
                          (*-monoʳ-≤ (suc K₁) (Matched.ctrl b))))
                 (Matched.tr b)
        where
          a = PassSim.match A N t
          b = PassSim.match B (Matched.M a) (Matched.tr a)

  -- ★ a pass that changes nothing
  pass-refl : ∀ {fr P v} → PassSim fr fr P P v v
  pass-refl {fr} {P} {v} = record { K = 0 ; match = λ N t → matched N refl
                                      (subst (λ x → CtrlsAt fr P N v ≤ x) (sym (Data.Nat.Properties.+-identityʳ (CtrlsAt fr P N v))) Data.Nat.Properties.≤-refl) t }

  -- (B4) a pass's simulation at equal sizings, programs and starts (`Passes.Owed`)
  pass-at : ∀ {fr fr₁ fr′ P P₁ P′ P₁′ v v₁ v′ v₁′} (e : fr ≡ fr₁) → P ≡ P₁ → P′ ≡ P₁′ → subst St e v ≡ v₁ → v′ ≡ v₁′
          → PassSim fr₁ fr′ P₁ P₁′ v₁ v₁′ → PassSim fr fr′ P P′ v v′
  pass-at refl refl refl refl refl S = S

module _ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr fr′ : VFun ℕ → ℕ) where
  private
    module M  = Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr
    module M′ = Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr′
    module L = Once.LinCore.VCode.Layers fmt ans bw
    module Y where
      locOf   = L.locOf {FS} ldConst fr
      vctrls  = L.vctrls {FS} ldConst fr
      VEndLeft = L.VEndLeft {FS} ldConst fr
      VLowered = L.VLowered {FS} ldConst fr
      module VLowered = L.VLowered
    module Y′ where
      locOf   = L.locOf {FS} ldConst fr′
      vctrls  = L.vctrls {FS} ldConst fr′
      VEndLeft = L.VEndLeft {FS} ldConst fr′
      VLowered = L.VLowered {FS} ldConst fr′
    module T  = Once.LinCore.VCode.Trace.LoweredWithTrace.T fmt ans bw {FS} ldConst fr
    module T′ = Once.LinCore.VCode.Trace.LoweredWithTrace.T fmt ans bw {FS} ldConst fr′

  -- ★★ THE JOINT
  module _ {Γ} {ds : Defs Γ} {f : LTm Γ One One} {W : World} {σ₀ : World.WSt W}
           (VT : T.VLoweredT ds f W σ₀) (P′ : List (VFun ℕ)) (v₀′ : M′.VState)
           (S : PassSim ldConst fr fr′ (Y.VLowered.vprog (T.VLoweredT.V VT)) P′ (Y.VLowered.v-start (T.VLoweredT.V VT)) v₀′) where
    private
      V  = T.VLoweredT.V VT
      P  = Y.VLowered.vprog V
      v₀ = Y.VLowered.v-start V
      module S = PassSim S

      module R = Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P

      Tr : ℕ → Set
      Tr N = R.Tr N v₀

      halted-eq : ∀ {N} (m : Matched ldConst fr fr′ P P′ v₀ v₀′ S.K N) → LocState.halted (Y′.locOf (M′.stepsS P′ (Matched.M m) v₀′)) ≡ LocState.halted (Y.locOf (M.stepsS P N v₀))
      halted-eq m = cong proj₁ (Matched.obs m)

      ending-eq : ∀ {N} (m : Matched ldConst fr fr′ P P′ v₀ v₀′ S.K N) → ending (Y′.locOf (M′.stepsS P′ (Matched.M m) v₀′)) ≡ ending (Y.locOf (M.stepsS P N v₀))
      ending-eq m = cong (λ o → proj₁ (proj₂ o)) (Matched.obs m)

      log-eq : ∀ {N} (m : Matched ldConst fr fr′ P P′ v₀ v₀′ S.K N) → LocState.ev-log (Y′.locOf (M′.stepsS P′ (Matched.M m) v₀′)) ≡ LocState.ev-log (Y.locOf (M.stepsS P N v₀))
      log-eq m = cong (λ o → proj₂ (proj₂ o)) (Matched.obs m)

      -- a state that runs is before one that has halted, so its run's trace is a part
      before : ∀ {N N₀} → LocState.halted (Y.locOf (M.stepsS P N v₀)) ≡ true → LocState.halted (Y.locOf (M.stepsS P N₀ v₀)) ≡ false → Tr N → Tr N₀
      before {N} {N₀} h h₀ t j lt = t j (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≮⇒≥ late))
        where
          late : Data.Nat._<_ N N₀ → ⊥
          late l = t≢f (trans (sym h) (trans (cong (λ σ → LocState.halted (Y.locOf σ)) same) h₀))
            where
              t≢f : true ≡ false → ⊥
              t≢f ()
              same : M.stepsS P N v₀ ≡ M.stepsS P N₀ v₀
              same = trans (sym (R.frozens (Data.Nat._∸_ N₀ N) (M.stepsS P N v₀) h))
                           (trans (sym (R.steps-+ N (Data.Nat._∸_ N₀ N) v₀)) (cong (λ n → M.stepsS P n v₀) (Data.Nat.Properties.m+[n∸m]≡n (Data.Nat.Properties.<⇒≤ l))))

      end-left : ∀ {T sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T} (fin : Final c′ r′) {N} (m : Matched ldConst fr fr′ P P′ v₀ v₀′ S.K N)
               → LocState.halted (Y.locOf (M.stepsS P N v₀)) ≡ true → Tr N → Y.VEndLeft P v₀ fin N → Y′.VEndLeft P′ v₀′ fin (Matched.M m)
      end-left f-end  {N} m hN t (N₀ , h , e) = Matched.M m₀ , trans (halted-eq m₀) h , trans (ending-eq m) (trans e (cong (λ b → (true , b)) (sym (cong proj₂ (ending-eq m₀)))))
        where m₀ = S.match N₀ (before {N} {N₀} hN h t)
      end-left f-halt {N} m hN t (N₀ , h , e) = Matched.M m₀ , trans (halted-eq m₀) h , trans (ending-eq m) (trans e (sym (ending-eq m₀)))
        where m₀ = S.match N₀ (before {N} {N₀} hN h t)

    V′ : Y′.VLowered ds f W σ₀
    V′ = record
      { vprog   = P′
      ; v-start = v₀′
      ; ends    = λ run w fin →
          let E = Y.VLowered.ends V run w fin ; t = T.VLoweredT.ends-tr VT run w fin ; m = S.match (proj₁ E) t
          in Matched.M m , trans (halted-eq m) (proj₁ (proj₂ E)) , trans (log-eq m) (proj₁ (proj₂ (proj₂ E)))
                         , end-left fin m (proj₁ (proj₂ E)) t (proj₂ (proj₂ (proj₂ E)))
      ; rate    = S.K + Y.VLowered.rate V * suc S.K
      ; from-startC = λ run w →
          let E = Y.VLowered.from-startC V run w ; m = S.match (proj₁ E) (T.VLoweredT.from-tr VT run w) ; r = Y.VLowered.rate V
          in Matched.M m , trans (log-eq m) (proj₁ (proj₂ E))
                         , ≤-trans (proj₂ (proj₂ E))
                             (subst (λ x → suc r * suc (Y.vctrls P (proj₁ E) v₀) ≤ x) (sym (*-assoc (suc r) (suc S.K) (suc (Y′.vctrls P′ (Matched.M m) v₀′))))
                                    (*-monoʳ-≤ (suc r) (ctrl-suc S.K (Matched.ctrl m))))
      }

    follow : T′.VLoweredT ds f W σ₀
    follow = record
      { V       = V′
      ; ends-tr = λ run w fin → Matched.tr (S.match (proj₁ (Y.VLowered.ends V run w fin)) (T.VLoweredT.ends-tr VT run w fin))
      ; from-tr = λ run w → Matched.tr (S.match (proj₁ (Y.VLowered.from-startC V run w)) (T.VLoweredT.from-tr VT run w))
      }
