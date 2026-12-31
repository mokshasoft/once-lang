-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Follow — plan 0.159 P1, the pass layer: ★ WHAT A PASS OWES, AND THE JOINT.
--
-- `PassSim P P′ v₀ v₀′`: a VCode run of `P` from `v₀` is one of `P′` from `v₀′` (each at its own frame sizes):
-- for every `N` an `N′` with the same observables (halted, ending, event log), the old control steps within a
-- factor `suc K` of the new ones, and the residue's trace (`VCode.Trace.Residue`) of the old run giving the new
-- one's. A pass may join blocks (fewer jumps: the factor) and drop a load nothing reads (the old run, which the
-- source's run gives, does not fault there).
--
-- `follow`: a `VLoweredT` of `P` and a `PassSim` give a `VLoweredT` of `P′`. So the passes owe one `PassSim`,
-- VCode to VCode, and no statement about the source.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _*_; _≤_; s≤s)
open import Data.Nat.Properties using (≤-trans; *-monoʳ-≤; *-assoc; +-monoʳ-≤; n≤1+n)
open import Data.Bool using (Bool; true)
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

  -- ★★ what a pass owes
  record PassSim (fr fr′ : VFun ℕ → ℕ) (P P′ : List (VFun ℕ)) (v₀ : St fr) (v₀′ : St fr′) : Set where
    field
      K    : ℕ
      at   : ℕ → ℕ
      obs  : ∀ N → ObsAt fr′ P′ (at N) v₀′ ≡ ObsAt fr P N v₀
      ctrl : ∀ N → CtrlsAt fr P N v₀ ≤ suc K * CtrlsAt fr′ P′ (at N) v₀′
      tr   : ∀ N → TrAt fr P N v₀ → TrAt fr′ P′ (at N) v₀′

  -- ★ passes compose: the factors multiply
  pass-trans : ∀ {fr₁ fr₂ fr₃ P₁ P₂ P₃ v₁ v₂ v₃} → PassSim fr₁ fr₂ P₁ P₂ v₁ v₂ → PassSim fr₂ fr₃ P₂ P₃ v₂ v₃ → PassSim fr₁ fr₃ P₁ P₃ v₁ v₃
  pass-trans {fr₁} {fr₂} {fr₃} {P₁} {P₂} {P₃} {v₁} {v₂} {v₃} A B = record
    { K    = PassSim.K B + PassSim.K A * suc (PassSim.K B)
    ; at   = λ N → PassSim.at B (PassSim.at A N)
    ; obs  = λ N → trans (PassSim.obs B (PassSim.at A N)) (PassSim.obs A N)
    ; ctrl = λ N → ≤-trans (PassSim.ctrl A N)
                     (subst (λ x → suc (PassSim.K A) * CtrlsAt fr₂ P₂ (PassSim.at A N) v₂ ≤ x)
                            (sym (*-assoc (suc (PassSim.K A)) (suc (PassSim.K B)) (CtrlsAt fr₃ P₃ (PassSim.at B (PassSim.at A N)) v₃)))
                            (*-monoʳ-≤ (suc (PassSim.K A)) (PassSim.ctrl B (PassSim.at A N))))
    ; tr   = λ N t → PassSim.tr B (PassSim.at A N) (PassSim.tr A N t)
    }

  -- ★ a pass that changes nothing
  pass-refl : ∀ {fr P v} → PassSim fr fr P P v v
  pass-refl {fr} {P} {v} = record { K = 0 ; at = λ N → N ; obs = λ N → refl
                                  ; ctrl = λ N → subst (λ x → CtrlsAt fr P N v ≤ x) (sym (Data.Nat.Properties.+-identityʳ (CtrlsAt fr P N v))) (Data.Nat.Properties.≤-refl)
                                  ; tr = λ N t → t }

  -- (plan 0.159 route 1) no pass: the same sizing, program and start, up to equations (`Passes.Owed`, where `Passes.Compiled.noPass?` holds)
  pass-eq : ∀ {fr fr′ P P′ v v′} (e : fr ≡ fr′) → P ≡ P′ → subst St e v ≡ v′ → PassSim fr fr′ P P′ v v′
  pass-eq refl refl refl = pass-refl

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

      halted-eq : ∀ N → LocState.halted (Y′.locOf (M′.stepsS P′ (S.at N) v₀′)) ≡ LocState.halted (Y.locOf (M.stepsS P N v₀))
      halted-eq N = cong proj₁ (S.obs N)

      ending-eq : ∀ N → ending (Y′.locOf (M′.stepsS P′ (S.at N) v₀′)) ≡ ending (Y.locOf (M.stepsS P N v₀))
      ending-eq N = cong (λ o → proj₁ (proj₂ o)) (S.obs N)

      log-eq : ∀ N → LocState.ev-log (Y′.locOf (M′.stepsS P′ (S.at N) v₀′)) ≡ LocState.ev-log (Y.locOf (M.stepsS P N v₀))
      log-eq N = cong (λ o → proj₂ (proj₂ o)) (S.obs N)

      faulted-eq : ∀ N → LocState.faulted (Y′.locOf (M′.stepsS P′ (S.at N) v₀′)) ≡ LocState.faulted (Y.locOf (M.stepsS P N v₀))
      faulted-eq N = cong proj₂ (ending-eq N)

      end-left : ∀ {T sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ T} (fin : Final c′ r′) N → Y.VEndLeft P v₀ fin N → Y′.VEndLeft P′ v₀′ fin (S.at N)
      end-left f-end  N (N₀ , h , e) = S.at N₀ , trans (halted-eq N₀) h , trans (ending-eq N) (trans e (cong (λ b → (true , b)) (sym (faulted-eq N₀))))
      end-left f-halt N (N₀ , h , e) = S.at N₀ , trans (halted-eq N₀) h , trans (ending-eq N) (trans e (sym (ending-eq N₀)))

    V′ : Y′.VLowered ds f W σ₀
    V′ = record
      { vprog   = P′
      ; v-start = v₀′
      ; ends    = λ run w fin →
          let E = Y.VLowered.ends V run w fin ; N = proj₁ E
          in S.at N , trans (halted-eq N) (proj₁ (proj₂ E)) , trans (log-eq N) (proj₁ (proj₂ (proj₂ E)))
                    , end-left fin N (proj₂ (proj₂ (proj₂ E)))
      ; rate    = S.K + Y.VLowered.rate V * suc S.K
      ; from-startC = λ run w →
          let E = Y.VLowered.from-startC V run w ; N = proj₁ E ; r = Y.VLowered.rate V
          in S.at N , trans (log-eq N) (proj₁ (proj₂ E))
                    , ≤-trans (proj₂ (proj₂ E))
                        (subst (λ x → suc r * suc (Y.vctrls P N v₀) ≤ x) (sym (*-assoc (suc r) (suc S.K) (suc (Y′.vctrls P′ (S.at N) v₀′))))
                               (*-monoʳ-≤ (suc r) (ctrl-suc S.K (S.ctrl N))))
      }

    follow : T′.VLoweredT ds f W σ₀
    follow = record
      { V       = V′
      ; ends-tr = λ run w fin → S.tr (proj₁ (Y.VLowered.ends V run w fin)) (T.VLoweredT.ends-tr VT run w fin)
      ; from-tr = λ run w → S.tr (proj₁ (Y.VLowered.from-startC V run w)) (T.VLoweredT.from-tr VT run w)
      }
