-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.ArmPops — plan 0.159, ana Part B, B3: a while's arm's pops. The image passes them (views,
-- as their types show: `While.Pops`); the names pass them (names only).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (≤-reflexive)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map)
import Data.List.Base
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.All.Properties using (++⁻ˡ; ++⁻ʳ)
open import Function.Base using (case_of_)
open import Data.Product using (Σ; _,_; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Step.ArmPops
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (_⊗t_; One; Defs; LTm)
open import Once.LinCore.Core.TypeEquality fmt using (eqT-refl)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; end)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; sh-epop)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; _⟫_; loops; stepsI-++; loops-++)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; vw; ln; Stk; _∥_; _∣_)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; inv-stepH)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; ios)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (NoAlloc; inj-keep; inj-less; invH-unique; Mute; mute-nio)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Compile.While fmt bw using (Pops; p0; p1; popsC; lentShape; PopsV; pv; pvn; popsV; popsOK; consP)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nms; Nm; _∥ₙ_; Kont; module Lowering)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ; module In)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
import Once.LinCore.VCode.Compile.While
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Base.Relation
import Once.IR.Semantics.Event

------------------------------------------------------------------------
-- 1. ★ THE IMAGE PASSES AN ARM'S POPS: each a view's (no lent slot has the type `Pops` pops)
------------------------------------------------------------------------

private
  t≢f : true ≡ false → ⊥
  t≢f ()

lent-no : ∀ {E X Es} → lentShape (E ⊗t X) (E ∷ Es) ≡ false → ⊥
lent-no {E} e = t≢f (trans (sym (eqT-refl E)) e)

popSl : ∀ {Es Es′} → Pops Es Es′ → Slots Es → Slots Es′
popSl p0       es          = es
popSl (p1 e q) (vw x es)   = popSl q es
popSl (p1 e q) (ln {E₁} {X₁} {Es₁} v x es) = ⊥-elim (lent-no {E₁} {X₁} {Es₁} e)

popsI : ∀ {T Es Es′ O} (q : Pops Es Es′) {r : Ret (Es′ ∣ O) T} (es : Slots Es) {os : Stk O} {n}
      → StepsI (popsC {O = O} q) r (es ∥ os) n [] end r (popSl q es ∥ os) n
popsI p0       es          = done
popsI (p1 e q) (vw x es)   = StepI.i-shuffle sh-epop ⟫ popsI q es
popsI (p1 e q) (ln {E₁} {X₁} {Es₁} v x es) = ⊥-elim (lent-no {E₁} {X₁} {Es₁} e)

popsI-loops : ∀ {T Es Es′ O} (q : Pops Es Es′) {r : Ret (Es′ ∣ O) T} (es : Slots Es) {os : Stk O} {n}
            → loops (popsI q {r = r} es {os = os} {n = n}) ≡ 0
popsI-loops p0       es          = refl
popsI-loops (p1 e q) (vw x es)   = popsI-loops q es
popsI-loops (p1 e q) (ln {E₁} {X₁} {Es₁} v x es) = ⊥-elim (lent-no {E₁} {X₁} {Es₁} e)

-- the lowering reads an arm's pops as pops (`Lower.isPops`)
private
  consP-ok : ∀ {E Es O T} {c : Codeᴵ (Es ∣ O) T} (b : Bool) (e′ : lentShape E Es ≡ b) → lentShape E Es ≡ false
           → (v : PopsV c) → popsOK v ≡ true → popsOK (consP {E} {Es} b e′ v) ≡ true
  consP-ok false e′ e (pv q) o = refl
  consP-ok false e′ e pvn    ()
  consP-ok true  e′ e v      o = ⊥-elim (t≢f (trans (sym e′) e))

pops-ok : ∀ {Es Es′ O} (q : Pops Es Es′) → popsOK (popsV (popsC {O = O} q)) ≡ true
pops-ok p0       = refl
pops-ok (p1 {E} {Es} e q) = consP-ok (lentShape E Es) refl e (popsV (popsC q)) (pops-ok q)

-- ★ a run allocating nothing keeps the placement one-to-one
inj-steps : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m m′ n n′ t h θ}
          → StepsI c r m n t c′ r′ m′ n′ → InvH m r n h → NoAlloc t → Inj θ h
          → ∀ {h′} → InvH m′ r′ n′ h′ → Inj θ h′
inj-steps done inv na inj inv′ = inj-less inj (λ i → ≤-reflexive (invH-unique inv′ inv i))
inj-steps (_⟫_ {t₁ = t₁} x rest) inv na inj inv′ =
  inj-steps rest (proj₂ (inv-stepH x inv)) (++⁻ʳ t₁ na) (inj-keep x inv (++⁻ˡ t₁ na) inj (proj₂ (inv-stepH x inv))) inv′

-- a path past steps that enter no loop: its loops the rest's
withLoops : ∀ {T sh₀ sh₁ sh₂ U₀ U₁ U₂} {c₀ : Codeᴵ sh₀ U₀} {r₀ : Ret U₀ T} {m₀ n₀ t₁} {c₁ : Codeᴵ sh₁ U₁} {r₁ : Ret U₁ T} {m₁ n₁ t₂}
              {c₂ : Codeᴵ sh₂ U₂} {r₂ : Ret U₂ T} {m₂ n₂}
          → (a : StepsI c₀ r₀ m₀ n₀ t₁ c₁ r₁ m₁ n₁) → loops a ≡ 0 → (b : StepsI c₁ r₁ m₁ n₁ t₂ c₂ r₂ m₂ n₂)
          → Σ (StepsI c₀ r₀ m₀ n₀ (t₁ Data.List.Base.++ t₂) c₂ r₂ m₂ n₂) λ p → loops p ≡ loops b
withLoops a e b = stepsI-++ a b , trans (loops-++ a b) (cong (_+ loops b) e)

-- a mute stretch adds nothing to the log
log-mute : ∀ (lg : List Once.IR.Semantics.Event.SigOpEvent) {t} → All Mute t → lg ≡ lg Data.List.Base.++ map ioEvent (ios t)
log-mute lg mt = sym (trans (cong (λ z → lg Data.List.Base.++ map ioEvent z) (mute-nio mt)) (++-identityʳ lg))

-- a Bool's two cases, each with its equation
bsplitT : ∀ {ℓ} {P : Set ℓ} (b : Bool) → (b ≡ true → P) → (b ≡ false → P) → P
bsplitT true  t f = t refl
bsplitT false t f = f refl

module AE {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Lowering U ncty using (tlA; lowC)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (SizedA)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (EnvN; BelowA)

  -- the environment's names past the pops (by `tlA`, as `Lower.lowI`'s `epop` reads them)
  popE : ∀ {Es Es′} → Pops Es Es′ → All (λ _ → Nm) Es → All (λ _ → Nm) Es′
  popE p0       en = en
  popE (p1 _ q) en = popE q (tlA en)

  -- the names past the pops under a top of type `A`: `A` said, a name alone leaves it open (PERFORMANCE.md 1.1, 14)
  popT : ∀ A {Es Es′ S} → Pops Es Es′ → All (λ _ → Nm) Es → Nm → All (λ _ → Nm) S → Nms (Es′ ∣ A ∷ S)
  popT A q en na on = popE q en ∥ₙ (na ∷ on)

  popN : ∀ {Es Es′ O} → Pops Es Es′ → Nms (Es ∣ O) → Nms (Es′ ∣ O)
  popN q nm = popE q (Nms.envN nm) ∥ₙ Nms.opdN nm

  lowC-pops : ∀ {Es Es′ O} (q : Pops Es Es′) (nm : Nms (Es ∣ O)) (ec : CIn (popsC {O = O} q)) (K : Kont (Es′ ∣ O)) σ
            → lowC nm (popsC q) ec K σ ≡ K (popN q nm) σ
  lowC-pops p0       nm ec        K σ = refl
  lowC-pops (p1 _ q) nm (ei , ec) K σ = lowC-pops q (tlA (Nms.envN nm) ∥ₙ Nms.opdN nm) ec K σ

  envN-pops : ∀ {rd e Es Es′} (q : Pops Es Es′) (en : All (λ _ → Nm) Es) (es : Slots Es)
            → EnvN rd e en es → EnvN rd e (popE q en) (popSl q es)
  envN-pops p0       en       es          c       = c
  envN-pops (p1 _ q) (n ∷ en) (vw x es)   (_ , c) = envN-pops q en es c
  envN-pops (p1 e q) (n ∷ en) (ln {E₁} {X₁} {Es₁} v x es) _       = ⊥-elim (lent-no {E₁} {X₁} {Es₁} e)

  belowE-pops : ∀ {c Es Es′} (q : Pops Es Es′) (en : All (λ _ → Nm) Es) → BelowA c en → BelowA c (popE q en)
  belowE-pops p0       en       b       = b
  belowE-pops (p1 _ q) (n ∷ en) (_ , b) = belowE-pops q en b

  sizedE-pops : ∀ {Es Es′} (q : Pops Es Es′) (en : All (λ _ → Nm) Es) → SizedA en → SizedA (popE q en)
  sizedE-pops p0       en       z       = z
  sizedE-pops (p1 _ q) (n ∷ en) (_ , z) = sizedE-pops q en z
