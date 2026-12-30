-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.RelatedEnv — plan 0.159 ana B4: ★ THE RELATION READS THE ENVIRONMENT POINTWISE
-- (`related-env`): a state the relation holds at, and a state with the same code, blocks, frame, memory and
-- stack and an environment pointwise equal — the relation holds there too, its placement kept. (`HereV` reads the
-- environment only through `CfgN`'s `gets`; `KR` reads the stack and the suspensions' saved environments.)
-- The sinking's run (`Machine.SinkPlace.sinkC-eqv`) ends at such a state.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue; LocState; module LocState)
import Data.Nat

module Once.LinCore.VCode.Sim.RelatedEnv
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; Slots; Cfg; _∥_; []ᵉ; vw; ln; []ˢ; _∷ˢ_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nms; _∥ₙ_)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Relation

module RE {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; Mem; module Mem)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; module VRelated; VPnt; vp-low; vp-disp; vp-halt; HereV; KR; T₀; ptF; ptK; rdOf)

  -- ★ names read pointwise
  gets-ext : ∀ e e′ → (∀ y → e y ≡ e′ y) → ∀ ns → gets e ns ≡ gets e′ ns
  gets-ext e e′ q []       = refl
  gets-ext e e′ q (n ∷ ns) =
    cong₂ (λ a b → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing b) nothing a) (q n) (gets-ext e e′ q ns)

  valN-ext : ∀ {rd e e′ A} {v} → (∀ y → e y ≡ e′ y) → ∀ ns → ValN rd e {A} ns v → ValN rd e′ ns v
  valN-ext {e = e} {e′} q ns (w , g , p) = w , trans (sym (gets-ext e e′ q ns)) g , p

  envN-ext : ∀ {rd e e′ Es} → (∀ y → e y ≡ e′ y) → ∀ (ns : All _ Es) (es : Slots Es) → EnvN rd e ns es → EnvN rd e′ ns es
  envN-ext q []       []ᵉ         _       = tt
  envN-ext q (n ∷ ns) (vw v es)   (p , r) = valN-ext q n p , envN-ext q ns es r
  envN-ext q (n ∷ ns) (ln v x es) (p , r) = valN-ext q n p , envN-ext q ns es r

  stkN-ext : ∀ {rd e e′ S} → (∀ y → e y ≡ e′ y) → ∀ (ns : All _ S) (os : Stk S) → StkN rd e ns os → StkN rd e′ ns os
  stkN-ext q []       []ˢ       _       = tt
  stkN-ext q (n ∷ ns) (v ∷ˢ os) (p , r) = valN-ext q n p , stkN-ext q ns os r

  cfgN-ext : ∀ {rd e e′ sh} → (∀ y → e y ≡ e′ y) → ∀ (nm : Nms sh) (m : Cfg sh) → CfgN rd e nm m → CfgN rd e′ nm m
  cfgN-ext q (en ∥ₙ on) (es ∥ os) (p , r) = envN-ext q en es p , stkN-ext q on os r

  -- the states: equal but for their environments, pointwise equal
  record EnvOnly (σ τ : VState) : Set where
    constructor env-only
    field
      o-cd : VState.code τ ≡ VState.code σ
      o-bl : VState.blocks τ ≡ VState.blocks σ
      o-fr : VState.frame τ ≡ VState.frame σ
      o-mm : VState.vmem τ ≡ VState.vmem σ
      o-st : VState.stack τ ≡ VState.stack σ
      o-en : ∀ y → VState.env σ y ≡ VState.env τ y

  -- (the placement read against the memory)
  cfg-at : ∀ {σ τ sh} θ (nm : Nms sh) (m : Cfg sh) → EnvOnly σ τ → CfgN (rdOf θ σ) (VState.env σ) nm m → CfgN (rdOf θ τ) (VState.env τ) nm m
  cfg-at {σ} {τ} θ nm m (env-only _ _ _ mq _ eq) c =
    subst (λ mm → CfgN (θ , LocState.heapMem (Mem.loc mm) , Mem.alloc mm) (VState.env τ) nm m) (sym mq) (cfgN-ext eq nm m c)

  here-env : ∀ {sh U′} {c : Codeᴵ sh U′} {σ τ} θ (p : VPnt c) (m : Cfg sh) → EnvOnly σ τ → HereV θ p m σ → HereV θ p m τ
  here-env θ (vp-low ρ L) m o (cq , bq , fq , cf , bl) =
    trans (EnvOnly.o-cd o) cq , trans (EnvOnly.o-bl o) bq , trans (EnvOnly.o-fr o) fq , cfg-at θ _ m o cf , bl
  here-env θ (vp-disp ρ L x nT) m o (cq , bq , fq , cf , sz) =
    trans (EnvOnly.o-cd o) cq , trans (EnvOnly.o-bl o) bq , trans (EnvOnly.o-fr o) fq , cfg-at θ nT m o cf , sz
  here-env θ vp-halt m o ()

  -- ★★ the relation, at a state equal but for its environment, pointwise equal
  related-env : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {σ τ}
              → EnvOnly σ τ → (V : VRelated c r m n σ) → Σ (VRelated c r m n τ) λ W → VRelated.v-θ W ≡ VRelated.v-θ V
  related-env {r = r} {σ = σ} {τ} o V = record
      { v-θ    = VRelated.v-θ V
      ; v-pt   = VRelated.v-pt V
      ; v-here = here-env (VRelated.v-θ V) (VRelated.v-pt V) _ o (VRelated.v-here V)
      ; v-kr   = subst₂ (λ mm st → KR (VRelated.v-θ V , LocState.heapMem (Mem.loc mm) , Mem.alloc mm) (ptF (VRelated.v-pt V)) (ptK (VRelated.v-pt V)) r st)
                        (sym (EnvOnly.o-mm o)) (sym (EnvOnly.o-st o)) (VRelated.v-kr V)
      ; v-run  = trans (cong (λ mm → LocState.halted (Mem.loc mm)) (EnvOnly.o-mm o)) (VRelated.v-run V)
      } , refl
