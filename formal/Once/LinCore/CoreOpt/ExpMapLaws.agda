-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.ExpMapLaws — plan 0.159 T4d, the `ana` lever (part A): ★ THE LAW OF
-- `CoreOpt.ExpMap`, at the core's meaning. The converted closure's environment computes the found
-- closure, whose calls are its body on what is left of the operand (`fd-K`: `KnownClosureLaws.fd-sound`
-- and `fd-call`, at `Laws.KT`'s relation for an owning closure's known body); the converting closure's
-- call is its owned form (`own-≈`, D493), and that form, a chain of conversions around the call, is the
-- chain around the found closure's body (`mp-call`, by induction on the chain); with the known tags
-- taken (`kt-sound`), both closures mean the same function (`exp-call`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.ExpMapLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; Lg)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; ret-bind; _≈[_]_; ≈-≈R; own-≈)
open import Once.LinCore.CoreOpt.MonadLaws fmt ans using (fmap-bind; fmap-R)
open import Once.LinCore.CoreOpt.Rewrite fmt using (kωᶜ)
open import Once.LinCore.CoreOpt.Laws fmt ans using (lg-coh; KT)
open import Once.LinCore.CoreOpt.KnownTag fmt using (kt)
open import Once.LinCore.CoreOpt.KnownTagLaws fmt ans using (kt-sound)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Kc; kc-c; kc-l; kc-loop; kc-loopE; kcOne?; bodyTm; Pos; here; Fd; fd-k; fd-f; fd-g; fd-l; fd-r; fd-b; fdX; fdRest; fdBody; fdOne?; enTm)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM; ok-map)
open import Once.LinCore.CoreOpt.KnownClosureLaws fmt ans using (fnD; putF; fd-sound; fd-call; module Found)
open import Once.LinCore.CoreOpt.ExpMap fmt

module _ {Γ : Cx} (ρ : Env Γ) where

  -- the found closure's call, as a term at its level, is the same call as a body at none
  -- (when it has one: a lent fold's call reads its environment, `kc-loopE`)
  OneCall : ∀ {E X g A B} → Tm Γ E (X ⊗t A) B → LTm Γ (X ⊗t A) B → Set
  OneCall {E} {X} {A = A} c b = ∀ (e : ⟦ E ⟧) (z : ⟦ X ⟧) (a : ⟦ A ⟧) → Lᶜ ρ c e (z , a) ≈ Lᶜ ρ b tt (z , a)

  one-callK : ∀ {E X g A B} {c : Tm Γ E X (Fn many g A B)} (k : Kc c) → OkM (OneCall {g = g} (bodyTm k)) (kcOne? k)
  one-callK (kc-c b₀ γ)    = λ e z a → ≈-refl
  one-callK (kc-l t γ)     = λ e z a → >>=-cong (>>=-cong ≈-refl (λ { (u , v) → ≈-refl })) (λ { (u , v) → ≈-refl })
  one-callK (kc-loop c b)  = λ e z a → ≈-refl
  one-callK (kc-loopE c b) = tt

  one-call : ∀ {E S T g A B} {q : Tm Γ E S T} {π : Pos T (Fn many g A B)} (d : Fd q π) → OkM (OneCall {g = g} (fdBody d)) (fdOne? d)
  one-call (fd-k k)   = one-callK k
  one-call (fd-f d g) = one-call d
  one-call (fd-g p d) = one-call d
  one-call (fd-l d g) = one-call d
  one-call (fd-r f d) = one-call d
  one-call (fd-b d)   = ok-map (fdOne? d) (one-call d) (λ b h e z a → h tt z a)

  -- ★ the operand computes the found closure, whose calls are that body on what is left of the operand
  FdK : ∀ {E S g A B} {q : Tm Γ E S (Fn many g A B)} (d : Fd q here) → LTm Γ (fdX d ⊗t A) B → Set
  FdK {g = g} {q = q} d b = ∀ e x → Lᶜ ρ q e x ≈[ KT ρ (kωᶜ {g = g} b) ] Lᶜ ρ (enTm (fdRest d)) e x

  fd-K : ∀ {E S g A B} {q : Tm Γ E S (Fn many g A B)} (d : Fd q here) → Found.FOk ρ d → OkM (FdK d) (fdOne? d)
  fd-K {g = g} {A} {B} d o = ok-map (fdOne? d) (one-call d) λ b oc e x →
    ≈-≈R (fd-sound ρ d o e x)
      (fmap-R (putF ρ {Fn many g A B} {Fn many g A B} (fdX d) here (fnD ρ d o e)) (Lᶜ ρ (enTm (fdRest d)) e x) (λ z a → ≈-trans (fd-call ρ d o e z a) (oc e z a)))

  private
    -- a pair whose left half is a value, then a continuation
    pre-step : ∀ {U A₁ C : Set} (u : U) (F : T∞ A₁) (K : _ → T∞ C)
             → ((return∞ u >>=∞ λ u′ → fmap∞ (u′ ,_) F) >>=∞ K) ≈ (F >>=∞ λ b → K (u , b))
    pre-step u F K = ≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) (fmap-bind (u ,_) F K)

  -- ★ the chain around the call of a closure is the chain around that closure's body
  mp-call : ∀ {g A₀ B₀ A B Z} {t : Tm Γ (Fn many g A₀ B₀) A B} {o : Own t} (m : Mp g A₀ B₀ o) (b₀ : LTm Γ (Z ⊗t A₀) B₀)
            {c z} → KT ρ (kωᶜ {g = g} b₀) c z → ∀ a → Lᶜ ρ (ownT o) tt (c , a) ≈ Lᶜ ρ (mpSub m b₀) tt (z , a)
  mp-call mp-ev b₀ kc a              = kc a
  mp-call (mp-lift m) b₀ kc a        = >>=-cong (mp-call m b₀ kc a) (λ _ → ≈-refl)
  mp-call (mp-pre {f = f} {o = o} m) b₀ {c} {z} kc a =
    ≈-trans (pre-step c (Lᶜ ρ f tt a) (Lᶜ ρ (ownT o) tt))
      (≈-trans (>>=-cong ≈-refl (λ b → mp-call m b₀ kc b)) (≈-sym (pre-step z (Lᶜ ρ f tt a) (Lᶜ ρ (mpSub m b₀) tt))))

  -- ★ the converting closure over the found one means the fused closure
  exp-call : ∀ {g g₀ A₀ B₀ A B Z} (t : Tm Γ (Fn many g₀ A₀ B₀) A B) (γ : Gd g t) {o : Own t} (m : Mp g₀ A₀ B₀ o)
             (b₀ : LTm Γ (Z ⊗t A₀) B₀) (γ′ : Gd g (kt (mpSub m b₀))) {c z} → KT ρ (kωᶜ {g = g₀} b₀) c z
           → ∀ a → up g (Lg ρ g t γ c a) ≈ up g (Lg ρ g (kt (mpSub m b₀)) γ′ tt (z , a))
  exp-call {g} t γ {o} m b₀ γ′ {c} {z} kc a =
    ≈-trans (lg-coh ρ g t γ c a)
      (≈-trans (≈-sym (own-≈ ρ o c a))
        (≈-trans (mp-call m b₀ kc a)
          (≈-trans (kt-sound ρ (mpSub m b₀) tt (z , a)) (≈-sym (lg-coh ρ g (kt (mpSub m b₀)) γ′ tt (z , a))))))
