-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.Prim (was `VBaseP`, T4b) — plan 0.159 R2b (D709): ★ THE BASE RELATION'S STEP
-- AT A PRIM LOWERED TO A RENAMING. The machine takes no step
-- (`VCode.Sim.Step.Prim.step-prim-ren`); a renaming prim allocates nothing (a move,
-- or `drop`'s frees: `ren-na`, by its run — every other run's term lowers
-- to code), so the placement stays one-to-one (`VCode.Sim.Base.Relation.inj-keep`); the
-- prim shows nothing and is no loop.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product.Base using (Σ; _,_; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Base.Prim
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; prim)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; Trace; freeAll; mpair; minl; minr; mbase; mmu; mct; mfn; mnu; tmp)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; r-move; r-leaf; r-∘; r-⊗; r-view; r-call; r-cata; r-cata-reuse; r-lend; r-op; r-iter; r-tmp; lf-dup; lf-drop; lf-In; lf-Outμ; lf-copy; lf-lam; lf-lamω; lf-lamωᶜ; lf-unf; vw-case₁; vw-case₂; vw-lift; cl-app; cl-ev; cl-evωᶜ; cl-evω; cl-nout)
open import Once.LinCore.Events.FreeMonoid using (Weave; w-[]; w-run; w-tmp)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; InvI; module InvI)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (renP; Ren; ren; code; _∥ₙ_; Nm)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep; Mute; mute-na; mute-nio)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Prim

------------------------------------------------------------------------
-- 1. ★ A RENAMING PRIM ALLOCATES NOTHING AND SHOWS NOTHING (its events mute)
------------------------------------------------------------------------

freeAll-na : ∀ {A} (v : MV A) → All Mute (freeAll v)
freeAll-na mone        = []
freeAll-na (mpair a b) = ++⁺ (freeAll-na a) (freeAll-na b)
freeAll-na (minl a)    = freeAll-na a
freeAll-na (minr b)    = freeAll-na b
freeAll-na (mbase x)   = []
freeAll-na (mmu i v)   = tt ∷ freeAll-na v
freeAll-na (mct x)     = freeAll-na x
freeAll-na (mfn i c x) = tt ∷ freeAll-na x
freeAll-na (mnu i p)   = tt ∷ freeAll-na p

-- the run's own temporaries are no cells
weave-na : ∀ {t ts t′} → Weave tmp t ts t′ → All Mute t → All Mute t′
weave-na w-[]      []         = []
weave-na (w-run w) (na ∷ nas) = na ∷ weave-na w nas
weave-na (w-tmp w) nas        = tt ∷ weave-na w nas

ren-na : ∀ {Γ} {ds : Defs Γ} {A B} {g : LTm Γ A B} {ns rn} {e v w n n′ t}
       → renP g ns ≡ ren rn → Run ds g e v n (gives w n′) t → All Mute t
ren-na q  (r-move _)          = []
ren-na {v = v} q (r-leaf lf-drop) = freeAll-na v
ren-na () (r-leaf lf-dup)
ren-na () (r-leaf lf-In)
ren-na () (r-leaf lf-Outμ)
ren-na () (r-leaf lf-copy)
ren-na () (r-leaf lf-lam)
ren-na () (r-leaf lf-lamω)
ren-na () (r-leaf lf-lamωᶜ)
ren-na () (r-leaf lf-unf)
ren-na () (r-∘ _ _)
ren-na () (r-⊗ _ _)
ren-na () (r-view vw-case₁ _)
ren-na () (r-view vw-case₂ _)
ren-na () (r-view vw-lift _)
ren-na () (r-call (cl-app _) _)
ren-na () (r-call cl-ev _)
ren-na () (r-call cl-evωᶜ _)
ren-na () (r-call cl-evω _)
ren-na () (r-call cl-nout _)
ren-na () (r-cata _ _ _)
ren-na () (r-cata-reuse _ _)
ren-na () (r-lend _)
ren-na () (r-op _)
ren-na () (r-iter _ _)
ren-na q  (r-tmp R w _)       = weave-na w (ren-na q R)

------------------------------------------------------------------------
-- 2. ★ THE BASE RELATION PAST A RENAMING
------------------------------------------------------------------------

module PB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; vp-low; InT)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open Once.LinCore.VCode.Sim.Step.Prim.SP fmt ans bw {FS} ds f ldConst fr wordOf using (step-prim-ren; ptRen)

  -- the renaming keeps the placement
  prim-θ : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
             {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ rn}
         → (R : Run ds′ g mone v n (gives w n′) t) (V : VRelated (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ)
         → (q : ptRen (VRelated.v-pt V) ≡ ren rn) → VRelated.v-θ (step-prim-ren R V q) ≡ VRelated.v-θ V
  prim-θ R record { v-pt = vp-low ρ record { nm = ev ∥ₙ (a ∷ o) } } q = refl

  -- the point's renaming, as the prim's
  ren-of : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
             {m n σ rn} (V : VRelated (prim ds′ g ⨾ k) r m n σ)
         → ptRen (VRelated.v-pt V) ≡ ren rn → Σ Nm λ ns → renP g ns ≡ ren rn
  ren-of record { v-pt = vp-low ρ L } q = _ , q

  -- (plan 0.159, ana Part B, B3) a renaming keeps its point's mode: in a while's test, still there
  ren-test : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ rn}
           → (R : Run ds′ g mone v n (gives w n′) t) (V : VRelated (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ)
           → (q : ptRen (VRelated.v-pt V) ≡ ren rn) → InT (VRelated.v-pt V) → InT (VRelated.v-pt (step-prim-ren R V q))
  ren-test R record { v-pt = vp-low ρ record { nm = ev ∥ₙ (a ∷ o) } } q t = t

  -- ★ the base relation past a renaming prim
  base-prim-ren : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                    {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ h k₀ rn}
                → (R : Run ds′ g mone v n (gives w n′) t) → InvH (es ∥ v ∷ˢ os) r n h
                → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
                → ptRen (VRelated.v-pt (BaseR.rel b)) ≡ ren rn
                → BaseR k r (es ∥ w ∷ˢ os) n′ σ k₀
  base-prim-ren {k = k} {r = r} {es = es} {os = os} R inv (base V (_ , hfk) inj hfr fok) q =
    base (step-prim-ren R V q) hfk
         (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym (prim-θ R V q))
                          (inj-keep (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) inv
                                    (mute-na (ren-na (proj₂ (ren-of V q)) R)) (inj inv) inv′)) hfr fok

  -- a prim the related point lowers to code (its case is the lowering's code, owed)
  PrimCode : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
               {m n σ k₀} → BaseR (prim ds′ g ⨾ k) r m n σ k₀ → Set
  PrimCode b = ptRen (VRelated.v-pt (BaseR.rel b)) ≡ code

  -- ★ step₀'s case at a renaming prim: the machine stays
  module LP (Pv : List (VFun ℕ)) where
    open L Pv using (Land; module Land; stayL)

    land-prim-ren : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                      {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ h k₀ rn}
                  → (R : Run ds′ g mone v n (gives w n′) t) → InvI (es ∥ v ∷ˢ os) r n h
                  → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
                  → ptRen (VRelated.v-pt (BaseR.rel b)) ≡ ren rn
                  → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
    land-prim-ren {k = k} {r = r} {es = es} {os = os} R inv b q =
      stayL (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) (base-prim-ren R (InvI.i-h inv) b q)
            (mute-nio (ren-na (proj₂ (ren-of (BaseR.rel b) q)) R)) refl

    -- (B3) its landing, in a while's test
    prim-ren-test : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                      {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ h k₀ rn}
                  → (R : Run ds′ g mone v n (gives w n′) t) → (inv : InvI (es ∥ v ∷ˢ os) r n h)
                  → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
                  → (q : ptRen (VRelated.v-pt (BaseR.rel b)) ≡ ren rn)
                  → InT (VRelated.v-pt (BaseR.rel b)) → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-prim-ren R inv b q))))
    prim-ren-test R inv (base V _ _ _ _) q t = ren-test R V q t

    private
      prim-dec : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ h k₀}
               → (R : Run ds′ g mone v n (gives w n′) t) → InvI (es ∥ v ∷ˢ os) r n h
               → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
               → (PrimCode b → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀)
               → (x : Ren) → ptRen (VRelated.v-pt (BaseR.rel b)) ≡ x
               → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
      prim-dec R inv b owe (ren rn) q = land-prim-ren R inv b q
      prim-dec R inv b owe code     q = owe q

    -- ★ step₀'s case at any prim: a renaming's here, code's owed
    land-prim : ∀ {Δ} {ds′ : Defs Δ} {Es A B S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots Es} {v : MV A} {w : MV B} {os : Stk S} {n n′ t σ h k₀}
              → (R : Run ds′ g mone v n (gives w n′) t) → InvI (es ∥ v ∷ˢ os) r n h
              → (b : BaseR (prim ds′ g ⨾ k) r (es ∥ v ∷ˢ os) n σ k₀)
              → (PrimCode b → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀)
              → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
    land-prim R inv b owe = prim-dec R inv b owe (ptRen (VRelated.v-pt (BaseR.rel b))) refl
