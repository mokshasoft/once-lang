-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Base.Shuffle (was `VBaseS`, T4b) — plan 0.159 R2b (D707): ★ THE BASE RELATION'S STEP
-- AT A PLUMBING SHUFFLE. The machine takes no step (`VCode.Sim.Step.Shuffle.step-shuffle`),
-- the placement is the same and stays one-to-one (a shuffle allocates
-- nothing: `VCode.Sim.Base.Relation.inj-keep`), the code's tail is halted-free; the step
-- shows nothing and enters no loop.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using ([]; _∷_)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Level using (Level)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Sim.Base.Shuffle
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; Fn; many; Nu; Coalg; _⊗t_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Insᴵ; _⨾_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; Shuffle; sh-unpair; sh-pair; sh-swap; sh-unit; sh-untag; sh-untag₁;
  sh-tag₁; sh-elend; sh-eunlend; sh-elift; sh-efst; sh-esnd; sh-epair; sh-eout; sh-eoutq; sh-eapp; sh-epop; sh-eword;
  sh-openω; sh-copen; sh-copenν)
open import Once.LinCore.Image.Simulation fmt ans bw using (loopI)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; Stk; see)
open import Once.LinCore.Events.Semantics fmt ans bw using (ios)
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; mfn; mnu; Lam)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; InvI; module InvI)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.ShuffleRenaming fmt ans bw using (Plumb)
open import Once.LinCore.VCode.Compile.While fmt bw using (quietI)
open import Data.Bool.Base using (true)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (NoAlloc; inj-keep)
import Data.Nat
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Shuffle

-- ★ what every shuffle is: no allocation, nothing shown, no loop
record ShFacts {sh sh′} (i : Insᴵ sh sh′) (t : _) : Set where
  constructor shf
  field
    na  : NoAlloc t
    nio : ios t ≡ []
    nl  : loopI i ≡ 0

sh-facts : ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} → Shuffle i m m′ t → ShFacts i t
sh-facts sh-unpair       = shf [] refl refl
sh-facts sh-pair         = shf [] refl refl
sh-facts sh-swap         = shf [] refl refl
sh-facts sh-unit         = shf [] refl refl
sh-facts sh-untag        = shf [] refl refl
sh-facts sh-untag₁       = shf [] refl refl
sh-facts sh-tag₁         = shf [] refl refl
sh-facts sh-elend        = shf [] refl refl
sh-facts sh-eunlend      = shf [] refl refl
sh-facts sh-elift        = shf [] refl refl
sh-facts (sh-efst _)     = shf [] refl refl
sh-facts (sh-esnd _)     = shf [] refl refl
sh-facts (sh-epair _)    = shf [] refl refl
sh-facts (sh-eout _)     = shf (tt ∷ []) refl refl
sh-facts (sh-eoutq _)    = shf [] refl refl
sh-facts (sh-eapp _)     = shf [] refl refl
sh-facts sh-epop         = shf [] refl refl
sh-facts (sh-eword _)    = shf [] refl refl
sh-facts (sh-openω _)    = shf (tt ∷ []) refl refl
sh-facts (sh-copen _)    = shf [] refl refl
sh-facts (sh-copenν _)   = shf [] refl refl

-- ★ a plumbing shuffle, or not (decided on the shuffle: each case's instruction is known)
plumb? : ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} → Shuffle i m m′ t → Plumb i ⊎ (Plumb i → ⊥)
plumb? sh-unpair     = inj₁ tt
plumb? sh-pair       = inj₁ tt
plumb? sh-swap       = inj₁ tt
plumb? sh-unit       = inj₁ tt
plumb? sh-untag      = inj₁ tt
plumb? sh-untag₁     = inj₁ tt
plumb? sh-tag₁       = inj₁ tt
plumb? sh-elend      = inj₁ tt
plumb? sh-eunlend    = inj₁ tt
plumb? sh-elift      = inj₁ tt
plumb? (sh-efst _)   = inj₁ tt
plumb? (sh-esnd _)   = inj₁ tt
plumb? (sh-epair _)  = inj₁ tt
plumb? (sh-eout _)   = inj₂ λ ()
plumb? (sh-eoutq _)  = inj₂ λ ()
plumb? (sh-eapp _)   = inj₁ tt
plumb? sh-epop       = inj₁ tt
plumb? (sh-eword _)  = inj₁ tt
plumb? (sh-openω _)  = inj₂ λ ()
plumb? (sh-copen _)  = inj₂ λ ()
plumb? (sh-copenν _) = inj₂ λ ()

-- ★ (plan 0.159, ana Part B, B3) a quiet shuffle (`While.quietI`: one a while's test may hold) is plumbing
quiet-plumb : ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} → Shuffle i m m′ t → quietI i ≡ true → Plumb i
quiet-plumb sh-unpair     _ = tt
quiet-plumb sh-pair       _ = tt
quiet-plumb sh-swap       _ = tt
quiet-plumb sh-unit       _ = tt
quiet-plumb sh-untag      _ = tt
quiet-plumb sh-untag₁     _ = tt
quiet-plumb sh-tag₁       _ = tt
quiet-plumb sh-elend      _ = tt
quiet-plumb sh-eunlend    _ = tt
quiet-plumb sh-elift      _ = tt
quiet-plumb (sh-efst _)   _ = tt
quiet-plumb (sh-esnd _)   _ = tt
quiet-plumb (sh-epair _)  _ = tt
quiet-plumb (sh-eout _)   ()
quiet-plumb (sh-eoutq _)  ()
quiet-plumb (sh-eapp _)   _ = tt
quiet-plumb sh-epop       _ = tt
quiet-plumb (sh-eword _)  _ = tt
quiet-plumb (sh-openω _)  ()
quiet-plumb (sh-copen _)  ()
quiet-plumb (sh-copenν _) ()

-- ★ the shuffles that are no plumbing — the reads through the top view's cell — by constructor
module _ {ℓ : Level} where
  ShMotive : Set (Level.suc ℓ)
  ShMotive = ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} → Shuffle i m m′ t → Set ℓ

  record NpCases : Set (Level.suc ℓ) where
    field
      Q : ShMotive
      n-eout   : ∀ {F Es S} {i v} {es : Slots (μt F ∷ Es)} {os : Stk S} (eq : see es ≡ mmu i v) → Q (sh-eout {es = es} {os = os} eq)
      n-eoutq  : ∀ {F Es S} {i v} {es : Slots (μt F ∷ Es)} {os : Stk S} (eq : see es ≡ mmu i v) → Q (sh-eoutq {es = es} {os = os} eq)
      n-openω  : ∀ {Es g X A B S} {lam : Lam many g X A B} {i x} {es : Slots (Fn many g A B ∷ Es)} {os : Stk S}
                 (eq : see es ≡ mfn i lam x) → Q (sh-openω {es = es} {os = os} eq)
      n-copen  : ∀ {Es kd g X A B S} {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S}
                 (eq : see es ≡ mfn i lam x) → Q (sh-copen {es = es} {os = os} eq)
      n-copenν : ∀ {Es F S S′} {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {os : Stk S′}
                 (eq : see es ≡ mnu i p) → Q (sh-copenν {es = es} {os = os} eq)

  np-elim : (C : NpCases) → ∀ {sh sh′} {i : Insᴵ sh sh′} {m m′ t} (s : Shuffle i m m′ t) → (Plumb i → ⊥) → NpCases.Q C s
  np-elim C sh-unpair     np = ⊥-elim (np tt)
  np-elim C sh-pair       np = ⊥-elim (np tt)
  np-elim C sh-swap       np = ⊥-elim (np tt)
  np-elim C sh-unit       np = ⊥-elim (np tt)
  np-elim C sh-untag      np = ⊥-elim (np tt)
  np-elim C sh-untag₁     np = ⊥-elim (np tt)
  np-elim C sh-tag₁       np = ⊥-elim (np tt)
  np-elim C sh-elend      np = ⊥-elim (np tt)
  np-elim C sh-eunlend    np = ⊥-elim (np tt)
  np-elim C sh-elift      np = ⊥-elim (np tt)
  np-elim C (sh-efst _)   np = ⊥-elim (np tt)
  np-elim C (sh-esnd _)   np = ⊥-elim (np tt)
  np-elim C (sh-epair _)  np = ⊥-elim (np tt)
  np-elim C (sh-eout eq)  np = NpCases.n-eout C eq
  np-elim C (sh-eoutq eq) np = NpCases.n-eoutq C eq
  np-elim C (sh-eapp _)   np = ⊥-elim (np tt)
  np-elim C sh-epop       np = ⊥-elim (np tt)
  np-elim C (sh-eword _)  np = ⊥-elim (np tt)
  np-elim C (sh-openω eq) np = NpCases.n-openω C eq
  np-elim C (sh-copen eq) np = NpCases.n-copen C eq
  np-elim C (sh-copenν eq) np = NpCases.n-copenν C eq

module SB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; vp-low; InT)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open Once.LinCore.VCode.Sim.Step.Shuffle.SS fmt ans bw {FS} ds f ldConst fr wordOf using (step-shuffle; StraightV; shuffle-InT)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState)

  -- the shuffle keeps the placement
  shuffle-θ : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ}
            → (s : Shuffle i m m′ t) → (pl : Plumb i) (V : VRelated (i ⨾ k) r m n σ) (sg : StraightV V)
            → VRelated.v-θ (step-shuffle s pl V sg) ≡ VRelated.v-θ V
  shuffle-θ s pl record { v-pt = vp-low ρ L } sg = refl

  -- ★ the base relation past a plumbing shuffle
  base-shuffle : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ h k₀}
               → (s : Shuffle i m m′ t) → Plumb i → InvH m r n h
               → (b : BaseR (i ⨾ k) r m n σ k₀) → StraightV (BaseR.rel b) → BaseR k r m′ n σ k₀
  base-shuffle {k = k} {r = r} {n = n} s pl inv (base V (_ , hfk) inj hfr fok) sg =
    base (step-shuffle s pl V sg) hfk
         (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym (shuffle-θ s pl V sg))
                          (inj-keep (StepI.i-shuffle {k = k} {r = r} {n = n} s) inv (ShFacts.na (sh-facts s)) (inj inv) inv′)) hfr fok

  -- ★ step₀'s case at a plumbing shuffle: the machine stays
  module LS (Pv : List (VFun ℕ)) where
    open L Pv using (Land; module Land; stayL)

    land-shuffle : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ h k₀}
                 → (s : Shuffle i m m′ t) → Plumb i → InvI m r n h → (b : BaseR (i ⨾ k) r m n σ k₀) → StraightV (BaseR.rel b)
                 → Land (StepI.i-shuffle {k = k} {r = r} {n = n} s) σ k₀
    land-shuffle {k = k} {r = r} {n = n} s pl inv b sg =
      stayL (StepI.i-shuffle {k = k} {r = r} {n = n} s) (base-shuffle s pl (InvI.i-h inv) b sg)
            (ShFacts.nio (sh-facts s)) (ShFacts.nl (sh-facts s))

    -- ★ (B3) …in a while's test, it lands in the test
    shuffle-test : ∀ {sh sh′ U′} {i : Insᴵ sh sh′} {k : Codeᴵ sh′ U′} {r : Ret U′ T₀} {m m′ n t σ h k₀}
                 → (s : Shuffle i m m′ t) → (pl : Plumb i) → (inv : InvI m r n h) → (b : BaseR (i ⨾ k) r m n σ k₀) → (sg : StraightV (BaseR.rel b))
                 → InT (VRelated.v-pt (BaseR.rel b))
                 → InT (VRelated.v-pt (BaseR.rel (Land.base′ (land-shuffle {k = k} {r = r} {n = n} s pl inv b sg))))
    shuffle-test s pl inv (base V hf inj hfr fok) sg t = shuffle-InT s pl V sg t
