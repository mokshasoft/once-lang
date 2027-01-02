-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.FreshBlock (was `VFresh`, T4b) — plan 0.159 R2b (D730): ★ A FRESH BLOCK IS NO HELD
-- ID'S. Every id the image holds and the placement puts off 0 (a cell, D728)
-- lies below the allocation counter: the relation's words say so value by
-- value (a cell's block is live, `LiveB`, so below the counter; a null nil
-- is at 0), and the image's invariant (`InvH.i-exact`) puts every held id in
-- a slot, an operand or a saved frame. What an allocating step needs to
-- extend the placement injectively at the counter's block.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; s≤s; z≤n)
open import Data.Nat.Properties using (≤-trans; m≤n+m)
open import Data.List.Base using (List)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.FreshBlock
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; _≟ᵢ_; δd; mone; minr; mmu; mfn; mnu)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; []ᵉ; vw; ln; Stk; []ˢ; _∷ˢ_; _∥_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; frm)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (OwnR; InvH; module InvH)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; Nms; _∥ₙ_)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.Maybe.Base using (Maybe)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names

-- a value's ids placed off 0 are below `nx`
BelowV : (Id → ℕ) → ℕ → ∀ {A} → MV A → Set
BelowV θ nx v = ∀ i → 1 ≤ cnt v i → 1 ≤ θ i → θ i < nx

private
  split+ : ∀ a b → 1 ≤ a + b → (1 ≤ a) ⊎ (1 ≤ b)
  split+ zero    b p = inj₂ p
  split+ (suc a) b p = inj₁ (s≤s z≤n)

  δ-pos : ∀ j i → 1 ≤ δ j i → j ≡ i
  δ-pos j i p = go (j ≟ᵢ i) p
    where
      go : (d : Dec (j ≡ i)) → 1 ≤ δd d → j ≡ i
      go (yes e) _ = e

  -- a node `j` over `x`: its own id, then the ids below it
  node : ∀ (θ : Id → ℕ) nx j {X} (x : MV X) → (1 ≤ θ j → θ j < nx) → BelowV θ nx x
       → ∀ i → 1 ≤ δ j i + cnt x i → 1 ≤ θ i → θ i < nx
  node θ nx j x hj sub i p pos = pick (split+ (δ j i) (cnt x i) p)
    where
      pick : (1 ≤ δ j i) ⊎ (1 ≤ cnt x i) → θ i < nx
      pick (inj₁ q) = subst (λ z → θ z < nx) (δ-pos j i q) (hj (subst (λ z → 1 ≤ θ z) (sym (δ-pos j i q)) pos))
      pick (inj₂ q) = sub i q pos

  pair : ∀ (θ : Id → ℕ) nx {A B} (a : MV A) (b : MV B) → BelowV θ nx a → BelowV θ nx b
       → ∀ i → 1 ≤ cnt a i + cnt b i → 1 ≤ θ i → θ i < nx
  pair θ nx a b ba bb i p pos = pick (split+ (cnt a i) (cnt b i) p)
    where
      pick : (1 ≤ cnt a i) ⊎ (1 ≤ cnt b i) → θ i < nx
      pick (inj₁ q) = ba i q pos
      pick (inj₂ q) = bb i q pos

  zero-pos : ∀ {x} → x ≡ 0 → 1 ≤ x → ⊥
  zero-pos refl ()

module F {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open VRelW {FS} U wordOf

  -- ★ a related value's cells are below the counter
  vv-below : ∀ {θ H al A} {v : MV A} {ws} → VV (θ , H , al) v ws → BelowV θ (AllocState.next-heap-ref al) v
  vv-below vone i ()
  vv-below {θ} {al = al} (vpair {a = a} {b = b} p q) = pair θ (AllocState.next-heap-ref al) a b (vv-below p) (vv-below q)
  vv-below (vinl p _) = vv-below p
  vv-below (vinr p _) = vv-below p
  vv-below vbase i ()
  vv-below {θ} {al = al} {v = mmu j v} (vmuC _ p _ lb) = node θ _ j v (λ _ → proj₁ (proj₂ (proj₂ lb))) (vv-below p)
  vv-below {θ} {v = mmu j _} (vnil z) = node θ _ j mone (λ pos → ⊥-elim (zero-pos z pos)) (λ i ())
  vv-below {θ} {v = mmu j (minr p)} (vcons q _ lb) = node θ _ j p (λ _ → proj₁ (proj₂ (proj₂ lb))) (vv-below q)
  vv-below (vct p) = vv-below p
  vv-below {θ} {v = mfn j _ x} (vfn _ _ _ _ p _ lb) = node θ _ j x (λ _ → proj₁ (proj₂ (proj₂ lb))) (vv-below p)
  vv-below {θ} {v = mnu j p} (vnu _ _ _ _ q _ lb) = node θ _ j p (λ _ → proj₁ (proj₂ (proj₂ lb))) (vv-below q)

module R {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (KR; kr-main; kr-loop; kr-while; kr-call; T₀)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN)
  open VRelW {FS} U wordOf using (Rd)
  open F {FS} U wordOf using (vv-below)
  open Rel {FS} U wordOf using (W)

  -- what an owner's ids satisfy
  Fresh : (Id → ℕ) → ℕ → (Id → ℕ) → Set
  Fresh θ nx c = ∀ i → 1 ≤ c i → 1 ≤ θ i → θ i < nx

  module _ {θ : Id → ℕ} {H : HeapLocation → Maybe W} {al : AllocState {FS}} where
    private
      nx = AllocState.next-heap-ref al

    envN-below : ∀ {e Es} (ns : All (λ _ → Nm) Es) (es : Slots Es) → EnvN (θ , H , al) e ns es → Fresh θ nx (own es)
    envN-below []       []ᵉ          _       i ()
    envN-below (n ∷ ns) (vw v es)    (_ , q) = envN-below ns es q
    envN-below (n ∷ ns) (ln v x es)  (p , q) i h pos = pick (split+ (cnt x i) (own es i) h)
      where
        pick : (1 ≤ cnt x i) ⊎ (1 ≤ own es i) → θ i < nx
        pick (inj₁ c) = vv-below (proj₂ (proj₂ p)) i (≤-trans c (m≤n+m (cnt x i) (cnt v i))) pos
        pick (inj₂ c) = envN-below ns es q i c pos

    stkN-below : ∀ {e S} (ns : All (λ _ → Nm) S) (os : Stk S) → StkN (θ , H , al) e ns os → Fresh θ nx (held os)
    stkN-below []       []ˢ        _       i ()
    stkN-below (n ∷ ns) (v ∷ˢ os)  (p , q) i h pos = pick (split+ (cnt v i) (held os i) h)
      where
        pick : (1 ≤ cnt v i) ⊎ (1 ≤ held os i) → θ i < nx
        pick (inj₁ c) = vv-below (proj₂ (proj₂ p)) i c pos
        pick (inj₂ c) = stkN-below ns os q i c pos

    -- every saved frame's values
    kr-below : ∀ {ρ U′} {k} {r : Ret U′ T₀} {st} → KR (θ , H , al) ρ k r st → Fresh θ nx (OwnR r)
    kr-below kr-main i ()
    kr-below (kr-loop ρ L pl sz kr) = kr-below kr
    kr-below (kr-while ρ L wl sz w kr) = kr-below kr
    kr-below {r = frm k′ es os r} (kr-call ρ L _ _ _ pe po c _ _ _ _ kr) i h pos =
      pick (split+ (own es i + held os i) (OwnR r i) h)
      where
        pick : (1 ≤ own es i + held os i) ⊎ (1 ≤ OwnR r i) → θ i < nx
        pick (inj₂ c′) = kr-below kr i c′ pos
        pick (inj₁ c′) = pick′ (split+ (own es i) (held os i) c′)
          where
            pick′ : (1 ≤ own es i) ⊎ (1 ≤ held os i) → θ i < nx
            pick′ (inj₁ d) = envN-below _ es pe i d pos
            pick′ (inj₂ d) = stkN-below _ os po i d pos

    -- ★★ every held id placed off 0 is below the counter
    fresh-held : ∀ {sh ρ U′} {k} {e} {nm : Nms sh} {es os} {r : Ret U′ T₀} {st n h}
               → CfgN (θ , H , al) e nm (es ∥ os) → KR (θ , H , al) ρ k r st → InvH (es ∥ os) r n h
               → Fresh θ nx h
    fresh-held {nm = en ∥ₙ on} {es} {os} {r} (pe , po) kr inv i h pos =
      pick (split+ (own es i + held os i) (OwnR r i) (subst (1 ≤_) (InvH.i-exact inv i) h))
      where
        pick : (1 ≤ own es i + held os i) ⊎ (1 ≤ OwnR r i) → θ i < nx
        pick (inj₂ c) = kr-below kr i c pos
        pick (inj₁ c) = pick′ (split+ (own es i) (held os i) c)
          where
            pick′ : (1 ≤ own es i) ⊎ (1 ≤ held os i) → θ i < nx
            pick′ (inj₁ d) = envN-below en es pe i d pos
            pick′ (inj₂ d) = stkN-below on os po i d pos
