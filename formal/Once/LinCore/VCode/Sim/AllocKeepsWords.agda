-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.AllocKeepsWords (was `VGrow`, T4b) — plan 0.159 R2b (D730): ★ AN ALLOCATION KEEPS EVERY
-- VALUE'S WORDS. An allocating step grows the allocator (the counter only
-- up, every block below the old counter as it was) and extends the
-- placement at a fresh id. A value whose ids the new placement puts where
-- the old one did keeps its words relation: its cells are the same blocks,
-- still live (the heap is untouched by the allocation itself).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_; _<_)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst)
open import Data.Nat.Properties using (≤-trans; ≤-reflexive; m≤m+n; m≤n+m; <-≤-trans)
open import Data.Maybe.Base using (Maybe)
import Data.List
import Data.Nat
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AllocState; module AllocState)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Sim.AllocKeepsWords
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Universe fmt bw using (Univ)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; []ᵉ; vw; ln; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; frm)
open import Once.LinCore.Image.Holds fmt ans bw using (Within)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Unit.Base using (tt)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.Relation

module F {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf

  -- the allocator grown: the counter up, every block below the old counter as it was
  record Grow (al al′ : AllocState {FS}) : Set where
    field
      g-next : AllocState.next-heap-ref al ≤ AllocState.next-heap-ref al′
      g-size : ∀ x → x < AllocState.next-heap-ref al → AllocState.block-size al′ x ≡ AllocState.block-size al x
      g-free : ∀ x → x < AllocState.next-heap-ref al → AllocState.freed al′ x ≡ AllocState.freed al x

  -- the new placement puts the value's ids where the old one did
  Agree : (Id → ℕ) → (Id → ℕ) → ∀ {A} → MV A → Set
  Agree θ θ′ v = ∀ i → 1 ≤ cnt v i → θ′ i ≡ θ i

  private
    self : ∀ i x → 1 ≤ δ i i Data.Nat.+ x
    self i x = ≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) x)

    under : ∀ i j x → 1 ≤ x → 1 ≤ δ i j Data.Nat.+ x
    under i j x h = ≤-trans h (m≤n+m x (δ i j))

  module _ {θ θ′ : Id → ℕ} {H : HeapLocation → Maybe W} {al al′ : AllocState {FS}} (gr : Grow al al′) where
    open Grow gr

    live-grow : ∀ x w → LiveB al x w → LiveB al′ x w
    live-grow x w (f , s , b , o) = trans (g-free x b) f , trans (g-size x b) s , <-≤-trans b g-next , o

    -- a node's cell at its new place: the same block
    live-at : ∀ i w → θ′ i ≡ θ i → LiveB al (θ i) w → LiveB al′ (θ′ i) w
    live-at i w e lb = subst (λ x → LiveB al′ x w) (sym e) (live-grow (θ i) w lb)

    at-at : ∀ i o ws → θ′ i ≡ θ i → At H (place θ i) o ws → At H (place θ′ i) o ws
    at-at i o ws e at = subst (λ x → At H (0 , x) o ws) (sym e) at

    -- ★★ a value whose ids keep their places keeps its words
    vv-grow : ∀ {A} {v : MV A} {ws} → Agree θ θ′ v → VV (θ , H , al) v ws → VV (θ′ , H , al′) v ws
    vv-grow ag vone = vone
    vv-grow {v = mpair a b} ag (vpair p q) =
      vpair (vv-grow (λ i h → ag i (≤-trans h (m≤m+n (cnt a i) (cnt b i)))) p)
            (vv-grow (λ i h → ag i (≤-trans h (m≤n+m (cnt b i) (cnt a i)))) q)
    vv-grow ag (vinl p e) = vinl (vv-grow ag p) e
    vv-grow ag (vinr p e) = vinr (vv-grow ag p) e
    vv-grow ag vbase = vbase
    vv-grow {v = mmu i v} ag (vmuC lc p at lb) =
      subst (λ x → VV (θ′ , H , al′) (mmu i v) (cellPtr (0 , x) Data.List.∷ Data.List.[])) e
        (vmuC lc (vv-grow (λ j h → ag j (under i j (cnt v j) h)) p) (at-at i 0 _ e at) (live-at i _ e lb))
      where e = ag i (self i (cnt v i))
    vv-grow {v = mmu i _} ag (vnil z) = vnil (trans (ag i (self i 0)) z)
    vv-grow {v = mmu i (minr p)} ag (vcons q at lb) =
      subst (λ x → VV (θ′ , H , al′) (mmu i (minr p)) (cellPtr (0 , x) Data.List.∷ Data.List.[])) e
        (vcons (vv-grow (λ j h → ag j (under i j (cnt p j) h)) q) (at-at i 0 _ e at) (live-at i _ e lb))
      where e = ag i (self i (cnt p i))
    vv-grow ag (vct p) = vct (vv-grow ag p)
    vv-grow {v = mfn i lam x} ag (vfn {wx = wx} {wb} {wc} {wf} {wo} w1 cc cf co p at lb) =
      subst (λ y → VV (θ′ , H , al′) (mfn i lam x) (cellPtr (0 , y) Data.List.∷ Data.List.[])) e
        (vfn w1 cc cf co (vv-grow (λ j h → ag j (under i j (cnt x j) h)) p)
             (subst (λ y → At H (0 , y) 0 (cellPtr (0 , y) Data.List.∷ wb Data.List.∷ wc Data.List.∷ wf Data.List.∷ wo Data.List.∷ wx)) (sym e) at)
             (live-at i _ e lb))
      where e = ag i (self i (cnt x i))
    vv-grow {v = mnu i p} ag (vnu {wp = wp} {wo} {wc} {wf} {wo′} k₁ k₂ k₃ k₄ q at lb) =
      subst (λ y → VV (θ′ , H , al′) (mnu i p) (cellPtr (0 , y) Data.List.∷ Data.List.[])) e
        (vnu k₁ k₂ k₃ k₄ (vv-grow (λ j h → ag j (under i j (cnt p j) h)) q)
             (subst (λ y → At H (0 , y) 0 (cellPtr (0 , y) Data.List.∷ wo Data.List.∷ wc Data.List.∷ wf Data.List.∷ wo′ Data.List.∷ wp)) (sym e) at)
             (live-at i _ e lb))
      where e = ag i (self i (cnt p i))

  -- a held value's ids keep their places where the placement changes only off the held ids
  agree-of : ∀ {θ θ′ : Id → ℕ} {h} → (∀ i → 1 ≤ h i → θ′ i ≡ θ i) → ∀ {A} (w : MV A) → Within (cnt w) h → Agree θ θ′ w
  agree-of ag w wi i p = ag i (wi i p)

------------------------------------------------------------------------
-- the configuration's names and the frames, kept
------------------------------------------------------------------------

module K {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U)
  open F {FS} U wordOf
  open Rel {FS} U wordOf using (W)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (KR; kr-main; kr-loop; kr-while; kr-call; T₀)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (AllE; AllS)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (AllR)

  module _ {θ θ′ : Id → ℕ} {H : HeapLocation → Maybe W} {al al′ : AllocState {FS}} (gr : Grow al al′) where
    valN-grow : ∀ {e A} {v : MV A} ns → Agree θ θ′ v → ValN (θ , H , al) e ns v → ValN (θ′ , H , al′) e ns v
    valN-grow ns ag (ws , g , p) = ws , g , vv-grow gr ag p

    envN-grow : ∀ {e Es} (ns : All (λ _ → Nm) Es) (es : Slots Es) → AllE (Agree θ θ′) es
              → EnvN (θ , H , al) e ns es → EnvN (θ′ , H , al′) e ns es
    envN-grow []       []ᵉ          _        _       = tt
    envN-grow (n ∷ ns) (vw v es)    (a , as) (p , q) = valN-grow n a p , envN-grow ns es as q
    envN-grow (n ∷ ns) (ln v x es)  (a , as) (p , q) = valN-grow n a p , envN-grow ns es as q

    stkN-grow : ∀ {e S} (ns : All (λ _ → Nm) S) (os : Stk S) → AllS (Agree θ θ′) os
              → StkN (θ , H , al) e ns os → StkN (θ′ , H , al′) e ns os
    stkN-grow []       []ˢ        _        _       = tt
    stkN-grow (n ∷ ns) (v ∷ˢ os)  (a , as) (p , q) = valN-grow n a p , stkN-grow ns os as q

    kr-grow : ∀ {F U′ κ} {r : Ret U′ T₀} {st} → AllR (Agree θ θ′) r → KR (θ , H , al) F κ r st → KR (θ′ , H , al′) F κ r st
    kr-grow _ kr-main = kr-main
    kr-grow o (kr-loop ρ L pl sz kr) = kr-loop ρ L pl sz (kr-grow o kr)
    kr-grow o (kr-while ρ L wl sz w kr) = kr-while ρ L wl sz w (kr-grow o kr)
    kr-grow {r = frm k es os r} (ae , as , ar) (kr-call ρ L e₁ e₂ e₃ pe po c rf be bs bl kr) =
      kr-call ρ L e₁ e₂ e₃ (envN-grow _ es ae pe) (stkN-grow _ os as po) c rf be bs bl (kr-grow ar kr)

