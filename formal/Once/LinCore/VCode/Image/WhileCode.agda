-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.WhileCode — plan 0.159, ana Part B: ★ WHAT THE WHILE'S CODE KEEPS of a property of every
-- instruction (`AllC P`), for any `P`. The while's lowering (`Compile.Lower.whileL`) writes an arm's block through
-- three rewrites of lowered code: the sinking (`Compile.Sink.sinkC`: a reordering), the popping round (`While.popK`:
-- the allocation dropped, its name renamed) and the bumping round (`While.bumpK`: the allocation a bump). Each keeps
-- `AllC P` where `P` is closed under the rewrite's change; and an allocation the plan reads (`While.allocsK`) is one
-- of the code's instructions.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat using (ℕ)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.WhileCode
  (fmt : TargetNum)
  (bw : Base → ℕ)
  {FS : FrameSemantics}
  where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC)
import Once.LinCore.VCode.Compile.Sink
import Once.LinCore.VCode.Compile.Simplify
import Once.LinCore.VCode.Compile.While

open Once.LinCore.VCode.Compile.While fmt bw using (AlV; al-a; al-o; alV; allocsK; allocsV; popK; popV; bumpK; bumpV)

------------------------------------------------------------------------
-- a choice keeps it
------------------------------------------------------------------------

ite-all : ∀ {P : VIns ℕ → Set} b x y → AllC P x → AllC P y → AllC P (if b then x else y)
ite-all true  x y ax ay = ax
ite-all false x y ax ay = ay

------------------------------------------------------------------------
-- ★ the renaming
------------------------------------------------------------------------

renK-all : ∀ {P : VIns ℕ → Set} → (∀ ρ i → P i → P (Once.LinCore.VCode.Compile.Simplify.renI fmt ρ i))
         → ∀ ρ c → AllC P c → AllC P (Once.LinCore.VCode.Compile.Simplify.renK fmt ρ c)
renK-all r ρ (i ⨾ c)             (p , a) = r ρ i p , renK-all r ρ c a
renK-all r ρ (jmp l as)          a       = tt
renK-all r ρ (brt t l₀ a₀ l₁ a₁) a       = tt
renK-all r ρ (ret xs)            a       = tt
renK-all r ρ leave               a       = tt

------------------------------------------------------------------------
-- ★ the popping round, the bumping round
------------------------------------------------------------------------

popK-all : ∀ {P : VIns ℕ → Set} → (∀ ρ i → P i → P (Once.LinCore.VCode.Compile.Simplify.renI fmt ρ i))
         → ∀ h c → AllC P c → AllC P (popK h c)
popV-all : ∀ {P : VIns ℕ → Set} → (∀ ρ i → P i → P (Once.LinCore.VCode.Compile.Simplify.renI fmt ρ i))
         → ∀ h {i} (v : AlV i) c → P i → AllC P c → AllC P (popV h v c)
popK-all r h (i ⨾ c)             (p , a) = popV-all r h (alV i) c p a
popK-all r h (jmp l as)          a       = tt
popK-all r h (brt t l₀ a₀ l₁ a₁) a       = tt
popK-all r h (ret xs)            a       = tt
popK-all r h leave               a       = tt
popV-all r h (al-a d k) c p a = renK-all r _ c a
popV-all r h al-o       c p a = p , popK-all r h c a

bumpK-all : ∀ {P : VIns ℕ → Set} → (∀ d k → P (valloc d k) → P (vbump d k))
          → ∀ l l′ c → AllC P c → AllC P (bumpK l l′ c)
bumpV-all : ∀ {P : VIns ℕ → Set} → (∀ d k → P (valloc d k) → P (vbump d k))
          → ∀ l l′ {i} (v : AlV i) c → P i → AllC P c → AllC P (bumpV l l′ v c)
bumpK-all r l l′ (i ⨾ c)             (p , a) = bumpV-all r l l′ (alV i) c p a
bumpK-all r l l′ (jmp m as)          a       = tt
bumpK-all r l l′ (brt t l₀ a₀ l₁ a₁) a       = tt
bumpK-all r l l′ (ret xs)            a       = tt
bumpK-all r l l′ leave               a       = tt
bumpV-all r l l′ (al-a d k) c p a = r d k p , bumpK-all r l l′ c a
bumpV-all r l l′ al-o       c p a = p , bumpK-all r l l′ c a

-- an allocation the code's plan reads is one of its instructions
allocs-all : ∀ {P : VIns ℕ → Set} c → AllC P c → All (λ dk → P (valloc (proj₁ dk) (proj₂ dk))) (allocsK c)
allocsV-all : ∀ {P : VIns ℕ → Set} {i} (v : AlV i) c → P i → AllC P c → All (λ dk → P (valloc (proj₁ dk) (proj₂ dk))) (allocsV v c)
allocs-all (i ⨾ c)             (p , a) = allocsV-all (alV i) c p a
allocs-all (jmp l as)          a       = []
allocs-all (brt t l₀ a₀ l₁ a₁) a       = []
allocs-all (ret xs)            a       = []
allocs-all leave               a       = []
allocsV-all (al-a d k) c p a = p ∷ allocs-all c a
allocsV-all al-o       c p a = allocs-all c a

------------------------------------------------------------------------
-- ★ the sinking: a reordering
------------------------------------------------------------------------

private
  module S = Once.LinCore.VCode.Compile.Sink fmt

place-all : ∀ {P : VIns ℕ → Set} ks i c → P i → AllC P c → AllC P (S.place ks i c)
placeIf-all : ∀ {P : VIns ℕ → Set} ks b i j c → P i → P j → AllC P c → AllC P (S.placeIf ks b i j c)
place-all ks i (j ⨾ (j′ ⨾ c)) p (q , (q′ , a)) =
  ite-all (S.hops ks i j j′) _ _ (q , (q′ , place-all ks i c p a))
    (placeIf-all ks _ i j (j′ ⨾ c) p q (q′ , a))
place-all ks i (j ⨾ jmp l as)          p (q , a) = placeIf-all ks _ i j (jmp l as) p q a
place-all ks i (j ⨾ brt t l₀ a₀ l₁ a₁) p (q , a) = placeIf-all ks _ i j (brt t l₀ a₀ l₁ a₁) p q a
place-all ks i (j ⨾ ret xs)            p (q , a) = placeIf-all ks _ i j (ret xs) p q a
place-all ks i (j ⨾ leave)             p (q , a) = placeIf-all ks _ i j leave p q a
place-all ks i (jmp l as)          p a = p , tt
place-all ks i (brt t l₀ a₀ l₁ a₁) p a = p , tt
place-all ks i (ret xs)            p a = p , tt
place-all ks i leave               p a = p , tt
placeIf-all ks true  i j c p q a = q , place-all ks i c p a
placeIf-all ks false i j c p q a = p , (q , a)

sinkC-all : ∀ {P : VIns ℕ → Set} ks c → AllC P c → AllC P (S.sinkC ks c)
sinkC-all ks (i ⨾ c)             (p , a) = place-all ks i (S.sinkC ks c) p (sinkC-all ks c a)
sinkC-all ks (jmp l as)          a       = tt
sinkC-all ks (brt t l₀ a₀ l₁ a₁) a       = tt
sinkC-all ks (ret xs)            a       = tt
sinkC-all ks leave               a       = tt
