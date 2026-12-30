-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.SinkEvery — plan 0.159, ana Part B: ★ THE SINKING KEEPS A PROPERTY OF EVERY INSTRUCTION
-- (`AllC P`, for any `P`). The while's lowering (`Compile.Lower.lowT₁`) sinks each arm's block
-- (`Compile.Sink.sinkC`): a reordering of its instructions, its control kept.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Data.Nat using (ℕ)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.SinkEvery
  (fmt : TargetNum)
  {FS : FrameSemantics}
  where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC)
import Once.LinCore.VCode.Compile.Sink

------------------------------------------------------------------------
-- a choice keeps it
------------------------------------------------------------------------

ite-all : ∀ {P : VIns ℕ → Set} b x y → AllC P x → AllC P y → AllC P (if b then x else y)
ite-all true  x y ax ay = ax
ite-all false x y ax ay = ay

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
sinkC-all ks (i ⨾ c)             (p , a) =
  ite-all (S.callI i) (i ⨾ c) (S.place ks i (S.sinkC ks c)) (p , a) (place-all ks i (S.sinkC ks c) p (sinkC-all ks c a))
sinkC-all ks (jmp l as)          a       = tt
sinkC-all ks (brt t l₀ a₀ l₁ a₁) a       = tt
sinkC-all ks (ret xs)            a       = tt
sinkC-all ks leave               a       = tt
