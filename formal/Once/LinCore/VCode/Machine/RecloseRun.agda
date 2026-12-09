-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.RecloseRun (was `VLoadRecl`, T4b) — plan 0.159 R2b (D741): ★ A COPY'S RECLOSE RUN
-- on the VCode machine (`VCode.Compile.Lower.Lowering.recloseIs`). The counter's block
-- is allocated (`valloc`), word 0 its own pointer, words 1–4 the old
-- cell's (each `vld` into a fresh name, then stored), the contents' words
-- from word `hdr` (`stN`). The new block reads the words back; every other
-- block is as it was (the old cell's only read). As `VCode.Machine.BuildHeader.hdr-run`,
-- with loads where the header has code addresses.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Bool.Base using (false)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Machine.RecloseRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (serial; hdr)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vst; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (stN; module Lowering)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (size-self)
open import Once.LinCore.VCode.Machine.BuildHeader fmt ans bw using (twoL)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.BuildHeader
open import Once.LinCore.VCode.Machine.CopyCellWords fmt ans bw using (cpSt)
import Once.LinCore.VCode.Machine.CopyCellWords

module RL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; set-miss; set-hit; sets-miss; gets-sets-below)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (st-step; ld-step; ldM; stN-run; alloc-step; allocM; stM; inb; wh-hit; wh-miss; steps-+)
  open Once.LinCore.VCode.Machine.BuildHeader.H fmt ans bw {FS} U ncty wordOf ldConst fr P using (at-keep; at-++)
  open Lowering U ncty using (seqI; recloseIs)
  open Once.LinCore.VCode.Machine.CopyCellWords.RC fmt ans bw {FS} U ncty wordOf ldConst fr P using (heapOf; at-other; copiesRun; twoLo)

  -- three runs in a row, at abstract counts (no count's literal unfolds the machine)
  chain3 : ∀ a b σ σ₁ σ₂ σ₃ → stepsS P 2 σ ≡ σ₁ → stepsS P a σ₁ ≡ σ₂ → stepsS P b σ₂ ≡ σ₃ → stepsS P (suc (suc (a + b))) σ ≡ σ₃
  chain3 a b σ σ₁ σ₂ σ₃ p q r =
    trans (steps-+ 2 (a + b) σ) (trans (cong (stepsS P (a + b)) p) (trans (steps-+ a b σ₁) (trans (cong (stepsS P b) q) r)))

  -- the four old words, the new cell's names
  W4 : W → W → W → W → List W
  W4 w₁ w₂ w₃ w₄ = w₁ ∷ w₂ ∷ w₃ ∷ w₄ ∷ []

  N4 : ℕ → ℕ → ℕ → ℕ → List ℕ
  N4 t₁ t₂ t₃ t₄ = t₁ ∷ t₂ ∷ t₃ ∷ t₄ ∷ []

  -- ★★ the reclose: the counter's block allocated; word 0 its pointer, then the old cell's words 1–4, then the contents
  recl-run : ∀ frm bl k st c x c′ t₁ t₂ t₃ t₄ w xs wsx w₁ w₂ w₃ w₄ (e : Env) m
           → e c ≡ just (cellPtr x) → At (heapOf m) x 1 (W4 w₁ w₂ w₃ w₄)
           → serial x < AllocState.next-heap-ref (Mem.alloc m)
           → All (λ d → ¬ c ≡ d) (c′ ∷ N4 t₁ t₂ t₃ t₄) → All (λ t → ¬ c′ ≡ t) (N4 t₁ t₂ t₃ t₄)
           → gets e xs ≡ just wsx → Below c′ xs → All (c′ ≤_) (N4 t₁ t₂ t₃ t₄)
           → suc (4 + length xs) ≤ hdr + w
           → AllocState.freed (Mem.alloc m) (AllocState.next-heap-ref (Mem.alloc m)) ≡ false
           → LocState.halted (Mem.loc m) ≡ false
           → Σ Mem λ m′
               → stepsS P (suc (suc (twoLo (N4 t₁ t₂ t₃ t₄) + length xs))) (vstate frm bl (seqI (recloseIs c w xs (c′ ∷ N4 t₁ t₂ t₃ t₄)) k) e m st)
                 ≡ vstate frm bl k (sets e (c′ ∷ N4 t₁ t₂ t₃ t₄) (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m)) ∷ W4 w₁ w₂ w₃ w₄)) m′ st
               × At (heapOf m′) (0 , AllocState.next-heap-ref (Mem.alloc m)) 0
                    (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m)) ∷ w₁ ∷ w₂ ∷ w₃ ∷ w₄ ∷ wsx)
               × (∀ hl → ¬ ref-of {FS} hl ≡ AllocState.next-heap-ref (Mem.alloc m) → heapOf m′ hl ≡ heapOf m hl)
               × LocState.halted (Mem.loc m′) ≡ false × Mem.alloc m′ ≡ Mem.alloc (allocM m (hdr + w))
               × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  recl-run frm bl k st c x c′ t₁ t₂ t₃ t₄ w xs wsx w₁ w₂ w₃ w₄ e m ec ax sx (cc′ ∷ cts) c′ts gx bx ge hK fr h =
    proj₁ N , EQ
    , ( trans (UnN L0 (inj₂ (s≤s z≤n))) (trans (UnC L0 (inj₂ (s≤s z≤n))) (wh-hit (heapOf m) L0 ptr))
      , at-++ x′ 1 (W4 w₁ w₂ w₃ w₄) wsx (at-keep {heapOf (proj₁ C)} {heapOf (proj₁ N)} x′ 1 (W4 w₁ w₂ w₃ w₄) (proj₁ (proj₂ (proj₂ C))) (λ j le lt → UnN (cellLoc x′ j) (inj₂ lt)))
          (proj₁ (proj₂ (proj₂ N))) )
    , (λ hl ne → trans (UnN hl (inj₁ ne)) (trans (UnC hl (inj₁ ne)) (wh-miss (heapOf m) L0 ptr hl (λ q → ne (cong (ref-of {FS}) (sym q))))))
    , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ N))))
    , trans (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ N)))))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C))))))
    , trans (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ N)))))) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C))))))
    where
      K   = hdr + w
      nx  = AllocState.next-heap-ref (Mem.alloc m)
      x′  = (0 , nx)
      ptr = cellPtr x′
      L0  = cellLoc x′ 0
      rest = seqI (stN c′ hdr xs) k
      m₁  = allocM m K
      e₁  = set e c′ ptr
      sz₁ : AllocState.block-size (Mem.alloc m₁) nx ≡ K
      sz₁ = size-self K nx (AllocState.block-size (Mem.alloc m))
      sxn : ¬ serial x ≡ nx
      sxn = Data.Nat.Properties.<⇒≢ sx
      A1 = alloc-step frm bl (seqI (vst c′ 0 c′ ∷ cpSt c c′ 1 (N4 t₁ t₂ t₃ t₄)) rest) st c′ K e m h
      S0 = st-step frm bl (seqI (cpSt c c′ 1 (N4 t₁ t₂ t₃ t₄)) rest) st c′ 0 c′ x′ e₁ m₁ (set-hit e c′ ptr) (set-hit e c′ ptr)
                   (inb (Mem.alloc m₁) x′ 0 fr (subst (0 <_) (sym sz₁) (Data.Nat.Properties.<-≤-trans (s≤s z≤n) hK))) h
      m₂  = stM m₁ ptr ptr L0
      C   = copiesRun frm bl rest st c c′ x x′ 1 (N4 t₁ t₂ t₃ t₄) (W4 w₁ w₂ w₃ w₄) e₁ m₂ (trans (set-miss e c′ ptr c cc′) ec) (set-hit e c′ ptr) cts c′ts refl
                      (at-other (heapOf m) x x′ 0 ptr 1 (W4 w₁ w₂ w₃ w₄) sxn ax) sxn fr
                      (subst (5 ≤_) (sym sz₁) (Data.Nat.Properties.≤-trans (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))) hK)) h
      m₃  = proj₁ C
      e₃  = sets e₁ (N4 t₁ t₂ t₃ t₄) (W4 w₁ w₂ w₃ w₄)
      AL3 : Mem.alloc m₃ ≡ Mem.alloc m₁
      AL3 = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ C)))))
      N   = stN-run frm bl k st c′ x′ hdr xs wsx e₃ m₃
                    (trans (sets-miss e₁ (N4 t₁ t₂ t₃ t₄) (W4 w₁ w₂ w₃ w₄) c′ c′ts) (set-hit e c′ ptr))
                    (trans (gets-sets-below e c′ (c′ ∷ (N4 t₁ t₂ t₃ t₄)) (ptr ∷ (W4 w₁ w₂ w₃ w₄)) xs bx (Data.Nat.Properties.≤-refl ∷ ge)) gx)
                    (trans (cong (λ a → AllocState.freed a nx) AL3) fr)
                    (subst (hdr + length xs ≤_) (sym (trans (cong (λ a → AllocState.block-size a nx) AL3) sz₁)) hK)
                    (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ C)))))
      UnN = proj₁ (proj₂ (proj₂ (proj₂ N)))
      UnC = proj₁ (proj₂ (proj₂ (proj₂ C)))

      EQ  = chain3 (twoLo (N4 t₁ t₂ t₃ t₄)) (length xs) (vstate frm bl (seqI (recloseIs c w xs (c′ ∷ N4 t₁ t₂ t₃ t₄)) k) e m st)
                   (vstate frm bl (seqI (cpSt c c′ 1 (N4 t₁ t₂ t₃ t₄)) rest) e₁ m₂ st) (vstate frm bl rest e₃ m₃ st)
                   (vstate frm bl k e₃ (proj₁ N) st) (trans (cong (stepS P) A1) S0) (proj₁ (proj₂ C)) (proj₁ (proj₂ N))
