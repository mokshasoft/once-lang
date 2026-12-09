-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.CopyCellWords (was `VLoadCopies`, T4b) — plan 0.159 R2b (D741): ★ A CELL'S WORDS COPIED
-- into another's on the VCode machine (`cpSt`, the middle of
-- `VCode.Compile.Lower.Lowering.recloseIs`): each word loaded from the old cell into a
-- fresh name, then stored at the same word of the new one. The new block
-- reads them back; the old one is only read. Opaque (`copiesRun`, its count
-- `twoLo`): at concrete names its run would unfold in every type naming it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Machine.CopyCellWords
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vst; vld; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (size-self)
open import Once.LinCore.VCode.Machine.BuildHeader fmt ans bw using (twoL)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.BuildHeader

-- the old cell's words copied: each loaded from `c` into its name, then stored into `c′` at the same word
cpSt : ℕ → ℕ → ℕ → List ℕ → List (VIns ℕ)
cpSt c c′ o []       = []
cpSt c c′ o (t ∷ ts) = vld t c o ∷ vst c′ o t ∷ cpSt c c′ (suc o) ts

module RC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; set-miss; set-hit; sets-miss; gets-sets-below)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (st-step; ld-step; ldM; stN-run; alloc-step; allocM; stM; inb; wh-hit; wh-miss; steps-+)
  open Once.LinCore.VCode.Machine.BuildHeader.H fmt ans bw {FS} U ncty wordOf ldConst fr P using (at-keep; at-++)
  open Lowering U ncty using (seqI; recloseIs)

  heapOf : Mem → HeapLocation → Maybe W
  heapOf m = LocState.heapMem (Mem.loc m)

  -- a store into another block keeps a cell's words
  at-other : ∀ (H : HeapLocation → Maybe W) x x′ o′ y o ws → ¬ serial x ≡ serial x′ → At H x o ws
           → At (Once.CCC.Machine.SMCore.MemOps.writeHeapMem {FS} H (cellLoc x′ o′) y) x o ws
  at-other H x x′ o′ y o ws sx a =
    at-keep x o ws a (λ j _ _ → wh-miss H (cellLoc x′ o′) y (cellLoc x j) (λ q → sx (sym (cong (ref-of {FS}) q))))

  -- ★ the copies: each word loaded from the old cell `x`, stored at the same word of `x′`
  copiesRun′ : ∀ frm bl k st c c′ x x′ o (ts : List ℕ) (ws : List W) (e : Env) m
            → e c ≡ just (cellPtr x) → e c′ ≡ just (cellPtr x′)
            → All (λ t → ¬ c ≡ t) ts → All (λ t → ¬ c′ ≡ t) ts → length ts ≡ length ws
            → At (heapOf m) x o ws → ¬ serial x ≡ serial x′
            → AllocState.freed (Mem.alloc m) (serial x′) ≡ false → o + length ts ≤ AllocState.block-size (Mem.alloc m) (serial x′)
            → LocState.halted (Mem.loc m) ≡ false
            → Σ Mem λ m′ → stepsS P (twoL ts) (vstate frm bl (seqI (cpSt c c′ o ts) k) e m st) ≡ vstate frm bl k (sets e ts ws) m′ st
                × At (heapOf m′) x′ o ws
                × (∀ hl → (¬ ref-of {FS} hl ≡ serial x′ ⊎ HeapLocation.heap-offset hl < o) → heapOf m′ hl ≡ heapOf m hl)
                × LocState.halted (Mem.loc m′) ≡ false × Mem.alloc m′ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
  copiesRun′ frm bl k st c c′ x x′ o []       []       e m ec ec′ _ _ _ _ _ _ _ h = m , refl , tt , (λ _ _ → refl) , h , refl , refl
  copiesRun′ frm bl k st c c′ x x′ o []       (_ ∷ _)  e m ec ec′ _ _ () _ _ _ _ h
  copiesRun′ frm bl k st c c′ x x′ o (_ ∷ _)  []       e m ec ec′ _ _ () _ _ _ _ h
  copiesRun′ frm bl k st c c′ x x′ o (t ∷ ts) (w ∷ ws) e m ec ec′ (ct ∷ cts) (c′t ∷ c′ts) ln (hx , ax) sx fr le h =
    proj₁ R
    , trans (cong (stepsS P (twoL ts)) (trans (cong (stepS P) S₁) S₂)) (proj₁ (proj₂ R))
    , (trans (Un (cellLoc x′ o) (inj₂ (Data.Nat.Properties.n<1+n o))) (wh-hit (heapOf m) (cellLoc x′ o) w) , proj₁ (proj₂ (proj₂ R)))
    , (λ hl q → trans (Un hl (weak q)) (wh-miss (heapOf m) (cellLoc x′ o) w hl (ne hl q)))
    , proj₂ (proj₂ (proj₂ (proj₂ R)))
    where
      e₁ = set e t w
      m₁ = ldM m (cellPtr x) w
      lt : o < AllocState.block-size (Mem.alloc m) (serial x′)
      lt = Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.m<m+n o (s≤s z≤n)) le
      S₁ = ld-step frm bl (vst c′ o t ⨾ seqI (cpSt c c′ (suc o) ts) k) st t c o x e m ec hx h
      S₂ = st-step frm bl (seqI (cpSt c c′ (suc o) ts) k) st c′ o t x′ e₁ m₁ (trans (set-miss e t w c′ c′t) ec′) (set-hit e t w)
                   (inb (Mem.alloc m) x′ o fr lt) h
      m₂ = stM m₁ (cellPtr x′) w (cellLoc x′ o)
      le′ : suc o + length ts ≤ AllocState.block-size (Mem.alloc m) (serial x′)
      le′ = subst (_≤ AllocState.block-size (Mem.alloc m) (serial x′)) (Data.Nat.Properties.+-suc o (length ts)) le
      R = copiesRun′ frm bl k st c c′ x x′ (suc o) ts ws e₁ m₂ (trans (set-miss e t w c ct) ec) (trans (set-miss e t w c′ c′t) ec′) cts c′ts
                    (Data.Nat.Properties.suc-injective ln) (at-other (heapOf m) x x′ o w (suc o) ws sx ax) sx fr le′ h
      Un = proj₁ (proj₂ (proj₂ (proj₂ R)))
      weak : ∀ {hl} → (¬ ref-of {FS} hl ≡ serial x′ ⊎ HeapLocation.heap-offset hl < o)
           → (¬ ref-of {FS} hl ≡ serial x′ ⊎ HeapLocation.heap-offset hl < suc o)
      weak (inj₁ a) = inj₁ a
      weak (inj₂ b) = inj₂ (Data.Nat.Properties.m<n⇒m<1+n b)
      ne : ∀ hl → (¬ ref-of {FS} hl ≡ serial x′ ⊎ HeapLocation.heap-offset hl < o) → ¬ cellLoc x′ o ≡ hl
      ne .(cellLoc x′ o) (inj₁ a) refl = a refl
      ne .(cellLoc x′ o) (inj₂ b) refl = Data.Nat.Properties.<-irrefl refl b

  -- (opaque: applied at concrete names, its run would unfold in every type that mentions it)
  opaque
    -- the copies' step count, opaque: no literal count unfolds the machine in a type
    twoLo : List ℕ → ℕ
    twoLo = twoL

    -- its value, where a count is compared (D744: a trace's length)
    twoLo-eq : ∀ ts → twoLo ts ≡ twoL ts
    twoLo-eq ts = refl

    copiesRun : ∀ frm bl k st c c′ x x′ o (ts : List ℕ) (ws : List W) (e : Env) m
              → e c ≡ just (cellPtr x) → e c′ ≡ just (cellPtr x′)
              → All (λ t → ¬ c ≡ t) ts → All (λ t → ¬ c′ ≡ t) ts → length ts ≡ length ws
              → At (heapOf m) x o ws → ¬ serial x ≡ serial x′
              → AllocState.freed (Mem.alloc m) (serial x′) ≡ false → o + length ts ≤ AllocState.block-size (Mem.alloc m) (serial x′)
              → LocState.halted (Mem.loc m) ≡ false
              → Σ Mem λ m′ → stepsS P (twoLo ts) (vstate frm bl (seqI (cpSt c c′ o ts) k) e m st) ≡ vstate frm bl k (sets e ts ws) m′ st
                  × At (heapOf m′) x′ o ws
                  × (∀ hl → (¬ ref-of {FS} hl ≡ serial x′ ⊎ HeapLocation.heap-offset hl < o) → heapOf m′ hl ≡ heapOf m hl)
                  × LocState.halted (Mem.loc m′) ≡ false × Mem.alloc m′ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
    copiesRun = copiesRun′

