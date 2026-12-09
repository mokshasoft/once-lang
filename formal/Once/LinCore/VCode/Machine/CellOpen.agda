-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.CellOpen (was `VCellOpen`, T4b) — plan 0.159 (D740): ★ A TRAMPOLINE'S PROLOGUE
-- on the VCode machine: the cell's contents loaded from its header on
-- (`ldN p hdr xs`), then (a one-shot closure, a ν's observation, a free)
-- the cell freed (`vfree p (hdr + w)`). The heap and the marks change at
-- the cell's block only (`Frm` over `[serial ι]`); the log, the halting,
-- the frames are kept. And the image's side: a value inside the freed cell
-- (or beside it in the top operand) is off its block (`off-in`), the
-- image counting the cell once and the placement one-to-one on held ids.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (false)
open import Data.Empty using (⊥)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Machine.CellOpen
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; serial; hdr)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same; Heap)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; vfree; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (ldN; module Lowering)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.Names
import Once.CCC.Codegen.ChainFreeOk
import Once.CCC.Codegen.AllocExpandRen

module CO {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; sets; withI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepsS)
  open Lowering U ncty using (seqI)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldN-run; steps-+; free-step; free-run)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (sets-miss)
  open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll; freeAll-miss; freeAll-mark-miss; freeAll-loc; freeAll-al)

  -- the memory after the free of block `b` (`Input1` its pointer)
  freeM : ℕ → Mem → Mem
  freeM b m = mem (proj₁ (freeAll (b ∷ []) (Mem.loc (withI (Once.CCC.Codegen.AllocExpandRen.blk {FS} b) m)) (Mem.alloc m)))
                  (proj₂ (freeAll (b ∷ []) (Mem.loc (withI (Once.CCC.Codegen.AllocExpandRen.blk {FS} b) m)) (Mem.alloc m)))

  -- what the prologue keeps
  record Kept (m m′ : Mem) (L : List ℕ) : Set where
    field
      k-frm    : Frm (LocState.heapMem (Mem.loc m)) (LocState.heapMem (Mem.loc m′)) (Mem.alloc m) (Mem.alloc m′) L
      k-halted : LocState.halted (Mem.loc m′) ≡ LocState.halted (Mem.loc m)
      k-log    : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
      k-slots  : AllocState.frame-slots (Mem.alloc m′) ≡ AllocState.frame-slots (Mem.alloc m)
      k-saved  : AllocState.saved-frames (Mem.alloc m′) ≡ AllocState.saved-frames (Mem.alloc m)

  -- ★★ the contents loaded, the cell freed
  open-free : ∀ fb bl (c : VCode ℕ) st p (ι : Id) xs wx w (e : Env) m
            → e p ≡ just (cellPtr ι) → All (λ d → ¬ p ≡ d) xs
            → At (LocState.heapMem (Mem.loc m)) ι hdr wx → length xs ≡ length wx
            → AllocState.freed (Mem.alloc m) (serial ι) ≡ false → AllocState.block-size (Mem.alloc m) (serial ι) ≡ hdr + w
            → LocState.halted (Mem.loc m) ≡ false
            → Σ Mem λ m₂ → stepsS P (length xs + 1) (vstate fb bl (seqI (ldN p hdr xs) (vfree p (hdr + w) ⨾ c)) e m st)
                             ≡ vstate fb bl c (sets e xs wx) m₂ st
                × Kept m m₂ (serial ι ∷ [])
  open-free fb bl c st p ι xs wx w e m ep nd at len fz bs h =
    m₂ , EQ , record { k-frm = fm ; k-halted = HL ; k-log = LG ; k-slots = SL ; k-saved = SV }
    where
      R1 = ldN-run fb bl (vfree p (hdr + w) ⨾ c) st p ι hdr xs wx e m ep nd at len h
      m₁ = proj₁ R1
      AL1 : Mem.alloc m₁ ≡ Mem.alloc m
      AL1 = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R1))))
      HP1 : LocState.heapMem (Mem.loc m₁) ≡ LocState.heapMem (Mem.loc m)
      HP1 = proj₁ (proj₂ (proj₂ R1))
      h₁ : LocState.halted (Mem.loc m₁) ≡ false
      h₁ = proj₁ (proj₂ (proj₂ (proj₂ R1)))
      e₁ = sets e xs wx
      ep₁ : e₁ p ≡ just (cellPtr ι)
      ep₁ = trans (sets-miss e xs wx p nd) ep
      b = serial ι
      s′ = Mem.loc (withI (cellPtr ι) m₁)
      FA = freeAll (b ∷ []) s′ (Mem.alloc m₁)
      m₂ = freeM b m₁
      R2 = free-run (hdr + w) m₁ b (trans (cong (λ a → AllocState.block-size a b) AL1) bs)
                    (trans (cong (λ a → AllocState.freed a b) AL1) fz) (s≤s z≤n)
      EQ : stepsS P (length xs + 1) (vstate fb bl (seqI (ldN p hdr xs) (vfree p (hdr + w) ⨾ c)) e m st) ≡ vstate fb bl c e₁ m₂ st
      EQ = trans (steps-+ (length xs) 1 _)
             (trans (cong (stepsS P 1) (proj₁ (proj₂ R1)))
                    (trans (free-step fb bl c st p (hdr + w) e₁ m₁ ep₁ h₁)
                           (cong (λ q → vstate fb bl c e₁ q st) R2)))
      LOC = freeAll-loc (b ∷ []) s′ (Mem.alloc m₁)
      ALC = freeAll-al (b ∷ []) s′ (Mem.alloc m₁)
      HL : LocState.halted (proj₁ FA) ≡ LocState.halted (Mem.loc m)
      HL = trans (cong LocState.halted (proj₂ LOC)) (trans h₁ (sym h))
      LG : LocState.ev-log (proj₁ FA) ≡ LocState.ev-log (Mem.loc m)
      LG = trans (cong LocState.ev-log (proj₂ LOC)) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R1)))))
      SL : AllocState.frame-slots (proj₂ FA) ≡ AllocState.frame-slots (Mem.alloc m)
      SL = trans (cong AllocState.frame-slots (proj₂ ALC)) (cong AllocState.frame-slots AL1)
      SV : AllocState.saved-frames (proj₂ FA) ≡ AllocState.saved-frames (Mem.alloc m)
      SV = trans (cong AllocState.saved-frames (proj₂ ALC)) (cong AllocState.saved-frames AL1)
      fm : Frm (LocState.heapMem (Mem.loc m)) (LocState.heapMem (proj₁ FA)) (Mem.alloc m) (proj₂ FA) (b ∷ [])
      fm = record
        { h-miss = λ hl q → trans (freeAll-miss (b ∷ []) s′ (Mem.alloc m₁) hl q) (cong (λ G → G hl) HP1)
        ; a-size = λ x → trans (cong (λ a → AllocState.block-size a x) (proj₂ ALC)) (cong (λ a → AllocState.block-size a x) AL1)
        ; a-next = trans (cong AllocState.next-heap-ref (proj₂ ALC)) (cong AllocState.next-heap-ref AL1)
        ; a-free = λ x q → trans (freeAll-mark-miss (b ∷ []) s′ (Mem.alloc m₁) x q) (cong (λ a → AllocState.freed a x) AL1) }

  -- ★ the contents loaded, the cell kept (a many-use closure's, a copy's view)
  open-keep : ∀ fb bl (c : VCode ℕ) st p (ι : Id) xs wx (e : Env) m
            → e p ≡ just (cellPtr ι) → All (λ d → ¬ p ≡ d) xs
            → At (LocState.heapMem (Mem.loc m)) ι hdr wx → length xs ≡ length wx
            → LocState.halted (Mem.loc m) ≡ false
            → Σ Mem λ m₁ → stepsS P (length xs) (vstate fb bl (seqI (ldN p hdr xs) c) e m st) ≡ vstate fb bl c (sets e xs wx) m₁ st
                × LocState.heapMem (Mem.loc m₁) ≡ LocState.heapMem (Mem.loc m) × LocState.halted (Mem.loc m₁) ≡ false
                × Mem.alloc m₁ ≡ Mem.alloc m × LocState.ev-log (Mem.loc m₁) ≡ LocState.ev-log (Mem.loc m)
  open-keep fb bl c st p ι xs wx e m ep nd at len h = ldN-run fb bl c st p ι hdr xs wx e m ep nd at len h

  ----------------------------------------------------------------------
  -- ★ the image's side: a value in the freed cell is off its block
  ----------------------------------------------------------------------

  private
    twice : ∀ {a} → 1 ≤ a → a + 1 ≤ 1 → ⊥
    twice {zero}  ()        _
    twice {suc a} _         (s≤s le) = absurd (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m 1 a) le)
      where
        absurd : 1 ≤ 0 → ⊥
        absurd ()

  -- a value counted beside the cell `i` (its counts plus the cell's under the held ones) is off the cell's block
  off-in : ∀ {θ : Id → ℕ} {h : Heap} {A} (w : MV A) (i : Id)
         → (∀ j → cnt w j + δ i j ≤ h j) → (∀ j → h j ≤ 1) → Inj θ h → Off θ w (θ i ∷ [])
  off-in {θ} {h} w i le le1 inj j hj pj = ne ∷ []
    where
      ne : ¬ θ j ≡ θ i
      ne eq = twice (subst (λ q → 1 ≤ cnt w q) J hj)
                    (Data.Nat.Properties.≤-trans (subst (λ d → cnt w i + d ≤ h i) (δ-same i) (le i)) (le1 i))
        where
          hj≥ : 1 ≤ h j
          hj≥ = Data.Nat.Properties.≤-trans hj (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (cnt w j) (δ i j)) (le j))
          hi≥ : 1 ≤ h i
          hi≥ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-reflexive (sym (δ-same i)))
                  (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (δ i i) (cnt w i)) (le i))
          J : j ≡ i
          J = inj j i hj≥ hi≥ pj eq
