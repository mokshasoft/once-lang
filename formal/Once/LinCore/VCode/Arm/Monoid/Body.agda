-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Body (was `ListSum.Body`, `VSumBody`, T4b) — plan 0.159 R2b (D660 O3, D664): ★ THE SUM
-- ARM'S BODY from its head block to its nil block, over `VCode.Arm.Monoid.Loop`'s
-- loop and end block: the list's word tested; nil goes straight on, a cell
-- runs the loop (five steps a cell) and the end block (the segment freed).
-- Split from `VCode.Arm.Monoid.Loop` for the module time cap (D664).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
open import Data.Bool.Base using (Bool; false)
open import Data.List.Base using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Monoid.Body
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vfreec; brt; jmp; _⨾_; module Step; module Machine)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Emit.RegisterSigop
open import Data.List.Membership.Propositional using (_∈_)

module B {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegX; rAns)
  open L {FS} U ncty wordOf ldConst fr P

  ----------------------------------------------------------------------
  -- 7. ★ FROM THE HEAD TO THE NIL BLOCK: the list's word tested; nil goes
  -- straight on, a cell runs the loop and the end block
  ----------------------------------------------------------------------

  module Body (s : Sig) (hFirst : Bool) (wE : ℕ) (g : Gen) (kW : W) (IntW : W → Set) (fsF : ℕ)
              (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                  → RegX s (argsOf hFirst h a) m)
              (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
              (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) (wC : ℕ) (nb : VCode ℕ) where
    open Arm s hFirst wE g kW IntW fsF rx rint

    a₀ cl₀ a₂ nilL : ℕ
    a₀ = wE + 2 ; cl₀ = wE + 3 ; a₂ = wE + 13 ; nilL = 3

    headBody endBody : VCode ℕ
    headBody = brt cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ cl₀ ∷ [])
    endBody  = vfreec f₃ l₃ wC ⨾ jmp nilL (a₃ ∷ [])

    last-eq : ∀ i is → lastOf i is ≡ lastI i is
    last-eq i []       = refl
    last-eq i (j ∷ js) = last-eq j js

    module Go (bc : blockAt bl consL ≡ just (vblock (a₁ ∷ cl₁ ∷ f₁ ∷ []) consBody))
              (be : blockAt bl endL ≡ just (vblock (a₃ ∷ f₃ ∷ l₃ ∷ []) endBody))
              (bn : blockAt bl nilL ≡ just (vblock (a₂ ∷ []) nb)) where
      open Loop frm bl st endBody bc be
      open End frm bl st wC a₃ f₃ l₃ a₂ nilL nb bn

      ToNil : Env → Mem → W → List W → List Id → Set
      ToNil e m z hs is = Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate frm bl headBody e m st) ≡ vstate frm bl nb e′ m′ st
                          × e′ a₂ ≡ just (accOf z (map gen hs)) × Freed m m′ is

      -- ★ the head's test, then the loop and the end block, or straight to the nil
      toNil : ∀ hs is (e : Env) m {x z} → e a₀ ≡ just z → e cl₀ ≡ just x → IntW z → All IntW (map gen hs) → GenIn g wE kW e
            → LSegG g (LocState.heapMem (Mem.loc m)) x hs is → Cells wC (Mem.alloc m) is
            → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
            → ToNil e m z hs is
      toNil [] [] e m {x} {z} ez ex iz [] gi refl C hm al =
        1 , set e a₂ z , m
        , step+ 0 (vstate frm bl headBody e m st) (vstate frm bl nb (set e a₂ z) m st)
            (trans (brt-step frm bl st cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ cl₀ ∷ []) e m ex refl hm)
                   (jump-eq (vstate frm bl headBody e m st) nilL (a₀ ∷ []) bn
                      (trans (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e [])) nothing) ez) refl)))
            refl
        , set-hit e a₂ z
        , freed-nil (kept-refl m hm)
      toNil (h ∷ hs) (i ∷ is) e m {x} {z} ez ex iz (ih ∷ ihs) gi sg@(refl , _) C hm al =
        suc (loopN hs + 2) , e₂ , proj₁ ER
        , step+ (loopN hs + 2) σ₀ σ₁ HD (proj₁ (proj₂ ER))
        , set-hit eL a₂ (accOf z (map gen (h ∷ hs)))
        , kept-freed KL (proj₂ (proj₂ ER))
        where
          e₁ : Env
          e₁ = sets e (a₁ ∷ cl₁ ∷ f₁ ∷ []) (z ∷ cellPtr i ∷ cellPtr i ∷ [])
          σ₀ σ₁ : VState
          σ₀ = vstate frm bl headBody e m st
          σ₁ = vstate frm bl consBody e₁ m st
          LO : Out e₁ m hs is i h z (cellPtr i)
          LO = loop hs is {i} {h} {z} {cellPtr i} e₁ m iz ih ihs
                 (gset (set (set e a₁ z) cl₁ (cellPtr i)) 6 (cellPtr i) (λ ()) (gset (set e a₁ z) 5 (cellPtr i) (λ ()) (gset e 4 z (λ ()) gi)))
                 (trans (set-miss (set (set e a₁ z) cl₁ (cellPtr i)) f₁ (cellPtr i) a₁ (ne (λ ())))
                    (trans (set-miss (set e a₁ z) cl₁ (cellPtr i) a₁ (ne (λ ()))) (set-hit e a₁ z)))
                 (trans (set-miss (set (set e a₁ z) cl₁ (cellPtr i)) f₁ (cellPtr i) cl₁ (ne (λ ()))) (set-hit (set e a₁ z) cl₁ (cellPtr i)))
                 (set-hit (set (set e a₁ z) cl₁ (cellPtr i)) f₁ (cellPtr i))
                 sg hm al
          eL : Env
          eL = proj₁ LO
          mL : Mem
          mL = proj₁ (proj₂ LO)
          KL : Kept m mL
          KL = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LO)))))
          -- the head's branch, to the loop's block
          HD : stepS P σ₀ ≡ σ₁
          HD = trans (brt-step frm bl st cl₀ nilL (a₀ ∷ []) consL (a₀ ∷ cl₀ ∷ cl₀ ∷ []) e m ex refl hm)
                     (jump-eq σ₀ consL (a₀ ∷ cl₀ ∷ cl₀ ∷ []) bc (gets3 e {a₀} {cl₀} {cl₀} ez ex ex))
          e₂ : Env
          e₂ = set eL a₂ (accOf z (map gen (h ∷ hs)))
          -- the loop, then the end block: the last cell's chain freed, on to the nil block
          ER = end-then g (loopN hs) σ₁ eL mL i hs is h (proj₁ (proj₂ (proj₂ LO)))
                 (proj₁ (proj₂ (proj₂ (proj₂ LO)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ LO)))))
                 (trans (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LO)))))) (cong (λ j → just (cellPtr j)) (last-eq i is)))
                 (lsegG-stable g (Kept.k-heap KL) (h ∷ hs) (i ∷ is) sg)
                 (cells-eq (Kept.k-al KL) C) (Kept.k-hlt KL)
