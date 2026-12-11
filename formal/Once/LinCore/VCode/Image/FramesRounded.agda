-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.FramesRounded — ★ THE `--vcode` IMAGE'S FRAMES ARE
-- ROUNDED (`CCC.Machine.LeafPoints.Rounded`, plan 0.111 S4, D772): the start
-- reserves `frOf mainF`, entered at an aligned stack pointer, and each function
-- its `frOf`, entered a return word below one (`Compile.FrameSize`). No other
-- instruction of the image is an entry or a start. For ANY main and functions
-- (no program evaluated, D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.FramesRounded (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (Bool; false; if_then_else_)
open import Once.CCC.Label using (EntryId)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺; ++⁻)
open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ; suc)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.LeafPoints {FS} using (Multiple; Rounded)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun)
open import Once.LinCore.VCode.Image.EmittedFields fmt {FS} using (LdC; VS; module E)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.FrameSize
import Once.LinCore.VCode.Emit.ImageFacts

open FlatMachine {FS} using (fetch; fetch-All; entry-of?)

module R (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) (nf : ∀ e → free e ≡ false) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; colOf; usesF; module InFun)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (progC; funC; funsC; frOf; alignOf)
  module EE = E ldConst ld k ro free

  private
    A = RegOps.align-1 ro

    -- an entry rounded, its return word counted; a start rounded
    Rnd : AbstractInstr → Set
    Rnd i = (∀ m b → i ≡ instr-ctrl (c-entry m b) → Multiple (suc A) (suc b))
          × (∀ b r → i ≡ instr-ctrl (c-start b r) → Multiple (suc A) b)

    just≢nothing : ∀ {X : Set} {x : X} → just x ≡ nothing → ⊥
    just≢nothing ()

    -- neither
    plain : ∀ {i} → VS i → entry-of? i ≡ nothing → Rnd i
    plain v ne = (λ { m b refl → ⊥-elim (just≢nothing ne) }) , (λ { b r refl → ⊥-elim (proj₁ v) })

    plains : ∀ {xs} → All VS xs → All (λ i → entry-of? i ≡ nothing) xs → All Rnd xs
    plains []       []       = []
    plains (v ∷ vs) (n ∷ ns) = plain v n ∷ plains vs ns

    -- what a frame is, its entry's words counted (no function free: every frame rounded)
    round : ∀ f → Multiple (suc A) (VFun.retw f Data.Nat.Base.+ frOf f)
    round f = subst (λ b → Multiple (suc (if b then 0 else A)) (VFun.retw f Data.Nat.Base.+ frOf f)) (nf (VFun.name f))
                (Once.LinCore.VCode.Compile.FrameSize.round-aligned (alignOf f) (VFun.retw f) _)

    tl : ∀ {P : AbstractInstr → Set} {x xs} → All P (x ∷ xs) → All P xs
    tl (_ ∷ a) = a

    fun : ∀ f → VFun.retw f ≡ 1 → All VS (funC f) → All Rnd (funC f)
    fun f r vs = ((λ { m b refl → subst (λ w → Multiple (suc A) (w Data.Nat.Base.+ frOf f)) r (round f) }) , (λ b x ()))
               ∷ plains (tl vs) (EE.EN.restNE f)

    funs : ∀ fs → All (λ f → VFun.retw f ≡ 1) fs → All VS (funsC fs) → All Rnd (funsC fs)
    funs []       []       vs = []
    funs (f ∷ fs) (r ∷ rs) vs = let (a , b) = ++⁻ (funC f) vs in ++⁺ (fun f r a) (funs fs rs b)

    all-rnd : ∀ mainF fs → VFun.retw mainF ≡ 0 → All (λ f → VFun.retw f ≡ 1) fs → All Rnd (progC mainF fs)
    all-rnd mainF fs r rs =
      ((λ m b ()) , (λ { b x refl → subst (λ w → Multiple (suc A) (w Data.Nat.Base.+ frOf mainF)) r (round mainF) }))
      ∷ ++⁺ (plains (proj₁ parts) bne) (funs fs rs (proj₂ parts))
      where
        bm    = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
        bne   = Once.LinCore.VCode.Emit.ImageFacts.Body.bodyNE fmt {FS} ldConst k ro EE.ldNE (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
        parts = ++⁻ bm (EE.tailS mainF fs)

  -- ★★ the image's frames
  rounded : ∀ mainF fs → VFun.retw mainF ≡ 0 → All (λ f → VFun.retw f ≡ 1) fs → Rounded A (progC mainF fs)
  rounded mainF fs r rs = record
    { r-entry = λ p m b e → proj₁ (fetch-All {Rnd} {progC mainF fs} {p} (all-rnd mainF fs r rs) e) m b refl
    ; r-start = λ p b x e → proj₂ (fetch-All {Rnd} {progC mainF fs} {p} (all-rnd mainF fs r rs) e) b x refl }
