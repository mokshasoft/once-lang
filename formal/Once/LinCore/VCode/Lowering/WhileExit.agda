-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Lowering.WhileExit — plan 0.159, ana Part B, B3: ★ A WHILE'S EXIT BLOCK. Where more than one arm
-- (or none) leaves the loop, `Lower.whileW` reserves a block, each arm's end jumps to it (`PointLowering.exitW`), and
-- what followed the loop is lowered there, over fresh names: the block's place, its point (in the loop's own walk) and
-- its names (`ExitAt`), read off the loop's point.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _<_)
import Data.Nat
open import Data.Nat.Properties using (≤-refl; <⇒≤; <-≤-trans)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.List.Base using (List; []; _∷_; length; replicate)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Lowering.WhileExit
  (fmt : TargetNum)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (_⊕t_)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; loop; _⨾_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Syntax fmt using (vblock; jmp)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (St; module St; Kont; reserve; module Lowering)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (res-<; module At; module Md)

module WX (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (F : St) where
  open Lowering U ncty using (flatN; withTop; freshS; lowT₁; canWhile; outsC; whileL; plainL; whileW)
  open G U ncty using (freshS-blks; freshS-≤; lowT₁-g)
  open Md U ncty using (lowM; lowM-g; plain-eq; plain-ok; plainNI; if-true)
  open At U ncty F using (VLow; vlow; module VLow; codeOf)

  record ExitAt {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
                (L : VLow (loop {cnt = cnt} b ⨾ k′)) : Set where
    field
      Lx  : VLow k′
      blk : bAt (St.blks F) (length (St.blks (VLow.σ L))) ≡ just (vblock (flatN (VLow.nm Lx)) (codeOf Lx))
      mx  : VLow.m Lx ≡ VLow.m L
      -- its names: fresh, of the shape after the loop
      tx  : St
      nx  : VLow.nm Lx ≡ proj₁ (freshS (withTop {B = B} (VLow.nm L) (replicate (wsz B) 0)) tx)
      fx  : St.fresh (VLow.σ Lx) ≡ St.fresh (proj₂ (freshS (withTop {B = B} (VLow.nm L) (replicate (wsz B) 0)) tx))

  whileExit : ∀ {E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
              (L : VLow (loop {cnt = cnt} b ⨾ k′)) → (cnt ∧ canWhile b) ≡ true → (outsC b Data.Nat.≡ᵇ 1) ≡ false → ExitAt L
  whileExit {E} {Es} {A} {B} {S} {cnt = cnt} {b = b} {k′} (vlow nm (eb , ek) m ok σ fi₀) wl eo =
    let kk : Kont (E ∷ Es ∣ B ∷ S)
        kk nm′ σ′ = lowM nm′ k′ ek m σ′
        pp = plainNI m {i = loop {cnt = cnt} b} {c = k′} {ec = ek} refl refl refl
        eq = trans (plain-eq m nm (loop {cnt = cnt} b) k′ eb ek σ pp)
                   (trans (if-true (cnt ∧ canWhile b) {x = whileL nm b eb kk σ} {y = plainL nm b eb kk σ} wl)
                          (cong (whileW nm b eb kk σ) eo))
        fi = subst (λ q → Fin σ (proj₂ q) F) eq fi₀
        s₁ = proj₂ (reserve σ) ; x = length (St.blks σ)
        jx : Kont (E ∷ Es ∣ B ∷ S)
        jx nB σ′ = jmp x (flatN nB) , σ′
        r₄ = lowT₁ jx b eb nm nm b eb s₁
        tm = withTop {B = B} nm (replicate (wsz B) 0)
        r₅ = freshS tm (proj₂ r₄) ; xn = proj₁ r₅
        r₆ = lowM xn k′ ek m (proj₂ r₅)
        bx = vblock (flatN xn) (proj₁ r₆)
        g₅ : Grows s₁ (proj₂ r₅)
        g₅ = grows-trans (lowT₁-g (λ nB σ′ → grows-refl) b eb nm nm b eb s₁) (grows-same (freshS-blks tm (proj₂ r₄)) (freshS-≤ tm (proj₂ r₄)))
        x<₅ : x < length (St.blks (proj₂ r₅))
        x<₅ = <-≤-trans (res-< σ) (grows-len g₅)
    in record { Lx = vlow xn ek m (plain-ok m (loop {cnt = cnt} b) k′ ek pp ok) (proj₂ r₅) (fin-fillˡ {σ′ = proj₂ r₅} x bx fi (<⇒≤ x<₅) x<₅)
              ; blk = fill-final x bx {a = proj₂ r₆} fi ≤-refl (<-≤-trans x<₅ (grows-len (lowM-g xn k′ ek m (proj₂ r₅)))) grows-refl
              ; mx = refl ; tx = proj₂ r₄ ; nx = refl ; fx = refl }
