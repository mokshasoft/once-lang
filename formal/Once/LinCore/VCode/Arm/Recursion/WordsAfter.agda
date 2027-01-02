-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

-- A words run's precondition after another words run (plan 0.159, the other tree walks, height B, H3): what
-- `SunkWords.SW.Words.wordsRun` asks of the environment and memory (`WPre`) still holds after a run of it (`WOut`): the
-- held and joined names below its first fresh name are kept (`keep`), the fields it loaded are its `have` (`ldk`),
-- and it writes no memory (`ro`). So a pick's side (`Lower.sideW`: the words of one side, then its `ret`) runs after
-- block 5's words (the test's) over the same symbols, as nil's words after the call path's.

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Data.Nat.Base using (ℕ; _≤_)

module Once.LinCore.VCode.Arm.Recursion.WordsAfter (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.Bool.Base using (Bool)
import Data.Nat.Properties
import Data.List.Relation.Unary.All
open import Data.List.Base using (List; [])
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; trans; cong)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms)
open import Once.LinCore.VCode.Arm.Recursion.Sunk fmt ans bw using (module SL)
open import Once.LinCore.VCode.Arm.Recursion.SunkWords fmt ans bw using (module SW)

module WA {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ))
          (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV)
          (fb : ℕ) (ci : Id) (fw : ℕ → Rel.W {FS} U wordOf)
          (FA : List ℕ) (lok : L.LitOK {FS} U ncty wordOf ldConst fr Pv) (oV : EX.OpC {FS} U ncty wordOf ldConst fr Pv)
          (ss : Syms) (hs : List ℕ) (Rd : ℕ → Set) where
  open Rel {FS} U wordOf using (cellLoc)
  open Lowering U ncty using (cellOff)
  open SL {FS} U ncty wordOf ldConst fr Pv using (module RO)
  module Wd = SW.Words {FS} U ncty wordOf ldConst fr Pv own xT wC w ks g nils nodes fb ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss hs Rd using (WOut; WPre; module WOut; module WPre)
  open Wd using (WPre; module WPre; WOut; module WOut)

  -- ★ the precondition after a run, at any later first fresh name `fr″`
  wpre-after : ∀ {frm bl k st e₀ m f avs is rs f′ hv have f″} → WPre e₀ m f have
             → (O : WOut frm bl k st e₀ m f avs is rs f′ hv) → f′ ≤ f″ → WPre (WOut.e′ O) (WOut.m′ O) f″ hv
  wpre-after P O le =
    let up = Data.Nat.Properties.≤-trans (WOut.up O) le in
    record
    { hf    = WOut.ldk O
    ; hFA   = WOut.hFA′ O
    ; sym-f = WPre.sym-f P
    ; sym-n = λ mk rk qa en → trans (WOut.keep O _ (WPre.bel P en) (proj₂ (WPre.sym-n P mk rk qa en))) (proj₁ (WPre.sym-n P mk rk qa en))
                              , proj₂ (WPre.sym-n P mk rk qa en)
    ; bel   = λ en → Data.Nat.Properties.<-≤-trans (WPre.bel P en) up
    ; fbb   = λ jf → Data.Nat.Properties.<-≤-trans (WPre.fbb P jf) up
    ; ptr   = trans (WOut.keep O xT (WPre.xlt P) (WPre.xnf P)) (WPre.ptr P)
    ; xnf   = WPre.xnf P
    ; xlt   = Data.Nat.Properties.<-≤-trans (WPre.xlt P) up
    ; cw    = λ {j} jf → trans (cong (λ Lc → LocState.heapMem Lc (cellLoc ci (cellOff wC j))) (RO.rl (WOut.ro O))) (WPre.cw P jf)
    ; hlt   = trans (cong LocState.halted (RO.rl (WOut.ro O))) (WPre.hlt P)
    }

  -- ★ the loaded fields forgotten: a run of the next block's words starts with none
  wpre-none : ∀ {e₀ m f hv} → WPre e₀ m f hv → WPre e₀ m f []
  wpre-none P = record
    { hf = λ () ; hFA = Data.List.Relation.Unary.All.[] ; sym-f = WPre.sym-f P ; sym-n = WPre.sym-n P ; bel = WPre.bel P
    ; fbb = WPre.fbb P ; ptr = WPre.ptr P ; xnf = WPre.xnf P ; xlt = WPre.xlt P ; cw = WPre.cw P ; hlt = WPre.hlt P }
