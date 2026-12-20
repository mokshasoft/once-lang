-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.AssemblePush — plan 0.159 arm 2 (tree-general) B, step 3b-iv: THE PUSH MODE'S STEPS
-- ASSEMBLED. A push instruction runs in a bare function (`FunP.pushFR`: no frame, every name in a register).
--   * `vkeep s`: both machines push `s`'s word into a new frame of one slot (`Joint.joint-vkeep`); the frames are the
--     old chain under a `pushed` node (`SuspendedCallers.Chain.pushed`: the new frame below the old current one, the
--     write misses every frame above), the pushed words alike at the new frame and as before below it (`Live.vstk`).
-- The rest of the straight steps: `VCode.Emit.Assemble`, `VCode.Emit.AssembleWords`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; s≤s; z≤n)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥-elim)
import Data.Empty
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (just)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
import Data.Nat
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.AssemblePush (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Emit.Vop
open import Once.LinCore.VCode.Syntax fmt using (VFun; vkeep; module Step; module Machine; _⨾_)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (kept-refl)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (stack-same; stack-frame; module Rel)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (FlatState; module FlatState; push-word)
open FlatState using (floc; falloc; fpc)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open FlatStepsAPI {FS} using (FlatSteps)
open import Once.LinCore.VCode.Emit.Assemble fmt {FS} using (module Assemble)
open FrameSemantics FS using (Frame; _≺_; ≺-trans; ≺-irrefl; _≟F_; shift-frame; shift-≺)
open MemOps {FS} using (writeLocToStack)

-- two memories written alike at one frame's slot 0: alike there, and elsewhere as they were
wr-eq : ∀ (s₁ s₂ : LocState FS) f₁ f₂ x g → f₁ ≡ f₂ → (f₂ ≢ g → LocState.stackMem s₁ g 0 ≡ LocState.stackMem s₂ g 0)
      → LocState.stackMem (writeLocToStack s₁ f₁ 0 x) g 0 ≡ LocState.stackMem (writeLocToStack s₂ f₂ 0 x) g 0
wr-eq s₁ s₂ f .f x g refl old = go (f ≟F g)
  where
    go : Dec (f ≡ g) → LocState.stackMem (writeLocToStack s₁ f 0 x) g 0 ≡ LocState.stackMem (writeLocToStack s₂ f 0 x) g 0
    go (yes refl) = trans (stack-same s₁ f 0 x) (sym (stack-same s₂ f 0 x))
    go (no ne)    = trans (stack-frame s₁ f 0 x g 0 ne) (trans (old ne) (sym (stack-frame s₂ f 0 x g 0 ne)))

f≢t : false ≡ true → Data.Empty.⊥
f≢t ()

≺-≢ : ∀ {f g} → f ≺ g → f ≢ g
≺-≢ lt refl = ≺-irrefl lt

module AssemblePush (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps)
                    (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Assemble ldConst fr VP k ro H image
  open Rel ldConst using (module MemRel)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS)
  open Calls ldConst fr VP k ro H image using (FunP; module FunP; Frames; keepsA; PushedIn; chain-keep; pushed)
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI)

  -- ★★ `vkeep s`: its word pushed on both sides, the new frame the running function's current one
  step-vkeep : ∀ {s c frm bl e m st fs} (L : Live (vstate frm bl (vkeep s ⨾ c) e m st) fs) → CFu.seqI (Live.P L) (vkeep s) c ≡ true
             → Σ FlatState λ fs′ → Σ (FlatSteps image 1 fs fs′) λ ch → Rel (stepS VP (vstate frm bl (vkeep s ⨾ c) e m st)) fs′
  step-vkeep {s} {c} {frm} {bl} {e} {m} {st} {fs} L sq =
    fs′ , proj₁ (proj₂ J) , subst (λ σ → Rel σ fs′) (sym (proj₁ J)) (inj₁ live′)
    where
      P  = Live.P L
      Rn = Live.run L
      σ₀ = vstate frm bl (vkeep s ⨾ c) e m st
      xs = def-use P (vkeep s) Rn s (CJ.self-mem P s)
      x  = proj₁ xs
      -- a push instruction: its function bare
      nv : ∀ b → Once.LinCore.VCode.Check.Soundness.allIF fmt vopI (FunP.fn P) ≡ b → b ≡ false
      nv true  q = ⊥-elim (f≢t (Once.LinCore.VCode.Check.Soundness.allI-at fmt vopI (FunP.fn P) (proj₂ (Live.place L)) q))
      nv false q = refl
      fr0 : FunP.FR P ≡ 0
      fr0 = FunP.pushFR P (nv _ refl)
      J  = CJ.joint-vkeep P s c frm bl e m st fs fr0 (proj₂ xs) Rn sq
      fs′ = push-word x fs
      σ′ = vstate frm bl c e (pushM x m) st
      al  = falloc fs
      cur = AllocState.current-frame al
      g′  = shift-frame cur 1
      lt  : g′ ≺ cur
      lt  = shift-≺ cur 1 (s≤s z≤n)
      -- the frames: the old chain under the pushed frame (the write misses every frame from the old current one up)
      frames′ : Frames (FunP.B P) (keepsA P) (FunP.h P) st fs′
      frames′ = pushed lt (chain-keep {fs = fs} {fs′} (kept-refl (FunP.h P) (LocState.regs (floc fs)))
                                       (stack-frame (floc fs) g′ 0 x cur (FunP.B P) (≺-≢ lt))
                                       (λ f j lt′ → stack-frame (floc fs) g′ 0 x f j (≺-≢ (≺-trans lt lt′)))
                                       (Live.frames L))
      -- the pushed words: the same at the new frame, as before below it
      gv = shift-frame (AllocState.current-frame (Mem.alloc m)) 1
      gv-eq : gv ≡ g′
      gv-eq = cong (λ a → shift-frame (AllocState.current-frame a) 1) (MemRel.al-eq (CJ.Run.rel {P} Rn))
      old : ∀ g → PushedIn g′ ((cur , AllocState.frame-slots al) ∷ AllocState.saved-frames al) (false ∷ AllocState.marks al) g
          → g′ ≢ g → LocState.stackMem (Mem.loc m) g 0 ≡ LocState.stackMem (floc fs) g 0
      old g (inj₁ eg) ne = ⊥-elim (ne (sym eg))
      old g (inj₂ p)  ne = VStk.at (Live.vstk L) g p
      vstk′ : VStk σ′ fs′
      vstk′ = vstkC λ g p → wr-eq (Mem.loc m) (floc fs) gv g′ x g gv-eq (old g p)
      -- where it stands: past the instruction, in the same function
      a′ : AtO P st σ′
      a′ = subst (AtO P st) (proj₁ J) (stays L tt (after P (just (vkeep s)) (λ _ _ _ → refl) c))
      live′ : Live σ′ fs′
      live′ = record { P = P ; run = proj₂ (proj₂ J) ; frames = frames′ ; frm = Live.frm L ; place = proj₁ (proj₁ a′)
                     ; own = proj₂ a′ ; rok = Live.rok L ; vstk = vstk′ }
