-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitAssemble — plan 0.159 R4 (g) (D576): ★ THE JOINTS
-- ASSEMBLED, part 1 — the suspended frames across a straight step.
--
-- Every VCode step is in the joint (D552–D575): each relates the running
-- frame (`Run`). Beside it the suspended callers (`EmitCall.Frames`) must be
-- kept by a straight step (`frames-straight`): the flat code keeps the
-- current frame, the saved frames and the returns (`Keeps`, D570), every
-- other frame's cells (`OkRun`: a store through a register only into the
-- current frame or the heap) and the current frame's slot `B` (`OkBRun`).
-- `frames-run` is that, for any straight trace. Most instructions' code
-- stores only into names' slots (`suc (B + c)`) — `Free`/`FreeB` by their
-- forms (`SynI`, `synQ`); a store through a pointer (`vst`) and a sigop
-- (`vop`) need the registers' words at the step (left to their joints).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Relation.Nullary using (¬_)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.EmitAssemble (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VEmit
open import Once.LinCore.VCode fmt using (VFun; VIns; vmov; vld; vaddr; valloc; vfree; vlit; vtag; vcode; vnz)
open import Once.LinCore.EmitFlat {FS} using (runS)
open import Once.LinCore.EmitJoint fmt {FS} using (Keeps; runS-keeps)
open import Once.LinCore.EmitFrames {FS} using (OkRun; OkBRun; Free; FreeB; runS-other; runS-slot; runS-saved; runS-fret)
open import Once.LinCore.EmitRet fmt {FS} using (keeps-cur)
open import Once.LinCore.EmitCall fmt {FS} using (module Calls)

-- ★ a straight trace keeps the frames: what keeps the current one's other frames and its slot `b`
module RunFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (k : ℕ) (image : AbstractTrace) where
  open Calls ldConst fr k image using (Frames; frames-straight)

  frames-run : ∀ t → All Keeps t → ∀ {b st fs} → OkRun t fs → OkBRun b t fs → Frames b st fs → Frames b st (runS t fs)
  frames-run t K {b} {st} {fs} ok okb F =
    frames-straight (proj₂ (runS-keeps t K fs)) (runS-saved t fs) (runS-fret t fs)
                    (runS-other t fs (keeps-cur K) ok) (runS-slot b t fs (keeps-cur K) okb) F

-- ★ the forms of most instructions' code: loads, stores into names' slots, the heap's and the register ops
module Forms (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) where
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (insC; get; put; into; base; locN; inReg; sl; gp)

  -- the instructions whose code has only these forms
  data SynI : VIns ℕ → Set where
    s-mov   : ∀ d s → SynI (vmov d s)
    s-ld    : ∀ d p j → SynI (vld d p j)
    s-addr  : ∀ d p j → SynI (vaddr d p j)
    s-alloc : ∀ d j → SynI (valloc d j)
    s-free  : ∀ p j → SynI (vfree p j)
    s-lit   : ∀ {b} d (v : Lit b) → SynI (vlit d v)
    s-tag   : ∀ d t → SynI (vtag d t)
    s-code  : ∀ d ℓ → SynI (vcode d ℓ)
    s-nz    : ∀ d s → SynI (vnz d s)

  module _ {Q : AbstractInstr → Set}
           (q-ld    : ∀ src r → Q (instr-load src r))
           (q-sl    : ∀ r c → Q (instr-store r (p-slot (suc (B + c)))))
           (q-alloc : ∀ j → Q (instr-alloc-heap j))
           (q-free  : ∀ j → Q (instr-free-heap j))
           (q-nz    : Q (instr-reg-op out-nz))
           (q-lit   : ∀ {b} (v : Lit b) → Q (ldConst v)) where

    get-Q : ∀ r n → Q (get r n)
    get-Q r n = go (inReg n)
      where
        go : ∀ b → Q (if b then instr-load (s-reg (gp n)) r else instr-load (s-word (p-slot (sl n))) r)
        go true  = q-ld _ _
        go false = q-ld _ _

    put-Q : ∀ n → All Q (put n)
    put-Q n = go (inReg n)
      where
        go : ∀ b → All Q (if b then instr-load (s-reg Output) (gp n) ∷ [] else store-at-slot (sl n) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-sl _ _ ∷ []

    into-Q : ∀ n s → All Q (into n s)
    into-Q n s = go (inReg n)
      where
        go : ∀ b → All Q (if b then instr-load s (gp n) ∷ [] else instr-load s Output ∷ store-at-slot (sl n) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-ld _ _ ∷ q-sl _ _ ∷ []

    base-Q : ∀ n → All Q (proj₁ (base n))
    base-Q n = go (inReg n)
      where
        pr : AbstractTrace → AbstractReg → AbstractTrace × AbstractReg
        pr t r = t , r
        go : ∀ b → All Q (proj₁ (if b then pr [] (gp n) else pr (restore-input (sl n) ∷ []) Input1))
        go true  = []
        go false = q-ld _ _ ∷ []

    base-r : ∀ n (F : AbstractReg → AbstractTrace) → (∀ r → All Q (F r)) → All Q (proj₁ (base n) ++ F (proj₂ (base n)))
    base-r n F f = ++⁺ (base-Q n) (f (proj₂ (base n)))

    mov-Q : ∀ d s → All Q (insC (vmov d s))
    mov-Q d s = go (locN s Data.Nat.≡ᵇ locN d)
      where
        inner : ∀ b → All Q (if b then (if inReg d then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
                             else into d (s-word (p-slot (sl s))))
        inner true  = go′ (inReg d)
          where
            go′ : ∀ b → All Q (if b then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
            go′ true  = q-ld _ _ ∷ []
            go′ false = q-sl _ _ ∷ []
        inner false = into-Q d _
        go : ∀ b → All Q (if b then [] else (if inReg s then (if inReg d then instr-load (s-reg (gp s)) (gp d) ∷ [] else instr-store (gp s) (p-slot (sl d)) ∷ [])
                                             else into d (s-word (p-slot (sl s)))))
        go true  = []
        go false = inner (inReg s)

    -- ★ every instruction of the forms
    synQ : ∀ {i} → SynI i → All Q (insC i)
    synQ (s-mov d s)     = mov-Q d s
    synQ (s-ld d p j)    = base-r p (λ r → into d (s-word (p-at r j))) (λ r → into-Q d _)
    synQ (s-addr d p j)  = base-r p (λ r → into d (s-addr-at r j)) (λ r → into-Q d _)
    synQ (s-alloc d j)   = q-alloc j ∷ put-Q d
    synQ (s-free p j)    = get-Q Input1 p ∷ q-free j ∷ []
    synQ (s-lit d v)     = q-lit v ∷ put-Q d
    synQ (s-tag d t)     = into-Q d _
    synQ (s-code d ℓ)    = into-Q d _
    synQ (s-nz d s)      = get-Q Output s ∷ q-nz ∷ put-Q d

  private
    ne-B : ∀ c → ¬ suc (B + c) ≡ B
    ne-B c e = Data.Nat.Properties.<-irrefl (sym e) (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n B c))

  -- ★ their code keeps the other frames and the slot `B`, whatever the state (a constant's load assumed a load)
  syn-free : (∀ {b} (v : Lit b) → Free (ldConst v)) → ∀ {i} → SynI i → All Free (insC i)
  syn-free ql = synQ (λ _ _ _ _ → tt) (λ _ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ → tt) ql

  syn-freeB : (∀ {b} (v : Lit b) → FreeB B (ldConst v)) → ∀ {i} → SynI i → All (FreeB B) (insC i)
  syn-freeB ql = synQ (λ _ _ _ _ → tt) (λ _ c _ _ → ne-B c) (λ _ _ _ → tt) (λ _ _ _ → tt) (λ _ _ → tt) ql
