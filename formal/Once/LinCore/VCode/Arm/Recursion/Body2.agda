-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2 — plan 0.159 arm 2 B (R4c): ★★ THE NODE FUNCTION'S BODY AT TWO CHILDREN
-- (`NodeCode.NC.fun`, owned). The node's value seen (`node-view`: its payload's words, its cell), each child's
-- (`kid-view`: nil's tag, or a node's cell); the entry run to child 0's test (`entryRun`: the room check, the child's
-- word loaded, the branch); a point of the body reached (`AtJ`: the run there, the join's names holding the cuts'
-- words, the child's cells freed, the caller's frames kept).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Body2 (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; wsz)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; _⨾_; vld; brt; vroom; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; muLay; lay-null; lay-cell; cellW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (BH)
open import Once.LinCore.VCode.Arm.Recursion.NodeCode fmt bw using (module NC)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.BodyBase
import Once.LinCore.VCode.Arm.Recursion.Slots
import Once.LinCore.VCode.Sim.Names
import Data.Maybe.Base
import Data.Unit
open import Once.CCC.Machine.Flat using (module FlatMachine)

module B2 {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open VRelW {FS} U wordOf using (VV; Rd; θR; hpR; alR; LiveB; place; vcons; vnil; vmuC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ld-step; ldM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; brt-step; jump-eq; step+)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0; tr-step)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (SK; cur)
  open Once.LinCore.VCode.Arm.Recursion.BodyBase.BB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (room-step)

  module _ {G : LF} where
    T : Set
    T = MV (μt (Kone ⊕f G))

    ------------------------------------------------------------------
    -- 1. ★ A node's value seen: its payload's words in its cell
    ------------------------------------------------------------------

    record NodeV (R : Rd) (i : Id) (p : MV (LF∙ G (μt (Kone ⊕f G)))) (xw : W) : Set where
      field
        wp : List W
        vp : VV R p wp
        at : At (hpR R) (place (θR R) i) 0 (ordW wp)
        lb : LiveB (alR R) (θR R i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
        ex : xw ≡ cellPtr (place (θR R) i)

    node-view : ∀ {R i p xw} → VV R (mmu {F = Kone ⊕f G} i (minr p)) (xw ∷ []) → NodeV R i p xw
    node-view (vmuC () _ _ _)
    node-view (vcons vp at lb) = record { wp = _ ; vp = vp ; at = at ; lb = lb ; ex = refl }

    -- ★ a child: nil's tag, or a node's cell
    data KidV (R : Rd) : T → W → Set where
      kv-nil  : ∀ {j} → θR R j ≡ 0 → KidV R (mmu j (minl mone)) (SV-Tag 0)
      kv-node : ∀ {j q} → VV R (mmu {F = Kone ⊕f G} j (minr q)) (cellPtr (place (θR R) j) ∷ [])
              → KidV R (mmu j (minr q)) (cellPtr (place (θR R) j))

    kid-view : ∀ {R} {v : T} {cw} → VV R v (cw ∷ []) → KidV R v cw
    kid-view (vmuC () _ _ _)
    kid-view (vnil z) = kv-nil z
    kid-view (vcons vp at lb) = kv-node (vcons vp at lb)

    ------------------------------------------------------------------
    -- 2. ★ The code: the node function at two children, owned, one answer word
    ------------------------------------------------------------------

    module Code (fG : Flat G) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) where
      open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
      module N2 = NC U ncty true x wC 1 i l g nils nodes
      module TR = N2.TR
      open Lowering U ncty using (seqI; cellOff)
      open FlatMachine {FS} using (tag-test)

      module At (j₀ j₁ : N2.J) where
        Fn : VFun ℕ
        Fn = N2.fun j₀ j₁

        blF : List (VBlock ℕ)
        blF = VFun.blocks Fn

        frF : ℕ
        frF = fr Fn

        -- (the branch's name, past every other)
        tv : ℕ
        tv = suc (proj₂ (proj₂ (proj₂ (proj₂ j₁))))

        -- block `k`'s code
        bodyAt : ℕ → VCode ℕ
        bodyAt k = Data.Maybe.Base.maybe′ VBlock.body (vroom 0 ⨾ vroom 0 ⨾ vroom 0 ⨾ VFun.entry Fn) (Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr blF k)

        -- ★ the entry: the room check, child 0's word loaded, the branch: to its nil path (nil's tag) or its call
        entryRun : ∀ (eF : Env) mE stF ci cw → eF x ≡ just (cellPtr ci) → LocState.heapMem (Mem.loc mE) (cellLoc ci (cellOff wC i)) ≡ just cw
                 → LocState.halted (Mem.loc mE) ≡ false → ∀ {z} → tag-test (just cw) ≡ just z
                 → stepsS Pv 3 (vstate frF blF (VFun.entry Fn) eF mE stF)
                   ≡ vstate frF blF (if z then bodyAt 1 else bodyAt 0) (set eF tv cw) (ldM mE (cellPtr ci) cw) stF
                 × Tr 3 (vstate frF blF (VFun.entry Fn) eF mE stF)
        entryRun eF mE stF ci cw ep hp h {z} tg =
          step+ 2 σ₀ σ₁ S₁ (step+ 1 σ₁ σ₂ S₂ (step+ 0 σ₂ _ (trans S₃ (J z)) refl))
          , tr-step (λ _ → Data.Unit.tt) (subst (Tr 2) (sym S₁) (tr-step (λ _ → Data.Unit.tt) (subst (Tr 1) (sym S₂) (tr-step (λ _ → Data.Unit.tt) tr-0))))
          where
            br = brt tv (TR.nilL 0) [] (TR.callL 0) []
            σ₀ = vstate frF blF (VFun.entry Fn) eF mE stF
            σ₁ = vstate frF blF (vld tv x (cellOff wC i) ⨾ br) eF mE stF
            σ₂ = vstate frF blF br (set eF tv cw) (ldM mE (cellPtr ci) cw) stF
            S₁ : stepS Pv σ₀ ≡ σ₁
            S₁ = room-step frF blF (vld tv x (cellOff wC i) ⨾ br) stF _ eF mE h
            S₂ : stepS Pv σ₁ ≡ σ₂
            S₂ = ld-step frF blF br stF tv x (cellOff wC i) ci eF mE ep hp h
            S₃ = brt-step frF blF stF tv (TR.nilL 0) [] (TR.callL 0) [] (set eF tv cw) (ldM mE (cellPtr ci) cw)
                   (Once.LinCore.VCode.Sim.Names.N.set-hit fmt ans bw {FS} ldConst eF tv cw) tg h
            J : ∀ z′ → (if z′ then Machine.jumpS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ₂ (TR.nilL 0) [] else Machine.jumpS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ₂ (TR.callL 0) [])
                       ≡ vstate frF blF (if z′ then bodyAt 1 else bodyAt 0) (set eF tv cw) (ldM mE (cellPtr ci) cw) stF
            J true  = jump-eq σ₂ 1 [] refl refl
            J false = jump-eq σ₂ 0 [] refl refl

      ------------------------------------------------------------------
      -- 3. ★ A field of the node: its word at its offset
      ------------------------------------------------------------------

      module SV′ = Once.LinCore.VCode.Arm.Recursion.Slots.View fmt ans bw {FS} U wordOf fG
      module SO = Once.LinCore.VCode.Arm.Recursion.Slots.SlotsOf fmt ans bw {G}
      open Once.LinCore.VCode.Arm.Recursion.Slots.CellAt fmt ans bw {FS} U ncty wordOf using (at-ord)

      -- (the node's words fill its cell)
      wp-wC : ∀ {R i p xw} (N : NodeV R i p xw) → 1 ≤ length (NodeV.wp N) → length (NodeV.wp N) ≡ wC
      wp-wC N le = trans (sym (Data.Nat.Properties.m≤n⇒m⊔n≡n le)) (cong (1 ⊔_) (VRelW.vv-len {FS} U wordOf (NodeV.vp N)))

      field-at : ∀ {R i p xw} (N : NodeV R i p xw) {j s} → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (SO.slots fG p) j ≡ just s
               → Σ W λ w → (hpR R (cellLoc (place (θR R) i) (cellOff wC j)) ≡ just w) × SV′.SW R s w
      field-at {R} {i} N {j} q =
        let (w , nw , sw) = SV′.sws-nth (SV′.vv-slots fG (NodeV.vp N)) q
            lt = Once.LinCore.VCode.Arm.Recursion.Slots.nth-len fmt ans bw (NodeV.wp N) nw
        in w , subst (λ c → hpR R (cellLoc (place (θR R) i) (cellOff c j)) ≡ just w) (wp-wC N (Data.Nat.Properties.≤-trans (Data.Nat.Base.s≤s Data.Nat.Base.z≤n) lt))
                     (at-ord (NodeV.wp N) (NodeV.at N) nw) , sw
