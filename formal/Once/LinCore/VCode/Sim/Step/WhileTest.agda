-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.WhileTest — plan 0.159, ana Part B, B3: ★ A WHILE'S TEST'S CASE (`Lower.whileK`,
-- one `brt`): the machine branches on the round's sum to the taken arm's block, its parameters the arm's names
-- (`ArmJump.cfg-move`: distinct, sized). The arms' blocks: at the entry's test the lowering's own
-- (`PointLowering.testCaseAt`), at the rotated test the round's (`WhileM.wm-t₂`), at the round's one case
-- (the point's place, `PosM`: a suffix of the body; `suf-case`). The arm's point is in the arm's mode
-- (`wm-arm`), one control step on.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.Nat.Properties using (n≤1+n; m≤n⇒m⊓n≡m; m≤m⊔n; m≤n⊔m)
open import Data.List.Base using (List; []; _∷_; length; drop; take)
open import Data.List.Properties using (++-identityʳ; length-take; length-drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.Step.WhileTest
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy; _⊕t_)
open import Once.LinCore.Core.Values fmt bw using (wsz; MV; minl; minr)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; case; loop; _⨾_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; _∷ⁱ_)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; isLoop)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; Cfg)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep; HFree)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vblock; brt; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; Nms; _∥ₙ_; St; module St; module Lowering; hd)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (bAt)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; vctrls)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Sim.Step.ArmJump
import Once.LinCore.VCode.Trace.Residue

-- ★ a sum's payload names, sized by its top's
payload-len : ∀ (X Y : LTy) {ab : Nm} → length ab ≡ wsz (X ⊕t Y)
            → length (take (wsz X) (drop 1 ab)) ≡ wsz X × length (take (wsz Y) (drop 1 ab)) ≡ wsz Y
payload-len X Y {ab} l =
  let ld = trans (length-drop 1 ab) (cong (λ z → z Data.Nat.∸ 1) l)
  in trans (length-take (wsz X) (drop 1 ab)) (trans (cong (wsz X Data.Nat.⊓_) ld) (m≤n⇒m⊓n≡m (m≤m⊔n (wsz X) (wsz Y))))
   , trans (length-take (wsz Y) (drop 1 ab)) (trans (cong (wsz Y Data.Nat.⊓_) ld) (m≤n⇒m⊓n≡m (m≤n⊔m (wsz X) (wsz Y))))

module WT {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; TestCaseAt; module TestCaseAt; testCaseAt; isT₁; exitK; exitK-g; bodyEv)
  open Md U ncty using (Mode; mK; mT₁; mT₂; mArm)
  open Lowering U ncty using (flatN; withTop; payload; topO; armNames)
  open VRelW {FS} U wordOf using (vinl; vinr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState; stepS; stepsS; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; below-up)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (CfgN; BelowA; BelowN; belowA-up)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P
    using (logOf; bAt-blockAt; brt-at; tag-of; payload-of; below-payload)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L P using (Land; module Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-1; res-code)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P
    using (jump-at; cfgN-gets; cfgN-sized; vctrl-at)
  open Once.LinCore.VCode.Sim.Step.ArmJump.AJ fmt ans bw {FS} ds f ldConst fr wordOf P using (cfg-move; ArmOK; armNames-ok)

  -- ★ the arms' blocks at the round's one case, from the arms at a case-suffix of the body
  armAt-eq : ∀ {F E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
               {Lw : VLow F (loop {cnt = cnt} b ⨾ k′)} {l₁ l₂}
               {Ea X Y Sa} {c₁ : Codeᴵ (Ea ∣ X ∷ Sa) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {c₂ : Codeᴵ (Ea ∣ Y ∷ Sa) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
               {Eb X′ Y′ Sb} {d₁ : Codeᴵ (Eb ∣ X′ ∷ Sb) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {d₂ : Codeᴵ (Eb ∣ Y′ ∷ Sb) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
           → CaseEq c₁ c₂ d₁ d₂ → ArmAt Lw l₁ l₂ c₁ c₂ → ArmAt Lw l₁ l₂ d₁ d₂
  armAt-eq case-eq a = a

  armBlocks : ∀ {F E Es A B S T} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) T}
                {Lw : VLow F (loop {cnt = cnt} b ⨾ k′)} {l₁ l₂}
                {Ea X Y Sa} {c₁ : Codeᴵ (Ea ∣ X ∷ Sa) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {c₂ : Codeᴵ (Ea ∣ Y ∷ Sa) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
            → Suffix b (case c₁ c₂) → ArmAt Lw l₁ l₂ c₁ c₂ → ArmBlocks Lw l₁ l₂
  armBlocks s a s′ = armAt-eq (suf-case s s′) a

  kr-eq : ∀ {rd ρ U′} {m m′ : Mode U′} {r st} → m′ ≡ m → KR rd ρ m r st → KR rd ρ m′ r st
  kr-eq refl k = k

  -- ★ a test point's arms: its branch's blocks, the arms there, the round's blocks
  record TestArms {F Es X Y S E Es′ A B S′ T} {c₁ : Codeᴵ (Es ∣ X ∷ S) (E ∷ Es′ ∣ (B ⊕t A) ∷ S′)}
                  {c₂ : Codeᴵ (Es ∣ Y ∷ S) (E ∷ Es′ ∣ (B ⊕t A) ∷ S′)} {cnt}
                  {b : Codeᴵ (E ∷ Es′ ∣ A ∷ S′) (E ∷ Es′ ∣ (B ⊕t A) ∷ S′)} {k′ : Codeᴵ (E ∷ Es′ ∣ B ∷ S′) T}
                  (L : VLow F (case c₁ c₂)) (Lw : VLow F (loop {cnt = cnt} b ⨾ k′)) : Set where
    field
      l₁ l₂  : ℕ
      at     : codeOf F L ≡ brt (hd (topO (VLow.nm L))) l₁ (flatN (withTop {B = X} (VLow.nm L) (payload X (topO (VLow.nm L)))))
                                                                   l₂ (flatN (withTop {B = Y} (VLow.nm L) (payload Y (topO (VLow.nm L)))))
      arms   : ArmAt Lw l₁ l₂ c₁ c₂
      blocks : ArmBlocks Lw l₁ l₂

  -- the payload's names as an arm's: sized, below any counter past the point's
  payNames : ∀ {Es X Y S} (v : All (λ _ → Nm) Es) (ab : Nm) (o : All (λ _ → Nm) S) (Z : LTy) → length (take (wsz Z) (drop 1 ab)) ≡ wsz Z
           → SizedN {Es ∣ (X ⊕t Y) ∷ S} (v ∥ₙ (ab ∷ o)) → ∀ {c c′} → BelowN c {Es ∣ (X ⊕t Y) ∷ S} (v ∥ₙ (ab ∷ o)) → c ≤ c′
           → SizedN {Es ∣ Z ∷ S} (v ∥ₙ (payload Z ab ∷ o)) × BelowN c′ {Es ∣ Z ∷ S} (v ∥ₙ (payload Z ab ∷ o))
  payNames v ab o Z lz (sv , (_ , so)) (bv , (bab , bo)) le =
    (sv , (lz , so)) , (belowA-up v bv le , (below-up (payload Z ab) (below-payload Z ab bab) le , belowA-up o bo le))

  testArms : ∀ {F Es X Y S E Es′ A B S′ T} {c₁ : Codeᴵ (Es ∣ X ∷ S) (E ∷ Es′ ∣ (B ⊕t A) ∷ S′)}
               {c₂ : Codeᴵ (Es ∣ Y ∷ S) (E ∷ Es′ ∣ (B ⊕t A) ∷ S′)} {cnt}
               {b : Codeᴵ (E ∷ Es′ ∣ A ∷ S′) (E ∷ Es′ ∣ (B ⊕t A) ∷ S′)} {k′ : Codeᴵ (E ∷ Es′ ∣ B ∷ S′) T}
               (L : VLow F (case c₁ c₂)) (Lw : VLow F (loop {cnt = cnt} b ⨾ k′))
           → WhileM Lw (VLow.m L) → SizedN (VLow.nm L) → BelowN (St.fresh (VLow.σ L)) (VLow.nm L) → TestArms L Lw
  testArms {F} {X = X} {Y} {c₁ = c₁} {c₂} L@(vlow (v ∥ₙ (ab ∷ o)) ev _ ok σL fi) Lw wm-t₁ sz@(_ , (lab , _)) bl =
    let TC = testCaseAt F L isT₁
        (pX , pY) = payload-len X Y {ab} lab
        (sX , bX) = payNames {X = X} {Y = Y} v ab o X pX sz bl (TestCaseAt.fr₁ TC)
        (sY , bY) = payNames {X = X} {Y = Y} v ab o Y pY sz bl (TestCaseAt.fr₂ TC)
        o₁ = subst ArmOK (sym (TestCaseAt.ns₁ TC)) (armNames-ok c₁ (v ∥ₙ (payload X ab ∷ o)) (TestCaseAt.t₁ TC) sX bX)
        o₂ = subst ArmOK (sym (TestCaseAt.ns₂ TC)) (armNames-ok c₂ (v ∥ₙ (payload Y ab ∷ o)) (TestCaseAt.t₂ TC) sY bY)
        AA = record { L₁ = TestCaseAt.L₁ TC ; L₂ = TestCaseAt.L₂ TC ; blk₁ = TestCaseAt.blk₁ TC ; blk₂ = TestCaseAt.blk₂ TC
                    ; md₁ = TestCaseAt.md₁ TC ; md₂ = TestCaseAt.md₂ TC
                    ; sz₁ = proj₁ o₁ ; sz₂ = proj₁ o₂ ; uq₁ = proj₁ (proj₂ o₁) ; uq₂ = proj₁ (proj₂ o₂)
                    ; bl₁ = proj₂ (proj₂ o₁) ; bl₂ = proj₂ (proj₂ o₂) }
    in record { l₁ = TestCaseAt.l₁ TC ; l₂ = TestCaseAt.l₂ TC ; at = TestCaseAt.at TC ; arms = AA ; blocks = armBlocks (proj₂ ok) AA }
  testArms (vlow (_ ∥ₙ (_ ∷ _)) _ _ (() , _) _ _) Lw (wm-arm _) sz bl
  testArms L@(vlow (_ ∥ₙ (_ ∷ _)) _ _ ok _ _) Lw (wm-t₂ {l₁} {l₂} AB) sz bl =
    record { l₁ = l₁ ; l₂ = l₂ ; at = refl ; arms = AB (proj₂ ok) ; blocks = AB }

  -- ★ a step of one control instruction to a point (a jump: the frame kept)
  Paid1 : ∀ {Es X Y S U′ sh′} {c₁ : Codeᴵ (Es ∣ X ∷ S) U′} {c₂ : Codeᴵ (Es ∣ Y ∷ S) U′} {r : Ret U′ T₀} {m : Cfg (Es ∣ (X ⊕t Y) ∷ S)}
            {c′ : Codeᴵ sh′ U′} {m′ : Cfg sh′} {n} → StepI (case c₁ c₂) r m n [] c′ r m′ n → VState → ℕ → Set
  Paid1 st σ k₀ = Σ (Land st σ k₀) λ La → suc (isLoop st + Land.k′ La) ≤ vctrls {FS} ldConst fr P (Land.N La) σ + k₀

  land1 : ∀ {Es X Y S U′ sh′} {c₁ : Codeᴵ (Es ∣ X ∷ S) U′} {c₂ : Codeᴵ (Es ∣ Y ∷ S) U′} {r : Ret U′ T₀} {m : Cfg (Es ∣ (X ⊕t Y) ∷ S)}
            {c′ : Codeᴵ sh′ U′} {m′ : Cfg sh′} {n σ h k₀ cd e′}
            (st : StepI (case c₁ c₂) r m n [] c′ r m′ n) → InvI m r n h → (bb : BaseR (case c₁ c₂) r m n σ k₀)
        → stepS P σ ≡ record σ { code = cd ; env = e′ }
        → (W : VRelated c′ r m′ n (record σ { code = cd ; env = e′ })) → VRelated.v-θ W ≡ VRelated.v-θ (BaseR.rel bb)
        → HFree c′ → vctrl {FS} ldConst fr σ ≡ 1 → Tr 1 σ
        → Paid1 st σ k₀
  land1 {σ = σ} {k₀ = k₀} st inv (base _ _ inj hfr fok) Eq W θe hf′ VC tr =
    case moved Eq W of λ where
      (W′ , θW) → land 1 k₀ done refl
         (base W′ hf′ (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (trans θW θe)) (inj-keep st (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′))
               hfr (frame-keep (keep-by {σ = σ} Eq (fk refl refl refl refl refl (λ _ _ → refl))) fok))
         refl (trans (cong logOf Eq) (sym (++-identityʳ _)))
         (subst (λ z → 0 + k₀ ≤ (z + 0) + k₀) (sym VC) (n≤1+n k₀))
         tr
       , subst (λ z → suc (0 + k₀) ≤ (z + 0) + k₀) (sym VC) Data.Nat.Properties.≤-refl

  -- ★ the test's case: `inl`, to the first arm's block
  land-test₁ : ∀ {Es X Y S U′} {c₁ : Codeᴵ (Es ∣ X ∷ S) U′} {c₂ : Codeᴵ (Es ∣ Y ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {a : MV X} {os : Stk S} {n σ h k₀}
             → InvI (es ∥ minl {B = Y} a ∷ˢ os) r n h → (bb : BaseR (case c₁ c₂) r (es ∥ minl {B = Y} a ∷ˢ os) n σ k₀)
             → InT (VRelated.v-pt (BaseR.rel bb))
             → Paid1 (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-test₁ {X = X} {Y} {c₁ = c₁} {c₂} {r} {es} {a} {os} {n} {σ} inv
    bb@(base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow nm@(v ∥ₙ (ab ∷ o)) ev _ ok σL fi)
                    ; v-here = (hc , hb , hf , cf@(pe , (_ , gab , vinl va _) , po) , bl) ; v-kr = kr-while _ Lw wl sz wm kr′ ; v-run = ru }
         (hf₁ , _) _ _ _) _ =
    let TA = testArms L Lw wm (cfgN-sized nm (es ∥ minl {B = Y} a ∷ˢ os) cf) bl
        AA = TestArms.arms TA
        tg = tag-of (VState.env σ) ab gab
        src = v ∥ₙ (payload X ab ∷ o)
        c′ = (pe , payload-of ab (proj₂ tg) va , po)
        CG = cfgN-gets src (es ∥ a ∷ˢ os) c′
        eb = trans (cong (λ z → blockAt z (TestArms.l₁ TA)) hb) (trans (sym (bAt-blockAt (St.blks F) (TestArms.l₁ TA))) (ArmAt.blk₁ AA))
        hc′ = trans hc (TestArms.at TA)
        Eq = trans (brt-at σ hc′ (proj₁ tg) refl ru) (jump-at σ (TestArms.l₁ TA) (flatN src) eb (proj₂ CG))
        W = record { v-θ = θ ; v-pt = vp-low ρ (ArmAt.L₁ AA)
                   ; v-here = refl , hb , hf
                            , cfg-move src (VLow.nm (ArmAt.L₁ AA)) (es ∥ a ∷ˢ os) (cfgN-sized src (es ∥ a ∷ˢ os) c′) (ArmAt.sz₁ AA) (ArmAt.uq₁ AA) (proj₂ CG) c′
                            , ArmAt.bl₁ AA
                   ; v-kr = kr-eq (ArmAt.md₁ AA) (kr-while ρ Lw wl sz (wm-arm (TestArms.blocks TA)) kr′) ; v-run = ru }
    in land1 (StepI.i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n}) inv bb Eq W refl hf₁
             (vctrl-at σ hc′ ru) (tr-1 (λ _ → res-code σ hc′ tt))
  land-test₁ inv (base record { v-pt = vp-low ρ (vlow _ _ (mK _ _) _ _ _) } _ _ _ _) ()
  land-test₁ inv (base record { v-pt = vp-disp _ _ _ _ } _ _ _ _) ()

  -- ★ …`inr`, to the second arm's block
  land-test₂ : ∀ {Es X Y S U′} {c₁ : Codeᴵ (Es ∣ X ∷ S) U′} {c₂ : Codeᴵ (Es ∣ Y ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {b′ : MV Y} {os : Stk S} {n σ h k₀}
             → InvI (es ∥ minr {A = X} b′ ∷ˢ os) r n h → (bb : BaseR (case c₁ c₂) r (es ∥ minr {A = X} b′ ∷ˢ os) n σ k₀)
             → InT (VRelated.v-pt (BaseR.rel bb))
             → Paid1 (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}) σ k₀
  land-test₂ {X = X} {Y} {c₁ = c₁} {c₂} {r} {es} {b′} {os} {n} {σ} inv
    bb@(base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow nm@(v ∥ₙ (ab ∷ o)) ev _ ok σL fi)
                    ; v-here = (hc , hb , hf , cf@(pe , (_ , gab , vinr vb _) , po) , bl) ; v-kr = kr-while _ Lw wl sz wm kr′ ; v-run = ru }
         (_ , hf₂) _ _ _) _ =
    let TA = testArms L Lw wm (cfgN-sized nm (es ∥ minr {A = X} b′ ∷ˢ os) cf) bl
        AA = TestArms.arms TA
        tg = tag-of (VState.env σ) ab gab
        src = v ∥ₙ (payload Y ab ∷ o)
        c′ = (pe , payload-of ab (proj₂ tg) vb , po)
        CG = cfgN-gets src (es ∥ b′ ∷ˢ os) c′
        eb = trans (cong (λ z → blockAt z (TestArms.l₂ TA)) hb) (trans (sym (bAt-blockAt (St.blks F) (TestArms.l₂ TA))) (ArmAt.blk₂ AA))
        hc′ = trans hc (TestArms.at TA)
        Eq = trans (brt-at σ hc′ (proj₁ tg) refl ru) (jump-at σ (TestArms.l₂ TA) (flatN src) eb (proj₂ CG))
        W = record { v-θ = θ ; v-pt = vp-low ρ (ArmAt.L₂ AA)
                   ; v-here = refl , hb , hf
                            , cfg-move src (VLow.nm (ArmAt.L₂ AA)) (es ∥ b′ ∷ˢ os) (cfgN-sized src (es ∥ b′ ∷ˢ os) c′) (ArmAt.sz₂ AA) (ArmAt.uq₂ AA) (proj₂ CG) c′
                            , ArmAt.bl₂ AA
                   ; v-kr = kr-eq (ArmAt.md₂ AA) (kr-while ρ Lw wl sz (wm-arm (TestArms.blocks TA)) kr′) ; v-run = ru }
    in land1 (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}) inv bb Eq W refl hf₂
             (vctrl-at σ hc′ ru) (tr-1 (λ _ → res-code σ hc′ tt))
  land-test₂ inv (base record { v-pt = vp-low ρ (vlow _ _ (mK _ _) _ _ _) } _ _ _ _) ()
  land-test₂ inv (base record { v-pt = vp-disp _ _ _ _ } _ _ _ _) ()
