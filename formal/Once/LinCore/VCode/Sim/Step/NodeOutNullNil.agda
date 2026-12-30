-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.NodeOutNullNil (was `VStepOutMN`, T4b) — plan 0.159 R2b (D621, D725, D733): ★ A NODE
-- TAKEN APART (`lOutμ`) AT A NULL-NIL LAYOUT (`muLay F ≡ lay-null`: a
-- `Kone ⊕f G` node, `VCode.Compile.Lower.muOut lay-null … true`, a join). The node's
-- word branches (`brt`):
--   * the null node (the tag 0, no cell): the layer's names each the tag 0,
--     then the join: `minl mone`; nothing freed;
--   * a cons node (a cell pointer): the cons tag, the cell's words in the
--     cell's order (`cellOrd`), the cell freed (`vfree`, as `VCode.Sim.Step.NodeOut`),
--     then the join: `minr` of the payload.
-- The join's names fresh past the point's counter (`VCode.Sim.Step.LayerOutNullNil`'s layout,
-- the result on the operand stack's top as the prim's). The placement kept
-- (the image frees the node's id: `VCode.Sim.PrimRunView.out-inv`, mute; `land-move`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Relation.Nullary.Negation.Core using (¬_)
import Data.Empty
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Sim.Step.NodeOutNullNil
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; LF∙; Kone; _⊕f_; lOutμ)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; wsz; minl; minr; mone; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same; Run; gives)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW; lastW; initW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; brt; jmp; vtag; vfree; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; bAt; grows-same; freshN-≤)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; out-inv)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (Mute)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Sim.Step.SumTag
import Once.CCC.Codegen.ChainFreeOk
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Straight
open import Data.Unit.Base using (tt)

module SMN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; joinAt; outZ; outNZ; bjJ; plainAt; plainCode; plainFin; plainOk)
  open Md U ncty using (Mode; lowM; lowM-g; okM)
  open Lowering U ncty using (seqI; muOut)
  open G U ncty using (KGN)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vone; vinl; vinr; vv-len; place; vmuC; vnil; vcons; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; mem; module Mem; withI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (Below; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up; set-miss; set-hit; sets-miss; gets-∷; gets-∷⁺; gets-sets-ord; cellOrd-ord; len-init)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tagsN-run; steps-+; tag-step; tagM; ldN-run; free-step; free-run)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; module L)
  open Once.LinCore.VCode.Sim.Step.SumTag.ST fmt ans bw {FS} ds f ldConst fr wordOf P using (land-move)
  open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll; freeAll-miss; freeAll-mark-miss)
  open L P using (Land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+; tr-1; tr-step; res-code)
  open Once.LinCore.VCode.Trace.Straight.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-ldN; tr-tags)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  -- the prim's continuation: what follows, the result on the stack's top
  pK : ∀ {Es B S T} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (c : Codeᴵ (Es ∣ B ∷ S) T) → CIn c → Mode T
     → Nm → St → VCode ℕ × St
  pK en ns₀ c ec kk r σ′ = lowM (en ∥ₙ (r ∷ ns₀)) c ec kk σ′

  pK-g : ∀ {Es B S T} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (c : Codeᴵ (Es ∣ B ∷ S) T) (ec : CIn c) (kk : Mode T)
       → KGN (pK en ns₀ c ec kk)
  pK-g en ns₀ c ec kk r σ′ = lowM-g (en ∥ₙ (r ∷ ns₀)) c ec kk σ′

  private
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (Data.Nat.Properties.m≤n+m c w)

    blk-at : ∀ (σ : VState) {F} → VState.blocks σ ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt (VState.blocks σ) l ≡ just b
    blk-at σ {F} hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

    seqI-++ : ∀ xs ys c → seqI (xs ++ ys) c ≡ seqI xs (seqI ys c)
    seqI-++ []       ys c = refl
    seqI-++ (x ∷ xs) ys c = cong (seqI (x ∷ [])) (seqI-++ xs ys c)

    last-all : ∀ {X : Set} {Q : X → Set} x xs → All Q (x ∷ xs) → Q (lastW x xs)
    last-all x []       (q ∷ _)  = q
    last-all x (y ∷ ys) (_ ∷ qs) = last-all y ys qs

    init-all : ∀ {X : Set} {Q : X → Set} x xs → All Q (x ∷ xs) → All Q (initW x xs)
    init-all x []       _        = []
    init-all x (y ∷ ys) (q ∷ qs) = q ∷ init-all y ys qs

    all-ord : ∀ {X : Set} {Q : X → Set} xs → All Q xs → All Q (ordW xs)
    all-ord []       []  = []
    all-ord (x ∷ xs) qs  = last-all x xs qs ∷ init-all x xs qs

    len-ord : ∀ {X : Set} (xs : List X) → length (ordW xs) ≡ length xs
    len-ord []       = refl
    len-ord (x ∷ xs) = cong suc (len-init x xs)

    ne-ge : ∀ {q c} ds → q < c → All (c ≤_) ds → All (λ d → ¬ q ≡ d) ds
    ne-ge ds lt ge = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt g)) ge

    twice : ∀ {a} → 1 ≤ a → 1 + a ≤ 1 → Data.Empty.⊥
    twice (s≤s z≤n) (s≤s ())

  -- the join of a null-nil node's read, at the prim's continuation
  joinOf : ∀ {G Es S T} {F} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S)
             (c : Codeᴵ (Es ∣ LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ S) T) (ec : CIn c) (kk : Mode T) (ok : okM kk c ≡ true) (σL : St) (p : ℕ)
         → Fin σL (proj₂ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true p (pK en ns₀ c ec kk) σL)) F
         → JoinAt F p (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) (outZ F (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
                  (outNZ F (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true p) (pK en ns₀ c ec kk) σL
  joinOf {G} {F = F} en ns₀ c ec kk ok σL p fi =
    joinAt F p w (outZ F w) (outNZ F w true p) (pK en ns₀ c ec kk) σL
           (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ w σ₁))
           (pK-g en ns₀ c ec kk) fi
    where w = wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))

  ----------------------------------------------------------------------
  -- 1. ★ the null node: the tags, then the join
  ----------------------------------------------------------------------

  outμ-nil : ∀ {G Es S U′} {c : Codeᴵ (Es ∣ LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
               (np : Nm) (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
           → Fin σL (proj₂ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true (hd np) (pK en ns₀ c ec kk) σL)) F
           → VState.code σ ≡ proj₁ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true (hd np) (pK en ns₀ c ec kk) σL)
           → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
           → EnvN (rdOf θ σ) (VState.env σ) en es → StkN (rdOf θ σ) (VState.env σ) ns₀ os
           → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
           → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
           → VState.env σ (hd np) ≡ just (SV-Tag 0)
           → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
               × Σ (VRelated c r (es ∥ minl mone ∷ˢ os) n σ′) (λ V → VRelated.v-θ V ≡ θ)
               × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  outμ-nil {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ np en ns₀ ec kk ok σL fi hc hb hf pe po be bo kr ru gn =
    N , σ₃ , EQ , (W₃ , refl) , LG
      , fk (cong AllocState.frame-slots AL) (cong savedOf AL) refl refl (cong AllocState.next-heap-ref AL) (λ x _ → cong (λ a → AllocState.freed a x) AL)
      , TRC
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      p  = hd np
      cL = St.fresh σL
      JA = joinOf en ns₀ c ec kk ok σL p fi
      J  = bjJ F σL
      σz = JoinAt.σz JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV w cL)
      cz = proj₂ (freshV w cL)
      rz = proj₁ (freshV w cz)
      e  = VState.env σ
      m  = VState.vmem σ
      zws : List W
      zws = Data.List.map (λ _ → SV-Tag 0) rz
      lenz : length zws ≡ w
      lenz = trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) rz) (freshV-len w cz)
      zc = proj₁ (outZ F w J σz)
      at0 : VState.code σ ≡ brt p (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) zc e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru) (jump-at σ (JoinAt.l₀ JA) [] (blk-at σ {F} hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)) refl)
      TR = tagsN-run (VState.frame σ) (VState.blocks σ) (jmp J rz) (VState.stack σ) rz 0 e m ru
      m₂ = proj₁ TR
      e₂ = sets e rz zws
      HE = proj₁ (proj₂ (proj₂ TR))
      h₂ = proj₁ (proj₂ (proj₂ (proj₂ TR)))
      AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TR))))
      LG = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ TR))))
      σ₂ = vstate (VState.frame σ) (VState.blocks σ) (jmp J rz) e₂ m₂ (VState.stack σ)
      L′ : VLow F c
      L′ = vlow (en ∥ₙ (js ∷ ns₀)) ec kk ok σJ (JoinAt.finJ JA)
      e₃ = sets e₂ js zws
      σ₃ = vstate (VState.frame σ) (VState.blocks σ) (codeOf F L′) e₃ m₂ (VState.stack σ)
      E₃ : stepS P σ₂ ≡ σ₃
      E₃ = trans (jmp-at σ₂ refl h₂)
                 (jump-at σ₂ J rz (blk-at σ₂ {F} hb J (JoinAt.blkJ JA)) (gets-sets-fresh e w cz zws lenz))
      N = suc (length rz + 1)
      EQ : stepsS P N σ ≡ σ₃
      EQ = trans (cong (stepsS P (length rz + 1)) E₁)
             (trans (steps-+ (length rz) 1 σ₁)
                    (trans (cong (stepsS P 1) (proj₁ (proj₂ TR))) E₃))
      -- ★ (D744) the branch, the tags, the join's jump
      TRC : Tr N σ
      TRC = tr-step (λ _ → res-code σ at0 tt)
              (subst (Tr (length rz + 1)) (sym E₁)
                 (tr-+ {length rz} {1} {σ₁} (tr-tags (VState.frame σ) (VState.blocks σ) (jmp J rz) (VState.stack σ) rz nullTag e m)
                       (subst (Tr 1) (sym (proj₁ (proj₂ TR))) (tr-1 (λ _ → tt)))))
      cz≥ : cL ≤ cz
      cz≥ = up-fresh w cL
      cJ : cL ≤ St.fresh σJ
      cJ = Data.Nat.Properties.≤-trans cz≥ (JoinAt.frJ JA)
      gej = freshV-ge w cL
      gez : All (cL ≤_) rz
      gez = Data.List.Relation.Unary.All.map (Data.Nat.Properties.≤-trans cz≥) (freshV-ge w cz)
      rd = rdOf θ σ
      vvz : VV rd (minl {B = LF∙ G (μt (Kone ⊕f G))} mone) zws
      vvz = vinl vone (trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) (proj₁ (freshV w′ (suc cz)))) (freshV-len w′ (suc cz)))
      cfgR : CfgN rd e₃ (en ∥ₙ (js ∷ ns₀)) (es ∥ minl mone ∷ˢ os)
      cfgR = envN-sets cL js zws en es be gej (envN-sets cL rz zws en es be gez pe)
           , ( (zws , gets-sets-fresh e₂ w cL zws lenz , vvz)
             , stkN-sets cL js zws ns₀ os bo gej (stkN-sets cL rz zws ns₀ os bo gez po) )
      hq : (LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) ≡ (LocState.heapMem (Mem.loc m) , Mem.alloc m)
      hq = cong₂ _,_ HE AL
      W₃ : VRelated c r (es ∥ minl mone ∷ˢ os) n σ₃
      W₃ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                 , subst (λ q → CfgN (θ , q) e₃ (en ∥ₙ (js ∷ ns₀)) (es ∥ minl mone ∷ˢ os)) (sym hq) cfgR
                 , ( belowA-up en be cJ
                   , (below-up js (freshV-below w cL) (JoinAt.frJ JA) , belowA-up ns₀ bo cJ) )
        ; v-kr   = subst (λ q → KR (θ , q) (F , ρ) kk r (VState.stack σ)) (sym hq) kr
        ; v-run  = h₂ }

  ----------------------------------------------------------------------
  -- 2. ★ a cons node: the cons tag, the cell's words in its order, the cell freed, then the join
  ----------------------------------------------------------------------

  outμ-cons : ∀ {G Es S U′} {c : Codeᴵ (Es ∣ LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ S) U′} {r : Ret U′ T₀}
                {es : Slots Es} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
                (np : Nm) (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
                {i} {pl : MV (LF∙ G (μt (Kone ⊕f G)))} {wp} {h}
            → Fin σL (proj₂ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true (hd np) (pK en ns₀ c ec kk) σL)) F
            → VState.code σ ≡ proj₁ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true (hd np) (pK en ns₀ c ec kk) σL)
            → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
            → EnvN (rdOf θ σ) (VState.env σ) en es → StkN (rdOf θ σ) (VState.env σ) ns₀ os
            → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
            → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
            → InvH (es ∥ (mmu i (minr pl) ∷ˢ os)) r n h → Inj θ h
            → VState.env σ (hd np) ≡ just (cellPtr (place θ i)) → hd np < St.fresh σL
            → VV (rdOf θ σ) pl wp → At (heapOf σ) (place θ i) 0 (ordW wp)
            → LiveB (Mem.alloc (VState.vmem σ)) (θ i) (cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))))
            → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                × Σ (VRelated c r (es ∥ minr pl ∷ˢ os) n σ′) (λ V → VRelated.v-θ V ≡ θ)
                × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  outμ-cons {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ np en ns₀ ec kk ok σL {i} {pl} {wp} {h}
            fi hc hb hf pe po be bo kr ru inv inj gn pb vvp atc lb =
    N , σ₅ , EQ , (W₅ , refl) , LOG
      , fk (cong AllocState.frame-slots AL) (cong savedOf AL) refl refl (cong AllocState.next-heap-ref AL) KFREE
      , TRC
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      K  = cellW lay-null w
      p  = hd np
      cL = St.fresh σL
      JA = joinOf en ns₀ c ec kk ok σL p fi
      J  = bjJ F σL
      σn = JoinAt.σn JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV w cL)
      cz = proj₂ (freshV w cL)
      cn = St.fresh σn
      rn′ = proj₁ (freshV w′ (suc cn))
      rn = cn ∷ rn′
      e  = VState.env σ
      m  = VState.vmem σ
      H  = LocState.heapMem (Mem.loc m)
      al = Mem.alloc m
      x  = place θ i
      ptr = cellPtr x
      cz≥ : cL ≤ cz
      cz≥ = up-fresh w cL
      cn≥ : cL ≤ cn
      cn≥ = Data.Nat.Properties.≤-trans cz≥ (JoinAt.frN JA)
      -- 1: the branch, to the cons side
      at0 : VState.code σ ≡ brt p (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      lds = ldN p 0 (cellOrd rn′)
      kF  = vfree p K ⨾ jmp J rn
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) (vtag cn consTag ⨾ seqI lds kF) e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru)
             (trans (jump-at σ (JoinAt.l₁ JA) [] (blk-at σ {F} hb (JoinAt.l₁ JA) (JoinAt.blk₁ JA)) refl)
                    (cong (λ cd → vstate (VState.frame σ) (VState.blocks σ) (vtag cn consTag ⨾ cd) e m (VState.stack σ))
                          (seqI-++ lds (vfree p K ∷ []) (jmp J rn))))
      -- 2: the tag
      e₁ = set e cn (SV-Tag consTag)
      m₁ = tagM m consTag
      σ₂ = vstate (VState.frame σ) (VState.blocks σ) (seqI lds kF) e₁ m₁ (VState.stack σ)
      E₂ : stepS P σ₁ ≡ σ₂
      E₂ = tag-step (VState.frame σ) (VState.blocks σ) (seqI lds kF) (VState.stack σ) cn consTag e m ru
      -- 3: the cell's words, in its order
      geo : All (suc cn ≤_) (cellOrd rn′)
      geo = subst (All (suc cn ≤_)) (sym (cellOrd-ord rn′)) (all-ord rn′ (freshV-ge w′ (suc cn)))
      lenL : length (cellOrd rn′) ≡ length (ordW wp)
      lenL = trans (cong length (cellOrd-ord rn′))
                   (trans (len-ord rn′) (trans (freshV-len w′ (suc cn)) (trans (sym (vv-len vvp)) (sym (len-ord wp)))))
      pcn : p < suc cn
      pcn = Data.Nat.Properties.<-≤-trans pb (Data.Nat.Properties.≤-trans cn≥ (Data.Nat.Properties.n≤1+n cn))
      ndo : All (λ d → ¬ p ≡ d) (cellOrd rn′)
      ndo = ne-ge (cellOrd rn′) pcn geo
      ep₁ : e₁ p ≡ just ptr
      ep₁ = trans (set-miss e cn (SV-Tag consTag) p (Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans pb cn≥))) gn
      LR = ldN-run (VState.frame σ) (VState.blocks σ) kF (VState.stack σ) p x 0 (cellOrd rn′) (ordW wp) e₁ m₁ ep₁ ndo atc lenL ru
      m₃ = proj₁ LR
      e₂ = sets e₁ (cellOrd rn′) (ordW wp)
      HE = proj₁ (proj₂ (proj₂ LR))
      h₃ = proj₁ (proj₂ (proj₂ (proj₂ LR)))
      AL : Mem.alloc m₃ ≡ al
      AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ LR))))
      σ₃ = vstate (VState.frame σ) (VState.blocks σ) kF e₂ m₃ (VState.stack σ)
      -- 4: the cell freed
      ep₂ : e₂ p ≡ just ptr
      ep₂ = trans (sets-miss e₁ (cellOrd rn′) (ordW wp) p ndo) ep₁
      s′  = Mem.loc (withI ptr m₃)
      FA  = freeAll (θ i ∷ []) s′ (Mem.alloc m₃)
      m₄  = mem (proj₁ FA) (proj₂ FA)
      R4  = free-run K m₃ (θ i) (trans (cong (λ a → AllocState.block-size a (θ i)) AL) (proj₁ (proj₂ lb)))
                     (trans (cong (λ a → AllocState.freed a (θ i)) AL) (proj₁ lb)) (Data.Nat.Properties.m≤m⊔n 1 w′)
      σ₄ = vstate (VState.frame σ) (VState.blocks σ) (jmp J rn) e₂ m₄ (VState.stack σ)
      E₄ : stepS P σ₃ ≡ σ₄
      E₄ = trans (free-step (VState.frame σ) (VState.blocks σ) (jmp J rn) (VState.stack σ) p K e₂ m₃ ep₂ h₃)
                 (cong (λ q → vstate (VState.frame σ) (VState.blocks σ) (jmp J rn) e₂ q (VState.stack σ)) R4)
      -- 5: the join
      lw = SV-Tag consTag ∷ wp
      glw : gets e₂ rn ≡ just lw
      glw = gets-∷⁺ e₂ cn rn′
              (trans (sets-miss e₁ (cellOrd rn′) (ordW wp) cn (ne-ge (cellOrd rn′) (Data.Nat.Properties.n<1+n cn) geo))
                     (set-hit e cn (SV-Tag consTag)))
              (gets-sets-ord e₁ w′ (suc cn) wp (vv-len vvp))
      L′ : VLow F c
      L′ = vlow (en ∥ₙ (js ∷ ns₀)) ec kk ok σJ (JoinAt.finJ JA)
      e₅ = sets e₂ js lw
      σ₅ = vstate (VState.frame σ) (VState.blocks σ) (codeOf F L′) e₅ m₄ (VState.stack σ)
      E₅ : stepS P σ₄ ≡ σ₅
      E₅ = trans (jmp-at σ₄ refl h₃) (jump-at σ₄ J rn (blk-at σ₄ {F} hb J (JoinAt.blkJ JA)) glw)
      N = suc (suc (length (cellOrd rn′) + 1 + 1))
      EQ : stepsS P N σ ≡ σ₅
      EQ = trans (cong (stepsS P (suc (length (cellOrd rn′) + 1 + 1))) E₁)
             (trans (cong (stepsS P (length (cellOrd rn′) + 1 + 1)) E₂)
               (trans (steps-+ (length (cellOrd rn′) + 1) 1 σ₂)
                 (trans (cong (stepsS P 1) (trans (steps-+ (length (cellOrd rn′)) 1 σ₂) (trans (cong (stepsS P 1) (proj₁ (proj₂ LR))) E₄)))
                        E₅)))
      LOG : logOf σ₅ ≡ logOf σ
      LOG = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LR))))
      -- ★ (D744) the branch, the tag, the loads, the free, the join's jump
      L₀ = length (cellOrd rn′)
      T₃ : Tr (L₀ + 1) σ₂
      T₃ = tr-+ {L₀} {1} {σ₂} (tr-ldN (VState.frame σ) (VState.blocks σ) kF (VState.stack σ) p x 0 (cellOrd rn′) (ordW wp) e₁ m₁ ep₁ ndo atc lenL ru)
                (subst (Tr 1) (sym (proj₁ (proj₂ LR))) (tr-1 (λ _ → tt)))
      T₄ : Tr 1 (stepsS P (L₀ + 1) σ₂)
      T₄ = subst (Tr 1) (sym (trans (steps-+ L₀ 1 σ₂) (trans (cong (stepsS P 1) (proj₁ (proj₂ LR))) E₄))) (tr-1 (λ _ → tt))
      TRC : Tr N σ
      TRC = tr-step (λ _ → res-code σ at0 tt)
              (subst (Tr (suc (L₀ + 1 + 1))) (sym E₁)
                 (tr-step (λ _ → tt) (subst (Tr (L₀ + 1 + 1)) (sym E₂) (tr-+ {L₀ + 1} {1} {σ₂} T₃ T₄))))
      -- the heap: freed at `i`'s block only
      H₄  = LocState.heapMem (proj₁ FA)
      fm : Frm H H₄ al (proj₂ FA) (θ i ∷ [])
      fm = record
        { h-miss = λ hl q → trans (freeAll-miss (θ i ∷ []) s′ (Mem.alloc m₃) hl q) (cong (λ Hh → Hh hl) HE)
        ; a-size = λ y → cong (λ a → AllocState.block-size a y) AL
        ; a-next = cong AllocState.next-heap-ref AL
        ; a-free = λ y q → trans (freeAll-mark-miss (θ i ∷ []) s′ (Mem.alloc m₃) y q) (cong (λ a → AllocState.freed a y) AL) }
      KFREE : ∀ y → AllocState.next-heap-ref al ≤ y → AllocState.freed (proj₂ FA) y ≡ AllocState.freed al y
      KFREE y le = Frm.a-free fm y ((λ q → Data.Nat.Properties.<-irrefl (sym q) (Data.Nat.Properties.<-≤-trans (proj₁ (proj₂ (proj₂ lb))) le)) ∷ [])
      -- everything but the node off its block
      v  = minr {A = One} pl
      one≤ : 1 ≤ cnt (mmu i v) i
      one≤ = subst (λ d → 1 ≤ d + cnt v i) (sym (δ-same i)) (s≤s z≤n)
      OFF = off-top θ es (mmu i v) os r inv inj (i ∷ []) (one≤ ∷ [])
      tl : ∀ j → cnt (mmu i v) j ≤ h j
      tl = top-le es (mmu i v) os r inv
      offv : Off θ v (θ i ∷ [])
      offv j hj pj = ne ∷ []
        where
          ne : ¬ θ j ≡ θ i
          ne eq = twice (subst (λ q → 1 ≤ cnt v q) (inj j i (Data.Nat.Properties.≤-trans hj (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (cnt v j) (δ i j)) (tl j)))
                                                             (Data.Nat.Properties.≤-trans one≤ (tl i)) pj eq) hj)
                        (subst (λ d → d + cnt v i ≤ 1) (δ-same i) (Data.Nat.Properties.≤-trans (tl i) (InvH.i-le1 inv i)))
      -- the relation
      cJ : cL ≤ St.fresh σJ
      cJ = Data.Nat.Properties.≤-trans cz≥ (JoinAt.frJ JA)
      gej = freshV-ge w cL
      ge₁ : All (cL ≤_) (cn ∷ [])
      ge₁ = cn≥ ∷ []
      geC : All (cL ≤_) (cellOrd rn′)
      geC = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans cn≥ (Data.Nat.Properties.n≤1+n cn)) g) geo
      rd = rdOf θ σ
      rd₄ = rdOf θ σ₅
      lenw : length lw ≡ w
      lenw = cong suc (vv-len vvp)
      vvl : VV rd v lw
      vvl = subst (λ z → VV rd v (SV-Tag consTag ∷ z)) (Data.List.Properties.++-identityʳ wp)
                  (vinr {pad = []} vvp (trans (Data.List.Properties.length-++ wp) (trans (Data.Nat.Properties.+-identityʳ (length wp)) (vv-len vvp))))
      keepE : EnvN rd₄ e₂ en es
      keepE = envN-sets cL (cellOrd rn′) (ordW wp) en es be geC
                (envN-sets cL (cn ∷ []) (SV-Tag consTag ∷ []) en es be ge₁ (envN-frame fm en es (proj₁ OFF) pe))
      keepS : StkN rd₄ e₂ ns₀ os
      keepS = stkN-sets cL (cellOrd rn′) (ordW wp) ns₀ os bo geC
                (stkN-sets cL (cn ∷ []) (SV-Tag consTag ∷ []) ns₀ os bo ge₁ (stkN-frame fm ns₀ os (proj₁ (proj₂ OFF)) po))
      cfgR : CfgN rd₄ e₅ (en ∥ₙ (js ∷ ns₀)) (es ∥ v ∷ˢ os)
      cfgR = envN-sets cL js lw en es be gej keepE
           , ( (lw , gets-sets-fresh e₂ w cL lw lenw , vv-frame fm offv vvl)
             , stkN-sets cL js lw ns₀ os bo gej keepS )
      W₅ : VRelated c r (es ∥ v ∷ˢ os) n σ₅
      W₅ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , cfgR
                 , ( belowA-up en be cJ
                   , (below-up js (freshV-below w cL) (JoinAt.frJ JA) , belowA-up ns₀ bo cJ) )
        ; v-kr   = kr-frame fm (proj₂ (proj₂ OFF)) kr
        ; v-run  = h₃ }

  ----------------------------------------------------------------------
  -- 3. ★ the node's words decide the side (a tagged cell's layout is not this one)
  ----------------------------------------------------------------------

  private
    lay-ne : lay-cell ≡ lay-null → Data.Empty.⊥
    lay-ne ()

    one-name : ∀ {e c x} ns → gets e ns ≡ just (x ∷ []) → Below c ns → e (hd ns) ≡ just x × hd ns < c
    one-name {e} []       () _
    one-name {e} (p ∷ ns) g (b ∷ _) =
      let (w , ws′ , eq , ep , _) = gets-∷ e p ns g
      in trans ep (cong just (sym (Data.List.Properties.∷-injectiveˡ eq))) , b

  outμ-any : ∀ {F₁ Es S U′} {c : Codeᴵ (Es ∣ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots Es} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
               (np : Nm) (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
               {i v ws h}
           → muLay F₁ ≡ lay-null
           → Fin σL (proj₂ (muOut (muLay F₁) (wsz (LF∙ F₁ (μt F₁))) true (hd np) (pK en ns₀ c ec kk) σL)) F
           → VState.code σ ≡ proj₁ (muOut (muLay F₁) (wsz (LF∙ F₁ (μt F₁))) true (hd np) (pK en ns₀ c ec kk) σL)
           → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
           → EnvN (rdOf θ σ) (VState.env σ) en es → StkN (rdOf θ σ) (VState.env σ) ns₀ os
           → Below (St.fresh σL) np → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
           → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
           → InvH (es ∥ (mmu i v ∷ˢ os)) r n h → Inj θ h
           → gets (VState.env σ) np ≡ just ws → VV (rdOf θ σ) (mmu {F = F₁} i v) ws
           → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
               × Σ (VRelated c r (es ∥ v ∷ˢ os) n σ′) (λ V → VRelated.v-θ V ≡ θ)
               × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  outμ-any ρ np en ns₀ ec kk ok σL ln fi hc hb hf pe po bp be bo kr ru inv inj g (vmuC lc _ _ _) = Data.Empty.⊥-elim (lay-ne (trans (sym lc) ln))
  outμ-any ρ np en ns₀ ec kk ok σL ln fi hc hb hf pe po bp be bo kr ru inv inj g (vnil _) =
    outμ-nil ρ np en ns₀ ec kk ok σL fi hc hb hf pe po be bo kr ru (proj₁ (one-name np g bp))
  outμ-any ρ np en ns₀ ec kk ok σL ln fi hc hb hf pe po bp be bo kr ru inv inj g (vcons vvp atc lb) =
    outμ-cons ρ np en ns₀ ec kk ok σL fi hc hb hf pe po be bo kr ru inv inj (proj₁ (one-name np g bp)) (proj₂ (one-name np g bp)) vvp atc lb

  ----------------------------------------------------------------------
  -- 4. ★ the step, and step₀'s case
  ----------------------------------------------------------------------

  step-outμ-null : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots Es} {os : Stk S} {i} {v : MV (LF∙ F₁ (μt F₁))} {n σ h}
                 → muLay F₁ ≡ lay-null → (V : VRelated (prim ds′ (lOutμ {F = F₁}) ⨾ k) r (es ∥ mmu i v ∷ˢ os) n σ)
                 → InvH (es ∥ (mmu i v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
                 → Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                     × Σ (VRelated k r (es ∥ v ∷ˢ os) n σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                     × logOf σ′ ≡ logOf σ × FrameKeep σ σ′ × Tr N σ
  step-outμ-null {σ = σ} ln
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (np ∷ ns₀)) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (px , po)) , (be , (bp , bo))) ; v-kr = kr ; v-run = ru } inv inj =
    let pp = plainAt F L refl refl refl
    in outμ-any ρ np en ns₀ ec kk (plainOk F L pp) σL ln (plainFin F L pp) (trans hc (plainCode F L pp)) hb hf pe po bp be bo kr ru inv inj
                (proj₁ (proj₂ px)) (proj₂ (proj₂ px))

  -- ★ step₀'s case: a null-nil node taken apart (the run's view: `VCode.Sim.PrimRunView.out-inv`)
  land-outμ-null : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀}
                     {es : Slots Es} {os : Stk S} {x : MV (μt F₁)} {w n n′ t σ h k₀}
                 → muLay F₁ ≡ lay-null → (R : Run ds′ (lOutμ {F = F₁}) mone x n (gives w n′) t)
                 → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (lOutμ {F = F₁}) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
                 → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-outμ-null ln R = go ln (out-inv (prun R)) R
    where
      go : ∀ {Δ} {ds′ : Defs Δ} {F₁ Es S U′} {k : Codeᴵ (Es ∣ LF∙ F₁ (μt F₁) ∷ S) U′} {r : Ret U′ T₀}
             {es : Slots Es} {os : Stk S} {x : MV (μt F₁)} {w n n′ t σ h k₀}
         → muLay F₁ ≡ lay-null → Σ Id (λ i → (x ≡ mmu i w) × (n′ ≡ n) × All Mute t) → (R : Run ds′ (lOutμ {F = F₁}) mone x n (gives w n′) t)
         → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (lOutμ {F = F₁}) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
         → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
      go ln′ (i , refl , e₂ , mt) R = land-move (λ V inv inj → step-outμ-null ln′ V inv inj) R (refl , e₂ , mt)
