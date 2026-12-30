-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.LayerOutNullNil (was `VStepOutN`, T4b) — plan 0.159 R2b (D725): ★ VStepSim's step, the
-- LAYER-OUT case at a NULL-NIL layout (`eout`, `eoutq` of a `Kone ⊕f G`
-- node: `VCode.Compile.Lower.muOut lay-null`, a join). The node's word branches (`brt`):
--   * the null node (the tag 0): the layer's names each the tag 0, then the
--     join (`jmp`), its names the layer's words: `minl mone`, the tag and
--     padding;
--   * a cons node (a cell pointer): the tag 1, the cell's words in the
--     cell's order (`cellOrd`, read back in order: `VCode.Sim.Names.gets-sets-ord`),
--     then the join: `minr` of the payload.
-- The join's names fresh past the point's counter, the branch's names past
-- them; every other name below (`VCode.Sim.Names`), the heap and the allocator
-- untouched (tags and loads touch only the registers).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length)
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

module Once.LinCore.VCode.Sim.Step.LayerOutNullNil
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; LF∙; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; vw; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; wsz; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW; lastW; initW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; brt; jmp; vtag; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; bAt)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.LayerOut
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry

module SN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; outNull; outK; outZ; outNZ; muOut-null; bjJ; plainAt; plainCode; plainFin; plainOk)
  open Md U ncty using (Mode; okM)
  open Lowering U ncty using (seqI; muOut)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vone; vinl; vinr; vv-len; place; vmuC; vnil; vcons)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (Below; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up; set-miss; set-hit; sets-miss; gets-∷⁺; gets-sets-ord; cellOrd-ord; len-init)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; envN-sets; stkN-sets; belowA-up; envN-see)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tagsN-run; steps-+; tag-step; tagM; ldN-run)
  open Once.LinCore.VCode.Sim.Step.LayerOut.SO fmt ans bw {FS} ds f ldConst fr wordOf P using (logOf; θ-subst; one-name)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)

  private
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (Data.Nat.Properties.m≤n+m c w)

    -- a block of the function's, found by the machine
    blk-at : ∀ (σ : VState) {F} → VState.blocks σ ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt (VState.blocks σ) l ≡ just b
    blk-at σ {F} hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

  ----------------------------------------------------------------------
  -- 1. ★ the null node: the tags, then the join
  ----------------------------------------------------------------------

  out-nil : ∀ {G Es S U′} {c : Codeᴵ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ μt (Kone ⊕f G) ∷ Es ∣ S) U′} {r : Ret U′ T₀}
              {es : Slots (μt (Kone ⊕f G) ∷ Es)} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
              (nn : Nm) (nv : All (λ _ → Nm) Es) (no : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
          → let w = wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) ; nm = (nn ∷ nv) ∥ₙ no in
            Fin σL (proj₂ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL)) F
          → VState.code σ ≡ proj₁ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL)
          → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
          → EnvN (rdOf θ σ) (VState.env σ) (nn ∷ nv) es → StkN (rdOf θ σ) (VState.env σ) no os
          → Below (St.fresh σL) nn → BelowA (St.fresh σL) nv → BelowA (St.fresh σL) no
          → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
          → VState.env σ (hd nn) ≡ just (SV-Tag 0)
          → Σ ℕ λ N → Σ (VRelated c r (vw (minl mone) es ∥ os) n (stepsS P N σ)) (λ V → VRelated.v-θ V ≡ θ)
              × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ)
  out-nil {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ nn nv no ec kk ok σL fi hc hb hf pe po bn bv bo kr ru gn =
    N , (subst (VRelated c r (vw (minl mone) es ∥ os) n) (sym EQ) W₃ , θ-subst (sym EQ) W₃)
      , trans (cong logOf EQ) LG
      , keep-by {σ = σ} EQ (fk (cong AllocState.frame-slots AL) (cong savedOf AL) refl refl (cong AllocState.next-heap-ref AL) (λ x _ → cong (λ a → AllocState.freed a x) AL))
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      nm = (nn ∷ nv) ∥ₙ no
      p  = hd nn
      cL = St.fresh σL
      JA = outNull F nm ec kk σL false refl fi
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
      -- 1: the branch, to the zero side
      at0 : VState.code σ ≡ brt p (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) zc e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru) (jump-at σ (JoinAt.l₀ JA) [] (blk-at σ {F} hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)) refl)
      -- 2: the tags
      TR = tagsN-run (VState.frame σ) (VState.blocks σ) (jmp J rz) (VState.stack σ) rz 0 e m ru
      m₂ = proj₁ TR
      e₂ = sets e rz zws
      HE = proj₁ (proj₂ (proj₂ TR))
      h₂ = proj₁ (proj₂ (proj₂ (proj₂ TR)))
      AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TR))))
      LG = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ TR))))
      σ₂ = vstate (VState.frame σ) (VState.blocks σ) (jmp J rz) e₂ m₂ (VState.stack σ)
      -- 3: the join
      L′ : VLow F c
      L′ = vlow ((js ∷ nn ∷ nv) ∥ₙ no) ec kk ok σJ (JoinAt.finJ JA)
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
      -- the relation: the layer at the join's names, the rest kept
      cz≥ : cL ≤ cz
      cz≥ = up-fresh w cL
      cJ : cL ≤ St.fresh σJ
      cJ = Data.Nat.Properties.≤-trans cz≥ (JoinAt.frJ JA)
      gej = freshV-ge w cL
      gez : All (cL ≤_) rz
      gez = Data.List.Relation.Unary.All.map (Data.Nat.Properties.≤-trans cz≥) (freshV-ge w cz)
      vvz : VV (rdOf θ σ) (minl {B = LF∙ G (μt (Kone ⊕f G))} mone) zws
      vvz = vinl vone (trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) (proj₁ (freshV w′ (suc cz)))) (freshV-len w′ (suc cz)))
      rd = rdOf θ σ
      cfgR : CfgN rd e₃ ((js ∷ nn ∷ nv) ∥ₙ no) (vw (minl mone) es ∥ os)
      cfgR = ( (zws , gets-sets-fresh e₂ w cL zws lenz , vvz)
             , envN-sets cL js zws (nn ∷ nv) es (bn , bv) gej (envN-sets cL rz zws (nn ∷ nv) es (bn , bv) gez pe) )
           , stkN-sets cL js zws no os bo gej (stkN-sets cL rz zws no os bo gez po)
      hq : (LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) ≡ (LocState.heapMem (Mem.loc m) , Mem.alloc m)
      hq = cong₂ _,_ HE AL
      W₃ : VRelated c r (vw (minl mone) es ∥ os) n σ₃
      W₃ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                 , subst (λ q → CfgN (θ , q) e₃ ((js ∷ nn ∷ nv) ∥ₙ no) (vw (minl mone) es ∥ os)) (sym hq) cfgR
                 , ( (below-up js (freshV-below w cL) (JoinAt.frJ JA) , belowA-up {Ts = μt (Kone ⊕f G) ∷ Es} (nn ∷ nv) (bn , bv) cJ)
                   , belowA-up no bo cJ )
        ; v-kr   = subst (λ q → KR (θ , q) (F , ρ) kk r (VState.stack σ)) (sym hq) kr
        ; v-run  = h₂ }

  ----------------------------------------------------------------------
  -- 2. ★ a cons node: the cons tag, the cell's words in its order, then the join
  ----------------------------------------------------------------------

  private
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

    -- names at or above `c` are none of a name below it
    ne-ge : ∀ {q c} ds → q < c → All (c ≤_) ds → All (λ d → ¬ q ≡ d) ds
    ne-ge ds lt ge = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt g)) ge

  out-cons : ∀ {G Es S U′} {c : Codeᴵ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ μt (Kone ⊕f G) ∷ Es ∣ S) U′} {r : Ret U′ T₀}
               {es : Slots (μt (Kone ⊕f G) ∷ Es)} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
               (nn : Nm) (nv : All (λ _ → Nm) Es) (no : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
               {i} {pl : MV (LF∙ G (μt (Kone ⊕f G)))} {wp}
           → let w = wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) ; nm = (nn ∷ nv) ∥ₙ no in
             Fin σL (proj₂ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL)) F
           → VState.code σ ≡ proj₁ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL)
           → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
           → EnvN (rdOf θ σ) (VState.env σ) (nn ∷ nv) es → StkN (rdOf θ σ) (VState.env σ) no os
           → Below (St.fresh σL) nn → BelowA (St.fresh σL) nv → BelowA (St.fresh σL) no
           → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
           → VState.env σ (hd nn) ≡ just (cellPtr (place θ i)) → hd nn < St.fresh σL
           → VV (rdOf θ σ) pl wp → At (heapOf σ) (place θ i) 0 (ordW wp)
           → Σ ℕ λ N → Σ (VRelated c r (vw (minr pl) es ∥ os) n (stepsS P N σ)) (λ V → VRelated.v-θ V ≡ θ)
               × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ)
  out-cons {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ nn nv no ec kk ok σL {i} {pl} {wp}
           fi hc hb hf pe po bn bv bo kr ru gn pb vvp atc =
    N , (subst (VRelated c r (vw (minr pl) es ∥ os) n) (sym EQ) W₃ , θ-subst (sym EQ) W₃)
      , trans (cong logOf EQ) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LR)))))
      , keep-by {σ = σ} EQ (fk (cong AllocState.frame-slots AL) (cong savedOf AL) refl refl (cong AllocState.next-heap-ref AL) (λ x _ → cong (λ a → AllocState.freed a x) AL))
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      nm = (nn ∷ nv) ∥ₙ no
      p  = hd nn
      cL = St.fresh σL
      JA = outNull F nm ec kk σL false refl fi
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
      x  = place θ i
      cz≥ : cL ≤ cz
      cz≥ = up-fresh w cL
      cn≥ : cL ≤ cn
      cn≥ = Data.Nat.Properties.≤-trans cz≥ (JoinAt.frN JA)
      -- 1: the branch, to the other side
      at0 : VState.code σ ≡ brt p (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      lds = ldN p 0 (cellOrd rn′)
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) (vtag cn consTag ⨾ seqI lds (jmp J rn)) e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru)
             (trans (jump-at σ (JoinAt.l₁ JA) [] (blk-at σ {F} hb (JoinAt.l₁ JA) (JoinAt.blk₁ JA)) refl)
                    (cong (λ is → vstate (VState.frame σ) (VState.blocks σ) (vtag cn consTag ⨾ seqI is (jmp J rn)) e m (VState.stack σ))
                          (Data.List.Properties.++-identityʳ lds)))
      -- 2: the tag
      e₁ = set e cn (SV-Tag consTag)
      m₁ = tagM m consTag
      σ₂ = vstate (VState.frame σ) (VState.blocks σ) (seqI lds (jmp J rn)) e₁ m₁ (VState.stack σ)
      E₂ : stepS P σ₁ ≡ σ₂
      E₂ = tag-step (VState.frame σ) (VState.blocks σ) (seqI lds (jmp J rn)) (VState.stack σ) cn consTag e m ru
      -- 3: the cell's words, in its order
      geo : All (suc cn ≤_) (cellOrd rn′)
      geo = subst (All (suc cn ≤_)) (sym (cellOrd-ord rn′)) (all-ord rn′ (freshV-ge w′ (suc cn)))
      lenL : length (cellOrd rn′) ≡ length (ordW wp)
      lenL = trans (cong length (cellOrd-ord rn′))
                   (trans (len-ord rn′) (trans (freshV-len w′ (suc cn)) (trans (sym (vv-len vvp)) (sym (len-ord wp)))))
      LR = ldN-run (VState.frame σ) (VState.blocks σ) (jmp J rn) (VState.stack σ) p x 0 (cellOrd rn′) (ordW wp) e₁ m₁
             (trans (set-miss e cn (SV-Tag consTag) p (Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans pb cn≥))) gn)
             (ne-ge (cellOrd rn′) (Data.Nat.Properties.<-≤-trans pb (Data.Nat.Properties.≤-trans cn≥ (Data.Nat.Properties.n≤1+n cn))) geo)
             atc lenL ru
      m₃ = proj₁ LR
      e₂ = sets e₁ (cellOrd rn′) (ordW wp)
      HE = proj₁ (proj₂ (proj₂ LR))
      h₃ = proj₁ (proj₂ (proj₂ (proj₂ LR)))
      AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ LR))))
      σ₃ = vstate (VState.frame σ) (VState.blocks σ) (jmp J rn) e₂ m₃ (VState.stack σ)
      -- 4: the join
      lw = SV-Tag consTag ∷ wp
      glw : gets e₂ rn ≡ just lw
      glw = gets-∷⁺ e₂ cn rn′
              (trans (sets-miss e₁ (cellOrd rn′) (ordW wp) cn (ne-ge (cellOrd rn′) (Data.Nat.Properties.n<1+n cn) geo))
                     (set-hit e cn (SV-Tag consTag)))
              (gets-sets-ord e₁ w′ (suc cn) wp (vv-len vvp))
      L′ : VLow F c
      L′ = vlow ((js ∷ nn ∷ nv) ∥ₙ no) ec kk ok σJ (JoinAt.finJ JA)
      e₄ = sets e₂ js lw
      σ₄ = vstate (VState.frame σ) (VState.blocks σ) (codeOf F L′) e₄ m₃ (VState.stack σ)
      E₄ : stepS P σ₃ ≡ σ₄
      E₄ = trans (jmp-at σ₃ refl h₃) (jump-at σ₃ J rn (blk-at σ₃ {F} hb J (JoinAt.blkJ JA)) glw)
      N = suc (suc (length (cellOrd rn′) + 1))
      EQ : stepsS P N σ ≡ σ₄
      EQ = trans (cong (stepsS P (suc (length (cellOrd rn′) + 1))) E₁)
             (trans (cong (stepsS P (length (cellOrd rn′) + 1)) E₂)
                    (trans (steps-+ (length (cellOrd rn′)) 1 σ₂)
                           (trans (cong (stepsS P 1) (proj₁ (proj₂ LR))) E₄)))
      -- the relation
      cJ : cL ≤ St.fresh σJ
      cJ = Data.Nat.Properties.≤-trans cz≥ (JoinAt.frJ JA)
      gej = freshV-ge w cL
      -- every name the branch bound: the tag's, the cell's
      ge₁ : All (cL ≤_) (cn ∷ [])
      ge₁ = cn≥ ∷ []
      geC : All (cL ≤_) (cellOrd rn′)
      geC = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans cn≥ (Data.Nat.Properties.n≤1+n cn)) g) geo
      rd = rdOf θ σ
      lenw : length lw ≡ w
      lenw = cong suc (vv-len vvp)
      vvl : VV rd (minr {A = One} pl) lw
      vvl = subst (λ z → VV rd (minr {A = One} pl) (SV-Tag consTag ∷ z)) (Data.List.Properties.++-identityʳ wp)
                  (vinr {pad = []} vvp (trans (Data.List.Properties.length-++ wp) (trans (Data.Nat.Properties.+-identityʳ (length wp)) (vv-len vvp))))
      keepE : EnvN rd e₂ (nn ∷ nv) es
      keepE = envN-sets cL (cellOrd rn′) (ordW wp) (nn ∷ nv) es (bn , bv) geC (envN-sets cL (cn ∷ []) (SV-Tag consTag ∷ []) (nn ∷ nv) es (bn , bv) ge₁ pe)
      keepS : StkN rd e₂ no os
      keepS = stkN-sets cL (cellOrd rn′) (ordW wp) no os bo geC (stkN-sets cL (cn ∷ []) (SV-Tag consTag ∷ []) no os bo ge₁ po)
      cfgR : CfgN rd e₄ ((js ∷ nn ∷ nv) ∥ₙ no) (vw (minr pl) es ∥ os)
      cfgR = ( (lw , gets-sets-fresh e₂ w cL lw lenw , vvl)
             , envN-sets cL js lw (nn ∷ nv) es (bn , bv) gej keepE )
           , stkN-sets cL js lw no os bo gej keepS
      hq : (LocState.heapMem (Mem.loc m₃) , Mem.alloc m₃) ≡ (LocState.heapMem (Mem.loc m) , Mem.alloc m)
      hq = cong₂ _,_ HE AL
      W₃ : VRelated c r (vw (minr pl) es ∥ os) n σ₄
      W₃ = record
        { v-θ    = θ
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf
                 , subst (λ q → CfgN (θ , q) e₄ ((js ∷ nn ∷ nv) ∥ₙ no) (vw (minr pl) es ∥ os)) (sym hq) cfgR
                 , ( (below-up js (freshV-below w cL) (JoinAt.frJ JA) , belowA-up {Ts = μt (Kone ⊕f G) ∷ Es} (nn ∷ nv) (bn , bv) cJ)
                   , belowA-up no bo cJ )
        ; v-kr   = subst (λ q → KR (θ , q) (F , ρ) kk r (VState.stack σ)) (sym hq) kr
        ; v-run  = h₃ }

  ----------------------------------------------------------------------
  -- 3. ★ the node's words decide the side (a cell's layout is not this one)
  ----------------------------------------------------------------------

  private
    lay-ne : lay-cell ≡ lay-null → Data.Empty.⊥
    lay-ne ()

  out-any : ∀ {F₁ Es S U′} {c : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
              {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
              (nn : Nm) (nv : All (λ _ → Nm) Es) (no : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
              {i v ws}
          → muLay F₁ ≡ lay-null
          → let w = wsz (LF∙ F₁ (μt F₁)) ; nm = (nn ∷ nv) ∥ₙ no in
            Fin σL (proj₂ (muOut (muLay F₁) w false (hd nn) (outK F nm c ec kk) σL)) F
          → VState.code σ ≡ proj₁ (muOut (muLay F₁) w false (hd nn) (outK F nm c ec kk) σL)
          → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
          → EnvN (rdOf θ σ) (VState.env σ) (nn ∷ nv) es → StkN (rdOf θ σ) (VState.env σ) no os
          → Below (St.fresh σL) nn → BelowA (St.fresh σL) nv → BelowA (St.fresh σL) no
          → KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
          → gets (VState.env σ) nn ≡ just ws → VV (rdOf θ σ) (mmu {F = F₁} i v) ws
          → Σ ℕ λ N → Σ (VRelated c r (vw v es ∥ os) n (stepsS P N σ)) (λ V → VRelated.v-θ V ≡ θ)
              × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ)
  out-any ρ nn nv no ec kk ok σL ln fi hc hb hf pe po bn bv bo kr ru g (vmuC lc _ _ _) = Data.Empty.⊥-elim (lay-ne (trans (sym lc) ln))
  out-any ρ nn nv no ec kk ok σL ln fi hc hb hf pe po bn bv bo kr ru g (vnil _) =
    out-nil ρ nn nv no ec kk ok σL fi hc hb hf pe po bn bv bo kr ru (proj₁ (one-name nn g bn))
  out-any ρ nn nv no ec kk ok σL ln fi hc hb hf pe po bn bv bo kr ru g (vcons vvp atc _) =
    out-cons ρ nn nv no ec kk ok σL fi hc hb hf pe po bn bv bo kr ru (proj₁ (one-name nn g bn)) (proj₂ (one-name nn g bn)) vvp atc

  ----------------------------------------------------------------------
  -- 4. ★ the steps (`eout`, `eoutq`: one lowering)
  ----------------------------------------------------------------------

  step-eout-null : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                     {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ}
                 → muLay F₁ ≡ lay-null → see es ≡ mmu i v → (V : VRelated (eout ⨾ k) r (es ∥ os) n σ)
                 → Σ ℕ λ N → Σ (VRelated k r (vw v es ∥ os) n (stepsS P N σ)) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                     × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ)
  step-eout-null {es = es} {σ = σ} ln eqs
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nn ∷ nv) ∥ₙ no) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , po) , ((bn , bv) , bo)) ; v-kr = kr ; v-run = ru } =
    let (ws , g , vv) = subst (ValN (rdOf θ σ) (VState.env σ) nn) eqs (envN-see nn nv es pe)
        pp = plainAt F L refl refl refl
    in out-any ρ nn nv no ec kk (plainOk F L pp) σL ln (plainFin F L pp) (trans hc (plainCode F L pp)) hb hf pe po bn bv bo kr ru g vv

  step-eoutq-null : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                      {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ}
                  → muLay F₁ ≡ lay-null → see es ≡ mmu i v → (V : VRelated (eoutq ⨾ k) r (es ∥ os) n σ)
                  → Σ ℕ λ N → Σ (VRelated k r (vw v es ∥ os) n (stepsS P N σ)) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                      × logOf (stepsS P N σ) ≡ logOf σ × FrameKeep σ (stepsS P N σ)
  step-eoutq-null {es = es} {σ = σ} ln eqs
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nn ∷ nv) ∥ₙ no) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , po) , ((bn , bv) , bo)) ; v-kr = kr ; v-run = ru } =
    let (ws , g , vv) = subst (ValN (rdOf θ σ) (VState.env σ) nn) eqs (envN-see nn nv es pe)
        pp = plainAt F L refl refl refl
    in out-any ρ nn nv no ec kk (plainOk F L pp) σL ln (plainFin F L pp) (trans hc (plainCode F L pp)) hb hf pe po bn bv bo kr ru g vv
