-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Exchange.BuildNode (was `VXchgIn`, T4b) — plan 0.159 R2b (D505, D621, D726): the machine
-- runs building the new node of `VCode.Sim.Exchange.NullNil`'s exchange OF A NULL-NIL NODE (`StepI.i-xchg`, `muLay F ≡ lay-null`). The lowering
-- (`VCode.Compile.Lower.xchgL lay-null`, D803) is one join over the old node: a null node's
-- layer is the tag 0 and the new node is built as `muIn` builds it; a cons node's layer is
-- loaded, then the new tag decides: 0 frees the cell (the null node), a cons stores the new
-- payload over the old one and keeps the cell (the exchange in place). The image keeps
-- the node's id `i` (`Xchg`: no event); its place moves to the new node's
-- (`ext θ i 0`: no cell, `ext θ i nx`: the counter's block, `θ i`: the cell kept). Every other
-- value of the configuration and of the frames is held off `i` (the image
-- counts `i` once, at the top: `Oth i ≡ 0`), so off the old cell, at its
-- old place, and below the counter.
--
-- 1. the machine runs (a null node's read, a null-nil node's construction),
--    over any continuation: the join reached, the names below untouched;
-- 2. the values carried across a heap freed, grown, written;
-- 3. the four cases (old nil/cons × new nil/cons); step₀'s case.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Bool.Base using (false)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Sim.Exchange.BuildNode
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; Xchg; xg)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; []ᵉ; vw; ln; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; mone; minl; minr; wsz; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same; δ-≢)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Within)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI; OwnR; envR≤; inv-stepH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; jmp; vtag; valloc; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; grows-same; freshN-≤)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-less; inj-keep)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (size-self)
open import Once.LinCore.VCode.Sim.Step.NodeInNullNil fmt ans bw using (module SIN)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.CCC.Codegen.ChainFreeOk
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Exchange
import Once.LinCore.VCode.Sim.Exchange.Runs

module XI {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; joinAt; bjJ; outZ; outNZ)
  open Lowering U ncty using (seqI; muIn; muOut; lowC; branchJ)
  open G U ncty using (KG; KGN; lowC-g; muIn-g)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vone; vinl; vinr; vv-len; place; vmuC; vnil; vcons; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; mem; module Mem; withI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (Below; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up; set-miss; set-hit; sets-miss;
           gets-∷; gets-∷⁺; gets-len; gets-take; gets-drop; gets-cong; gets-sets-below; gets-sets-ord; cellOrd-ord; len-init)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tagsN-run; steps-+; tag-step; tagM; ldN-run; free-step; free-run; stN-run; alloc-step; allocM)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame; AllE; AllS; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; AllR; allR-map; off[])
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (top-le; module Wi)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree; vv-grow)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll; freeAll-miss; freeAll-mark-miss)
  open L P using (Land; land)
  open SIN {FS} ds f ldConst fr wordOf P using (inZ; inNZ)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; res-code; tr-1)
  open Once.LinCore.VCode.Trace.Exchange.XT fmt bw {FS} ldConst fr P U ncty using (tr-stN; tr-then; tr-plus)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  open Once.LinCore.VCode.Sim.Exchange.Runs.XR fmt ans bw {FS} ds f ldConst fr wordOf P using (module H; Agr; agr-sets; agr-trans)
  open H

  -- a null-nil node built from a nil layer (the tag 0), then the join
  inNil : ∀ {F} (w : ℕ) (nl : Nm) (kI : Nm → St → VCode ℕ × St) → KGN kI → (σ₀ : St)
        → Fin σ₀ (proj₂ (muIn lay-null w nl kI σ₀)) F
        → ∀ frm bl (e : Env) (m : Mem) sk → bl ≡ St.blks F → e (hd nl) ≡ just (SV-Tag 0) → LocState.halted (Mem.loc m) ≡ false
        → Σ St λ σJ → Fin σJ (proj₂ (kI (proj₁ (freshV 1 (St.fresh σ₀))) σJ)) F
            × suc (St.fresh σ₀) ≤ St.fresh σJ
            × Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′
              → (stepsS P N (vstate frm bl (proj₁ (muIn lay-null w nl kI σ₀)) e m sk)
                   ≡ vstate frm bl (proj₁ (kI (proj₁ (freshV 1 (St.fresh σ₀))) σJ)) e′ m′ sk)
              × (gets e′ (proj₁ (freshV 1 (St.fresh σ₀))) ≡ just (SV-Tag 0 ∷ []))
              × Agr e′ e (St.fresh σ₀)
              × (LocState.heapMem (Mem.loc m′) ≡ LocState.heapMem (Mem.loc m)) × (Mem.alloc m′ ≡ Mem.alloc m)
              × (LocState.halted (Mem.loc m′) ≡ false) × (LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m))
              × Tr N (vstate frm bl (proj₁ (muIn lay-null w nl kI σ₀)) e m sk)
  inNil {F} w nl kI kIg σ₀ fi frm bl e m sk hb gn ru =
    σJ , JoinAt.finJ JA , JoinAt.frJ JA , 3 , e₃ , tagM m nullTag , EQ , gets-sets-fresh e₁ 1 c₀ tw refl , AG , refl , refl , ru , refl , TRc
    where
      c₀ = St.fresh σ₀
      JA = joinAt F (hd nl) 1 inZ (inNZ w nl) kI σ₀ (λ J σ₁ → grows-same refl (freshN-≤ 1 σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ 1 σ₁)) kIg fi
      J  = bjJ F σ₀
      σz = JoinAt.σz JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV 1 c₀)
      cz = St.fresh σz
      tw : List W
      tw = SV-Tag nullTag ∷ []
      σs = vstate frm bl (proj₁ (muIn lay-null w nl kI σ₀)) e m sk
      σ₁ = vstate frm bl (vtag cz nullTag ⨾ jmp J (cz ∷ [])) e m sk
      E₁ : stepS P σs ≡ σ₁
      E₁ = trans (brt-at σs (JoinAt.at JA) gn refl ru)
                 (jump-at σs (JoinAt.l₀ JA) [] (blk-at bl {F} hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)) refl)
      e₁ = set e cz (SV-Tag nullTag)
      σ₂ = vstate frm bl (jmp J (cz ∷ [])) e₁ (tagM m nullTag) sk
      E₂ : stepS P σ₁ ≡ σ₂
      E₂ = tag-step frm bl (jmp J (cz ∷ [])) sk cz nullTag e m ru
      e₃ = sets e₁ js tw
      E₃ : stepS P σ₂ ≡ vstate frm bl (proj₁ (kI js σJ)) e₃ (tagM m nullTag) sk
      E₃ = trans (jmp-at σ₂ refl ru)
                 (jump-at σ₂ J (cz ∷ []) (blk-at bl {F} hb J (JoinAt.blkJ JA)) (gets-∷⁺ e₁ cz [] (set-hit e cz (SV-Tag nullTag)) refl))
      EQ : stepsS P 3 σs ≡ vstate frm bl (proj₁ (kI js σJ)) e₃ (tagM m nullTag) sk
      EQ = steps3 σs {σ₁} {σ₂} E₁ E₂ E₃
      AG : Agr e₃ e c₀
      AG = agr-trans (agr-sets e₁ c₀ js tw (freshV-ge 1 c₀)) (agr-sets e c₀ (cz ∷ []) tw (Data.Nat.Properties.n≤1+n c₀ ∷ []))
      TRc : Tr 3 σs
      TRc = tr-then E₁ (λ _ → res-code σs (JoinAt.at JA) tt) (tr-then E₂ (λ _ → tt) (tr-1 {σ₂} (λ _ → tt)))

  -- a null-nil node built from a cons layer (a fresh cell of the payload's words, in its order), then the join
  inCons : ∀ {F} (w′ : ℕ) (nl : Nm) (kI : Nm → St → VCode ℕ × St) → KGN kI → (σ₀ : St)
         → Fin σ₀ (proj₂ (muIn lay-null (suc w′) nl kI σ₀)) F
         → ∀ frm bl (e : Env) (m : Mem) sk → bl ≡ St.blks F → {wp pad : List W}
         → gets e nl ≡ just (SV-Tag consTag ∷ wp ++ pad) → Below (St.fresh σ₀) nl → length wp ≡ w′
         → AllocState.freed (Mem.alloc m) (AllocState.next-heap-ref (Mem.alloc m)) ≡ false
         → LocState.halted (Mem.loc m) ≡ false
         → Σ St λ σJ → Fin σJ (proj₂ (kI (proj₁ (freshV 1 (St.fresh σ₀))) σJ)) F
             × suc (St.fresh σ₀) ≤ St.fresh σJ
             × Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′
               → (stepsS P N (vstate frm bl (proj₁ (muIn lay-null (suc w′) nl kI σ₀)) e m sk)
                    ≡ vstate frm bl (proj₁ (kI (proj₁ (freshV 1 (St.fresh σ₀))) σJ)) e′ m′ sk)
               × (gets e′ (proj₁ (freshV 1 (St.fresh σ₀))) ≡ just (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m)) ∷ []))
               × Agr e′ e (St.fresh σ₀)
               × (Mem.alloc m′ ≡ Mem.alloc (allocM m (cellW lay-null (suc w′))))
               × (∀ hl → ¬ ref-of {FS} hl ≡ AllocState.next-heap-ref (Mem.alloc m) → LocState.heapMem (Mem.loc m′) hl ≡ LocState.heapMem (Mem.loc m) hl)
               × At (LocState.heapMem (Mem.loc m′)) (0 , AllocState.next-heap-ref (Mem.alloc m)) 0 (ordW wp)
               × (LocState.halted (Mem.loc m′) ≡ false) × (LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m))
               × Tr N (vstate frm bl (proj₁ (muIn lay-null (suc w′) nl kI σ₀)) e m sk)
  inCons {F} w′ nl kI kIg σ₀ fi frm bl e m sk hb {wp} {pad} ga bn lwp fz ru =
    σJ , JoinAt.finJ JA , JoinAt.frJ JA , N , e₄ , m₂ , EQ , gets-sets-fresh e₁ 1 c₀ (ptr ∷ []) refl , AG
    , ALL , (λ hl q → proj₁ (proj₂ (proj₂ (proj₂ R2))) hl (inj₁ q)) , proj₁ (proj₂ (proj₂ R2)) , h₂ , LOG , TRc
    where
      w  = suc w′
      K  = cellW lay-null w
      c₀ = St.fresh σ₀
      JA = joinAt F (hd nl) 1 inZ (inNZ w nl) kI σ₀ (λ J σ₁ → grows-same refl (freshN-≤ 1 σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ 1 σ₁)) kIg fi
      J  = bjJ F σ₀
      σn = JoinAt.σn JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV 1 c₀)
      cn = St.fresh σn
      r1 = cn ∷ []
      al = Mem.alloc m
      nx = AllocState.next-heap-ref al
      ptr = cellPtr (0 , nx)
      cn≥ : c₀ ≤ cn
      cn≥ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n c₀) (JoinAt.frN JA)
      nt′ = Data.List.take w′ (Data.List.drop 1 nl)
      nc  = cellOrd nt′
      gn : e (hd nl) ≡ just (SV-Tag consTag)
      gn = proj₁ (hd-word nl ga)
      σs = vstate frm bl (proj₁ (muIn lay-null w nl kI σ₀)) e m sk
      σ₁ = vstate frm bl (valloc cn K ⨾ seqI (stN cn 0 nc) (jmp J r1)) e m sk
      E₁ : stepS P σs ≡ σ₁
      E₁ = trans (brt-at σs (JoinAt.at JA) gn refl ru)
                 (jump-at σs (JoinAt.l₁ JA) [] (blk-at bl {F} hb (JoinAt.l₁ JA) (JoinAt.blk₁ JA)) refl)
      e₁ = set e cn ptr
      m₁ = allocM m K
      σ₂ = vstate frm bl (seqI (stN cn 0 nc) (jmp J r1)) e₁ m₁ sk
      E₂ : stepS P σ₁ ≡ σ₂
      E₂ = alloc-step frm bl (seqI (stN cn 0 nc) (jmp J r1)) sk cn K e m ru
      ga₁ : gets e₁ nl ≡ just (SV-Tag consTag ∷ wp ++ pad)
      ga₁ = trans (gets-sets-below e cn (cn ∷ []) (ptr ∷ []) nl (below-up nl bn cn≥) (Data.Nat.Properties.≤-refl ∷ [])) ga
      gt : gets e₁ nt′ ≡ just wp
      gt = trans (gets-take e₁ w′ (Data.List.drop 1 nl) (proj₂ (hd-word nl ga₁))) (cong just (take-app wp pad w′ lwp))
      gc : gets e₁ nc ≡ just (ordW wp)
      gc = gets-ord e₁ nt′ gt
      lnc : length nc ≡ w′
      lnc = trans (sym (gets-len e₁ nc gc)) (trans (len-ord wp) lwp)
      R2  = stN-run frm bl (jmp J r1) sk cn (0 , nx) 0 nc (ordW wp) e₁ m₁ (set-hit e cn ptr) gc fz
                    (subst (length nc ≤_) (sym (size-self K nx (AllocState.block-size al)))
                           (subst (_≤ K) (sym lnc) (Data.Nat.Properties.m≤n⊔m 1 w′)))
                    ru
      m₂  = proj₁ R2
      h₂  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R2))))
      ALL : Mem.alloc m₂ ≡ Mem.alloc m₁
      ALL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2)))))
      LOG : LocState.ev-log (Mem.loc m₂) ≡ LocState.ev-log (Mem.loc m)
      LOG = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2)))))
      σ₃ = vstate frm bl (jmp J r1) e₁ m₂ sk
      e₄ = sets e₁ js (ptr ∷ [])
      E₄ : stepS P σ₃ ≡ vstate frm bl (proj₁ (kI js σJ)) e₄ m₂ sk
      E₄ = trans (jmp-at σ₃ refl h₂)
                 (jump-at σ₃ J r1 (blk-at bl {F} hb J (JoinAt.blkJ JA)) (gets-∷⁺ e₁ cn [] (set-hit e cn ptr) refl))
      N = suc (suc (length nc + 1))
      EQ : stepsS P N σs ≡ vstate frm bl (proj₁ (kI js σJ)) e₄ m₂ sk
      EQ = trans (cong (stepsS P (suc (length nc + 1))) E₁)
             (trans (cong (stepsS P (length nc + 1)) E₂)
               (trans (steps-+ (length nc) 1 σ₂) (trans (cong (stepsS P 1) (proj₁ (proj₂ R2))) E₄)))
      AG : Agr e₄ e c₀
      AG = agr-trans (agr-sets e₁ c₀ js (ptr ∷ []) (freshV-ge 1 c₀)) (agr-sets e c₀ (cn ∷ []) (ptr ∷ []) (cn≥ ∷ []))
      TRc : Tr N σs
      TRc = tr-then E₁ (λ _ → res-code σs (JoinAt.at JA) tt)
              (tr-then E₂ (λ _ → tt)
                (tr-plus {length nc} {1} (proj₁ (proj₂ R2)) (tr-stN frm bl (jmp J r1) sk cn 0 nc e₁ m₁) (tr-1 {σ₃} (λ _ → tt))))

