-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Exchange.CaseKit (was `VXchgCase`, T4b) — plan 0.159 R2b (D505, D621, D726): the cases of
-- `VCode.Sim.Exchange.NullNil`'s EXCHANGE OF A NULL-NIL NODE (`StepI.i-xchg`, `muLay F ≡ lay-null`). The lowering
-- (`VCode.Compile.Lower.xchgL lay-null`) reads the node's old layer out (`muOut … true`:
-- a join; a cons node's cell freed), then builds the new node from the
-- carried layer (`muIn`: a join; a cons layer a fresh cell). The image keeps
-- the node's id `i` (`Xchg`: no event); its place moves to the new node's
-- (`ext θ i 0`: no cell, `ext θ i nx`: the counter's block). Every other
-- value of the configuration and of the frames is held off `i` (the image
-- counts `i` once, at the top: `Oth i ≡ 0`), so off the old cell, at its
-- old place, and below the counter.
--
-- 1. the machine runs (a null node's read, a null-nil node's construction),
--    over any continuation: `VCode.Sim.Exchange.Runs`, `VCode.Sim.Exchange.BuildNode`;
-- 2. the values carried across a heap freed, grown, written;
-- 3. the four cases (old nil/cons × new nil/cons); step₀'s case.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List using (List; []; _∷_; length)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Sim.Exchange.CaseKit
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; μt; LF∙; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; minr; wsz; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; OwnR; envR≤)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-less; inj-keep)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext; ext-yes; ext-no; size-self; size-miss)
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
import Once.LinCore.VCode.Sim.Exchange.Runs
import Once.LinCore.VCode.Sim.Exchange.BuildNode
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Exchange

private
  rearr : ∀ o c d R → (o + (c + d)) + R ≡ c + ((o + d) + R)
  rearr = solve-∀

  sep′ : ∀ {c x} → c + x ≤ 1 → 1 ≤ c → x ≡ 0
  sep′ {zero}  _        ()
  sep′ {suc c} (s≤s le) _ = Data.Nat.Properties.m+n≡0⇒n≡0 c (Data.Nat.Properties.n≤0⇒n≡0 le)

  zpos : ∀ {x} → x ≡ 0 → 1 ≤ x → ⊥
  zpos refl ()

module XK {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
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

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  open Once.LinCore.VCode.Sim.Exchange.Runs.XR fmt ans bw {FS} ds f ldConst fr wordOf P
    using (module H; Agr; agr-trans; agr-down; gets-agr; envN-agr; stkN-agr; outNil; outCons)
  open Once.LinCore.VCode.Sim.Exchange.BuildNode.XI fmt ans bw {FS} ds f ldConst fr wordOf P using (inNil; inCons)
  open H using (up-fresh; hd-word; one-name)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open Once.LinCore.VCode.Trace.Exchange.XT fmt bw {FS} ldConst fr P U ncty using (tr-plus)

  ----------------------------------------------------------------------
  -- 2. ★ THE VALUES CARRIED ACROSS: held off `i`, below the counter
  ----------------------------------------------------------------------

  Good : Id → (Id → ℕ) → ∀ {A} → MV A → Set
  Good i h u = (∀ x → 1 ≤ cnt u x → ¬ x ≡ i) × (∀ x → 1 ≤ cnt u x → 1 ≤ h x)

  private
    twice : ∀ {a} → 1 ≤ a → 1 + a ≤ 1 → ⊥
    twice (s≤s z≤n) (s≤s ())

  -- ★ every value but the top held off the top's `i` (the image counts `i` once)
  goods : ∀ {Es S U′} (es : Slots Es) {A} (top : MV A) (os : Stk S) (r : Ret U′ T₀) {n h} (i : Id)
        → InvH (es ∥ (top ∷ˢ os)) r n h → 1 ≤ cnt top i
        → AllE (Good i h) es × AllS (Good i h) os × AllR (Good i h) r
  goods es top os r {h = h} i inv one = allE-map gd es WE , allS-map gd os WS , allR-map gd r WR
    where
      Oth : (Id → ℕ)
      Oth x = (own es x + held os x) + OwnR r x
      hx : ∀ x → h x ≡ cnt top x + Oth x
      hx x = trans (InvH.i-exact inv x) (rearr (own es x) (cnt top x) (held os x) (OwnR r x))
      Othi : Oth i ≡ 0
      Othi = sep′ (subst (_≤ 1) (hx i) (InvH.i-le1 inv i)) one
      oh : ∀ x → Oth x ≤ h x
      oh x = subst (Oth x ≤_) (sym (hx x)) (Data.Nat.Properties.m≤n+m (Oth x) (cnt top x))
      WE = Wi.withinE Oth es (InvH.i-sees inv)
             (λ x → Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-mono-≤ (Data.Nat.Properties.m≤m+n (own es x) (held os x)) (envR≤ r x)) Data.Nat.Properties.≤-refl)
      WS = Wi.withinS Oth os (λ x → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (held os x) (own es x)) (Data.Nat.Properties.m≤m+n (own es x + held os x) (OwnR r x)))
      WR = Wi.withinR Oth r (InvH.i-seesR inv) (λ x → Data.Nat.Properties.m≤n+m (OwnR r x) (own es x + held os x))
      gd : ∀ {A} (u : MV A) → Wi.WithinV Oth u → Good i h u
      gd u wo = (λ x p q → zpos Othi (subst (λ z → 1 ≤ Oth z) q (wo x p))) , (λ x p → Data.Nat.Properties.≤-trans (wo x p) (oh x))

  -- the top node's layer: held off its own id
  goodTop : ∀ {F₁} (i : Id) {u : MV (LF∙ F₁ (μt F₁))} {h : (Id → ℕ)} → (∀ x → cnt (mmu {F = F₁} i u) x ≤ h x) → h i ≤ 1 → Good i h u
  goodTop i {u} {h} vh le =
      (λ x p q → twice (subst (λ z → 1 ≤ cnt u z) q p) (subst (λ d → d + cnt u i ≤ 1) (δ-same i) (Data.Nat.Properties.≤-trans (vh i) le)))
    , (λ x p → Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans p (Data.Nat.Properties.m≤n+m (cnt u x) (δ i x))) (vh x))

  -- a heap and an allocator as they were (nothing freed)
  frmEq : ∀ {H H′ : HeapLocation → Maybe W} {al al′ : AllocState {FS}} → H′ ≡ H → al′ ≡ al → Frm H H′ al al′ []
  frmEq eh ea = record
    { h-miss = λ hl _ → cong (λ Hh → Hh hl) eh
    ; a-size = λ x → cong (λ a → AllocState.block-size a x) ea
    ; a-next = cong AllocState.next-heap-ref ea
    ; a-free = λ x _ → cong (λ a → AllocState.freed a x) ea }

  growId : ∀ {al : AllocState {FS}} → Grow al al
  growId = record { g-next = Data.Nat.Properties.≤-refl ; g-size = λ _ _ → refl ; g-free = λ _ _ → refl }

  growAlloc : ∀ (m : Mem) k → Grow (Mem.alloc m) (Mem.alloc (allocM m k))
  growAlloc m k = record
    { g-next = Data.Nat.Properties.n≤1+n (AllocState.next-heap-ref (Mem.alloc m))
    ; g-size = λ x lt → size-miss k (AllocState.next-heap-ref (Mem.alloc m)) (AllocState.block-size (Mem.alloc m)) x (Data.Nat.Properties.<⇒≢ lt)
    ; g-free = λ x _ → refl }

  -- ★ the carried values: off the freed block, at their old place, off the new block
  module XT {θ θ′ : Id → ℕ} {i : Id} {h : (Id → ℕ)} {H H₁ H₂ : HeapLocation → Maybe W} {al al₁ al₂ al₃ : AllocState {FS}} {L₁ L₂ : List ℕ}
           (fm1 : Frm H H₁ al al₁ L₁) (gr : Grow al₁ al₂) (fm2 : Frm H₁ H₂ al₂ al₃ L₂)
           (O1 : ∀ {A} (u : MV A) → Good i h u → Off θ u L₁) (AG : ∀ {A} (u : MV A) → Good i h u → Agree θ θ′ u)
           (O2 : ∀ {A} (u : MV A) → Good i h u → Off θ′ u L₂) where
    vvT : ∀ {A} {u : MV A} {ws} → Good i h u → VV (θ , H , al) u ws → VV (θ′ , H₂ , al₃) u ws
    vvT {u = u} g vv = vv-frame fm2 (O2 u g) (vv-grow gr (AG u g) (vv-frame fm1 (O1 u g) vv))

    envT : ∀ {e Es} (ns : All (λ _ → Nm) Es) (es : Slots Es) → AllE (Good i h) es → EnvN (θ , H , al) e ns es → EnvN (θ′ , H₂ , al₃) e ns es
    envT ns es G pe = envN-frame fm2 ns es (allE-map O2 es G) (envN-grow gr ns es (allE-map AG es G) (envN-frame fm1 ns es (allE-map O1 es G) pe))

    stkT : ∀ {e S} (ns : All (λ _ → Nm) S) (os : Stk S) → AllS (Good i h) os → StkN (θ , H , al) e ns os → StkN (θ′ , H₂ , al₃) e ns os
    stkT ns os G po = stkN-frame fm2 ns os (allS-map O2 os G) (stkN-grow gr ns os (allS-map AG os G) (stkN-frame fm1 ns os (allS-map O1 os G) po))

    krT : ∀ {Fρ U′} {κ : Kont U′} {r : Ret U′ T₀} {sk} → AllR (Good i h) r → KR (θ , H , al) Fρ κ r sk → KR (θ′ , H₂ , al₃) Fρ κ r sk
    krT {r = r} G kr = kr-frame fm2 (allR-map O2 r G) (kr-grow gr (allR-map AG r G) (kr-frame fm1 (allR-map O1 r G) kr))

  -- the placements' conditions
  offOld : ∀ {θ : Id → ℕ} {i h} → Inj θ h → 1 ≤ h i → ∀ {A} (u : MV A) → Good i h u → Off θ u (θ i ∷ [])
  offOld inj hi u g x p pos = (λ q → proj₁ g x p (inj x _ (proj₂ g x p) hi pos q)) ∷ []

  agOf : ∀ {θ : Id → ℕ} {i h} X → ∀ {A} (u : MV A) → Good i h u → Agree θ (ext θ i X) u
  agOf {θ} {i} X u g x p = ext-no θ i X x (proj₁ g x p)

  offNew : ∀ {θ : Id → ℕ} {i h} nx → Fresh θ nx h → ∀ {A} (u : MV A) → Good i h u → Off (ext θ i nx) u (nx ∷ [])
  offNew {θ} {i} nx FH u g x p pos =
    (λ q → Data.Nat.Properties.<-irrefl (trans (sym ag) q) (FH x (proj₂ g x p) (subst (1 ≤_) ag pos))) ∷ []
    where ag = ext-no θ i nx x (proj₁ g x p)

  ----------------------------------------------------------------------
  -- 3. ★ THE FOUR CASES (the old node nil or cons, the new one nil or cons)
  ----------------------------------------------------------------------

  -- what the exchange's step gives: the relation at the image's next point, the moved placement
  -- one-to-one on what the image holds (the same counts: the exchange keeps `i`)
  XRes : ∀ {sh U′} (c : Codeᴵ sh U′) (r : Ret U′ T₀) (m : Cfg sh) (n : ℕ) (σ : VState) (h : (Id → ℕ)) → Set
  XRes c r m n σ h = Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
                      × Σ (VRelated c r m n σ′) (λ W → Inj (VRelated.v-θ W) h)
                      × logOf σ′ ≡ logOf σ × FrameOK σ′ × Tr N σ

  module XC {G : LF} {Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ S) U′} {r : Ret U′ T₀}
            {es : Slots Es} {os : Stk S} {i : Id} {n : ℕ} {σ : VState} {θ : Id → ℕ} {F : St} {h : (Id → ℕ)}
            (ρ : Root F) (en : All (λ _ → Nm) Es) (np nl : Nm) (nr : All (λ _ → Nm) S) (ec : CIn c) {kk : Kont U′} (kg : KG kk) (σL : St)
            (fi : Fin σL (proj₂ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true (hd np)
                     (λ old σ₁ → muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) nl (λ p′ σ₂ → lowC (en ∥ₙ (p′ ∷ old ∷ nr)) c ec kk σ₂) σ₁) σL)) F)
            (hc : VState.code σ ≡ proj₁ (muOut lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) true (hd np)
                     (λ old σ₁ → muIn lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))) nl (λ p′ σ₂ → lowC (en ∥ₙ (p′ ∷ old ∷ nr)) c ec kk σ₂) σ₁) σL))
            (hb : VState.blocks σ ≡ St.blks F) (hf : VState.frame σ ≡ fr (rootFun ρ))
            (pe : EnvN (rdOf θ σ) (VState.env σ) en es) (pr : StkN (rdOf θ σ) (VState.env σ) nr os)
            (be : BelowA (St.fresh σL) en) (bp : Below (St.fresh σL) np) (bl : Below (St.fresh σL) nl) (br : BelowA (St.fresh σL) nr)
            (kr : KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ)) (ru : LocState.halted (Mem.loc (VState.vmem σ)) ≡ false)
            (inj : Inj θ h) (fok : FrameOK σ)
            (GE : AllE (Good i h) es) (GS : AllS (Good i h) os) (GR : AllR (Good i h) r)
            (FH : Fresh θ (AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))) h) (hi : 1 ≤ h i) where
    w′ : ℕ
    w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
    w : ℕ
    w = suc w′
    K : ℕ
    K = cellW lay-null w
    cL : ℕ
    cL = St.fresh σL
    frm = VState.frame σ
    bl₀ = VState.blocks σ
    sk = VState.stack σ
    e : Env
    e = VState.env σ
    m : Mem
    m = VState.vmem σ
    H = LocState.heapMem (Mem.loc m)
    al = Mem.alloc m

    kI : Nm → Nm → St → VCode ℕ × St
    kI old p′ σ₂ = lowC (en ∥ₙ (p′ ∷ old ∷ nr)) c ec kk σ₂

    kO : Nm → St → VCode ℕ × St
    kO old σ₁ = muIn lay-null w nl (kI old) σ₁

    kIg : ∀ old → KGN (kI old)
    kIg old p′ σ₂ = lowC-g (en ∥ₙ (p′ ∷ old ∷ nr)) c ec kg σ₂

    kOg : KGN kO
    kOg old σ₁ = muIn-g lay-null w nl {kk = kI old} (kIg old) σ₁

    js : Nm
    js = proj₁ (freshV w cL)

    σ₀ : VState
    σ₀ = vstate frm bl₀ (proj₁ (muOut lay-null w true (hd np) kO σL)) e m sk

    eqσ : σ ≡ σ₀
    eqσ = cong (λ cd → record σ { code = cd }) hc

    less : ∀ x → h x ≤ h x + δ i x
    less x = Data.Nat.Properties.m≤m+n (h x) (δ i x)

    -- the frames (`FrameOK`) over the allocator alone: the current function's, the saved ones
    FOKa : AllocState {FS} → Set
    FOKa a = Ctr a × AllocState.frame-slots a ≡ frm × SavedOK (AllocState.saved-frames a) sk

    -- ★ the exchange's end: the new node at the inner join's name, the old layer at the outer's
    finish : ∀ {a v : MV (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)))} (σJ : St) → proj₂ (freshV w cL) ≤ St.fresh σJ
           → ∀ N₁ e₁ m₁ → stepsS P N₁ σ₀ ≡ vstate frm bl₀ (proj₁ (kO js σJ)) e₁ m₁ sk → Agr e₁ e cL
           → (σJ′ : St) → (fJ′ : Fin σJ′ (proj₂ (kI js (proj₁ (freshV 1 (St.fresh σJ))) σJ′)) F) → suc (St.fresh σJ) ≤ St.fresh σJ′
           → ∀ N₂ e₂ m₂ → stepsS P N₂ (vstate frm bl₀ (proj₁ (kO js σJ)) e₁ m₁ sk)
                           ≡ vstate frm bl₀ (proj₁ (kI js (proj₁ (freshV 1 (St.fresh σJ))) σJ′)) e₂ m₂ sk
           → Agr e₂ e₁ (St.fresh σJ)
           → (θ′ : Id → ℕ) → ∀ {wsN wsO}
           → gets e₂ (proj₁ (freshV 1 (St.fresh σJ))) ≡ just wsN → VV (θ′ , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) (mmu i a) wsN
           → gets e₁ js ≡ just wsO → VV (θ′ , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) v wsO
           → (∀ {e′} → EnvN (θ , H , al) e′ en es → EnvN (θ′ , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) e′ en es)
           → (∀ {e′} → StkN (θ , H , al) e′ nr os → StkN (θ′ , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) e′ nr os)
           → KR (θ′ , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) (F , ρ) kk r sk
           → Inj θ′ h → LocState.halted (Mem.loc m₂) ≡ false
           → LocState.ev-log (Mem.loc m₂) ≡ LocState.ev-log (Mem.loc m)
           → FOKa (Mem.alloc m₂)
           → Tr N₁ σ₀ → Tr N₂ (vstate frm bl₀ (proj₁ (kO js σJ)) e₁ m₁ sk)
           → XRes c r (es ∥ mmu i a ∷ˢ v ∷ˢ os) n σ h
    finish {a} {v} σJ bJ N₁ e₁ m₁ EQ₁ A₁ σJ′ fJ′ bJ′ N₂ e₂ m₂ EQ₂ A₂ θ′ {wsN} {wsO} gN vN gO vO envX stkX kr′ IJ h₂ lg FO T₁ T₂ =
      N₁ + N₂ , σ′ , EQ , (Wf , IJ) , lg , FO , tr-plus {N₁} {N₂} (trans (cong (stepsS P N₁) eqσ) EQ₁) (subst (Tr N₁) (sym eqσ) T₁) T₂
      where
        c₀ = St.fresh σJ
        js′ = proj₁ (freshV 1 c₀)
        L′ : VLow F c
        L′ = vlow (en ∥ₙ (js′ ∷ js ∷ nr)) ec kk kg σJ′ fJ′
        σ′ = vstate frm bl₀ (codeOf F L′) e₂ m₂ sk
        EQ : stepsS P (N₁ + N₂) σ ≡ σ′
        EQ = trans (cong (stepsS P (N₁ + N₂)) eqσ) (trans (steps-+ N₁ N₂ σ₀) (trans (cong (stepsS P N₂) EQ₁) EQ₂))
        cJ : cL ≤ c₀
        cJ = Data.Nat.Properties.≤-trans (up-fresh w cL) bJ
        c₀≤ : c₀ ≤ St.fresh σJ′
        c₀≤ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n c₀) bJ′
        cL≤ : cL ≤ St.fresh σJ′
        cL≤ = Data.Nat.Properties.≤-trans cJ c₀≤
        A : Agr e₂ e cL
        A = agr-trans (agr-down A₂ cJ) A₁
        bjs : Below c₀ js
        bjs = below-up js (freshV-below w cL) bJ
        gO₂ : gets e₂ js ≡ just wsO
        gO₂ = trans (gets-agr js A₂ bjs) gO
        cfgR : CfgN (θ′ , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) e₂ (en ∥ₙ (js′ ∷ js ∷ nr)) (es ∥ mmu i a ∷ˢ v ∷ˢ os)
        cfgR = envX (envN-agr en es A be pe) , ((wsN , gN , vN) , ((wsO , gO₂ , vO) , stkX (stkN-agr nr os A br pr)))
        Wf : VRelated c r (es ∥ mmu i a ∷ˢ v ∷ˢ os) n σ′
        Wf = record
          { v-θ    = θ′
          ; v-pt   = vp-low ρ L′
          ; v-here = refl , hb , hf , cfgR
                   , ( belowA-up en be cL≤
                     , (below-up js′ (freshV-below 1 c₀) bJ′ , (below-up js bjs c₀≤ , belowA-up nr br cL≤)) )
          ; v-kr   = kr′
          ; v-run  = h₂ }

    -- kept by an allocator as it was
    eqOK : ∀ {a a′ : AllocState {FS}} → a′ ≡ a → FOKa a → FOKa a′
    eqOK E F = subst FOKa (sym E) F

    -- kept by a free below the counter
    freeOK : ∀ {H′ : HeapLocation → Maybe W} {a′ : AllocState {FS}} → Frm H H′ al a′ (θ i ∷ []) → LiveB al (θ i) K
           → AllocState.frame-slots a′ ≡ AllocState.frame-slots al → AllocState.saved-frames a′ ≡ AllocState.saved-frames al
           → FOKa a′
    freeOK fm lb SL SV =
        ( subst (1 ≤_) (sym (Frm.a-next fm)) (proj₁ (proj₁ fok))
        , λ x le → trans (Frm.a-free fm x ((λ q → Data.Nat.Properties.<-irrefl (sym q)
                                              (Data.Nat.Properties.<-≤-trans (proj₁ (proj₂ (proj₂ lb))) (subst (_≤ x) (Frm.a-next fm) le))) ∷ []))
                         (proj₂ (proj₁ fok) x (subst (_≤ x) (Frm.a-next fm) le)) )
      , trans SL (proj₁ (proj₂ fok)) , subst (λ q → SavedOK q sk) (sym SV) (proj₂ (proj₂ fok))

    -- after an allocation (`VCode.Sim.Step.NodeIn`'s)
    allocOK : ∀ (m₁ m₂ : Mem) → FOKa (Mem.alloc m₁) → Mem.alloc m₂ ≡ Mem.alloc (allocM m₁ K) → FOKa (Mem.alloc m₂)
    allocOK m₁ m₂ FO₁ ALL =
      eqOK ALL
        ( (s≤s z≤n , λ x le → proj₂ (proj₁ FO₁) x (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n (AllocState.next-heap-ref (Mem.alloc m₁))) le))
        , proj₁ (proj₂ FO₁) , proj₂ (proj₂ FO₁))

    -- a fresh cell's block, live
    liveNew : ∀ (m₁ m₂ : Mem) → FOKa (Mem.alloc m₁) → Mem.alloc m₂ ≡ Mem.alloc (allocM m₁ K)
            → LiveB (Mem.alloc m₂) (AllocState.next-heap-ref (Mem.alloc m₁)) K
    liveNew m₁ m₂ FO₁ ALL =
      subst (λ a → LiveB a (AllocState.next-heap-ref (Mem.alloc m₁)) K) (sym ALL)
        ( proj₂ (proj₁ FO₁) _ Data.Nat.Properties.≤-refl
        , size-self K (AllocState.next-heap-ref (Mem.alloc m₁)) (AllocState.block-size (Mem.alloc m₁))
        , Data.Nat.Properties.n<1+n _ , proj₁ (proj₁ FO₁) )

    frmIn : ∀ {m₁ m₂ : Mem} → Mem.alloc m₂ ≡ Mem.alloc (allocM m₁ K)
          → (∀ hl → ¬ ref-of {FS} hl ≡ AllocState.next-heap-ref (Mem.alloc m₁) → LocState.heapMem (Mem.loc m₂) hl ≡ LocState.heapMem (Mem.loc m₁) hl)
          → Frm (LocState.heapMem (Mem.loc m₁)) (LocState.heapMem (Mem.loc m₂)) (Mem.alloc (allocM m₁ K)) (Mem.alloc m₂) (AllocState.next-heap-ref (Mem.alloc m₁) ∷ [])
    frmIn ALL HM = record
      { h-miss = λ hl q → HM hl (Data.List.Relation.Unary.All.head q)
      ; a-size = λ x → cong (λ a → AllocState.block-size a x) ALL
      ; a-next = cong AllocState.next-heap-ref ALL
      ; a-free = λ x _ → cong (λ a → AllocState.freed a x) ALL }

    -- the new node's cell, at its new place
    consNode : ∀ {m₂ : Mem} {q : MV (LF∙ G (μt (Kone ⊕f G)))} {wq} nx → VV (ext θ i nx , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) q wq
             → At (LocState.heapMem (Mem.loc m₂)) (0 , nx) 0 (ordW wq) → LiveB (Mem.alloc m₂) nx K
             → VV (ext θ i nx , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) (mmu {F = Kone ⊕f G} i (minr {A = One} q)) (cellPtr (0 , nx) ∷ [])
    consNode {m₂} {q} {wq} nx vq at lb =
      subst (λ y → VV (ext θ i nx , LocState.heapMem (Mem.loc m₂) , Mem.alloc m₂) (mmu {F = Kone ⊕f G} i (minr {A = One} q)) (cellPtr (0 , y) ∷ [])) θi
        (vcons vq (subst (λ y → At (LocState.heapMem (Mem.loc m₂)) (0 , y) 0 (ordW wq)) (sym θi) at)
                  (subst (λ y → LiveB (Mem.alloc m₂) y K) (sym θi) lb))
      where θi = ext-yes θ i nx

    -- the old layer, a cons node's
    consLayer : ∀ {rd} {p : MV (LF∙ G (μt (Kone ⊕f G)))} {wp} → VV rd p wp → VV rd (minr {A = One} p) (SV-Tag consTag ∷ wp)
    consLayer {rd} {p} {wp} vp =
      subst (λ z → VV rd (minr {A = One} p) (SV-Tag consTag ∷ z)) (Data.List.Properties.++-identityʳ wp)
            (vinr {pad = []} vp (trans (Data.List.Properties.length-++ wp) (trans (Data.Nat.Properties.+-identityʳ (length wp)) (vv-len vp))))
