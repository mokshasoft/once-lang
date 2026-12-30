-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.ListCopyRebuild (was `VLandCopyR`, T4b) — plan 0.159 R2b (D740): ★ A LIST COPY LANDED,
-- FROM ITS END FACTS. Whatever the run (the null list's three steps, or
-- the entry and the loop), the copy step lands when the run reaches the
-- continuation's code with: the old names kept, `x` the copy's word, the
-- copy related at a placement agreeing with the old one on what is held,
-- one-to-one on what the copy's trace leaves held; the heap moved only at
-- the run's new blocks (the counter's, from the old counter on), the
-- allocator grown, its frames, saved frames and log as they were.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; <⇒≢; m≤n+m; <-≤-trans; +-suc)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (true; false)
open import Data.Unit.Base using (tt)
open import Function.Base using (case_of_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Sim.Land.ListCopyRebuild
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; Kone; _⊕f_; LoopL; copyPick)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; StepsI; isLoop; loops)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; inv-stepH; InvH)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; vw; ln; []ᵉ; []ˢ; Cfg)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone; copy; Id)
open import Once.LinCore.Events.Semantics fmt ans bw using (play; ios; ios-copy; Heap)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-less; invH-unique; HFree; HFreeR)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Trace.Residue

------------------------------------------------------------------------
-- the run's new blocks: a range from the old counter
------------------------------------------------------------------------

rng : ℕ → ℕ → List ℕ
rng a zero    = []
rng a (suc k) = a ∷ rng (suc a) k

rng-ge : ∀ a k → All (a ≤_) (rng a k)
rng-ge a zero    = []
rng-ge a (suc k) = ≤-refl ∷ Data.List.Relation.Unary.All.map (λ p → ≤-trans (Data.Nat.Properties.n≤1+n a) p) (rng-ge (suc a) k)

rng-out : ∀ a k y → All (λ b → ¬ y ≡ b) (rng a k) → (y < a) ⊎ (k + a ≤ y)
rng-out a zero    y _        = go (Data.Nat.Properties.<-cmp y a)
  where
    open import Relation.Binary.Definitions using (tri<; tri≈; tri>)
    go : _ → (y < a) ⊎ (0 + a ≤ y)
    go (tri< lt _ _) = inj₁ lt
    go (tri≈ _ e _)  = inj₂ (≤-reflexive (sym e))
    go (tri> _ _ gt) = inj₂ (Data.Nat.Properties.<⇒≤ gt)
rng-out a (suc k) y (ne ∷ nes) = go (rng-out (suc a) k y nes)
  where
    go : (y < suc a) ⊎ (k + suc a ≤ y) → (y < a) ⊎ (suc k + a ≤ y)
    go (inj₁ lt) = inj₁ (Data.Nat.Properties.≤∧≢⇒< (Data.Nat.Properties.≤-pred lt) ne)
    go (inj₂ le) = inj₂ (subst (_≤ y) (+-suc k a) le)

below-rng : ∀ a k y → y < a → All (λ b → ¬ y ≡ b) (rng a k)
below-rng a k y lt = Data.List.Relation.Unary.All.map (λ {b} le e → <⇒≢ (<-≤-trans lt le) e) (rng-ge a k)

module LR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Md U ncty using (Mode; lowM; lowM-g; okM)


  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; gets-cong; gets-∷⁺)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; belowA-up)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; allR-map)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (all-held; module Wi)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)

  hpM : Mem → HeapLocation → Maybe W
  hpM m = LocState.heapMem (Mem.loc m)

  nxOf : Mem → ℕ
  nxOf m = AllocState.next-heap-ref (Mem.alloc m)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  ----------------------------------------------------------------------
  -- names below the point's counter: their words kept
  ----------------------------------------------------------------------

  valN-keep : ∀ {rd A} {v : MV A} (e e′ : Env) c ns → (∀ k → k < c → e′ k ≡ e k) → Below c ns → ValN rd e ns v → ValN rd e′ ns v
  valN-keep e e′ c ns kp bl (w , g , p) = w , trans (gets-cong e e′ ns (Data.List.Relation.Unary.All.map (λ {k} lt → kp k lt) bl)) g , p

  envN-keep : ∀ {rd Es} (e e′ : Env) c (ns : All (λ _ → Nm) Es) (es : Slots Es) → (∀ k → k < c → e′ k ≡ e k)
            → BelowA c ns → EnvN rd e ns es → EnvN rd e′ ns es
  envN-keep e e′ c []       []ᵉ            kp _        _       = tt
  envN-keep e e′ c (n ∷ ns) (vw v es)      kp (b , bs) (p , q) = valN-keep e e′ c n kp b p , envN-keep e e′ c ns es kp bs q
  envN-keep e e′ c (n ∷ ns) (ln v x es) kp (b , bs) (p , q) = valN-keep e e′ c n kp b p , envN-keep e e′ c ns es kp bs q

  stkN-keep : ∀ {rd S} (e e′ : Env) c (ns : All (λ _ → Nm) S) (os : Stk S) → (∀ k → k < c → e′ k ≡ e k)
            → BelowA c ns → StkN rd e ns os → StkN rd e′ ns os
  stkN-keep e e′ c []       []ˢ        kp _        _       = tt
  stkN-keep e e′ c (n ∷ ns) (v ∷ˢ os)  kp (b , bs) (p , q) = valN-keep e e′ c n kp b p , stkN-keep e e′ c ns os kp bs q

  ----------------------------------------------------------------------
  -- ★ the end facts of a copy's run
  ----------------------------------------------------------------------

  record End (σ : VState) (θ : Id → ℕ) (h : Heap) {A} (v : MV A) (tr : List _) (cL x : ℕ) (cX : VCode ℕ) : Set where
    field
      N    : ℕ
      e′   : Env
      m′   : Mem
      eq   : stepsS P N σ ≡ vstate (VState.frame σ) (VState.blocks σ) cX e′ m′ (VState.stack σ)
      keep : ∀ k → k < cL → e′ k ≡ VState.env σ k
      θ′   : Id → ℕ
      wt′  : W
      ex   : e′ x ≡ just wt′
      vvc  : VV (θ′ , hpM m′ , Mem.alloc m′) v (wt′ ∷ [])
      -- (the blocks written, all fresh: the heap off them kept)
      al₁  : AllocState {FS}
      L    : List ℕ
      gr   : Grow (Mem.alloc (VState.vmem σ)) al₁
      fm   : Frm (hpM (VState.vmem σ)) (hpM m′) al₁ (Mem.alloc m′) L
      wrt  : All (nxOf (VState.vmem σ) ≤_) L
      sl   : AllocState.frame-slots (Mem.alloc m′) ≡ AllocState.frame-slots (Mem.alloc (VState.vmem σ))
      sv   : savedOf (Mem.alloc m′) ≡ savedOf (Mem.alloc (VState.vmem σ))
      ctr  : Ctr (Mem.alloc m′)
      hal  : LocState.halted (Mem.loc m′) ≡ false
      lg   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
      agθ  : ∀ i → 1 ≤ h i → θ′ i ≡ θ i
      ij   : Inj θ′ (play tr h)
      -- ★ (D744) the run's trace
      trc  : Tr N σ

  -- (a run writing only a range from the old counter: the heap off the range kept)
  frm-rng : ∀ {m m′ : Mem} K′ → nxOf m′ ≡ K′ + nxOf m
          → (∀ hl → ref-of {FS} hl < nxOf m → hpM m′ hl ≡ hpM m hl)
          → (∀ hl → nxOf m′ ≤ ref-of {FS} hl → hpM m′ hl ≡ hpM m hl)
          → Frm (hpM m) (hpM m′) (Mem.alloc m′) (Mem.alloc m′) (rng (nxOf m) K′)
  frm-rng {m} {m′} K′ nx′ lo hi = record { h-miss = hmiss ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }
    where
      hmiss : ∀ hl → All (λ b → ¬ ref-of {FS} hl ≡ b) (rng (nxOf m) K′) → hpM m′ hl ≡ hpM m hl
      hmiss hl ne = go (rng-out (nxOf m) K′ (ref-of {FS} hl) ne)
        where
          go : (ref-of {FS} hl < nxOf m) ⊎ (K′ + nxOf m ≤ ref-of {FS} hl) → hpM m′ hl ≡ hpM m hl
          go (inj₁ lt) = lo hl lt
          go (inj₂ le) = hi hl (subst (_≤ ref-of {FS} hl) (sym nx′) le)

  ----------------------------------------------------------------------
  -- ★ the copy step lands
  ----------------------------------------------------------------------

  -- ★ (plan 0.159 tree T4) whatever image steps reach the copy: a first step `st`, then a path (the lcopy's
  -- none; a null-tested call's, the copy block's run and its return), io-free and entering no loop
  rebuildBy : ∀ {G Es S U′ sh₁ U₁ sh₀ U₀} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
              {t : MV (μt (Kone ⊕f G))} {es′ : Slots Es} {os : Stk S} {n h} {σ : VState} {F} {θ} {k₀}
              {c₀ : Codeᴵ sh₀ U₀} {r₀ : Ret U₀ T₀} {m₀ : Cfg sh₀} {t₀} {c′ : Codeᴵ sh₁ U₁} {r′ : Ret U₁ T₀} {m′ n′ mt}
              {v : MV (μt (Kone ⊕f G))} {tr nv}
          → (stI : StepI c₀ r₀ m₀ n t₀ c′ r′ m′ n′) (path : StepsI c′ r′ m′ n′ mt k r (vw t es′ ∥ v ∷ˢ os) nv)
          → ios t₀ ≡ [] → ios mt ≡ [] → isLoop stI ≡ 0 → loops path ≡ 0
          → (∀ {h′} → InvH (vw t es′ ∥ v ∷ˢ os) r nv h′ → ∀ i → h′ i ≤ play tr h i)
          → (ρ : Root F)
          → (na : Nm) (en : All (λ _ → Nm) Es) (o : Nm) (ns₀ : All (λ _ → Nm) S) (ec : CIn k) (K : Mode U′) (ok : okM K k ≡ true)
          → (cL x : ℕ) (σX : St) (finX : Fin σX (proj₂ (lowM ((na ∷ en) ∥ₙ ((x ∷ []) ∷ ns₀)) k ec K σX)) F)
          → cL ≤ St.fresh σX → x < St.fresh σX
          → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
          → (cfg : CfgN (rdOf θ σ) (VState.env σ) ((na ∷ en) ∥ₙ (o ∷ ns₀)) (vw t es′ ∥ mone ∷ˢ os))
          → Below cL na → BelowA cL en → BelowA cL ns₀
          → KR (rdOf θ σ) (F , ρ) K r (VState.stack σ)
          → InvI (vw t es′ ∥ mone ∷ˢ os) r n h → Inj θ h → FrameOK σ
          → HFree k → HFreeR r
          → End σ θ h v tr cL x (proj₁ (lowM ((na ∷ en) ∥ₙ ((x ∷ []) ∷ ns₀)) k ec K σX))
          → Land stI σ k₀
  rebuildBy {G} {Es} {k = k} {r} {t} {es′} {os} {n} {h} {σ} {F} {θ} {k₀} {t₀ = t₀} {v = v} {tr} {nv} stI path io₀ nio il lz hfin
          ρ na en o ns₀ ec K ok cL x σX finX cX≤ xlt hb hf cfg bn be bo kr inv inj fok hfk hfr E =
    case moved (End.eq E) WR of λ where
      (W′ , θW′) →
        land (End.N E) (loops path + k₀) path nio
          (base W′ hfk
             (λ {h′} inv′ → subst (λ z → Inj z h′) (sym θW′) (inj-less (End.ij E) (hfin inv′)))
             hfr (subst FrameOK (sym (End.eq E)) FO))
          refl LOG (subst (λ z → z + (loops path + k₀) ≤ _) (sym il) (subst (λ z → z + k₀ ≤ _) (sym lz) (m≤n+m k₀ _))) (End.trc E)
    where
      m  = VState.vmem σ
      e  = VState.env σ
      H  = hpM m
      al = Mem.alloc m
      nx = nxOf m
      θ′ = End.θ′ E
      m′ = End.m′ E
      e′ = End.e′ E
      H′ = hpM m′
      al′ = Mem.alloc m′
      Lb = End.L E
      invh = InvI.i-h inv
      FH : Fresh θ nx h
      FH = fresh-held {nm = (na ∷ en) ∥ₙ (o ∷ ns₀)} cfg kr invh
      HD = all-held (vw t es′) (mone ∷ˢ os) r invh
      HE = proj₁ HD
      HS = proj₂ (proj₁ (proj₂ HD))
      HR = proj₂ (proj₂ HD)
      AGw : ∀ {A} (u : MV A) → Wi.WithinV h u → Agree θ θ′ u
      AGw u wi i p = End.agθ E i (wi i p)
      OFw : ∀ {A} (u : MV A) → Wi.WithinV h u → Off θ′ u Lb
      OFw u wi i p pos =
        Data.List.Relation.Unary.All.map
          (λ le e′ → <⇒≢ (<-≤-trans (subst (_< nx) (sym (End.agθ E i (wi i p))) (FH i (wi i p) (subst (1 ≤_) (End.agθ E i (wi i p)) pos))) le) e′)
          (End.wrt E)
      fm = End.fm E
      gr = End.gr E
      cX = proj₁ (lowM ((na ∷ en) ∥ₙ ((x ∷ []) ∷ ns₀)) k ec K σX)
      σ′ = vstate (VState.frame σ) (VState.blocks σ) cX e′ m′ (VState.stack σ)
      L′ : VLow F k
      L′ = vlow ((na ∷ en) ∥ₙ ((x ∷ []) ∷ ns₀)) ec K ok σX finX
      kp = End.keep E
      pe₀ = proj₁ cfg
      po₀ = proj₂ (proj₂ cfg)
      top : ValN (rdOf θ′ σ′) e′ (x ∷ []) v
      top = End.wt′ E ∷ [] , gets-∷⁺ e′ x [] (End.ex E) refl , End.vvc E
      cfgR : CfgN (rdOf θ′ σ′) e′ ((na ∷ en) ∥ₙ ((x ∷ []) ∷ ns₀)) (vw t es′ ∥ v ∷ˢ os)
      cfgR = envN-frame fm (na ∷ en) (vw t es′) (allE-map OFw (vw t es′) HE)
               (envN-grow gr (na ∷ en) (vw t es′) (allE-map AGw (vw t es′) HE) (envN-keep e e′ cL (na ∷ en) (vw t es′) kp (bn , be) pe₀))
           , ( top
             , stkN-frame fm ns₀ os (allS-map OFw os HS)
                 (stkN-grow gr ns₀ os (allS-map AGw os HS) (stkN-keep e e′ cL ns₀ os kp bo po₀)) )
      WR : VRelated k r (vw t es′ ∥ v ∷ˢ os) nv σ′
      WR = record
        { v-θ    = θ′
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , cfgR
                 , ( (belowA-up {Ts = μt (Kone ⊕f G) ∷ Es} (na ∷ en) (bn , be) cX≤)
                   , ((xlt ∷ []) , belowA-up ns₀ bo cX≤) )
        ; v-kr   = kr-frame fm (allR-map OFw r HR) (kr-grow gr (allR-map AGw r HR) kr)
        ; v-run  = End.hal E }
      FO : FrameOK σ′
      FO = End.ctr E
         , trans (End.sl E) (proj₁ (proj₂ fok))
         , subst (λ z → SavedOK z (VState.stack σ)) (sym (End.sv E)) (proj₂ (proj₂ fok))
      LOG : logOf (stepsS P (End.N E) σ) ≡ logOf σ ++ Data.List.map ioEvent (ios t₀)
      LOG = trans (cong logOf (End.eq E))
              (trans (End.lg E)
                (sym (trans (cong (λ z → logOf σ ++ Data.List.map ioEvent z) io₀) (Data.List.Properties.++-identityʳ _))))

  -- ★ the copy step lands (the lcopy's one step)
  rebuild : ∀ {G Es S U′} {l : LoopL (Kone ⊕f G)} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
              {t : MV (μt (Kone ⊕f G))} {es′ : Slots Es} {os : Stk S} {n h} {σ : VState} {F} {θ} {k₀}
          → (q : copyPick (Kone ⊕f G) ≡ just l) (ρ : Root F)
          → (na : Nm) (en : All (λ _ → Nm) Es) (o : Nm) (ns₀ : All (λ _ → Nm) S) (ec : CIn k) (K : Mode U′) (ok : okM K k ≡ true)
          → (cL x : ℕ) (σX : St) (finX : Fin σX (proj₂ (lowM ((na ∷ en) ∥ₙ ((x ∷ []) ∷ ns₀)) k ec K σX)) F)
          → cL ≤ St.fresh σX → x < St.fresh σX
          → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
          → (cfg : CfgN (rdOf θ σ) (VState.env σ) ((na ∷ en) ∥ₙ (o ∷ ns₀)) (vw t es′ ∥ mone ∷ˢ os))
          → Below cL na → BelowA cL en → BelowA cL ns₀
          → KR (rdOf θ σ) (F , ρ) K r (VState.stack σ)
          → InvI (vw t es′ ∥ mone ∷ˢ os) r n h → Inj θ h → FrameOK σ
          → HFree k → HFreeR r
          → End σ θ h (proj₁ (copy t n)) (proj₂ (proj₂ (copy t n))) cL x (proj₁ (lowM ((na ∷ en) ∥ₙ ((x ∷ []) ∷ ns₀)) k ec K σX))
          → Land (StepI.i-lcopy {k = k} {r = r} {es = vw t es′} {os = os} {n = n} q) σ k₀
  rebuild {k = k} {r} {t} {es′} {os} {n} {h} q ρ na en o ns₀ ec K ok cL x σX finX cX≤ xlt hb hf cfg bn be bo kr inv inj fok hfk hfr E =
    rebuildBy stp done (ios-copy t n) refl refl refl
      (λ inv′ i → ≤-reflexive (invH-unique inv′ (proj₂ (inv-stepH stp (InvI.i-h inv))) i))
      ρ na en o ns₀ ec K ok cL x σX finX cX≤ xlt hb hf cfg bn be bo kr inv inj fok hfk hfr E
    where
      stp = StepI.i-lcopy {k = k} {r = r} {es = vw t es′} {os = os} {n = n} q
