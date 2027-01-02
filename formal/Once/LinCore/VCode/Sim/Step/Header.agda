-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.Header (was `VStepHdr`, T4b) — plan 0.159 R2b (D735): ★ A CELL WITH A HEADER
-- BUILT (`llam`, `llamω`, `llamωᶜ`, `lunf`) on the machine and in the base
-- relation. The lowering's `header` allocates the counter's block, writes
-- its own pointer, four code words and the payload (`VCode.Machine.BuildHeader.hdr-run`).
-- The image's cell takes the fresh id `j = (szc X , n)` (an unfold's
-- `(szν F S , n)`); the placement grows by `j ↦ next`, as for a node
-- (`VCode.Sim.Step.NodeIn`). The core (`hdr-core`) is the four prims' common part; each
-- prim adds its code words' facts (`vfn`, `vnu`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Function.Base using (case_of_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Label using (LabelId)

module Once.LinCore.VCode.Sim.Step.Header
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; _⊗t_; Gd; llam; Fn; Kd)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI; inv-stepH)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mfn; c1; szc; wsz; hdr; Id; alloc)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; ios; play)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; vst; valloc; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-less; invH-unique)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; lam-inv)
open import Once.LinCore.Lower fmt bw using (idx; tl)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext; ext-yes; ext-no; ext-inj; size-miss; size-self)
open import Once.LinCore.VCode.Machine.BuildHeader fmt ans bw using (codeSt; twoL; hdrPs; mk4)
import Once.LinCore.VCode.Machine.BuildHeader
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Straight

module SH {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (inCc; inFc; inO)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Pk U ncty using (plain-uf)
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf)
  open Md U ncty using (Mode)
  open Lowering U ncty using (seqI)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (Rd; VV; vfn; vv-len; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; gets-len; set-hit; sets-miss; freshV-ge; freshV-end)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; BelowA; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (allocM)
  open Once.LinCore.VCode.Machine.BuildHeader.H fmt ans bw {FS} U ncty wordOf ldConst fr P using (codeW; codeN; hdr-run; neN; geN)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; allR-map)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (all-held; module Wi)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree; vv-grow)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr)
  open Once.LinCore.VCode.Trace.Straight.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (Smp; tr-smp; all-++; all-stN; len-stN)

  -- a header's code words owe nothing
  all-codeSt : ∀ c o (ps : List (ℕ × LabelId)) → All Smp (codeSt c o ps)
  all-codeSt c o []             = []
  all-codeSt c o ((n , ℓ) ∷ ps) = tt ∷ tt ∷ all-codeSt c (suc o) ps

  len-codeSt : ∀ c o (ps : List (ℕ × LabelId)) → length (codeSt c o ps) ≡ twoL ps
  len-codeSt c o []             = refl
  len-codeSt c o ((n , ℓ) ∷ ps) = cong (λ q → suc (suc q)) (len-codeSt c (suc o) ps)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  nextOf : VState → ℕ
  nextOf σ = AllocState.next-heap-ref (Mem.alloc (VState.vmem σ))

  -- the machine after a header: the cell's name and the code words' names bound
  envH : VState → ℕ → List (ℕ × LabelId) → Env
  envH σ c ps = sets (VState.env σ) (c ∷ codeN ps) (cellPtr (0 , nextOf σ) ∷ codeW ps)

  stH : VState → VCode ℕ → ℕ → List (ℕ × LabelId) → Mem → VState
  stH σ cK c ps m′ = vstate (VState.frame σ) (VState.blocks σ) cK (envH σ c ps) m′ (VState.stack σ)

  rdH : (Id → ℕ) → Id → VState → Mem → Rd
  rdH θ j σ m′ = ext θ j (nextOf σ) , LocState.heapMem (Mem.loc m′) , Mem.alloc m′

  -- ★ what the header's run leaves: the machine, the held values' words under the grown placement, the cell
  record HdrOut (σ : VState) (cK : VCode ℕ) (θ : Id → ℕ) (j : Id) (h : Id → ℕ) (c K : ℕ) (ps : List (ℕ × LabelId))
                {Es S} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S) (es : Slots Es) (os : Stk S)
                {A} (a : MV A) (wa : List W) (Fρ : Σ St Root) {U′} (κ : Mode U′) (r : Ret U′ T₀) : Set where
    field
      N    : ℕ
      m′   : Mem
      EQ   : stepsS P N σ ≡ stH σ cK c ps m′
      gtop : gets (envH σ c ps) (c ∷ []) ≡ just (cellPtr (place (ext θ j (nextOf σ)) j) ∷ [])
      pE   : EnvN (rdH θ j σ m′) (envH σ c ps) en es
      pS   : StkN (rdH θ j σ m′) (envH σ c ps) ns₀ os
      pA   : VV (rdH θ j σ m′) a wa
      at   : At (LocState.heapMem (Mem.loc m′)) (place (ext θ j (nextOf σ)) j) 0
                (cellPtr (place (ext θ j (nextOf σ)) j) ∷ codeW ps ++ wa)
      lb   : LiveB (Mem.alloc m′) (ext θ j (nextOf σ) j) K
      kr   : KR (rdH θ j σ m′) Fρ κ r (VState.stack σ)
      hlt  : LocState.halted (Mem.loc m′) ≡ false
      lg   : LocState.ev-log (Mem.loc m′) ≡ logOf σ
      fh   : Fresh θ (nextOf σ) h
      fo   : FrameOK (stH σ cK c ps m′)
      -- ★ (D745) the run's residue: a stretch that owes nothing
      tr   : Tr N σ

  -- ★★ the core: the header run, the placement grown at the fresh id
  hdr-core : ∀ {σ : VState} {θ : Id → ℕ} {j : Id} {h} (cK : VCode ℕ) c K ps {Es S} (en : All (λ _ → Nm) Es) (ns₀ : All (λ _ → Nm) S)
               (es : Slots Es) (os : Stk S) {A} (a : MV A) na wa {Fρ U′} {κ : Mode U′} (r : Ret U′ T₀) {n}
           → VState.code σ ≡ seqI (valloc c K ∷ vst c 0 c ∷ codeSt c 1 ps ++ stN c (suc (length ps)) na) cK
           → EnvN (rdOf θ σ) (VState.env σ) en es → BelowA c en
           → gets (VState.env σ) na ≡ just wa → VV (rdOf θ σ) a wa → Below c na
           → StkN (rdOf θ σ) (VState.env σ) ns₀ os → BelowA c ns₀
           → All (λ p → c < proj₁ p) ps → suc (length ps + length na) ≤ K
           → KR (rdOf θ σ) Fρ κ r (VState.stack σ)
           → InvH (es ∥ (a ∷ˢ os)) r n h → h j ≡ 0 → FrameOK σ → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
           → HdrOut σ cK θ j h c K ps en ns₀ es os a wa Fρ κ r
  hdr-core {σ} {θ} {j} {h} cK c K ps en ns₀ es os a na wa r hc pe be ga pa bv po bo cps hK kr inv hj fok ru = record
    { N    = suc (suc (twoL ps + length na))
    ; m′   = m′
    ; EQ   = trans (cong (stepsS P (suc (suc (twoL ps + length na)))) eqσ) (proj₁ (proj₂ R))
    ; gtop = subst (λ y → gets e′ (c ∷ []) ≡ just (cellPtr (0 , y) ∷ [])) (sym θ′j)
               (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e′ [])) nothing)
                     (trans (sets-miss (set e c ptr) (codeN ps) (codeW ps) c (neN ps cps)) (set-hit e c ptr)))
    ; pE   = envN-sets c (c ∷ codeN ps) (ptr ∷ codeW ps) en es be ge
               (envN-frame fm en es (allE-map OFw es HE) (envN-grow gr en es (allE-map AGw es HE) pe))
    ; pS   = stkN-sets c (c ∷ codeN ps) (ptr ∷ codeW ps) ns₀ os bo ge
               (stkN-frame fm ns₀ os (allS-map OFw os HS) (stkN-grow gr ns₀ os (allS-map AGw os HS) po))
    ; pA   = vv-frame fm (OFw a Wa) (vv-grow gr (AGw a Wa) pa)
    ; at   = subst (λ y → At H′ (0 , y) 0 (cellPtr (0 , y) ∷ codeW ps ++ wa)) (sym θ′j) (proj₁ (proj₂ (proj₂ R)))
    ; lb   = subst (λ y → LiveB (Mem.alloc m′) y K) (sym θ′j) (subst (λ a′ → LiveB a′ nx K) (sym ALL) lb₁)
    ; kr   = kr-frame fm (allR-map OFw r HR) (kr-grow gr (allR-map AGw r HR) kr)
    ; hlt  = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
    ; lg   = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
    ; fh   = FH
    ; fo   = subst (λ a′ → Ctr a′ × AllocState.frame-slots a′ ≡ VState.frame σ × SavedOK (savedOf a′) (VState.stack σ)) (sym ALL)
               ( (s≤s z≤n , λ x le → proj₂ (proj₁ fok) x (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n nx) le))
               , proj₁ (proj₂ fok) , proj₂ (proj₂ fok))
    ; tr   = tr-smp (valloc c K ∷ vst c 0 c ∷ codeSt c 1 ps ++ stN c (suc (length ps)) na) cK σ hc
               (tt ∷ tt ∷ all-++ (all-codeSt c 1 ps) (all-stN c (suc (length ps)) na))
               (cong (λ q → suc (suc q)) (trans (Data.List.Properties.length-++ (codeSt c 1 ps))
                                                (cong₂ _+_ (len-codeSt c 1 ps) (len-stN c (suc (length ps)) na)))) }
    where
      e   = VState.env σ
      m   = VState.vmem σ
      H   = LocState.heapMem (Mem.loc m)
      al  = Mem.alloc m
      nx  = AllocState.next-heap-ref al
      θ′  = ext θ j nx
      ptr = cellPtr (0 , nx)
      e′  = envH σ c ps
      eqσ : σ ≡ vstate (VState.frame σ) (VState.blocks σ) (seqI (valloc c K ∷ vst c 0 c ∷ codeSt c 1 ps ++ stN c (suc (length ps)) na) cK) e m (VState.stack σ)
      eqσ = cong (λ cd → record σ { code = cd }) hc
      R   = hdr-run (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) c K ps na wa e m ga bv cps hK
                    (proj₂ (proj₁ fok) nx Data.Nat.Properties.≤-refl) ru
      m′  = proj₁ R
      H′  = LocState.heapMem (Mem.loc m′)
      al₁ = Mem.alloc (allocM m K)
      ALL : Mem.alloc m′ ≡ al₁
      ALL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))
      gr : Grow al al₁
      gr = record { g-next = Data.Nat.Properties.n≤1+n nx
                  ; g-size = λ x lt → size-miss K nx (AllocState.block-size al) x (Data.Nat.Properties.<⇒≢ lt)
                  ; g-free = λ x _ → refl }
      fm : Frm H H′ al₁ (Mem.alloc m′) (nx ∷ [])
      fm = record
        { h-miss = λ hl q → proj₁ (proj₂ (proj₂ (proj₂ R))) hl (Data.List.Relation.Unary.All.head q)
        ; a-size = λ x → cong (λ a′ → AllocState.block-size a′ x) ALL
        ; a-next = cong AllocState.next-heap-ref ALL
        ; a-free = λ x _ → cong (λ a′ → AllocState.freed a′ x) ALL }
      HD  = all-held es (a ∷ˢ os) r inv
      FH : Fresh θ nx h
      FH  = fresh-held {nm = en ∥ₙ (na ∷ ns₀)} (pe , ((wa , ga , pa) , po)) kr inv
      nj : ∀ i → 1 ≤ h i → ¬ i ≡ j
      nj i p q = Data.Nat.Properties.<⇒≢ (subst (1 ≤_) (cong h q) p) (sym hj)
      ag : ∀ i → 1 ≤ h i → θ′ i ≡ θ i
      ag i p = ext-no θ j nx i (nj i p)
      AGw : ∀ {A′} (w : MV A′) → Wi.WithinV h w → Agree θ θ′ w
      AGw w wi i p = ag i (wi i p)
      OFw : ∀ {A′} (w : MV A′) → Wi.WithinV h w → Off θ′ w (nx ∷ [])
      OFw w wi i p pos =
        (λ q → Data.Nat.Properties.<-irrefl (trans (sym (ag i (wi i p))) q) (FH i (wi i p) (subst (1 ≤_) (ag i (wi i p)) pos))) ∷ []
      HE  = proj₁ HD
      Wa  = proj₁ (proj₁ (proj₂ HD))
      HS  = proj₂ (proj₁ (proj₂ HD))
      HR  = proj₂ (proj₂ HD)
      ge  : All (c ≤_) (c ∷ codeN ps)
      ge  = Data.Nat.Properties.≤-refl ∷ geN ps cps
      θ′j = ext-yes θ j nx
      lb₁ : LiveB al₁ nx K
      lb₁ = proj₂ (proj₁ fok) nx Data.Nat.Properties.≤-refl
          , size-self K nx (AllocState.block-size al)
          , Data.Nat.Properties.n<1+n nx , proj₁ (proj₁ fok)

  -- the step's conclusion: the cell built at the fresh id `j`, the placement grown there
  Built : ∀ {sh′ U′} (k : Codeᴵ sh′ U′) (r : Ret U′ T₀) (m′ : Cfg sh′) (n′ : ℕ) (σ : VState) (θ : Id → ℕ) (j : Id) (h : Id → ℕ) → Set
  Built k r m′ n′ σ θ j h = Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
      × Σ (VRelated k r m′ n′ σ′) (λ W → VRelated.v-θ W ≡ ext θ j (nextOf σ))
      × Fresh θ (nextOf σ) h × logOf σ′ ≡ logOf σ × FrameOK σ′

  -- ★ (D745) the same with the run's residue
  BuiltT : ∀ {sh′ U′} (k : Codeᴵ sh′ U′) (r : Ret U′ T₀) (m′ : Cfg sh′) (n′ : ℕ) (σ : VState) (θ : Id → ℕ) (j : Id) (h : Id → ℕ) → Set
  BuiltT k r m′ n′ σ θ j h = Σ ℕ λ N → Σ VState λ σ′ → (stepsS P N σ ≡ σ′)
      × Σ (VRelated k r m′ n′ σ′) (λ W → VRelated.v-θ W ≡ ext θ j (nextOf σ))
      × Fresh θ (nextOf σ) h × logOf σ′ ≡ logOf σ × FrameOK σ′ × Tr N σ

  -- the counter after the header's names
  fz-up : ∀ c → c < proj₂ (freshV 4 (suc c))
  fz-up c = subst (c <_) (sym (freshV-end 4 (suc c))) (Data.Nat.Properties.m≤n+m (suc c) 4)

  -- ★ a one-shot closure (`llam`): words 1 and 4 its body's block, 2–3 its environment's copy and free
  step-lam : ∀ {Δ} {ds′ : Defs Δ} {g X A₀ B₀ Es S U′} {b : Tm Δ One (X ⊗t A₀) B₀} {γ : Gd g b}
               {k : Codeᴵ (Es ∣ Fn Kd.once g A₀ B₀ ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {x : MV X} {n σ h}
           → (V : VRelated (prim ds′ (llam b γ) ⨾ k) r (es ∥ x ∷ˢ os) n σ) → InvH (es ∥ (x ∷ˢ os)) r n h → FrameOK σ
           → BuiltT k r (es ∥ mfn (szc X , n) (c1 ds′ b γ) x ∷ˢ os) (suc n) σ (VRelated.v-θ V) (szc X , n) h
  step-lam {X = X} {k = k} {r} {es} {os} {x} {n} {σ} {h}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (na ∷ ns₀)) ((kb , xX) , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , (be , (bv , bo))) ; v-kr = kr ; v-run = ru } inv fok =
    HdrOut.N O , _ , HdrOut.EQ O , (rel′ , refl) , HdrOut.fh O , HdrOut.lg O , HdrOut.fo O , HdrOut.tr O
    where
      c   = St.fresh σL
      Nx  = nextAt F L (tt , plain-uf refl refl L)
      L′  = Next.L′ Nx
      cK  = codeOf F L′
      pz  = hdrPs c (idx kb) (idx (inCc xX)) (idx (inFc xX)) (idx kb)
      j   = (szc X , n)
      lna : length na ≡ wsz X
      lna = trans (sym (gets-len (VState.env σ) na (proj₁ (proj₂ pv)))) (vv-len (proj₂ (proj₂ pv)))
      O = hdr-core {σ = σ} {θ = θ} {j = j} {h = h} cK c (hdr + wsz X) pz en ns₀ es os x na (proj₁ pv) r (trans hc (Next.at Nx)) pe be (proj₁ (proj₂ pv)) (proj₂ (proj₂ pv)) bv po bo
                   (mk4 (freshV-ge 4 (suc c))) (subst (λ q → suc (4 + q) ≤ hdr + wsz X) (sym lna) Data.Nat.Properties.≤-refl)
                   kr inv (InvH.i-above inv j Data.Nat.Properties.≤-refl) fok ru
      top : ValN (rdH θ j σ (HdrOut.m′ O)) (envH σ c pz) (c ∷ []) (mfn j (c1 _ _ _) x)
      top = _ , HdrOut.gtop O
            , vfn {wx = proj₁ pv} {wb = SV-Code (tl (idx kb))} {wc = SV-Code (tl (idx (inCc xX)))} {wf = SV-Code (tl (idx (inFc xX)))} {wo = SV-Code (tl (idx kb))}
                  tt (xX , refl) (xX , refl) (kb , refl) (HdrOut.pA O) (HdrOut.at O) (HdrOut.lb O)
      up = Data.Nat.Properties.<⇒≤ (fz-up c)
      rel′ : VRelated k r (es ∥ mfn j (c1 _ _ _) x ∷ˢ os) (suc n) (stH σ cK c pz (HdrOut.m′ O))
      rel′ = record
        { v-θ    = ext θ j (nextOf σ)
        ; v-pt   = vp-low ρ L′
        ; v-here = refl , hb , hf , (HdrOut.pE O , (top , HdrOut.pS O))
                 , (belowA-up en be up , ((fz-up c ∷ []) , belowA-up ns₀ bo up))
        ; v-kr   = HdrOut.kr O
        ; v-run  = HdrOut.hlt O }

  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)

  -- ★ step₀'s case for a prim that allocates one fresh cell (its run's view: one `alloc j`)
  land-alloc : ∀ {Δ} {ds′ : Defs Δ} {A B Es S U′} {g : LTm Δ A B} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {os : Stk S} {a : MV A} {y : MV B} {j : Id} {w n n′ t σ h k₀}
             → (∀ {σ h} (V : VRelated (prim ds′ g ⨾ k) r (es ∥ a ∷ˢ os) n σ) → InvH (es ∥ (a ∷ˢ os)) r n h → FrameOK σ
                  → BuiltT k r (es ∥ y ∷ˢ os) (suc n) σ (VRelated.v-θ V) j h)
             → (R : Run ds′ g mone a n (gives w n′) t)
             → (w ≡ y) × (n′ ≡ suc n) × (∀ h → play t h ≡ play (alloc j ∷ []) h) × (ios t ≡ ios (alloc j ∷ []))
             → InvI (es ∥ a ∷ˢ os) r n h → BaseR (prim ds′ g ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
             → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-alloc {k = k} {r} {es} {os} {σ = σ} {h = h} {k₀ = k₀} step R (refl , refl , pl , io) inv (base V (_ , hfk) inj hfr fok) =
    case step V (InvI.i-h inv) fok of λ where
      (N , σ′ , Eq , (W , θW) , FH , LOG , FO , T) → case moved Eq W of λ where
        (W′ , θW′) →
          land N k₀ done refl
            (base W′ hfk
               (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym (trans θW′ θW))
                  (inj-less (ext-inj _ _ (inj (InvI.i-h inv)) FH)
                     (λ i → Data.Nat.Properties.≤-reflexive
                              (trans (invH-unique inv′ (proj₂ (inv-stepH (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) (InvI.i-h inv))) i)
                                     (cong (λ g′ → g′ i) (pl h))))))
               hfr (subst FrameOK (sym Eq) FO))
            refl
            (trans (cong logOf Eq) (trans LOG (sym (trans (cong (λ z → logOf σ ++ Data.List.map ioEvent z) io)
                                                          (Data.List.Properties.++-identityʳ _)))))
            (Data.Nat.Properties.m≤n+m k₀ _) T

  land-lam : ∀ {Δ} {ds′ : Defs Δ} {g X A₀ B₀ Es S U′} {b : Tm Δ One (X ⊗t A₀) B₀} {γ : Gd g b}
               {k : Codeᴵ (Es ∣ Fn Kd.once g A₀ B₀ ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {x : MV X} {w n n′ t σ h k₀}
           → (R : Run ds′ (llam b γ) mone x n (gives w n′) t)
           → InvI (es ∥ x ∷ˢ os) r n h → BaseR (prim ds′ (llam b γ) ⨾ k) r (es ∥ x ∷ˢ os) n σ k₀
           → Land (StepI.i-prim {k = k} {r = r} {es = es} {os = os} R) σ k₀
  land-lam R = land-alloc step-lam R (lam-inv (prun R))
