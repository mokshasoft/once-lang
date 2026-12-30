-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.ListCopyCons (was `VLandLCopyCons`, T4b) — plan 0.159 R2b (D740): a cons list's copy
-- lands (`VCode.Sim.ListCopy.Entry.first-cons`, the loop `VCode.Sim.ListCopy.Loop.cell`, then
-- `VCode.Sim.Land.ListCopyRebuild.rebuild`).
-- `CopyAt` comes in as a plain argument (`CA`), not bound in a `where`:
-- the metavariable instantiation of the where-bound form exhausted the
-- heap (D740/D742).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _∸_)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; <⇒≢; m≤n+m; m≤n⊔m; <-≤-trans; +-suc; n<1+n)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Sim.Land.ListCopyCons
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; μt; Kone; _⊕f_; LF∙; LoopL; copyPick)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_; vw)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mmu; minr; copy; Id; serial; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (play)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; brt; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; bAt)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.ListCopy.Placement fmt ans bw using (sizeC-self; sizeC-miss)
open import Once.LinCore.VCode.Sim.ListCopy.Layer fmt ans bw using (μF; PayV; module PayV; module PW)
open import Once.LinCore.VCode.Sim.ListCopy.Blocks fmt bw using (below-all)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (HFree; HFreeR)
import Once.LinCore.VCode.Sim.ListCopy.Blocks
import Once.LinCore.VCode.Sim.ListCopy.Entry
import Once.LinCore.VCode.Sim.ListCopy.Loop
import Once.LinCore.VCode.Sim.ListCopy.Round
import Once.LinCore.VCode.Sim.Land.ListCopyRebuild
open import Once.LinCore.VCode.Sim.Land.ListCopyRebuild fmt ans bw using (rng; rng-ge)
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Trace.StraightCopy

module LL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; T₀; vp-low; Root; rootFun; KR; FrameOK; rdOf; Ctr)
  open At U ncty using (VLow; vlow)
  open Md U ncty using (Mode; lowM; lowM-g; okM)
  open Lowering U ncty using (copyL; nth; withTop; topE)
  open G U ncty using (KGN)
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; set-miss; set-hit; sets-miss; gets-sets-fresh)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (EnvN; StkN; BelowA)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-+; tagM)
  open Once.LinCore.VCode.Sim.ListCopy.Round.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (hd-of; alA)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (fresh-held)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt)
  open Once.LinCore.VCode.Sim.Land.ListCopyRebuild.LR fmt ans bw {FS} ds f ldConst fr wordOf P using (End; rebuild; hpM; nxOf; frm-rng)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Trace.StraightCopy.TS fmt bw {FS} ldConst fr P using (tr-eq; tr-run)

  private
    -- a name list read as one word: its head below the bound
    hd-below : ∀ {c} (e : Env) (ns : Nm) {w ws} → Below c ns → gets e ns ≡ just (w ∷ ws) → hd ns < c
    hd-below e []       bl ()
    hd-below e (n ∷ ns) (p ∷ _) _ = p

    hd-of′ : ∀ (e : Env) (ns : Nm) {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
    hd-of′ e []       ()
    hd-of′ e (n ∷ ns) g = hd-of e (n ∷ ns) g

    -- a held id's serial is below the counter
    held-ser : ∀ {sh U′} {m : Cfg sh} {r : Ret U′ T₀} {n h} → InvH m r n h → ∀ i → 1 ≤ h i → serial i < n
    held-ser inv i p = Data.Nat.Properties.≰⇒> (λ le → zpos (InvH.i-above inv i le) p)
      where
        zpos : ∀ {x} → x ≡ 0 → 1 ≤ x → ⊥
        zpos refl ()

  module GG {G : LF} (py : PayV G) (pyw : PW.PayW {FS} U wordOf py) where
    open PayV py using (tl; spine)
    open Once.LinCore.VCode.Sim.ListCopy.Loop.CL fmt ans bw {FS} U ncty wordOf ldConst fr P py pyw
      using (cw; alN; nx-alN; fr-alN; sz-alN; sl-alN; sv-alN; ctrA; ctr-alN)

    w : ℕ
    w = wsz (LF∙ (Kone ⊕f G) (μF G))

    -- the allocator past the copy's cells, over any state
    private
      nx-of : ∀ (al a′ : AllocState {FS}) kO → a′ ≡ alN kO (alA cw al)
            → AllocState.next-heap-ref a′ ≡ suc kO + AllocState.next-heap-ref al
      nx-of al a′ kO eq = trans (cong AllocState.next-heap-ref eq) (trans (nx-alN kO (alA cw al)) (+-suc kO (AllocState.next-heap-ref al)))

      gr-of : ∀ (al a′ : AllocState {FS}) kO → a′ ≡ alN kO (alA cw al) → Grow al a′
      gr-of al a′ kO eq = record
        { g-next = subst (AllocState.next-heap-ref al ≤_) (sym (nx-of al a′ kO eq)) (m≤n+m (AllocState.next-heap-ref al) (suc kO))
        ; g-size = λ y lt → trans (cong (λ a → AllocState.block-size a y) eq)
                              (trans (sz-alN kO (alA cw al) y (Data.Nat.Properties.m≤n⇒m≤1+n lt))
                                     (sizeC-miss cw (AllocState.next-heap-ref al) (AllocState.block-size al) y (<⇒≢ lt)))
        ; g-free = λ y _ → trans (cong (λ a → AllocState.freed a y) eq) (fr-alN kO (alA cw al) y) }

      ctr-of : ∀ (al a′ : AllocState {FS}) kO → a′ ≡ alN kO (alA cw al) → Ctr al → Ctr a′
      ctr-of al a′ kO eq c = subst Ctr (sym eq) (ctr-alN kO (alA cw al) (ctrA al c))

      sl-of : ∀ (al a′ : AllocState {FS}) kO → a′ ≡ alN kO (alA cw al) → AllocState.frame-slots a′ ≡ AllocState.frame-slots al
      sl-of al a′ kO eq = trans (cong AllocState.frame-slots eq) (sl-alN kO (alA cw al))

      sv-of : ∀ (al a′ : AllocState {FS}) kO → a′ ≡ alN kO (alA cw al) → savedOf a′ ≡ savedOf al
      sv-of al a′ kO eq = trans (cong savedOf eq) (sv-alN kO (alA cw al))

      -- two runs and the point's code, one run
      eq-of : ∀ {σ σ₀ s₁ s₂ : VState} N₁ N₂ → σ ≡ σ₀ → stepsS P N₁ σ₀ ≡ s₁ → stepsS P N₂ s₁ ≡ s₂ → stepsS P (N₁ + N₂) σ ≡ s₂
      eq-of {σ} {σ₀} {s₁} {s₂} N₁ N₂ e₀ r₁ r₂ =
        trans (cong (stepsS P (N₁ + N₂)) {σ} {σ₀} e₀)
          (trans (steps-+ N₁ N₂ σ₀) (trans (cong (stepsS P N₂) {stepsS P N₁ σ₀} {s₁} r₁) r₂))

    -- a cons list: `Lfirst` then the loop over its tail
    goCons : ∀ {Es S U′} {l : LoopL (Kone ⊕f G)} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
           {i : Id} {pl : MV (LF∙ G (μt (Kone ⊕f G)))} {es′ : Slots Es} {os : Stk S} {n h} {σ : VState} {k₀} {Fs : St} {θ : Id → ℕ}
       → (q : copyPick (Kone ⊕f G) ≡ just l) (ρ : Root Fs)
       → (na : Nm) (en : All (λ _ → Nm) Es) (o : Nm) (ns₀ : All (λ _ → Nm) S) (ec : CIn k) (K : Mode U′) (ok : okM K k ≡ true) (σL : St)
       → Fin σL (proj₂ (copyL lay-null (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL)) Fs
       → VState.code σ ≡ proj₁ (copyL lay-null (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL)
       → VState.blocks σ ≡ St.blks Fs → VState.frame σ ≡ fr (rootFun ρ)
       → ∀ {ws} → gets (VState.env σ) na ≡ just ws → VV (rdOf θ σ) (mmu {F = Kone ⊕f G} i (minr pl)) ws
       → EnvN (rdOf θ σ) (VState.env σ) en es′ → StkN (rdOf θ σ) (VState.env σ) (o ∷ ns₀) (mone ∷ˢ os)
       → Below (St.fresh σL) na → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
       → KR (rdOf θ σ) (Fs , ρ) K r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
       → InvI (vw (mmu {F = Kone ⊕f G} i (minr pl)) es′ ∥ mone ∷ˢ os) r n h → (∀ {h′} → InvH (vw (mmu {F = Kone ⊕f G} i (minr pl)) es′ ∥ mone ∷ˢ os) r n h′ → Inj θ h′) → FrameOK σ
       → HFree k → HFreeR r
       → Once.LinCore.VCode.Sim.ListCopy.Blocks.CA.CopyAt fmt bw U ncty Fs (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL
       → Land (StepI.i-lcopy {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minr pl)) es′} {os = os} {n = n} q) σ k₀
    goCons q ρ na en o ns₀ ec K ok σL fi hc hb hf ga (vmuC () _ _ _) pe po bn be bo kr ru inv inj fok hfk hfr CA
    goCons {Es} {S} {U′} {l} {k} {r} {i} {pl} {es′} {os} {n} {h} {σ} {k₀} {Fs} {θ} q ρ na en o ns₀ ec K ok σL fi hc hb hf {ws} ga
       (vcons {wp = wp} qv at lb) pe po bn be bo kr ru inv inj fok hfk hfr CA =
      rebuild {G} {Es} {S} {U′} {l} {k} {r} {mmu i (minr pl)} {es′} {os} {n} {h} {σ} {Fs} {θ} {k₀} q ρ na en o ns₀ ec K ok cL x σX
              (CopyAt.finX CA) (CopyAt.frX CA) (CopyAt.xlt CA) hb hf
              (((ws , ga , vcons qv at lb) , pe) , po) bn be bo kr inv (inj (InvI.i-h inv)) fok hfk hfr END
      where
        open Once.LinCore.VCode.Sim.ListCopy.Blocks.CA fmt bw U ncty Fs using (CopyAt; module CopyAt)
        nm = (na ∷ en) ∥ₙ (o ∷ ns₀)
        kk : Nm → St → VCode ℕ × St
        kk rs σ′ = lowM (withTop {A = One} nm rs) k ec K σ′
        cL = St.fresh σL
        x = CopyAt.x CA
        σX = CopyAt.σX CA
        cX : VCode ℕ
        cX = proj₁ (kk (x ∷ []) σX)
        frm = VState.frame σ
        bl = VState.blocks σ
        sk = VState.stack σ
        e = VState.env σ
        m = VState.vmem σ
        H = LocState.heapMem (Mem.loc m)
        al = Mem.alloc m
        nx = AllocState.next-heap-ref al
        invh = InvI.i-h inv
        blk : ∀ l {b} → bAt (St.blks Fs) l ≡ just b → blockAt bl l ≡ just b
        blk l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks Fs) l)) eb)
        cF = CopyAt.f CA
        cPv = CopyAt.pv CA
        cS = CopyAt.s CA
        bodyL = brt cS (CopyAt.lE CA) (cF ∷ []) (CopyAt.lS CA) (cF ∷ cPv ∷ cS ∷ [])
        module EE = Once.LinCore.VCode.Sim.ListCopy.Entry.CF.E fmt ans bw {FS} U ncty wordOf ldConst fr P
                      frm bl sk (hd na) (CopyAt.r₀ CA) (CopyAt.c CA) x (CopyAt.xs CA)
                      (CopyAt.lN CA) (CopyAt.lF CA) (CopyAt.lL CA) (CopyAt.lX CA) cF cPv cS bodyL cw cX
                      using (fN; start)
        lxs : length (CopyAt.xs CA) ≤ cw
        lxs = subst (_≤ cw) (sym (CopyAt.lenX CA)) (m≤n⊔m 1 (w ∸ 1))
        rdX : ∀ e₀ ws₀ → length ws₀ ≡ length (CopyAt.xs CA) → gets (sets e₀ (CopyAt.xs CA) ws₀) (CopyAt.xs CA) ≡ just ws₀
        rdX e₀ ws₀ ln = subst (λ z → gets (sets e₀ z ws₀) z ≡ just ws₀) (sym (CopyAt.xsF CA))
                          (gets-sets-fresh e₀ (w ∸ 1) (11 + cL) ws₀ (trans ln (CopyAt.lenX CA)))
        rdY : ∀ e₀ ws₀ → length ws₀ ≡ length (CopyAt.ys CA) → gets (sets e₀ (CopyAt.ys CA) ws₀) (CopyAt.ys CA) ≡ just ws₀
        rdY e₀ ws₀ ln = subst (λ z → gets (sets e₀ z ws₀) z ≡ just ws₀) (sym (CopyAt.ysF CA))
                          (gets-sets-fresh e₀ (w ∸ 1) ((w ∸ 1) + (11 + cL)) ws₀ (trans ln (CopyAt.lenY CA)))
        a<c : hd na < cL
        a<c = hd-below e na bn ga
        module EH = Once.LinCore.VCode.Sim.ListCopy.Entry.CF.E.H fmt ans bw {FS} U ncty wordOf ldConst fr P
                      frm bl sk (hd na) (CopyAt.r₀ CA) (CopyAt.c CA) x (CopyAt.xs CA)
                      (CopyAt.lN CA) (CopyAt.lF CA) (CopyAt.lL CA) (CopyAt.lX CA) cF cPv cS bodyL cw cX
                         (blk (CopyAt.lN CA) (CopyAt.bN CA)) (blk (CopyAt.lF CA) (CopyAt.bF CA)) (blk (CopyAt.lL CA) (CopyAt.bL CA))
                         (blk (CopyAt.lX CA) (CopyAt.bX CA)) (below-all (CopyAt.xs CA) a<c (CopyAt.geX CA)) (CopyAt.cxs CA) rdX lxs
                         using (First; module First; first-consO)
        σ≡ : σ ≡ EE.start e m
        σ≡ = cong (λ z → vstate frm bl z e m sk) (trans hc (CopyAt.at CA))
        -- the old cell's words, the payload's view
        WV = PW.PayW.wv pyw qv
        w₀ : W
        w₀ = proj₁ WV
        rest : List W
        rest = proj₁ (proj₂ WV)
        geA = CopyAt.ge CA
        FR : EH.First e m w₀ rest
        FR = EH.first-consO e m (θ i) w₀ rest (hd-of′ e na ga)
               (subst (At H (0 , θ i) 0) (proj₁ (proj₂ (proj₂ (proj₂ WV)))) at)
               (trans (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ WV))))) (sym (CopyAt.lenX CA)))
               (proj₂ (proj₁ fok) nx ≤-refl) ru (CopyAt.d-fpv CA) (CopyAt.d-fs CA) (CopyAt.d-pvs CA)
        e₁ = EH.First.e₁ FR
        m₁ = EH.First.m₁ FR
        al₁ : Mem.alloc m₁ ≡ alA cw al
        al₁ = EH.First.al FR
        module MM = Once.LinCore.VCode.Sim.ListCopy.Loop.CL.L.M fmt ans bw {FS} U ncty wordOf ldConst fr P py pyw frm bl sk (CopyAt.lL CA) (CopyAt.lS CA) (CopyAt.lE CA) (CopyAt.lX CA) cF cPv cS
                      (CopyAt.f′ CA) (CopyAt.pv′ CA) (CopyAt.s′ CA) (CopyAt.c′ CA) (CopyAt.f″ CA) x (CopyAt.ys CA) cX
                         (blk (CopyAt.lL CA) (CopyAt.bL CA)) (blk (CopyAt.lS CA) (CopyAt.bS CA)) (blk (CopyAt.lE CA) (CopyAt.bE CA))
                         (blk (CopyAt.lX CA) (CopyAt.bX CA))
                         (CopyAt.d-fpv CA) (CopyAt.d-fs CA) (CopyAt.d-pvs CA) (CopyAt.d-f′pv′ CA) (CopyAt.d-f′s′ CA) (CopyAt.d-pv′s′ CA)
                         (CopyAt.d-c′pv′ CA) (CopyAt.d-c′f′ CA) (CopyAt.s′ys CA) (CopyAt.c′ys CA) (CopyAt.pv′ys CA) (CopyAt.f′ys CA)
                         rdY cL (Data.List.Relation.Unary.All.tail (Data.List.Relation.Unary.All.tail geA)) (CopyAt.geY CA) (CopyAt.lenY CA)
                         θ H al n (cellPtr (0 , nx))
                         using (Out; module Out; cellO; QO)
        sp = spine (tl pl)
        CO = MM.cellO {i} {pl} sp (MM.QO sp) (proj₁ (proj₂ (proj₂ WV))) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ WV)))))
               e₁ m₁ nx θ h (EH.First.ef FR) (EH.First.epv FR) (EH.First.es FR) (EH.First.hnx FR)
               (trans (cong (λ a → AllocState.freed a nx) al₁) (proj₂ (proj₁ fok) nx ≤-refl))
               (trans (cong (λ a → AllocState.block-size a nx) al₁) (sizeC-self cw nx (AllocState.block-size al)))
               (cong AllocState.next-heap-ref al₁) ≤-refl (proj₁ (proj₁ fok))
               (subst Ctr (sym al₁) (ctrA al (proj₁ fok)))
               (λ hl lt → EH.First.hot FR hl (<⇒≢ lt)) (EH.First.hal FR)
               (inj invh) (fresh-held {nm = nm} (((ws , ga , vcons qv at lb) , pe) , po) kr invh)
               (λ y le _ → InvH.i-above invh y le)
        oC : MM.Out (mmu i (minr pl)) e₁ m₁ θ h
        oC = proj₁ CO
        m′ = MM.Out.m′ oC
        kO = MM.Out.k oC
        alk′ : Mem.alloc m′ ≡ alN kO (alA cw al)
        alk′ = trans (MM.Out.alk oC) (cong (alN kO) al₁)
        nx′ : AllocState.next-heap-ref (Mem.alloc m′) ≡ suc kO + nx
        nx′ = nx-of al (Mem.alloc m′) kO alk′
        ptrN = cellPtr (0 , nx)
        eX = sets e (CopyAt.xs CA) (w₀ ∷ rest)
        eA = set eX (CopyAt.c CA) ptrN
        eB = set eA cF ptrN
        eC = set eB cPv ptrN
        geT = Data.List.Relation.Unary.All.tail (Data.List.Relation.Unary.All.tail geA)
        keep₁ : ∀ k′ → k′ < cL → e₁ k′ ≡ e k′
        keep₁ k′ lt =
          trans (cong (λ z → z k′) (EH.First.eq₁ FR))
            (trans (set-miss eC cS w₀ k′ (ne (Data.List.Relation.Unary.All.head (Data.List.Relation.Unary.All.tail (Data.List.Relation.Unary.All.tail geT)))))
            (trans (set-miss eB cPv ptrN k′ (ne (Data.List.Relation.Unary.All.head (Data.List.Relation.Unary.All.tail geT))))
            (trans (set-miss eA cF ptrN k′ (ne (Data.List.Relation.Unary.All.head geT)))
            (trans (set-miss eX (CopyAt.c CA) ptrN k′ (ne (Data.List.Relation.Unary.All.head (Data.List.Relation.Unary.All.tail geA))))
                   (sets-miss e (CopyAt.xs CA) (w₀ ∷ rest) k′ (Data.List.Relation.Unary.All.map ne (CopyAt.geX CA)))))))
          where
            ne : ∀ {y} → cL ≤ y → ¬ k′ ≡ y
            ne le = <⇒≢ (<-≤-trans lt le)
        eqC : stepsS P (EE.fN + MM.Out.N oC) σ ≡ vstate frm bl cX (MM.Out.e′ oC) m′ sk
        eqC = eq-of {σ} {EE.start e m} {vstate frm bl bodyL e₁ m₁ sk} {vstate frm bl cX (MM.Out.e′ oC) m′ sk} EE.fN (MM.Out.N oC) σ≡ (EH.First.run FR) (MM.Out.run oC)
        loC : ∀ hl → ref-of {FS} hl < nx → hpM m′ hl ≡ hpM m hl
        loC = λ hl lt → trans (proj₂ (proj₂ CO) hl lt) (EH.First.hot FR hl (<⇒≢ lt))
        hiC : ∀ hl → nxOf m′ ≤ ref-of {FS} hl → hpM m′ hl ≡ hpM m hl
        hiC = λ hl ge → trans (MM.Out.hi oC hl ge)
                   (EH.First.hot FR hl (λ e′ → <⇒≢ (<-≤-trans (n<1+n nx)
                       (≤-trans (m≤n+m (suc nx) kO) (≤-trans (≤-reflexive (sym (trans nx′ (sym (+-suc kO nx))))) ge))) (sym e′)))
        grC : Grow al (Mem.alloc m′)
        grC = gr-of al (Mem.alloc m′) kO alk′
        ctrC : Ctr (Mem.alloc m′)
        ctrC = ctr-of al (Mem.alloc m′) kO alk′ (proj₁ fok)
        keepC : ∀ k′ → k′ < cL → MM.Out.e′ oC k′ ≡ e k′
        keepC k′ lt = trans (MM.Out.keep oC k′ lt) (keep₁ k′ lt)
        exC : MM.Out.e′ oC x ≡ just (MM.Out.wt′ oC)
        exC = subst (λ z → MM.Out.e′ oC x ≡ just z) (sym (proj₁ (proj₂ CO))) (MM.Out.ex oC)
        vvC : VV (MM.Out.θ′ oC , hpM m′ , Mem.alloc m′) (proj₁ (copy (mmu i (minr pl)) n)) (MM.Out.wt′ oC ∷ [])
        vvC = MM.Out.vv oC
        slC : AllocState.frame-slots (Mem.alloc m′) ≡ AllocState.frame-slots al
        slC = sl-of al (Mem.alloc m′) kO alk′
        svC : savedOf (Mem.alloc m′) ≡ savedOf al
        svC = sv-of al (Mem.alloc m′) kO alk′
        lgC : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
        lgC = trans (MM.Out.lg oC) (EH.First.lg FR)
        agC : ∀ i′ → 1 ≤ h i′ → MM.Out.θ′ oC i′ ≡ θ i′
        agC i′ p = MM.Out.agθ oC i′ (inj₁ (held-ser invh i′ p))
        ijC : Inj (MM.Out.θ′ oC) (play (proj₂ (proj₂ (copy (mmu i (minr pl)) n))) h)
        ijC = MM.Out.inj′ oC
        END : End σ θ h (proj₁ (copy (mmu i (minr pl)) n)) (proj₂ (proj₂ (copy (mmu i (minr pl)) n))) cL x cX
        END = record
          { N = EE.fN + MM.Out.N oC ; e′ = MM.Out.e′ oC ; m′ = m′
          ; eq = eqC
          ; keep = keepC
          ; θ′ = MM.Out.θ′ oC ; wt′ = MM.Out.wt′ oC
          ; ex = exC
          ; vvc = vvC
          ; al₁ = Mem.alloc m′ ; L = rng (nxOf (VState.vmem σ)) (suc kO)
          ; sl = slC
          ; sv = svC
          ; gr = grC ; fm = frm-rng {m = VState.vmem σ} {m′ = m′} (suc kO) nx′ loC hiC ; wrt = rng-ge (nxOf (VState.vmem σ)) (suc kO) ; ctr = ctrC
          ; hal = MM.Out.hal oC
          ; lg = lgC
          ; agθ = agC
          ; ij = ijC
          ; trc = tr-eq σ≡ (tr-run (EH.First.tr FR) (EH.First.run FR) (MM.Out.tr oC)) }
