-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.ListCopyNil (was `VLandLCopyNil`, T4b) — plan 0.159 R2b (D741): a null list's copy
-- lands (`VCode.Sim.ListCopy.Entry.first-nil`, then `VCode.Sim.Land.ListCopyRebuild.rebuild`).
-- `CopyAt` comes in as a plain argument (`CA`), not bound in a `where`:
-- the metavariable instantiation of the where-bound form exhausted the
-- heap (D741/D743).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _<_; _≤_; _∸_)
import Data.Nat
open import Data.Nat.Properties using (≤-refl; <⇒≢; m≤n⊔m; <-≤-trans)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length)
import Data.List
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; SV-Tag)

module Once.LinCore.VCode.Sim.Land.ListCopyNil
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; μt; Kone; _⊕f_; LF∙; LoopL; copyPick)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_; vw)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (mone; mmu; minl; copy; Id; serial; szμ; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (Heap)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; brt; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; bAt)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.ListCopy.Placement fmt ans bw using (extC; extC-yes; extC-no; extC-inj0)
open import Once.LinCore.VCode.Sim.ListCopy.Layer fmt ans bw using (μF; PayV; module PayV; module PW)
open import Once.LinCore.VCode.Sim.ListCopy.Blocks fmt bw using (below-all)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (HFree; HFreeR)
import Once.LinCore.VCode.Sim.ListCopy.Blocks
import Once.LinCore.VCode.Sim.ListCopy.Entry
import Once.LinCore.VCode.Sim.ListCopy.Loop
import Once.LinCore.VCode.Sim.ListCopy.Round
import Once.LinCore.VCode.Sim.Land.ListCopyRebuild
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
  open Md U ncty using (Mode; lowM; lowM-g; OkM)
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
  open Once.LinCore.VCode.Sim.Land.ListCopyRebuild.LR fmt ans bw {FS} ds f ldConst fr wordOf P using (End; rebuild; hpM; nxOf)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Trace.StraightCopy.TS fmt bw {FS} ldConst fr P using (tr-eq)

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

    -- a null list: the copy is `Lnull`'s, a tag word
    goNil : ∀ {Es S U′} {l : LoopL (Kone ⊕f G)} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
           {i : Id} {es′ : Slots Es} {os : Stk S} {n h} {σ : VState} {k₀} {Fs : St} {θ : Id → ℕ}
       → (q : copyPick (Kone ⊕f G) ≡ just l) (ρ : Root Fs)
       → (na : Nm) (en : All (λ _ → Nm) Es) (o : Nm) (ns₀ : All (λ _ → Nm) S) (ec : CIn k) (K : Mode U′) (ok : OkM K k) (σL : St)
       → Fin σL (proj₂ (copyL lay-null (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL)) Fs
       → VState.code σ ≡ proj₁ (copyL lay-null (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL)
       → VState.blocks σ ≡ St.blks Fs → VState.frame σ ≡ fr (rootFun ρ)
       → ∀ {ws} → gets (VState.env σ) na ≡ just ws → VV (rdOf θ σ) (mmu {F = Kone ⊕f G} i (minl mone)) ws
       → EnvN (rdOf θ σ) (VState.env σ) en es′ → StkN (rdOf θ σ) (VState.env σ) (o ∷ ns₀) (mone ∷ˢ os)
       → Below (St.fresh σL) na → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
       → KR (rdOf θ σ) (Fs , ρ) K r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
       → InvI (vw (mmu {F = Kone ⊕f G} i (minl mone)) es′ ∥ mone ∷ˢ os) r n h → (∀ {h′} → InvH (vw (mmu {F = Kone ⊕f G} i (minl mone)) es′ ∥ mone ∷ˢ os) r n h′ → Inj θ h′) → FrameOK σ
       → HFree k → HFreeR r
       → Once.LinCore.VCode.Sim.ListCopy.Blocks.CA.CopyAt fmt bw U ncty Fs (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL
       → Land (StepI.i-lcopy {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minl mone)) es′} {os = os} {n = n} q) σ k₀
    goNil q ρ na en o ns₀ ec K ok σL fi hc hb hf ga (vmuC () _ _ _) pe po bn be bo kr ru inv inj fok hfk hfr CA
    goNil {Es} {S} {U′} {l} {k} {r} {i} {es′} {os} {n} {h} {σ} {k₀} {Fs} {θ} q ρ na en o ns₀ ec K ok σL fi hc hb hf {ws} ga (vnil z)
       pe po bn be bo kr ru inv inj fok hfk hfr CA =
      rebuild {G} {Es} {S} {U′} {l} {k} {r} {mmu i (minl mone)} {es′} {os} {n} {h} {σ} {Fs} {θ} {k₀} q ρ na en o ns₀ ec K ok cL x σX
              (CopyAt.finX CA) (CopyAt.frX CA) (CopyAt.xlt CA) hb hf
              (((ws , ga , vnil z) , pe) , po) bn be bo kr inv (inj (InvI.i-h inv)) fok hfk hfr END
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
        blk : ∀ l {b} → bAt (St.blks Fs) l ≡ just b → blockAt bl l ≡ just b
        blk l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks Fs) l)) eb)
        module EE = Once.LinCore.VCode.Sim.ListCopy.Entry.CF.E fmt ans bw {FS} U ncty wordOf ldConst fr P
                      frm bl sk (hd na) (CopyAt.r₀ CA) (CopyAt.c CA) x (CopyAt.xs CA)
                      (CopyAt.lN CA) (CopyAt.lF CA) (CopyAt.lL CA) (CopyAt.lX CA)
                      (CopyAt.f CA) (CopyAt.pv CA) (CopyAt.s CA) (brt (CopyAt.s CA) (CopyAt.lE CA) (CopyAt.f CA ∷ []) (CopyAt.lS CA) (CopyAt.f CA ∷ CopyAt.pv CA ∷ CopyAt.s CA ∷ []))
                      cw cX using (start; module H)
        lxs : length (CopyAt.xs CA) ≤ cw
        lxs = subst (_≤ cw) (sym (CopyAt.lenX CA)) (m≤n⊔m 1 (w ∸ 1))
        rdX : ∀ e₀ ws₀ → length ws₀ ≡ length (CopyAt.xs CA) → gets (sets e₀ (CopyAt.xs CA) ws₀) (CopyAt.xs CA) ≡ just ws₀
        rdX e₀ ws₀ ln = subst (λ z → gets (sets e₀ z ws₀) z ≡ just ws₀) (sym (CopyAt.xsF CA))
                          (gets-sets-fresh e₀ (w ∸ 1) (11 + cL) ws₀ (trans ln (CopyAt.lenX CA)))
        a<c : hd na < cL
        a<c = hd-below e na bn ga
        module EH = EE.H (blk (CopyAt.lN CA) (CopyAt.bN CA)) (blk (CopyAt.lF CA) (CopyAt.bF CA)) (blk (CopyAt.lL CA) (CopyAt.bL CA))
                         (blk (CopyAt.lX CA) (CopyAt.bX CA)) (below-all (CopyAt.xs CA) a<c (CopyAt.geX CA)) (CopyAt.cxs CA) rdX lxs using (first-nil; first-nil-tr; nilEnv)
        σ≡ : σ ≡ EE.start e m
        σ≡ = cong (λ z → vstate frm bl z e m sk) (trans hc (CopyAt.at CA))
        j : Id
        j = szμ (Kone ⊕f G) , n
        geA = CopyAt.ge CA
        END : End σ θ h (proj₁ (copy (mmu {F = Kone ⊕f G} i (minl mone)) n)) (proj₂ (proj₂ (copy (mmu {F = Kone ⊕f G} i (minl mone)) n))) cL x cX
        END = record
          { N = 3 ; e′ = EH.nilEnv e ; m′ = tagM m 0
          ; eq = trans (cong (stepsS P 3) {σ} {EE.start e m} σ≡) (EH.first-nil e m (hd-of′ e na ga) ru)
          ; keep = λ k′ lt → trans (set-miss (set e (CopyAt.r₀ CA) (SV-Tag 0)) x (SV-Tag 0) k′
                                       (<⇒≢ (<-≤-trans lt (Data.List.Relation.Unary.All.lookup geA (there¹⁰ (Data.List.Relation.Unary.Any.here refl))))))
                                   (set-miss e (CopyAt.r₀ CA) (SV-Tag 0) k′ (<⇒≢ (<-≤-trans lt (Data.List.Relation.Unary.All.head geA))))
          ; θ′ = extC θ j 0 ; wt′ = SV-Tag 0
          ; ex = set-hit (set e (CopyAt.r₀ CA) (SV-Tag 0)) x (SV-Tag 0)
          ; vvc = vnil (extC-yes θ j 0)
          ; al₁ = Mem.alloc m ; L = []
          ; gr = record { g-next = ≤-refl ; g-size = λ _ _ → refl ; g-free = λ _ _ → refl }
          ; fm = record { h-miss = λ _ _ → refl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl } ; wrt = []
          ; sl = refl ; sv = refl ; ctr = proj₁ fok ; hal = ru ; lg = refl
          ; agθ = λ i′ p → extC-no θ j 0 i′ (λ e′ → <⇒≢ (held-ser (InvI.i-h inv) i′ p) (cong serial e′))
          ; ij = extC-inj0 j (inj (InvI.i-h inv))
          ; trc = tr-eq σ≡ (EH.first-nil-tr e m (hd-of′ e na ga) ru) }
          where
            open import Data.List.Relation.Unary.Any using (there)
            there¹⁰ : ∀ {A : Set} {P : A → Set} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ : A} {as} → Data.List.Relation.Unary.Any.Any P as
                    → Data.List.Relation.Unary.Any.Any P (a₁ ∷ a₂ ∷ a₃ ∷ a₄ ∷ a₅ ∷ a₆ ∷ a₇ ∷ a₈ ∷ a₉ ∷ a₁₀ ∷ as)
            there¹⁰ p = there (there (there (there (there (there (there (there (there (there p)))))))))
