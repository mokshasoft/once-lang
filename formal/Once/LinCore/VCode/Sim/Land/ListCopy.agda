-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.ListCopy (was `VLandLCopy`, T4b) — plan 0.159 R2b (D740): ★ `o-lcopy` DISCHARGED.
-- A list's copy (`lcopy l`, `copyPick` picking `l-list` or `l-nat`, a
-- null-nil layout) lands: at the point the code is `copyL lay-null`'s
-- (`VCode.Sim.ListCopy.Blocks`); the null list runs `Lnull` (`VCode.Sim.ListCopy.Entry.first-nil`), a cons
-- list `Lfirst` (`first-cons`) and the loop over its tail
-- (`VCode.Sim.ListCopy.Loop.cell`); either way the end facts make the copy step land
-- (`VCode.Sim.Land.ListCopyRebuild.rebuild`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Sim.Land.ListCopy
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; μt; Kone; _⊕f_; LF∙; LoopL; l-list; l-nat; copyPick)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_; vw)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mone; Id; serial; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (Heap)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.ListCopy.Placement fmt ans bw using (extC; extC-yes; extC-no; extC-inj0; sizeC-self; sizeC-miss)
open import Once.LinCore.VCode.Sim.ListCopy.Layer fmt ans bw using (μF; PayV; module PayV; module PW; pv-list; pv-nat)
open import Once.LinCore.VCode.Sim.ListCopy.Blocks fmt bw using (below-all)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (HFree; HFreeR)
import Once.LinCore.VCode.Sim.ListCopy.Blocks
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
import Once.LinCore.VCode.Sim.Land.ListCopyNil
import Once.LinCore.VCode.Sim.Land.ListCopyCons

module LL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; T₀; vp-low; Root; rootFun; KR; FrameOK; rdOf; Ctr)
  open At U ncty using (VLow; vlow; plainAt; plainCode; plainFin; plainOk)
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
  open Once.LinCore.VCode.Sim.Land.ListCopyRebuild.LR fmt ans bw {FS} ds f ldConst fr wordOf P using (End; rebuild; hpM; nxOf)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  private
    module NN = Once.LinCore.VCode.Sim.Land.ListCopyNil.LL fmt ans bw {FS} ds f ldConst fr wordOf P
    module CC = Once.LinCore.VCode.Sim.Land.ListCopyCons.LL fmt ans bw {FS} ds f ldConst fr wordOf P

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

    -- the step's facts at the point, the list's word left to split
    go : ∀ {Es S U′} {l : LoopL (Kone ⊕f G)} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
           {t : MV (μt (Kone ⊕f G))} {es′ : Slots Es} {os : Stk S} {n h} {σ : VState} {k₀} {Fs : St} {θ : Id → ℕ}
       → (q : copyPick (Kone ⊕f G) ≡ just l) (ρ : Root Fs)
       → (na : Nm) (en : All (λ _ → Nm) Es) (o : Nm) (ns₀ : All (λ _ → Nm) S) (ec : CIn k) (K : Mode U′) (ok : okM K k ≡ true) (σL : St)
       → Fin σL (proj₂ (copyL lay-null (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL)) Fs
       → VState.code σ ≡ proj₁ (copyL lay-null (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL)
       → VState.blocks σ ≡ St.blks Fs → VState.frame σ ≡ fr (rootFun ρ)
       → ∀ {ws} → gets (VState.env σ) na ≡ just ws → VV (rdOf θ σ) t ws
       → EnvN (rdOf θ σ) (VState.env σ) en es′ → StkN (rdOf θ σ) (VState.env σ) (o ∷ ns₀) (mone ∷ˢ os)
       → Below (St.fresh σL) na → BelowA (St.fresh σL) en → BelowA (St.fresh σL) ns₀
       → KR (rdOf θ σ) (Fs , ρ) K r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
       → InvI (vw t es′ ∥ mone ∷ˢ os) r n h → (∀ {h′} → InvH (vw t es′ ∥ mone ∷ˢ os) r n h′ → Inj θ h′) → FrameOK σ
       → HFree k → HFreeR r
       → Once.LinCore.VCode.Sim.ListCopy.Blocks.CA.CopyAt fmt bw U ncty Fs (hd na) w (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL
       → Land (StepI.i-lcopy {k = k} {r = r} {es = vw t es′} {os = os} {n = n} q) σ k₀
    go q ρ na en o ns₀ ec K ok σL fi hc hb hf ga (vmuC () _ _ _) pe po bn be bo kr ru inv inj fok hfk hfr CA
    go q ρ na en o ns₀ ec K ok σL fi hc hb hf ga (vnil z) pe po bn be bo kr ru inv inj fok hfk hfr CA =
      NN.GG.goNil py pyw q ρ na en o ns₀ ec K ok σL fi hc hb hf ga (vnil z) pe po bn be bo kr ru inv inj fok hfk hfr CA
    go q ρ na en o ns₀ ec K ok σL fi hc hb hf ga (vcons qv at lb) pe po bn be bo kr ru inv inj fok hfk hfr CA =
      CC.GG.goCons py pyw q ρ na en o ns₀ ec K ok σL fi hc hb hf ga (vcons qv at lb) pe po bn be bo kr ru inv inj fok hfk hfr CA

    land-g : ∀ {Es S U′} {l : LoopL (Kone ⊕f G)} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
               {es : Slots (μt (Kone ⊕f G) ∷ Es)} {os : Stk S} {n}
           → (q : copyPick (Kone ⊕f G) ≡ just l) → ∀ {h σ k₀}
           → InvI (es ∥ mone ∷ˢ os) r n h → BaseR (lcopy l ⨾ k) r (es ∥ mone ∷ˢ os) n σ k₀
           → Land (StepI.i-lcopy {k = k} {r = r} {es = es} {os = os} {n = n} q) σ k₀
    land-g {k = k} {es = vw t es′} q inv
           (base record { v-θ = θ ; v-pt = vp-low {Fs} ρ L@(vlow ((na ∷ en) ∥ₙ (o ∷ ns₀)) (ei , ec) K ok σL fi)
                        ; v-here = (hc , hb , hf , (((ws , ga , vt) , pe) , po) , ((bn , be) , (_ , bo))) ; v-kr = kr ; v-run = ru }
                 (_ , hfk) inj hfr fok) =
      let pp = plainAt Fs L refl refl refl
      in go q ρ na en o ns₀ ec K (plainOk Fs L pp) σL (plainFin Fs L pp) (trans hc (plainCode Fs L pp)) hb hf ga vt pe po bn be bo kr ru inv inj fok hfk hfr
            (Once.LinCore.VCode.Sim.ListCopy.Blocks.CA.copyAtO fmt bw U ncty Fs (hd na) w
               (λ rs σ′ → lowM (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) σL
               (λ rs σ′ → lowM-g (withTop {A = One} ((na ∷ en) ∥ₙ (o ∷ ns₀)) rs) k ec K σ′) (plainFin Fs L pp))

  -- ★ `o-lcopy`'s field, proved
  land-lcopy : ∀ {Es F S U′} {l : LoopL F} {k : Codeᴵ (μt F ∷ Es ∣ μt F ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (μt F ∷ Es)} {os : Stk S} {n}
             → (q : copyPick F ≡ just l) → ∀ {h σ k₀}
             → InvI (es ∥ mone ∷ˢ os) r n h → BaseR (lcopy l ⨾ k) r (es ∥ mone ∷ˢ os) n σ k₀
             → Land (StepI.i-lcopy {k = k} {r = r} {es = es} {os = os} {n = n} q) σ k₀
  land-lcopy {l = l-list} q = GG.land-g pv-list (PW.pw-list {FS} U wordOf) q
  land-lcopy {l = l-nat}  q = GG.land-g pv-nat (PW.pw-nat {FS} U wordOf) q
