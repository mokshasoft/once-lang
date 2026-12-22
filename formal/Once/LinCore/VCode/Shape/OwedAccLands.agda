-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.OwedAccLands — plan 0.159 arm 3 (foldl): ★ WHAT THE ACCUMULATOR SITE OWES THE LOWERING'S
-- SIMULATION, as one postulate — for the programs that have a key with an accumulator entry (`noAcc?`), decided per
-- program as `Shape.NoArm.noArm?` is. The landing itself is proved (`Sim.Base.AccSite.land-acc`); what is owed is each
-- key's part (`SiteOwed`: the core's run of the site, the machine's call of the entry, an answer of no cell).
--
-- At an `unpair` whose site is on (`Lowering.siteOn?`: `unpair ⨾ call κ ⨾ pair ⨾ oncify ⨾ icall`, κ's fold with an
-- entry), the machine's one call of the entry `a<j>` runs the walk whole; the image's path is the fold's block, the
-- pair, and the closure's call (`VCode.Sim.Base.Assembly.BB.AccLands`). The walk's proof (its loop invariant against
-- the image's fold-then-call) discharges it; a program with no entry owes nothing here (the site is never on).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.Bool.Properties
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Bool.Base using (Bool; true; false; not; _∧_)
open import Data.Empty using (⊥-elim)
open import Data.Maybe.Base using (is-just)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym; trans)
import Data.Nat
import Data.Nat.Properties
open import Once.IR.Semantics.Trace using (Interp)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (LocState; Registers; AbstractTrace; RegOps)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Shape.OwedAccLands (Mach : FrameSemantics) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax (fs-numerics Mach) using (One; Defs; LTm; Sig; sdom; scod; ⌜_⌝; toF)
open import Once.LinCore.Image.Machine (fs-numerics Mach) bw using (Codeᴵ; _⨾_; unpair; Key; BSig; _⊳_)
open import Once.LinCore.Image.Configurations (fs-numerics Mach) bw using (_∣_)
open import Once.LinCore.Image.Run (fs-numerics Mach) (fs-ffi Mach) bw using (Ret; StepI; Shuffle)
open import Once.LinCore.Image.HoldsImage (fs-numerics Mach) (fs-ffi Mach) bw using (InvI)
open import Once.LinCore.Image.Universe (fs-numerics Mach) bw using (Univ; module Univ; module Program; module In; AKey; allK; univ; module ProgramW; cty)
open import Once.LinCore.Lower (fs-numerics Mach) bw using (idx)
open import Once.LinCore.Core.Values (fs-numerics Mach) bw using (MV; mvF)
open import Once.LinCore.Core.Meaning (fs-numerics Mach) (fs-ffi Mach) using (opF)
open import Once.LinCore.Events.Semantics (fs-numerics Mach) (fs-ffi Mach) bw using (er; OpPath; halted)
open import Once.LinCore.Events.Total (fs-numerics Mach) (fs-ffi Mach) bw using (WTr)
open import Once.LinCore.Machine.OpStep (fs-numerics Mach) (fs-ffi Mach) bw using (module Agree; evsOf)
open import Once.LinCore.Machine.Literals Mach bw using (ldConst; wordOf)
open import Once.LinCore.VCode.Compile.Lower (fs-numerics Mach) bw using (module Lowering)
import Once.LinCore.Events.BudgetSound
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Lowering.PointLowering
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Base.Assembly
import Once.LinCore.VCode.Apex.Instance
import Once.LinCore.VCode.Sim.Base.AccSite

-- ★ (the narrowing) no key of a universe has an accumulator entry, at its index; decided by a walk beside the indices
module NoAcc (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) where
  open Lowering U ncty using (accFn₀; CaV; ca-k; ca-o; caV; SgV; sg-j; sg-o; sgV; PoV; po-k; po-o; poV; siteOnA; siteOnB; siteOnC; siteOn?)
  open In U using (CIn)

  NoEntry : AKey → Set
  NoEntry (σ , κ) = is-just (accFn₀ κ) ≡ false

  NoAcc : Set
  NoAcc = All NoEntry (allK U)

  noEntry? : ∀ a → Dec (NoEntry a)
  noEntry? (σ , κ) = Data.Bool.Properties._≟_ (is-just (accFn₀ κ)) false

  noAcc? : Dec NoAcc
  noAcc? = Data.List.Relation.Unary.All.all? noEntry? (allK U)

  -- a site on names a key with an entry
  AccKey : Set
  AccKey = Σ AKey λ a → a ∈ allK U × is-just (accFn₀ (proj₂ a)) ≡ true

  private
    t≢f : true ≡ false → Data.Empty.⊥
    t≢f ()

  siteOnC-key : ∀ {σ sh T} j (κ : Key σ) (c : Codeᴵ sh T) (v : PoV c) → siteOnC j κ c v ≡ true → is-just (accFn₀ κ) ≡ true
  siteOnC-key j κ _ (po-k c) e = e
  siteOnC-key j κ c po-o     ()

  siteOnB-key : ∀ {Es B S T σ} (κ : Key σ) (κ∈ : (σ , κ) ∈ allK U) (c : Codeᴵ (BSig.top σ ⊳ Es ∣ BSig.cod σ ∷ B ∷ S) T) (v : SgV σ)
              → siteOnB κ κ∈ c v ≡ true → AccKey
  siteOnB-key κ κ∈ c (sg-j E X C) e = _ , κ∈ , siteOnC-key (idx κ∈) κ c (poV c) e
  siteOnB-key κ κ∈ c sg-o         ()

  siteOnA-key : ∀ {Es A B S T} (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (ec : CIn c) (v : CaV c) → siteOnA c ec v ≡ true → AccKey
  siteOnA-key _ ec (ca-k {σ = s} κ c) e = siteOnB-key κ (proj₁ ec) c (sgV s) e
  siteOnA-key c ec ca-o               ()

  -- ★ with no entry, no site is on
  no-site : NoAcc → ∀ {Es A B S T} (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (ec : CIn c) → siteOn? c ec ≡ true → Data.Empty.⊥
  no-site na c ec e = let k = siteOnA-key c ec (caV c) e in
    t≢f (trans (sym (proj₂ (proj₂ k))) (Data.List.Relation.Unary.All.lookup na (proj₁ (proj₂ k))))

module Lands {Γ} (ds : Defs Γ) (f : LTm Γ One One) (k : ℕ) (ro : RegOps) (ι : Interp)
             (o-op : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀ tp L L′}
                   → OpPath (opF s (toF (sdom s) (er x))) tp (inj₁ y₀)
                   → WTr (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) L tp L′
                   → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs) ≡ L
                   → Agree.OpVal {Mach} (Program.U ds f) wordOf s x (mvF (scod s) y₀) (evsOf tp) fs)
             (o-opend : ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {tp L L′} → s ∈ Univ.ops (Program.U ds f)
                   → OpPath (opF s (toF (sdom s) (er x))) tp (inj₂ halted)
                   → WTr (Once.LinCore.Events.BudgetSound.W.Wι (fs-numerics Mach) (fs-ffi Mach) bw ι) L tp L′
                   → ∀ fs → LocState.ev-log (FlatMachine.FlatState.floc {Mach} fs) ≡ L
                   → Agree.OpHalt {Mach} (Program.U ds f) wordOf s x (evsOf tp) fs)
             (entry-frame : FrameSemantics.Frame Mach) (entry-regs : Registers Mach) (image : AbstractTrace) where
  private
    module PW = ProgramW ds f (univ ds f) refl
    module NA = NoAcc (univ ds f) PW.ncty
    module VR = Once.LinCore.VCode.Sim.Relation.R (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf
    module BR = Once.LinCore.VCode.Sim.Base.Relation.BR (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf

  AccLandsI : Set
  AccLandsI = Once.LinCore.VCode.Sim.Base.Assembly.BB.AccLands (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf ι (λ {s} {x} {y₀} {tp} {L} {L′} → o-op {s} {x} {y₀} {tp} {L} {L′}) (λ {s} {x} {tp} {L} {L′} → o-opend {s} {x} {tp} {L} {L′}) (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.m₀ Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fP Mach bw ds f k ro entry-frame entry-regs image) (Once.LinCore.VCode.Apex.Instance.I.fL Mach bw ds f k ro entry-frame entry-regs image)

  private
    module SA = Once.LinCore.VCode.Sim.Base.AccSite.SA (fs-numerics Mach) (fs-ffi Mach) bw {Mach} ds f ldConst (Once.LinCore.VCode.Apex.Instance.I.fr Mach bw ds f k ro entry-frame entry-regs image) wordOf (Once.LinCore.VCode.Apex.Instance.I.Pv Mach bw ds f k ro entry-frame entry-regs image)

  -- ★★ what the walk's proof owes, at a program with an entry: each key's core run, the machine's call of its entry,
  -- an answer of no cell (`Sim.Base.AccSite.SiteOwed`)
  postulate
    owes-owed : SA.Owes

  private
    t≢f : true ≡ false → Data.Empty.⊥
    t≢f ()

  -- (the narrowing) with no entry, nothing is owed
  owes-none : NA.NoAcc → SA.Owes
  owes-none na = record
    { owes-f = λ p e → ⊥-elim (t≢f (trans (sym e) (Data.List.Relation.Unary.All.lookup na p)))
    ; owes-b = λ p e → ⊥-elim (t≢f (trans (sym e) (Data.List.Relation.Unary.All.lookup na p))) }

  owes : SA.Owes
  owes = by NA.noAcc?
    where
      by : Dec NA.NoAcc → SA.Owes
      by (yes na) = owes-none na
      by (no _)   = owes-owed

  acc-lands : AccLandsI
  acc-lands = SA.land-acc owes
