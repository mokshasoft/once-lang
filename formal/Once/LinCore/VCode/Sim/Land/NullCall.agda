-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.NullCall — plan 0.159 tree T4: ★ A CALL TESTED AT THE CALL. A null-nil list's copy
-- or free (`Lowering.nullK`) is lowered as a branch on the list's word (`Lowering.nullC`, `brt`) to two blocks
-- and a join (`At.callJNull`/`callNNull`, `JoinAt`):
--
--   * the null list: the image runs the copy (free) block whole (`Image.Simulation.copyS`/`freeS`; the path
--     after the call, `Land.FlatCall.path-of`); the machine jumps to the join with the null word (a free: no
--     word). The copy is a fresh id placed at 0 (`ListCopy.Placement.extC`, landed by
--     `Land.ListCopyRebuild.rebuildBy`); the free keeps every name and the placement;
--   * a cell: the branch, then the call (`Step.BlockCall.enterJ`/`enterN`), the caller suspended at the jump to
--     the join (`Relation.Rsm.rsm-jmp`; its return is `Step.BlockReturn`'s second case).
--
-- `land-callT` dispatches: a call tested here, else `Step.BlockCall.land-callB`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; z≤n; s≤s)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; ≤-refl; ≤-reflexive; <⇒≢; m≤n+m; n≤1+n; +-monoˡ-≤; +-monoʳ-≤; +-identityʳ)
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
import Data.List.Properties
import Data.Empty
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; SV-Tag)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Sim.Land.NullCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy; LF; μt; Kone; _⊕f_; Zero; _⊗t_; _⊕t_; Bt; Ct; Fn; Nu)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl; minr; mmu; copy; Id; serial; freeAll)
open import Once.LinCore.Image.Machine fmt bw
  using (Codeᴵ; _⨾_; call; Key; BSig; module BSig; bsig; _⊳_; kbody1; kbodyω; kobs; kfold; kbfold; kcopy; kfree; ktr1; ktrω; ktro; ktrc; ktrf; blockᴵ)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; frm)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; StepsI; OutI; module OutI; loops; copyS; freeS)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (ios-erase)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see; vw; []ᵉ; []ˢ; Cfg)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH; OwnR)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; ios; ios-weave; ios-freeAll; ios-copy; δ; play)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh; inj-less; NotTr; HFree; HFreeR)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.BlockCode fmt ans bw using (hf-block)
open import Once.LinCore.VCode.Sim.Step.NodeInNullNil fmt ans bw using (null-inv)
open import Once.LinCore.VCode.Sim.ListCopy.Placement fmt ans bw using (extC; extC-yes; extC-no; extC-inj0)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; jmp; brt; vcall; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
  using (Nm; Nms; module Nms; _∥ₙ_; St; module St; hd; freshV; freshN; flatK?; nullL; muLay; lay-null; lay-cell; module Lowering)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; bAt)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Sim.Step.BlockCall
import Once.LinCore.VCode.Sim.Land.FlatCall
import Once.LinCore.VCode.Sim.Land.ListCopyRebuild
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Trace.Residue

module LN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Lowering U ncty using (callJ; callN; lowC; nullK; withTop; topO; topE; nullZ; nullNZ)
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; callNNull; callJNull; bjJ; bjS₃; if-true)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; vnil; vcons; vmuC; vone; vv-len; θR)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; findFn)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷; set-hit; set-miss; freshV-below; freshV-ge)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (EnvN; StkN; BelowA; BelowN; belowA-up)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at; jump0)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)
  open Once.LinCore.VCode.Sim.Step.BlockCall.SB fmt ans bw {FS} ds f ldConst fr wordOf P
    using (Entered; module Entered; enterJ; enterN; enteredBase; land-callB)
  open Once.LinCore.VCode.Sim.Land.FlatCall.LF fmt ans bw {FS} ds f ldConst fr wordOf P using (Rest; module Rest; path-of)
  open Once.LinCore.VCode.Sim.Land.ListCopyRebuild.LR fmt ans bw {FS} ds f ldConst fr wordOf P using (End; rebuildBy)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-1; tr-step; res-code)

  ----------------------------------------------------------------------
  -- 1. THE KEYS TESTED AT THE CALL: a null-nil list's copy or free
  ----------------------------------------------------------------------

  data NullV : ∀ {σ} → Key σ → Set where
    nv-copy : ∀ G → NullV (kcopy (μt (Kone ⊕f G)))
    nv-free : ∀ G → NullV (kfree (μt (Kone ⊕f G)))

  private
    nl : ∀ x → nullL x ≡ true → x ≡ lay-null
    nl lay-null _ = refl
    nl lay-cell ()

    nvC : ∀ F → Σ LF (λ G → F ≡ Kone ⊕f G) → NullV (kcopy (μt F))
    nvC _ (G , refl) = nv-copy G

    nvF : ∀ F → Σ LF (λ G → F ≡ Kone ⊕f G) → NullV (kfree (μt F))
    nvF _ (G , refl) = nv-free G

  nullV : ∀ {σ} (κ : Key σ) → nullK κ ≡ true → NullV κ
  nullV (kcopy (μt F)) e = nvC F (null-inv F (nl (muLay F) e))
  nullV (kfree (μt F)) e = nvF F (null-inv F (nl (muLay F) e))
  nullV (kbody1 _ _ _) ()
  nullV (kbodyω _ _ _) ()
  nullV (kobs _ _ _) ()
  nullV (kfold _ _ _) ()
  nullV (kbfold _ _ _ _) ()
  nullV (ktr1 _ _ _) ()
  nullV (ktrω _ _ _) ()
  nullV (ktro _ _ _) ()
  nullV (ktrc _ _) ()
  nullV (ktrf _ _) ()
  nullV (kcopy One) ()
  nullV (kcopy Zero) ()
  nullV (kcopy (_ ⊗t _)) ()
  nullV (kcopy (_ ⊕t _)) ()
  nullV (kcopy (Bt _)) ()
  nullV (kcopy (Ct _ _)) ()
  nullV (kcopy (Fn _ _ _ _)) ()
  nullV (kcopy (Nu _)) ()
  nullV (kfree One) ()
  nullV (kfree Zero) ()
  nullV (kfree (_ ⊗t _)) ()
  nullV (kfree (_ ⊕t _)) ()
  nullV (kfree (Bt _)) ()
  nullV (kfree (Ct _ _)) ()
  nullV (kfree (Fn _ _ _ _)) ()
  nullV (kfree (Nu _)) ()

  ----------------------------------------------------------------------
  -- 2. MACHINE FACTS
  ----------------------------------------------------------------------

  private
    hd-get : ∀ (e : Env) ns {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
    hd-get e []       ()
    hd-get e (n ∷ ns) g =
      let (w′ , ws′ , eq , en , _) = gets-∷ e n ns g
      in trans en (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

    -- a nil's words: its tag 0, its placement 0
    nil-w : ∀ {R G i ws} → VV R (mmu {F = Kone ⊕f G} i (minl mone)) ws → (ws ≡ SV-Tag 0 ∷ []) × (θR R i ≡ 0)
    nil-w (vnil z) = refl , z
    nil-w (vmuC () _ _ _)

    blk : ∀ {F} bl → bl ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt bl l ≡ just b
    blk {F} bl hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

    -- (the held counts: a free of a null node holds less; a copy of one holds the fresh node more)
    le-free : ∀ a d b c → a + (0 + b) + c ≤ a + ((d + 0) + b) + c
    le-free a d b c = +-monoˡ-≤ c (+-monoʳ-≤ a (+-monoˡ-≤ b z≤n))

    eq-copy : ∀ a d b c → a + ((d + 0) + b) + c ≡ (a + (0 + b) + c) + d
    eq-copy = solve-∀

    -- a held id's serial is below the counter
    held-ser : ∀ {sh U′} {m : Cfg sh} {r : Ret U′ T₀} {n h} → InvH m r n h → ∀ i → 1 ≤ h i → serial i < n
    held-ser inv i p = Data.Nat.Properties.≰⇒> (λ le → zpos (InvH.i-above inv i le) p)
      where
        zpos : ∀ {x} → x ≡ 0 → 1 ≤ x → Data.Empty.⊥
        zpos refl ()

  ----------------------------------------------------------------------
  -- 3. ★ A NULL LIST'S FREE: the image frees it whole; the machine takes the null side, then the join (no
  -- word); every name kept, the placement kept
  ----------------------------------------------------------------------

  land-nfree0 : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {n σ h k₀} {i : Id}
              → nullK (kfree (μt (Kone ⊕f G))) ≡ true → flatK? (kfree (μt (Kone ⊕f G))) ≡ nothing
              → InvI (es ∥ mmu i (minl mone) ∷ˢ os) r n h → CIn (call (kfree (μt (Kone ⊕f G))) ⨾ k)
              → BaseR (call (kfree (μt (Kone ⊕f G))) ⨾ k) r (es ∥ mmu i (minl mone) ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = mmu i (minl mone)} {os = os} {n = n}) σ k₀
  land-nfree0 {G} {Es} {S} {U′} {k} {r} {es} {os} {n} {vstate fb₀ bl₀ cd e m sk} {h} {k₀} {i} nk nf inv C
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (nV ∷ nOs)) (p , ec) kk kg σL fi)
                 ; v-here = (hc , hb , hf , (pe , ((wsV , gV , vvV) , pOs)) , (be , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr fok) =
    case moved Eq V′ of λ where
      (W′ , θW′) →
        land 2 (loops (Rest.path R) + k₀) (Rest.path R) (Rest.nio R)
         (base W′ hfk (λ {h′} inv′ → subst (λ z → Inj z h′) (sym θW′) (inj′ inv′)) hfr (subst FrameOK (sym Eq) fok)) refl
         (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _)))
         (subst (λ z → z + k₀ ≤ _) (sym (Rest.zl R)) (m≤n+m k₀ _)) TR
    where
      κ = kfree (μt (Kone ⊕f G))
      a = mmu {F = Kone ⊕f G} i (minl mone)
      σ = vstate fb₀ bl₀ cd e m sk
      nm = en ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowC nm′ k ec kk σ′
      JA = callNNull F {c = k} nm κ (idx p) ec {kk} kg σL nk (subst (λ q → Fin σL (proj₂ (callN nm κ (idx p) K σL q)) F) nf fi)
      J = bjJ F σL
      hcode : cd ≡ brt (hd nV) (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      hcode = trans hc (trans (cong (λ q → proj₁ (callN nm κ (idx p) K σL q)) nf) (JoinAt.at JA))
      σ₁ = vstate fb₀ bl₀ (jmp J []) e m sk
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ {z = true} hcode (hd-get e nV (trans gV (cong just (proj₁ (nil-w vvV))))) refl ru) (jump0 σ (JoinAt.l₀ JA) (blk {F} bl₀ hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)))
      L′ = vlow (withTop nm (JoinAt.js JA)) ec kk kg (JoinAt.σJ JA) (JoinAt.finJ JA)
      σ₂ = vstate fb₀ bl₀ (codeOf F L′) e m sk
      E₂ : stepS P σ₁ ≡ σ₂
      E₂ = trans (jmp-at σ₁ refl ru) (jump-at σ₁ J [] {ws = []} (blk {F} bl₀ hb J (JoinAt.blkJ JA)) refl)
      Eq : stepsS P 2 σ ≡ σ₂
      Eq = trans (cong (stepsS P 1) E₁) E₂
      TR : Tr 2 σ
      TR = tr-step (λ _ → res-code σ hcode tt) (subst (Tr 1) (sym E₁) (tr-1 (λ _ → tt)))
      up : St.fresh σL ≤ St.fresh (JoinAt.σJ JA)
      up = JoinAt.frJ JA
      V′ : VRelated k r (es ∥ mone ∷ˢ os) n σ₂
      V′ = record
        { v-θ = θ ; v-pt = vp-low ρ L′
        ; v-here = refl , hb , hf , (pe , (([] , refl , vone) , pOs)) , (belowA-up en be up , ([] , belowA-up nOs bOs up))
        ; v-kr = kr ; v-run = ru }
      P₀ = freeS a os {k = k} {r = r} n
      stI = StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}
      R = path-of C (hf-nh hfk) (OutI.steps P₀)
                  (trans (ios-weave (OutI.woven P₀)) (trans (ios-erase (freeAll a)) (ios-freeAll a))) (OutI.lp P₀) stI
      inj′ : ∀ {h′} → InvH (es ∥ mone ∷ˢ os) r n h′ → Inj θ h′
      inj′ inv′ = inj-less (inj (InvI.i-h inv)) (λ i′ →
        subst₂ _≤_ (sym (InvH.i-exact inv′ i′)) (sym (InvH.i-exact (InvI.i-h inv) i′))
               (le-free (own es i′) (δ i i′) (held os i′) (OwnR r i′)))
