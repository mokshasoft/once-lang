-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyLand — plan 0.159, the other tree walks, drop D2.4: ★★ A TREE'S COPY CALL
-- LANDS. The call is tested at the call (`Lowering.nullC`, a tree's layout null): a leaf jumps to the join with its own
-- word, which `Sim.Land.NullCall.LN.land-ncopy0` lands for any callee; a node branches to the call, then jumps to the
-- join with the call's word. The node side (`cellC`): the machine's call runs the copy whole (`FnRunCopy.FRC.Copy`:
-- the image's copy at fresh blocks, `WalkSiteL.ListEnd`); the image copies the tree in one step
-- (`Image.Simulation.copyS`); `ListCopyRebuild.LR.rebuildBy` lands it from the run's end (`End`: the blocks written
-- fresh, the caller's holds kept, one-to-one with the copy's by `InjAfter.inj-after′` at the copy's trace played).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
open import Data.Nat.Properties using (m≤n+m; <⇒≢; <-≤-trans; ≤-trans; ≤-reflexive)
import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List.Base using (List; []; _∷_; _++_; upTo)
open import Data.List.Properties using (++-identityʳ)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false)
open import Data.Bool.ListAction using (all)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWrite.CopyLand (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl; minr; mmu; Id; copy)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (OutI; module OutI; copyS)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (ios-erase)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; vw)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH)
import Once.LinCore.Image.HoldsImage
open import Once.LinCore.Events.Semantics fmt ans bw using (ios-weave; ios-copy; cnt; copy-ok; OK-le1)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh; HFree; HFreeR)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.InjAfter fmt ans bw using (inj-after′)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vblock; jmp; brt; vcall; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; St; module St; flatK?; hd; Nm; _∥ₙ_; freshV)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; bAt; module G)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoverRead fmt ans bw using (module CR)
import Once.LinCore.VCode.Arm.TreeWrite.CopyCover
import Once.LinCore.VCode.Arm.TreeWrite.FnRunCopy
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.Image.Holds
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.WalkSiteL
import Once.LinCore.VCode.Sim.Land.FlatCall
import Once.LinCore.VCode.Sim.Land.NullCall
import Once.LinCore.VCode.Sim.Land.ListCopyRebuild
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Trace.Residue

module CPL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Lowering U ncty using (callJ; module TreeWrite)

  open At U ncty using (VLow; vlow; codeOf; JoinAt; module JoinAt; callJNull; bjJ; plainAt; plainCode; plainFin; plainOk)
  open Md U ncty using (Mode; lowM; okM)
  open Rel {FS} U wordOf using (W; cellPtr)
  open VRelW {FS} U wordOf using (VV; vcons; vmuC; vone; place)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; findFn)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷; gets-∷⁺; gets-++⁺; set-hit; set-miss; Below)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (CfgN; BelowA)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at; jump0)
  open Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL fmt ans bw {FS} ds f ldConst fr wordOf P using (ListEnd; module ListEnd)
  open Once.LinCore.VCode.Sim.Land.FlatCall.LF fmt ans bw {FS} ds f ldConst fr wordOf P using (Rest; module Rest; path-of)
  open Once.LinCore.VCode.Sim.Land.NullCall.LN fmt ans bw {FS} ds f ldConst fr wordOf P using (land-ncopy0)
  open Once.LinCore.VCode.Sim.Land.ListCopyRebuild.LR fmt ans bw {FS} ds f ldConst fr wordOf P using (End; rebuildBy)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (fresh-held)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; module Frm)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; module Grow)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (jmp-step)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (OpC; plainE)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-1; tr-step; tr-+; res-code; steps-+)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyCover.CC fmt ans bw U ncty using (CovCopy; module CovCopy)
  open Once.LinCore.VCode.Arm.TreeWrite.FnRunCopy.FRC fmt ans bw {FS} ds f ldConst fr wordOf P using (module Copy)

  private
    blk : ∀ {F} bl → bl ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt bl l ≡ just b
    blk {F} bl hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

    cons-w : ∀ {R G i ws} {q : MV (LF∙ G (μt (Kone ⊕f G)))} → VV R (mmu {F = Kone ⊕f G} i (minr q)) ws
           → ws ≡ cellPtr (place (proj₁ R) i) ∷ []
    cons-w (vcons _ _ _) = refl
    cons-w (vmuC () _ _ _)

    hd-get : ∀ (e : Env) ns {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
    hd-get e []       ()
    hd-get e (n ∷ ns) g =
      let (w′ , ws′ , eq , en , _) = gets-∷ e n ns g
      in trans en (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

    none : ∀ {R ws} → VV R mone ws → ws ≡ []
    none vone = refl

    -- (one held once: another held with it holds nothing)
    zero-of : ∀ {a c} → a + c ≤ 1 → 1 ≤ a → c ≡ 0
    zero-of {suc zero} {zero} _ _ = refl
    zero-of {suc zero} {suc c} (s≤s ()) _
    zero-of {suc (suc a)} (s≤s ()) _

    -- (the end's holds: the copy's beside every other)
    ar : ∀ a c b d → (a + (c + b)) + d ≡ ((a + (0 + b)) + d) + c
    ar = solve-∀

    cs : ∀ a c → a + c ≡ c + a
    cs = Data.Nat.Properties.+-comm

  ----------------------------------------------------------------------
  -- ★★ THE NODE SIDE: the branch to the call, the copy's run whole (`fnRunCopy`), the jump to the join with its
  -- word; the image copies the tree in one step (`copyS`)
  ----------------------------------------------------------------------

  cellC : ∀ {G Es S U′} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀} {es′ : Slots Es}
            {os : Stk S} {n h k₀} {i : Id} {q : MV (LF∙ G (μt (Kone ⊕f G)))} {F} {kk : Mode U′} {fb₀ bl₀ cd} {e : Env}
            {s al sk}
        → LitOK → OpC
        → (C : CovCopy G) (nA : NotFn (μt (Kone ⊕f G)))
        → all (λ w → plainE (proj₂ w))
            (TreeWrite.words 0 (wCT G) (CR.CovR.p (CR.CovCp.rd (CovCopy.cp C))) (CR.CovR.qs (CR.CovCp.rd (CovCopy.cp C))) (CR.CovR.fs (CR.CovCp.rd (CovCopy.cp C)))) ≡ true
        → (θ : Id → ℕ) (ρ : Root F)
          (p : (bsig (just (μt (Kone ⊕f G))) One (μt (Kone ⊕f G)) , kcopy (μt (Kone ⊕f G))) ∈ allK U)
          (ec : CIn k) (ok : okM kk k ≡ true)
        → findFn P (e-fn (nameOf (idx p)))
          ≡ just (TreeWrite.copyFun 0 (wCT G) (CR.CovR.p (CR.CovCp.rd (CovCopy.cp C))) (CR.CovR.qs (CR.CovCp.rd (CovCopy.cp C))) (CR.CovR.fs (CR.CovCp.rd (CovCopy.cp C)))
                                    (idx p) (0 ∷ upTo 0) (CR.CopyCode.is (CR.CovCp.cc (CovCopy.cp C)) , CR.CopyCode.fr (CR.CovCp.cc (CovCopy.cp C))))
        → (nE : Nm) (nEs : All (λ _ → Nm) Es) (nV : Nm) (nOs : All (λ _ → Nm) S) (σL : St)
        → ∀ l₀ l₁ J (σJ : St) (js : Nm) → js ≡ St.fresh σL ∷ [] → ∀ c₀
        → cd ≡ brt (hd nE) l₀ [] l₁ []
        → bAt (St.blks F) l₁ ≡ just (vblock [] (vcall (nameOf (idx p)) (nE ++ nV) (proj₁ (freshV 1 c₀)) ⨾ jmp J (proj₁ (freshV 1 c₀))))
        → bAt (St.blks F) J ≡ just (vblock js (proj₁ (lowM ((nE ∷ nEs) ∥ₙ (js ∷ nOs)) k ec kk σJ)))
        → Fin σJ (proj₂ (lowM ((nE ∷ nEs) ∥ₙ (js ∷ nOs)) k ec kk σJ)) F
        → St.fresh σL ≤ c₀ → St.fresh σL < St.fresh σJ
        → bl₀ ≡ St.blks F → fb₀ ≡ fr (rootFun ρ)
        → CfgN (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) e ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os)
        → Below (St.fresh σL) nE → BelowA (St.fresh σL) nEs → BelowA (St.fresh σL) nOs
        → KR (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) (F , ρ) kk r sk → LocState.halted s ≡ false
        → InvI (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os) r n h → CIn (call (kcopy (μt (Kone ⊕f G))) ⨾ k) → HFree k
        → (∀ {h′} → InvH (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os) r n h′ → Inj θ h′) → HFreeR r
        → FrameOK (vstate fb₀ bl₀ cd e (mem s al) sk)
        → Land (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minr q)) es′} {a = mone}
                             {os = os} {n = n}) (vstate fb₀ bl₀ cd e (mem s al) sk) k₀
  cellC {G} {Es} {S} {U′} {k} {r} {es′} {os} {n} {h} {k₀} {i} {q} {F} {kk} {fb₀} {bl₀} {cd} {e} {s} {al} {sk}
        lok oV Cc nA plW θ ρ p ec ok fF nE nEs nV nOs σL l₀ l₁ J σJ _ refl c₀ hcode b₁ bJ finJ upN xlt hb hf cfg bE bEs bOs kr ru
        inv C hfk inj hfr fok =
    case FR of λ where
      (N₁ , m′ , wR , RUN , LE , T) →
        rebuildBy {tr = tr} stI (Rest.path R) refl (Rest.nio R) refl (Rest.zl R) hfin
          ρ nE nEs nV nOs ec kk ok x x σJ finJ (Data.Nat.Properties.<⇒≤ xlt) xlt hb hf cfg bE bEs bOs kr inv (inj invh) fok hfk hfr
          (END N₁ m′ wR RUN LE T)
    where
      v = mmu {F = Kone ⊕f G} i (minr q)
      σ = vstate fb₀ bl₀ cd e (mem s al) sk
      x = St.fresh σL
      g = nameOf (idx p)
      rs = proj₁ (freshV 1 c₀)
      c′ = proj₁ (copy v n)
      tr = proj₂ (proj₂ (copy v n))
      invh = InvI.i-h inv
      pe = proj₁ cfg
      pV = proj₁ (proj₂ cfg)
      ws = proj₁ (proj₁ pe)
      vT = proj₂ (proj₂ (proj₁ pe))
      et = hd-get e nE (trans (proj₁ (proj₂ (proj₁ pe))) (cong just (cons-w vT)))
      σ₁ = vstate fb₀ bl₀ (vcall g (nE ++ nV) rs ⨾ jmp J rs) e (mem s al) sk
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ {z = false} hcode et refl ru) (jump0 _ l₁ (blk {F} bl₀ hb l₁ b₁))
      gA : gets e (nE ++ nV) ≡ just ws
      gA = trans (gets-++⁺ e nE nV (proj₁ (proj₂ (proj₁ pe))) (trans (proj₁ (proj₂ pV)) (cong just (none (proj₂ (proj₂ pV))))))
                 (cong just (++-identityʳ ws))
      FR = Copy.fnRunCopy lok (λ {s₀} {x₀} {y₀} → oV {s₀} {x₀} {y₀}) Cc nA (idx p) plW fF
             fb₀ bl₀ (jmp J rs) sk e (mem s al) (nE ++ nV) c₀ ws θ v n gA vT (proj₁ fok) ru

      -- ★ the image: the copy in one step
      stI = StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw v es′} {a = mone} {os = os} {n = n}
      P₀ = copyS v {es = vw v es′} refl os {k = k} {r = r} n
      R = path-of C (hf-nh hfk) (OutI.steps P₀)
                  (trans (ios-weave (OutI.woven P₀)) (trans (ios-erase tr) (ios-copy v n))) (OutI.lp P₀) stI

      -- ★ the copy's trace played: the holds before and the copy's, each once
      CO = copy-ok v n h (InvH.i-above invh)
      play-eq = proj₂ CO
      play-le1 : ∀ k′ → _
      play-le1 k′ = OK-le1 tr h (proj₁ CO) (InvH.i-le1 invh) k′
      hfin : ∀ {h′} → InvH (vw v es′ ∥ c′ ∷ˢ os) r (proj₁ (proj₂ (copy v n))) h′ → ∀ k′ → h′ k′ ≤ _
      hfin inv′ k′ = ≤-reflexive (trans (InvH.i-exact inv′ k′)
                       (trans (ar (Once.LinCore.Image.Holds.own fmt ans bw es′ k′) (cnt c′ k′) (Once.LinCore.Image.Holds.held fmt ans bw os k′) (Once.LinCore.Image.HoldsImage.OwnR fmt ans bw r k′)) (trans (cong (_+ cnt c′ k′) (sym (InvH.i-exact invh k′))) (sym (play-eq k′)))))

      END : ∀ N₁ m′ wR → stepsS P N₁ σ₁ ≡ vstate fb₀ bl₀ (jmp J rs) (set e c₀ wR) m′ sk → ListEnd (mem s al) m′ θ mone n c′ wR → Tr N₁ σ₁
          → End σ θ h c′ tr x x (proj₁ (lowM ((nE ∷ nEs) ∥ₙ ((x ∷ []) ∷ nOs)) k ec kk σJ))
      END N₁ m′ wR RUN LE T = record
        { N = suc (N₁ + 1) ; e′ = set (set e c₀ wR) x wR ; m′ = m′ ; eq = Eq
        ; keep = λ k′ lt → trans (set-miss (set e c₀ wR) x wR k′ (<⇒≢ lt)) (set-miss e c₀ wR k′ (<⇒≢ (<-≤-trans lt upN)))
        ; θ′ = ListEnd.θ′ LE ; wt′ = wR ; ex = set-hit (set e c₀ wR) x wR ; vvc = ListEnd.vv LE
        ; al₁ = ListEnd.al₁ LE ; L = ListEnd.L LE ; gr = ListEnd.gr LE ; fm = ListEnd.fm LE
        ; wrt = Data.List.Relation.Unary.All.map new (ListEnd.wrt LE)
        ; sl = ListEnd.slots LE ; sv = ListEnd.saved LE
        ; ctr = ≤-trans (proj₁ (proj₁ fok)) nxle , λ y le → trans (ListEnd.kfree′ LE y le) (proj₂ (proj₁ fok) y (≤-trans nxle le))
        ; hal = ListEnd.hlt LE ; lg = ListEnd.log LE
        ; agθ = λ k′ p′ → ListEnd.keepθ LE k′ (zero-of (subst (_≤ 1) (play-eq k′) (play-le1 k′)) p′)
        ; ij = inj-after′ (vw v es′) mone c′ os r invh (inj invh) (fresh-held {nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)} cfg kr invh)
                 (λ k′ → trans (play-eq k′) (trans (cong (_+ cnt c′ k′) (InvH.i-exact invh k′)) (cs _ (cnt c′ k′))))
                 play-le1
                 (ListEnd.keepθ LE) (ListEnd.injW LE) (ListEnd.plc LE)
        ; trc = tr-step (λ _ → res-code σ hcode tt)
                  (subst (Tr (N₁ + 1)) (sym E₁) (tr-+ T (subst (Tr 1) (sym RUN) (tr-1 (λ _ → tt))))) }
        where
          cX = proj₁ (lowM ((nE ∷ nEs) ∥ₙ ((x ∷ []) ∷ nOs)) k ec kk σJ)
          E₃ : stepS P (vstate fb₀ bl₀ (jmp J rs) (set e c₀ wR) m′ sk) ≡ vstate fb₀ bl₀ cX (set (set e c₀ wR) x wR) m′ sk
          E₃ = jmp-step fb₀ bl₀ sk J rs (set e c₀ wR) m′ (blk {F} bl₀ hb J bJ) (gets-∷⁺ (set e c₀ wR) c₀ [] (set-hit e c₀ wR) refl) (ListEnd.hlt LE)
          Eq : stepsS P (suc (N₁ + 1)) σ ≡ vstate fb₀ bl₀ cX (set (set e c₀ wR) x wR) m′ sk
          Eq = trans (cong (stepsS P (N₁ + 1)) E₁) (trans (steps-+ N₁ 1 σ₁) (trans (cong (stepsS P 1) RUN) E₃))
          new : ∀ {b} → Once.LinCore.VCode.Sim.Step.WalkSiteL.WSL.OldOrNew fmt ans bw {FS} ds f ldConst fr wordOf P θ mone (AllocState.next-heap-ref al) b
              → AllocState.next-heap-ref al ≤ b
          new (inj₁ (_ , () , _))
          new (inj₂ le) = le
          nxle : AllocState.next-heap-ref al ≤ AllocState.next-heap-ref (Mem.alloc m′)
          nxle = ≤-trans (Grow.g-next (ListEnd.gr LE)) (≤-reflexive (sym (Frm.a-next (ListEnd.fm LE))))

  ----------------------------------------------------------------------
  -- ★★ THE LAND: the relation read, the join read off the lowering (`callJNull`), the leaf's side NullCall's
  ----------------------------------------------------------------------

  -- the copy's facts at its key: its cover, its words plain, its function the universe's block's
  CopyAt : LF → Set
  CopyAt G = Σ (CovCopy G) λ Cc → NotFn (μt (Kone ⊕f G))
           × (all (λ w → plainE (proj₂ w))
                (TreeWrite.words 0 (wCT G) (CR.CovR.p (CR.CovCp.rd (CovCopy.cp Cc))) (CR.CovR.qs (CR.CovCp.rd (CovCopy.cp Cc))) (CR.CovR.fs (CR.CovCp.rd (CovCopy.cp Cc)))) ≡ true)
           × (∀ (p : (bsig (just (μt (Kone ⊕f G))) One (μt (Kone ⊕f G)) , kcopy (μt (Kone ⊕f G))) ∈ allK U)
                → findFn P (e-fn (nameOf (idx p)))
                  ≡ just (TreeWrite.copyFun 0 (wCT G) (CR.CovR.p (CR.CovCp.rd (CovCopy.cp Cc))) (CR.CovR.qs (CR.CovCp.rd (CovCopy.cp Cc))) (CR.CovR.fs (CR.CovCp.rd (CovCopy.cp Cc)))
                                            (idx p) (0 ∷ upTo 0) (CR.CopyCode.is (CR.CovCp.cc (CovCopy.cp Cc)) , CR.CopyCode.fr (CR.CovCp.cc (CovCopy.cp Cc)))))

  land-tcopy1 : ∀ {G Es S U′} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀} {es′ : Slots Es}
                  {os : Stk S} {n σ h k₀} {i : Id} {q : MV (LF∙ G (μt (Kone ⊕f G)))}
              → LitOK → OpC → CopyAt G → flatK? (kcopy (μt (Kone ⊕f G))) ≡ nothing
              → InvI (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os) r n h → CIn (call (kcopy (μt (Kone ⊕f G))) ⨾ k)
              → BaseR (call (kcopy (μt (Kone ⊕f G))) ⨾ k) r (vw (mmu {F = Kone ⊕f G} i (minr q)) es′ ∥ mone ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw (mmu {F = Kone ⊕f G} i (minr q)) es′} {a = mone}
                                   {os = os} {n = n}) σ k₀
  land-tcopy1 {G} {k = k} {σ = vstate fb₀ bl₀ cd e (mem s al) sk} lok oV (Cc , nA , plW , fF) nf inv C
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (p , ec) kk ok σL fi)
                 ; v-here = (hc , hb , hf , cfg , ((bE , bEs) , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr fok) =
    cellC lok (λ {s₀} {x₀} {y₀} → oV {s₀} {x₀} {y₀}) Cc nA plW θ ρ p ec (plainOk F L pp) (fF p) nE nEs nV nOs σL (JoinAt.l₀ JA) (JoinAt.l₁ JA) (bjJ F σL) (JoinAt.σJ JA) (JoinAt.js JA) (JoinAt.js≡ JA)
          (St.fresh (JoinAt.σn JA))
          (trans hc (trans (plainCode F L pp) (trans (cong (λ q′ → proj₁ (callJ nm κ (idx p) K σL q′)) nf) (JoinAt.at JA))))
          (JoinAt.blk₁ JA) (JoinAt.blkJ JA) (JoinAt.finJ JA)
          (Data.Nat.Properties.<⇒≤ (≤-trans lz (JoinAt.frN JA))) (≤-trans lz (JoinAt.frJ JA))
          hb hf cfg bE bEs bOs kr ru inv C hfk inj hfr fok
    where
      pp = plainAt F L refl refl refl
      κ = kcopy (μt (Kone ⊕f G))
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowM nm′ k ec kk σ′
      JA = callJNull F {c = k} nm κ (idx p) ec kk σL refl (subst (λ q′ → Fin σL (proj₂ (callJ nm κ (idx p) K σL q′)) F) nf (plainFin F L pp))
      lz : St.fresh σL < St.fresh (JoinAt.σz JA)
      lz = ≤-reflexive (cong St.fresh (sym (JoinAt.σz≡ JA)))

  -- ★★ A TREE'S COPY CALL LANDS: a leaf NullCall's, a node the copy's run
  land-tcopy : ∀ {G Es S U′} {k : Codeᴵ (μt (Kone ⊕f G) ∷ Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀} {es′ : Slots Es}
                 {a : MV (μt (Kone ⊕f G))} {os : Stk S} {n σ h k₀}
             → LitOK → OpC → CopyAt G → flatK? (kcopy (μt (Kone ⊕f G))) ≡ nothing
             → InvI (vw a es′ ∥ mone ∷ˢ os) r n h → CIn (call (kcopy (μt (Kone ⊕f G))) ⨾ k)
             → BaseR (call (kcopy (μt (Kone ⊕f G))) ⨾ k) r (vw a es′ ∥ mone ∷ˢ os) n σ k₀
             → Land (StepI.i-call {κ = kcopy (μt (Kone ⊕f G))} {k = k} {r = r} {es = vw a es′} {a = mone} {os = os} {n = n}) σ k₀
  land-tcopy {a = mmu i (minl mone)} lok oV ca nf inv C b = land-ncopy0 nf inv C b
  land-tcopy {a = mmu i (minr q)}    lok oV ca nf inv C b = land-tcopy1 lok (λ {s₀} {x₀} {y₀} → oV {s₀} {x₀} {y₀}) ca nf inv C b
