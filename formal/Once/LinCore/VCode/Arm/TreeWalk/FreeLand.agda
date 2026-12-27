-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.FreeLand — plan 0.159, the other tree walks, drop D3 G4-G5: ★★ A TREE'S FREE
-- CALL LANDS. The call is tested at the call (`Lowering.nullC`, a tree's layout null: `muLay (Kone ⊕f G)`): a leaf
-- jumps to the join, which `Sim.Land.NullCall.LN.land-nfree0` lands for any callee; a node branches to the call and
-- then jumps to the join. The node side (`cellF`): the machine's call runs the free whole
-- (`FnFree.FF.free-run`), the tree's cells freed and every other word kept; the image frees the tree in one step
-- (`Image.Simulation.freeS`); at the join the caller's names, operands and return stack read the same words over the
-- freed heap (`FreeKeepsWords`, `FreeKeepsReturnStack`: the cells are the tree's own, off every other value,
-- `TopOperandOwned.off-top`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (m≤n+m)
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_; map)
open import Data.List.Properties using (++-identityʳ)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.TreeWalk.FreeLand (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LF; LF∙; μt; Kone; _⊕f_; Idf; Kzero; Kb; Kμ; _⊗f_)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl; minr; mmu; Id; freeAll)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (OutI; module OutI; loops; freeS)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (ios-erase)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module In; module ProgramW)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH)
open import Once.LinCore.Events.Semantics fmt ans bw using (ios-weave; ios-freeAll)
open import Once.LinCore.Machine.OpStep fmt ans bw using (evsOf)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; vctrls)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (hf-nh; inj-less; HFree; HFreeR)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vblock; jmp; brt; vcall; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; St; module St; flatK?; hd; Kont; Nm; _∥ₙ_; treeOf)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; bAt; module G)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (held-drop)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.TreeWalk.CoverSum fmt ans bw using (wCT)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Land.FlatCall
import Once.LinCore.VCode.Sim.Land.NullCall
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.TreeWalk.FnFree
import Once.LinCore.VCode.Trace.Residue

-- a tree's fields read: its functor a leaf or a node's (`Lowering.treeOf` reads `Kone ⊕f G` only)
tree-shape : ∀ F {pq} → treeOf F ≡ just pq → Σ LF λ G → F ≡ Kone ⊕f G
tree-shape (Kone ⊕f G)        _  = G , refl
tree-shape Idf                ()
tree-shape Kone               ()
tree-shape Kzero              ()
tree-shape (Kb _)             ()
tree-shape (Kμ _)             ()
tree-shape (Idf ⊕f _)         ()
tree-shape (Kzero ⊕f _)       ()
tree-shape (Kb _ ⊕f _)        ()
tree-shape (Kμ _ ⊕f _)        ()
tree-shape ((_ ⊕f _) ⊕f _)    ()
tree-shape ((_ ⊗f _) ⊕f _)    ()
tree-shape (_ ⊗f _)           ()

module FL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open Lowering U ncty using (callN; lowC; withTop; topO; nullK)
  open G U ncty using (KG)
  open At U ncty using (VLow; vlow; codeOf; JoinAt; module JoinAt; callNNull; bjJ)
  open Rel {FS} U wordOf using (W; cellPtr)
  open VRelW {FS} U wordOf using (VV; vcons; vmuC; vone; place)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; findFn)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷; freshV-end)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (EnvN; StkN; BelowA; belowA-up)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at; jump0)
  open Once.LinCore.VCode.Sim.Land.FlatCall.LF fmt ans bw {FS} ds f ldConst fr wordOf P using (Rest; module Rest; path-of)
  open Once.LinCore.VCode.Sim.Land.NullCall.LN fmt ans bw {FS} ds f ldConst fr wordOf P using (land-nfree0)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; kr-frame)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Freed; module Freed; Cells; module Cells; serials; jmp-step)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr P using (freed-frm)
  open Once.LinCore.VCode.Arm.TreeWalk.FnFree.FF fmt ans bw {FS} ds f ldConst fr wordOf P using (CovF; module CovF; freeF; free-run)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-1; tr-step; tr-+; res-code; steps-+)
  open Lowering U ncty using (cellOff)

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

    frZ : ∀ {F t w z nz kk σ} (JA : JoinAt F t w z nz kk σ) → St.fresh σ ≤ St.fresh (JoinAt.σz JA)
    frZ {w = w} {σ = σ} JA = subst (St.fresh σ ≤_) (sym (trans (cong St.fresh (JoinAt.σz≡ JA)) (freshV-end w (St.fresh σ))))
                                   (m≤n+m (St.fresh σ) w)

    serials-place : ∀ (θ : Id → ℕ) js → serials (map (place θ) js) ≡ map θ js
    serials-place θ []       = refl
    serials-place θ (j ∷ js) = cong (θ j ∷_) (serials-place θ js)

  ----------------------------------------------------------------------
  -- ★★ THE NODE SIDE: the branch to the call, the free's run whole (`free-run`), the jump to the join; the image
  -- frees the tree in one step (`freeS`)
  ----------------------------------------------------------------------

  cellF : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {n h k₀} {i : Id}
            {q : MV (LF∙ G (μt (Kone ⊕f G)))} {F} {kk : Kont U′} {fb₀ bl₀ cd} {e : Env} {s al sk} {wsV}
        → (C : CovF G) → cellOff (wCT G) (CovF.p C) ≡ suc (CovF.p C)
        → (θ : Id → ℕ) (ρ : Root F)
          (p : (bsig nothing (μt (Kone ⊕f G)) One , kfree (μt (Kone ⊕f G))) ∈ allK U)
          (ec : CIn k) (kg : KG kk)
        → findFn P (e-fn (nameOf (idx p))) ≡ just (freeF (idx p) (Kone ⊕f G) (CovF.p C) (CovF.qs C))
        → (en : All (λ _ → Nm) Es) (nV : Nm) (nOs : All (λ _ → Nm) S) (σL : St)
        → ∀ l₀ l₁ J (σJ : St) (js : Nm) → js ≡ []
        → cd ≡ brt (hd nV) l₀ [] l₁ []
        → bAt (St.blks F) l₁ ≡ just (vblock [] (vcall (nameOf (idx p)) nV [] ⨾ jmp J []))
        → bAt (St.blks F) J ≡ just (vblock js (proj₁ (lowC (en ∥ₙ (js ∷ nOs)) k ec kk σJ)))
        → Fin σJ (proj₂ (lowC (en ∥ₙ (js ∷ nOs)) k ec kk σJ)) F
        → St.fresh σL ≤ St.fresh σJ
        → bl₀ ≡ St.blks F → fb₀ ≡ fr (rootFun ρ)
        → EnvN (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) e en es → gets e nV ≡ just wsV
        → VV (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) (mmu {F = Kone ⊕f G} i (minr q)) wsV
        → StkN (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) e nOs os
        → BelowA (St.fresh σL) en → BelowA (St.fresh σL) nOs
        → KR (rdOf θ (vstate fb₀ bl₀ cd e (mem s al) sk)) (F , ρ) kk r sk → LocState.halted s ≡ false
        → CIn (call (kfree (μt (Kone ⊕f G))) ⨾ k) → HFree k
        → (∀ {h′} → InvH (es ∥ mmu {F = Kone ⊕f G} i (minr q) ∷ˢ os) r n h′ → Inj θ h′) → HFreeR r
        → FrameOK (vstate fb₀ bl₀ cd e (mem s al) sk) → InvI (es ∥ mmu {F = Kone ⊕f G} i (minr q) ∷ˢ os) r n h
        → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = mmu {F = Kone ⊕f G} i (minr q)} {os = os} {n = n})
               (vstate fb₀ bl₀ cd e (mem s al) sk) k₀
  cellF {G} {Es} {S} {U′} {k} {r} {es} {os} {n} {h} {k₀} {i} {q} {F} {kk} {fb₀} {bl₀} {cd} {e} {s} {al} {sk}
        Cv offP θ ρ p ec kg fF en nV nOs σL l₀ l₁ J σJ _ refl hcode b₁ bJ finJ upJ hb hf pe gV vvV pOs be bOs kr ru
        C hfk inj hfr fok inv =
    case FR of λ where
      (N , m′ , RUN , FD , T) → LANDS N m′ RUN FD T
    where
      v = mmu {F = Kone ⊕f G} i (minr q)
      fG = CovF.fG Cv
      open TC {FS} U ncty wordOf ldConst fr P fG using (tids; tids-cnt; tcells-of)
      σ = vstate fb₀ bl₀ cd e (mem s al) sk
      g = nameOf (idx p)
      cK = jmp J []
      σ₁ = vstate fb₀ bl₀ (vcall g nV [] ⨾ cK) e (mem s al) sk
      CW = cons-w vvV
      xw = cellPtr (place θ i)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ {z = false} hcode (hd-get e nV (trans gV (cong just CW))) refl ru) (jump0 _ l₁ (blk {F} bl₀ hb l₁ b₁))
      vvX : VV (θ , LocState.heapMem s , al) v (xw ∷ [])
      vvX = subst (VV _ v) CW vvV
      invH = InvI.i-h inv
      injH = inj invH
      is = map (place θ) (tids v)
      CL = tcells-of h injH (top-le es v os r invH) (InvH.i-le1 invH) vvX
      FR = free-run Cv offP (idx p) fF fb₀ bl₀ cK sk e (mem s al) nV xw θ v (trans gV (cong just CW)) vvX CL ru
      SP = serials-place θ (tids v)
      OFF = off-top θ es v os r invH injH (tids v) (tabulate (tids-cnt v))
      L′ = vlow (en ∥ₙ ([] ∷ nOs)) ec kk kg σJ finJ
      P₀ = freeS v os {k = k} {r = r} n
      stI = StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = v} {os = os} {n = n}
      R = path-of C (hf-nh hfk) (OutI.steps P₀)
                  (trans (ios-weave (OutI.woven P₀)) (trans (ios-erase (freeAll v)) (ios-freeAll v))) (OutI.lp P₀) stI
      LANDS : ∀ N m′ → stepsS P N σ₁ ≡ vstate fb₀ bl₀ cK e m′ sk → Freed (mem s al) m′ is → Tr N σ₁ → Land stI σ k₀
      LANDS N m′ RUN FD T =
        land (suc (N + 1)) (loops (Rest.path R) + k₀) (Rest.path R) (Rest.nio R) BASE refl LOG BOUND TR
        where
          σ₃ = vstate fb₀ bl₀ (codeOf F L′) e m′ sk
          E₃ : stepS P (vstate fb₀ bl₀ cK e m′ sk) ≡ σ₃
          E₃ = jmp-step fb₀ bl₀ sk J [] e m′ (blk {F} bl₀ hb J bJ) refl (Freed.f-hlt FD)
          Eq : stepsS P (suc (N + 1)) σ ≡ σ₃
          Eq = trans (cong (stepsS P (N + 1)) E₁) (trans (steps-+ N 1 σ₁) (trans (cong (stepsS P 1) RUN) E₃))
          fm = freed-frm FD
          oe = subst (λ L → OffE θ L es) (sym SP) (proj₁ OFF)
          os′ = subst (λ L → OffS θ L os) (sym SP) (proj₁ (proj₂ OFF))
          or = subst (λ L → OffR θ L r) (sym SP) (proj₂ (proj₂ OFF))
          V′ : VRelated k r (es ∥ mone ∷ˢ os) n σ₃
          V′ = record
            { v-θ = θ ; v-pt = vp-low ρ L′
            ; v-here = refl , hb , hf , (envN-frame fm en es oe pe , (([] , refl , vone) , stkN-frame fm nOs os os′ pOs))
                     , (belowA-up en be upJ , ([] , belowA-up nOs bOs upJ))
            ; v-kr = kr-frame fm or kr ; v-run = Freed.f-hlt FD }
          -- (D729) the frees mark only the cells, all below the counter
          KFREE : ∀ x → AllocState.next-heap-ref al Data.Nat.≤ x → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed al x
          KFREE x le =
            trans (cong (λ a → AllocState.freed a x) (Freed.f-al FD))
                  (Freed.f-M-miss FD x (Data.List.Relation.Unary.All.map
                     (λ lt e′ → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt le) (sym e′)) (Cells.c-below CL)))
          KP : FrameKeep σ σ₃
          KP = fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong savedOf (Freed.f-al FD)) refl refl
                  (cong AllocState.next-heap-ref (Freed.f-al FD)) KFREE
          inj′ : ∀ {h′} → InvH (es ∥ mone ∷ˢ os) r n h′ → Inj θ h′
          inj′ inv′ = inj-less injH (held-drop es v mone os r (λ _ → refl) invH inv′)
          BASE : BaseR k r (es ∥ mone ∷ˢ os) n (stepsS P (suc (N + 1)) σ) k₀
          BASE = case moved Eq V′ of λ where
            (W′ , θW′) → base W′ hfk (λ {h′} inv′ → subst (λ z → Inj z h′) (sym θW′) (inj′ inv′)) hfr
                              (subst FrameOK (sym Eq) (frame-keep KP fok))
          LOG : LocState.ev-log (locOf {FS} ldConst fr (stepsS P (suc (N + 1)) σ)) ≡ LocState.ev-log (locOf {FS} ldConst fr σ) ++ evsOf []
          LOG = trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (trans (Freed.f-log FD) (sym (++-identityʳ _)))
          BOUND : 0 + (loops (Rest.path R) + k₀) ≤ vctrls {FS} ldConst fr P (suc (N + 1)) σ + k₀
          BOUND = subst (λ z → z + k₀ ≤ vctrls {FS} ldConst fr P (suc (N + 1)) σ + k₀) (sym (Rest.zl R)) (m≤n+m k₀ _)
          TR : Tr (suc (N + 1)) σ
          TR = tr-step (λ _ → res-code σ hcode tt)
                 (subst (Tr (N + 1)) (sym E₁) (tr-+ T (subst (Tr 1) (sym RUN) (tr-1 (λ _ → tt)))))

  ----------------------------------------------------------------------
  -- ★★ THE LAND: the relation read, the join read off the lowering (`callNNull`), the leaf's side NullCall's
  ----------------------------------------------------------------------

  -- the free's facts at its key: its code's facts, its function the universe's block's
  FreeAt : LF → Set
  FreeAt G = Σ (CovF G) λ Cv → cellOff (wCT G) (CovF.p Cv) ≡ suc (CovF.p Cv)
           × (∀ (p : (bsig nothing (μt (Kone ⊕f G)) One , kfree (μt (Kone ⊕f G))) ∈ allK U)
                → findFn P (e-fn (nameOf (idx p))) ≡ just (freeF (idx p) (Kone ⊕f G) (CovF.p Cv) (CovF.qs Cv)))

  land-tfree1 : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {os : Stk S} {n σ h k₀} {i : Id}
                  {q : MV (LF∙ G (μt (Kone ⊕f G)))}
              → FreeAt G → flatK? (kfree (μt (Kone ⊕f G))) ≡ nothing
              → InvI (es ∥ mmu {F = Kone ⊕f G} i (minr q) ∷ˢ os) r n h → CIn (call (kfree (μt (Kone ⊕f G))) ⨾ k)
              → BaseR (call (kfree (μt (Kone ⊕f G))) ⨾ k) r (es ∥ mmu {F = Kone ⊕f G} i (minr q) ∷ˢ os) n σ k₀
              → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = mmu {F = Kone ⊕f G} i (minr q)} {os = os} {n = n}) σ k₀
  land-tfree1 {G} {k = k} {σ = vstate fb₀ bl₀ cd e (mem s al) sk} (Cv , offP , fF) nf inv C
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (nV ∷ nOs)) (p , ec) kk kg σL fi)
                 ; v-here = (hc , hb , hf , (pe , ((wsV , gV , vvV) , pOs)) , (be , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (ntr , hfk) inj hfr fok) =
    cellF Cv offP θ ρ p ec kg (fF p) en nV nOs σL (JoinAt.l₀ JA) (JoinAt.l₁ JA) (bjJ F σL) (JoinAt.σJ JA) (JoinAt.js JA) (JoinAt.js≡ JA)
          (trans hc (trans (cong (λ q′ → proj₁ (callN nm κ (idx p) K σL q′)) nf) (JoinAt.at JA)))
          (JoinAt.blk₁ JA) (JoinAt.blkJ JA) (JoinAt.finJ JA) (Data.Nat.Properties.≤-trans (frZ JA) (JoinAt.frJ JA))
          hb hf pe gV vvV pOs be bOs kr ru C hfk inj hfr fok inv
    where
      κ = kfree (μt (Kone ⊕f G))
      nm = en ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowC nm′ k ec kk σ′
      JA = callNNull F {c = k} nm κ (idx p) ec {kk} kg σL refl (subst (λ q′ → Fin σL (proj₂ (callN nm κ (idx p) K σL q′)) F) nf fi)

  -- ★★ A TREE'S FREE CALL LANDS: a leaf NullCall's, a node the free's run
  land-tfree : ∀ {G Es S U′} {k : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {a : MV (μt (Kone ⊕f G))}
                 {os : Stk S} {n σ h k₀}
             → FreeAt G → flatK? (kfree (μt (Kone ⊕f G))) ≡ nothing
             → InvI (es ∥ a ∷ˢ os) r n h → CIn (call (kfree (μt (Kone ⊕f G))) ⨾ k)
             → BaseR (call (kfree (μt (Kone ⊕f G))) ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
             → Land (StepI.i-call {κ = kfree (μt (Kone ⊕f G))} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-tfree {a = mmu i (minl mone)} fa nf inv C b = land-nfree0 nf inv C b
  land-tfree {a = mmu i (minr q)}    fa nf inv C b = land-tfree1 fa nf inv C b
