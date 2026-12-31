-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.BlockCall (was `VStepCallB`, T4b) — plan 0.159 R2c (D724): ★ A BLOCK'S CALL
-- (`StepI.i-call`) on the machine and in the base relation, for a key the
-- program's functions hold as the block's own lowering (`lowBlock`: every
-- key but a recognised sum fold's, whose arm `VCode.Sim.Base.FoldCall` runs whole). One
-- step (`vcall`): the callee found by its index's name, its parameters the
-- caller's top view's then the argument's words, its frame entered
-- (`enterM`: the heap and the blocks untouched, so `Frm` with nothing
-- freed), the caller suspended at its next point with the result's fresh
-- names (`kr-call`, D723); the callee at its block root's start.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
import Data.Nat
open import Data.Nat.Properties using (m≤n+m)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (e-fn)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Sim.Step.BlockCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Core.Values fmt bw using (wsz; MV; Id)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Key; BSig; module BSig; bsig; call; _⨾_; blockᴵ; _⊳_)
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; frm)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; []ᵉ; vw; Stk; []ˢ; _∷ˢ_; see; Cfg)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep; NotTr; HFree; HFreeR; NoAlloc)
open import Once.LinCore.VCode.Sim.BlockCode fmt ans bw using (hf-block)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vcall; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; Nms; module Nms; _∥ₙ_; St; module St; freshV; flatK?; module Lowering)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Trace.Residue

module SB {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-in)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; callJNext; callNNext; module Next; plainAt; plainCode; plainFin; plainOk)
  open Md U ncty using (lowM)
  open Lowering U ncty using (callJ; callN; lowC; nullK; tlA)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (vv-len; VV)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; enterM; susp; findFn; ∅; callS; faultS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (gets-sets-fresh; gets-sets-below; gets-++⁺; freshV-ge; freshV-below; freshV-len; freshV-end; below-up; sets-++)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (envN-see; belowA-up; EnvN; StkN; BelowA; BelowN)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; off[]; offE[]; offS[]; offR[])
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (tr-1; VRes)

  ----------------------------------------------------------------------
  -- 1. THE FRAMES: entering keeps the heap and the blocks
  ----------------------------------------------------------------------

  private
    frm-enter : ∀ (H : HeapLocation → Maybe W) b (al : AllocState {FS})
              → Frm H H al (FlatMachine.grow-frame {FS} b (FlatMachine.enter-call {FS} al)) []
    frm-enter H b al = record { h-miss = λ _ _ → refl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }

    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (m≤n+m c w)

  ----------------------------------------------------------------------
  -- 2. ★ THE CALL'S STEP at `vcall … ⨾ cs`: the callee entered, the caller suspended to resume per `Rsm` (at
  -- its next point; plan 0.159 tree T4, a null-tested call's cell side: at the join's jump)
  ----------------------------------------------------------------------

  record Entered {sh U″} (c : Codeᴵ sh U″) (r′ : Ret U″ T₀) (m′ : Cfg sh) (n : ℕ) (σc : VState) (θ : Id → ℕ) : Set where
    constructor entered
    field
      σ′  : VState
      eq  : stepS P σc ≡ σ′
      rel : VRelated c r′ m′ n σ′
      θ≡  : VRelated.v-θ rel ≡ θ
      fok : FrameOK σ′

  -- (a top view: the callee's parameters its words, then the argument's)
  enterJ : ∀ {E Es A B S U′} {κ : Key (bsig (just E) A B)} {k : Codeᴵ (just E ⊳ Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
             {es : Slots (just E ⊳ Es)} {a : MV A} {os : Stk S} {n F} {wsV}
             (θ : Id → ℕ) (ρ : Root F) (p : (bsig (just E) A B , κ) ∈ allK U)
         → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p))
         → ∀ fb₀ bl₀ (e : Env) s (al : AllocState {FS}) sk
         → fb₀ ≡ fr (rootFun ρ) → bl₀ ≡ St.blks F → LocState.halted s ≡ false
         → Ctr al → AllocState.frame-slots al ≡ fb₀ → SavedOK (savedOf al) sk
         → ∀ (nE : Nm) (nEs : All (λ _ → Nm) Es) (nV : Nm)
         → EnvN (θ , LocState.heapMem s , al) e (nE ∷ nEs) es → gets e nV ≡ just wsV → VV (θ , LocState.heapMem s , al) a wsV
         → (L′ : VLow F k) → ∀ rs cs → Rsm L′ rs cs
         → EnvN (θ , LocState.heapMem s , al) e (Nms.envN (VLow.nm L′)) es
         → StkN (θ , LocState.heapMem s , al) e (tlA (Nms.opdN (VLow.nm L′))) os
         → ∀ c₀ → rs ≡ proj₁ (freshV (wsz B) c₀) → BelowA c₀ (Nms.envN (VLow.nm L′)) → BelowA c₀ (tlA (Nms.opdN (VLow.nm L′)))
         → BelowN (St.fresh (VLow.σ L′)) (VLow.nm L′)
         → KR (θ , LocState.heapMem s , al) (F , ρ) (VLow.m L′) r sk
         → Entered (blockᴵ κ) (frm k es os r) (vw (see es) []ᵉ ∥ a ∷ˢ []ˢ) n
                   (vstate fb₀ bl₀ (vcall (nameOf (idx p)) (nE ++ nV) rs ⨾ cs) e (mem s al) sk) θ
  enterJ {E} {Es} {A} {B} {S} {U′} {κ} {k} {r} {es} {a} {os} {n} {F} {wsV} θ ρ p fF fb₀ bl₀ e s al sk hf hb ru nx fsl so
         nE nEs nV pe gV vvV L′ rs cs rsm pe′ po′ c₀ rs≡ be′ bo′ blw kr =
    entered σ′ Eq W′ refl (nx , refl , fsl , so)
    where
      σc = vstate fb₀ bl₀ (vcall (nameOf (idx p)) (nE ++ nV) rs ⨾ cs) e (mem s al) sk
      Fn = rootFun (r-blk p)
      BRt = blkRoot (idx p) κ (blocks-in p)
      Lc = BlkRoot.L BRt
      -- the arguments' words: the top view's, then the operand's
      wE = envN-see nE nEs es pe
      wsE = proj₁ wE
      vvE = proj₂ (proj₂ wE)
      ws = wsE ++ wsV
      gw : gets e (nE ++ nV) ≡ just ws
      gw = gets-++⁺ e nE nV (proj₁ (proj₂ wE)) gV
      -- the callee's parameters: fresh from 0, the top view's then the argument's
      c₁ = proj₂ (freshV (wsz E) 0)
      rE = proj₁ (freshV (wsz E) 0)
      rA = proj₁ (freshV (wsz A) c₁)
      eP = sets ∅ (rE ++ rA) ws
      eP≡ : eP ≡ sets (sets ∅ rE wsE) rA wsV
      eP≡ = sets-++ ∅ rE rA wsE wsV (trans (freshV-len (wsz E) 0) (sym (vv-len vvE)))
      gA : gets eP rA ≡ just wsV
      gA = trans (cong (λ e′ → gets e′ rA) eP≡) (gets-sets-fresh (sets ∅ rE wsE) (wsz A) c₁ wsV (vv-len vvV))
      gE : gets eP rE ≡ just wsE
      gE = trans (cong (λ e′ → gets e′ rE) eP≡)
                 (trans (gets-sets-below (sets ∅ rE wsE) c₁ rA wsV rE (freshV-below (wsz E) 0) (freshV-ge (wsz A) c₁))
                        (gets-sets-fresh ∅ (wsz E) 0 wsE (vv-len vvE)))
      H = LocState.heapMem s
      fm = frm-enter H (fr Fn) al
      mE = enterM (fr Fn) (mem s al)
      σ′ = vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eP mE (susp fb₀ bl₀ e cs rs ∷ sk)
      Eq : stepS P σc ≡ σ′
      Eq = trans (step-run refl ru)
             (trans (cong (maybe′ (λ ws′ → callS σc (findFn P (e-fn (nameOf (idx p)))) ws′ cs rs) (faultS σc)) gw)
                    (cong (λ q → callS σc q ws cs rs) fF))
      W′ : VRelated (blockᴵ κ) (frm k es os r) (vw (see es) []ᵉ ∥ a ∷ˢ []ˢ) n σ′
      W′ = record
        { v-θ    = θ
        ; v-pt   = vp-low (r-blk p) Lc
        ; v-here = BlkRoot.entry BRt , BlkRoot.blks BRt , refl
                 , ( ((wsE , gE , vv-frame fm (off[] (see es)) vvE) , tt)
                   , ((wsV , gA , vv-frame fm (off[] a) vvV) , tt) )
                 , ( (below-up rE (freshV-below (wsz E) 0) (up-fresh (wsz A) c₁) , tt)
                   , (freshV-below (wsz A) c₁ , tt) )
        ; v-kr   = kr-call ρ L′ hf hb rsm
                     (envN-frame fm _ es (offE[] es) pe′) (stkN-frame fm _ os (offS[] os) po′)
                     c₀ rs≡ be′ bo′ blw
                     (kr-frame fm (offR[] r) kr)
        ; v-run  = ru }

  -- (no top view: the callee's parameters the argument's)
  enterN : ∀ {Es A B S U′} {κ : Key (bsig nothing A B)} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
             {es : Slots Es} {a : MV A} {os : Stk S} {n F} {wsV}
             (θ : Id → ℕ) (ρ : Root F) (p : (bsig nothing A B , κ) ∈ allK U)
         → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p))
         → ∀ fb₀ bl₀ (e : Env) s (al : AllocState {FS}) sk
         → fb₀ ≡ fr (rootFun ρ) → bl₀ ≡ St.blks F → LocState.halted s ≡ false
         → Ctr al → AllocState.frame-slots al ≡ fb₀ → SavedOK (savedOf al) sk
         → ∀ (nV : Nm) → gets e nV ≡ just wsV → VV (θ , LocState.heapMem s , al) a wsV
         → (L′ : VLow F k) → ∀ rs cs → Rsm L′ rs cs
         → EnvN (θ , LocState.heapMem s , al) e (Nms.envN (VLow.nm L′)) es
         → StkN (θ , LocState.heapMem s , al) e (tlA (Nms.opdN (VLow.nm L′))) os
         → ∀ c₀ → rs ≡ proj₁ (freshV (wsz B) c₀) → BelowA c₀ (Nms.envN (VLow.nm L′)) → BelowA c₀ (tlA (Nms.opdN (VLow.nm L′)))
         → BelowN (St.fresh (VLow.σ L′)) (VLow.nm L′)
         → KR (θ , LocState.heapMem s , al) (F , ρ) (VLow.m L′) r sk
         → Entered (blockᴵ κ) (frm k es os r) ([]ᵉ ∥ a ∷ˢ []ˢ) n
                   (vstate fb₀ bl₀ (vcall (nameOf (idx p)) nV rs ⨾ cs) e (mem s al) sk) θ
  enterN {Es} {A} {B} {S} {U′} {κ} {k} {r} {es} {a} {os} {n} {F} {wsV} θ ρ p fF fb₀ bl₀ e s al sk hf hb ru nx fsl so
         nV gV vvV L′ rs cs rsm pe′ po′ c₀ rs≡ be′ bo′ blw kr =
    entered σ′ Eq W′ refl (nx , refl , fsl , so)
    where
      σc = vstate fb₀ bl₀ (vcall (nameOf (idx p)) nV rs ⨾ cs) e (mem s al) sk
      Fn = rootFun (r-blk p)
      BRt = blkRoot (idx p) κ (blocks-in p)
      Lc = BlkRoot.L BRt
      -- the callee's parameters: the argument's, fresh from 0
      rA = proj₁ (freshV (wsz A) 0)
      eP = sets ∅ rA wsV
      gA : gets eP rA ≡ just wsV
      gA = gets-sets-fresh ∅ (wsz A) 0 wsV (vv-len vvV)
      H = LocState.heapMem s
      fm = frm-enter H (fr Fn) al
      mE = enterM (fr Fn) (mem s al)
      σ′ = vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eP mE (susp fb₀ bl₀ e cs rs ∷ sk)
      Eq : stepS P σc ≡ σ′
      Eq = trans (step-run refl ru)
             (trans (cong (maybe′ (λ ws′ → callS σc (findFn P (e-fn (nameOf (idx p)))) ws′ cs rs) (faultS σc)) gV)
                    (cong (λ q → callS σc q wsV cs rs) fF))
      W′ : VRelated (blockᴵ κ) (frm k es os r) ([]ᵉ ∥ a ∷ˢ []ˢ) n σ′
      W′ = record
        { v-θ    = θ
        ; v-pt   = vp-low (r-blk p) Lc
        ; v-here = BlkRoot.entry BRt , BlkRoot.blks BRt , refl
                 , (tt , ((wsV , gA , vv-frame fm (off[] a) vvV) , tt))
                 , (tt , (freshV-below (wsz A) 0 , tt))
        ; v-kr   = kr-call ρ L′ hf hb rsm
                     (envN-frame fm _ es (offE[] es) pe′) (stkN-frame fm _ os (offS[] os) po′)
                     c₀ rs≡ be′ bo′ blw
                     (kr-frame fm (offR[] r) kr)
        ; v-run  = ru }

  -- ★ (the base after an entering step, as a landing's: the image's step `st`, the call)
  enteredBase : ∀ {sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n t} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T₀} {m′ n′ h k₀}
                  {σc τ : VState} {θ}
              → (st : StepI c r m n t c′ r′ m′ n′) → NoAlloc t
              → (EN : Entered c′ r′ m′ n′ σc θ) → τ ≡ Entered.σ′ EN
              → HFree c′ → HFreeR r′ → InvI m r n h → (∀ {h′} → InvH m r n h′ → Inj θ h′)
              → BaseR c′ r′ m′ n′ τ k₀
  enteredBase st na EN refl hfc hfr inv inj =
    base (Entered.rel EN) hfc
         (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (Entered.θ≡ EN))
            (inj-keep st (InvI.i-h inv) na (inj (InvI.i-h inv)) inv′))
         hfr (Entered.fok EN)

  ----------------------------------------------------------------------
  -- 3. ★ step₀'s case: the call (not tested at the call: `nullK κ ≡ false`)
  ----------------------------------------------------------------------

  land-callB : ∀ {σ′ : BSig} {Es S U′} {κ : Key σ′} {k : Codeᴵ (top σ′ ⊳ Es ∣ cod σ′ ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (top σ′ ⊳ Es)} {a : MV (dom σ′)} {os : Stk S} {n σ h k₀}
             → flatK? κ ≡ nothing → nullK κ ≡ false
             → (∀ (p : (σ′ , κ) ∈ allK U) → findFn P (e-fn (nameOf (idx p))) ≡ just (rootFun (r-blk p)))
             → InvI (es ∥ a ∷ˢ os) r n h → BaseR (call κ ⨾ k) r (es ∥ a ∷ˢ os) n σ k₀
             → Land (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) σ k₀
  land-callB {bsig (just E) A B} {Es} {S} {U′} {κ} {k} {r} {es} {a} {os} {n} {vstate fb₀ bl₀ cd e (mem s al) sk} {k₀ = k₀} nf nk fF inv
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nE ∷ nEs) ∥ₙ (nV ∷ nOs)) (p , ec) kk ok σL fi)
                 ; v-here = (hc , hb , hf , (pe , ((wsV , gV , vvV) , pOs)) , ((bE , bEs) , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (ntr , hfk) inj hfr (nx , fsl , so)) =
    land 1 k₀ done refl (enteredBase (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) (tt ∷ []) EN Eq (hf-block κ ntr) (hfk , hfr) inv inj)
         refl (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _)))
         (m≤n+m k₀ _) (tr-1 (λ _ → subst (λ c → VRes (vstate fb₀ bl₀ c e (mem s al) sk)) (sym hc′) tt))
    where
      pp = plainAt F L refl refl refl
      nm = (nE ∷ nEs) ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowM nm′ k ec kk σ′
      -- (G1) not a flat copy, not tested: the call's code, by the key's equations (over variables, D700)
      Nx = callJNext F nm κ (idx p) ec kk (plainOk F L pp) σL nothing nk (subst (λ q → Fin σL (proj₂ (callJ nm κ (idx p) K σL q)) F) nf (plainFin F L pp))
      L′ = Next.L′ Nx
      cK = codeOf F L′
      c₀ = St.fresh σL
      rs = proj₁ (freshV (wsz B) c₀)
      hc′ : cd ≡ vcall (nameOf (idx p)) (nE ++ nV) rs ⨾ cK
      hc′ = trans hc (trans (plainCode F L pp) (trans (cong (λ q → proj₁ (callJ nm κ (idx p) K σL q)) nf) (Next.at Nx)))
      up = up-fresh (wsz B) c₀
      EN = enterJ θ ρ p (fF p) fb₀ bl₀ e s al sk hf hb ru nx fsl so nE nEs nV pe gV vvV L′ rs cK (rsm-at refl) pe pOs
                  c₀ refl (bE , bEs) bOs
                  ( belowA-up {c = c₀} {Ts = E ∷ Es} (nE ∷ nEs) (bE , bEs) up
                  , (freshV-below (wsz B) c₀ , belowA-up {c = c₀} nOs bOs up) )
                  kr
      Eq : stepS P (vstate fb₀ bl₀ cd e (mem s al) sk) ≡ Entered.σ′ EN
      Eq = trans (cong (λ c → stepS P (vstate fb₀ bl₀ c e (mem s al) sk)) hc′) (Entered.eq EN)
  land-callB {bsig nothing A B} {Es} {S} {U′} {κ} {k} {r} {es} {a} {os} {n} {vstate fb₀ bl₀ cd e (mem s al) sk} {k₀ = k₀} nf nk fF inv
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (nV ∷ nOs)) (p , ec) kk ok σL fi)
                 ; v-here = (hc , hb , hf , (pe , ((wsV , gV , vvV) , pOs)) , (be , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (ntr , hfk) inj hfr (nx , fsl , so)) =
    land 1 k₀ done refl (enteredBase (StepI.i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n}) (tt ∷ []) EN Eq (hf-block κ ntr) (hfk , hfr) inv inj)
         refl (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) Eq) (sym (++-identityʳ _)))
         (m≤n+m k₀ _) (tr-1 (λ _ → subst (λ c → VRes (vstate fb₀ bl₀ c e (mem s al) sk)) (sym hc′) tt))
    where
      pp = plainAt F L refl refl refl
      nm = en ∥ₙ (nV ∷ nOs)
      K = λ nm′ σ′ → lowM nm′ k ec kk σ′
      -- (G1) not a flat free, not tested: the call's code, by the key's equations (over variables, D700)
      Nx = callNNext F nm κ (idx p) ec kk (plainOk F L pp) σL nothing nk (subst (λ q → Fin σL (proj₂ (callN nm κ (idx p) K σL q)) F) nf (plainFin F L pp))
      L′ = Next.L′ Nx
      cK = codeOf F L′
      c₀ = St.fresh σL
      rs = proj₁ (freshV (wsz B) c₀)
      hc′ : cd ≡ vcall (nameOf (idx p)) nV rs ⨾ cK
      hc′ = trans hc (trans (plainCode F L pp) (trans (cong (λ q → proj₁ (callN nm κ (idx p) K σL q)) nf) (Next.at Nx)))
      up = up-fresh (wsz B) c₀
      EN = enterN θ ρ p (fF p) fb₀ bl₀ e s al sk hf hb ru nx fsl so nV gV vvV L′ rs cK (rsm-at refl) pe pOs
                  c₀ refl be bOs
                  ( belowA-up {c = c₀} {Ts = Es} en be up
                  , (freshV-below (wsz B) c₀ , belowA-up {c = c₀} nOs bOs up) )
                  kr
      Eq : stepS P (vstate fb₀ bl₀ cd e (mem s al) sk) ≡ Entered.σ′ EN
      Eq = trans (cong (λ c → stepS P (vstate fb₀ bl₀ c e (mem s al) sk)) hc′) (Entered.eq EN)
