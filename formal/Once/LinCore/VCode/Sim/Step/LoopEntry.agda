-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.LoopEntry (was `VStepLoop`, T4b) — plan 0.159 R2b (D715): ★ THE LOOP'S ENTRY
-- (`StepI.i-loop`) on the machine and in the base relation. VLower lowers
-- `loop b ⨾ k′` to a jump into the head block (`VCode.Lowering.PointLowering.loopAt`), whose
-- parameters are the shape's FRESH names (`freshS`); the jump binds them
-- to the words the point's names hold. The fresh names then hold the
-- same configuration (`cfg-fresh`: each component's fresh names above the
-- earlier ones', below the later ones'), the related point is the body's,
-- its continuation the loop's dispatch (`kr-loop`). One control step.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_)
import Data.Nat
open import Data.Nat.Properties using (≤-trans; ≤-refl; n≤1+n)
open import Data.Bool using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (just; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
import Data.Bool.Base
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.Step.LoopEntry
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy; _⊕t_)
open import Once.LinCore.Core.Values fmt bw using (wsz; MV; minr)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; loop; _⨾_; case; end)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; _∷ⁱ_)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; []ᵉ; vw; ln; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; inv-stepH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; jmp; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; Nms; _∥ₙ_; St; module St; freshN; freshV; reserve; module Lowering)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (freshN-≤; module G)
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrl; ctrlC)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Trace.Residue

module SL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; LoopAt; module LoopAt; loopAt; codeOf; WhileAt; module WhileAt; whileAt)
  open Md U ncty using (mK; mT₁; mT₂; mArm; isK; IsT)
  open Lowering U ncty using (catA; flatN; freshA; freshS; withTop; payload; canWhile)
  open G U ncty using (freshA-≤)
  open VRelW {FS} U wordOf using (vv-len; vinl; vinr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS; faultS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (Below; gets-++⁺; gets-++⁻; gets-len; gets-sets-below; gets-sets-fresh; freshV-ge; freshV-below; freshV-len; below-up; sets-++)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; BelowN; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (logOf; bAt-blockAt; θ-subst; brt-at; tag-of; payload-of; LowPt; low)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L P using (Land; land; module Land; stayL)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-1; res-code)

  ----------------------------------------------------------------------
  -- 1. THE MACHINE: a jump with arguments
  ----------------------------------------------------------------------

  jmp-at : ∀ (σ : VState) {l as} → VState.code σ ≡ jmp l as → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
         → stepS P σ ≡ jumpS σ l as
  jmp-at (vstate frm bl _ e m sk) refl h = step-run refl h

  jump-at : ∀ (σ : VState) l as {ps c ws} → blockAt (VState.blocks σ) l ≡ just (vblock ps c) → gets (VState.env σ) as ≡ just ws
          → jumpS σ l as ≡ record σ { code = c ; env = sets (VState.env σ) ps ws }
  jump-at σ l as {ps} {c} eb eg =
    trans (cong (maybe′ (λ b′ → maybe′ (λ ws′ → record σ { code = VBlock.body b′ ; env = sets (VState.env σ) (VBlock.params b′) ws′ })
                                       (faultS σ) (gets (VState.env σ) as)) (faultS σ)) eb)
          (cong (maybe′ (λ ws′ → record σ { code = c ; env = sets (VState.env σ) ps ws′ }) (faultS σ)) eg)

  vctrl-jmp : ∀ (σ : VState) {l as} → VState.code σ ≡ jmp l as → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
            → vctrl {FS} ldConst fr σ ≡ 1
  vctrl-jmp σ hc h = trans (cong (λ z → if z then 0 else ctrlC {FS} ldConst fr (VState.code σ)) h) (cong (ctrlC {FS} ldConst fr) hc)

  ----------------------------------------------------------------------
  -- 2. ★ FRESH NAMES BOUND TO A SHAPE'S WORDS HOLD ITS CONFIGURATION
  ----------------------------------------------------------------------

  freshA-ge : ∀ {xs : List LTy} (ns : All (λ _ → Nm) xs) σ → All (St.fresh σ ≤_) (catA (proj₁ (freshA ns σ)))
  freshA-ge []       σ = []
  freshA-ge (n ∷ ns) σ =
    ++⁺ (freshV-ge (length n) (St.fresh σ))
        (All.map (≤-trans (freshN-≤ (length n) σ)) (freshA-ge ns (proj₂ (freshN (length n) σ))))

  freshA-len : ∀ {xs : List LTy} (ns : All (λ _ → Nm) xs) σ → length (catA (proj₁ (freshA ns σ))) ≡ length (catA ns)
  freshA-len []       σ = refl
  freshA-len (n ∷ ns) σ =
    trans (length-++ (proj₁ (freshV (length n) (St.fresh σ))))
          (trans (cong₂ _+_ (freshV-len (length n) (St.fresh σ)) (freshA-len ns (proj₂ (freshN (length n) σ))))
                 (sym (length-++ n)))

  freshA-below : ∀ {xs : List LTy} (ns : All (λ _ → Nm) xs) σ → BelowA (St.fresh (proj₂ (freshA ns σ))) (proj₁ (freshA ns σ))
  freshA-below []       σ = tt
  freshA-below (n ∷ ns) σ =
    below-up (proj₁ (freshV (length n) (St.fresh σ))) (freshV-below (length n) (St.fresh σ)) (freshA-≤ ns (proj₂ (freshN (length n) σ)))
    , freshA-below ns (proj₂ (freshN (length n) σ))

  freshS-below : ∀ {sh} (nm : Nms sh) σ → BelowN (St.fresh (proj₂ (freshS nm σ))) (proj₁ (freshS nm σ))
  freshS-below (en ∥ₙ on) σ =
    belowA-up (proj₁ (freshA en σ)) (freshA-below en σ) (freshA-≤ on (proj₂ (freshA en σ))) , freshA-below on (proj₂ (freshA en σ))

  -- each component's new names read what its old names read
  SameA : Env → Env → ∀ {xs : List LTy} → All (λ _ → Nm) xs → All (λ _ → Nm) xs → Set
  SameA e e′ []       []       = ⊤
  SameA e e′ (n ∷ ns) (g ∷ gs) = gets e′ g ≡ gets e n × SameA e e′ ns gs

  sameA : ∀ {xs : List LTy} (ts ns : All (λ _ → Nm) xs) σ e e₀ {ws} → SizedA ts → SizedA ns → gets e (catA ns) ≡ just ws
        → ∀ ds vs → All (St.fresh (proj₂ (freshA ts σ)) ≤_) ds
        → SameA e (sets e₀ (catA (proj₁ (freshA ts σ)) ++ ds) (ws ++ vs)) ns (proj₁ (freshA ts σ))
  sameA []       []       σ e e₀ _ _ g ds vs ge = tt
  sameA {T ∷ Ts} (t ∷ ts) (n ∷ ns) σ e e₀ {ws} (lt , lts) (lnn , lns) g ds vs ge =
    let c = St.fresh σ ; σ₁ = proj₂ (freshN (length t) σ) ; fv = proj₁ (freshV (length t) c)
        fs = proj₁ (freshA ts σ₁)
        (a , b , eab , ga , gb) = gets-++⁻ e n (catA ns) g
        la = trans (gets-len e n ga) (trans lnn (sym lt))
        E₁ = sets e₀ fv a
        EQ : sets e₀ ((fv ++ catA fs) ++ ds) (ws ++ vs) ≡ sets E₁ (catA fs ++ ds) (b ++ vs)
        EQ = trans (cong₂ (sets e₀) (++-assoc fv (catA fs) ds) (trans (cong (_++ vs) eab) (++-assoc a b vs)))
                   (sets-++ e₀ fv (catA fs ++ ds) a (b ++ vs) (trans (freshV-len (length t) c) (sym la)))
        hd′ : gets (sets E₁ (catA fs ++ ds) (b ++ vs)) fv ≡ gets e n
        hd′ = trans (gets-sets-below E₁ (St.fresh σ₁) (catA fs ++ ds) (b ++ vs) fv (freshV-below (length t) c)
                       (++⁺ (freshA-ge ts σ₁) (All.map (λ p → ≤-trans (freshA-≤ ts σ₁) p) ge)))
                    (trans (gets-sets-fresh e₀ (length t) c a la) (sym ga))
    in subst (λ z → SameA e z {T ∷ Ts} (n ∷ ns) (fv ∷ fs)) (sym EQ) (hd′ , sameA ts ns σ₁ e E₁ lts lns gb ds vs ge)

  catA-len : ∀ {xs : List LTy} {ts ns : All (λ _ → Nm) xs} → SizedA ts → SizedA ns → length (catA ts) ≡ length (catA ns)
  catA-len {[]}     {[]}     {[]}     _          _          = refl
  catA-len {T ∷ Ts} {t ∷ ts} {n ∷ ns} (lt , lts) (lnn , lns) =
    trans (length-++ t) (trans (cong₂ _+_ (trans lt (sym lnn)) (catA-len lts lns)) (sym (length-++ n)))

  freshA-sized : ∀ {xs : List LTy} (ts : All (λ _ → Nm) xs) σ → SizedA ts → SizedA (proj₁ (freshA ts σ))
  freshA-sized []       σ _          = tt
  freshA-sized (t ∷ ts) σ (lt , lts) = trans (freshV-len (length t) (St.fresh σ)) lt , freshA-sized ts (proj₂ (freshN (length t) σ)) lts

  freshS-sized : ∀ {sh} (t : Nms sh) σ → SizedN t → SizedN (proj₁ (freshS t σ))
  freshS-sized (te ∥ₙ to) σ (se , so) = freshA-sized te σ se , freshA-sized to (proj₂ (freshA te σ)) so

  valN-same : ∀ {rd e e′ A} {v : _} (n g : Nm) → gets e′ g ≡ gets e n → ValN rd e {A} n v → ValN rd e′ g v
  valN-same n g s (ws , gw , vv) = ws , trans s gw , vv

  envN-same : ∀ {rd e e′ Es} (ns gs : All (λ _ → Nm) Es) (es : Slots Es) → SameA e e′ ns gs → EnvN rd e ns es → EnvN rd e′ gs es
  envN-same []       []       []ᵉ         _        _       = tt
  envN-same (n ∷ ns) (g ∷ gs) (vw v es)   (s , ss) (p , q) = valN-same n g s p , envN-same ns gs es ss q
  envN-same (n ∷ ns) (g ∷ gs) (ln v x es) (s , ss) (p , q) = valN-same n g s p , envN-same ns gs es ss q

  stkN-same : ∀ {rd e e′ S} (ns gs : All (λ _ → Nm) S) (os : Stk S) → SameA e e′ ns gs → StkN rd e ns os → StkN rd e′ gs os
  stkN-same []       []       []ˢ       _        _       = tt
  stkN-same (n ∷ ns) (g ∷ gs) (v ∷ˢ os) (s , ss) (p , q) = valN-same n g s p , stkN-same ns gs os ss q

  envN-gets : ∀ {rd e Es} (ns : All (λ _ → Nm) Es) (es : Slots Es) → EnvN rd e ns es → Σ _ λ ws → gets e (catA ns) ≡ just ws
  envN-gets {e = e} []       []ᵉ         _       = [] , refl
  envN-gets {e = e} (n ∷ ns) (vw v es)   (p , q) =
    let (b , gb) = envN-gets ns es q in proj₁ p ++ b , gets-++⁺ e n (catA ns) (proj₁ (proj₂ p)) gb
  envN-gets {e = e} (n ∷ ns) (ln v x es) (p , q) =
    let (b , gb) = envN-gets ns es q in proj₁ p ++ b , gets-++⁺ e n (catA ns) (proj₁ (proj₂ p)) gb

  stkN-gets : ∀ {rd e S} (ns : All (λ _ → Nm) S) (os : Stk S) → StkN rd e ns os → Σ _ λ ws → gets e (catA ns) ≡ just ws
  stkN-gets {e = e} []       []ˢ       _       = [] , refl
  stkN-gets {e = e} (n ∷ ns) (v ∷ˢ os) (p , q) =
    let (b , gb) = stkN-gets ns os q in proj₁ p ++ b , gets-++⁺ e n (catA ns) (proj₁ (proj₂ p)) gb

  valN-len : ∀ {rd e A} {v : _} (n : Nm) → ValN rd e {A} n v → length n ≡ wsz A
  valN-len {e = e} n (ws , g , vv) = trans (sym (gets-len e n g)) (vv-len vv)

  envN-sized : ∀ {rd e Es} (ns : All (λ _ → Nm) Es) (es : Slots Es) → EnvN rd e ns es → SizedA ns
  envN-sized []       []ᵉ         _       = tt
  envN-sized (n ∷ ns) (vw v es)   (p , q) = valN-len n p , envN-sized ns es q
  envN-sized (n ∷ ns) (ln v x es) (p , q) = valN-len n p , envN-sized ns es q

  stkN-sized : ∀ {rd e S} (ns : All (λ _ → Nm) S) (os : Stk S) → StkN rd e ns os → SizedA ns
  stkN-sized []       []ˢ       _       = tt
  stkN-sized (n ∷ ns) (v ∷ˢ os) (p , q) = valN-len n p , stkN-sized ns os q

  cfgN-sized : ∀ {rd e sh} (nm : Nms sh) (m : Cfg sh) → CfgN rd e nm m → SizedN nm
  cfgN-sized (en ∥ₙ on) (es ∥ os) (pe , po) = envN-sized en es pe , stkN-sized on os po

  cfgN-gets : ∀ {rd e sh} (nm : Nms sh) (m : Cfg sh) → CfgN rd e nm m → Σ _ λ ws → gets e (flatN nm) ≡ just ws
  cfgN-gets {e = e} (en ∥ₙ on) (es ∥ os) (pe , po) =
    let (we , ge) = envN-gets en es pe ; (wo , go) = stkN-gets on os po
    in we ++ wo , gets-++⁺ e (catA en) (catA on) ge go

  -- ★ a block's parameters bound: fresh names after a sized template hold the configuration
  cfg-fresh : ∀ {rd e sh} (t nm : Nms sh) s (m : Cfg sh) → SizedN t → (c : CfgN rd e nm m)
            → CfgN rd (sets e (flatN (proj₁ (freshS t s))) (proj₁ (cfgN-gets nm m c))) (proj₁ (freshS t s)) m
  cfg-fresh {e = e} (te ∥ₙ to) (en ∥ₙ on) s (es ∥ os) (ste , sto) (pe , po) =
    let (we , ge) = envN-gets en es pe ; (wo , go) = stkN-gets on os po
        sne = envN-sized en es pe ; sno = stkN-sized on os po
        s₁ = proj₂ (freshA te s) ; fe = proj₁ (freshA te s) ; fo = proj₁ (freshA to s₁)
        SE = sameA te en s e e ste sne ge (catA fo) wo (freshA-ge to s₁)
        SO = sameA to on s₁ e (sets e (catA fe) we) sto sno go [] [] []
        EQ : sets (sets e (catA fe) we) (catA fo ++ []) (wo ++ []) ≡ sets e (catA fe ++ catA fo) (we ++ wo)
        EQ = trans (cong₂ (sets (sets e (catA fe) we)) (++-identityʳ (catA fo)) (++-identityʳ wo))
                   (sym (sets-++ e (catA fe) (catA fo) we wo
                          (trans (freshA-len te s) (trans (catA-len ste sne) (sym (gets-len e (catA en) ge))))))
    in envN-same en fe es SE pe , stkN-same on fo os (subst (λ z → SameA e z on fo) EQ SO) po

  ----------------------------------------------------------------------
  -- 3. ★ THE STEP
  ----------------------------------------------------------------------

  step-loop : ∀ {E Es A B S U′} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) U′}
                {r : Ret U′ T₀} {m n σ}
            → (V : VRelated (loop {cnt = cnt} b ⨾ k′) r m n σ) → (cnt Data.Bool.Base.∧ canWhile b) ≡ false
            → Σ (VRelated b (case k′ (loop {cnt = cnt} b ⨾ k′) ∷ⁱ r) m n (stepsS P 1 σ)) λ W′
                → VRelated.v-θ W′ ≡ VRelated.v-θ V × logOf (stepsS P 1 σ) ≡ logOf σ × vctrl {FS} ldConst fr σ ≡ 1 × FrameKeep σ (stepsS P 1 σ)
                  × Tr 1 σ
  step-loop {b = b} {k′} {r} {m = m} {n} {σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow nm ev k ok σL fi) ; v-here = (hc , hb , hf , hn , hbl) ; v-kr = kr ; v-run = ru } pl =
    let L = vlow nm ev k ok σL fi
        La = loopAt F L pl
        s₂ = proj₂ (reserve (proj₂ (reserve σL)))
        CG = cfgN-gets nm m hn
        eb = trans (cong (λ z → blockAt z (LoopAt.h La)) hb)
                   (trans (sym (bAt-blockAt (St.blks F) (LoopAt.h La))) (LoopAt.blkh La))
        hj = trans hc (LoopAt.at La)
        Eq = trans (jmp-at σ hj ru) (jump-at σ (LoopAt.h La) (flatN nm) eb (proj₂ CG))
        V′ = record { v-θ = θ ; v-pt = vp-low ρ (LoopAt.Lb La)
                    ; v-here = refl , hb , hf , cfg-fresh nm nm s₂ m (cfgN-sized nm m hn) hn , freshS-below nm s₂
                    ; v-kr = kr-loop ρ L pl (cfgN-sized nm m hn) kr ; v-run = ru }
    in subst (VRelated b _ m n) (sym Eq) V′ , θ-subst (sym Eq) V′ , cong logOf Eq , vctrl-jmp σ hj ru , keep-by {σ = σ} Eq (fk refl refl refl refl refl (λ _ _ → refl))
       , tr-1 (λ _ → res-code σ hj tt)

  ----------------------------------------------------------------------
  -- 4. ★ step₀'s case: the loop's entry
  ----------------------------------------------------------------------

  private
    cnt-le : ∀ c k → (if c then 1 else 0) + k ≤ (1 + 0) + k
    cnt-le true  k = ≤-refl
    cnt-le false k = n≤1+n k

  land-loop : ∀ {E Es A B S U′} {cnt} {body : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
                {k : Codeᴵ (E ∷ Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {m n σ h k₀}
            → (cnt Data.Bool.Base.∧ canWhile body) ≡ false → InvI m r n h → BaseR (loop {cnt = cnt} body ⨾ k) r m n σ k₀
            → Land (StepI.i-loop {cnt = cnt} {body = body} {k = k} {r = r} {m = m} {n = n}) σ k₀
  land-loop {cnt = cnt} {body} {k} {r} {m} {n} {k₀ = k₀} pl inv (base V (hfb , hfk) inj hfr fok) =
    case step-loop V pl of λ where
      (W , θW , LOG , VC , K , T) →
        land 1 k₀ done refl
             (base W hfb (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym θW)
                (inj-keep (StepI.i-loop {cnt = cnt} {body = body} {k = k} {r = r} {m = m} {n = n})
                          (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)) ((hfk , (hfb , hfk)) , hfr) (frame-keep K fok))
             refl (trans LOG (sym (++-identityʳ _)))
             (subst (λ z → (if cnt then 1 else 0) + k₀ ≤ (z + 0) + k₀) (sym VC) (cnt-le cnt k₀)) T

  -- ★ (plan 0.159, ana Part B, B3) a while's entry: the loop's code is its test's (`whileAt`), the machine stays; the
  -- while's frame on the image's stack (`kr-while`), the point in the test (`wm-t₁`). Its round's credit is spent here
  -- and paid back at the test's `brt` (`Sim.Base.Debt`)
  step-while : ∀ {E Es A B S U′} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) U′}
                 {r : Ret U′ T₀} {m n σ}
             → VRelated (loop {cnt = cnt} b ⨾ k′) r m n σ → (cnt Data.Bool.Base.∧ canWhile b) ≡ true
             → VRelated b (case k′ (loop {cnt = cnt} b ⨾ k′) ∷ⁱ r) m n σ
  step-while {m = m}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L ; v-here = (hc , hb , hf , hn , hbl) ; v-kr = kr ; v-run = ru } wl =
    record { v-θ = θ ; v-pt = vp-low ρ (WhileAt.Lt (whileAt F L wl))
           ; v-here = trans hc (WhileAt.at (whileAt F L wl)) , hb , hf
                    , subst (λ z → CfgN _ _ z m) (sym (WhileAt.nmt (whileAt F L wl))) hn
                    , subst₂ (λ x y → BelowN x y) (sym (WhileAt.frt (whileAt F L wl))) (sym (WhileAt.nmt (whileAt F L wl))) hbl
           ; v-kr = kr-while ρ L wl (cfgN-sized _ m hn) (subst (WhileM L) (sym (WhileAt.mt (whileAt F L wl))) wm-t₁) kr ; v-run = ru }

  step-while-θ : ∀ {E Es A B S U′} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) U′}
                   {r : Ret U′ T₀} {m n σ}
               → (V : VRelated (loop {cnt = cnt} b ⨾ k′) r m n σ) → (wl : (cnt Data.Bool.Base.∧ canWhile b) ≡ true)
               → VRelated.v-θ (step-while V wl) ≡ VRelated.v-θ V
  step-while-θ record { v-pt = vp-low {F} ρ L } wl = refl

  step-while-t : ∀ {E Es A B S U′} {cnt} {b : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)} {k′ : Codeᴵ (E ∷ Es ∣ B ∷ S) U′}
                   {r : Ret U′ T₀} {m n σ}
               → (V : VRelated (loop {cnt = cnt} b ⨾ k′) r m n σ) → (wl : (cnt Data.Bool.Base.∧ canWhile b) ≡ true)
               → InT (VRelated.v-pt (step-while V wl))
  step-while-t record { v-pt = vp-low {F} ρ L } wl = subst IsT (sym (WhileAt.mt (whileAt F L wl))) tt

  private
    cnt-suc : ∀ c k → (if c then 1 else 0) + k ≤ suc k
    cnt-suc true  k = ≤-refl
    cnt-suc false k = n≤1+n k

  -- ★ step₀'s case: a while's entry, landing in its test, a round's credit spent
  land-while : ∀ {E Es A B S U′} {cnt} {body : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
                 {k : Codeᴵ (E ∷ Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {m n σ h k₀}
             → (cnt Data.Bool.Base.∧ canWhile body) ≡ true → InvI m r n h → BaseR (loop {cnt = cnt} body ⨾ k) r m n σ (suc k₀)
             → Σ (Land (StepI.i-loop {cnt = cnt} {body = body} {k = k} {r = r} {m = m} {n = n}) σ (suc k₀))
                 λ La → InT (VRelated.v-pt (BaseR.rel (Land.base′ La)))
  land-while {cnt = cnt} {body} {k} {r} {m} {n} {σ} {k₀ = k₀} wl inv (base V (hfb , hfk) inj hfr fok) =
      land 0 k₀ done refl
           (base (step-while V wl) hfb
                 (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym (step-while-θ V wl))
                    (inj-keep (StepI.i-loop {cnt = cnt} {body = body} {k = k} {r = r} {m = m} {n = n})
                              (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′))
                 ((hfk , (hfb , hfk)) , hfr) fok)
           refl (sym (++-identityʳ _)) (cnt-suc cnt k₀) (tr-0 {σ})
    , step-while-t V wl

  ----------------------------------------------------------------------
  -- 5. ★ step₀'s case: a round's end (`i-reti`): the loop's dispatch, the machine stays
  ----------------------------------------------------------------------

  -- the round's end names are the dispatch's; its root the loop's (`KR`'s index, D716), its code
  -- block code (`HFreeR`, D717)
  land-reti : ∀ {sh U′} {k : Codeᴵ sh U′} {r : Ret U′ T₀} {m n σ h k₀}
            → InvI m (k ∷ⁱ r) n h → BaseR end (k ∷ⁱ r) m n σ k₀
            → Land (StepI.i-reti {k = k} {r = r} {m = m} {n = n}) σ k₀
  land-reti {k = k} {r} {m} {n} inv
    (base record { v-θ = θ ; v-pt = vp-low ρ₁ (vlow nm ev k₁ ok σL fi) ; v-here = (hc , hb , hf , hn , _)
                 ; v-kr = kr-loop ρ L pl sz kr ; v-run = ru } _ inj (hfk , hfr) fok) =
    stayL (StepI.i-reti {k = k} {r = r} {m = m} {n = n})
          (base record { v-θ = θ ; v-pt = vp-disp ρ L pl nm ; v-here = hc , hb , hf , hn , sz ; v-kr = kr ; v-run = ru }
                hfk
                (λ inv′ → inj-keep (StepI.i-reti {k = k} {r = r} {m = m} {n = n}) (InvI.i-h inv) [] (inj (InvI.i-h inv)) inv′)
                hfr fok)
          refl refl
  -- (B3) a while's round never ends at its own end: its arms' ends are its `Land`s (`end` is no test's code)
  land-reti inv (base record { v-pt = vp-low ρ₁ (vlow nm ev _ (() , _) σL fi) ; v-kr = kr-while ρ L wl sz wm-t₁ kr } _ _ _ _)
  land-reti inv (base record { v-pt = vp-low ρ₁ (vlow nm ev _ (() , _) σL fi) ; v-kr = kr-while ρ L wl sz (wm-arm _) kr } _ _ _ _)
  land-reti inv (base record { v-pt = vp-low ρ₁ (vlow nm ev _ (() , _) σL fi) ; v-kr = kr-while ρ L wl sz (wm-t₂ _) kr } _ _ _ _)

  ----------------------------------------------------------------------
  -- 6. ★ step₀'s case at the loop's DISPATCH, `inr` (D720): the head again (the image's case,
  -- then its loop entry); `inl` (the exit) is VStepDisp's
  ----------------------------------------------------------------------

  vctrl-at : ∀ (σ : VState) {c} → VState.code σ ≡ c → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
           → vctrl {FS} ldConst fr σ ≡ ctrlC {FS} ldConst fr c
  vctrl-at σ hc h = trans (cong (λ z → if z then 0 else ctrlC {FS} ldConst fr (VState.code σ)) h) (cong (ctrlC {FS} ldConst fr) hc)

  private
    cnt-le₂ : ∀ c k → 0 + (((if c then 1 else 0) + 0) + k) ≤ (1 + 0) + k
    cnt-le₂ true  k = ≤-refl
    cnt-le₂ false k = n≤1+n k

  -- (plan 0.159, ana Part B, B2) OWED TO B3: a while's round's test (`Lower.whileK`), proved there
  postulate
    owed-while-test₂ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                         {es : Slots Es} {b′ : MV B} {os : Stk S} {n σ h k₀}
                     → InvI (es ∥ minr {A = A} b′ ∷ˢ os) r n h → (bb : BaseR (case c₁ c₂) r (es ∥ minr {A = A} b′ ∷ˢ os) n σ k₀)
                     → InT (VRelated.v-pt (BaseR.rel bb))
                     → Land (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}) σ k₀

  land-disp₂ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {b′ : MV B} {os : Stk S} {n σ h k₀}
             → InvI (es ∥ minr {A = A} b′ ∷ˢ os) r n h → (bb : BaseR (case c₁ c₂) r (es ∥ minr {A = A} b′ ∷ˢ os) n σ k₀)
             → (LowPt (VRelated.v-pt (BaseR.rel bb)) → ⊥)
             → Land (StepI.i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}) σ k₀
  land-disp₂ inv (base record { v-pt = vp-low ρ (vlow _ _ (mK _ _) _ _ _) } _ _ _ _) d = ⊥-elim (d (low isK))
  -- (B3) a while's round's case: its test
  land-disp₂ inv bb@(base record { v-pt = vp-low ρ (vlow _ _ (mT₁ _ _ _ _ _) _ _ _) } _ _ _ _) d = owed-while-test₂ inv bb tt
  land-disp₂ inv bb@(base record { v-pt = vp-low ρ (vlow _ _ (mT₂ _ _ _) _ _ _) } _ _ _ _) d = owed-while-test₂ inv bb tt
  land-disp₂ inv (base record { v-pt = vp-low ρ (vlow _ _ (mArm _ _ _ _ _ _ _) (() , _) _ _) } _ _ _ _) d
  land-disp₂ {A = A} {B} {c₁ = k′} {c₂} {r} {es} {b′} {os} {n} {σ} {k₀ = k₀} inv
    (base record { v-θ = θ ; v-pt = vp-disp {F} {cnt = cnt} {b = body} ρ L@(vlow nm ev k ok σL fi) pl (v ∥ₙ (ab ∷ o))
                 ; v-here = (hc , hb , hf , (pe , (_ , gab , vinr vb _) , po) , sz) ; v-kr = kr ; v-run = ru } hfc@(_ , (hfb , _)) inj hfr fok) d =
    let La = loopAt F L pl
        s₂ = proj₂ (reserve (proj₂ (reserve σL)))
        tg = tag-of (VState.env σ) ab gab
        src = v ∥ₙ (payload B ab ∷ o)
        c′ = (pe , payload-of ab (proj₂ tg) vb , po)
        CG = cfgN-gets src (es ∥ b′ ∷ˢ os) c′
        eb = trans (cong (λ z → blockAt z (LoopAt.h La)) hb) (trans (sym (bAt-blockAt (St.blks F) (LoopAt.h La))) (LoopAt.blkh La))
        Eq = trans (brt-at σ hc (proj₁ tg) refl ru) (jump-at σ (LoopAt.h La) (flatN src) eb (proj₂ CG))
        W = record { v-θ = θ ; v-pt = vp-low ρ (LoopAt.Lb La)
                   ; v-here = refl , hb , hf , cfg-fresh nm src s₂ (es ∥ b′ ∷ˢ os) sz c′ , freshS-below nm s₂
                   ; v-kr = kr-loop ρ L pl sz kr ; v-run = ru }
        st₁ = StepI.i-case₂ {c₁ = k′} {c₂ = c₂} {r = r} {es = es} {b = b′} {os = os} {n = n}
        st₂ = StepI.i-loop {cnt = cnt} {body = body} {k = k′} {r = r} {m = es ∥ b′ ∷ˢ os} {n = n}
        mid = inv-stepH st₁ (InvI.i-h inv)
        inj₁ = inj-keep st₁ (InvI.i-h inv) [] (inj (InvI.i-h inv)) (proj₂ mid)
        VC = vctrl-at σ hc ru
    in case moved Eq W of λ where
         (W′ , θW) → land 1 (((if cnt then 1 else 0) + 0) + k₀) (st₂ ⟫ done) refl
            (base W′ hfb
                  (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym θW)
                     (inj-keep st₂ (proj₂ mid) [] inj₁ inv′))
                  (hfc , hfr) (frame-keep (keep-by {σ = σ} Eq (fk refl refl refl refl refl (λ _ _ → refl))) fok))
            refl (trans (cong logOf Eq) (sym (++-identityʳ _)))
            (subst (λ z → 0 + (((if cnt then 1 else 0) + 0) + k₀) ≤ (z + 0) + k₀) (sym VC) (cnt-le₂ cnt k₀))
            (tr-1 (λ _ → res-code σ hc tt))
