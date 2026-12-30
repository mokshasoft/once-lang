-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.LayerOut (was `VTrOut`, T4b) — plan 0.159 R4 (D744): ★ THE TRACES OF A LAYER-OUT'S
-- RUNS (`VCode.Sim.Step.LayerOut.step-eout(q)`, `VCode.Sim.Step.LayerOutNullNil.step-eout(q)-null`), over the
-- runs those lemmas take (landing group g-struct). Each lemma follows its
-- step lemma's own case split, so the step count is the step lemma's:
--   * a tagged cell: the layer's words loaded (`VCode.Trace.Straight.tr-ldN`: each load
--     reads a word, so the continuation may be a sigop);
--   * a null-nil layout: the branch (nothing owed), then a straight
--     stretch of tags or of a tag and loads, then the join's jump
--     (`VCode.Trace.Straight.tr-ctrlS`: from the code alone).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Trace.LayerOut
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; μt; LF∙; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mmu; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; brt; jmp; vtag; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; bAt)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Step.LayerOut
import Once.LinCore.VCode.Sim.Step.LayerOutNullNil
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Straight

module TO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; Next; module Next; nextAt; codeOf; JoinAt; module JoinAt; outNull; outK; outZ; bjJ; plainAt; plainCode; plainFin; plainOk)
  open Md U ncty using (Mode; okM)
  open Lowering U ncty using (seqI; muOut)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vv-len; place; vmuC; vnil; vcons)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; freshV-ge; freshV-len)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; BelowA; envN-see)
  open Once.LinCore.VCode.Sim.Step.LayerOut.SO fmt ans bw {FS} ds f ldConst fr wordOf P using (step-eout; step-eoutq; mu-words; one-name)
  open Once.LinCore.VCode.Sim.Step.LayerOutNullNil.SN fmt ans bw {FS} ds f ldConst fr wordOf P using (out-nil; out-cons; out-any; step-eout-null; step-eoutq-null)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jump-at)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; res-code)
  open Once.LinCore.VCode.Trace.Straight.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-ldN; tr-ctrlS; str-smp; all-tags; str-ld; len-ldN)

  private
    blk-at : ∀ (σ : VState) {F} → VState.blocks σ ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt (VState.blocks σ) l ≡ just b
    blk-at σ {F} hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

    lay-ne : lay-cell ≡ lay-null → ⊥
    lay-ne ()

  ----------------------------------------------------------------------
  -- 1. ★ a tagged cell: the layer's words loaded
  ----------------------------------------------------------------------

  tr-eout : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
              {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ}
          → (lc : muLay F₁ ≡ lay-cell) (eqs : see es ≡ mmu i v) (V : VRelated (eout ⨾ k) r (es ∥ os) n σ)
          → Tr (proj₁ (step-eout lc eqs V)) σ
  tr-eout {F₁} {Es} {es = es} {os} {i} {v} {n} {σ} lc eqs
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nn ∷ nv) ∥ₙ no) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , po) , ((bn , bv) , bo)) ; v-kr = kr ; v-run = ru } =
    subst (Tr (length dn)) (sym eqσ)
      (tr-ldN (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (hd nn) (place θ i) 0 dn wv e (VState.vmem σ)
              (proj₁ on) nd (proj₂ (proj₂ (proj₂ mw))) len ru)
    where
      c   = St.fresh σL
      NW  = wsz (LF∙ F₁ (μt F₁))
      dn  = proj₁ (freshV NW c)
      Nx  = nextAt F L lc
      cK  = codeOf F (Next.L′ Nx)
      rd  = rdOf θ σ
      e   = VState.env σ
      mw  = mu-words {rd} {e} nn lc (subst (ValN rd e nn) eqs (envN-see nn nv es pe))
      wv  = proj₁ mw
      pv  = proj₁ (proj₂ (proj₂ mw))
      on  = one-name {e} {c} nn (proj₁ (proj₂ mw)) bn
      len : length dn ≡ length wv
      len = trans (freshV-len NW c) (sym (vv-len pv))
      nd  = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans (proj₂ on) g)) (freshV-ge NW c)
      eqσ : σ ≡ vstate (VState.frame σ) (VState.blocks σ) (seqI (ldN (hd nn) 0 dn) cK) e (VState.vmem σ) (VState.stack σ)
      eqσ = cong (λ cd → record σ { code = cd })
              (trans hc (trans (Next.at Nx) (cong (λ is → seqI is cK) (Data.List.Properties.++-identityʳ (ldN (hd nn) 0 dn)))))

  tr-eoutq : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
               {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ}
           → (lc : muLay F₁ ≡ lay-cell) (eqs : see es ≡ mmu i v) (V : VRelated (eoutq ⨾ k) r (es ∥ os) n σ)
           → Tr (proj₁ (step-eoutq lc eqs V)) σ
  tr-eoutq {F₁} {Es} {es = es} {os} {i} {v} {n} {σ} lc eqs
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nn ∷ nv) ∥ₙ no) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , po) , ((bn , bv) , bo)) ; v-kr = kr ; v-run = ru } =
    subst (Tr (length dn)) (sym eqσ)
      (tr-ldN (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (hd nn) (place θ i) 0 dn wv e (VState.vmem σ)
              (proj₁ on) nd (proj₂ (proj₂ (proj₂ mw))) len ru)
    where
      c   = St.fresh σL
      NW  = wsz (LF∙ F₁ (μt F₁))
      dn  = proj₁ (freshV NW c)
      Nx  = nextAt F L lc
      cK  = codeOf F (Next.L′ Nx)
      rd  = rdOf θ σ
      e   = VState.env σ
      mw  = mu-words {rd} {e} nn lc (subst (ValN rd e nn) eqs (envN-see nn nv es pe))
      wv  = proj₁ mw
      pv  = proj₁ (proj₂ (proj₂ mw))
      on  = one-name {e} {c} nn (proj₁ (proj₂ mw)) bn
      len : length dn ≡ length wv
      len = trans (freshV-len NW c) (sym (vv-len pv))
      nd  = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans (proj₂ on) g)) (freshV-ge NW c)
      eqσ : σ ≡ vstate (VState.frame σ) (VState.blocks σ) (seqI (ldN (hd nn) 0 dn) cK) e (VState.vmem σ) (VState.stack σ)
      eqσ = cong (λ cd → record σ { code = cd })
              (trans hc (trans (Next.at Nx) (cong (λ is → seqI is cK) (Data.List.Properties.++-identityʳ (ldN (hd nn) 0 dn)))))

  ----------------------------------------------------------------------
  -- 2. ★ a null-nil layout: the branch, a straight stretch, the join's jump
  ----------------------------------------------------------------------

  tr-out-nil : ∀ {G Es S U′} {c : Codeᴵ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ μt (Kone ⊕f G) ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                 {es : Slots (μt (Kone ⊕f G) ∷ Es)} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
                 (nn : Nm) (nv : All (λ _ → Nm) Es) (no : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
             → let w = wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) ; nm = (nn ∷ nv) ∥ₙ no in
               (fi : Fin σL (proj₂ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL)) F)
             → (hc : VState.code σ ≡ proj₁ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL))
             → (hb : VState.blocks σ ≡ St.blks F) (hf : VState.frame σ ≡ fr (rootFun ρ))
             → (pe : EnvN (rdOf θ σ) (VState.env σ) (nn ∷ nv) es) (po : StkN (rdOf θ σ) (VState.env σ) no os)
             → (bn : Below (St.fresh σL) nn) (bv : BelowA (St.fresh σL) nv) (bo : BelowA (St.fresh σL) no)
             → (kr : KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ)) (ru : LocState.halted (Mem.loc (VState.vmem σ)) ≡ false)
             → (gn : VState.env σ (hd nn) ≡ just (SV-Tag 0))
             → Tr (proj₁ (out-nil {G} {Es} {S} {U′} {c} {r} {es} {os} {n} {σ} {θ} {F} ρ nn nv no ec kk ok σL fi hc hb hf pe po bn bv bo kr ru gn)) σ
  tr-out-nil {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ nn nv no ec kk ok σL fi hc hb hf pe po bn bv bo kr ru gn =
    tr-step (λ _ → res-code σ at0 tt)
      (subst (Tr (length rz + 1)) (sym E₁)
         (subst (λ q → Tr (q + 1) σ₁) (Data.List.Properties.length-map (λ x → vtag x nullTag) rz)
            (tr-ctrlS (Data.List.map (λ x → vtag x nullTag) rz) (jmp J rz) σ₁ refl
                      (str-smp (Data.List.map (λ x → vtag x nullTag) rz) (jmp J rz) (all-tags nullTag rz)) (λ _ _ → tt))))
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      nm = (nn ∷ nv) ∥ₙ no
      p  = hd nn
      cL = St.fresh σL
      JA = outNull F nm ec kk σL false refl fi
      J  = bjJ F σL
      σz = JoinAt.σz JA
      cz = proj₂ (freshV w cL)
      rz = proj₁ (freshV w cz)
      e  = VState.env σ
      m  = VState.vmem σ
      zc = proj₁ (outZ F w J σz)
      at0 : VState.code σ ≡ brt p (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) zc e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru) (jump-at σ (JoinAt.l₀ JA) [] (blk-at σ {F} hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)) refl)

  tr-out-cons : ∀ {G Es S U′} {c : Codeᴵ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ∷ μt (Kone ⊕f G) ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                  {es : Slots (μt (Kone ⊕f G) ∷ Es)} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
                  (nn : Nm) (nv : All (λ _ → Nm) Es) (no : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
                  {i} {pl : MV (LF∙ G (μt (Kone ⊕f G)))} {wp}
              → let w = wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) ; nm = (nn ∷ nv) ∥ₙ no in
                (fi : Fin σL (proj₂ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL)) F)
              → (hc : VState.code σ ≡ proj₁ (muOut lay-null w false (hd nn) (outK F nm c ec kk) σL))
              → (hb : VState.blocks σ ≡ St.blks F) (hf : VState.frame σ ≡ fr (rootFun ρ))
              → (pe : EnvN (rdOf θ σ) (VState.env σ) (nn ∷ nv) es) (po : StkN (rdOf θ σ) (VState.env σ) no os)
              → (bn : Below (St.fresh σL) nn) (bv : BelowA (St.fresh σL) nv) (bo : BelowA (St.fresh σL) no)
              → (kr : KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ)) (ru : LocState.halted (Mem.loc (VState.vmem σ)) ≡ false)
              → (gn : VState.env σ (hd nn) ≡ just (cellPtr (place θ i))) (pb : hd nn < St.fresh σL)
              → (vvp : VV (rdOf θ σ) pl wp) (atc : At (heapOf σ) (place θ i) 0 (ordW wp))
              → Tr (proj₁ (out-cons {G} {Es} {S} {U′} {c} {r} {es} {os} {n} {σ} {θ} {F} ρ nn nv no ec kk ok σL {i} {pl} {wp}
                                    fi hc hb hf pe po bn bv bo kr ru gn pb vvp atc)) σ
  tr-out-cons {G} {Es} {S} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ nn nv no ec kk ok σL {i} {pl} {wp}
              fi hc hb hf pe po bn bv bo kr ru gn pb vvp atc =
    tr-step (λ _ → res-code σ at0 tt)
      (subst (Tr (suc (length (cellOrd rn′) + 1))) (sym E₁)
         (subst (λ q → Tr (suc q + 1) σ₁) (len-ldN p 0 (cellOrd rn′))
            (tr-ctrlS (vtag cn consTag ∷ lds) (jmp J rn) σ₁ refl (tt , str-ld p 0 (cellOrd rn′) (jmp J rn) tt) (λ _ _ → tt))))
    where
      w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
      w  = suc w′
      nm = (nn ∷ nv) ∥ₙ no
      p  = hd nn
      cL = St.fresh σL
      JA = outNull F nm ec kk σL false refl fi
      J  = bjJ F σL
      σn = JoinAt.σn JA
      cn = St.fresh σn
      rn′ = proj₁ (freshV w′ (suc cn))
      rn = cn ∷ rn′
      e  = VState.env σ
      m  = VState.vmem σ
      at0 : VState.code σ ≡ brt p (JoinAt.l₀ JA) [] (JoinAt.l₁ JA) []
      at0 = trans hc (JoinAt.at JA)
      lds = ldN p 0 (cellOrd rn′)
      σ₁ = vstate (VState.frame σ) (VState.blocks σ) (vtag cn consTag ⨾ seqI lds (jmp J rn)) e m (VState.stack σ)
      E₁ : stepS P σ ≡ σ₁
      E₁ = trans (brt-at σ at0 gn refl ru)
             (trans (jump-at σ (JoinAt.l₁ JA) [] (blk-at σ {F} hb (JoinAt.l₁ JA) (JoinAt.blk₁ JA)) refl)
                    (cong (λ is → vstate (VState.frame σ) (VState.blocks σ) (vtag cn consTag ⨾ seqI is (jmp J rn)) e m (VState.stack σ))
                          (Data.List.Properties.++-identityʳ lds)))

  -- ★ the node's words decide the side, as `out-any`
  tr-out-any : ∀ {F₁ Es S U′} {c : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                 {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {n} {σ : VState} {θ} {F} (ρ : Root F)
                 (nn : Nm) (nv : All (λ _ → Nm) Es) (no : All (λ _ → Nm) S) (ec : CIn c) (kk : Mode U′) (ok : okM kk c ≡ true) (σL : St)
                 {i v ws}
             → (ln : muLay F₁ ≡ lay-null)
             → let w = wsz (LF∙ F₁ (μt F₁)) ; nm = (nn ∷ nv) ∥ₙ no in
               (fi : Fin σL (proj₂ (muOut (muLay F₁) w false (hd nn) (outK F nm c ec kk) σL)) F)
             → (hc : VState.code σ ≡ proj₁ (muOut (muLay F₁) w false (hd nn) (outK F nm c ec kk) σL))
             → (hb : VState.blocks σ ≡ St.blks F) (hf : VState.frame σ ≡ fr (rootFun ρ))
             → (pe : EnvN (rdOf θ σ) (VState.env σ) (nn ∷ nv) es) (po : StkN (rdOf θ σ) (VState.env σ) no os)
             → (bn : Below (St.fresh σL) nn) (bv : BelowA (St.fresh σL) nv) (bo : BelowA (St.fresh σL) no)
             → (kr : KR (rdOf θ σ) (F , ρ) kk r (VState.stack σ)) (ru : LocState.halted (Mem.loc (VState.vmem σ)) ≡ false)
             → (g : gets (VState.env σ) nn ≡ just ws) (vv : VV (rdOf θ σ) (mmu {F = F₁} i v) ws)
             → Tr (proj₁ (out-any {F₁} {Es} {S} {U′} {c} {r} {es} {os} {n} {σ} {θ} {F} ρ nn nv no ec kk ok σL {i} {v} {ws}
                                  ln fi hc hb hf pe po bn bv bo kr ru g vv)) σ
  tr-out-any ρ nn nv no ec kk ok σL ln fi hc hb hf pe po bn bv bo kr ru g (vmuC lc _ _ _) = ⊥-elim (lay-ne (trans (sym lc) ln))
  tr-out-any {n = n} ρ nn nv no ec kk ok σL ln fi hc hb hf pe po bn bv bo kr ru g (vnil _) =
    tr-out-nil {n = n} ρ nn nv no ec kk ok σL fi hc hb hf pe po bn bv bo kr ru (proj₁ (one-name nn g bn))
  tr-out-any {n = n} ρ nn nv no ec kk ok σL ln fi hc hb hf pe po bn bv bo kr ru g (vcons vvp atc _) =
    tr-out-cons {n = n} ρ nn nv no ec kk ok σL fi hc hb hf pe po bn bv bo kr ru (proj₁ (one-name nn g bn)) (proj₂ (one-name nn g bn)) vvp atc

  ----------------------------------------------------------------------
  -- 3. ★ the steps' traces
  ----------------------------------------------------------------------

  tr-eout-null : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                   {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ}
               → (ln : muLay F₁ ≡ lay-null) (eqs : see es ≡ mmu i v) (V : VRelated (eout ⨾ k) r (es ∥ os) n σ)
               → Tr (proj₁ (step-eout-null ln eqs V)) σ
  tr-eout-null {es = es} {σ = σ} ln eqs
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nn ∷ nv) ∥ₙ no) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , po) , ((bn , bv) , bo)) ; v-kr = kr ; v-run = ru } =
    let (ws , g , vv) = subst (ValN (rdOf θ σ) (VState.env σ) nn) eqs (envN-see nn nv es pe)
        pp = plainAt F L refl refl refl
    in tr-out-any ρ nn nv no ec kk (plainOk F L pp) σL ln (plainFin F L pp) (trans hc (plainCode F L pp)) hb hf pe po bn bv bo kr ru g vv

  tr-eoutq-null : ∀ {F₁ Es S U′} {k : Codeᴵ (LF∙ F₁ (μt F₁) ∷ μt F₁ ∷ Es ∣ S) U′} {r : Ret U′ T₀}
                    {es : Slots (μt F₁ ∷ Es)} {os : Stk S} {i v n σ}
                → (ln : muLay F₁ ≡ lay-null) (eqs : see es ≡ mmu i v) (V : VRelated (eoutq ⨾ k) r (es ∥ os) n σ)
                → Tr (proj₁ (step-eoutq-null ln eqs V)) σ
  tr-eoutq-null {es = es} {σ = σ} ln eqs
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((nn ∷ nv) ∥ₙ no) (ei , ec) kk ok σL fi)
           ; v-here = (hc , hb , hf , (pe , po) , ((bn , bv) , bo)) ; v-kr = kr ; v-run = ru } =
    let (ws , g , vv) = subst (ValN (rdOf θ σ) (VState.env σ) nn) eqs (envN-see nn nv es pe)
        pp = plainAt F L refl refl refl
    in tr-out-any ρ nn nv no ec kk (plainOk F L pp) σL ln (plainFin F L pp) (trans hc (plainCode F L pp)) hb hf pe po bn bv bo kr ru g vv
