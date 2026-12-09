-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.Reclose (was `VLandRecl`, T4b) — plan 0.159 R2b (D741): ★ A COPY'S RECLOSE
-- LANDS (`i-reclose`, `i-recloseν`). The environment's top is the old cell
-- (`see es ≡ mfn i lam x`, a ν's `mnu i p`); its words 1–4 are read off its
-- `vfn`/`vnu` (`old-fn`, `old-nu`) and copied into the fresh cell, so its
-- code facts (`Word1`, `CodeOf*`) carry over word for word. The machine runs
-- `recloseIs` (`VCode.Sim.Step.Reclose.rc-core`); the relation lands at the next point
-- (`nextAt reclose`: the new cell's name on top), the placement grown at
-- the fresh id, `Inj` by `ext-inj` (as D734's `land-alloc`), the log kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Function.Base using (case_of_)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState)

module Once.LinCore.VCode.Sim.Land.Reclose
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; LTy; LF; _⊗t_; Fn; Nu; Coalg; ε)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; _⨾_; reclose; okey; kobs)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; isLoop)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw using (univ; module ProgramW; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mfn; mnu; Lam; szc; szν; hdr; wsz; alloc)
open import Once.LinCore.Events.Semantics fmt ans bw using (play)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI; inv-stepH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; _∥ₙ_; module St; hd)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (HFree; HFreeR; inj-less; invH-unique)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext-inj)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Header
import Once.LinCore.VCode.Sim.Step.Reclose
import Once.LinCore.VCode.Machine.RecloseRun
import Once.LinCore.VCode.Sim.Step.RecloseRelation
import Once.LinCore.VCode.Trace.Residue

module LR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; vp-low; FrameOK; moved; rdOf)
  open At U ncty using (vlow; Next; module Next; nextAt; codeOf)
  open Rel {FS} U wordOf using (W; At; cellPtr; CodeOf; CodeOfC; CodeOfF; Word1)
  open VRelW {FS} U wordOf using (Rd; θR; hpR; alR; VV; vfn; vnu; place; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; module VState)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; below-up; gets-∷; gets-len; freshV-ge)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; envN-see; belowA-up)
  open Once.LinCore.VCode.Machine.RecloseRun.RL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (N4; W4)
  open Once.LinCore.VCode.Sim.Step.Reclose.SR fmt ans bw {FS} ds f ldConst fr wordOf Pv using (rc-core; rc-top; module RcOut; stR; envR; rdR; nextOf)
  open Once.LinCore.VCode.Sim.Step.RecloseRelation.RR fmt ans bw {FS} ds f ldConst fr wordOf Pv using (rc-rel)
  open Once.LinCore.VCode.Sim.Step.Header.SH fmt ans bw {FS} ds f ldConst fr wordOf Pv using (Built; logOf)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open L Pv using (Land; land)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  ----------------------------------------------------------------------
  -- the old cell, as its words read it
  ----------------------------------------------------------------------

  -- the cell's name, its pointer; its words 1–4; its block below the counter
  record OldC (rd : Rd) (e : Env) (c₀ : Nm) (i : Id) (w₁ w₂ w₃ w₄ : W) : Set where
    field
      ec : e (hd c₀) ≡ just (cellPtr (place (θR rd) i))
      ax : At (hpR rd) (place (θR rd) i) 1 (W4 w₁ w₂ w₃ w₄)
      sx : θR rd i < AllocState.next-heap-ref (alR rd)
      bc : ∀ {c₅} → Below c₅ c₀ → hd c₀ < c₅

  private
    one-ptr : ∀ (e : Env) c cs {p} → gets e (c ∷ cs) ≡ just (p ∷ []) → e c ≡ just p
    one-ptr e c cs g =
      let (w , ws′ , eq , ew , _) = gets-∷ e c cs g
      in trans ew (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

    at4 : ∀ {H : _} {x : Id} {w₀ w₁ w₂ w₃ w₄ : W} {ws} → At H x 0 (w₀ ∷ w₁ ∷ w₂ ∷ w₃ ∷ w₄ ∷ ws) → At H x 1 (W4 w₁ w₂ w₃ w₄)
    at4 (_ , a₁ , a₂ , a₃ , a₄ , _) = a₁ , a₂ , a₃ , a₄ , tt

  -- a closure's cell
  record OldFn (rd : Rd) (e : Env) (c₀ : Nm) {kd g X A B} (lam : Lam kd g X A B) (i : Id) : Set where
    field
      w₁ w₂ w₃ w₄ : W
      o1 : Word1 lam w₁
      o2 : CodeOfC X w₂
      o3 : CodeOfF X w₃
      o4 : CodeOf (okey lam) w₄
      oc : OldC rd e c₀ i w₁ w₂ w₃ w₄

  old-fn : ∀ {rd e kd g X A B i} {lam : Lam kd g X A B} {x : MV X} (c₀ : Nm) → ValN rd e c₀ (mfn i lam x) → OldFn rd e c₀ lam i
  old-fn []       (_ , refl , ())
  old-fn {e = e} (c ∷ cs) (_ , g , vfn {wb = wb} {wc} {wf} {wo} w1 cc cf co px at lb) =
    record { w₁ = wb ; w₂ = wc ; w₃ = wf ; w₄ = wo ; o1 = w1 ; o2 = cc ; o3 = cf ; o4 = co
           ; oc = record { ec = one-ptr e c cs g ; ax = at4 at ; sx = proj₁ (proj₂ (proj₂ lb)) ; bc = λ { (p ∷ _) → p } } }

  -- a ν's cell
  record OldNu (rd : Rd) (e : Env) (c₀ : Nm) (F : LF) (S : LTy) (i : Id) : Set where
    field
      w₁ w₂ w₃ w₄ : W
      o1 : CodeOf (_ , kobs ε F S) w₁
      o2 : CodeOfC (cty (F , S)) w₂
      o3 : CodeOfF (cty (F , S)) w₃
      o4 : CodeOf (_ , kobs ε F S) w₄
      oc : OldC rd e c₀ i w₁ w₂ w₃ w₄

  old-nu : ∀ {rd e F S i} {p : MV (Coalg F S ⊗t S)} (c₀ : Nm) → ValN rd e c₀ (mnu i p) → OldNu rd e c₀ F S i
  old-nu []       (_ , refl , ())
  old-nu {e = e} (c ∷ cs) (_ , g , vnu {wo = wo} {wc} {wf} {wo′} o cc cf o′ pp at lb) =
    record { w₁ = wo ; w₂ = wc ; w₃ = wf ; w₄ = wo′ ; o1 = o ; o2 = cc ; o3 = cf ; o4 = o′
           ; oc = record { ec = one-ptr e c cs g ; ax = at4 at ; sx = proj₁ (proj₂ (proj₂ lb)) ; bc = λ { (q ∷ _) → q } } }

  ----------------------------------------------------------------------
  -- the fresh names: the new cell's `c₅`, the copies' four above it
  ----------------------------------------------------------------------

  private
    ge5 : ∀ c₅ → All (c₅ ≤_) (c₅ ∷ N4 (suc c₅) (suc (suc c₅)) (suc (suc (suc c₅))) (suc (suc (suc (suc c₅)))))
    ge5 c₅ = freshV-ge 5 c₅

    gt4 : ∀ c₅ → All (λ t → ¬ c₅ ≡ t) (N4 (suc c₅) (suc (suc c₅)) (suc (suc (suc c₅))) (suc (suc (suc (suc c₅)))))
    gt4 c₅ = Data.List.Relation.Unary.All.map (λ p → Data.Nat.Properties.<⇒≢ p) (freshV-ge 4 (suc c₅))

    ne5 : ∀ {c} c₅ → c < c₅ → All (λ d → ¬ c ≡ d) (c₅ ∷ N4 (suc c₅) (suc (suc c₅)) (suc (suc (suc c₅))) (suc (suc (suc (suc c₅)))))
    ne5 c₅ lt = Data.List.Relation.Unary.All.map (λ p → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt p)) (ge5 c₅)

    up5 : ∀ c₅ → c₅ < suc (suc (suc (suc (suc c₅))))
    up5 c₅ = Data.Nat.Properties.m≤n+m (suc c₅) 4

  ----------------------------------------------------------------------
  -- ★ the steps
  ----------------------------------------------------------------------

  -- a closure's copy closed again: a fresh cell `j` with the old cell's code words (`j` abstract
  -- here: at a concrete id, `ext θ j x j` would be normalised in every comparison)
  step-recl-fn : ∀ {Es kd g X A B S U′} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U′} {r : Ret U′ T₀}
                   {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {x′ : MV X} {os : Stk S} {n σ h} (j : Id)
               → see es ≡ mfn i lam x
               → (V : VRelated (reclose ⨾ k) r (es ∥ x′ ∷ˢ os) n σ) → InvH (es ∥ (x′ ∷ˢ os)) r n h → h j ≡ 0 → FrameOK σ
               → Σ (Built k r (es ∥ mfn j lam x′ ∷ˢ os) (suc n) σ (VRelated.v-θ V) j h) λ B → Tr (proj₁ B) σ
  step-recl-fn {X = X} {k = k} {r} {lam} {i} {x} {es} {x′} {os} {n} {σ} {h} j q
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((c₀ ∷ en) ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , ((bc₀ , be) , (bv , bo))) ; v-kr = kr ; v-run = ru } inv hj fok =
    rc-rel ρ L′ R refl hb hf top ((below-up c₀ bc₀ up , belowA-up en be up) , ((up5 c₅ ∷ []) , belowA-up ns₀ bo up)) , RcOut.tr R
    where
      c₅  = St.fresh σL
      Nx  = nextAt F L tt
      L′  = Next.L′ Nx
      O   = old-fn {lam = lam} {x = x} c₀ (subst (λ v → ValN (rdOf θ σ) (VState.env σ) c₀ v) q (envN-see c₀ en es pe))
      oc  = OldFn.oc O
      lna : length na ≡ wsz X
      lna = trans (sym (gets-len (VState.env σ) na (proj₁ (proj₂ pv)))) (vv-len (proj₂ (proj₂ pv)))
      R = rc-core {σ = σ} {θ = θ} {j = j} {h = h} (codeOf F L′) (hd c₀) (place θ i) c₅
                  (suc c₅) (suc (suc c₅)) (suc (suc (suc c₅))) (suc (suc (suc (suc c₅))))
                  (wsz X) (OldFn.w₁ O) (OldFn.w₂ O) (OldFn.w₃ O) (OldFn.w₄ O)
                  (c₀ ∷ en) ns₀ es os x′ na (proj₁ pv) r
                  (trans hc (Next.at Nx)) pe (bc₀ , be) (proj₁ (proj₂ pv)) (proj₂ (proj₂ pv)) bv po bo
                  (OldC.ec oc) (OldC.ax oc) (OldC.sx oc) (ne5 c₅ (OldC.bc oc bc₀)) (gt4 c₅)
                  (Data.List.Relation.Unary.All.tail (ge5 c₅))
                  (subst (λ z → suc (4 + z) ≤ hdr + wsz X) (sym lna) Data.Nat.Properties.≤-refl)
                  kr inv hj fok ru
      top = rc-top {y = mfn j lam x′} R (λ pa at lb → vfn (OldFn.o1 O) (OldFn.o2 O) (OldFn.o3 O) (OldFn.o4 O) pa at lb)
      up = Data.Nat.Properties.<⇒≤ (up5 c₅)

  -- a ν's copy closed again: a fresh cell `j` with the old cell's code words
  step-recl-nu : ∀ {Es F S S′ U′} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U′} {r : Ret U′ T₀}
                   {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {p′ : MV (Coalg F S ⊗t S)} {os : Stk S′} {n σ h} (j : Id)
               → see es ≡ mnu i p
               → (V : VRelated (reclose ⨾ k) r (es ∥ p′ ∷ˢ os) n σ) → InvH (es ∥ (p′ ∷ˢ os)) r n h → h j ≡ 0 → FrameOK σ
               → Σ (Built k r (es ∥ mnu j p′ ∷ˢ os) (suc n) σ (VRelated.v-θ V) j h) λ B → Tr (proj₁ B) σ
  step-recl-nu {F = Fν} {S = Sν} {k = k} {r} {i} {p} {es} {p′} {os} {n} {σ} {h} j q
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((c₀ ∷ en) ∥ₙ (na ∷ ns₀)) (ei , ec) kk kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (pv , po)) , ((bc₀ , be) , (bv , bo))) ; v-kr = kr ; v-run = ru } inv hj fok =
    rc-rel ρ L′ R refl hb hf top ((below-up c₀ bc₀ up , belowA-up en be up) , ((up5 c₅ ∷ []) , belowA-up ns₀ bo up)) , RcOut.tr R
    where
      c₅  = St.fresh σL
      Nx  = nextAt F L tt
      L′  = Next.L′ Nx
      O   = old-nu {p = p} c₀ (subst (λ v → ValN (rdOf θ σ) (VState.env σ) c₀ v) q (envN-see c₀ en es pe))
      oc  = OldNu.oc O
      lna : length na ≡ wsz (Coalg Fν Sν ⊗t Sν)
      lna = trans (sym (gets-len (VState.env σ) na (proj₁ (proj₂ pv)))) (vv-len (proj₂ (proj₂ pv)))
      R = rc-core {σ = σ} {θ = θ} {j = j} {h = h} (codeOf F L′) (hd c₀) (place θ i) c₅
                  (suc c₅) (suc (suc c₅)) (suc (suc (suc c₅))) (suc (suc (suc (suc c₅))))
                  (wsz (Coalg Fν Sν ⊗t Sν)) (OldNu.w₁ O) (OldNu.w₂ O) (OldNu.w₃ O) (OldNu.w₄ O)
                  (c₀ ∷ en) ns₀ es os p′ na (proj₁ pv) r
                  (trans hc (Next.at Nx)) pe (bc₀ , be) (proj₁ (proj₂ pv)) (proj₂ (proj₂ pv)) bv po bo
                  (OldC.ec oc) (OldC.ax oc) (OldC.sx oc) (ne5 c₅ (OldC.bc oc bc₀)) (gt4 c₅)
                  (Data.List.Relation.Unary.All.tail (ge5 c₅))
                  (subst (λ z → suc (4 + z) ≤ hdr + wsz (Coalg Fν Sν ⊗t Sν)) (sym lna) Data.Nat.Properties.≤-refl)
                  kr inv hj fok ru
      top = rc-top {y = mnu j p′} R (λ pa at lb → vnu (OldNu.o1 O) (OldNu.o2 O) (OldNu.o3 O) (OldNu.o4 O) pa at lb)
      up = Data.Nat.Properties.<⇒≤ (up5 c₅)

  ----------------------------------------------------------------------
  -- ★ the landings
  ----------------------------------------------------------------------

  -- a step that allocates the one fresh cell `j`, built (as D734's `land-alloc`, for any such step)
  land-build : ∀ {sh U′ sh′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m : Cfg sh} {n} {k : Codeᴵ sh′ U′} {m′ : Cfg sh′} {j : Id} {σ h k₀}
               (st : StepI c r m n (alloc j ∷ []) k r m′ (suc n)) → isLoop st ≡ 0 → HFree k
             → (V : VRelated c r m n σ) → (∀ {h′} → InvH m r n h′ → Inj (VRelated.v-θ V) h′) → HFreeR r → InvI m r n h
             → Σ (Built k r m′ (suc n) σ (VRelated.v-θ V) j h) (λ B → Tr (proj₁ B) σ)
             → Land st σ k₀
  land-build {k₀ = k₀} st il hfk V inj hfr inv ((N , σ′ , Eq , (W , θW) , FH , LOG , FO) , T) =
    case moved Eq W of λ where
      (W′ , θW′) →
        land N k₀ done refl
          (base W′ hfk
             (λ {h′} inv′ → subst (λ θ → Inj θ h′) (sym (trans θW′ θW))
                (inj-less (ext-inj _ _ (inj (InvI.i-h inv)) FH)
                   (λ i → Data.Nat.Properties.≤-reflexive (invH-unique inv′ (proj₂ (inv-stepH st (InvI.i-h inv))) i))))
             hfr (subst FrameOK (sym Eq) FO))
          refl
          (trans (cong logOf Eq) (trans LOG (sym (Data.List.Properties.++-identityʳ _))))
          (subst (λ z → z + k₀ ≤ _) (sym il) (Data.Nat.Properties.m≤n+m k₀ _))
          T

  -- ★ step₀'s case at a closure's reclose
  land-reclose : ∀ {Es kd g X A B S U′} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U′} {r : Ret U′ T₀}
                   {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {x′ : MV X} {os : Stk S} {n σ h k₀}
               → (q : see es ≡ mfn i lam x)
               → InvI (es ∥ x′ ∷ˢ os) r n h → BaseR (reclose ⨾ k) r (es ∥ x′ ∷ˢ os) n σ k₀
               → Land (StepI.i-reclose {k = k} {r = r} {es = es} {x′ = x′} {os = os} {n = n} q) σ k₀
  land-reclose {X = X} {k = k} {r} {es = es} {x′} {os} {n} q inv (base V (_ , hfk) inj hfr fok) =
    land-build (StepI.i-reclose {k = k} {r = r} {es = es} {x′ = x′} {os = os} {n = n} q) refl hfk V inj hfr inv
      (step-recl-fn (szc X , n) q V (InvI.i-h inv) (InvH.i-above (InvI.i-h inv) (szc X , n) Data.Nat.Properties.≤-refl) fok)

  -- ★ step₀'s case at a ν's reclose
  land-recloseν : ∀ {Es F S S′ U′} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U′} {r : Ret U′ T₀}
                    {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {p′ : MV (Coalg F S ⊗t S)} {os : Stk S′} {n σ h k₀}
                → (q : see es ≡ mnu i p)
                → InvI (es ∥ p′ ∷ˢ os) r n h → BaseR (reclose ⨾ k) r (es ∥ p′ ∷ˢ os) n σ k₀
                → Land (StepI.i-recloseν {k = k} {r = r} {es = es} {p′ = p′} {os = os} {n = n} q) σ k₀
  land-recloseν {F = F} {S = S} {k = k} {r} {es = es} {p′} {os} {n} q inv (base V (_ , hfk) inj hfr fok) =
    land-build (StepI.i-recloseν {k = k} {r = r} {es = es} {p′ = p′} {os = os} {n = n} q) refl hfk V inj hfr inv
      (step-recl-nu (szν F S , n) q V (InvI.i-h inv) (InvH.i-above (InvI.i-h inv) (szν F S , n) Data.Nat.Properties.≤-refl) fok)
