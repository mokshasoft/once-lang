-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.Observation (was `VLandIObs`, T4b) — plan 0.159 (D740): ★ A ν'S OBSERVATION
-- (`StepI.i-iobs`) LANDS through its trampoline's cell part, as a one-shot
-- closure's call (`VCode.Sim.Land.OneShotCall`): the image takes `i-iobs`, then the
-- trampoline block's `nopen` (the cell freed); the machine the cell call
-- (`vcallc`, word 1 the observation's trampoline, found by `o-tfn`), then
-- the prologue (the coalgebra and seed loaded, the cell freed). The
-- relation lands at `call (kobs ε F S) ⨾ end` in the trampoline's root
-- (`VCode.Sim.Trampoline.OneShot.LtO`), the caller suspended at its next point (`kr-call`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat
open import Data.Nat.Properties using (m≤n+m; m≤m+n; ≤-trans; ≤-reflexive; +-comm; <⇒≢)
open import Data.List using (List; []; _∷_; length)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; LocState; module LocState; SV-Code)
open import Once.CCC.Label using (e-thunk)
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Sim.Land.Observation
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; _⊗t_; LF∙; Nu; Coalg; ε)
open import Once.LinCore.Core.Values fmt bw using (wsz; MV; mnu; hdr)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Key; BSig; _⨾_; end; call; iobs; kobs)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; frm)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; []ᵉ; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Lower fmt bw using (tl; idx)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH; inv-stepH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vfree; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (_∥ₙ_; St; module St; st; freshV; hd; ldN; module Lowering)
open import Once.LinCore.VCode.Layers fmt ans bw using (locOf; vctrls)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.Trampoline
import Once.LinCore.VCode.Machine.CellCall
import Once.LinCore.VCode.Machine.CellOpen
import Once.LinCore.VCode.Trace.CellCall


module LO {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; nextAt; module Next)
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open VRelW {FS} U wordOf using (VV; vnu; vv-len; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; susp; findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (gets-∷; gets-sets-fresh; set-hit; freshV-ge; freshV-below; freshV-end; freshV-len)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (belowA-up)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; module Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open Once.LinCore.VCode.Sim.Trampoline.OneShot fmt ans bw {FS} ds f ldConst fr wordOf
    using (psO; cO; rsO; gO; trampO; entryO; codeTO; FO; nmO; LtO; belowO)
  open Once.LinCore.VCode.Machine.CellCall.CC fmt ans bw {FS} U ncty wordOf ldConst fr P using (cell-call; callM; frm-call)
  open Once.LinCore.VCode.Machine.CellOpen.CO fmt ans bw {FS} U ncty wordOf ldConst fr P using (open-free; Kept; module Kept; off-in)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.CellCall.CT fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-cell; tr-ldN-free; callOK-cell; retF-of; retC-seqI; ≡ᵇ-eq)

  -- ★ (D740) the trampoline table's fact (`VCode.Sim.Base.Assembly.BB.Owed.o-tfn`'s form)
  OTfn : Set
  OTfn = ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK U) {g : VFun ℕ}
       → tramp (idx p) κ ≡ g ∷ [] → findFn P (e-thunk (tl (idx p))) ≡ just g

  private
    frm-∘ : ∀ {H H₁ H₂ : HeapLocation → Maybe W} {al al₁ al₂ : AllocState {FS}} {L}
          → Frm H H₁ al al₁ [] → Frm H₁ H₂ al₁ al₂ L → Frm H H₂ al al₂ L
    frm-∘ f₁ f₂ = record
      { h-miss = λ hl q → trans (Frm.h-miss f₂ hl q) (Frm.h-miss f₁ hl [])
      ; a-size = λ x → trans (Frm.a-size f₂ x) (Frm.a-size f₁ x)
      ; a-next = trans (Frm.a-next f₂) (Frm.a-next f₁)
      ; a-free = λ x q → trans (Frm.a-free f₂ x q) (Frm.a-free f₁ x []) }

    hd-get : ∀ (e : Env) ns {w ws} → gets e ns ≡ just (w ∷ ws) → e (hd ns) ≡ just w
    hd-get e []       ()
    hd-get e (n ∷ ns) g =
      let (w′ , ws′ , eq , en , _) = gets-∷ e n ns g
      in trans en (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))

    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (m≤n+m c w)

    -- (no two spellings of a run compared: the count and the states as given)
    steps-join : ∀ (σ₀ : VState) {σ₁ σ₂ : VState} M → stepS P σ₀ ≡ σ₁ → stepsS P M σ₁ ≡ σ₂ → stepsS P (suc M) σ₀ ≡ σ₂
    steps-join σ₀ M e₁ e₂ = trans (cong (stepsS P M) e₁) e₂

  -- ★★ step₀'s case: a ν's observation
  land-iobs : ∀ {Δ} {ds′ : Defs Δ} {Es F S S′ U′} {k : Codeᴵ (Es ∣ LF∙ F (Nu F) ∷ S′) U′} {r : Ret U′ T₀} {es : Slots Es} {i}
                {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n σ h k₀}
            → OTfn
            → InvI (es ∥ mnu i p ∷ˢ os) r n h → BaseR (iobs ds′ ⨾ k) r (es ∥ mnu i p ∷ˢ os) n σ k₀
            → Land (StepI.i-iobs {ds = ds′} {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n}) σ k₀
  land-iobs {Δ} {ds′} {Es} {F} {S} {S′} {U′} {k} {r} {es} {i} {p} {os} {n} {σ@(vstate fb₀ bl₀ cd e (mem s al) sk)} {h} {k₀} oT inv
    (base record { v-θ = θ ; v-pt = vp-low {Fs} ρ L@(vlow (en ∥ₙ (np ∷ ns₀)) (ei , ec) kk kg σL fi)
                 ; v-here = (refl , hb , hf , (pe , ((_ , gV , vnu {wp = wp} (mo , refl) cc cf co vp at lb) , pOs))
                                , (be , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr (nx , fsl , so)) =
    land (suc (length ps + 1)) k₀
         (StepI.i-nopen {k = call (kobs ε F S) ⨾ end} {r = frm k es os r} {es = []ᵉ} {i = i} {p = p} {os = []ˢ} {n = n} ⟫ done) refl
         (base (subst (VRelated (call (kobs ε F S) ⨾ end) (frm k es os r) ([]ᵉ ∥ p ∷ˢ []ˢ) n) (sym EQ) W′)
               (tt , tt)
               (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (θ-of (sym EQ) W′))
                  (inj-keep (StepI.i-nopen {k = call (kobs ε F S) ⨾ end} {r = frm k es os r} {es = []ᵉ} {i = i} {p = p} {os = []ˢ} {n = n})
                            inv₁ (tt ∷ []) inj₁ inv′))
               (hfk , hfr)
               (subst FrameOK (sym EQ) FOK))
         refl
         (trans (cong (λ τ → LocState.ev-log (locOf {FS} ldConst fr τ)) EQ) (trans (Kept.k-log KP) (sym (++-identityʳ _))))
         (m≤n+m k₀ (vctrls {FS} ldConst fr P (suc (length ps + 1)) σ))
         TR
    where
      H = LocState.heapMem s
      wP = wsz (Coalg F S ⊗t S)
      wR = wsz (LF∙ F (Nu F))
      j = idx mo
      ι = place θ i
      ptr = cellPtr ι
      Nx = nextAt Fs L tt
      L′ = Next.L′ Nx
      cK = codeOf Fs L′
      c₀ = St.fresh σL
      rs₀ = proj₁ (freshV wR c₀)
      -- ★ the cell call: word 1 the observation's trampoline
      gT = gO ε F S j
      fg : findFn P (e-thunk (tl j)) ≡ just gT
      fg = oT mo (trampO ε F S j)
      ep : e (hd np) ≡ just ptr
      ep = hd-get e np gV
      hw : H (cellLoc ι 1) ≡ just (SV-Code (tl j))
      hw = proj₁ (proj₂ at)
      at5 : At H ι hdr wp
      at5 = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ at))))
      m₁ = callM (fr gT) (mem s al) ptr (SV-Code (tl j))
      st₁ = susp fb₀ bl₀ e cK rs₀ ∷ sk
      ps = psO ε F S j
      e₀ = set ∅ 0 ptr
      S1 = cell-call fb₀ bl₀ cK sk e (mem s al) (hd np) 1 np rs₀ ι (tl j) (ptr ∷ []) gT ep hw gV fg ru
      -- the prologue
      nd : All (λ d → ¬ 0 ≡ d) ps
      nd = Data.List.Relation.Unary.All.map (λ le → <⇒≢ le) (freshV-ge wP 1)
      len : length ps ≡ length wp
      len = trans (freshV-len wP 1) (sym (vv-len vp))
      OF = open-free (fr gT) (VFun.blocks gT) (codeTO ε F S j) st₁ 0 ι ps wp wP e₀ m₁ (set-hit ∅ 0 ptr) nd at5 len
                     (proj₁ lb) (proj₁ (proj₂ lb)) ru
      m₂ = proj₁ OF
      KP : Kept m₁ m₂ (θ i ∷ [])
      KP = proj₂ (proj₂ OF)
      e₂ = sets e₀ ps wp
      σ₂ = vstate (fr gT) (VFun.blocks gT) (codeTO ε F S j) e₂ m₂ st₁
      S1′ : stepS P σ ≡ vstate (fr gT) (VFun.blocks gT) (seqI (ldN 0 hdr ps) (vfree 0 (hdr + wP) ⨾ codeTO ε F S j)) e₀ m₁ st₁
      S1′ = trans S1 (cong (λ cd′ → vstate (fr gT) (VFun.blocks gT) cd′ (sets ∅ (VFun.params gT) (ptr ∷ [])) m₁ st₁) (entryO ε F S j))
      EQ : stepsS P (suc (length ps + 1)) σ ≡ σ₂
      EQ = steps-join σ (length ps + 1) S1′ (proj₁ (proj₂ OF))
      -- ★ (D744) the trace: the cell call (its arity, its return count), then the prologue
      ar : length (ptr ∷ []) ≡ length (VFun.params gT)
      ar = refl
      bq : VFun.blocks gT ≡ []
      bq = refl
      rt = retF-of gT (length rs₀) _ bq (entryO ε F S j)
             (trans (retC-seqI (just (length rs₀)) (ldN 0 hdr ps) _)
                    (≡ᵇ-eq (length (rsO ε F S j)) (length rs₀) (trans (freshV-len wR (cO ε F S j)) (sym (freshV-len wR c₀)))))
      OKc = callOK-cell e (mem s al) (hd np) 1 np rs₀ ι (tl j) gT wP (ptr ∷ []) ep (s≤s z≤n) (s≤s z≤n)
                        hw (proj₁ (proj₂ lb)) fg gV ar rt
      TR = tr-cell fb₀ bl₀ cK sk e (mem s al) (hd np) 1 np rs₀ S1′ OKc
                   (tr-ldN-free 0 hdr ps 0 (hdr + wP) (codeTO ε F S j) _ refl)
      fmT : Frm H (LocState.heapMem (Mem.loc m₂)) al (Mem.alloc m₂) (θ i ∷ [])
      fmT = frm-∘ (frm-call (fr gT) (mem s al) ptr (SV-Code (tl j))) (Kept.k-frm KP)
      -- the image's counts: the cell once, its contents beside it
      inH = InvI.i-h inv
      injH = inj inH
      tlh = top-le es (mnu i p) os r inH
      one≤ : 1 ≤ cnt (mnu i p) i
      one≤ = ≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) (cnt p i))
      OFF = off-top θ es (mnu i p) os r inH injH (i ∷ []) (one≤ ∷ [])
      offp : Off θ p (θ i ∷ [])
      offp = off-in p i (λ j′ → ≤-trans (≤-reflexive (+-comm (cnt p j′) (δ i j′))) (tlh j′)) (InvH.i-le1 inH) injH
      gx : gets e₂ ps ≡ just wp
      gx = gets-sets-fresh e₀ wP 1 wp (vv-len vp)
      up = up-fresh wR c₀
      W′ : VRelated (call (kobs ε F S) ⨾ end) (frm k es os r) ([]ᵉ ∥ p ∷ˢ []ˢ) n σ₂
      W′ = record
        { v-θ    = θ
        ; v-pt   = vp-low (r-tr gT (st (FO ε F S j) [])) (LtO ε F S j mo)
        ; v-here = refl , refl , refl
                 , (tt , ((wp , gx , vv-frame fmT offp vp) , tt))
                 , belowO ε F S j mo
        ; v-kr   = kr-call ρ L′ hf hb (rsm-at refl)
                     (envN-frame fmT en es (proj₁ OFF) pe) (stkN-frame fmT ns₀ os (proj₁ (proj₂ OFF)) pOs)
                     c₀ refl be bOs
                     (belowA-up {c = c₀} {Ts = Es} en be up , (freshV-below wR c₀ , belowA-up {c = c₀} ns₀ bOs up))
                     (kr-frame fmT (proj₂ (proj₂ OFF)) kr)
        ; v-run  = trans (Kept.k-halted KP) ru }
      θ-of : ∀ {σ₁ σ₃ : VState} (q : σ₁ ≡ σ₃) (V : VRelated (call (kobs ε F S) ⨾ end) (frm k es os r) ([]ᵉ ∥ p ∷ˢ []ˢ) n σ₁)
           → VRelated.v-θ (subst (VRelated (call (kobs ε F S) ⨾ end) (frm k es os r) ([]ᵉ ∥ p ∷ˢ []ˢ) n) q V) ≡ VRelated.v-θ V
      θ-of refl V = refl
      anext : AllocState.next-heap-ref (Mem.alloc m₂) ≡ AllocState.next-heap-ref al
      anext = Frm.a-next fmT
      FOK : FrameOK σ₂
      FOK = ( (subst (1 ≤_) (sym anext) (proj₁ nx)
              , λ y le → trans (Frm.a-free fmT y (ne y (subst (_≤ y) anext le) ∷ [])) (proj₂ nx y (subst (_≤ y) anext le)))
            , Kept.k-slots KP
            , subst (λ z → SavedOK z st₁) (sym (Kept.k-saved KP)) (fsl , so) )
        where
          ne : ∀ y → AllocState.next-heap-ref al ≤ y → ¬ y ≡ θ i
          ne y le q = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans (proj₁ (proj₂ (proj₂ lb))) (subst (AllocState.next-heap-ref al ≤_) q le))
      inv₁ = proj₂ (inv-stepH (StepI.i-iobs {ds = ds′} {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n}) inH)
      inj₁ = inj-keep (StepI.i-iobs {ds = ds′} {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n}) inH (tt ∷ []) injH inv₁
