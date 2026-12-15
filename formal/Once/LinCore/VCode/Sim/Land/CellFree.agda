-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.CellFree (was `VLandCFree`, T4b) — plan 0.159 (D740): ★ A CELL'S FREE
-- (`StepI.i-cfree`; a ν's: `VCode.Sim.Land.NuFree`) LANDS through its free trampoline's
-- cell part, as a one-shot closure's call (`VCode.Sim.Land.OneShotCall`): the image takes
-- the call, then the trampoline block's `fopen` (the cell freed); the
-- machine the cell call (`vcallc`, word 3 the contents type's free
-- trampoline, at a live index, found by `o-tfn`), then the prologue (the
-- contents loaded, the cell freed). The relation lands at
-- `call (kfree X) ⨾ end` in the trampoline's root (`VCode.Sim.Trampoline.OneShot.LtF`), the caller
-- suspended at its next point with no results (`kr-call`).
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
open import Data.Maybe.Base using (Maybe; just; nothing)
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

module Once.LinCore.VCode.Sim.Land.CellFree
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Core.Values fmt bw using (wsz; MV; mfn; Lam; hdr)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Key; BSig; _⨾_; end; call; cfree; kfree)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; frm)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; []ᵉ; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW; module In)
open import Once.LinCore.Lower fmt bw using (tl; idx)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; InvH; module InvH; inv-stepH)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-keep)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; vfree; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Check.Soundness fmt using (retC)
open import Data.Bool.Base using (true)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (_∥ₙ_; St; module St; freshV; hd; ldN; module Lowering; flatK?)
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


module LF {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; nextAt; module Next)
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open VRelW {FS} U wordOf using (VV; vnu; vfn; vv-len; place; LiveB)
  open In U using (inFc)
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
    using (xsF; FF; gF; codeTF; entryF; nmF; LtF; belowF; trampF-eq; atF)
  open Once.LinCore.VCode.Machine.CellCall.CC fmt ans bw {FS} U ncty wordOf ldConst fr P using (cell-call; callM; frm-call)
  open Once.LinCore.VCode.Machine.CellOpen.CO fmt ans bw {FS} U ncty wordOf ldConst fr P using (open-free; Kept; module Kept; off-in)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.CellCall.CT fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-cell; tr-ldN-free; callOK-cell; retF-of; retC-seqI)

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

  -- (G1) the free trampoline's point returns, its contents flat or not
  retTF : ∀ X j w m → retC (just 0) (vfree 0 w ⨾ codeTF X j m) ≡ true
  retTF X j w nothing  = refl
  retTF X j w (just _) = refl

  -- ★★ step₀'s case: a closure's free
  land-cfree : ∀ {Es kd g X A B S U′} {c : Codeᴵ (Es ∣ One ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {i}
                 {lam : Lam kd g X A B} {x : MV X} {os : Stk S} {n σ h k₀}
             → OTfn
             → InvI (es ∥ mfn i lam x ∷ˢ os) r n h → BaseR (cfree ⨾ c) r (es ∥ mfn i lam x ∷ˢ os) n σ k₀
             → Land (StepI.i-cfree {c = c} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n}) σ k₀
  land-cfree {Es} {kd} {g} {X} {A} {B} {S} {U′} {c} {r} {es} {i} {lam} {x} {os} {n} {σ@(vstate fb₀ bl₀ cd e (mem s al) sk)} {h} {k₀} oT inv
    (base record { v-θ = θ ; v-pt = vp-low {Fs} ρ L@(vlow (en ∥ₙ (np ∷ ns₀)) (ei , ec) kk kg σL fi)
                 ; v-here = (refl , hb , hf , (pe , ((_ , gV , vfn {wx = wx} w1 cc (xm , refl) co vx at lb) , pOs))
                                , (be , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr (nx , fsl , so)) =
    land (suc (length xs + 1)) k₀
         (StepI.i-fopen {k = call (kfree X) ⨾ end} {r = frm c es os r} {es = []ᵉ} {i = i} {lam = lam} {x = x} {os = []ˢ} {n = n} ⟫ done) refl
         (base (subst (VRelated (call (kfree X) ⨾ end) (frm c es os r) ([]ᵉ ∥ x ∷ˢ []ˢ) n) (sym EQ) W′)
               (tt , tt)
               (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (θ-of (sym EQ) W′))
                  (inj-keep (StepI.i-fopen {k = call (kfree X) ⨾ end} {r = frm c es os r} {es = []ᵉ} {i = i} {lam = lam} {x = x} {os = []ˢ} {n = n})
                            inv₁ (tt ∷ []) inj₁ inv′))
               (hfk , hfr)
               (subst FrameOK (sym EQ) FOK))
         refl
         (trans (cong (λ τ → LocState.ev-log (locOf {FS} ldConst fr τ)) EQ) (trans (Kept.k-log KP) (sym (++-identityʳ _))))
         (m≤n+m k₀ (vctrls {FS} ldConst fr P (suc (length xs + 1)) σ))
         TR
    where
      H = LocState.heapMem s
      wX = wsz X
      j = idx (inFc xm)
      ι = place θ i
      ptr = cellPtr ι
      Nx = nextAt Fs L tt
      L′ = Next.L′ Nx
      cK = codeOf Fs L′
      c₀ = St.fresh σL
      mF = flatK? (kfree X)
      gT = gF X j mF
      fg : findFn P (e-thunk (tl j)) ≡ just gT
      fg = oT (inFc xm) (trampF-eq xm)
      ep : e (hd np) ≡ just ptr
      ep = hd-get e np gV
      hw : H (cellLoc ι 3) ≡ just (SV-Code (tl j))
      hw = proj₁ (proj₂ (proj₂ (proj₂ at)))
      at5 : At H ι hdr wx
      at5 = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ at))))
      m₁ = callM (fr gT) (mem s al) ptr (SV-Code (tl j))
      st₁ = susp fb₀ bl₀ e cK [] ∷ sk
      xs = xsF X j
      e₀ = set ∅ 0 ptr
      S1 = cell-call fb₀ bl₀ cK sk e (mem s al) (hd np) 3 np [] ι (tl j) (ptr ∷ []) gT ep hw gV fg ru
      nd : All (λ d → ¬ 0 ≡ d) xs
      nd = Data.List.Relation.Unary.All.map (λ le → <⇒≢ le) (freshV-ge wX 1)
      len : length xs ≡ length wx
      len = trans (freshV-len wX 1) (sym (vv-len vx))
      OF = open-free (fr gT) (VFun.blocks gT) (codeTF X j mF) st₁ 0 ι xs wx wX e₀ m₁ (set-hit ∅ 0 ptr) nd at5 len
                     (proj₁ lb) (proj₁ (proj₂ lb)) ru
      m₂ = proj₁ OF
      KP : Kept m₁ m₂ (θ i ∷ [])
      KP = proj₂ (proj₂ OF)
      e₂ = sets e₀ xs wx
      σ₂ = vstate (fr gT) (VFun.blocks gT) (codeTF X j mF) e₂ m₂ st₁
      S1′ : stepS P σ ≡ vstate (fr gT) (VFun.blocks gT) (seqI (ldN 0 hdr xs) (vfree 0 (hdr + wX) ⨾ codeTF X j mF)) e₀ m₁ st₁
      S1′ = trans S1 (cong (λ cd′ → vstate (fr gT) (VFun.blocks gT) cd′ (sets ∅ (VFun.params gT) (ptr ∷ [])) m₁ st₁) (entryF X j mF))
      EQ : stepsS P (suc (length xs + 1)) σ ≡ σ₂
      EQ = steps-join σ (length xs + 1) S1′ (proj₁ (proj₂ OF))
      -- ★ (D744) the trace: the cell call (its arity, no results), then the prologue
      ar : length (ptr ∷ []) ≡ length (VFun.params gT)
      ar = refl
      bq : VFun.blocks gT ≡ []
      bq = refl
      rt = retF-of gT 0 _ bq (entryF X j mF) (trans (retC-seqI (just 0) (ldN 0 hdr xs) _) (retTF X j (hdr + wX) mF))
      OKc = callOK-cell e (mem s al) (hd np) 3 np [] ι (tl j) gT wX (ptr ∷ []) ep (s≤s z≤n) (s≤s (s≤s (s≤s z≤n)))
                        hw (proj₁ (proj₂ lb)) fg gV ar rt
      TR = tr-cell fb₀ bl₀ cK sk e (mem s al) (hd np) 3 np [] S1′ OKc
                   (tr-ldN-free 0 hdr xs 0 (hdr + wX) (codeTF X j mF) _ refl)
      fmT : Frm H (LocState.heapMem (Mem.loc m₂)) al (Mem.alloc m₂) (θ i ∷ [])
      fmT = frm-∘ (frm-call (fr gT) (mem s al) ptr (SV-Code (tl j))) (Kept.k-frm KP)
      inH = InvI.i-h inv
      injH = inj inH
      tlh = top-le es (mfn i lam x) os r inH
      one≤ : 1 ≤ cnt (mfn i lam x) i
      one≤ = ≤-trans (≤-reflexive (sym (δ-same i))) (m≤m+n (δ i i) (cnt x i))
      OFF = off-top θ es (mfn i lam x) os r inH injH (i ∷ []) (one≤ ∷ [])
      offx : Off θ x (θ i ∷ [])
      offx = off-in x i (λ j′ → ≤-trans (≤-reflexive (+-comm (cnt x j′) (δ i j′))) (tlh j′)) (InvH.i-le1 inH) injH
      gx : gets e₂ xs ≡ just wx
      gx = gets-sets-fresh e₀ wX 1 wx (vv-len vx)
      W′ : VRelated (call (kfree X) ⨾ end) (frm c es os r) ([]ᵉ ∥ x ∷ˢ []ˢ) n σ₂
      W′ = record
        { v-θ    = θ
        ; v-pt   = vp-low (r-tr gT (FF X j)) (LtF X (inFc xm))
        ; v-here = sym (atF X j mF) , refl , refl
                 , (tt , ((wx , gx , vv-frame fmT offx vx) , tt))
                 , belowF X j (inFc xm)
        ; v-kr   = kr-call ρ L′ hf hb (rsm-at refl)
                     (envN-frame fmT en es (proj₁ OFF) pe) (stkN-frame fmT ns₀ os (proj₁ (proj₂ OFF)) pOs)
                     c₀ refl be bOs (be , ([] , bOs))
                     (kr-frame fmT (proj₂ (proj₂ OFF)) kr)
        ; v-run  = trans (Kept.k-halted KP) ru }
      θ-of : ∀ {σ₁ σ₃ : VState} (q : σ₁ ≡ σ₃) (V : VRelated (call (kfree X) ⨾ end) (frm c es os r) ([]ᵉ ∥ x ∷ˢ []ˢ) n σ₁)
           → VRelated.v-θ (subst (VRelated (call (kfree X) ⨾ end) (frm c es os r) ([]ᵉ ∥ x ∷ˢ []ˢ) n) q V) ≡ VRelated.v-θ V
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
      inv₁ = proj₂ (inv-stepH (StepI.i-cfree {c = c} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n}) inH)
      inj₁ = inj-keep (StepI.i-cfree {c = c} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n}) inH (tt ∷ []) injH inv₁
