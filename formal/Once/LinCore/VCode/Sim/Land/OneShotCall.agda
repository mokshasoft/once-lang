-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Land.OneShotCall (was `VLandICall`, T4b) — plan 0.159 (D740): ★ A ONE-SHOT CLOSURE'S CALL
-- (`StepI.i-icall`) LANDS through its trampoline's cell part. The image
-- takes `i-icall`, then the trampoline block's `open1` (the cell freed);
-- the machine takes the cell call (`vcallc`, `VCode.Machine.CellCall`: the code word 4
-- names the body's trampoline, found by `o-tfn`), then the prologue
-- (`VCode.Machine.CellOpen`: the contents loaded, the cell freed). The relation lands
-- at the trampoline's `call (kbody1 …) ⨾ end` in its root
-- (`VCode.Sim.Relation.Root.r-tr`, `VCode.Sim.Trampoline.OneShot.Lt1`), the caller suspended at its next point
-- (`kr-call`, as `VCode.Sim.Step.BlockCall`), every value but the cell off its block.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _≤_; s≤s; z≤n)
import Data.Nat
open import Data.Nat.Properties using (m≤n+m; m≤m+n; ≤-trans; ≤-reflexive; +-comm; +-monoʳ-≤; <⇒≢)
open import Data.List using (List; []; _∷_; _++_; length)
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

module Once.LinCore.VCode.Sim.Land.OneShotCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; once)
open import Once.LinCore.Core.Values fmt bw using (wsz; mfn; mpair; Lam; c1; hdr)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; Key; BSig; _⨾_; end; call; icall; kbody1)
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
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (_∥ₙ_; St; module St; st; freshV; hd; ldN; module Lowering)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Layers fmt ans bw using (vctrls)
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

module LI {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; codeOf; nextAt; module Next)
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open VRelW {FS} U wordOf using (VV; vpair; vfn; vv-len; place; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; set; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; susp; findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (gets-∷; gets-++⁺; gets-sets-fresh; gets-sets-below; sets-miss; set-hit; freshV-ge; freshV-below; freshV-end; freshV-len; below-up)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (belowA-up)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; module Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open Once.LinCore.VCode.Sim.Trampoline.OneShot fmt ans bw {FS} ds f ldConst fr wordOf
    using (as₁; c₁; xs₁; c₂; rs₁; c₃; g1; tramp1; entry1; codeT1; F1; nm1; Lt1; below1; params1; blocks1)
  open Once.LinCore.VCode.Machine.CellCall.CC fmt ans bw {FS} U ncty wordOf ldConst fr P using (cell-call; callM; frm-call)
  open Once.LinCore.VCode.Machine.CellOpen.CO fmt ans bw {FS} U ncty wordOf ldConst fr P using (open-free; Kept; module Kept; off-in)
  open L P using (Land; land)
  open Once.LinCore.VCode.Trace.CellCall.CT fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-cell; tr-ldN-free; callOK-cell; retF-of; retC-seqI; ≡ᵇ-eq)

  -- ★ (D740) the trampoline table's fact (`VCode.Sim.Base.Assembly.BB.Owed.o-tfn`'s form)
  OTfn : Set
  OTfn = ∀ {σ′ : BSig} {κ : Key σ′} (p : (σ′ , κ) ∈ allK U) {g : VFun ℕ}
       → tramp (idx p) κ ≡ g ∷ [] → findFn P (e-thunk (tl (idx p))) ≡ just g

  private
    -- frames composed: nothing freed, then `L`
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

    one≤c₁ : ∀ wA → 1 ≤ c₁ wA
    one≤c₁ wA = up-fresh wA 1

    c₁≤c₂ : ∀ wA wX → c₁ wA ≤ c₂ wA wX
    c₁≤c₂ wA wX = up-fresh wX (c₁ wA)

  -- ★★ step₀'s case: a one-shot closure's call
  land-icall : ∀ {Es g X A B S U′} {k : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀} {es : Slots Es} {i}
                 {lam : Lam once g X A B} {x a} {os : Stk S} {n σ h k₀}
             → OTfn
             → InvI (es ∥ mpair (mfn i lam x) a ∷ˢ os) r n h → BaseR (icall ⨾ k) r (es ∥ mpair (mfn i lam x) a ∷ˢ os) n σ k₀
             → Land (StepI.i-icall {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n}) σ k₀
  land-icall {Es} {g} {X} {A} {B} {S} {U′} {k} {r} {es} {i} {c1 dz b γ} {x} {a} {os} {n} {σ@(vstate fb₀ bl₀ cd e (mem s al) sk)} {h} {k₀} oT inv
    (base record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (en ∥ₙ (np ∷ ns₀)) (ei , ec) kk kg σL fi)
                 ; v-here = (refl , hb , hf , (pe , ((_ , gV , vpair {wb = wv} (vfn {wx = wx} w1 cc cf (mo , refl) vx at lb) va) , pOs))
                                , (be , (bV , bOs)))
                 ; v-kr = kr ; v-run = ru }
          (_ , hfk) inj hfr (nx , fsl , so)) =
    land (suc (length xs + 1)) k₀ (StepI.i-open1 {k = call (kbody1 dz b γ) ⨾ end} {r = frm k es os r} {es = []ᵉ} {i = i}
                                     {lam = c1 dz b γ} {x = x} {a = a} {os = []ˢ} {n = n} ⟫ done) refl
         (base (subst (VRelated (call (kbody1 dz b γ) ⨾ end) (frm k es os r) ([]ᵉ ∥ mpair x a ∷ˢ []ˢ) n) (sym EQ) W′)
               (tt , tt)
               (λ {h′} inv′ → subst (λ θ′ → Inj θ′ h′) (sym (θ-of (sym EQ) W′))
                  (inj-keep (StepI.i-open1 {k = call (kbody1 dz b γ) ⨾ end} {r = frm k es os r} {es = []ᵉ} {i = i}
                                           {lam = c1 dz b γ} {x = x} {a = a} {os = []ˢ} {n = n})
                            inv₁ (tt ∷ []) inj₁ inv′))
               (hfk , hfr)
               (subst FrameOK (sym EQ) FOK))
         refl
         (trans (cong (λ τ → LocState.ev-log (Mem.loc (VState.vmem τ))) EQ) (trans (Kept.k-log KP) (sym (++-identityʳ _))))
         (m≤n+m k₀ (vctrls {FS} ldConst fr P (suc (length xs + 1)) σ))
         TR
    where
      H = LocState.heapMem s
      wA = wsz A
      wX = wsz X
      wB = wsz B
      j = idx mo
      ι = place θ i
      ptr = cellPtr ι
      -- the caller's next point
      Nx = nextAt F L tt
      L′ = Next.L′ Nx
      cK = codeOf F L′
      c₀ = St.fresh σL
      rs₀ = proj₁ (freshV wB c₀)
      -- ★ the cell call: word 4 the body's trampoline
      gT = g1 dz b γ j
      fg : findFn P (e-thunk (tl j)) ≡ just gT
      fg = oT mo (tramp1 dz b γ j)
      ep : e (hd np) ≡ just ptr
      ep = hd-get e np gV
      hw : H (cellLoc ι 4) ≡ just (SV-Code (tl j))
      hw = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ at))))
      at5 : At H ι hdr wx
      at5 = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ at))))
      m₁ = callM (fr gT) (mem s al) ptr (SV-Code (tl j))
      st₁ = susp fb₀ bl₀ e cK rs₀ ∷ sk
      as = as₁ wA
      xs = xs₁ wA wX
      e₀ = sets (set ∅ 0 ptr) as wv
      S1 = cell-call fb₀ bl₀ cK sk e (mem s al) (hd np) 4 np rs₀ ι (tl j) (ptr ∷ wv) gT ep hw gV fg ru
      -- ★ (D744) the trace: the cell call (its arity, its return count), then the prologue
      ar : length (ptr ∷ wv) ≡ length (VFun.params gT)
      ar = trans (cong suc (trans (vv-len va) (sym (freshV-len wA 1)))) (cong length (sym (params1 dz b γ j)))
      rt = retF-of gT (length rs₀) _ (blocks1 dz b γ j) (entry1 dz b γ j)
             (trans (retC-seqI (just (length rs₀)) (ldN 0 hdr xs) _)
                    (≡ᵇ-eq (length (rs₁ wA wX wB)) (length rs₀) (trans (freshV-len wB (c₂ wA wX)) (sym (freshV-len wB c₀)))))
      OKc = callOK-cell e (mem s al) (hd np) 4 np rs₀ ι (tl j) gT wX (ptr ∷ wv) ep (s≤s z≤n) (s≤s (s≤s (s≤s (s≤s z≤n))))
                        hw (proj₁ (proj₂ lb)) fg gV ar rt
      TR = tr-cell fb₀ bl₀ cK sk e (mem s al) (hd np) 4 np rs₀ S1 OKc
                   (tr-ldN-free 0 hdr xs 0 (hdr + wX) (codeT1 dz b γ j) _ (entry1 dz b γ j))
      -- the prologue
      nd : All (λ d → ¬ 0 ≡ d) xs
      nd = Data.List.Relation.Unary.All.map (λ le → <⇒≢ (≤-trans (one≤c₁ wA) le)) (freshV-ge wX (c₁ wA))
      ep₀ : e₀ 0 ≡ just ptr
      ep₀ = trans (sets-miss (set ∅ 0 ptr) as wv 0 (Data.List.Relation.Unary.All.map (λ le → <⇒≢ le) (freshV-ge wA 1))) (set-hit ∅ 0 ptr)
      len : length xs ≡ length wx
      len = trans (freshV-len wX (c₁ wA)) (sym (vv-len vx))
      OF = open-free (fr gT) (VFun.blocks gT) (codeT1 dz b γ j) st₁ 0 ι xs wx wX e₀ m₁ ep₀ nd at5 len
                     (proj₁ lb) (proj₁ (proj₂ lb)) ru
      m₂ = proj₁ OF
      KP : Kept m₁ m₂ (θ i ∷ [])
      KP = proj₂ (proj₂ OF)
      e₂ = sets e₀ xs wx
      σ₂ = vstate (fr gT) (VFun.blocks gT) (codeT1 dz b γ j) e₂ m₂ st₁
      EQ : stepsS P (suc (length xs + 1)) σ ≡ σ₂
      EQ = trans (cong (stepsS P (length xs + 1))
                   (trans S1 (cong (λ cd′ → vstate (fr gT) (VFun.blocks gT) cd′ (sets ∅ (VFun.params gT) (ptr ∷ wv)) m₁ st₁) (entry1 dz b γ j))))
                 (proj₁ (proj₂ OF))
      -- the frames: the call frees nothing, the prologue the cell's block
      fmT : Frm H (LocState.heapMem (Mem.loc m₂)) al (Mem.alloc m₂) (θ i ∷ [])
      fmT = frm-∘ (frm-call (fr gT) (mem s al) ptr (SV-Code (tl j))) (Kept.k-frm KP)
      -- the image's counts: the cell once, its contents and the argument beside it
      inH = InvI.i-h inv
      injH = inj inH
      tlh = top-le es (mpair (mfn i (c1 dz b γ) x) a) os r inH
      one≤ : 1 ≤ cnt (mpair (mfn i (c1 dz b γ) x) a) i
      one≤ = ≤-trans (≤-reflexive (sym (δ-same i))) (≤-trans (m≤m+n (δ i i) (cnt x i)) (m≤m+n _ (cnt a i)))
      OFF = off-top θ es (mpair (mfn i (c1 dz b γ) x) a) os r inH injH (i ∷ []) (one≤ ∷ [])
      offx : Off θ x (θ i ∷ [])
      offx = off-in x i (λ j′ → ≤-trans (≤-reflexive (+-comm (cnt x j′) (δ i j′))) (≤-trans (m≤m+n _ (cnt a j′)) (tlh j′)))
                    (InvH.i-le1 inH) injH
      offa : Off θ a (θ i ∷ [])
      offa = off-in a i (λ j′ → ≤-trans (+-monoʳ-≤ (cnt a j′) (m≤m+n (δ i j′) (cnt x j′)))
                                        (≤-trans (≤-reflexive (+-comm (cnt a j′) (δ i j′ + cnt x j′))) (tlh j′)))
                    (InvH.i-le1 inH) injH
      -- the trampoline's names hold the contents then the argument
      gx : gets e₂ xs ≡ just wx
      gx = gets-sets-fresh e₀ wX (c₁ wA) wx (vv-len vx)
      ga : gets e₂ as ≡ just wv
      ga = trans (gets-sets-below e₀ (c₁ wA) xs wx as (freshV-below wA 1) (freshV-ge wX (c₁ wA)))
                 (gets-sets-fresh (set ∅ 0 ptr) wA 1 wv (vv-len va))
      up = up-fresh wB c₀
      W′ : VRelated (call (kbody1 dz b γ) ⨾ end) (frm k es os r) ([]ᵉ ∥ mpair x a ∷ˢ []ˢ) n σ₂
      W′ = record
        { v-θ    = θ
        ; v-pt   = vp-low (r-tr gT (st (F1 dz b γ j) [])) (Lt1 dz b γ j mo)
        ; v-here = refl , refl , refl
                 , (tt , ((wx ++ wv , gets-++⁺ e₂ xs as gx ga , vpair (vv-frame fmT offx vx) (vv-frame fmT offa va)) , tt))
                 , below1 dz b γ j mo
        ; v-kr   = kr-call ρ L′ hf hb (rsm-at refl)
                     (envN-frame fmT en es (proj₁ OFF) pe) (stkN-frame fmT ns₀ os (proj₁ (proj₂ OFF)) pOs)
                     c₀ refl be bOs
                     (belowA-up {c = c₀} {Ts = Es} en be up , (freshV-below wB c₀ , belowA-up {c = c₀} ns₀ bOs up))
                     (kr-frame fmT (proj₂ (proj₂ OFF)) kr)
        ; v-run  = trans (Kept.k-halted KP) ru }
      θ-of : ∀ {σ₁ σ₃ : VState} (q : σ₁ ≡ σ₃) (V : VRelated (call (kbody1 dz b γ) ⨾ end) (frm k es os r) ([]ᵉ ∥ mpair x a ∷ˢ []ˢ) n σ₁)
           → VRelated.v-θ (subst (VRelated (call (kbody1 dz b γ) ⨾ end) (frm k es os r) ([]ᵉ ∥ mpair x a ∷ˢ []ˢ) n) q V) ≡ VRelated.v-θ V
      θ-of refl V = refl
      -- the frames in force: the trampoline's, the caller's saved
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
      -- the image: the call (a temporary), then the cell freed
      inv₁ = proj₂ (inv-stepH (StepI.i-icall {k = k} {r = r} {es = es} {i = i} {lam = c1 dz b γ} {x = x} {a = a} {os = os} {n = n}) inH)
      inj₁ = inj-keep (StepI.i-icall {k = k} {r = r} {es = es} {i = i} {lam = c1 dz b γ} {x = x} {a = a} {os = os} {n = n})
                      inH (tt ∷ []) injH inv₁
