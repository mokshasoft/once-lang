-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.InjRoll — plan 0.159, ana Part B, B1 (G1): ★ AN INJECTION THEN A ROLL AT A NULL-NIL
-- LAYOUT. The lowering builds the node of the side it injected, with no tag written and no branch
-- (`Lower.rollPick`): `inl` then `lIn` the null node (the tag 0 at the node's name, `vtag`), `inr` then `lIn` a cell of
-- the payload's words (`valloc`, `stN`). The image takes both steps (the injection a move, the roll its one
-- allocation); the machine the node's own. The relation after is the branch's (`NodeInNullNil.nil-rel`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _≤_)
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; map; _++_; length)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥)

module Once.LinCore.VCode.Sim.Step.InjRoll
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; _⊕t_; linl; linr; μt; LF∙; lIn; Kone; _⊕f_)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; prim; _⨾_)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI)
open import Once.LinCore.Machine.OpStep fmt ans bw using (ioEvent)
open import Once.LinCore.Image.Simulation fmt ans bw using (done; _⟫_)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; minl; minr; mmu; szμ; alloc; wsz)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvI; module InvI; inv-stepH)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; r-leaf; lf-In; gives; ios)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (Mute; mute-nio; mute-na; inj-keep; inj-less; invH-unique; play-le)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vtag; valloc; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; fin; module Fin; freshN-≤)
open import Once.LinCore.VCode.Compile.While fmt bw using (fin-o; pvn; armV)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw using (module At; module Md)
open import Once.LinCore.Image.Universe fmt bw using (module ProgramW; univ)
import Once.LinCore.Words
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.PrimRunView fmt ans bw using (prun; inl-inv; inr-inv)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Step.NodeInNullNil
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Straight
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Words
import Once.IR.Semantics.Event
import Data.Bool

module IR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; VPnt; vp-low; vp-disp; vp-halt; moved; FrameOK)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module BaseR; module L)
  open L Pv using (Land; land)
  open At U ncty using (vlow)
  open Md U ncty using (Mode; mK; mT₁; mT₂; mArm; lowM; OkM; armTail; outOK; roundPOK; if-true)
  open Lowering U ncty using (lowI; rollAt; rollV; hdA; tlA; seqI)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (set; Mem; module Mem)
  open Once.LinCore.Words fmt ans bw using (module Rel)
  open Rel {FS} U wordOf using (cellPtr)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (freshV-below; gets-sets-below; gets-len)
  open Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
  open VRelW {FS} U wordOf using (vv-len)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (fresh-held)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (tag-step; alloc-step; allocM)
  open Once.LinCore.VCode.Sim.Step.NodeInNullNil.SIN fmt ans bw {FS} ds f ldConst fr wordOf Pv
    using (nil-rel; logOf; cons-rel; module ConsOut; gets-ord; len-ord)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (tr-1; tr-step; res-code; Tr)
  open Once.LinCore.VCode.Trace.Straight.TS fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (tr-smp; all-stN; len-stN)

  -- a walk that rolls an injection into a node: the function's, an arm's (a while's test holds no injection's roll)
  IsR : ∀ {T} → Mode T → Set
  IsR (mK _ _)             = ⊤
  IsR (mT₁ _ _ _ _ _)      = ⊥
  IsR (mT₂ _ _ _)          = ⊥
  IsR (mArm _ _ _ _ _ _ _) = ⊤

  InR : ∀ {sh T} {c : Codeᴵ sh T} → VPnt c → Set
  InR (vp-low ρ L)       = IsR (At.VLow.m L)
  InR (vp-disp ρ L pl nT) = ⊥
  InR vp-halt            = ⊥

  -- its code: the node the injection picks (`Lower.rollAt`), then the rest in the same walk; and the rest's place
  module _ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {Es S U′ A B C} {t : LTm Δ′ (A ⊕t B) C} {c : Codeᴵ (Es ∣ C ∷ S) U′} where
    roll-eqL : ∀ (m : Mode U′) → IsR m → ∀ nm ei et ec σ
             → lowM nm (prim ds′ (linl {A = A} {B = B}) ⨾ prim ds″ t ⨾ c) (ei , (et , ec)) m σ
               ≡ rollAt t (rollV t) Data.Bool.false (hdA (Nms.opdN nm)) (λ r σ′ → lowM (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec m σ′)
                   (lowI nm (prim ds′ (linl {A = A} {B = B})) ei (λ nm′ σ″ → lowM nm′ (prim ds″ t ⨾ c) (et , ec) m σ″)) σ
    roll-eqL (mK _ _)             _ nm ei et ec σ = refl
    roll-eqL (mArm _ _ _ _ _ _ _) _ nm ei et ec σ = refl
    roll-eqL (mT₁ _ _ _ _ _) ()
    roll-eqL (mT₂ _ _ _) ()

    roll-eqR : ∀ (m : Mode U′) → IsR m → ∀ nm ei et ec σ
             → lowM nm (prim ds′ (linr {A = A} {B = B}) ⨾ prim ds″ t ⨾ c) (ei , (et , ec)) m σ
               ≡ rollAt t (rollV t) Data.Bool.true (hdA (Nms.opdN nm)) (λ r σ′ → lowM (Nms.envN nm ∥ₙ (r ∷ tlA (Nms.opdN nm))) c ec m σ′)
                   (lowI nm (prim ds′ (linr {A = A} {B = B})) ei (λ nm′ σ″ → lowM nm′ (prim ds″ t ⨾ c) (et , ec) m σ″)) σ
    roll-eqR (mK _ _)             _ nm ei et ec σ = refl
    roll-eqR (mArm _ _ _ _ _ _ _) _ nm ei et ec σ = refl
    roll-eqR (mT₁ _ _ _ _ _) ()
    roll-eqR (mT₂ _ _ _) ()

  module _ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} where
    private
      B = LF∙ G (μt (Kone ⊕f G))
      rl = prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c

    roll-okL : ∀ (m : Mode U′) → IsR m → OkM m (prim ds′ (linl {A = One} {B = B}) ⨾ rl) → OkM m c
    roll-okL (mK _ _)             _ o = refl , tt
    roll-okL (mArm _ _ _ _ _ _ _) _ (o , _) =
      armTail (prim ds″ (lIn {F = Kone ⊕f G})) c fin-o refl (trans (sym (outOK {ds = ds′} rl pvn (armV rl) refl)) o) , tt
    roll-okL (mT₁ _ _ _ _ _) ()
    roll-okL (mT₂ _ _ _) ()

    roll-okR : ∀ (m : Mode U′) → IsR m → OkM m (prim ds′ (linr {A = One} {B = B}) ⨾ rl) → OkM m c
    roll-okR (mK _ _)             _ o = refl , tt
    roll-okR (mArm _ _ _ _ _ _ _) _ (o , _) =
      armTail (prim ds″ (lIn {F = Kone ⊕f G})) c fin-o refl (trans (sym (roundPOK {ds = ds′} rl pvn (armV rl) refl)) o) , tt
    roll-okR (mT₁ _ _ _ _ _) ()
    roll-okR (mT₂ _ _ _) ()

  private
    log-mute : ∀ (lg : List Once.IR.Semantics.Event.SigOpEvent) {t} → All Mute t → lg ≡ lg ++ map ioEvent (ios t)
    log-mute lg mt = sym (trans (cong (λ z → lg ++ map ioEvent z) (mute-nio mt)) (++-identityʳ lg))

    rollN-core : ∀ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {os : Stk S} {w : MV (One ⊕t LF∙ G (μt (Kone ⊕f G)))} {n n′ t σ k₀}
               → (R : Run ds′ (linl {A = One} {B = LF∙ G (μt (Kone ⊕f G))}) mone mone n (gives w n′) t)
               → (w ≡ minl mone) × (n′ ≡ n) × All Mute t
               → ∀ {h} → InvI (es ∥ mone ∷ˢ os) r n h
               → (b : BaseR (prim ds′ (linl {A = One} {B = LF∙ G (μt (Kone ⊕f G))}) ⨾ prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c) r (es ∥ mone ∷ˢ os) n σ k₀)
               → InR (VRelated.v-pt (BaseR.rel b))
               → Land (StepI.i-prim {k = prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c} {r = r} {es = es} {os = os} R) σ k₀
    rollN-core {ds′ = ds′} {ds″ = ds″} {G} {c = c} {r} {es} {os} {n = n} {t = t} {σ} {k₀} R (refl , refl , mt) {h} inv
      (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (na ∷ ns₀)) (ei , (et , ec)) m₀ ok σL fi)
                   ; v-here = (hc , hb , hf , (pe , (_ , po)) , (be , (_ , bo))) ; v-kr = kr ; v-run = ru }
            (_ , (_ , hfc)) inj hfr fok) ir =
      case moved EQ (proj₁ NR) of λ where
        (W′ , θW′) →
          land 1 k₀ (st₂ ⟫ done) refl
               (base W′ hfc
                  (λ {h′} inv′ → subst (λ θ₀ → Inj θ₀ h′) (sym θW′)
                     (inj-less (proj₂ NR) (λ i → Data.Nat.Properties.≤-reflexive (invH-unique inv′ inv₂ i))))
                  hfr (subst FrameOK (sym EQ) fok))
               refl (trans (cong logOf EQ) (log-mute _ mt)) (Data.Nat.Properties.m≤n+m k₀ _) (tr-1 (λ _ → res-code σ hc′ tt))
      where
        cL = St.fresh σL
        σ′ = proj₂ (freshN 1 σL)
        js = proj₁ (freshN 1 σL)
        cz = cL
        e  = VState.env σ
        m  = VState.vmem σ
        j  = (szμ (Kone ⊕f G) , n)
        st₁ = StepI.i-prim {k = prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c} {r = r} {es = es} {os = os} R
        R′ : Run ds″ (lIn {F = Kone ⊕f G}) mone (minl mone) n (gives (mmu j (minl mone)) (Data.Nat.suc n)) (alloc j ∷ [])
        R′ = r-leaf lf-In
        st₂ = StepI.i-prim {k = c} {r = r} {es = es} {os = os} R′
        inv₁ = proj₂ (inv-stepH st₁ (InvI.i-h inv))
        inv₂ = proj₂ (inv-stepH st₂ inv₁)
        inj₁ = inj-keep st₁ (InvI.i-h inv) (mute-na mt) (inj (InvI.i-h inv)) inv₁
        -- the injection rolled, in the point's walk
        eqN = roll-eqL {ds′ = ds′} m₀ ir (en ∥ₙ (na ∷ ns₀)) ei et ec σL
        hc′ = trans hc (cong proj₁ eqN)
        fiJ : Fin σ′ (proj₂ (lowM (en ∥ₙ (js ∷ ns₀)) c ec m₀ σ′)) F
        fiJ = fin (Fin.fin-at (subst (λ q → Fin σL (proj₂ q) F) eqN fi))
        NR = nil-rel {G} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ en ns₀ ec m₀ (roll-okL {ds′ = ds′} m₀ ir ok) cL σ′ fiJ e (λ p → p) (λ p → p)
               (freshN-≤ 1 σL) (freshV-below 1 cL) hb hf pe po be bo kr ru inv₁ inj₁
        k′ = proj₁ (lowM (en ∥ₙ (js ∷ ns₀)) c ec m₀ σ′)
        EQ = trans (cong (stepS Pv) (cong (λ cd → record σ { code = cd }) hc′))
                   (tag-step (VState.frame σ) (VState.blocks σ) k′ (VState.stack σ) cz nullTag e m ru)

  -- ★ `inl` then a roll at a null-nil layout: the null node
  land-rollN : ∀ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {os : Stk S} {w : MV (One ⊕t LF∙ G (μt (Kone ⊕f G)))} {n n′ t σ h k₀}
             → (R : Run ds′ (linl {A = One} {B = LF∙ G (μt (Kone ⊕f G))}) mone mone n (gives w n′) t)
             → InvI (es ∥ mone ∷ˢ os) r n h
             → (b : BaseR (prim ds′ (linl {A = One} {B = LF∙ G (μt (Kone ⊕f G))}) ⨾ prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c) r (es ∥ mone ∷ˢ os) n σ k₀)
             → InR (VRelated.v-pt (BaseR.rel b))
             → Land (StepI.i-prim {k = prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c} {r = r} {es = es} {os = os} R) σ k₀
  land-rollN R inv b k = rollN-core R (inl-inv (prun R)) inv b k

  private
    eqb-refl : ∀ n → (n Data.Nat.≡ᵇ n) ≡ Data.Bool.true
    eqb-refl Data.Nat.zero    = refl
    eqb-refl (Data.Nat.suc n) = eqb-refl n

    rollC-core : ∀ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
                   {es : Slots Es} {os : Stk S} {pl : MV (LF∙ G (μt (Kone ⊕f G)))} {w : MV (One ⊕t LF∙ G (μt (Kone ⊕f G)))} {n n′ t σ k₀}
               → (R : Run ds′ (linr {A = One} {B = LF∙ G (μt (Kone ⊕f G))}) mone pl n (gives w n′) t)
               → (w ≡ minr pl) × (n′ ≡ n) × All Mute t
               → ∀ {h} → InvI (es ∥ pl ∷ˢ os) r n h
               → (b : BaseR (prim ds′ (linr {A = One} {B = LF∙ G (μt (Kone ⊕f G))}) ⨾ prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c) r (es ∥ pl ∷ˢ os) n σ k₀)
               → InR (VRelated.v-pt (BaseR.rel b))
               → Land (StepI.i-prim {k = prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c} {r = r} {es = es} {os = os} R) σ k₀
    rollC-core {ds′ = ds′} {ds″ = ds″} {G} {c = c} {r} {es} {os} {pl} {n = n} {t = t} {σ} {k₀} R (refl , refl , mt) {h} inv
      (base record { v-θ = θ ; v-pt = vp-low {F} ρ (vlow (en ∥ₙ (np ∷ ns₀)) (ei , (et , ec)) m₀ ok σL fi)
                   ; v-here = (hc , hb , hf , (pe , (px , po)) , (be , (bn , bo))) ; v-kr = kr ; v-run = ru }
            (_ , (_ , hfc)) inj hfr fok) ir =
      case moved EQ (proj₁ (ConsOut.rel CO)) of λ where
        (W′ , θW′) →
          land (Data.Nat.suc (length nc)) k₀ (st₂ ⟫ done) refl
               (base W′ hfc
                  (λ {h′} inv′ → subst (λ θ₀ → Inj θ₀ h′) (sym θW′)
                     (inj-less (proj₂ (ConsOut.rel CO)) (λ i → Data.Nat.Properties.≤-reflexive (invH-unique inv′ inv₂ i))))
                  hfr (subst FrameOK (sym EQ) (ConsOut.fo CO)))
               refl (trans (cong logOf EQ) (trans (ConsOut.lg CO) (log-mute _ mt))) (Data.Nat.Properties.m≤n+m k₀ _)
               (tr-step (λ _ → res-code σ hc′ tt)
                  (subst (Tr (length nc)) (sym E₁) (tr-smp (stN cz 0 nc) k′ σ₂ refl (all-stN cz 0 nc) (len-stN cz 0 nc))))
      where
        B  = LF∙ G (μt (Kone ⊕f G))
        cL = St.fresh σL
        σ′ = proj₂ (freshN 1 σL)
        js = proj₁ (freshN 1 σL)
        cz = cL
        e  = VState.env σ
        m  = VState.vmem σ
        K  = cellW lay-null (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))))
        j  = (szμ (Kone ⊕f G) , n)
        ws = proj₁ px
        gnp = proj₁ (proj₂ px)
        vvp = proj₂ (proj₂ px)
        nc = cellOrd np
        lnp : length np ≡ wsz B
        lnp = trans (sym (gets-len e np gnp)) (vv-len vvp)
        bt : (length np Data.Nat.≡ᵇ (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) Data.Nat.∸ 1)) ≡ Data.Bool.true
        bt = subst (λ z → (z Data.Nat.≡ᵇ wsz B) ≡ Data.Bool.true) (sym lnp) (eqb-refl (wsz B))
        kr′ = λ (r′ : Nm) (σ″ : St) → lowM (en ∥ₙ (r′ ∷ ns₀)) c ec m₀ σ″
        is = valloc cz K ∷ stN cz 0 nc
        eqI = trans (roll-eqR {ds′ = ds′} m₀ ir (en ∥ₙ (np ∷ ns₀)) ei et ec σL) (if-true (length np Data.Nat.≡ᵇ (wsz (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) Data.Nat.∸ 1))
                {x = pre is (kr′ js σ′)} {y = Lowering.lowI U ncty (en ∥ₙ (np ∷ ns₀)) (prim ds′ (linr {A = One} {B = B})) ei
                                              (λ nm′ σ″ → lowM nm′ (prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c) (et , ec) m₀ σ″) σL} bt)
        k′ = proj₁ (kr′ js σ′)
        hc′ : VState.code σ ≡ valloc cz K ⨾ seqI (stN cz 0 nc) k′
        hc′ = trans hc (trans (cong proj₁ eqI) (At.pre-fst U ncty F is (kr′ js σ′)))
        fi₁ : Fin σL (proj₂ (kr′ js σ′)) F
        fi₁ = At.fin-pre U ncty F is (kr′ js σ′) (subst (λ q → Fin σL (proj₂ q) F) eqI fi)
        fiJ : Fin σ′ (proj₂ (kr′ js σ′)) F
        fiJ = fin (Fin.fin-at fi₁)
        st₁ = StepI.i-prim {k = prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c} {r = r} {es = es} {os = os} R
        R′ : Run ds″ (lIn {F = Kone ⊕f G}) mone (minr pl) n (gives (mmu j (minr pl)) (Data.Nat.suc n)) (alloc j ∷ [])
        R′ = r-leaf lf-In
        st₂ = StepI.i-prim {k = c} {r = r} {es = es} {os = os} R′
        inv₁ = proj₂ (inv-stepH st₁ (InvI.i-h inv))
        inv₂ = proj₂ (inv-stepH st₂ inv₁)
        inj₁ = inj-keep st₁ (InvI.i-h inv) (mute-na mt) (inj (InvI.i-h inv)) inv₁
        FH = fresh-held {nm = en ∥ₙ (np ∷ ns₀)} (pe , (px , po)) kr (InvI.i-h inv)
        FH₁ = λ i p → FH i (Data.Nat.Properties.≤-trans p (play-le t h (mute-na mt) i))
        gc = gets-ord (set e cz
                         (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m)))) np
               (trans (gets-sets-below e cL (cz ∷ []) (_ ∷ []) np bn (Data.Nat.Properties.≤-refl ∷ [])) gnp)
        lnc : length nc ≡ wsz B
        lnc = trans (sym (gets-len _ nc gc)) (trans (len-ord ws) (vv-len vvp))
        CO = cons-rel {G} {c = c} {r} {es} {os} {n} {σ} {θ} {F} ρ en ns₀ ec m₀ (roll-okR {ds′ = ds′} m₀ ir ok) cL σ′ fiJ {pl} {ws} cz nc k′ e
               Data.Nat.Properties.≤-refl gc lnc (λ p → p) (λ p → p)
               (freshN-≤ 1 σL) (freshV-below 1 cL) hb hf pe po be bo kr ru inv₁ inj₁ fok FH₁ vvp
        σ₂ = vstate (VState.frame σ) (VState.blocks σ) (seqI (stN cz 0 nc) k′)
                    (set e cz
                       (cellPtr (0 , AllocState.next-heap-ref (Mem.alloc m))))
                    (allocM m K) (VState.stack σ)
        E₁ : stepS Pv σ ≡ σ₂
        E₁ = trans (cong (stepS Pv) (cong (λ cd → record σ { code = cd }) hc′))
                   (alloc-step (VState.frame σ) (VState.blocks σ) (seqI (stN cz 0 nc) k′) (VState.stack σ) cz K e m ru)
        EQ = trans (cong (stepsS Pv (length nc)) E₁) (ConsOut.run CO)

  -- ★ `inr` then a roll at a null-nil layout: a cell of the payload's words
  land-rollC : ∀ {Δ Δ′} {ds′ : Defs Δ} {ds″ : Defs Δ′} {G Es S U′} {c : Codeᴵ (Es ∣ μt (Kone ⊕f G) ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {os : Stk S} {pl : MV (LF∙ G (μt (Kone ⊕f G)))} {w : MV (One ⊕t LF∙ G (μt (Kone ⊕f G)))} {n n′ t σ h k₀}
             → (R : Run ds′ (linr {A = One} {B = LF∙ G (μt (Kone ⊕f G))}) mone pl n (gives w n′) t)
             → InvI (es ∥ pl ∷ˢ os) r n h
             → (b : BaseR (prim ds′ (linr {A = One} {B = LF∙ G (μt (Kone ⊕f G))}) ⨾ prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c) r (es ∥ pl ∷ˢ os) n σ k₀)
             → InR (VRelated.v-pt (BaseR.rel b))
             → Land (StepI.i-prim {k = prim ds″ (lIn {F = Kone ⊕f G}) ⨾ c} {r = r} {es = es} {os = os} R) σ k₀
  land-rollC R inv b k = rollC-core R (inr-inv (prun R)) inv b k
