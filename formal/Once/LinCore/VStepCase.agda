-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepCase — plan 0.159 R2b (D711): ★ VStepSim's step, the
-- CASE at a lowered point (`vp-low`). VLower lowers `case c₁ c₂` to a
-- branch on the operand's tag word into two blocks, each an arm's code at
-- the payload's names (`VLowAt.caseAt`). The machine takes the one branch
-- (an `inl`'s tag `SV-Tag 0` tests true: the first block), the memory
-- untouched; the related point is the arm's, the payload's names past the
-- tag holding its words. (A loop's dispatch, `vp-disp`, branches with
-- arguments: its own case.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
import Data.List.Relation.Unary.All
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VStepCase
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; LTy; _⊕t_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_; vw; see)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; minl; minr; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; brt; module Machine; module Step)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowAt fmt bw
open import Once.LinCore.VLowBlocks fmt bw using (bAt)
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VLoad

-- the words past the first, taken to a length
take-len : ∀ {X : Set} (xs ys : List X) → take (length xs) (xs ++ ys) ≡ xs
take-len []       ys = refl
take-len (x ∷ xs) ys = cong (x ∷_) (take-len xs ys)

module SC {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (VLow; vlow; module VLow; CaseAt; module CaseAt; caseAt; ECaseAt; module ECaseAt; ecaseAt; codeOf)
  open Lowering U ncty using (payload)
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; vinl; vinr; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; sets; Mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS; faultS)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (Below; gets-∷; gets-take; gets-drop)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (ValN; CfgN; BelowA; BelowN)
  open Once.LinCore.VLoad.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step-run)
  open FlatMachine {FS} using (tag-test)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  ----------------------------------------------------------------------
  -- 1. THE MACHINE: a branch on a tag, then the jump
  ----------------------------------------------------------------------

  bAt-blockAt : ∀ (bs : List (VBlock ℕ)) l → bAt bs l ≡ blockAt bs l
  bAt-blockAt []       l       = refl
  bAt-blockAt (b ∷ bs) zero    = refl
  bAt-blockAt (b ∷ bs) (suc l) = bAt-blockAt bs l

  brt-at : ∀ (σ : VState) {t l₀ a₀ l₁ a₁ w z} → VState.code σ ≡ brt t l₀ a₀ l₁ a₁ → VState.env σ t ≡ just w
         → tag-test (just w) ≡ just z → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
         → stepS P σ ≡ (if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁)
  brt-at (vstate frm bl _ e m sk) {t} {l₀} {a₀} {l₁} {a₁} refl et tg h =
    trans (step-run refl h)
      (trans (cong (maybe′ (λ x → maybe′ (λ z′ → if z′ then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) _ (tag-test (just x))) _) et)
             (cong (maybe′ (λ z′ → if z′ then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) _) tg))
    where σ = vstate frm bl (brt t l₀ a₀ l₁ a₁) e m sk

  -- a jump with no arguments: the block's code, nothing else changed
  jump0 : ∀ (σ : VState) l {c} → blockAt (VState.blocks σ) l ≡ just (vblock [] c) → jumpS σ l [] ≡ record σ { code = c }
  jump0 σ l eb = cong (maybe′ (λ b′ → maybe′ (λ ws′ → record σ { code = VBlock.body b′ ; env = sets (VState.env σ) (VBlock.params b′) ws′ }) (faultS σ) (just [])) (faultS σ)) eb

  ----------------------------------------------------------------------
  -- 2. THE WORDS: the tag first, the payload's past it
  ----------------------------------------------------------------------

  tag-of : ∀ (e : Env) ab {w ws} → gets e ab ≡ just (w ∷ ws) → e (hd ab) ≡ just w × gets e (drop 1 ab) ≡ just ws
  tag-of e []       ()
  tag-of e (n ∷ ns) g = let (w′ , ws′ , ew , en , gr) = gets-∷ e n ns g in
    subst (λ q → e n ≡ just (proj₁ q)) (sym (cons-inj ew)) en , subst (λ q → gets e ns ≡ just (proj₂ q)) (sym (cons-inj ew)) gr
    where
      cons-inj : ∀ {X : Set} {a b : X} {as bs : List X} → a ∷ as ≡ b ∷ bs → (a , as) ≡ (b , bs)
      cons-inj refl = refl

  payload-of : ∀ {rd e A} {a : MV A} {wa pad : List W} ab → gets e (drop 1 ab) ≡ just (wa ++ pad) → VV rd a wa
             → ValN rd e (payload A ab) a
  payload-of {A = A} {wa = wa} {pad} ab g va =
    wa , trans (gets-take e′ (wsz A) (drop 1 ab) g) (cong just (subst (λ k → take k (wa ++ pad) ≡ wa) (vv-len va) (take-len wa pad))) , va
    where e′ = _

  below-up : ∀ {c c′} ns → Below c ns → c ≤ c′ → Below c′ ns
  below-up ns b le = Data.List.Relation.Unary.All.map (λ p → Data.Nat.Properties.<-≤-trans p le) b

  belowA-up : ∀ {c c′} {Ts : List LTy} (ns : All (λ _ → Nm) Ts) → BelowA c ns → c ≤ c′ → BelowA c′ ns
  belowA-up []       _        le = tt
  belowA-up (n ∷ ns) (b , bs) le = below-up n b le , belowA-up ns bs le

  below-payload : ∀ {c} A ab → Below c ab → Below c (payload A ab)
  below-payload A ab b =
    Data.List.Relation.Unary.All.Properties.take⁺ (wsz A) (Data.List.Relation.Unary.All.Properties.drop⁺ 1 b)

  ----------------------------------------------------------------------
  -- 3. ★ THE STEP
  ----------------------------------------------------------------------

  -- a lowered point (not a loop's dispatch)
  data LowPt {sh U′} {c : Codeᴵ sh U′} : VPnt c → Set where
    low : ∀ {F} {ρ : Root F} {L : VLow F c} → LowPt (vp-low ρ L)

  θ-subst : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {m n} {σ₁ σ₂ : VState} (e : σ₁ ≡ σ₂) (V : VRelated c r m n σ₁)
          → VRelated.v-θ (subst (VRelated c r m n) e V) ≡ VRelated.v-θ V
  θ-subst refl V = refl

  private
    -- the arm's point, at the state the jump makes
    arm : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {F} (ρ : Root F) (L′ : VLow F c) {m n} (σ : VState) θ
        → VState.blocks σ ≡ St.blks F → VState.frame σ ≡ fr (rootFun ρ)
        → CfgN (rdOf θ σ) (VState.env σ) (VLow.nm L′) m → BelowN (St.fresh (VLow.σ L′)) (VLow.nm L′)
        → KR (rdOf θ σ) (F , ρ) (VLow.k L′) r (VState.stack σ) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
        → VRelated c r m n (record σ { code = codeOf F L′ })
    arm ρ L′ σ θ hb hf hn hbl kr ru = record
      { v-θ = θ ; v-pt = vp-low ρ L′ ; v-here = refl , hb , hf , hn , hbl ; v-kr = kr ; v-run = ru }

  -- ★ an `inl`: the first arm
  step-case₁ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {a : MV A} {os : Stk S} {n σ}
             → (V : VRelated (case c₁ c₂) r (es ∥ minl a ∷ˢ os) n σ) → LowPt (VRelated.v-pt V)
             → Σ (VRelated c₁ r (es ∥ a ∷ˢ os) n (stepsS P 1 σ)) λ W′ → VRelated.v-θ W′ ≡ VRelated.v-θ V × logOf (stepsS P 1 σ) ≡ logOf σ × FrameKeep σ (stepsS P 1 σ)
  step-case₁ {A = A} {σ = σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (v ∥ₙ (ab ∷ o)) (e₁ , e₂) k kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (_ , gab , vinl va _) , po) , (bv , (bab , bo))) ; v-kr = kr ; v-run = ru } low =
    let C = caseAt F L
        tg = tag-of (VState.env σ) ab gab
        eb = trans (cong (λ bs → blockAt bs (CaseAt.l₁ C)) hb) (trans (sym (bAt-blockAt (St.blks F) (CaseAt.l₁ C))) (CaseAt.blk₁ C))
        E = trans (brt-at σ (trans hc (CaseAt.at C)) (proj₁ tg) refl ru) (jump0 σ (CaseAt.l₁ C) eb)
        W′ = arm ρ (CaseAt.L₁ C) σ θ hb hf (pe , payload-of ab (proj₂ tg) va , po) (bv , (below-payload A ab bab , bo)) kr ru
    in subst (VRelated _ _ _ _) (sym E) W′ , θ-subst (sym E) W′ , cong logOf E , keep-by {σ = σ} E (fk refl refl refl refl)

  -- ★ an `inr`: the second arm
  step-case₂ : ∀ {Es A B S U′} {c₁ : Codeᴵ (Es ∣ A ∷ S) U′} {c₂ : Codeᴵ (Es ∣ B ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots Es} {b : MV B} {os : Stk S} {n σ}
             → (V : VRelated (case c₁ c₂) r (es ∥ minr b ∷ˢ os) n σ) → LowPt (VRelated.v-pt V)
             → Σ (VRelated c₂ r (es ∥ b ∷ˢ os) n (stepsS P 1 σ)) λ W′ → VRelated.v-θ W′ ≡ VRelated.v-θ V × logOf (stepsS P 1 σ) ≡ logOf σ × FrameKeep σ (stepsS P 1 σ)
  step-case₂ {B = B} {σ = σ}
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow (v ∥ₙ (ab ∷ o)) (e₁ , e₂) k kg σL fi)
           ; v-here = (hc , hb , hf , (pe , (_ , gab , vinr vb _) , po) , (bv , (bab , bo))) ; v-kr = kr ; v-run = ru } low =
    let C = caseAt F L
        tg = tag-of (VState.env σ) ab gab
        eb = trans (cong (λ bs → blockAt bs (CaseAt.l₂ C)) hb) (trans (sym (bAt-blockAt (St.blks F) (CaseAt.l₂ C))) (CaseAt.blk₂ C))
        E = trans (brt-at σ (trans hc (CaseAt.at C)) (proj₁ tg) refl ru) (jump0 σ (CaseAt.l₂ C) eb)
        up = CaseAt.fr₂ C
        W′ = arm ρ (CaseAt.L₂ C) σ θ hb hf (pe , payload-of ab (proj₂ tg) vb , po)
                 (belowA-up v bv up , (below-up (payload B ab) (below-payload B ab bab) up , belowA-up o bo up)) kr ru
    in subst (VRelated _ _ _ _) (sym E) W′ , θ-subst (sym E) W′ , cong logOf E , keep-by {σ = σ} E (fk refl refl refl refl)

  -- the point at a case: lowered, or a loop's dispatch
  low? : ∀ {sh U′} {c : Codeᴵ sh U′} (p : VPnt c) → LowPt p ⊎ (LowPt p → ⊥)
  low? (vp-low ρ L)     = inj₁ low
  low? (vp-disp ρ L nT) = inj₂ λ ()
  low? vp-halt          = inj₂ λ ()

  ----------------------------------------------------------------------
  -- 4. ★ THE ENVIRONMENT CASE: the branch on the top view's tag; the
  -- payload viewed above the sum's entry
  ----------------------------------------------------------------------

  step-ecase₁ : ∀ {E₁ E₂ Es S U′} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′}
                  {r : Ret U′ T₀} {e es} {os : Stk S} {n σ}
              → see es ≡ minl e → (V : VRelated (ecase c₁ c₂) r (es ∥ os) n σ)
              → Σ (VRelated c₁ r (vw e es ∥ os) n (stepsS P 1 σ)) λ W′ → VRelated.v-θ W′ ≡ VRelated.v-θ V × logOf (stepsS P 1 σ) ≡ logOf σ × FrameKeep σ (stepsS P 1 σ)
  step-ecase₁ {E₁ = E₁} {es = vw _ _} {σ = σ} refl
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((t ∷ en) ∥ₙ on) (e₁ , e₂) k kg σL fi)
           ; v-here = (hc , hb , hf , ((pt@(_ , gt , vinl ve _) , pen) , po) , ((bt , ben) , bo)) ; v-kr = kr ; v-run = ru } =
    let C = ecaseAt F L
        tg = tag-of (VState.env σ) t gt
        eb = trans (cong (λ bs → blockAt bs (ECaseAt.l₁ C)) hb) (trans (sym (bAt-blockAt (St.blks F) (ECaseAt.l₁ C))) (ECaseAt.blk₁ C))
        E = trans (brt-at σ (trans hc (ECaseAt.at C)) (proj₁ tg) refl ru) (jump0 σ (ECaseAt.l₁ C) eb)
        W′ = arm ρ (ECaseAt.L₁ C) σ θ hb hf ((payload-of t (proj₂ tg) ve , (pt , pen)) , po)
                 ((below-payload E₁ t bt , (bt , ben)) , bo) kr ru
    in subst (VRelated _ _ _ _) (sym E) W′ , θ-subst (sym E) W′ , cong logOf E , keep-by {σ = σ} E (fk refl refl refl refl)

  step-ecase₂ : ∀ {E₁ E₂ Es S U′} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U′}
                  {r : Ret U′ T₀} {e es} {os : Stk S} {n σ}
              → see es ≡ minr e → (V : VRelated (ecase c₁ c₂) r (es ∥ os) n σ)
              → Σ (VRelated c₂ r (vw e es ∥ os) n (stepsS P 1 σ)) λ W′ → VRelated.v-θ W′ ≡ VRelated.v-θ V × logOf (stepsS P 1 σ) ≡ logOf σ × FrameKeep σ (stepsS P 1 σ)
  step-ecase₂ {E₂ = E₂} {es = vw _ _} {σ = σ} refl
    record { v-θ = θ ; v-pt = vp-low {F} ρ L@(vlow ((t ∷ en) ∥ₙ on) (e₁ , e₂) k kg σL fi)
           ; v-here = (hc , hb , hf , ((pt@(_ , gt , vinr ve _) , pen) , po) , ((bt , ben) , bo)) ; v-kr = kr ; v-run = ru } =
    let C = ecaseAt F L
        tg = tag-of (VState.env σ) t gt
        eb = trans (cong (λ bs → blockAt bs (ECaseAt.l₂ C)) hb) (trans (sym (bAt-blockAt (St.blks F) (ECaseAt.l₂ C))) (ECaseAt.blk₂ C))
        E = trans (brt-at σ (trans hc (ECaseAt.at C)) (proj₁ tg) refl ru) (jump0 σ (ECaseAt.l₂ C) eb)
        up = ECaseAt.fr₂ C
        W′ = arm ρ (ECaseAt.L₂ C) σ θ hb hf ((payload-of t (proj₂ tg) ve , (pt , pen)) , po)
                 ((below-up (payload E₂ t) (below-payload E₂ t bt) up , (below-up t bt up , belowA-up en ben up)) , belowA-up on bo up) kr ru
    in subst (VRelated _ _ _ _) (sym E) W′ , θ-subst (sym E) W′ , cong logOf E , keep-by {σ = σ} E (fk refl refl refl refl)
