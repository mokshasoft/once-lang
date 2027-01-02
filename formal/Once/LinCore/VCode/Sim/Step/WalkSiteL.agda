-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.WalkSiteL — plan 0.159 arm 4 (rev): ★ AN ACCUMULATOR WALK'S CALL AT A LIST ANSWER.
-- `Sim.Step.WalkSite`'s form, the answer a list's one word (`Sim.Step.SitePoint.SiteW.sw-mu`), its cells at a placement
-- of the walk's own (`ListEnd`): the owned walk relinks the walked cells (`Lower.AccWalkCode.listReuse`), the lent one
-- allocates fresh ones (`listLent` at a `build` step); the walked value a list or a tree (`WalkFnRunG`, `walk-callG`:
-- the owned tree walk frees its nodes). The walk's run (`WalkFnRunL`, `WalkFnRunBL`) ends with:
--   * the answer's words at θ′, which moves only the answer's ids (each of them held once: the image's end, whose holds
--     the site is given), is one-to-one on them, and puts each at a block of the old top's or past the old counter;
--   * the allocator grown, the heap written at blocks of the old top's or past the old counter only (`Frm`).
-- The site's next point is then related at θ′ (`AtSite.afterL`), one-to-one at the end's holds (`Sim.InjAfter`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.Nat.Tactic.RingSolver using (solve-∀)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; is-just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Bool.Base using (true; false)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Machine.SavedFrames using (savedOf)

module Once.LinCore.VCode.Sim.Step.WalkSiteL (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF; LF∙; μt; Fn; many; owns; borrows; lentOn; shapeF; _⊗t_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mone; Id; serial)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; Heap)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Within)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (OwnR; InvH; module InvH; envR≤)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.Lower fmt bw using (nameA; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.InjAfter fmt ans bw using (inj-after)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (WalkOut; module WalkOut; site)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (ids)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.SitePoint
import Once.LinCore.VCode.Sim.Step.WalkSite
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Base.AccSite
import Once.LinCore.VCode.Lowering.PointLowering
import Once.LinCore.VCode.Trace.Residue

module WSL {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (accFn₀)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
    using (VRelated; module VRelated; T₀; FrameKeep; fkG; FrameOK; Ctr; vp-low; vp-disp; vp-halt; InK)
  open Once.LinCore.VCode.Lowering.PointLowering.At fmt bw U ncty using (module VLow)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Cells)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (cells-of; ids-cnt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺)
  open Once.LinCore.VCode.Sim.Step.SitePoint.SS fmt ans bw {FS} ds f ldConst fr wordOf using (AtSite; module AtSite; at-site; sw-mu)
  open Once.LinCore.VCode.Sim.Step.WalkSite.WS fmt ans bw {FS} ds f ldConst fr wordOf Pv using (wL)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (top-le; all-held; module Wi)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; module Frm; Off)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS; AllE; AllS; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR; AllR; allR-map)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; module Grow; Agree)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)
  open Once.LinCore.VCode.Sim.Base.AccSite.SA fmt ans bw {FS} ds f ldConst fr wordOf Pv using (WalkCall)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  nxt : Mem → ℕ
  nxt m = AllocState.next-heap-ref (Mem.alloc m)

  -- a block of the old top's (where θ put an id it holds), or one at or past the allocator's old counter
  OldOrNew : (Id → ℕ) → ∀ {X} → MV X → ℕ → ℕ → Set
  OldOrNew θ top nx b = (Σ Id λ k → 1 ≤ cnt top k × b ≡ θ k) ⊎ nx ≤ b

  -- ★ the walk's end: the answer's word at a placement of its own, the heap written at the old top's blocks or fresh ones
  record ListEnd {X R} (m₀ m′ : Mem) (θ : Id → ℕ) (top : MV X) (n : ℕ) (w : MV R) (wR : W) : Set where
    field
      θ′    : Id → ℕ
      al₁   : AllocState {FS}
      L     : List ℕ
      vv    : VV (θ′ , LocState.heapMem (Mem.loc m′) , Mem.alloc m′) w (wR ∷ [])
      keepθ : ∀ i → cnt w i ≡ 0 → θ′ i ≡ θ i
      injW  : ∀ i j → 1 ≤ cnt w i → 1 ≤ cnt w j → 1 ≤ θ′ i → θ′ i ≡ θ′ j → i ≡ j
      plc   : ∀ i → 1 ≤ cnt w i → 1 ≤ θ′ i → OldOrNew θ top (nxt m₀) (θ′ i)
      gr    : Grow (Mem.alloc m₀) al₁
      fm    : Frm (LocState.heapMem (Mem.loc m₀)) (LocState.heapMem (Mem.loc m′)) al₁ (Mem.alloc m′) L
      wrt   : All (OldOrNew θ top (nxt m₀)) L
      hlt   : LocState.halted (Mem.loc m′) ≡ false
      log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
      slots : AllocState.frame-slots (Mem.alloc m′) ≡ AllocState.frame-slots (Mem.alloc m₀)
      saved : savedOf (Mem.alloc m′) ≡ savedOf (Mem.alloc m₀)
      kfree′ : ∀ x → nxt m′ ≤ x → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc m₀) x

  -- a value's ids one-to-one where θ puts them
  InjV : (Id → ℕ) → ∀ {X} → MV X → Set
  InjV θ a = ∀ i j → 1 ≤ cnt a i → 1 ≤ cnt a j → 1 ≤ θ i → θ i ≡ θ j → i ≡ j

  -- ★ THE OWNED WALK'S RUN at the name `g` (over a list or a tree, `G`: its cells `idsG v`, each `wG` words): called
  -- with the view's words, the walked value's word and the accumulator's (its cells off the walked ones, one-to-one), it
  -- returns the answer's word, the walked cells relinked or freed
  WalkFnRunG : ∀ {Γ′} (ds′ : Defs Γ′) {G : LF} {b₂ E g} (wG : ℕ) (idsG : MV (μt G) → List Id) (pa : SrcPath)
                 (alg : Tm Γ′ E (LF∙ G (Fn many g (μt (LIST b₂)) (μt (LIST b₂)))) (Fn many g (μt (LIST b₂)) (μt (LIST b₂))))
             → (∀ e v a n → WalkOut ds′ pa owns alg e v a n) → CanonicalName → Set
  WalkFnRunG ds′ {G} {b₂} {E} wG idsG pa alg orun g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsE xw wa (θ : Id → ℕ) (e : MV E) (v : MV (μt G)) (a : MV (μt (LIST b₂))) n
    → gets e₀ as ≡ just (wsE ++ xw ∷ wa ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) e wsE
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) a (wa ∷ [])
    → Cells wG (Mem.alloc m₀) (map (place θ) (idsG v)) → Cells (wL b₂) (Mem.alloc m₀) (map (place θ) (ids a))
    → Off θ a (map θ (idsG v)) → InjV θ a → Ctr (Mem.alloc m₀)
    → (∀ i → cnt (WalkOut.w (orun e v a n)) i ≤ 1)
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
         × ListEnd m₀ m′ θ (mpair v a) n (WalkOut.w (orun e v a n)) wR
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  -- the owned list walk's: a list's cells
  WalkFnRunL : ∀ {Γ′} (ds′ : Defs Γ′) {b₁ b₂ E g} (pa : SrcPath)
                 (alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (μt (LIST b₂)) (μt (LIST b₂)))) (Fn many g (μt (LIST b₂)) (μt (LIST b₂))))
             → (∀ e v a n → WalkOut ds′ pa owns alg e v a n) → CanonicalName → Set
  WalkFnRunL ds′ {b₁} pa alg orun g = WalkFnRunG ds′ (wL b₁) ids pa alg orun g

  -- ★ THE LENT WALK'S RUN (over a list or a tree, `G`, its answer a list): called with the walked value's and the view's words and the accumulator's, the allocator's
  -- counter past block 0 and every block from it free, it returns the answer's word, its new cells fresh
  WalkFnRunBL : ∀ {Γ′} (ds′ : Defs Γ′) {G : LF} {b₂ E g} (pa : SrcPath) (p : lentOn ≡ true)
                  (alg : Tm Γ′ (LF∙ G (μt G) ⊗t E) (LF∙ (shapeF G) (Fn many g (μt (LIST b₂)) (μt (LIST b₂))))
                           (Fn many g (μt (LIST b₂)) (μt (LIST b₂))))
              → (∀ e v a n → WalkOut ds′ pa (borrows p) alg e v a n) → CanonicalName → Set
  WalkFnRunBL ds′ {G} {b₂} {E} pa p alg orun g =
    ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsv wa (θ : Id → ℕ) (ev : MV (μt G ⊗t E)) (a : MV (μt (LIST b₂))) n
    → gets e₀ as ≡ just (wsv ++ wa ∷ [])
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) ev wsv
    → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) a (wa ∷ [])
    → Cells (wL b₂) (Mem.alloc m₀) (map (place θ) (ids a))
    → InjV θ a → Ctr (Mem.alloc m₀)
    → (∀ i → cnt (WalkOut.w (orun ev mone a n)) i ≤ 1)
    → LocState.halted (Mem.loc m₀) ≡ false
    → Σ ℕ λ N → Σ Mem λ m′ → Σ W λ wR → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
         ≡ vstate frm₀ bl₀ cK (set e₀ c wR) m′ st₀
         × ListEnd m₀ m′ θ (mpair mone a) n (WalkOut.w (orun ev mone a n)) wR
         × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)

  private
    rearr : ∀ o c d R → (o + (c + d)) + R ≡ c + ((o + d) + R)
    rearr = solve-∀

    sep′ : ∀ {c x} → c + x ≤ 1 → 1 ≤ x → c ≡ 0
    sep′ {zero}  _ _ = refl
    sep′ {suc c} (s≤s le) p = ⊥-elim (lt0 (Data.Nat.Properties.≤-trans p (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m _ c) le)))
      where
        lt0 : 1 ≤ 0 → ⊥
        lt0 ()

    one-word : ∀ {ws : List W} → Data.List.length ws ≡ 1 → Σ W λ xw → ws ≡ xw ∷ []
    one-word {xw ∷ []} e = xw , refl

    vv-split : ∀ {R A B} {x : MV A} {y : MV B} {ws} → VV R (mpair x y) ws
             → Σ (List W) λ wx → Σ (List W) λ wy → (ws ≡ wx ++ wy) × VV R x wx × VV R y wy
    vv-split (Once.LinCore.VCode.Sim.Words.VRelW.vpair p q) = _ , _ , refl , p , q

  -- ★ the held ids are below every allocated block's counter (`Sim.FreshBlock.fresh-held`, at any related point)
  fresh-rel : ∀ {sh U′} {c : Codeᴵ sh U′} {r : Ret U′ T₀} {es os n h σ} (V : VRelated c r (es ∥ os) n σ)
            → InvH (es ∥ os) r n h → Fresh (VRelated.v-θ V) (nxt (VState.vmem σ)) h
  fresh-rel record { v-pt = vp-low ρ L ; v-here = (_ , _ , _ , cfg , _) ; v-kr = kr } inv = fresh-held {nm = VLow.nm L} cfg kr inv
  fresh-rel record { v-pt = vp-disp ρ L _ nT ; v-here = (_ , _ , _ , cfg , _) ; v-kr = kr } inv = fresh-held {nm = nT} cfg kr inv
  fresh-rel record { v-pt = vp-halt ; v-here = () }

  -- ★★ THE CALL'S END, owned or lent: from the walk's end to the site's next point, related at θ′
  list-call : ∀ {E Es S U′ X g B R} {κ : Key (bsig (just E) X (Fn many g B R))} {c₀ : Codeᴵ (E ∷ Es ∣ (X ⊗t B) ∷ S) U′}
                {k : Codeᴵ (E ∷ Es ∣ R ∷ S) U′} {r : Ret U′ T₀} {es : Slots (E ∷ Es)} {v : MV X} {a : MV B} {os : Stk S}
                {n σ hh} (V : VRelated c₀ r (es ∥ mpair v a ∷ˢ os) n σ) (AS : AtSite κ k r es v a os σ (VRelated.v-θ V))
            → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh
            → ∀ (w : MV R) n″ {h₀} → InvH (es ∥ (w ∷ˢ os)) r n″ h₀ → ∀ N m′ wR
            → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) (vcall (nameA (idx (AtSite.κ∈ AS))) (AtSite.aE AS ++ AtSite.aV AS) (AtSite.c AS ∷ []) ⨾ AtSite.cK AS) (VState.env σ) (VState.vmem σ) (VState.stack σ))
                ≡ vstate (VState.frame σ) (VState.blocks σ) (AtSite.cK AS) (set (VState.env σ) (AtSite.c AS) wR) m′ (VState.stack σ)
            → ListEnd (VState.vmem σ) m′ (VRelated.v-θ V) (mpair v a) n w wR
            → Tr N (vstate (VState.frame σ) (VState.blocks σ) (vcall (nameA (idx (AtSite.κ∈ AS))) (AtSite.aE AS ++ AtSite.aV AS) (AtSite.c AS ∷ []) ⨾ AtSite.cK AS) (VState.env σ) (VState.vmem σ) (VState.stack σ))
            → Σ ℕ λ N′ → Σ VState λ σ′ → stepsS Pv N′ σ ≡ σ′
                × Σ (VRelated k r (es ∥ w ∷ˢ os) n″ σ′) (λ W′ → Inj (VRelated.v-θ W′) h₀)
                × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                × FrameKeep σ σ′
                × Tr N′ σ
  list-call {k = k} {r = r} {es = es} {v = v} {a = a} {os = os} {n = n} {σ = σ} {hh = hh} V AS inv inj w n″ {h₀} inv″ N m′ wR RUN LE T =
      N , σ′
    , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code) RUN
    , (REL , subst (λ θx → Inj θx h₀) (sym REL-θ) (inj-after es (mpair v a) w os r inv inj FH inv″ keepθ injW plc))
    , log
    , fkG slots saved refl refl
          (Data.Nat.Properties.≤-trans (Grow.g-next gr) (Data.Nat.Properties.≤-reflexive (sym (Frm.a-next fm)))) kfree′
    , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
    where
      θ = VRelated.v-θ V
      open AtSite AS renaming (c to cc)
      open ListEnd LE
      top = mpair v a
      nx = nxt (VState.vmem σ)
      FH : Fresh θ nx hh
      FH = fresh-rel V inv
      -- the rest's holds: every value but the top within them
      Oth : Heap
      Oth i = (own es i + held os i) + OwnR r i
      hx : ∀ i → hh i ≡ cnt top i + Oth i
      hx i = trans (InvH.i-exact inv i) (rearr (own es i) (cnt top i) (held os i) (OwnR r i))
      othH : ∀ i → 1 ≤ Oth i → 1 ≤ hh i
      othH i p = subst (1 ≤_) (sym (hx i)) (Data.Nat.Properties.≤-trans p (Data.Nat.Properties.m≤n+m (Oth i) (cnt top i)))
      topH : ∀ i → 1 ≤ cnt top i → 1 ≤ hh i
      topH i p = subst (1 ≤_) (sym (hx i)) (Data.Nat.Properties.≤-trans p (Data.Nat.Properties.m≤m+n (cnt top i) (Oth i)))
      -- a rest's id is none of the answer's (each held once at the end), so kept
      hw : ∀ i → h₀ i ≡ cnt w i + Oth i
      hw i = trans (InvH.i-exact inv″ i) (rearr (own es i) (cnt w i) (held os i) (OwnR r i))
      ag : ∀ i → 1 ≤ Oth i → θ′ i ≡ θ i
      ag i p = keepθ i (sep′ (subst (_≤ 1) (hw i) (InvH.i-le1 inv″ i)) p)
      AGw : ∀ {A} (u : MV A) → Within (cnt u) Oth → Agree θ θ′ u
      AGw u wi i p = ag i (wi i p)
      twice : ∀ i → 1 ≤ cnt top i → 1 ≤ Oth i → ⊥
      twice i p q = Data.Nat.Properties.<-irrefl refl
                      (Data.Nat.Properties.≤-trans (subst (2 ≤_) (sym (hx i)) (Data.Nat.Properties.+-mono-≤ p q)) (InvH.i-le1 inv i))
      -- ★ a value the rest holds is off the blocks written
      offW : ∀ {A} (u : MV A) → Within (cnt u) Oth → Off θ′ u L
      offW u wi i p pos = Data.List.Relation.Unary.All.map no wrt
        where
          oi = wi i p
          θi : θ′ i ≡ θ i
          θi = ag i oi
          no : ∀ {b} → OldOrNew θ top nx b → θ′ i ≡ b → ⊥
          no (inj₁ (k′ , tk , bk)) e =
            twice k′ tk (subst (λ z → 1 ≤ Oth z) (inj i k′ (othH i oi) (topH k′ tk) (subst (1 ≤_) θi pos) (trans (sym θi) (trans e bk))) oi)
          no (inj₂ le) e =
            Data.Nat.Properties.<-irrefl refl
              (Data.Nat.Properties.<-≤-trans (FH i (othH i oi) (subst (1 ≤_) θi pos)) (subst (nx ≤_) (sym (trans (sym θi) e)) le))
      WE = Wi.withinE Oth es (InvH.i-sees inv)
             (λ i → Data.Nat.Properties.+-mono-≤ (Data.Nat.Properties.m≤m+n (own es i) (held os i)) (envR≤ r i))
      WS = Wi.withinS Oth os (λ i → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (held os i) (own es i))
                                      (Data.Nat.Properties.m≤m+n (own es i + held os i) (OwnR r i)))
      WR = Wi.withinR Oth r (InvH.i-seesR inv) (λ i → Data.Nat.Properties.m≤n+m (OwnR r i) (own es i + held os i))
      OE : OffE θ′ L es
      OE = allE-map offW es WE
      OS : OffS θ′ L os
      OS = allS-map offW os WS
      OR : OffR θ′ L r
      OR = allR-map offW r WR
      σ′ : VState
      σ′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc wR) m′ (VState.stack σ)
      REL : VRelated k r (es ∥ w ∷ˢ os) n″ σ′
      REL = afterL θ′ gr (allE-map AGw es WE) (allS-map AGw os WS) (allR-map AGw r WR) w wR m′ n″ vv fm OE OS OR hlt
      REL-θ : VRelated.v-θ REL ≡ θ′
      REL-θ = afterL-θ θ′ gr (allE-map AGw es WE) (allS-map AGw os WS) (allR-map AGw r WR) w wR m′ n″ vv fm OE OS OR hlt

  private
    -- the top's two parts apart: an id of each, at one block, would be held twice
    apart : ∀ {Es S U′} (es : Slots Es) {A B} (v : MV A) (a : MV B) (os : Stk S) (r : Ret U′ T₀) {n hh} {θ : Id → ℕ}
          → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj θ hh
          → ∀ i k → 1 ≤ cnt a i → 1 ≤ cnt v k → 1 ≤ θ i → θ i ≡ θ k → ⊥
    apart es v a os r inv inj i k ai vk pos e =
      Data.Nat.Properties.<-irrefl refl
        (Data.Nat.Properties.≤-trans
          (Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-mono-≤ (subst (λ z → 1 ≤ cnt v z) (sym ik) vk) ai) (top-le es (mpair v a) os r inv i))
          (InvH.i-le1 inv i))
      where
        ik : i ≡ k
        ik = inj i k (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans ai (Data.Nat.Properties.m≤n+m (cnt a i) (cnt v i))) (top-le es (mpair v a) os r inv i))
                     (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans vk (Data.Nat.Properties.m≤m+n (cnt v k) (cnt a k))) (top-le es (mpair v a) os r inv k))
                     pos e

    -- the top's ids each held once
    once : ∀ {Es S U′} {es : Slots Es} {A} {w : MV A} {os : Stk S} {r : Ret U′ T₀} {n h}
         → InvH (es ∥ (w ∷ˢ os)) r n h → ∀ i → cnt w i ≤ 1
    once {es = es} {w = w} {os = os} {r = r} inv i = Data.Nat.Properties.≤-trans (top-le es w os r inv i) (InvH.i-le1 inv i)

    -- the accumulator's ids one-to-one
    injA : ∀ {Es S U′} (es : Slots Es) {A B} (v : MV A) (a : MV B) (os : Stk S) (r : Ret U′ T₀) {n hh} {θ : Id → ℕ}
         → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj θ hh → InjV θ a
    injA es v a os r inv inj i j p q =
      inj i j (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans p (Data.Nat.Properties.m≤n+m (cnt a i) (cnt v i))) (top-le es (mpair v a) os r inv i))
              (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans q (Data.Nat.Properties.m≤n+m (cnt a j) (cnt v j))) (top-le es (mpair v a) os r inv j))

  -- ★★ THE OWNED SITE'S CALL (over a list or a tree: its cells' facts `cellsG`, each held: `idsG-cnt`)
  walk-callG : ∀ {Γ′} {ds′ : Defs Γ′} {G : LF} {b₂ E Es S U′ g} {pa : SrcPath} (wG : ℕ) (idsG : MV (μt G) → List Id)
                 {alg : Tm Γ′ E (LF∙ G (Fn many g (μt (LIST b₂)) (μt (LIST b₂)))) (Fn many g (μt (LIST b₂)) (μt (LIST b₂)))}
                 {c : Codeᴵ (E ∷ Es ∣ μt (LIST b₂) ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt G)} {a : MV (μt (LIST b₂))} {os : Stk S} {n σ hh}
             → (cellsG : ∀ {θ rd al} {v : MV (μt G)} {ws} (Lv : Id → ℕ) → (∀ i j → 1 ≤ Lv i → 1 ≤ Lv j → 1 ≤ θ i → θ i ≡ θ j → i ≡ j)
                       → (∀ i → cnt v i ≤ Lv i) → (∀ i → Lv i ≤ 1) → VV (θ , rd , al) v ws → Cells wG al (map (place θ) (idsG v)))
             → (idsG-cnt : ∀ (v : MV (μt G)) {i} → i ∈ idsG v → 1 ≤ cnt v i)
             → (orun : ∀ e v a n → WalkOut ds′ pa owns alg e v a n)
             → (∀ (p : (bsig (just E) (μt G) (Fn many g (μt (LIST b₂)) (μt (LIST b₂))) , kfold {at = pa} ds′ G alg) ∈ allK U)
                → WalkFnRunG ds′ wG idsG pa alg orun (nameA (idx p)))
             → is-just (accFn₀ (kfold {at = pa} ds′ G alg)) ≡ true
             → (V : VRelated (compᴵ ds′ (site pa owns alg) c) r (es ∥ mpair v a ∷ˢ os) n σ)
             → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → FrameOK σ → InK (VRelated.v-pt V)
             → WalkCall V c r es os (WalkOut.w (orun (see es) v a n))
  walk-callG wG idsG {c = k} {r = r} {es = es} {v = v} {a = a} {os = os} {n = n} {σ = σ} {hh = hh} cellsG idsG-cnt orun fn ej V inv inj fok kin n″ inv″ =
    case CR of λ where
      (N , m′ , wR , RUN , LE , T) → list-call V AS inv inj (WalkOut.w (orun (see es) v a n)) n″ inv″ N m′ wR RUN LE T
    where
      θ = VRelated.v-θ V
      AS = at-site sw-mu ej V kin
      open AtSite AS renaming (c to cc)
      wsE = proj₁ argE
      SPL = vv-split (proj₂ (proj₂ argV))
      XW = one-word (vv-len (proj₁ (proj₂ (proj₂ (proj₂ SPL)))))
      AW = one-word (vv-len (proj₂ (proj₂ (proj₂ (proj₂ SPL)))))
      xw = proj₁ XW
      wa = proj₁ AW
      vvV : VV (θ , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) v (xw ∷ [])
      vvV = subst (VV _ v) (proj₂ XW) (proj₁ (proj₂ (proj₂ (proj₂ SPL))))
      vvA : VV (θ , LocState.heapMem (Mem.loc (VState.vmem σ)) , Mem.alloc (VState.vmem σ)) a (wa ∷ [])
      vvA = subst (VV _ a) (proj₂ AW) (proj₂ (proj₂ (proj₂ (proj₂ SPL))))
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (wsE ++ xw ∷ wa ∷ [])
      gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE))
             (trans (proj₁ (proj₂ argV)) (cong just (trans (proj₁ (proj₂ (proj₂ SPL))) (cong₂ _++_ (proj₂ XW) (proj₂ AW)))))
      CL = cellsG hh inj (λ i → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (cnt v i) (cnt a i)) (top-le es (mpair v a) os r inv i))
             (InvH.i-le1 inv) vvV
      CLA = cells-of hh inj (λ i → Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (cnt a i) (cnt v i)) (top-le es (mpair v a) os r inv i))
              (InvH.i-le1 inv) vvA
      OFA : Off θ a (map θ (idsG v))
      OFA i p pos = Data.List.Relation.Unary.All.Properties.map⁺
                      (Data.List.Relation.Unary.All.tabulate (λ {k′} m e → apart es v a os r inv inj i k′ p (idsG-cnt v m) pos e))
      CR = fn κ∈ (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
             wsE xw wa θ (see es) v a n gA (proj₂ (proj₂ argE)) vvV vvA CL CLA OFA (injA es v a os r inv inj) (proj₁ fok) (once inv″) (VRelated.v-run V)

  -- the owned list site's: a list's cells
  walk-callL : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b₂ E Es S U′ g} {pa : SrcPath}
                 {alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (μt (LIST b₂)) (μt (LIST b₂)))) (Fn many g (μt (LIST b₂)) (μt (LIST b₂)))}
                 {c : Codeᴵ (E ∷ Es ∣ μt (LIST b₂) ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt (LIST b₁))} {a : MV (μt (LIST b₂))} {os : Stk S} {n σ hh}
             → (orun : ∀ e v a n → WalkOut ds′ pa owns alg e v a n)
             → (∀ (p : (bsig (just E) (μt (LIST b₁)) (Fn many g (μt (LIST b₂)) (μt (LIST b₂))) , kfold {at = pa} ds′ (LIST b₁) alg) ∈ allK U)
                → WalkFnRunL ds′ pa alg orun (nameA (idx p)))
             → is-just (accFn₀ (kfold {at = pa} ds′ (LIST b₁) alg)) ≡ true
             → (V : VRelated (compᴵ ds′ (site pa owns alg) c) r (es ∥ mpair v a ∷ˢ os) n σ)
             → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → FrameOK σ → InK (VRelated.v-pt V)
             → WalkCall V c r es os (WalkOut.w (orun (see es) v a n))
  walk-callL {b₁ = b₁} orun fn ej V inv inj fok kin = walk-callG (wL b₁) ids cells-of ids-cnt orun fn ej V inv inj fok kin

  -- ★★ THE LENT LIST SITE'S CALL (the frame's counter in order: what an allocation takes)
  walk-callBL : ∀ {Γ′} {ds′ : Defs Γ′} {G : LF} {b₂ E Es S U′ g} {pa : SrcPath} {p : lentOn ≡ true}
                  {alg : Tm Γ′ (LF∙ G (μt G) ⊗t E) (LF∙ (shapeF G) (Fn many g (μt (LIST b₂)) (μt (LIST b₂))))
                           (Fn many g (μt (LIST b₂)) (μt (LIST b₂)))}
                  {c : Codeᴵ ((μt G ⊗t E) ∷ Es ∣ μt (LIST b₂) ∷ S) U′} {r : Ret U′ T₀}
                  {es : Slots ((μt G ⊗t E) ∷ Es)} {v : MV One} {a : MV (μt (LIST b₂))} {os : Stk S} {n σ hh}
              → (orun : ∀ e v a n → WalkOut ds′ pa (borrows p) alg e v a n)
              → (∀ (q : (bsig (just (μt G ⊗t E)) One (Fn many g (μt (LIST b₂)) (μt (LIST b₂))) , kbfold {at = pa} ds′ G p alg) ∈ allK U)
                 → WalkFnRunBL ds′ pa p alg orun (nameA (idx q)))
              → is-just (accFn₀ (kbfold {at = pa} ds′ G p alg)) ≡ true
              → (V : VRelated (compᴵ ds′ (site pa (borrows p) alg) c) r (es ∥ mpair v a ∷ˢ os) n σ)
              → InvH (es ∥ (mpair v a ∷ˢ os)) r n hh → Inj (VRelated.v-θ V) hh → FrameOK σ → InK (VRelated.v-pt V)
              → WalkCall V c r es os (WalkOut.w (orun (see es) v a n))
  walk-callBL {c = k} {r = r} {es = es} {v = mone} {a = a} {os = os} {n = n} {σ = σ} {hh = hh} orun fn ej V inv inj fok kin n″ inv″ =
    case CR of λ where
      (N , m′ , wR , RUN , LE , T) → list-call V AS inv inj (WalkOut.w (orun (see es) mone a n)) n″ inv″ N m′ wR RUN LE T
    where
      θ = VRelated.v-θ V
      AS = at-site sw-mu ej V kin
      open AtSite AS renaming (c to cc)
      SPV = vv-split (proj₂ (proj₂ argV))
      AW = one-word (vv-len (proj₂ (proj₂ (proj₂ (proj₂ SPV)))))
      wa = proj₁ AW
      vvA = subst (VV _ a) (proj₂ AW) (proj₂ (proj₂ (proj₂ (proj₂ SPV))))
      none : ∀ {R ws} → VV R mone ws → ws ≡ []
      none Once.LinCore.VCode.Sim.Words.VRelW.vone = refl
      gA : gets (VState.env σ) (aE ++ aV) ≡ just (proj₁ argE ++ wa ∷ [])
      gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE))
             (trans (proj₁ (proj₂ argV)) (cong just (trans (proj₁ (proj₂ (proj₂ SPV)))
                (cong₂ _++_ (none (proj₁ (proj₂ (proj₂ (proj₂ SPV))))) (proj₂ AW)))))
      CLA = cells-of hh inj (λ i → top-le es (mpair mone a) os r inv i) (InvH.i-le1 inv) vvA
      CR = fn κ∈ (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
             (proj₁ argE) wa θ (see es) a n gA (proj₂ (proj₂ argE)) vvA CLA (injA es mone a os r inv inj) (proj₁ fok) (once inv″) (VRelated.v-run V)
