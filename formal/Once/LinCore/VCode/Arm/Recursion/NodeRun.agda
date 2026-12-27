-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeRun — plan 0.159 arm 2 B (R4c): ★★ THE NODE'S FUNCTION, BY STRUCTURAL
-- INDUCTION ON THE TREE. `FoldFun.FF.GRun g` (called with a node's word, `g` returns R3's run's value's word, the node's
-- cells freed) holds at every node when it holds at a node whose children that are nodes have it (`KidsIH`): the node
-- function calls itself only on a child that is a node (a null child's answer is inline, D822). The step at one node is
-- the node function's code (`nodeFun`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
import Data.Nat.Properties
import Data.Empty
import Once.CCC.Machine.SMCore
open import Data.List using (List; []; _∷_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Empty using (⊥)
open import Data.Nat.Base using (s≤s; z≤n)
open import Data.Maybe.Base using (maybe′)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Once.CCC.FrameSemantics using (module FrameSemantics)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Function.Base using (case_of_)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Label using (e-fn)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.NodeRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mpair)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VIns; VCode; _⨾_; vcall; vcallt; ret; module Machine; module Step)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; RecInv)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
import Once.LinCore.VCode.Arm.Recursion.FoldFun
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Machine.LoadCell

module NR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS; stepsS; findFn; susp; ∅; enterM; callS; VState)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (step-run)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; step+)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ret-step; call-step; cells-enter)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (tr-at; tr-then)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (gets-1)
  module FFM = Once.LinCore.VCode.Arm.Recursion.FoldFun.FF fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; place)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-1; steps-+)

  open FrameSemantics FS using (Frame; _≺_; ≺-trans; ≺-irrefl; shift-frame; shift-≺; shift-below; _≟F_)

  -- ★ THE CALLER'S FRAMES KEPT: no frame but those deeper than `c₀` written (a callee's frames are; its caller's live
  -- frames, `c₀` and those it was shifted from, are not)
  SK : Frame → Mem → Mem → Set
  SK c₀ m m′ = ∀ f k → (f ≺ c₀ → ⊥) → LocState.stackMem (Mem.loc m′) f k ≡ LocState.stackMem (Mem.loc m) f k

  cur : Mem → Frame
  cur m = AllocState.current-frame (Mem.alloc m)

  sk-refl : ∀ c₀ m → SK c₀ m m
  sk-refl c₀ m f k _ = refl

  sk-trans : ∀ {c₀ m₀ m₁ m₂} → SK c₀ m₀ m₁ → SK c₀ m₁ m₂ → SK c₀ m₀ m₂
  sk-trans a b f k nf = trans (b f k nf) (a f k nf)

  -- (kept above a deeper frame: kept above a shallower one)
  sk-up : ∀ {c c₀ m m′} → c ≺ c₀ → SK c m m′ → SK c₀ m m′
  sk-up cc S f k nf = S f k (λ fc → nf (≺-trans fc cc))

  -- a call's frame: shifted by its word, then grown by the callee's, deeper than the caller's; only it cleared
  cur-enter : ∀ b m → cur (enterM b m) ≺ cur m
  cur-enter b m = shift-below b (shift-≺ (cur m) 1 (s≤s z≤n))

  sk-enter : ∀ b m → SK (cur m) m (enterM b m)
  sk-enter b m f k nf = by (shift-frame (shift-frame (cur m) 1) b ≟F f)
    where
      by : ∀ d → Once.CCC.Machine.SMCore.MemOps.clear-frame-aux {FS} d (Data.Nat.Properties._<?_ k b) (LocState.stackMem (Mem.loc m) f k)
               ≡ LocState.stackMem (Mem.loc m) f k
      by (no _)   = refl
      by (yes eq) = Data.Empty.⊥-elim (nf (subst (_≺ cur m) eq (cur-enter b m)))

  -- ★ a call of `g`, by `vcall` or (words pushed) `vcallt`: the same step
  callI : Bool → CanonicalName → List ℕ → List ℕ → VIns ℕ
  callI false = vcall
  callI true  = vcallt

  callI-step : ∀ t frm bl c st f as rs (e : Env) m {F ws} → findFn Pv (e-fn f) ≡ just F → Step.gets {FS} {ℕ} Data.Nat._≟_ ldConst e as ≡ just ws
             → LocState.halted (Mem.loc m) ≡ false
             → stepS Pv (vstate frm bl (callI t f as rs ⨾ c) e m st)
               ≡ vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m) (susp frm bl e c rs ∷ st)
  callI-step false frm bl c st f as rs e m ef eg h = call-step frm bl c st f as rs e m ef eg h
  callI-step true  frm bl c st f as rs e m {F} {ws} ef eg h =
    trans (step-run refl h)
      (trans (cong (maybe′ (λ ws′ → callS σ (findFn Pv (e-fn f)) ws′ c rs) _) eg)
             (cong (λ q → callS σ q ws c rs) ef))
    where σ = vstate frm bl (vcallt f as rs ⨾ c) e m st

  -- (a call owes nothing at its step)
  res-call : ∀ t {f as rs c e m} → Once.LinCore.VCode.Trace.Residue.VR.ResI fmt {FS} ldConst fr Pv (callI t f as rs) c e m
  res-call false = tt
  res-call true  = tt

  -- ★★ (L1) GENERIC in the mode (`own`) and the answer (`ansW`), as `FoldFun.FF.Gen`
  module Gen {G E} (fG : Flat G) (ansW : MV E → MV (μt (Kone ⊕f G)) → ℕ → W) (own : Bool) (g : CanonicalName) where
    open FFM.Gen fG ansW own using (GRun; frees; CellsO)

    -- ★ `GRun g` at one node `mmu i (minr p)`
    GAt : Id → MV (LF∙ G (μt (Kone ⊕f G))) → Set
    GAt i p = ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ a c xw (θ : Id → ℕ) (e : MV E) n
            → e₀ a ≡ just xw
            → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) (mmu {F = Kone ⊕f G} i (minr p)) (xw ∷ [])
            → CellsO m₀ θ (mmu i (minr p))
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                 ≡ vstate frm₀ bl₀ cK (set e₀ c (ansW e (mmu i (minr p)) n)) m′ st₀
                 × Freed m₀ m′ (frees θ (mmu i (minr p)))
                 × Tr N (vstate frm₀ bl₀ (vcall g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀)

    -- ★ the same, by either call, the caller's frames kept (what a call made while words are pushed needs)
    GAtS : Bool → Id → MV (LF∙ G (μt (Kone ⊕f G))) → Set
    GAtS t i p = ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ a c xw (θ : Id → ℕ) (e : MV E) n
            → e₀ a ≡ just xw
            → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) (mmu {F = Kone ⊕f G} i (minr p)) (xw ∷ [])
            → CellsO m₀ θ (mmu i (minr p))
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (callI t g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                 ≡ vstate frm₀ bl₀ cK (set e₀ c (ansW e (mmu i (minr p)) n)) m′ st₀
                 × Freed m₀ m′ (frees θ (mmu i (minr p)))
                 × Tr N (vstate frm₀ bl₀ (callI t g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                 × SK (cur m₀) m₀ m′

    -- the children that are nodes have it
    KidsIH : ∀ {H} → Flat H → MV (LF∙ H (μt (Kone ⊕f G))) → Set
    KidsIH f-id (mmu i (minl _)) = ⊤
    KidsIH f-id (mmu i (minr p)) = GAtS true i p
    KidsIH f-one x = ⊤
    KidsIH f-b x = ⊤
    KidsIH (f-pair fa fb) (mpair x y) = KidsIH fa x × KidsIH fb y

    -- ★★ THE INDUCTION: the step at one node, from its children's, gives `GRun g`
    module Ind (step : ∀ i p → Worded p → KidsIH fG p → ∀ t → GAtS t i p) where
      mutual
        at : ∀ i p → Worded p → ∀ t → GAtS t i p
        at i p w t = step i p w (kids fG p w) t

        kids : ∀ {H} (fH : Flat H) (x : MV (LF∙ H (μt (Kone ⊕f G)))) → Worded x → KidsIH fH x
        kids f-id (mmu i (minl _)) w = tt
        kids f-id (mmu i (minr p)) w = at i p w true
        kids f-one x w = tt
        kids f-b x w = tt
        kids (f-pair fa fb) (mpair x y) (wx , wy) = kids fa x wx , kids fb y wy

      g-run : GRun g
      g-run frm₀ bl₀ cK st₀ e₀ m₀ a c xw θ e i p n w ea vv C hm =
        case at i p w false frm₀ bl₀ cK st₀ e₀ m₀ a c xw θ e n ea vv C hm of λ where
          (N , m′ , RUN , FD , T , _) → N , m′ , RUN , FD , T

    -- ★ THE CALL: `g`'s function `Fn` (one parameter, the node's word at `x`) entered, its body run to its `ret` (`BodyAt`),
    -- the frame left
    module Call (Fn : VFun ℕ) (fF : findFn Pv (e-fn g) ≡ just Fn) (x : ℕ) (eP : VFun.params Fn ≡ x ∷ []) where
      open FFM.Frame Fn

      -- the body at one node: from `g`'s entry, in its frame, to a `ret` of the answer's word in its name `rn` (a pick: the
      -- taken side's), the node's cells freed
      BodyAt : Id → MV (LF∙ G (μt (Kone ⊕f G))) → Set
      BodyAt i p = ∀ (eF : Env) mE stF xw (θ : Id → ℕ) (e : MV E) n
                 → eF x ≡ just xw
                 → VV (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) (mmu {F = Kone ⊕f G} i (minr p)) (xw ∷ [])
                 → CellsO mE θ (mmu i (minr p))
                 → LocState.halted (Mem.loc mE) ≡ false
                 → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → Σ ℕ λ rn
                     → stepsS Pv N (vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF) ≡ vstate (fr Fn) (VFun.blocks Fn) (ret (rn ∷ [])) e′ m′ stF
                     × e′ rn ≡ just (ansW e (mmu i (minr p)) n)
                     × Freed mE m′ (frees θ (mmu i (minr p)))
                     × Tr N (vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF)
                     × SK (cur mE) mE m′

      step : (∀ i p → Worded p → KidsIH fG p → BodyAt i p) → ∀ i p → Worded p → KidsIH fG p → ∀ t → GAtS t i p
      step body i p w ih t frm₀ bl₀ cK st₀ e₀ m₀ a c xw θ e n ea vv C hm =
        case body i p w ih eF mE stF xw θ e n ex (vv-enter {θ} {m₀} vv) (FFM.if-map own (cells-enter {n = fr Fn}) C) hm of λ where
          (N₂ , e′ , m′ , rn , RUN , er′ , FD , T , S) →
            let RS = ret-step (fr Fn) (VFun.blocks Fn) rn e′ m′ frm₀ bl₀ e₀ cK (c ∷ []) st₀ er′ (Freed.f-hlt FD)
            in suc (N₂ + 1) , mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
               , step+ (N₂ + 1) σ₀ σ₁ CS
                   (trans (steps-+ N₂ 1 σ₁) (trans (cong (stepsS Pv 1) RUN)
                     (trans RS (cong (λ q → vstate frm₀ bl₀ cK (set e₀ c (ansW e (mmu i (minr p)) n)) q st₀) (leave-eq FD)))))
               , leave-freed FD
               , tr-at σ₀ σ₁ CS (λ _ → res-call t {g} {a ∷ []} {c ∷ []}) (tr-then N₂ σ₁ _ RUN T (tr-1 (λ _ → tt)))
               , sk-trans {cur m₀} {m₀} {mE} {m′} (sk-enter (fr Fn) m₀) (sk-up {cur mE} {cur m₀} {mE} {m′} (cur-enter (fr Fn) m₀) S)
        where
          σ₀ = vstate frm₀ bl₀ (callI t g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀
          stF = susp frm₀ bl₀ e₀ cK (c ∷ []) ∷ st₀
          eF = sets ∅ (VFun.params Fn) (xw ∷ [])
          mE = enterM (fr Fn) m₀
          σ₁ = vstate (fr Fn) (VFun.blocks Fn) (VFun.entry Fn) eF mE stF
          CS : stepS Pv σ₀ ≡ σ₁
          CS = callI-step t frm₀ bl₀ cK st₀ g (a ∷ []) (c ∷ []) e₀ m₀ fF (gets-1 e₀ a ea) hm
          ex : eF x ≡ just xw
          ex = subst (λ ps → sets ∅ ps (xw ∷ []) x ≡ just xw) (sym eP) (set-hit ∅ x xw)

  -- the owned fold's
  module _ {Γ′} (ds′ : Defs Γ′) {G E} (fG : Flat G) (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (I : RecInv ds′ (Kone ⊕f G) alg) (g : CanonicalName) where
    module GN = Gen fG (FFM.ansW ds′ fG pa alg I) true g

    GAt : Id → MV (LF∙ G (μt (Kone ⊕f G))) → Set
    GAt = GN.GAt

    GAtS : Bool → Id → MV (LF∙ G (μt (Kone ⊕f G))) → Set
    GAtS = GN.GAtS

    KidsIH : ∀ {H} → Flat H → MV (LF∙ H (μt (Kone ⊕f G))) → Set
    KidsIH = GN.KidsIH

    module Ind = GN.Ind
    module Call = GN.Call
