-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.FoldFun — plan 0.159 arm 2 B (R4b): ★★ THE FOLD FUNCTION'S RUN (`Call.FnRun`), from
-- its code (`VCode.Compile.Lower.TreeRecCode.foldFun`): its entry tests the tree's word (`brt`), a nil's block computes
-- nil's answer (`ZRun`, R4d's) and returns it, a node's calls the node's function `g` (`GRun`, R4c's) and returns its
-- answer. The frame entered and left as `Arm.Monoid.Function.C.Call.callRun`'s.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
import Data.List.Properties
import Data.Nat.Properties
import Data.List.Relation.Unary.All.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map; upTo)
open import Data.List.Relation.Unary.All using (All; [])
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.Recursion.FoldFun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; _⨾_; vcall; ret; brt; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rec-run)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Worded fmt ans bw using (Worded)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI; module FoldI)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace

module FF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Lowering U ncty using (seqI)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; findFn; susp; ∅; enterM; leaveM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; module Cells; brt-step; step+; jump-eq)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ret-step; call-step; cells-enter)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; place; vmuC; vnil; vcons)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (sets-last; sets-miss; set-hit)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-1; steps-+; ResC)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (tr-at; tr-then)

  -- (the two modes' facts: a list or a premise that is the same, or there only owned)
  if-same : ∀ o {X : Set} (x : X) → (if o then x else x) ≡ x
  if-same true  x = refl
  if-same false x = refl

  if-map : ∀ o {A B : Set} → (A → B) → (if o then A else ⊤) → (if o then B else ⊤)
  if-map true  f a = f a
  if-map false f a = tt

  -- ★ a function's frame entered and left: the cells' facts as `callRun`'s
  module Frame (Fw : VFun ℕ) where
    leave-freed : ∀ {m₀ m′ is} → Freed (enterM (fr Fw) m₀) m′ is → Freed m₀ (mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))) is
    leave-freed FD = record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
                            ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
                            ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }

    -- the callee's frame entered: every value's words as they were
    vv-enter : ∀ {θ m₀ A} {v : MV A} {ws} → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v ws
             → VV (θ , LocState.heapMem (Mem.loc (enterM (fr Fw) m₀)) , Mem.alloc (enterM (fr Fw) m₀)) v ws
    vv-enter = Once.LinCore.VCode.Sim.FreeKeepsWords.F.vv-frame fmt ans bw {FS} U wordOf {L = []}
                 (record { h-miss = λ _ _ → refl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl }) (λ _ _ _ → [])

    leave-eq : ∀ {m₀ m′ is} → Freed (enterM (fr Fw) m₀) m′ is → leaveM (fr Fw) m′ ≡ mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
    leave-eq {m′ = m′} FD =
      leaveM-ok (fr Fw) m′ (cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (Freed.f-al FD)) (cong AllocState.frame-slots (Freed.f-al FD))


  -- (L1) the lent arguments: the tree's word, then the environment's (the lent function's parameters `wE ∷ upTo wE`)
  argL : List W → W → List W
  argL wsE xw = xw ∷ wsE

  exL : ∀ (Fw : VFun ℕ) wE → VFun.params Fw ≡ wE ∷ upTo wE → ∀ wsE xw → Data.List.length wsE ≡ wE
      → sets ∅ (VFun.params Fw) (argL wsE xw) wE ≡ just xw
  exL Fw wE eP wsE xw lw =
    subst (λ ps → sets ∅ ps (xw ∷ wsE) wE ≡ just xw) (sym eP)
      (trans (sets-miss (set ∅ wE xw) (upTo wE) wsE wE
               (Data.List.Relation.Unary.All.map (λ lt e → Data.Nat.Properties.<⇒≢ lt (sym e))
                  (Data.List.Relation.Unary.All.Properties.all-upTo wE)))
             (set-hit ∅ wE xw))

  -- ★★ (L1) THE FOLD FUNCTION'S RUN, GENERIC: in the mode (`own`: the tree's cells freed, else nothing; their marks a
  -- premise only owned), the answer (`ansW`: R3's run's value's word, owned or lent) and the arguments' order (`argOf`)
  module Gen {G E} (fG : Flat G) (ansW : MV E → MV (μt (Kone ⊕f G)) → ℕ → W) (own : Bool) where
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)

    -- what a run frees, and the marks it needs
    frees : (Id → ℕ) → MV (μt (Kone ⊕f G)) → List Id
    frees θ v = if own then map (place θ) (tids v) else []

    CellsO : Mem → (Id → ℕ) → MV (μt (Kone ⊕f G)) → Set
    CellsO m θ v = if own then Cells wC (Mem.alloc m) (map (place θ) (tids v)) else ⊤

    -- ★ (R4c's) THE NODE'S FUNCTION at `g`: called with a node's word, it returns R3's run's value's word, the node's
    -- cells freed
    GRun : CanonicalName → Set
    GRun g = ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ a c xw (θ : Id → ℕ) (e : MV E) i p n
           → Worded p
           → e₀ a ≡ just xw
           → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) (mmu {F = Kone ⊕f G} i (minr p)) (xw ∷ [])
           → CellsO m₀ θ (mmu i (minr p))
           → LocState.halted (Mem.loc m₀) ≡ false
           → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                ≡ vstate frm₀ bl₀ cK (set e₀ c (ansW e (mmu i (minr p)) n)) m′ st₀
                × Freed m₀ m′ (frees θ (mmu i (minr p)))
                × Tr N (vstate frm₀ bl₀ (vcall g (a ∷ []) (c ∷ []) ⨾ cK) e₀ m₀ st₀)

    -- ★ (R4d's) NIL'S CODE: from any point, nil's answer's word at `zr`, nothing freed
    ZRun : List (VIns ℕ) → ℕ → Set
    ZRun zc zr = ∀ frm bl k st (e₀ : Env) m (e : MV E) i n → LocState.halted (Mem.loc m) ≡ false
               → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS Pv N (vstate frm bl (seqI zc k) e₀ m st) ≡ vstate frm bl k e′ m′ st
                  × e′ zr ≡ just (ansW e (mmu i (minl mone)) n) × Freed m m′ [] × Tr N (vstate frm bl (seqI zc k) e₀ m st)

    -- ★★ THE FOLD FUNCTION'S RUN, from its code
    module Run (g gR : CanonicalName) (Fw : VFun ℕ) (fF : findFn Pv (e-fn g) ≡ just Fw) (wE aN zr : ℕ) (zc : List (VIns ℕ))
               (argOf : List W → W → List W)
               (exOf : ∀ wsE xw → Data.List.length wsE ≡ wE → sets ∅ (VFun.params Fw) (argOf wsE xw) wE ≡ just xw)
               (eE : VFun.entry Fw ≡ brt wE 1 [] 0 [])
               (b0 : blockAt (VFun.blocks Fw) 0 ≡ just (vblock [] (vcall gR (wE ∷ []) (aN ∷ []) ⨾ ret (aN ∷ []))))
               (b1 : blockAt (VFun.blocks Fw) 1 ≡ just (vblock [] (seqI zc (ret (zr ∷ [])))))
               (gr : GRun gR) (zrun : ZRun zc zr) where

      open Frame Fw

      fnRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as c wsE xw (θ : Id → ℕ) (e : MV E) (v : MV (μt (Kone ⊕f G))) n
            → Worded v
            → gets e₀ as ≡ just (argOf wsE xw)
            → Data.List.length wsE ≡ wE
            → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
            → CellsO m₀ θ v
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
                 ≡ vstate frm₀ bl₀ cK (set e₀ c (ansW e v n)) m′ st₀
                 × Freed m₀ m′ (frees θ v)
                 × Tr N (vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀)
      fnRun frm₀ bl₀ cK st₀ e₀ m₀ as c wsE xw θ e v n wv eg lw vv C hm = by v wv vv C
        where
          σ₀ = vstate frm₀ bl₀ (vcall g as (c ∷ []) ⨾ cK) e₀ m₀ st₀
          stF = susp frm₀ bl₀ e₀ cK (c ∷ []) ∷ st₀
          eF = sets ∅ (VFun.params Fw) (argOf wsE xw)
          mE = enterM (fr Fw) m₀
          σ₁ = vstate (fr Fw) (VFun.blocks Fw) (VFun.entry Fw) eF mE stF
          CS : stepS Pv σ₀ ≡ σ₁
          CS = call-step frm₀ bl₀ cK st₀ g as (c ∷ []) e₀ m₀ fF eg hm
          ex : eF wE ≡ just xw
          ex = exOf wsE xw lw
          -- the entry's branch, at the tree's word
          σB = vstate (fr Fw) (VFun.blocks Fw) (brt wE 1 [] 0 []) eF mE stF
          hE : LocState.halted (Mem.loc mE) ≡ false
          hE = hm

          by : (v : MV (μt (Kone ⊕f G))) → Worded v → VV (θ , LocState.heapMem (Mem.loc m₀) , Mem.alloc m₀) v (xw ∷ [])
             → CellsO m₀ θ v
             → Σ ℕ λ N → Σ Mem λ m′ → stepsS Pv N σ₀ ≡ vstate frm₀ bl₀ cK (set e₀ c (ansW e v n)) m′ st₀
                 × Freed m₀ m′ (frees θ v) × Tr N σ₀
          by (mmu i (minl mone)) _ (vmuC () _ _ _) C′
          by (mmu i (minl mone)) _ (vnil _) C′ =
            case zrun (fr Fw) (VFun.blocks Fw) (ret (zr ∷ [])) stF eF mE e i n hE of λ where
              (N₂ , e′ , m′ , RUN , ez , FD , T) →
                let σ₂ = vstate (fr Fw) (VFun.blocks Fw) (seqI zc (ret (zr ∷ []))) eF mE stF
                    BS : stepS Pv σB ≡ σ₂
                    BS = trans (brt-step (fr Fw) (VFun.blocks Fw) stF wE 1 [] 0 [] eF mE ex refl hE)
                               (jump-eq σB 1 [] b1 refl)
                    RS = ret-step (fr Fw) (VFun.blocks Fw) zr e′ m′ frm₀ bl₀ e₀ cK (c ∷ []) st₀ ez (Freed.f-hlt FD)
                in suc (suc (N₂ + 1)) , mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
                   , step+ (suc (N₂ + 1)) σ₀ σ₁ CS
                       (step+ (N₂ + 1) σ₁ σ₂ (subst (λ cd → stepS Pv (vstate (fr Fw) (VFun.blocks Fw) cd eF mE stF) ≡ σ₂) (sym eE) BS)
                         (trans (steps-+ N₂ 1 σ₂) (trans (cong (stepsS Pv 1) RUN)
                           (trans RS (cong (λ q → vstate frm₀ bl₀ cK (set e₀ c (ansW e (mmu i (minl mone)) n)) q st₀) (leave-eq FD))))))
                   , subst (Freed m₀ _) (sym (if-same own [])) (leave-freed FD)
                   , tr-at σ₀ σ₁ CS (λ _ → tt)
                       (tr-at σ₁ σ₂ (subst (λ cd → stepS Pv (vstate (fr Fw) (VFun.blocks Fw) cd eF mE stF) ≡ σ₂) (sym eE) BS) (λ _ → subst (λ cd → ResC cd eF mE) (sym eE) tt)
                         (tr-then N₂ σ₂ _ RUN T (tr-1 (λ _ → tt))))
          by (mmu i (minr p)) _ (vmuC () _ _ _) C′
          by (mmu i (minr p)) wp vv@(vcons _ _ _) C′ =
            case gr (fr Fw) (VFun.blocks Fw) (ret (aN ∷ [])) stF eF mE wE aN xw θ e i p n wp ex (vv-enter {θ} {m₀} vv) (if-map own (cells-enter {n = fr Fw}) C′) hE of λ where
              (N₂ , m′ , RUN , FD , T) →
                let σ₂ = vstate (fr Fw) (VFun.blocks Fw) (vcall gR (wE ∷ []) (aN ∷ []) ⨾ ret (aN ∷ [])) eF mE stF
                    BS : stepS Pv σB ≡ σ₂
                    BS = trans (brt-step (fr Fw) (VFun.blocks Fw) stF wE 1 [] 0 [] eF mE ex refl hE)
                               (jump-eq σB 0 [] b0 refl)
                    RS = ret-step (fr Fw) (VFun.blocks Fw) aN (set eF aN (ansW e (mmu i (minr p)) n)) m′ frm₀ bl₀ e₀ cK (c ∷ []) st₀
                           (Once.LinCore.VCode.Sim.Names.N.set-hit fmt ans bw {FS} ldConst eF aN _) (Freed.f-hlt FD)
                in suc (suc (N₂ + 1)) , mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))
                   , step+ (suc (N₂ + 1)) σ₀ σ₁ CS
                       (step+ (N₂ + 1) σ₁ σ₂ (subst (λ cd → stepS Pv (vstate (fr Fw) (VFun.blocks Fw) cd eF mE stF) ≡ σ₂) (sym eE) BS)
                         (trans (steps-+ N₂ 1 σ₂) (trans (cong (stepsS Pv 1) RUN)
                           (trans RS (cong (λ q → vstate frm₀ bl₀ cK (set e₀ c (ansW e (mmu i (minr p)) n)) q st₀) (leave-eq FD))))))
                   , leave-freed FD
                   , tr-at σ₀ σ₁ CS (λ _ → tt)
                       (tr-at σ₁ σ₂ (subst (λ cd → stepS Pv (vstate (fr Fw) (VFun.blocks Fw) cd eF mE stF) ≡ σ₂) (sym eE) BS) (λ _ → subst (λ cd → ResC cd eF mE) (sym eE) tt)
                         (tr-then N₂ σ₂ _ RUN T (tr-1 (λ _ → tt))))

  -- (L1) a fold's answer word (`NodeVal.FoldI`: owned or lent)
  ansWI : ∀ {G E} {fG : Flat G} → FoldI fG E → MV E → MV (μt (Kone ⊕f G)) → ℕ → W
  ansWI FI e v n = wordOf {int} (er (FoldI.ansF FI e v n))

  module _ {Γ′} (ds′ : Defs Γ′) {G E} (fG : Flat G) (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (I : RecInv ds′ (Kone ⊕f G) alg) where
    -- R3's run's value's word
    ansW : MV E → MV (μt (Kone ⊕f G)) → ℕ → W
    ansW e v n = wordOf {int} (er (RecOut.w (rec-run ds′ pa alg I e v n)))

    module GT = Gen fG ansW true using (GRun; ZRun; module Run)

    GRun : CanonicalName → Set
    GRun = GT.GRun

    ZRun : List (VIns ℕ) → ℕ → Set
    ZRun = GT.ZRun

    -- the owned arguments: the environment's words, then the tree's
    argO : List W → W → List W
    argO wsE xw = wsE ++ xw ∷ []

    exO : ∀ (Fw : VFun ℕ) wE → VFun.params Fw ≡ upTo wE ++ wE ∷ [] → ∀ wsE xw → Data.List.length wsE ≡ wE
        → sets ∅ (VFun.params Fw) (argO wsE xw) wE ≡ just xw
    exO Fw wE eP wsE xw lw = subst (λ ps → sets ∅ ps (wsE ++ xw ∷ []) wE ≡ just xw) (sym eP)
                               (sets-last ∅ (upTo wE) wsE wE xw (trans (Data.List.Properties.length-upTo wE) (sym lw)))

    module Run (g gR : CanonicalName) (Fw : VFun ℕ) (fF : findFn Pv (e-fn g) ≡ just Fw) (wE aN zr : ℕ) (zc : List (VIns ℕ))
               (eP : VFun.params Fw ≡ upTo wE ++ wE ∷ [])
               = GT.Run g gR Fw fF wE aN zr zc argO (exO Fw wE eP)
