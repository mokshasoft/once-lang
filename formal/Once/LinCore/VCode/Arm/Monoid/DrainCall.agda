-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.DrainCall — plan 0.159 T3b S6a (D768): ★ THE DRAIN ARM'S FUNCTION
-- AND ITS CALL.
--
-- `fnRun`: from the function's entry (`VCode.Compile.Lower.CaseCode.entryC`), its list's word heading a
-- segment of tags, to its `ret`: the answer the right fold of `CaseForm.caseOp z` from the nil's tag `c`
-- over the tags, the segment freed (`Arm.Monoid.Drain`'s loops and ends). `callRun`: from a caller at
-- `vcall`, through the frame's entry and gate (as `Arm.Monoid.Function.Call` for the op form), to the
-- caller's next code with the answer bound. Every state's residue is `⊤` (no sigop, no load of a
-- memory operand): the trace rides along (`Drain.Go`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; map; foldr)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Monoid.DrainCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vcall; brt; jmp; ret; _⨾_; module Step; module Machine)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Monoid.Drain fmt ans bw using (module D)
open import Once.LinCore.VCode.Arm.Monoid.Function fmt ans bw using (module C)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (caseOp)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Sim.Names

module DC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; susp; ∅; enterM; leaveM)
  open L {FS} U ncty wordOf ldConst fr P using (LSeg; lseg-stable; Kept; Cells; Freed; kept-freed; cells-eq; jmp-step; jump-eq; brt-step; gets2; lastI; nilW)
  open D {FS} U ncty wordOf ldConst fr P using (Go; go-0; go-step; go-+; tagW; module CA)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
  open C {FS} U ncty wordOf ldConst fr P using (ret-step; call-step; cells-enter)
  open Lowering U ncty using (module CaseCode)

  -- one name's word
  gets1 : ∀ (e : Env) {x w} → e x ≡ just w → gets e (x ∷ []) ≡ just (w ∷ [])
  gets1 e ex = trans (cong (maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e [])) nothing) ex) refl

  module Whole (wE wC : ℕ) (c z : Bool) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
               (bh  : blockAt bl 0 ≡ just (vblock (CaseCode.cl₀ wE wC c z ∷ []) (CaseCode.headC wE wC c z)))
               (bc  : blockAt bl 1 ≡ just (vblock (CaseCode.cl₁ wE wC c z ∷ CaseCode.f₁ wE wC c z ∷ []) (CaseCode.consC wE wC c z)))
               (bu  : blockAt bl 2 ≡ just (vblock (CaseCode.cl₂ wE wC c z ∷ CaseCode.f₂ wE wC c z ∷ []) (CaseCode.contC wE wC c z)))
               (bd  : blockAt bl 4 ≡ just (vblock (CaseCode.cl₃ wE wC c z ∷ CaseCode.f₃ wE wC c z ∷ []) (CaseCode.drainC wE wC c z)))
               (beU : blockAt bl 3 ≡ just (vblock (CaseCode.f₄ wE wC c z ∷ CaseCode.l₄ wE wC c z ∷ []) (CaseCode.endUC wE wC c z)))
               (beZ : blockAt bl 5 ≡ just (vblock (CaseCode.f₅ wE wC c z ∷ CaseCode.l₅ wE wC c z ∷ []) (CaseCode.endZC wE wC c z)))
               (bn  : blockAt bl 6 ≡ just (vblock [] (CaseCode.nilC wE wC c z))) where
    open CaseCode wE wC c z
    open CA wE wC c z frm bl st
    open Go′ bc bu bd beU beZ bn

    -- the answer
    foldC : List Bool → Bool
    foldC = foldr (caseOp z) c

    -- ★ the end the cons loop reached
    endAt : ∀ zh (e : Env) m i hs is h → e (fOf zh) ≡ just (cellPtr i) → e (lOf zh) ≡ just (cellPtr (lastI i is))
          → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is) → Cells wC (Mem.alloc m) (i ∷ is)
          → LocState.halted (Mem.loc m) ≡ false → Fin (σ (endOf zh) e m) m (i ∷ is) (if zh then z else c)
    endAt true  = endZFin
    endAt false = endUFin

    -- ★★ THE ARM'S FUNCTION: entry to `ret`, the answer the fold of the tags, the segment freed
    fnRun : ∀ bs is (e : Env) m {xw} → e x ≡ just xw
          → LSeg (LocState.heapMem (Mem.loc m)) xw (map tagW bs) is → Cells wC (Mem.alloc m) is
          → LocState.halted (Mem.loc m) ≡ false
          → Fin (σ entryC e m) m is (foldC bs)
    fnRun [] [] e m {xw} ex refl C hm = record
      { N = 2 + Fin.N NF ; res = Fin.res NF ; e′ = Fin.e′ NF ; m′ = Fin.m′ NF
      ; run = go-step (σ entryC e m) (σ headC eH m) (jmp-step frm bl st 0 (x ∷ []) e m bh (gets1 e ex) hm) (λ _ → tt)
                (go-step (σ headC eH m) (σ nilC eH m)
                   (trans (brt-step frm bl st cl₀ nilL [] consL (cl₀ ∷ cl₀ ∷ []) eH m (set-hit e cl₀ nilW) refl hm)
                          (jump-eq (σ headC eH m) nilL [] bn refl))
                   (λ _ → tt) (Fin.run NF))
      ; out = Fin.out NF ; fd = Fin.fd NF }
      where
        eH = sets e (cl₀ ∷ []) (nilW ∷ [])
        NF = nilFin eH m hm
    fnRun (b ∷ bs) (i ∷ is) e m {xw} ex sg@(refl , _) C hm = record
      { N = 2 + (COut.N O + Fin.N EF) ; res = Fin.res EF ; e′ = Fin.e′ EF ; m′ = Fin.m′ EF
      ; run = go-step (σ entryC e m) (σ headC eH m) (jmp-step frm bl st 0 (x ∷ []) e m bh (gets1 e ex) hm) (λ _ → tt)
                (go-step (σ headC eH m) (σ consC eC m)
                   (trans (brt-step frm bl st cl₀ nilL [] consL (cl₀ ∷ cl₀ ∷ []) eH m sH refl hm)
                          (jump-eq (σ headC eH m) consL (cl₀ ∷ cl₀ ∷ []) bc (gets2 eH {cl₀} {cl₀} sH sH)))
                   (λ _ → tt)
                   (go-+ (COut.N O) (σ consC eC m) (σ (endOf (COut.zhit O)) (COut.e′ O) (COut.m′ O)) (COut.run O) (Fin.run EF)))
      ; out = trans (Fin.out EF) (cong (λ t → just (tagW t)) (sym (COut.val O)))
      ; fd = kept-freed (COut.kpt O) (Fin.fd EF) }
      where
        eH = sets e (cl₀ ∷ []) (cellPtr i ∷ [])
        sH : eH cl₀ ≡ just (cellPtr i)
        sH = set-hit e cl₀ (cellPtr i)
        eC = sets eH (cl₁ ∷ f₁ ∷ []) (cellPtr i ∷ cellPtr i ∷ [])
        O : COut eC m (b ∷ bs) is i (cellPtr i)
        O = cons bs is {i} {b} {cellPtr i} eC m
              (trans (set-miss (set eH cl₁ (cellPtr i)) f₁ (cellPtr i) cl₁ (ne (λ ()))) (set-hit eH cl₁ (cellPtr i)))
              (set-hit (set eH cl₁ (cellPtr i)) f₁ (cellPtr i)) sg hm
        K = COut.kpt O
        EF = endAt (COut.zhit O) (COut.e′ O) (COut.m′ O) i (map tagW bs) is (tagW b) (COut.f-e O) (COut.l-e O)
               (lseg-stable (Kept.k-heap K) (tagW b ∷ map tagW bs) (i ∷ is) sg) (cells-eq (Kept.k-al K) C) (Kept.k-hlt K)

  ----------------------------------------------------------------------
  -- ★★ THE CALL: the caller at `vcall`, the function's frame entered, its body, its `ret`
  ----------------------------------------------------------------------

  module Call (wE wC : ℕ) (c z : Bool) (F : VFun ℕ) (f : CanonicalName)
              (fF  : findFn P (e-fn f) ≡ just F)
              (eF  : VFun.entry F ≡ CaseCode.entryC wE wC c z)
              (bh  : blockAt (VFun.blocks F) 0 ≡ just (vblock (CaseCode.cl₀ wE wC c z ∷ []) (CaseCode.headC wE wC c z)))
              (bc  : blockAt (VFun.blocks F) 1 ≡ just (vblock (CaseCode.cl₁ wE wC c z ∷ CaseCode.f₁ wE wC c z ∷ []) (CaseCode.consC wE wC c z)))
              (bu  : blockAt (VFun.blocks F) 2 ≡ just (vblock (CaseCode.cl₂ wE wC c z ∷ CaseCode.f₂ wE wC c z ∷ []) (CaseCode.contC wE wC c z)))
              (bd  : blockAt (VFun.blocks F) 4 ≡ just (vblock (CaseCode.cl₃ wE wC c z ∷ CaseCode.f₃ wE wC c z ∷ []) (CaseCode.drainC wE wC c z)))
              (beU : blockAt (VFun.blocks F) 3 ≡ just (vblock (CaseCode.f₄ wE wC c z ∷ CaseCode.l₄ wE wC c z ∷ []) (CaseCode.endUC wE wC c z)))
              (beZ : blockAt (VFun.blocks F) 5 ≡ just (vblock (CaseCode.f₅ wE wC c z ∷ CaseCode.l₅ wE wC c z ∷ []) (CaseCode.endZC wE wC c z)))
              (bn  : blockAt (VFun.blocks F) 6 ≡ just (vblock [] (CaseCode.nilC wE wC c z))) where

    -- ★★ THE CALL OF THE ARM — from the caller at `vcall`, its list's word heading a segment of tags, to
    -- the caller's next code: the answer bound, the cells freed, every other word kept; with its trace
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws bs is {xw}
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws wE ≡ just xw
            → LSeg (LocState.heapMem (Mem.loc m₀)) xw (map tagW bs) is → Cells wC (Mem.alloc m₀) is
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → Go N (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                                           (vstate frm₀ bl₀ cK (set e₀ r (tagW (foldr (caseOp z) c bs))) m′ st₀)
                × Freed m₀ m′ is
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r ws bs is {xw} eg ex sg C hm =
      suc (Fin.N FR + 1) , mF
      , go-step σ₀ σ₁ (call-step frm₀ bl₀ cK st₀ f as (r ∷ []) e₀ m₀ fF eg hm) (λ _ → tt)
          (go-+ (Fin.N FR) σ₁ σR (subst (λ cd → Go (Fin.N FR) (vstate (fr F) (VFun.blocks F) cd eP mE stF) σR) (sym eF) (Fin.run FR))
             (go-step σR (vstate frm₀ bl₀ cK (set e₀ r (tagW (foldr (caseOp z) c bs))) mF st₀)
                (trans (ret-step (fr F) (VFun.blocks F) (Fin.res FR) (Fin.e′ FR) (Fin.m′ FR) frm₀ bl₀ e₀ cK (r ∷ []) st₀ (Fin.out FR) (Freed.f-hlt FD))
                       (cong (λ q → vstate frm₀ bl₀ cK (set e₀ r (tagW (foldr (caseOp z) c bs))) q st₀) (leaveM-ok (fr F) (Fin.m′ FR) mkm fsm)))
                (λ _ → tt) (go-0 (vstate frm₀ bl₀ cK (set e₀ r (tagW (foldr (caseOp z) c bs))) mF st₀))))
      , record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
               ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
               ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }
      where
        σ₀ = vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        open Whole wE wC c z (fr F) (VFun.blocks F) stF bh bc bu bd beU beZ bn using (fnRun)
        open CA wE wC c z (fr F) (VFun.blocks F) stF using (module Go′)
        open Go′ bc bu bd beU beZ bn using (Fin; module Fin)
        FR = fnRun bs is eP mE {xw} ex sg (cells-enter C) hm
        σR = vstate (fr F) (VFun.blocks F) (ret (Fin.res FR ∷ [])) (Fin.e′ FR) (Fin.m′ FR) stF
        FD : Freed mE (Fin.m′ FR) is
        FD = Fin.fd FR
        fsm : AllocState.frame-slots (Mem.alloc (Fin.m′ FR)) ≡ fr F
        fsm = cong AllocState.frame-slots (Freed.f-al FD)
        mkm : FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc (Fin.m′ FR))) ≡ true
        mkm = cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (Freed.f-al FD)
        mF = mem (Mem.loc (Fin.m′ FR)) (FlatMachine.leave-frame {FS} (Mem.alloc (Fin.m′ FR)))
