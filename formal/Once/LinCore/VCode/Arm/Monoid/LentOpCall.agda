-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.LentOpCall — plan 0.159 T3b S6b (D768): ★ THE BORROWED OP FORM'S
-- FUNCTION AND ITS CALL, on the VCode machine.
--
-- `fnRun`: entry to `ret` — the accumulator's literal and a literal operand's (`Function.C.Fn.enter`), the
-- jump to the head with the list (the first parameter), the head and the loop (`Arm.Monoid.LentOp`), the
-- nil block (the owned one's, `Function.C.NC.nilEnd′`: the `ret` at the unit, else the constant's literal
-- and the op). Everything is kept (`Loop.Kept`). `callRun`: from a caller at `vcall`, through the frame's
-- entry and gate (as `Function.C.Call`), to the caller's next code with the answer bound, nothing freed
-- (`Freed` over no cells), with its residue trace. The function is `Lower.lentFoldFun … (mfold …)`'s by
-- computation once the operand order and the constant are split (`lent-entry`, …, `lent-nil`, as
-- `Arm.Monoid.Blocks` for the owned arm).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.Integer.Base using (ℤ; +_; -[1+_])
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; map; upTo)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Monoid.LentOpCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vlit; jmp; brt; ret; vcall; _⨾_; module Step; module Machine)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; plus; unitLit; Gen)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (mfold)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L; nm-ne)
open import Once.LinCore.VCode.Arm.Monoid.Function fmt ans bw using (module C)
open import Once.LinCore.VCode.Arm.Monoid.LentOp fmt ans bw using (module LO)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Emit.RegisterSigop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace

module LOC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
           (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; run; set; sets; gets; outOf)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; susp; ∅; enterM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns)
  open Lowering U ncty using (genEntry; lentFoldFun)
  open L {FS} U ncty wordOf ldConst fr P
  open C {FS} U ncty wordOf ldConst fr P using (module NC; module Fn; litOf; ret-step; call-step)
  open LO {FS} U ncty wordOf ldConst fr P using (module LArm)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-1)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (tr-at; tr-then)

  ----------------------------------------------------------------------
  -- ★★ THE ARM'S FUNCTION: entry to `ret`, the answer the op folded over the heads' operands, then the constant
  ----------------------------------------------------------------------

  module LFn (s : Sig) (hFirst : Bool) (wE : ℕ) (u : ℤ) (g : Gen) (IntW : W → Set) (fsF : ℕ)
             (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
                 → RegEx s (argsOf hFirst h a) m)
             (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
             (litW : ∀ {b} → Lit b → W)
             (lit-out  : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → outOf (run (ldConst v) m) ≡ litW v)
             (lit-kept : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → Kept m (run (ldConst v) m))
             (ilit : ∀ (c : ℤ) → IntW (litW {int} c))
             (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) (c : ℤ) where
    open NC s hFirst wE u litW using (nilEnd′; nilRes; nilAns; nilN; isU)
    -- (the owned function's entry, nil block and their lemmas; its chain-free width unread)
    open Fn s hFirst wE u g IntW fsF rx rint litW lit-out lit-kept ilit frm bl st 0 c using (kW; lit-step; nilRun; nilTr; acc-int; entryC; Entered; module Entered; enter; NilOut)
    open LArm s hFirst wE g kW IntW fsF rx rint using (headBody; consBody; consL; nilL; a₀; cl₀; a₁; cl₁; a₂; module Loop)
    open Arm s hFirst wE g kW IntW fsF rx rint using (ne; gen; accOf; gset; steps-+)

    x z : ℕ
    x = wE
    z = wE + 1

    module Whole (bh : blockAt bl 0 ≡ just (vblock (a₀ ∷ cl₀ ∷ []) headBody))
                 (bc : blockAt bl consL ≡ just (vblock (a₁ ∷ cl₁ ∷ []) consBody))
                 (bn : blockAt bl nilL ≡ just (vblock (a₂ ∷ []) (nilEnd′ c))) where
      open Loop frm bl st (nilEnd′ c) bc bn using (toNil; toNil-tr)

      z0 : W
      z0 = litW {int} u

      -- the entry: the unit's literal, a literal operand's, the jump to the head with the list
      module Ent (e : Env) (m : Mem) {xw : W} (ex : e x ≡ just xw) (hm : LocState.halted (Mem.loc m) ≡ false) where
        x≢ : ∀ {i} → 0 ≢ i → x ≢ wE + i
        x≢ ne′ eq = nm-ne wE ne′ (trans (Data.Nat.Properties.+-identityʳ wE) eq)
        jmpC : VCode ℕ
        jmpC = jmp 0 (z ∷ x ∷ [])
        eZ = set e z z0
        mZ = run (ldConst {int} u) m
        KZ : Kept m mZ
        KZ = lit-kept {int} u m hm
        E  = enter g jmpC eZ mZ (Kept.k-hlt KZ)
        e₁ = Entered.e′ E
        m₁ = Entered.m′ E
        K₁ : Kept m m₁
        K₁ = kept-trans KZ (Entered.kpt E)
        h₁ = Kept.k-hlt K₁
        ez₁ : e₁ z ≡ just z0
        ez₁ = trans (Entered.old E z (ne (λ ()))) (set-hit e z z0)
        ex₁ : e₁ x ≡ just xw
        ex₁ = trans (Entered.old E x (x≢ (λ ()))) (trans (set-miss e z z0 x (x≢ (λ ()))) ex)
        eA = set e₁ a₀ z0
        eH = sets e₁ (a₀ ∷ cl₀ ∷ []) (z0 ∷ xw ∷ [])
        σE = vstate frm bl entryC e m st
        σL = vstate frm bl (genEntry wE g jmpC) eZ mZ st
        σJ = vstate frm bl jmpC e₁ m₁ st
        σH = vstate frm bl headBody eH m₁ st
        n₁ : ℕ
        n₁ = Entered.n E
        sL : stepS P σE ≡ σL
        sL = lit-step (genEntry wE g jmpC) z u e m hm
        sJ : stepS P σJ ≡ σH
        sJ = jmp-step frm bl st 0 (z ∷ x ∷ []) e₁ m₁ bh (gets2 e₁ ez₁ ex₁) h₁
        ez : eH a₀ ≡ just z0
        ez = trans (set-miss eA cl₀ xw a₀ (ne (λ ()))) (set-hit e₁ a₀ z0)
        ex′ : eH cl₀ ≡ just xw
        ex′ = set-hit eA cl₀ xw
        gi : GenIn g wE kW eH
        gi = gset eA 3 xw (λ ()) (gset e₁ 2 z0 (λ ()) (Entered.made E))

      fnRun : ∀ hs is (e : Env) m {xw} → e x ≡ just xw → All IntW (map gen hs)
            → LSegG g (LocState.heapMem (Mem.loc m)) xw hs is
            → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF
            → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate frm bl entryC e m st) ≡ vstate frm bl (ret (nilRes c ∷ [])) e′ m′ st
                × e′ (nilRes c) ≡ just (nilAns c (accOf z0 (map gen hs))) × Kept m m′
                × (in-memory? (Sig.sB s) ≡ false → Tr N (vstate frm bl entryC e m st))
      fnRun hs is e m {xw} ex ihs sg hm al =
        suc (n₁ + suc (N₁ + nilN c)) , proj₁ NR , proj₁ (proj₂ NR)
        , step+ (n₁ + suc (N₁ + nilN c)) σE σL sL
            (trans (steps-+ n₁ (suc (N₁ + nilN c)) σL)
              (trans (cong (stepsS P (suc (N₁ + nilN c))) (Entered.run₀ E))
                (step+ (N₁ + nilN c) σJ σH sJ
                  (trans (steps-+ N₁ (nilN c) σH)
                    (trans (cong (stepsS P (nilN c)) runT) (proj₁ (proj₂ (proj₂ NR))))))))
        , proj₁ (proj₂ (proj₂ (proj₂ NR)))
        , kept-trans (kept-trans K₁ KN) (proj₂ (proj₂ (proj₂ (proj₂ NR))))
        , λ nim → tr-at σE σL sL (λ _ → tt)
            (tr-then n₁ σL σJ (Entered.run₀ E) (Entered.tr E)
              (tr-at σJ σH sJ (λ _ → tt)
                (tr-then N₁ σH (vstate frm bl (nilEnd′ c) e₂ m₂ st) runT
                  (toNil-tr hs is eH m₁ {xw} {z0} ez ex′ (ilit u) ihs gi sg′ h₁ al′ nim)
                  (nilTr (isU c) c e₂ m₂ nim a₂e ia₂ hF al₂))))
        where
          open Ent e m ex hm
          sg′ = lsegG-stable g (Kept.k-heap K₁) hs is sg
          al′ = trans (cong AllocState.frame-slots (Kept.k-al K₁)) al
          TN = toNil hs is eH m₁ {xw} {z0} ez ex′ (ilit u) ihs gi sg′ h₁ al′
          N₁ = proj₁ TN
          e₂ = proj₁ (proj₂ TN)
          m₂ = proj₁ (proj₂ (proj₂ TN))
          runT : stepsS P N₁ σH ≡ vstate frm bl (nilEnd′ c) e₂ m₂ st
          runT = proj₁ (proj₂ (proj₂ (proj₂ TN)))
          a₂e = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TN))))
          KN : Kept m₁ m₂
          KN = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ TN))))
          ia₂ = acc-int (map gen hs) (ilit u) ihs
          hF  = Kept.k-hlt KN
          al₂ : AllocState.frame-slots (Mem.alloc m₂) ≡ fsF
          al₂ = trans (cong AllocState.frame-slots (Kept.k-al KN)) al′
          NR : NilOut (isU c) c e₂ m₂ (accOf z0 (map gen hs))
          NR = nilRun (isU c) c e₂ m₂ a₂e ia₂ hF al₂

  ----------------------------------------------------------------------
  -- ★★ THE CALL: the caller at `vcall`, the function's frame entered, its body, its `ret`; nothing freed
  ----------------------------------------------------------------------

  module Call (s : Sig) (hFirst : Bool) (wE : ℕ) (u : ℤ) (g : Gen) (IntW : W → Set) (F : VFun ℕ)
              (rx : ∀ h a m → IntW h → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fr F
                  → RegEx s (argsOf hFirst h a) m)
              (rint : ∀ h a → IntW h → IntW a → IntW (rAns s (argsOf hFirst h a)))
              (litW : ∀ {b} → Lit b → W)
              (lit-out  : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → outOf (run (ldConst v) m) ≡ litW v)
              (lit-kept : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → Kept m (run (ldConst v) m))
              (ilit : ∀ (c : ℤ) → IntW (litW {int} c))
              (c : ℤ) (f : CanonicalName)
              -- ★ the function is the lent arm's (`Lower.lentFoldFun … (mfold …)`, by computation at instantiation)
              (fF : findFn P (e-fn f) ≡ just F)
              (eF : VFun.entry F ≡ vlit {b = int} (wE + 1) u ⨾ genEntry wE g (jmp 0 (wE + 1 ∷ wE ∷ [])))
              (bh : blockAt (VFun.blocks F) 0 ≡ just (vblock (wE + 2 ∷ wE + 3 ∷ []) (brt (wE + 3) 2 (wE + 2 ∷ []) 1 (wE + 2 ∷ wE + 3 ∷ []))))
              (bc : blockAt (VFun.blocks F) 1 ≡ just (vblock (wE + 4 ∷ wE + 5 ∷ []) (LArm.consBody s hFirst wE g (litOf litW g) IntW (fr F) rx rint)))
              (bn : blockAt (VFun.blocks F) 2 ≡ just (vblock (wE + 13 ∷ []) (NC.nilEnd′ s hFirst wE u litW c))) where
    open NC s hFirst wE u litW using (nilAns; nilRes)
    open Arm s hFirst wE g (litOf litW g) IntW (fr F) rx rint using (accOf; gen; steps-+)

    Answer : List W → W
    Answer hs = nilAns c (accOf (litW {int} u) hs)

    -- ★★ THE CALL OF THE LENT ARM — from the caller at `vcall`, its list's word heading a segment of
    -- cells, to the caller's next code: the answer bound, nothing freed, every other word kept; with its trace
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws hs is {xw}
            → in-memory? (Sig.sB s) ≡ false
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws wE ≡ just xw
            → All IntW (map gen hs) → LSegG g (LocState.heapMem (Mem.loc m₀)) xw hs is
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → stepsS P N (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                ≡ vstate frm₀ bl₀ cK (set e₀ r (Answer (map gen hs))) m′ st₀
                × Freed m₀ m′ []
                × Tr N (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r ws hs is {xw} nim eg ex ihs sg hm =
      suc (N₁ + 1) , mF
      , step+ (N₁ + 1) (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀) σ₁
          (call-step frm₀ bl₀ cK st₀ f as (r ∷ []) e₀ m₀ fF eg hm)
          (trans (steps-+ N₁ 1 σ₁)
            (trans (cong (stepsS P 1) (trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) (proj₁ (proj₂ (proj₂ (proj₂ FR))))))
              (trans (ret-step (fr F) (VFun.blocks F) _ e′ m′ frm₀ bl₀ e₀ cK (r ∷ []) st₀ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ FR))))) (Freed.f-hlt FD))
                     (cong (λ q → vstate frm₀ bl₀ cK (set e₀ r (Answer (map gen hs))) q st₀) (leaveM-ok (fr F) m′ mkm fsm)))))
      , record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
               ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
               ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }
      , tr-at (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀) σ₁ (call-step frm₀ bl₀ cK st₀ f as (r ∷ []) e₀ m₀ fF eg hm) (λ _ → tt)
          (tr-then N₁ σ₁ (vstate (fr F) (VFun.blocks F) (ret (nilRes c ∷ [])) e′ m′ stF)
             (trans (cong (λ cd → stepsS P N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) eF) (proj₁ (proj₂ (proj₂ (proj₂ FR)))))
             (subst (λ cd → Tr N₁ (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))) nim))
             (tr-1 (λ _ → tt)))
      where
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        open LFn s hFirst wE u g IntW (fr F) rx rint litW lit-out lit-kept ilit (fr F) (VFun.blocks F) stF c using (module Whole)
        open Whole bh bc bn using (fnRun)
        FR = fnRun hs is eP mE {xw} ex ihs sg hm refl
        N₁ = proj₁ FR
        e′ = proj₁ (proj₂ FR)
        m′ = proj₁ (proj₂ (proj₂ FR))
        FD : Freed mE m′ []
        FD = freed-nil (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ FR))))))
        fsm : AllocState.frame-slots (Mem.alloc m′) ≡ fr F
        fsm = cong AllocState.frame-slots (Freed.f-al FD)
        mkm : FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc m′)) ≡ true
        mkm = cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (Freed.f-al FD)
        mF = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′))

  ----------------------------------------------------------------------
  -- ★ THE FUNCTION IS THE ONE THE RUN READS: `lentFoldFun … (mfold …)`'s entry, parameters and blocks
  ----------------------------------------------------------------------

  module _ (j wE : ℕ) (c : ℤ) (g : Gen) (s : Sig) where

    lent-entry : ∀ o hf → VFun.entry (lentFoldFun j wE (mfold c g s hf)) ≡ vlit {b = int} (wE + 1) (unitLit o) ⨾ genEntry wE g (jmp 0 (wE + 1 ∷ wE ∷ []))
    lent-entry plus hf = refl

    lent-params : ∀ hf → VFun.params (lentFoldFun j wE (mfold c g s hf)) ≡ wE ∷ upTo wE
    lent-params hf = refl

    lent-head : ∀ hf → blockAt (VFun.blocks (lentFoldFun j wE (mfold c g s hf))) 0
                  ≡ just (vblock (wE + 2 ∷ wE + 3 ∷ []) (brt (wE + 3) 2 (wE + 2 ∷ []) 1 (wE + 2 ∷ wE + 3 ∷ [])))
    lent-head hf = refl

    lent-cons : ∀ hf (kW : W) (IntW : W → Set) fsF rx rint
              → blockAt (VFun.blocks (lentFoldFun j wE (mfold c g s hf))) 1
                ≡ just (vblock (wE + 4 ∷ wE + 5 ∷ []) (LArm.consBody s hf wE g kW IntW fsF rx rint))
    lent-cons true  kW IntW fsF rx rint = refl
    lent-cons false kW IntW fsF rx rint = refl

  lent-nil : ∀ o j wE c g s hf (litW : ∀ {b} → Lit b → W)
           → blockAt (VFun.blocks (lentFoldFun j wE (mfold c g s hf))) 2 ≡ just (vblock (wE + 13 ∷ []) (NC.nilEnd′ s hf wE (unitLit o) litW c))
  lent-nil plus j wE (+_ zero)    g s hf    litW = refl
  lent-nil plus j wE (+_ (suc n)) g s true  litW = refl
  lent-nil plus j wE (+_ (suc n)) g s false litW = refl
  lent-nil plus j wE -[1+ n ]     g s true  litW = refl
  lent-nil plus j wE -[1+ n ]     g s false litW = refl
