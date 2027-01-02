-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.Call — plan 0.159 arm 5 (list-map) B2(c): ★ THE IN-PLACE MAP'S CALL
-- (`Arm.Walk.CallReuse`'s form): from the caller at `vcall`, the list's word heading a segment of live cells, the
-- function's frame entered (`Lowering.ListWriteCode.plain`'s in-place function: its entry's branch, nil's `ret` of the
-- word; else the first cell kept, the loop `Arm.ListMap.Loop.ML.Map.Body.loop`, the `ret` of the first cell), its `ret`
-- past the frame's gate: the caller's next code, the list's word bound (the answer is where the list was), the heap the
-- segment with its heads rewritten, the allocator as it was.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; s≤s; z≤n)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Unit.Base using (tt)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState)
open import Once.CCC.Machine.Flat using (module FlatMachine)

module Once.LinCore.VCode.Arm.ListMap.Call
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; vld; vmov; brt; jmp; ret; vcall;
  _⨾_; module Step; module Machine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; module Lowering)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Walk.CallReuse
import Once.LinCore.VCode.Arm.ListMap.Loop
import Once.LinCore.VCode.Trace.Residue

module MC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (LSeg; Cells; module Cells; step+; mov-step; jmp-step; brt-step; jump-eq; serials)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr P using (cells-enter)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Wrap)
  open Once.LinCore.VCode.Arm.ListMap.Loop.ML fmt ans bw {FS} U ncty wordOf ldConst fr P using (mapH; module Map; AsBut; module AsBut)
  open Lowering U ncty using (consHead; seqI)

  -- the cells of a list's layer are cells whose head may be written
  live-of : ∀ {al is} → Cells 2 al is → All (λ s → consHead Data.Nat.< AllocState.block-size al s × AllocState.freed al s ≡ false) (serials is)
  live-of C = Data.List.Relation.Unary.All.map (λ { (bs , fz) → subst (consHead Data.Nat.<_) (sym bs) (s≤s (s≤s z≤n)) , fz }) (Cells.c-live C)

  -- ★★ THE CALL OF THE IN-PLACE MAP
  module Call (F : VFun ℕ) (g : CanonicalName) (x r : ℕ) (drx : ¬ r ≡ x) (stepC : List (VIns ℕ))
              {S : Set} (hw gw : S → W) (Ok : S → Set)
              (stepM : ∀ frm bl st → Map.StepM frm bl st x r stepC drx hw gw Ok)
              (fF : findFn P (e-fn g) ≡ just F)
              (eF : VFun.entry F ≡ brt x 3 [] 0 [])
              (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (vmov r x ⨾ jmp 1 [])))
              (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (seqI stepC (vld x x cellLink ⨾ brt x 2 [] 1 []))))
              (b2 : blockAt (VFun.blocks F) 2 ≡ just (vblock [] (ret (r ∷ []))))
              (b3 : blockAt (VFun.blocks F) 3 ≡ just (vblock [] (ret (x ∷ [])))) where
    module WN = Wrap F g x fF using (wrap)
    module WC = Wrap F g r fF

    record Res (frm₀ : ℕ) (bl₀ : List (VBlock ℕ)) (cK : VCode ℕ) (st₀ : List Susp) (e₀ : Env) (m₀ : Mem) (as : List ℕ) (r₀ : ℕ)
               (xw : W) (is : List Id) (xs : List S) : Set where
      field
        N   : ℕ
        m′  : Mem
        run : stepsS P N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀) ≡ vstate frm₀ bl₀ cK (set e₀ r₀ xw) m′ st₀
        hp  : ∀ l → LocState.heapMem (Mem.loc m′) l ≡ mapH (LocState.heapMem (Mem.loc m₀)) is (map gw xs) l
        al  : Mem.alloc m′ ≡ Mem.alloc m₀
        hlt : LocState.halted (Mem.loc m′) ≡ false
        log : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        tr  : Tr N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀)

    -- the frame's end, at a variable count and state (a numeral's `stepsS`, or the entry state spelled two ways, would
    -- run the machine in conversion: `CallFresh.finish`'s form)
    finish : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ ws is xs xw → gets e₀ as ≡ just ws → LocState.halted (Mem.loc m₀) ≡ false
           → ∀ N₁ e′ m′ σs → σs ≡ vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀)
           → stepsS P N₁ σs ≡ vstate (fr F) (VFun.blocks F) (ret (r ∷ [])) e′ m′ (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀)
           → e′ r ≡ just xw → LocState.halted (Mem.loc m′) ≡ false
           → (∀ l → LocState.heapMem (Mem.loc m′) l ≡ mapH (LocState.heapMem (Mem.loc m₀)) is (map gw xs) l)
           → Mem.alloc m′ ≡ Mem.alloc (enterM (fr F) m₀)
           → LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
           → Tr N₁ σs
           → Res frm₀ bl₀ cK st₀ e₀ m₀ as r₀ xw is xs
    finish frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws is xs xw eg hm N₁ e′ m′ σs refl RN EA HL HP AL LG TR = record
      { N = suc (N₁ + 1) ; m′ = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′)) ; run = proj₁ WR
      ; hp = HP ; al = cong (FlatMachine.leave-frame {FS}) {x = Mem.alloc m′} {y = Mem.alloc (enterM (fr F) m₀)} AL
      ; hlt = HL ; log = LG ; tr = proj₂ WR }
      where
        WR = WC.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm N₁ e′ m′ RN EA HL
               (cong AllocState.frame-slots AL)
               (cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) AL)
               TR

    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ ws xs is {xw}
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws x ≡ just xw
            → LSeg (LocState.heapMem (Mem.loc m₀)) xw (map hw xs) is → Cells 2 (Mem.alloc m₀) is → All Ok xs
            → LocState.halted (Mem.loc m₀) ≡ false
            → Res frm₀ bl₀ cK st₀ e₀ m₀ as r₀ xw is xs
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws [] [] {xw} eg ex refl C oks hm = record
      { N = suc (1 + 1) ; m′ = mem (Mem.loc mE) (FlatMachine.leave-frame {FS} (Mem.alloc mE)) ; run = proj₁ WR
      ; hp = λ _ → refl ; al = refl ; hlt = hm ; log = refl ; tr = proj₂ WR }
      where
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σR = vstate (fr F) (VFun.blocks F) (ret (x ∷ [])) eP mE stF
        σb = vstate (fr F) (VFun.blocks F) (brt x 3 [] 0 []) eP mE stF
        Bb : stepS P σb ≡ σR
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF x 3 [] 0 [] eP mE ex refl hm) (jump-eq σb 3 [] b3 refl)
        B : stepS P σE ≡ σR
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt x 3 [] 0 []} eF) Bb
        WR = WN.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm 1 eP mE (step+ 0 σE σR B refl) ex hm refl refl
               (subst (λ cd → Tr 1 (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (tr-step (λ _ → tt) (subst (Tr 0) (sym Bb) (λ _ ()))))
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws (x₀ ∷ xs) (i ∷ is) {xw} eg ex sg@(refl , _) C oks hm =
      finish frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws (i ∷ is) (x₀ ∷ xs) xw eg hm (suc (suc (suc (Out.N O)))) (Out.e′ O) (Out.m′ O) σE refl RN
        (trans (Out.r-e O) (set-hit eP r xw)) (AsBut.a-hlt (Out.asb O)) (AsBut.a-heap (Out.asb O)) (AsBut.a-al (Out.asb O))
        (AsBut.a-log (Out.asb O)) TR
      where
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        open Map.Body (fr F) (VFun.blocks F) stF x r stepC drx hw gw Ok (stepM (fr F) (VFun.blocks F) stF) (ret (r ∷ [])) b1 b2 using (Out; module Out; loop; cbody)
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σb = vstate (fr F) (VFun.blocks F) (brt x 3 [] 0 []) eP mE stF
        σ0 = vstate (fr F) (VFun.blocks F) (vmov r x ⨾ jmp 1 []) eP mE stF
        e₁ = set eP r xw
        σ1 = vstate (fr F) (VFun.blocks F) (jmp 1 []) e₁ mE stF
        σ2 = vstate (fr F) (VFun.blocks F) cbody e₁ mE stF
        Bb : stepS P σb ≡ σ0
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF x 3 [] 0 [] eP mE ex refl hm) (jump-eq σb 0 [] b0 refl)
        B : stepS P σE ≡ σ0
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt x 3 [] 0 []} eF) Bb
        M : stepS P σ0 ≡ σ1
        M = mov-step (fr F) (VFun.blocks F) (jmp 1 []) stF r x eP mE ex hm
        J : stepS P σ1 ≡ σ2
        J = jmp-step (fr F) (VFun.blocks F) stF 1 [] e₁ mE b1 refl hm
        O : Out e₁ mE (i ∷ is) (x₀ ∷ xs)
        O = loop xs is {x₀} {i} e₁ mE (trans (set-miss eP r xw x (λ q → drx (sym q))) ex) sg
              (Cells.c-uniq C) oks (live-of {al = Mem.alloc mE} (cells-enter {n = fr F} C)) hm
        RN : stepsS P (suc (suc (suc (Out.N O)))) σE ≡ vstate (fr F) (VFun.blocks F) (ret (r ∷ [])) (Out.e′ O) (Out.m′ O) stF
        RN = step+ (suc (suc (Out.N O))) σE σ0 B (step+ (suc (Out.N O)) σ0 σ1 M (step+ (Out.N O) σ1 σ2 J (Out.run O)))
        TR : Tr (suc (suc (suc (Out.N O)))) σE
        TR = subst (λ cd → Tr (suc (suc (suc (Out.N O)))) (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF)
               (tr-step (λ _ → tt) (subst (Tr (suc (suc (Out.N O)))) (sym Bb)
                 (tr-step (λ _ → tt) (subst (Tr (suc (Out.N O))) (sym M)
                   (tr-step (λ _ → tt) (subst (Tr (Out.N O)) (sym J) (Out.tr O)))))))
