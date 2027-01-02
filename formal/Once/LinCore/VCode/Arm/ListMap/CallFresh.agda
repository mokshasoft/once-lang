-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.CallFresh — plan 0.159 arm 6 (the lent list-map) B: ★ THE LENT MAP'S CALL
-- (`Arm.ListMap.Call`'s form): from the caller at `vcall`, the list's word heading a segment of cells below the
-- allocator's counter, the function's frame entered (`Lowering.ListWriteCode.plain`'s `freshF`: its entry's branch,
-- nil's `ret` of the word; else block 0's first fresh cell, the answer, then the loop `Arm.ListMap.LoopFresh.MF.Fresh.
-- Body.loop`, the `ret` of the first fresh cell), its `ret` past the frame's gate: the caller's next code, the answer's
-- word bound, the heap the fresh cells written forward (`fwdH`), the allocator bumped a cell an element (`alK`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; s≤s; z≤n)
open import Data.List using (List; []; _∷_; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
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
open import Once.CCC.Machine.FlatPtrBounds using (size-with-new)

module Once.LinCore.VCode.Arm.ListMap.CallFresh
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; vld; vst; vmov; vtag; valloc; brt; jmp; ret; vcall;
  _⨾_; module Step; module Machine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; nullTag; module Lowering)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.CallReuse
import Once.LinCore.VCode.Arm.Walk.LoopLent
import Once.LinCore.VCode.Arm.ListMap.LoopFresh
import Once.LinCore.VCode.Trace.Residue

module MCF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (allocM; alloc-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (LSeg; step+; mov-step; jmp-step; brt-step; jump-eq)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step)
  open Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Wrap; alK-leave)
  open Once.LinCore.VCode.Arm.Walk.LoopLent.LL fmt ans bw {FS} U ncty wordOf ldConst fr P using (fresh; alK; alK-slots; alK-marks)
  open Once.LinCore.VCode.Arm.ListMap.LoopFresh.MF fmt ans bw {FS} U ncty wordOf ldConst fr P using (fwdH; bumps; module Fresh)
  open Lowering U ncty using (seqI)

  -- a list cell is two words: the loop's bumps are the walk's
  bumps-alK : ∀ {S : Set} (gw : S → W) xs a → bumps 2 xs a ≡ alK (map gw xs) a
  bumps-alK gw []       a = refl
  bumps-alK gw (x ∷ xs) a = bumps-alK gw xs _

  -- the answer's word: the list's (nil) when it is empty, else the first fresh cell
  ansW : ∀ {X : Set} → ℕ → List X → W → W
  ansW nx []      xw = xw
  ansW nx (_ ∷ _) xw = cellPtr (fresh nx)

  -- ★★ THE CALL OF THE LENT MAP
  module Call (F : VFun ℕ) (g : CanonicalName) (xN r m t : ℕ) (stepC : List (VIns ℕ))
              (d-rx : ¬ r ≡ xN) (d-mx : ¬ m ≡ xN) (d-tx : ¬ t ≡ xN) (d-rm : ¬ r ≡ m) (d-rt : ¬ r ≡ t) (d-mt : ¬ m ≡ t)
              {S : Set} (hw gw : S → W) (Ok : S → Set)
              (stepF : ∀ frm bl st → Fresh.StepF frm bl st xN r m t 2 stepC d-rx d-mx d-tx d-rm d-rt d-mt (s≤s (s≤s z≤n)) hw gw Ok)
              (fF : findFn P (e-fn g) ≡ just F)
              (eF : VFun.entry F ≡ brt xN 4 [] 0 [])
              (b0 : blockAt (VFun.blocks F) 0 ≡ just (vblock [] (valloc m 2 ⨾ vmov r m ⨾ jmp 2 [])))
              (b1 : blockAt (VFun.blocks F) 1 ≡ just (vblock [] (valloc t 2 ⨾ vst m cellLink t ⨾ vmov m t ⨾ jmp 2 [])))
              (b2 : blockAt (VFun.blocks F) 2 ≡ just (vblock [] (seqI stepC (vld xN xN cellLink ⨾ brt xN 3 [] 1 []))))
              (b3 : blockAt (VFun.blocks F) 3 ≡ just (vblock [] (vtag t nullTag ⨾ vst m cellLink t ⨾ ret (r ∷ []))))
              (b4 : blockAt (VFun.blocks F) 4 ≡ just (vblock [] (ret (xN ∷ [])))) where
    module WN = Wrap F g xN fF using (wrap)
    module WC = Wrap F g r fF using (wrap)

    record Res (frm₀ : ℕ) (bl₀ : List (VBlock ℕ)) (cK : VCode ℕ) (st₀ : List Susp) (e₀ : Env) (m₀ : Mem) (as : List ℕ) (r₀ : ℕ)
               (xw : W) (xs : List S) : Set where
      field
        N   : ℕ
        m′  : Mem
        run : stepsS P N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀)
              ≡ vstate frm₀ bl₀ cK (set e₀ r₀ (ansW (AllocState.next-heap-ref (Mem.alloc m₀)) xs xw)) m′ st₀
        hp  : ∀ l → LocState.heapMem (Mem.loc m′) l ≡ fwdH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) (map gw xs) l
        al  : Mem.alloc m′ ≡ alK (map gw xs) (Mem.alloc m₀)
        hlt : LocState.halted (Mem.loc m′) ≡ false
        log : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
        tr  : Tr N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀)

    -- the frame's end, at a variable count (a numeral's `stepsS` would run the machine in conversion)
    finish : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ ws xs xw → gets e₀ as ≡ just ws → LocState.halted (Mem.loc m₀) ≡ false
           → ∀ N₁ e′ m′ σs → σs ≡ vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) ws) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀)
           → stepsS P N₁ σs ≡ vstate (fr F) (VFun.blocks F) (ret (r ∷ [])) e′ m′ (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀)
           → e′ r ≡ just (ansW (AllocState.next-heap-ref (Mem.alloc m₀)) xs xw) → LocState.halted (Mem.loc m′) ≡ false
           → (∀ l → LocState.heapMem (Mem.loc m′) l ≡ fwdH (LocState.heapMem (Mem.loc m₀)) (AllocState.next-heap-ref (Mem.alloc m₀)) (map gw xs) l)
           → Mem.alloc m′ ≡ alK (map gw xs) (Mem.alloc (enterM (fr F) m₀))
           → LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
           → Tr N₁ σs
           → Res frm₀ bl₀ cK st₀ e₀ m₀ as r₀ xw xs
    finish frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws xs xw eg hm N₁ e′ m′ σs refl RN EA HL HP AL LG TR = record
      { N = suc (N₁ + 1) ; m′ = mem (Mem.loc m′) (FlatMachine.leave-frame {FS} (Mem.alloc m′)) ; run = proj₁ WR
      ; hp = HP
      ; al = trans (cong (FlatMachine.leave-frame {FS}) AL) (alK-leave (map gw xs) (Mem.alloc (enterM (fr F) m₀)) refl)
      ; hlt = HL ; log = LG ; tr = proj₂ WR }
      where
        WR = WC.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm N₁ e′ m′ RN EA HL
               (trans (cong AllocState.frame-slots AL) (alK-slots (map gw xs) (Mem.alloc (enterM (fr F) m₀))))
               (trans (cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) AL) (cong (FlatMachine.by-call {FS}) (alK-marks (map gw xs) (Mem.alloc (enterM (fr F) m₀)))))
               TR

    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ ws xs is {xw}
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws xN ≡ just xw
            → LSeg (LocState.heapMem (Mem.loc m₀)) xw (map hw xs) is
            → All (λ j → serial j < AllocState.next-heap-ref (Mem.alloc m₀)) is
            → (∀ b → AllocState.next-heap-ref (Mem.alloc m₀) ≤ b → AllocState.freed (Mem.alloc m₀) b ≡ false)
            → All Ok xs → LocState.halted (Mem.loc m₀) ≡ false
            → Res frm₀ bl₀ cK st₀ e₀ m₀ as r₀ xw xs
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws [] [] {xw} eg ex refl bs fz oks hm = record
      { N = suc (1 + 1) ; m′ = mem (Mem.loc mE) (FlatMachine.leave-frame {FS} (Mem.alloc mE)) ; run = proj₁ WR
      ; hp = λ _ → refl ; al = refl ; hlt = hm ; log = refl ; tr = proj₂ WR }
      where
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σR = vstate (fr F) (VFun.blocks F) (ret (xN ∷ [])) eP mE stF
        σb = vstate (fr F) (VFun.blocks F) (brt xN 4 [] 0 []) eP mE stF
        Bb : stepS P σb ≡ σR
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF xN 4 [] 0 [] eP mE ex refl hm) (jump-eq σb 4 [] b4 refl)
        B : stepS P σE ≡ σR
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt xN 4 [] 0 []} eF) Bb
        WR = WN.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws eg hm 1 eP mE (step+ 0 σE σR B refl) ex hm refl refl
               (subst (λ cd → Tr 1 (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF) (tr-step (λ _ → tt) (subst (Tr 0) (sym Bb) (λ _ ()))))
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws (x₀ ∷ xs) (i ∷ is) {xw} eg ex sg@(refl , _) bs fz oks hm =
      finish frm₀ bl₀ cK st₀ e₀ m₀ as r₀ ws (x₀ ∷ xs) (cellPtr i) eg hm (suc (suc (suc (suc (Out.N O))))) (Out.e′ O) (Out.m′ O) σE refl RN
        (trans (Out.r-e O) (set-hit e₁ r c₀)) (Out.hlt O) (Out.heap O) ALE (Out.log O) TR
      where
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        nx = AllocState.next-heap-ref (Mem.alloc mE)
        open Fresh (fr F) (VFun.blocks F) stF xN r m t 2 stepC d-rx d-mx d-tx d-rm d-rt d-mt (s≤s (s≤s z≤n)) hw gw Ok
        open Body (stepF (fr F) (VFun.blocks F) stF) b1 b2 b3 using (Out; module Out; loop; cbody)
        c₀ = cellPtr (fresh nx)
        e₁ = set eP m c₀
        e₂ = set e₁ r c₀
        m₁ = allocM mE 2
        σE = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        σ0 = vstate (fr F) (VFun.blocks F) (valloc m 2 ⨾ vmov r m ⨾ jmp 2 []) eP mE stF
        σ1 = vstate (fr F) (VFun.blocks F) (vmov r m ⨾ jmp 2 []) e₁ m₁ stF
        σ2 = vstate (fr F) (VFun.blocks F) (jmp 2 []) e₂ m₁ stF
        σ3 = vstate (fr F) (VFun.blocks F) cbody e₂ m₁ stF
        σb = vstate (fr F) (VFun.blocks F) (brt xN 4 [] 0 []) eP mE stF
        Bb : stepS P σb ≡ σ0
        Bb = trans (brt-step (fr F) (VFun.blocks F) stF xN 4 [] 0 [] eP mE ex refl hm) (jump-eq σb 0 [] b0 refl)
        B : stepS P σE ≡ σ0
        B = trans (cong (λ cd → stepS P (vstate (fr F) (VFun.blocks F) cd eP mE stF)) {x = VFun.entry F} {y = brt xN 4 [] 0 []} eF) Bb
        A : stepS P σ0 ≡ σ1
        A = alloc-step (fr F) (VFun.blocks F) (vmov r m ⨾ jmp 2 []) stF m 2 eP mE hm
        M : stepS P σ1 ≡ σ2
        M = mov-step (fr F) (VFun.blocks F) (jmp 2 []) stF r m e₁ m₁ (set-hit eP m c₀) hm
        J : stepS P σ2 ≡ σ3
        J = jmp-step (fr F) (VFun.blocks F) stF 2 [] e₂ m₁ b2 refl hm
        x₂ : e₂ xN ≡ just xw
        x₂ = trans (set-miss e₁ r c₀ xN (λ q → d-rx (sym q))) (trans (set-miss eP m c₀ xN (λ q → d-mx (sym q))) ex)
        m₂ : e₂ m ≡ just c₀
        m₂ = trans (set-miss e₁ r c₀ m (λ q → d-rm (sym q))) (set-hit eP m c₀)
        O : Out e₂ m₁ nx x₀ xs
        O = loop x₀ xs is {i} e₂ m₁ nx x₂ m₂ sg bs refl
              (size-with-new FS 2 nx (AllocState.block-size (Mem.alloc mE))) fz oks hm
        m′ = Out.m′ O
        ALE : Mem.alloc m′ ≡ alK (map gw (x₀ ∷ xs)) (Mem.alloc mE)
        ALE = trans (Out.al O) (bumps-alK gw xs (Mem.alloc m₁))
        RN : stepsS P (suc (suc (suc (suc (Out.N O))))) σE ≡ vstate (fr F) (VFun.blocks F) (ret (r ∷ [])) (Out.e′ O) m′ stF
        RN = step+ (suc (suc (suc (Out.N O)))) σE σ0 B (step+ (suc (suc (Out.N O))) σ0 σ1 A (step+ (suc (Out.N O)) σ1 σ2 M (step+ (Out.N O) σ2 σ3 J (Out.run O))))
        TR : Tr (suc (suc (suc (suc (Out.N O))))) σE
        TR = subst (λ cd → Tr (suc (suc (suc (suc (Out.N O))))) (vstate (fr F) (VFun.blocks F) cd eP mE stF)) (sym eF)
                 (tr-step (λ _ → tt) (subst (Tr (suc (suc (suc (Out.N O))))) (sym Bb)
                   (tr-step (λ _ → tt) (subst (Tr (suc (suc (Out.N O)))) (sym A)
                     (tr-step (λ _ → tt) (subst (Tr (suc (Out.N O))) (sym M)
                       (tr-step (λ _ → tt) (subst (Tr (Out.N O)) (sym J) (Out.tr O)))))))))
