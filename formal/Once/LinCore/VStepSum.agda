-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VStepSum — plan 0.159 R2b (D700): ★★ THE FOLD CALL, ON THE
-- MACHINE. At a related call of a recognised list fold (`sumFold? ≡ just`),
-- held as the image's invariant says (`InvH`) with the placement injective
-- on the held ids (`Inj`), the machine runs the arm (`VSumCall.callRun`) to
-- the caller's next point, related there with the fold's value at the
-- result's name (`VStepCall.after`).
--
-- The parts:
--   - the callee is the arm (`VFind.find-prog`, `block-sum`);
--   - the arguments are the entry's words, then the list's word, at the
--     arm's last parameter (`VNames.gets-++⁺`, `sets-last`);
--   - the list is a segment of live, distinct cells (`VSumSeg.vv-lseg`,
--     `cells-of`), framed off every other value (`VOff.off-top`);
--   - the answer is the image fold's value (`VSumAns.answer-exact`,
--     `SumFoldVal.fold-ans`).
--
-- The target's facts (its add's register effect, the literals, an `Int`'s
-- word, the integer width agreeing with `fmt`) are one record, `SumArch`,
-- which each arch discharges.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Integer using (ℤ; +_)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; map; upTo; length)
open import Data.List.Properties using (length-upTo)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Function using (case_of_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Word using (module Width)
open import Once.CCC.Label using (e-fn)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VStepSum
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Sig)
open import Once.LinCore.CoreOpt fmt using (sumFold?; isAdd)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Ret)
open import Once.LinCore.Code fmt bw using (_∣_; Cfg; _∥_; Slots; Stk; _∷ˢ_; see)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; mbase; mmu; minl; minr; mpair; mone; Id; wsz)
open import Once.LinCore.Events fmt ans bw using (cnt)
open import Once.LinCore.HeldI fmt ans bw using (InvH; module InvH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode fmt using (VFun; module VFun; VCode; _⨾_; vcall; module Machine; module Step)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.SumFoldRun fmt ans bw using (LIST; FoldR; elems)
open import Once.LinCore.SumFoldVal fmt ans bw using (fold-ans)
open import Once.LinCore.VSumSeg fmt ans bw using (IL; ids)
open import Once.LinCore.VOff fmt ans bw using (Inj)
import Once.LinCore.VSumArith
import Once.LinCore.VSumAdd
import Once.LinCore.VSumLoop
import Once.LinCore.VSumSeg
import Once.LinCore.VSumCall
import Once.LinCore.VSumAns
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VWords
import Once.LinCore.VStepCall
import Once.LinCore.VOff
import Once.LinCore.VFrame
import Once.LinCore.VFrameKR
import Once.LinCore.VFrame
import Once.LinCore.VFrameKR
import Once.LinCore.EmitRSig
import Once.LinCore.VSumBlocks
import Once.LinCore.VRes
import Once.LinCore.VSumTr

-- (the arm's width is the frame semantics'; the image's is `fmt`'s: equal, the fold's value carries over)
fold-bits : ∀ (b : ℕ) → b ≡ TargetNum.int-bits fmt → ∀ hf (c : ℤ) xs {r : ℕ}
          → Width.norm (TargetNum.int-bits fmt) (Once.LinCore.VSumArith.rfold (TargetNum.int-bits fmt) hf (Width.fromℤ (TargetNum.int-bits fmt) c) xs) ≡ r
          → Width.norm b (Once.LinCore.VSumArith.rfold b hf (Width.fromℤ b c) xs) ≡ r
fold-bits _ refl hf c xs e = e

module SS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          -- the whole program (a parameter: its term is large, and only the call's lookup reads it)
          (Pv : List (VFun ℕ))
          -- a recognised fold's name finds the arm in it: `VFind.FB.find-fold`, with `Pv = VFind.FB.Prog`
          (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} (alg : Tm Γ′ E (LF∙ F A) A)
                  (p : (bsig (just E) (μt F) A , kfold ds′ F alg) ∈ allK (univ ds f)) {r}
              → sumFold? F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                ≡ just (Lowering.sumFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-all)
  open Lowering U ncty using (sumFoldFun)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; rdOf; heapOf; FrameKeep; fk)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets; run; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS; findFn)
  open Once.LinCore.EmitRSig fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns)
  open Once.LinCore.VSumAdd fmt {FS} using (bitsF)
  open Width bitsF using (fromℤ)

  open Once.LinCore.VSumLoop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (argsOf; Kept; Freed; module Freed; module Cells)
  open Once.LinCore.VSumSeg.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg; cells-of; ids-cnt; freed-frm)
  open Once.LinCore.VSumCall.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Call)
  open Once.LinCore.VSumAns.A fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (lit; module Ans)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (gets-++⁺; sets-last)
  open Once.LinCore.VStepCall.SC fmt ans bw {FS} ds f ldConst fr wordOf using (AtCall; module AtCall; at-call)
  open Once.LinCore.VOff.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VWords.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place)
  open Once.LinCore.VSumBlocks.SB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (sum-entry; sum-params; sum-head; sum-cons; sum-end; sum-nil)
  open Once.LinCore.VRes.VR fmt {FS} ldConst fr Pv using (Tr)

  ----------------------------------------------------------------------
  -- ★ THE TARGET'S FACTS the arm's run takes
  ----------------------------------------------------------------------
  -- an `Int` word (`VSumAdd.IntW`): a literal at the `Int` fit
  IntW : W → Set
  IntW = Once.LinCore.VSumAdd.IntW fmt {FS} ldConst

  -- the add keeps `Int` words, in either operand order (arch-free: `VSumAdd.add-int`)
  rint : ∀ (s : Sig) (hf : Bool) (h a : W) → isAdd s ≡ true → IntW h → IntW a → IntW (rAns s (argsOf hf h a))
  rint s true  h a sadd ih ia = Once.LinCore.VSumAdd.add-int fmt {FS} ldConst s sadd ih ia
  rint s false h a sadd ih ia = Once.LinCore.VSumAdd.add-int fmt {FS} ldConst s sadd ia ih

  record SumArch : Set₁ where
    field
      -- the add's register run (`EmitRegEx.regEx`: the arch's inline add, the buffer in the arm's frame)
      -- (D739) in a frame of the add's two buffer slots: at fewer the gate faults (`VOwedApex.Rx.rx2`)
      rx       : ∀ (s : Sig) (hf : Bool) (fsF : ℕ) (h a : W) (m : Mem) → 2 ≤ fsF → isAdd s ≡ true → IntW h → IntW a
               → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF → RegEx s (argsOf hf h a) m
      -- every function's frame has them (the emission's `frOf`: `VOwedApex.Fr.frOf-2`)
      fr2      : ∀ g → 2 ≤ fr g
      -- a literal's load
      litW     : ∀ {b} → Lit b → W
      lit-out  : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → outOf (run (ldConst v) m) ≡ litW v
      lit-kept : ∀ {b} (v : Lit b) m → LocState.halted (Mem.loc m) ≡ false → Kept m (run (ldConst v) m)
      lit-int  : ∀ (c : ℤ) → litW {int} c ≡ lit (fromℤ c)
      -- an `Int`'s word, and the widths agreeing (each arch's `numerics-agree`)
      w-int    : ∀ (n : ⟦ int ⟧b) → wordOf {int} n ≡ lit n
      bits     : bitsF ≡ TargetNum.int-bits fmt

    ilit : ∀ (c : ℤ) → IntW (litW {int} c)
    ilit c = fromℤ c , lit-int c

    iw : ∀ (n : ⟦ int ⟧b) → IntW (wordOf {int} n)
    iw n = n , w-int n

  private
    serials-place : ∀ (θ : Id → ℕ) js → Once.LinCore.VSumLoop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr Pv (map (place θ) js) ≡ map θ js
    serials-place θ []       = refl
    serials-place θ (j ∷ js) = cong (θ j ∷_) (serials-place θ js)

    ids-all : ∀ {b} (v : MV (IL b)) → All (λ j → 1 ≤ cnt v j) (ids v)
    ids-all v = tabulate (λ m → ids-cnt v m)

  module _ (A : SumArch) where
    open SumArch A

    heads-int : ∀ (v : MV (μt LIST)) → All IntW (heads v)
    heads-int (mmu i (minl mone))                = []
    heads-int (mmu i (minr (mpair (mbase h) t))) = iw h ∷ heads-int t

    heads-lit : ∀ (v : MV (μt LIST)) → heads v ≡ map lit (elems v)
    heads-lit (mmu i (minl mone))                = refl
    heads-lit (mmu i (minr (mpair (mbase h) t))) = cong₂ _∷_ (w-int h) (heads-lit t)

    -- ★★ THE FOLD CALL: from the related call point to the related next point, the fold's value bound
    sum-call : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {alg : Tm Γ′ E (LF∙ LIST (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt LIST)} {os : Stk S} {n σ h} {c s hf} {x : ⟦ int ⟧b}
             → (V : VRelated (call (kfold ds′ LIST alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
             → sumFold? LIST alg ≡ just (c , s , hf) → isAdd s ≡ true
             → FoldR s hf c (elems v) x
             → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                 × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                 × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                 × FrameKeep σ σ′
                 -- (D744) the residue along the call
                 × Tr N σ
    sum-call {ds′ = ds′} {E = E} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {σ = σ} {h = h} {c} {s} {hf} {x}
             V inv inj sf sadd fR n′ =
      -- (the count bound by the pattern: the two machine copies' `stepsS` then compare stuck on it)
      case CR of λ where
        (N , m′ , RUN , FD , T) → N , σ′ m′
                            , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code)
                                    (trans RUN (cong (λ w → vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc w) m′ (VState.stack σ)) ANS))
                            , (REL m′ FD , REL-θ m′ FD) , Freed.f-log FD
                            , (fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong AllocState.saved-frames (Freed.f-al FD)) refl refl (cong AllocState.next-heap-ref (Freed.f-al FD)) (KFREE m′ FD))
                            , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
      where
        θ = VRelated.v-θ V
        AC = at-call V
        open AtCall AC renaming (c to cc)
        open Once.LinCore.VFrame.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS)
        open Once.LinCore.VFrameKR.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR)
        OffE′ = λ L → OffE θ L es
        OffS′ = λ L → OffS θ L os
        OffR′ = λ L → OffR θ L r
        wE = wsz E
        wC = cellW (muLay LIST) (wsz (LF∙ LIST (μt LIST)))
        F  = sumFoldFun (idx κ∈) wE wC (c , s , hf)
        rx′ : ∀ h′ a m → IntW h′ → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fr F
            → RegEx s (argsOf hf h′ a) m
        rx′ h′ a m ih ia hm fs = rx s hf (fr F) h′ a m (fr2 F) sadd ih ia hm fs
        rint′ : ∀ h′ a → IntW h′ → IntW a → IntW (rAns s (argsOf hf h′ a))
        rint′ h′ a = rint s hf h′ a sadd
        fF : findFn Pv (e-fn g) ≡ just F
        fF = trans (cong (λ q → findFn Pv (e-fn q)) g-at) (fP ds′ LIST alg κ∈ sf)
        open Call s hf wE IntW F rx′ rint′ litW lit-out lit-kept ilit wC c g fF
               (sum-entry (idx κ∈) wE wC c s hf) (sum-head (idx κ∈) wE wC c s hf)
               (sum-cons (idx κ∈) wE wC c s hf IntW (fr F) rx′ rint′) (sum-end (idx κ∈) wE wC c s hf)
               (sum-nil (idx κ∈) wE wC c s hf litW) using (Answer; callRun)
        -- the arguments
        wsE = proj₁ argE
        LS = vv-lseg (proj₂ (proj₂ argV))
        xw = proj₁ LS
        gA : gets (VState.env σ) (aE ++ aV) ≡ just (wsE ++ xw ∷ [])
        gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE)) (trans (proj₁ (proj₂ argV)) (cong just (proj₁ (proj₂ LS))))
        eX′ : sets (λ _ → nothing) (upTo wE ++ wE ∷ []) (wsE ++ xw ∷ []) wE ≡ just xw
        eX′ = sets-last (λ _ → nothing) (upTo wE) wsE wE xw (trans (length-upTo wE) (sym (vv-len (proj₂ (proj₂ argE)))))
        eX : sets (λ _ → nothing) (VFun.params F) (wsE ++ xw ∷ []) wE ≡ just xw
        eX = subst (λ ps → sets (λ _ → nothing) ps (wsE ++ xw ∷ []) wE ≡ just xw) (sym (sum-params (idx κ∈) wE wC c s hf)) eX′
        is = map (place θ) (ids v)
        CL = cells-of h inj (top-le es v os r inv) (InvH.i-le1 inv) (proj₂ (proj₂ argV))
        CR = callRun (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
               (wsE ++ xw ∷ []) (heads v) is (Once.LinCore.VSumTr.add-nim fmt ans bw s sadd) gA eX (heads-int v) (proj₂ (proj₂ LS))
               CL (VRelated.v-run V)
        -- (D729) the frees mark only the cells, all below the counter
        KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
              → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
        KFREE m′ FD x le =
          trans (cong (λ a → AllocState.freed a x) (Freed.f-al FD))
                (Freed.f-M-miss FD x (Data.List.Relation.Unary.All.map
                   (λ lt e → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt le) (sym e)) (Cells.c-below CL)))
        SP = serials-place θ (ids v)
        OFF = off-top θ es v os r inv inj (ids v) (ids-all v)
        -- the answer: the image fold's value
        open Ans s sadd hf wE IntW (fr F) rx′ rint′ litW lit-int using (answer-exact)
        ANS : Answer (heads v) ≡ wordOf {int} x
        ANS = trans (cong Answer (heads-lit v))
                (trans (answer-exact c (elems v) (fold-bits bitsF bits hf c (elems v) (fold-ans sadd fR)))
                       (sym (w-int x)))
        σ′ : Mem → VState
        σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (wordOf {int} x)) m′ (VState.stack σ)
        REL : ∀ m′ → Freed (VState.vmem σ) m′ is → VRelated k r (es ∥ mbase x ∷ˢ os) n′ (σ′ m′)
        REL m′ FD = after x m′ n′ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                      (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)
        REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → VRelated.v-θ (REL m′ FD) ≡ θ
        REL-θ m′ FD = after-θ x m′ n′ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                        (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)
