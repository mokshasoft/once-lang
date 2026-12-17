-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.FoldCall (was `VStepSum`, T4b) — plan 0.159 R2b (D700): ★★ THE FOLD CALL, ON THE
-- MACHINE. At a related call of a recognised list fold (`monoidFold? ≡ just`),
-- held as the image's invariant says (`InvH`) with the placement injective
-- on the held ids (`Inj`), the machine runs the arm (`VCode.Arm.Monoid.Function.callRun`) to
-- the caller's next point, related there with the fold's value at the
-- result's name (`VCode.Sim.Step.CallPoint.after`).
--
-- The parts:
--   - the callee is the arm (`VCode.Lowering.FindFunction.find-prog`, `block-sum`);
--   - the arguments are the entry's words, then the list's word, at the
--     arm's last parameter (`VCode.Sim.Names.gets-++⁺`, `sets-last`);
--   - the list is a segment of live, distinct cells (`VCode.Arm.Monoid.Segment.vv-lseg`,
--     `cells-of`), framed off every other value (`VCode.Sim.TopOperandOwned.off-top`);
--   - the answer is the image fold's value (`VCode.Arm.Monoid.Answer.answer-exact`,
--     `VCode.Arm.Monoid.ImageValue.fold-ans`).
--
-- The target's facts (its add's register effect, the literals, an `Int`'s
-- word, the integer width agreeing with `fmt`) are one record, `MonoidArch`,
-- which each arch discharges. `MonoidArch` holds only the target's facts;
-- `IntW`/`rint`/`iw`/`ilit` are derived from them (D701).
-- Build time: `sum-call`'s step count is matched by pattern (`case CR of
-- λ where (N , …)`), not computed, so the two machine copies' `stepsS`
-- compare stuck on it: 59 s → 26 s (D701).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Integer.Base using (ℤ; +_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_; map; upTo)
open import Data.List.Properties using (length-upTo)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate)
import Data.List.Relation.Unary.All
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Once.Spec.Word using (module Width)
open import Once.CCC.Label using (e-fn)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Sim.Step.FoldCall
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Sig)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (monoidFold?; mfold)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; NAT; GenAt; at-head; at-lit)
open import Once.LinCore.Image.Machine fmt bw
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Run fmt ans bw using (Ret)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; _∥_; Slots; Stk; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mmu; minl; minr; mpair; mone; Id; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (FoldR; elems; nels; genV)
open import Once.LinCore.VCode.Arm.Monoid.ImageValue fmt ans bw using (fold-ans)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (IL; ids; nids)
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Arm.Monoid.OrderedFold using (rfold)
open import Once.LinCore.VCode.Arm.Monoid.WordOp using (wordMonoid)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Entry; unitLit; Gen; g-lit)
open import Once.LinCore.CoreOpt.Recognise.Table fmt using (isOp)
import Once.LinCore.VCode.Arm.Monoid.Op
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.Function
import Once.LinCore.VCode.Arm.Monoid.Answer
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.CallPoint
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Emit.RegisterSigop
import Once.LinCore.VCode.Arm.Monoid.Blocks
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Trace

-- (the arm's width is the frame semantics'; the image's is `fmt`'s: equal, the fold's value carries over)
fold-bits : ∀ o (b : ℕ) → b ≡ TargetNum.int-bits fmt → ∀ hf (c : ℤ) xs {r : ℕ}
          → Width.norm (TargetNum.int-bits fmt) (rfold (wordMonoid (TargetNum.int-bits fmt) o) hf (Width.fromℤ (TargetNum.int-bits fmt) c) xs) ≡ r
          → Width.norm b (rfold (wordMonoid b o) hf (Width.fromℤ b c) xs) ≡ r
fold-bits o _ refl hf c xs e = e

module SS {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          -- the whole program (a parameter: its term is large, and only the call's lookup reads it)
          (Pv : List (VFun ℕ))
          -- a recognised fold's name finds the arm in it: `VCode.Lowering.FindFunction.FB.find-fold`, with `Pv = VCode.Lowering.FindFunction.FB.Prog`
          (fP : ∀ {Γ′} (ds′ : Defs Γ′) F {E A} {pa : SrcPath} (alg : Tm Γ′ E (LF∙ F A) A)
                  (p : (bsig (just E) (μt F) A , kfold {at = pa} ds′ F alg) ∈ allK (univ ds f)) {r}
              → monoidFold? ds′ F alg ≡ just r
              → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr Pv (e-fn (nameOf (idx p)))
                ≡ just (Lowering.monoidFoldFun (univ ds f) (ProgramW.ncty ds f (univ ds f) refl) (idx p) (wsz E)
                          (cellW (muLay F) (wsz (LF∙ F (μt F)))) r)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty; blocks-all)
  open Lowering U ncty using (monoidFoldFun)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (VRelated; module VRelated; T₀; rdOf; heapOf; FrameKeep; fk)
  open Rel {FS} U wordOf using (W)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets; gets; run; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepsS; findFn)
  open Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns)
  open RegAns ldConst using (RegEx; rAns)
  open Once.LinCore.VCode.Arm.Monoid.Op fmt {FS} using (bitsF)
  open Width bitsF using (fromℤ)

  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (argsOf; genW; lseg-g; LSegG; Kept; Freed; module Freed; Cells; module Cells)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg; cells-of; ids-cnt; freed-frm; vv-nseg; ncells-of; nids-cnt)
  open Once.LinCore.VCode.Arm.Monoid.Function.C fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Call; litOf)
  open Once.LinCore.VCode.Arm.Monoid.Answer.A fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (lit; module Ans)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-++⁺; sets-last)
  open Once.LinCore.VCode.Sim.Step.CallPoint.SC fmt ans bw {FS} ds f ldConst fr wordOf using (AtCall; module AtCall; at-call; ow-int)
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (off-top; top-le)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; place; vbase)
  open Once.LinCore.VCode.Arm.Monoid.Blocks.SB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (sum-entry; sum-params; sum-head; sum-cons; sum-end; sum-nil)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr)

  ----------------------------------------------------------------------
  -- ★ THE TARGET'S FACTS the arm's run takes
  ----------------------------------------------------------------------
  -- an `Int` word (`VCode.Arm.Monoid.Op.IntW`): a literal at the `Int` fit
  IntW : W → Set
  IntW = Once.LinCore.VCode.Arm.Monoid.Op.IntW fmt {FS} ldConst

  -- the add keeps `Int` words, in either operand order (arch-free: `VCode.Arm.Monoid.Op.op-int`)
  rint : ∀ o (s : Sig) (hf : Bool) (h a : W) → isOp o s ≡ true → IntW h → IntW a → IntW (rAns s (argsOf hf h a))
  rint o s true  h a iso ih ia = Once.LinCore.VCode.Arm.Monoid.Op.op-int fmt {FS} ldConst o s iso ih ia
  rint o s false h a iso ih ia = Once.LinCore.VCode.Arm.Monoid.Op.op-int fmt {FS} ldConst o s iso ia ih

  record MonoidArch : Set₁ where
    field
      -- each table entry's register run (`VCode.Emit.RegisterResidue.regEx`: the arch's inline add, the buffer in the arm's frame)
      -- (D739) in a frame of the add's two buffer slots: at fewer the gate faults (`VCode.Apex.OwedInstance.Rx.rx2`)
      rx       : ∀ o (s : Sig) (hf : Bool) (fsF : ℕ) (h a : W) (m : Mem) → 2 ≤ fsF → isOp o s ≡ true → IntW h → IntW a
               → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fsF → RegEx s (argsOf hf h a) m
      -- every function's frame has them (the emission's `frOf`: `VCode.Apex.OwedInstance.Fr.frOf-2`)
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
    serials-place : ∀ (θ : Id → ℕ) js → Once.LinCore.VCode.Arm.Monoid.Loop.L.serials fmt ans bw {FS} U ncty wordOf ldConst fr Pv (map (place θ) js) ≡ map θ js
    serials-place θ []       = refl
    serials-place θ (j ∷ js) = cong (θ j ∷_) (serials-place θ js)

    ids-all : ∀ {b} (v : MV (IL b)) → All (λ j → 1 ≤ cnt v j) (ids v)
    ids-all v = tabulate (λ m → ids-cnt v m)

  module _ (A : MonoidArch) where
    open MonoidArch A

    -- an element's operand word (`genW`), from the element's word: an `Int` word, the operand's
    gen-int : ∀ {g b} → GenAt g b → ∀ (h : ⟦ b ⟧b) → IntW (genW g (litOf litW g) (wordOf {b} h))
    gen-int at-head      h = iw h
    gen-int (at-lit {k}) h = ilit k

    gen-lit : ∀ {g b} (G : GenAt g b) (h : ⟦ b ⟧b) → genW g (litOf litW g) (wordOf {b} h) ≡ lit (genV G h)
    gen-lit at-head      h = w-int h
    gen-lit (at-lit {k}) h = trans (lit-int k) (cong (λ w → lit (Width.fromℤ w k)) bits)

    heads-int : ∀ {g b} → GenAt g b → ∀ (v : MV (μt (LIST b))) → All IntW (map (genW g (litOf litW g)) (heads v))
    heads-int G (mmu i (minl mone))                = []
    heads-int G (mmu i (minr (mpair (mbase h) t))) = gen-int G h ∷ heads-int G t

    heads-lit : ∀ {g b} (G : GenAt g b) (v : MV (μt (LIST b))) → map (genW g (litOf litW g)) (heads v) ≡ map lit (map (genV G) (elems v))
    heads-lit G (mmu i (minl mone))                = refl
    heads-lit G (mmu i (minr (mpair (mbase h) t))) = cong₂ _∷_ (gen-lit G h) (heads-lit G t)

    -- the operand words of elements' words: `Int` words, the elements' operands
    srcs-int : ∀ {g b} → GenAt g b → ∀ (xs : List ⟦ b ⟧b) → All IntW (map (genW g (litOf litW g)) (map (wordOf {b}) xs))
    srcs-int G []       = []
    srcs-int G (h ∷ xs) = gen-int G h ∷ srcs-int G xs

    srcs-lit : ∀ {g b} (G : GenAt g b) (xs : List ⟦ b ⟧b) → map (genW g (litOf litW g)) (map (wordOf {b}) xs) ≡ map lit (map (genV G) xs)
    srcs-lit G []       = refl
    srcs-lit G (h ∷ xs) = cong₂ _∷_ (gen-lit G h) (srcs-lit G xs)

    -- ★ (D798) WHAT THE CALL READS of the owned operand `v`'s words `ws`: one word heading a segment of operand
    -- sources `hs` through the cells of the nodes `nodes`, as the operand reads it; the operands `Int` words,
    -- the image fold's elements `xs`; each node held (`counted`), and the nodes' cells, of the width `wC`,
    -- what the arm frees, when the heap holds each at most once
    record OChain (θ : Id → ℕ) (rd : HeapLocation → Maybe W) (al : AllocState) {T} (v : MV T) (ws : List W) (g₀ : Gen) {b} (G : GenAt g₀ b)
                  (xs : List ⟦ b ⟧b) (wC : ℕ) : Set where
      field
        xw      : W
        split   : ws ≡ xw ∷ []
        hs      : List W
        nodes   : List Id
        seg     : LSegG g₀ rd xw hs (map (place θ) nodes)
        ints    : All IntW (map (genW g₀ (litOf litW g₀)) hs)
        lits    : map (genW g₀ (litOf litW g₀)) hs ≡ map lit (map (genV G) xs)
        counted : All (λ j → 1 ≤ cnt v j) nodes
        cells   : ∀ (Lv : Id → ℕ) → (∀ i j → 1 ≤ Lv i → 1 ≤ Lv j → 1 ≤ θ i → θ i ≡ θ j → i ≡ j)
                → (∀ i → cnt v i ≤ Lv i) → (∀ i → Lv i ≤ 1) → Cells wC al (map (place θ) nodes)

    -- ★★ THE FOLD CALL, at any layer: from the related call point to the related next point, the fold's value bound
    own-call : ∀ {Γ′} {ds′ : Defs Γ′} {F E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ F (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt F)} {os : Stk S} {n σ h} {c g₀ s hf} {x : ⟦ int ⟧b} {b} {xs : List ⟦ b ⟧b}
             → (V : VRelated (call (kfold {at = pa} ds′ F alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
             → monoidFold? ds′ F alg ≡ just (mfold c g₀ s hf) → ∀ o → isOp o s ≡ true → (G : GenAt g₀ b)
             → FoldR g₀ s hf c xs x
             → (∀ {θ rd al ws} → VV (θ , rd , al) v ws → OChain θ rd al v ws g₀ G xs (cellW (muLay F) (wsz (LF∙ F (μt F)))))
             → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                 × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                 × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                 × FrameKeep σ σ′
                 -- (D744) the residue along the call
                 × Tr N σ
    own-call {ds′ = ds′} {F = F′} {E = E} {alg = alg} {k = k} {r = r} {es = es} {v = v} {os = os} {σ = σ} {h = h} {c} {g₀} {s} {hf} {x} {xs = xs}
             V inv inj sf o iso G fR chain n′ =
      -- (the count bound by the pattern: the two machine copies' `stepsS` then compare stuck on it)
      case CR of λ where
        (N , m′ , RUN , FD , T) → N , σ′ m′
                            , trans (cong (λ cd → stepsS Pv N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) at-code)
                                    (trans RUN (cong (λ w → vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc w) m′ (VState.stack σ)) ANS))
                            , (REL m′ FD , REL-θ m′ FD) , Freed.f-log FD
                            , (fk (cong AllocState.frame-slots (Freed.f-al FD)) (cong savedOf (Freed.f-al FD)) refl refl (cong AllocState.next-heap-ref (Freed.f-al FD)) (KFREE m′ FD))
                            , subst (λ cd → Tr N (vstate (VState.frame σ) (VState.blocks σ) cd (VState.env σ) (VState.vmem σ) (VState.stack σ))) (sym at-code) T
      where
        θ = VRelated.v-θ V
        AC = at-call ow-int refl refl V
        open AtCall AC renaming (c to cc)
        open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (OffE; OffS)
        open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (OffR)
        OffE′ = λ L → OffE θ L es
        OffS′ = λ L → OffS θ L os
        OffR′ = λ L → OffR θ L r
        wE = wsz E
        wC = cellW (muLay F′) (wsz (LF∙ F′ (μt F′)))
        F  = monoidFoldFun (idx κ∈) wE wC (mfold c g₀ s hf)
        rx′ : ∀ h′ a m → IntW h′ → IntW a → LocState.halted (Mem.loc m) ≡ false → AllocState.frame-slots (Mem.alloc m) ≡ fr F
            → RegEx s (argsOf hf h′ a) m
        rx′ h′ a m ih ia hm fs = rx o s hf (fr F) h′ a m (fr2 F) iso ih ia hm fs
        rint′ : ∀ h′ a → IntW h′ → IntW a → IntW (rAns s (argsOf hf h′ a))
        rint′ h′ a = rint o s hf h′ a iso
        fF : findFn Pv (e-fn g) ≡ just F
        fF = trans (cong (λ q → findFn Pv (e-fn q)) g-at) (fP ds′ F′ alg κ∈ sf)
        open Call s hf wE (unitLit o) g₀ IntW F rx′ rint′ litW lit-out lit-kept ilit wC c g fF
               (sum-entry (idx κ∈) wE wC c g₀ s o hf) (sum-head (idx κ∈) wE wC c g₀ s hf)
               (sum-cons (idx κ∈) wE wC c g₀ s hf (litOf litW g₀) IntW (fr F) rx′ rint′) (sum-end (idx κ∈) wE wC c g₀ s hf)
               (sum-nil o (idx κ∈) wE wC c g₀ s hf litW) using (Answer; callRun)
        -- the arguments
        wsE = proj₁ argE
        CH = chain (proj₂ (proj₂ argV))
        xw = OChain.xw CH
        gA : gets (VState.env σ) (aE ++ aV) ≡ just (wsE ++ xw ∷ [])
        gA = gets-++⁺ (VState.env σ) aE aV (proj₁ (proj₂ argE)) (trans (proj₁ (proj₂ argV)) (cong just (OChain.split CH)))
        eX′ : sets (λ _ → nothing) (upTo wE ++ wE ∷ []) (wsE ++ xw ∷ []) wE ≡ just xw
        eX′ = sets-last (λ _ → nothing) (upTo wE) wsE wE xw (trans (length-upTo wE) (sym (vv-len (proj₂ (proj₂ argE)))))
        eX : sets (λ _ → nothing) (VFun.params F) (wsE ++ xw ∷ []) wE ≡ just xw
        eX = subst (λ ps → sets (λ _ → nothing) ps (wsE ++ xw ∷ []) wE ≡ just xw) (sym (sum-params (idx κ∈) wE wC c g₀ s hf)) eX′
        is = map (place θ) (OChain.nodes CH)
        CL = OChain.cells CH h inj (top-le es v os r inv) (InvH.i-le1 inv)
        CR = callRun (VState.frame σ) (VState.blocks σ) cK (VState.stack σ) (VState.env σ) (VState.vmem σ) (aE ++ aV) cc
               (wsE ++ xw ∷ []) (OChain.hs CH) is (Once.LinCore.VCode.Arm.Monoid.Op.op-nim fmt {FS} o s iso) gA eX (OChain.ints CH) (OChain.seg CH)
               CL (VRelated.v-run V)
        -- (D729) the frees mark only the cells, all below the counter
        KFREE : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → ∀ x → AllocState.next-heap-ref (Mem.alloc (VState.vmem σ)) Data.Nat.≤ x
              → AllocState.freed (Mem.alloc m′) x ≡ AllocState.freed (Mem.alloc (VState.vmem σ)) x
        KFREE m′ FD x le =
          trans (cong (λ a → AllocState.freed a x) (Freed.f-al FD))
                (Freed.f-M-miss FD x (Data.List.Relation.Unary.All.map
                   (λ lt e → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt le) (sym e)) (Cells.c-below CL)))
        SP = serials-place θ (OChain.nodes CH)
        OFF = off-top θ es v os r inv inj (OChain.nodes CH) (OChain.counted CH)
        -- the answer: the image fold's value
        open Ans o s iso hf wE g₀ (litOf litW g₀) IntW (fr F) rx′ rint′ litW lit-int using (answer-exact)
        ANS : Answer (map (genW g₀ (litOf litW g₀)) (OChain.hs CH)) ≡ wordOf {int} x
        ANS = trans (cong Answer (OChain.lits CH))
                (trans (answer-exact c (map (genV G) xs) (fold-bits o bitsF bits hf c (map (genV G) xs) (fold-ans {o} iso G fR)))
                       (sym (w-int x)))
        σ′ : Mem → VState
        σ′ m′ = vstate (VState.frame σ) (VState.blocks σ) cK (set (VState.env σ) cc (wordOf {int} x)) m′ (VState.stack σ)
        REL : ∀ m′ → Freed (VState.vmem σ) m′ is → VRelated k r (es ∥ mbase x ∷ˢ os) n′ (σ′ m′)
        REL m′ FD = after (mbase x) (wordOf {int} x) vbase m′ n′ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                      (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)
        REL-θ : ∀ m′ (FD : Freed (VState.vmem σ) m′ is) → VRelated.v-θ (REL m′ FD) ≡ θ
        REL-θ m′ FD = after-θ (mbase x) (wordOf {int} x) vbase m′ n′ (freed-frm FD) (subst OffE′ (sym SP) (proj₁ OFF)) (subst OffS′ (sym SP) (proj₁ (proj₂ OFF)))
                        (subst OffR′ (sym SP) (proj₂ (proj₂ OFF))) (Freed.f-hlt FD)

    -- ★★ A LIST'S: its heads, its cons cells
    sum-call : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′ b} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ (LIST b) (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt (LIST b))} {os : Stk S} {n σ h} {c g₀ s hf} {x : ⟦ int ⟧b}
             → (V : VRelated (call (kfold {at = pa} ds′ (LIST b) alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
             → monoidFold? ds′ (LIST b) alg ≡ just (mfold c g₀ s hf) → ∀ o → isOp o s ≡ true → (G : GenAt g₀ b)
             → FoldR g₀ s hf c (elems v) x
             → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                 × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                 × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                 × FrameKeep σ σ′
                 × Tr N σ
    sum-call {b = b} {v = v} {g₀ = g₀} V inv inj sf o iso G fR = own-call V inv inj sf o iso G fR ch
      where
        ch : ∀ {θ rd al ws} → VV (θ , rd , al) v ws → OChain θ rd al v ws g₀ G (elems v) (cellW (muLay (LIST b)) (wsz (LF∙ (LIST b) (μt (LIST b)))))
        ch {θ} vv = let (xw , e , ls) = vv-lseg vv in record
          { xw = xw ; split = e ; hs = heads v ; nodes = ids v
          ; seg = lseg-g g₀ (heads v) (map (place θ) (ids v)) ls
          ; ints = heads-int G v ; lits = heads-lit G v ; counted = ids-all v
          ; cells = λ Lv inj′ cv l1 → cells-of Lv inj′ cv l1 vv }

    -- ★★ (D798) A COUNTER'S: the words of its operands, the literal once per successor; its successor cells
    nat-call : ∀ {Γ′} {ds′ : Defs Γ′} {E Es S U′} {pa : SrcPath} {alg : Tm Γ′ E (LF∙ NAT (Bt int)) (Bt int)}
                 {k : Codeᴵ (E ∷ Es ∣ Bt int ∷ S) U′} {r : Ret U′ T₀}
                 {es : Slots (E ∷ Es)} {v : MV (μt NAT)} {os : Stk S} {n σ h} {c kl s hf} {x : ⟦ int ⟧b}
             → (V : VRelated (call (kfold {at = pa} ds′ NAT alg) ⨾ k) r (es ∥ v ∷ˢ os) n σ)
             → InvH (es ∥ (v ∷ˢ os)) r n h → Inj (VRelated.v-θ V) h
             → monoidFold? ds′ NAT alg ≡ just (mfold c (g-lit kl) s hf) → ∀ o → isOp o s ≡ true
             → FoldR (g-lit kl) s hf c (nels kl v) x
             → ∀ n′ → Σ ℕ λ N → Σ VState λ σ′ → stepsS Pv N σ ≡ σ′
                 × Σ (VRelated k r (es ∥ mbase x ∷ˢ os) n′ σ′) (λ W → VRelated.v-θ W ≡ VRelated.v-θ V)
                 × LocState.ev-log (Mem.loc (VState.vmem σ′)) ≡ LocState.ev-log (Mem.loc (VState.vmem σ))
                 × FrameKeep σ σ′
                 × Tr N σ
    nat-call {v = v} {kl = kl} V inv inj sf o iso fR = own-call V inv inj sf o iso (at-lit {kl} {int}) fR ch
      where
        ch : ∀ {θ rd al ws} → VV (θ , rd , al) v ws → OChain θ rd al v ws (g-lit kl) (at-lit {kl} {int}) (nels kl v) (cellW (muLay NAT) (wsz (LF∙ NAT (μt NAT))))
        ch {θ} vv = let (xw , e , ls) = vv-nseg {k = kl} vv in record
          { xw = xw ; split = e ; hs = map (wordOf {int}) (nels kl v) ; nodes = nids v
          ; seg = ls ; ints = srcs-int at-lit (nels kl v) ; lits = srcs-lit at-lit (nels kl v)
          ; counted = tabulate (λ m → nids-cnt v m)
          ; cells = λ Lv inj′ cv l1 → ncells-of Lv inj′ cv l1 vv }
