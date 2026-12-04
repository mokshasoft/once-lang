-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitStepSim — plan 0.159 R4 (g) (D582): ★ THE STEP,
-- ASSEMBLED. Every VCode step is related (`EmitAssemble`, D576–D581); here
-- one step of any related state: a stopped pair stays (both halted), a
-- running one steps by its code's form through its case. What each case
-- assumes is one type over the running state (`Hyp`), so the obligations
-- are a single field (`∀ L → Hyp L`), discharged later from the layout and
-- the checker (R3b) and from the run's invariants.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s; _<ᵇ_; _⊔_; _∸_)
import Data.Bool
import Once.LinCore.VEmit
import Once.LinCore.VAlloc
import Once.LinCore.VCheck
import Once.LinCore.VPlaced
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; length)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Data.Maybe using (just)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open import Once.CCC.Label using (e-fn; e-thunk)
open import Once.Memory.HeapAddress using (offsetHL)
import Data.Nat
import Data.Nat.Properties

module Once.LinCore.EmitStepSim (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open Once.LinCore.VPlaced fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

open import Once.LinCore.VCode fmt using (module VFun; VFun; VIns; VCode; VBlock; module VBlock; module Step; module Machine; _⨾_; jmp; brt; ret; leave;
                                          vmov; vld; vaddr; valloc; vfree; vlit; vtag; vcode; vnz; vst; vop; vcall; vcallc)
open import Once.LinCore.LayerSim fmt ans bw using (vctrl; ctrlC; Obs; locOf)
open import Once.LinCore.EmitLit fmt using (module Rel)
open import Once.LinCore.EmitStep fmt ans bw using (StepSim)
open import Once.LinCore.Core fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.EmitAssemble fmt using (module Assemble; module AssembleSt; module AssembleOp; module AssembleJmp;
                                                 module AssembleBrt; module AssembleRet; module AssembleCall; module RunFrames)
open import Once.LinCore.EmitCall fmt using (module Calls)
open import Once.LinCore.EmitStop fmt using (module Stopped)

module Steps {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (image : AbstractTrace) where
  open FlatMachine {FS} using (FlatState; module FlatState)
  open FlatStepsAPI {FS} using (FlatSteps; [])
  open FlatEventTrace {FS} using (chain-ctrls)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; kind)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; blockAt; Susp; module Susp)
  open Calls {FS} ldConst fr k image using (FunP; module FunP; module Top; chain-inv)
  open Stopped {FS} ldConst using (Stop; module Stop)
  open Rel {FS} ldConst using (module MemRel)
  open Assemble {FS} ldConst fr VP k image
  open AssembleSt {FS} ldConst fr VP k image using (step-vst)
  open AssembleOp {FS} ldConst fr VP k image using (step-vop; module CVS)
  open AssembleJmp {FS} ldConst fr VP k image using (step-jmp; module CJm)
  open AssembleBrt {FS} ldConst fr VP k image using (step-brt; step-leave; module CB)
  open AssembleRet {FS} ldConst fr VP k image using (step-ret)
  open AssembleCall {FS} ldConst fr VP k image using (step-vcall; step-vcallc; Cross; module CC)

  -- what a step from a related state gives
  Out : VState → FlatState → Set
  Out σ fs = Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
             → Rel (stepS VP σ) fs′ × vctrl {FS} ldConst fr σ ≤ chain-ctrls ch

  ----------------------------------------------------------------------
  -- ★ what each case assumes, over the running state
  ----------------------------------------------------------------------

  HypI : FunP → VIns ℕ → VCode ℕ → Env → Mem → FlatState → Set
  HypI P (vop s as rs)      c e m fs = length as + length rs ≤ FunP.B P
                                     × CVS.ArgOK P (Sig.sA s) (kind (SigOpInfo.baseA (Sig.info s))) as
                                     × CVS.AnsOK P (Sig.sB s) (kind (SigOpInfo.conB (Sig.info s))) (length as) rs
                                     × (∀ {ws} → gets e as ≡ just ws → CVS.AnsEx P s ws m)
  HypI P (vcall fn as rs)   c e m fs = length as ≤ FunP.B P × Cross P c rs × (∀ {ws} → gets e as ≡ just ws → CC.Callee P (e-fn fn) ws)
  HypI P (vcallc x w as rs) c e m fs =
    Σ _ λ hl → Σ _ λ ℓ → e x ≡ just (SV-Ptr (AtDynamic hl)) × 1 ≤ w
    × LocState.heapMem (FlatState.floc fs) (offsetHL hl w) ≡ just (SV-Code ℓ)
    × ExecFinal.in-block? {FS} (AllocState.block-size (FlatState.falloc fs)) (AtDynamic (offsetHL hl (w Data.Nat.∸ 1))) ≡ true
    × length as ≤ FunP.B P × Cross P c rs × (∀ {ws} → gets e as ≡ just ws → CC.Callee P (e-thunk ℓ) ws)
  {-# CATCHALL #-}
  HypI P i                  c e m fs = ⊤

  Hyp : ∀ {σ fs} → Live σ fs → Set
  Hyp {vstate frm bl (i ⨾ c) e m st} {fs} L = HypI (Live.P L) i c e m fs
  Hyp {vstate frm bl (jmp l as) e m st} {fs} L =
    Σ _ λ b → blockAt bl l ≡ just b × CJm.BlockAt (Live.P L) l b × length as ≡ length (VBlock.params b) × length as ≤ FunP.B (Live.P L)
  Hyp {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} {fs} L =
    FlatMachine.find-label {FS} image (CE.lab (Live.P L) (CJ.Run.lab {Live.P L} (Live.run L)))
      ≡ just (suc (suc (FlatState.fpc fs + length (CB.pre (Live.P L) t))) + length (CE.jumpTo (Live.P L) (FunP.ps (Live.P L)) l₁ a₁))
    × CB.Arm (Live.P L) bl e l₀ a₀ × CB.Arm (Live.P L) bl e l₁ a₁ × 0 < FunP.B (Live.P L)
  Hyp {vstate frm bl (ret xs) e m []} L = ⊥
  Hyp {vstate frm bl (ret xs) e m (sp ∷ st)} L = length (Susp.sres sp) ≡ length xs × length xs ≤ FunP.B (Top.P (chain-inv (Live.frames L)))
  Hyp {vstate frm bl leave e m st} L = ⊤

  ----------------------------------------------------------------------
  -- ★ the step, by the code's form
  ----------------------------------------------------------------------

  private
    vm : ∀ {σ fs} (L : Live σ fs) → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false
    vm L = CJ.vm-runs (Live.P L) (Live.run L)

    vc-le : ∀ {σ} n → LocState.halted (Mem.loc (VState.vmem σ)) ≡ false → ctrlC {FS} ldConst fr (VState.code σ) ≤ n
          → vctrl {FS} ldConst fr σ ≤ n
    vc-le {σ} n h le = subst (λ b → (if b then 0 else ctrlC {FS} ldConst fr (VState.code σ)) ≤ n) (sym h) le

    ite : ∀ {b} {x y : VState} → b ≡ true → (if b then x else y) ≡ x
    ite refl = refl

  -- a straight step's end; a control step's
  wrap0 : ∀ {σ fs fs′ M} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 0 → (ch : FlatSteps image M fs fs′)
        → Rel (stepS VP σ) fs′ → Out σ fs
  wrap0 {σ} L z ch r = _ , _ , ch , r , vc-le {σ} _ (vm {σ} L) (subst (_≤ _) (sym z) z≤n)

  wrap1 : ∀ {σ fs} (L : Live σ fs) → ctrlC {FS} ldConst fr (VState.code σ) ≡ 1
        → (Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch → Rel (stepS VP σ) fs′ × 1 ≤ chain-ctrls ch) → Out σ fs
  wrap1 {σ} L o (M , fs′ , ch , r , le) = M , fs′ , ch , r , vc-le {σ} _ (vm {σ} L) (subst (_≤ _) (sym o) le)

  module _ (lc : LitC) where
    private
      syn : ∀ {i c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → CF.SynI (Live.P L) i
          → (∀ d s → ¬ i ≡ vnz d s) → ctrlC {FS} ldConst fr (i ⨾ c) ≡ 0 → Out (vstate frm bl (i ⨾ c) e m st) fs
      syn L sy nnz z = let r = step-syn lc L sy nnz in wrap0 L z (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))

    stepIns : ∀ i {c frm bl e m st fs} (L : Live (vstate frm bl (i ⨾ c) e m st) fs) → HypI (Live.P L) i c e m fs
            → Out (vstate frm bl (i ⨾ c) e m st) fs
    stepIns (vmov d s)    L _ = syn L (CF.s-mov {Live.P L} d s) (λ _ _ ()) refl
    stepIns (vld d p j)   L _ = syn L (CF.s-ld {Live.P L} d p j) (λ _ _ ()) refl
    stepIns (vaddr d p j) L _ = syn L (CF.s-addr {Live.P L} d p j) (λ _ _ ()) refl
    stepIns (valloc d j)  L _ = syn L (CF.s-alloc {Live.P L} d j) (λ _ _ ()) refl
    stepIns (vfree p j)   L _ = syn L (CF.s-free {Live.P L} p j) (λ _ _ ()) refl
    stepIns (vlit d v)    L _ = syn L (CF.s-lit {Live.P L} d v) (λ _ _ ()) refl
    stepIns (vtag d t)    L _ = syn L (CF.s-tag {Live.P L} d t) (λ _ _ ()) refl
    stepIns (vcode d ℓ)   L _ = syn L (CF.s-code {Live.P L} d ℓ) (λ _ _ ()) refl
    stepIns (vnz d s)     L _ = let r = step-vnz lc L in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))
    stepIns (vst p j s)   L _ = let r = step-vst lc L in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))
    stepIns (vop s as rs) L (vb , aok , nok , ex) = let r = step-vop L vb aok nok ex in wrap0 L refl (proj₁ (proj₂ r)) (proj₂ (proj₂ (proj₂ r)))
    stepIns (vcall fn as rs) L (la , xc , ce) = wrap1 L refl (step-vcall L la xc ce)
    stepIns (vcallc x w as rs) L (hl , ℓ , ex , w1 , cw , ib , la , xc , ce) = wrap1 L refl (step-vcallc L ex w1 cw ib la xc ce)

    -- ★ a running state's step, its case's assumptions given
    stepLive : ∀ {σ fs} (L : Live σ fs) → Hyp L → Out σ fs
    stepLive {vstate frm bl (i ⨾ c) e m st} L H = stepIns i L H
    stepLive {vstate frm bl (jmp l as) e m st} L (b , bq , BA , lp , lb) = wrap1 L refl (step-jmp L bq BA lp lb)
    stepLive {vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st} L (fl , A₀ , A₁ , bp) = wrap1 L refl (step-brt L fl A₀ A₁ bp)
    stepLive {vstate frm bl (ret xs) e m []} L ()
    stepLive {vstate frm bl (ret xs) e m (sp ∷ st)} L (lr , lB) = wrap1 L refl (step-ret L lr lB)
    stepLive {vstate frm bl leave e m st} L _ = wrap1 L refl (step-leave L)

  -- ★ a stopped pair stays
  stepStop : ∀ {σ fs} → Stop (VState.vmem σ) fs → Out σ fs
  stepStop {σ} {fs} S =
    0 , fs , [] , subst (λ σ₀ → Rel σ₀ fs) (sym (ite {x = σ} (Stop.v-halted S))) (inj₂ S)
    , subst (λ b → (if b then 0 else ctrlC {FS} ldConst fr (VState.code σ)) ≤ 0) (sym (Stop.v-halted S)) z≤n

  -- ★★ THE STEP: any related state, the obligations given
  stepRel : LitC → (∀ {σ fs} (L : Live σ fs) → Hyp L) → ∀ {σ fs} → Rel σ fs → Out σ fs
  stepRel lc ob (inj₁ L) = stepLive lc L (ob L)
  stepRel lc ob (inj₂ S) = stepStop S

  ----------------------------------------------------------------------
  -- ★ related states show the same: halted, how it ended, the events
  ----------------------------------------------------------------------

  private
    tri : ∀ {A B C : Set} {a a′ : A} {b b′ : B} {c c′ : C} → a ≡ a′ → b ≡ b′ → c ≡ c′ → (a , b , c) ≡ (a′ , b′ , c′)
    tri refl refl refl = refl

  obsRel : ∀ {σ fs} → Rel σ fs → Obs {FS} ldConst fr (FlatState.floc fs) ≡ Obs {FS} ldConst fr (locOf {FS} ldConst fr σ)
  obsRel (inj₁ L) = tri (sym (MemRel.hlt-eq R)) (sym (cong₂ _,_ (MemRel.lft-eq R) (MemRel.flt-eq R))) (sym (MemRel.log-eq R))
    where R = CJ.Run.rel {Live.P L} (Live.run L)
  obsRel (inj₂ S) = tri (trans (Stop.f-halted S) (sym (Stop.v-halted S))) (sym (Stop.end-eq S)) (sym (Stop.log-eq S))

  ----------------------------------------------------------------------
  -- ★★ THE STEP SIMULATION: from the start's facts, the first state related, and the obligations
  ----------------------------------------------------------------------

  stepSim : ∀ {v₀ fs₀ fs₁} → LitC → (∀ {σ fs} (L : Live σ fs) → Hyp L)
          → ending (FlatState.floc fs₀) ≡ (false , false) → LocState.ev-log (FlatState.floc fs₀) ≡ []
          → FlatSteps image 1 fs₀ fs₁ → Rel v₀ fs₁
          → StepSim {FS} ldConst fr VP v₀ image fs₀
  stepSim {fs₁ = fs₁} lc ob se sl fst ini = record
    { R = Rel ; start-ending = se ; start-log = sl ; fs₁ = fs₁ ; first = fst ; init = ini
    ; obs = obsRel ; step = stepRel lc ob }

  ----------------------------------------------------------------------
  -- ★★ (D584) a function's layout facts, from VEmit's layout (the clamped colours)
  ----------------------------------------------------------------------

  open Once.LinCore.VEmit.Emit fmt ldConst k using (bufOf; frOf; colOf; module InFun)
  open Once.LinCore.VCheck fmt using (allocV)

  private
    t-true : ∀ {x} → Data.Bool.T x → x ≡ true
    t-true {true} _ = refl

    ltb : ∀ {a b} → (a <ᵇ b) ≡ true → a < b
    ltb {a} {b} e = Data.Nat.Properties.<ᵇ⇒< a b (subst Data.Bool.T (sym e) tt)

    btl : ∀ {a b} → a < b → (a <ᵇ b) ≡ true
    btl {a} {b} lt = t-true (Data.Nat.Properties.<⇒<ᵇ lt)

    -- a clamped colour, when a slot: inside the reserved slots (the clamped `0` a slot only with no registers)
    zero-slot : ∀ k′ m → (0 <ᵇ k′) ≡ false → 0 < m ⊔ (1 ∸ k′)
    zero-slot zero    m e = Data.Nat.Properties.≤-trans (s≤s z≤n) (Data.Nat.Properties.m≤n⊔m m 1)
    zero-slot (suc _) m ()

    clamp-< : ∀ k′ c m → ((if c <ᵇ m then c else 0) <ᵇ k′) ≡ false → (if c <ᵇ m then c else 0) < m ⊔ (1 ∸ k′)
    clamp-< k′ c m = go (c <ᵇ m) refl
      where
        go : ∀ x → (c <ᵇ m) ≡ x → ((if x then c else 0) <ᵇ k′) ≡ false → (if x then c else 0) < m ⊔ (1 ∸ k′)
        go true  e _ = Data.Nat.Properties.≤-trans (ltb e) (Data.Nat.Properties.m≤m⊔n m (1 ∸ k′))
        go false e q = zero-slot k′ m q

  -- ★ the running function's parameters, from its layout (the target's registers no more than its own)
  funP : (k Data.Nat.≤ FrameSemantics.fs-gp FS) → VFun ℕ → FunP
  funP kg f = record
    { B = bufOf f ; fb = frOf f ; FR = frOf f ; owner = VFun.name f ; col = colOf f
    ; LI = Once.LinCore.VAlloc.lookupL fmt (Once.LinCore.VAlloc.livesF fmt f) ; Pm = Once.LinCore.VAlloc.paramsOf fmt (VFun.blocks f)
    ; ps = InFun.paramsAt (VFun.name f) (bufOf f) (frOf f) (colOf f) (VFun.blocks f)
    ; gpfit = λ n q → btl (Data.Nat.Properties.<-≤-trans (ltb q) kg)
    ; slfit = λ n q → btl (s≤s (Data.Nat.Properties.+-monoʳ-< (bufOf f) (clamp-< k (proj₁ (allocV k f) n) (proj₂ (allocV k f)) q)))
    ; bufit = λ j lt → btl (Data.Nat.Properties.≤-trans lt (Data.Nat.Properties.m≤m+n (suc (bufOf f)) (proj₂ (allocV k f) ⊔ (1 ∸ k))))
    ; fbfr = refl }

  ----------------------------------------------------------------------
  -- ★★ (D585) the buffer's size over a function's code: a suffix's no larger
  ----------------------------------------------------------------------

  open Once.LinCore.VEmit.Emit fmt ldConst k using (sizeC; sizeF; bufI)

  buf-suffix : ∀ {c c₀} → Suffix c c₀ → proj₂ (sizeC c) ≤ proj₂ (sizeC c₀)
  buf-suffix here                = Data.Nat.Properties.≤-refl
  buf-suffix (there {i} {c} sfx) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (bufI i) (proj₂ (sizeC c))) (buf-suffix sfx)

  buf-head : ∀ i c → bufI i ≤ proj₂ (sizeC (i ⨾ c))
  buf-head i c = Data.Nat.Properties.m≤m⊔n (bufI i) (proj₂ (sizeC c))

  -- the function's buffer: past its entry's, every block's
  open Once.LinCore.VEmit.Emit fmt ldConst k using (sizeBs)

  bs-acc : ∀ bs acc → proj₂ acc ≤ proj₂ (sizeBs bs acc)
  bs-acc []       acc = Data.Nat.Properties.≤-refl
  bs-acc (b ∷ bs) acc = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VBlock.params b) ⊔ proj₂ (sizeC (VBlock.body b))) (proj₂ acc))
                          (bs-acc bs _)

  bs-block : ∀ {b} bs acc → BlockIn b bs → proj₂ (sizeC (VBlock.body b)) ≤ proj₂ (sizeBs bs acc)
  bs-block {b} (b ∷ bs) acc bhere =
    Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VBlock.params b)) (proj₂ (sizeC (VBlock.body b))))
                                                              (Data.Nat.Properties.m≤m⊔n _ (proj₂ acc)))
      (bs-acc bs _)
  bs-block (b′ ∷ bs) acc (bthere bi) = bs-block bs _ bi

  entry-buf : ∀ f → proj₂ (sizeC (VFun.entry f)) ≤ bufOf f
  entry-buf f = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VFun.params f)) _)
                  (Data.Nat.Properties.≤-trans (bs-acc (VFun.blocks f) _) (Data.Nat.Properties.m≤n⊔m 1 (proj₂ (sizeF f))))

  block-buf : ∀ f {b} → BlockIn b (VFun.blocks f) → proj₂ (sizeC (VBlock.body b)) ≤ bufOf f
  block-buf f bi = Data.Nat.Properties.≤-trans (bs-block (VFun.blocks f) _ bi) (Data.Nat.Properties.m≤n⊔m 1 (proj₂ (sizeF f)))

  -- the buffer is at least one word
  buf-pos : ∀ f → 0 < bufOf f
  buf-pos f = Data.Nat.Properties.m≤m⊔n 1 (proj₂ (sizeF f))

  -- ★ (D586) a placed code's buffer needs: within its function's buffer
  code-buf : ∀ F {c} → Pos F c → proj₂ (sizeC c) ≤ bufOf F
  code-buf F (inj₁ s)            = Data.Nat.Properties.≤-trans (buf-suffix s) (entry-buf F)
  code-buf F (inj₂ (b , bi , s)) = Data.Nat.Properties.≤-trans (buf-suffix s) (block-buf F bi)

  ins-buf : ∀ F {i c} → Pos F (i ⨾ c) → bufI i ≤ bufOf F
  ins-buf F {i} {c} p = Data.Nat.Properties.≤-trans (buf-head i c) (code-buf F p)
