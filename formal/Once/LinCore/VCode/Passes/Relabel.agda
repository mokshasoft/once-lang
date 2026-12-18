-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Relabel — plan 0.159 P1, the pass layer: ★ A PASS THAT ONLY RELABELS BLOCKS RUNS STEP FOR
-- STEP.
--
-- `Relabels φ`: a map of functions that keeps each function's name and parameters, and moves its blocks by a label map
-- `ρ g` (its entry and every block's body relabelled by `Simplify.relK`; the block at `ρ g l` is block `l`'s, relabelled;
-- its returns kept). `Order` is one (a permutation of the blocks), and so is the part of `Simplify` that drops
-- the blocks the entry does not reach.
--
-- `relabel-sim`: the program `map φ P` runs as `P` does, step for step (`K = 0`, `at N = N`): a state of `P` and one of
-- `map φ P` are related when their memory, environment, frame and stack depth are the same and every code and block list
-- is the relabelling of the other's (`StR`); a step keeps the relation (`step-r`), so the observables, the control steps
-- and the residue's trace are the same.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
open import Data.Nat.Properties using (≤-refl; ≤-reflexive; +-identityʳ)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; map; length)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable using (does)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; LocState; load-at)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk; _≟ᴱ_)
open import Data.Unit.Base using (tt)
import Once.CCC.Machine.Flat
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; EffectShape; Pure; Emits; Halts; Answers)
import Once.Spec.Type as ST
import Data.Nat

module Once.LinCore.VCode.Passes.Relabel (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Compile.Simplify fmt using (relK; bodyAt)
open import Once.LinCore.VCode.Check.Soundness fmt using (retF)
import Once.LinCore.VCode.Layers
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Passes.Follow

-- a block relabelled
relB : (ℕ → ℕ) → VBlock ℕ → VBlock ℕ
relB ρ b = vblock (VBlock.params b) (relK ρ (VBlock.body b))

-- ★★ a map of functions that only relabels blocks
record Relabels (φ : VFun ℕ → VFun ℕ) : Set where
  field
    ρ      : VFun ℕ → ℕ → ℕ
    name   : ∀ g → VFun.name (φ g) ≡ VFun.name g
    params : ∀ g → VFun.params (φ g) ≡ VFun.params g
    entry  : ∀ g → VFun.entry (φ g) ≡ relK (ρ g) (VFun.entry g)
    block  : ∀ g l → bodyAt (VFun.blocks (φ g)) (ρ g l) ≡ Data.Maybe.Base.map (relB (ρ g)) (bodyAt (VFun.blocks g) l)
    rets   : ∀ n g → retF n g ≡ true → retF n (φ g) ≡ true

-- ★ the instructions' kinds are the same under a relabelling (a code's head is kept)
module _ (ρ : ℕ → ℕ) where
  private
    module L = Once.LinCore.VCode.Layers fmt ans bw

  -- the head's control count does not read the code after it
  ctrl-tail : ∀ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) i (c c′ : VCode ℕ)
            → L.ctrlC {FS} ldConst fr (i ⨾ c) ≡ L.ctrlC {FS} ldConst fr (i ⨾ c′)
  ctrl-tail ldConst fr (vmov _ _) c c′ = refl
  ctrl-tail ldConst fr (vld _ _ _) c c′ = refl
  ctrl-tail ldConst fr (vst _ _ _) c c′ = refl
  ctrl-tail ldConst fr (vaddr _ _ _) c c′ = refl
  ctrl-tail ldConst fr (valloc _ _) c c′ = refl
  ctrl-tail ldConst fr (vfree _ _) c c′ = refl
  ctrl-tail ldConst fr (vlit _ _) c c′ = refl
  ctrl-tail ldConst fr (vtag _ _) c c′ = refl
  ctrl-tail ldConst fr (vcode _ _) c c′ = refl
  ctrl-tail ldConst fr (vop _ _ _) c c′ = refl
  ctrl-tail ldConst fr (vnz _ _) c c′ = refl
  ctrl-tail ldConst fr (vz _ _) c c′ = refl
  ctrl-tail ldConst fr (vcall _ _ _) c c′ = refl
  ctrl-tail ldConst fr (vcallc _ _ _ _) c c′ = refl
  ctrl-tail ldConst fr (vfreec _ _ _) c c′ = refl
  ctrl-tail ldConst fr (vpush _) c c′ = refl
  ctrl-tail ldConst fr (vpop _) c c′ = refl
  ctrl-tail ldConst fr (vpushz _ _) c c′ = refl
  ctrl-tail ldConst fr (vtake _ _) c c′ = refl
  ctrl-tail ldConst fr (vgive _ _) c c′ = refl
  ctrl-tail ldConst fr (vbump _ _) c c′ = refl
  ctrl-tail ldConst fr (vbumpt _ _) c c′ = refl
  ctrl-tail ldConst fr vfits c c′ = refl
  ctrl-tail ldConst fr (vroom _) c c′ = refl
  ctrl-tail ldConst fr (vkeep _) c c′ = refl
  ctrl-tail ldConst fr (vcallt _ _ _) c c′ = refl

  ctrl-rel : ∀ {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) c
           → L.ctrlC {FS} ldConst fr (relK ρ c) ≡ L.ctrlC {FS} ldConst fr c
  ctrl-rel {FS} ldConst fr (i ⨾ c)        = ctrl-tail {FS} ldConst fr i (relK ρ c) c
  ctrl-rel ldConst fr (jmp l as)          = refl
  ctrl-rel ldConst fr (brt t l₀ a₀ l₁ a₁) = refl
  ctrl-rel ldConst fr (ret xs)            = refl
  ctrl-rel ldConst fr leave               = refl

------------------------------------------------------------------------
-- ★★ THE SIMULATION
------------------------------------------------------------------------

module Sim {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           {φ : VFun ℕ → VFun ℕ} (R : Relabels φ) (fr-eq : ∀ g → fr (φ g) ≡ fr g) (P : List (VFun ℕ)) where
  open Relabels R
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets; sets; faultM; kind; k-reg; k-mem; k-none)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr
  private
    module L  = Once.LinCore.VCode.Layers fmt ans bw
    module VR = Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr

  P′ : List (VFun ℕ)
  P′ = map φ P

  -- ★ the relation: a suspended caller, and a state
  data SuspR : Susp → Susp → Set where
    susp-r : ∀ g {b e c rs} → SuspR (susp b (VFun.blocks g) e c rs) (susp b (VFun.blocks (φ g)) e (relK (ρ g) c) rs)

  data StkR : List Susp → List Susp → Set where
    []ʳ  : StkR [] []
    _∷ʳ_ : ∀ {s s′ st st′} → SuspR s s′ → StkR st st′ → StkR (s ∷ st) (s′ ∷ st′)

  data StR : VState → VState → Set where
    st-r : ∀ g {frm c e m st st′} → StkR st st′
         → StR (vstate frm (VFun.blocks g) c e m st) (vstate frm (VFun.blocks (φ g)) (relK (ρ g) c) e m st′)

  ----------------------------------------------------------------------
  -- the program's functions, found
  ----------------------------------------------------------------------

  private
    if-map : ∀ (b : Bool) f {A B} → A ≡ Data.Maybe.Base.map φ B
           → (if b then just (φ f) else A) ≡ Data.Maybe.Base.map φ (if b then just f else B)
    if-map true  f e = refl
    if-map false f e = e

  find-map : ∀ Q x → findFn (map φ Q) x ≡ Data.Maybe.Base.map φ (findFn Q x)
  find-map []       x = refl
  find-map (f ∷ fs) x =
    trans (cong (λ n → if does (n ≟ᴱ x) then just (φ f) else findFn (map φ fs) x) (name f))
          (if-map (does (VFun.name f ≟ᴱ x)) f (find-map fs x))

  -- the machine's block lookup is `Simplify.bodyAt`
  blockAt-bodyAt : ∀ bs l → blockAt bs l ≡ bodyAt bs l
  blockAt-bodyAt []       l       = refl
  blockAt-bodyAt (b ∷ bs) zero    = refl
  blockAt-bodyAt (b ∷ bs) (suc l) = blockAt-bodyAt bs l

  block-at : ∀ g l → blockAt (VFun.blocks (φ g)) (ρ g l) ≡ Data.Maybe.Base.map (relB (ρ g)) (blockAt (VFun.blocks g) l)
  block-at g l = trans (blockAt-bodyAt (VFun.blocks (φ g)) (ρ g l))
                   (trans (block g l) (cong (Data.Maybe.Base.map (relB (ρ g))) (sym (blockAt-bodyAt (VFun.blocks g) l))))

  ----------------------------------------------------------------------
  -- ★ a step keeps the relation
  ----------------------------------------------------------------------

  private
    ifR : ∀ (h : Bool) {σ σ′ X X′} → StR σ σ′ → StR X X′ → StR (if h then σ else X) (if h then σ′ else X′)
    ifR true  r _ = r
    ifR false _ r = r

    maybe-r : ∀ {A : Set} (mw : Maybe A) {k k′ : A → VState} {d d′} → (∀ w → StR (k w) (k′ w)) → StR d d′
            → StR (maybe′ k d mw) (maybe′ k′ d′ mw)
    maybe-r (just w) r _ = r w
    maybe-r nothing  _ r = r

    -- a call's state, its callee found in both programs
    call-r : ∀ g {frm c e m st st′} → StkR st st′ → (mf mf′ : Maybe (VFun ℕ)) → mf′ ≡ Data.Maybe.Base.map φ mf → ∀ ws c₁ rs
           → StR (callS (vstate frm (VFun.blocks g) c e m st) mf ws c₁ rs)
                 (callS (vstate frm (VFun.blocks (φ g)) (relK (ρ g) c) e m st′) mf′ ws (relK (ρ g) c₁) rs)
    call-r g ss nothing  .nothing  refl ws c₁ rs = st-r g ss
    call-r g {frm} {c} {e} {m} {st} {st′} ss (just f) .(just (φ f)) refl ws c₁ rs =
      fix (sym (fr-eq f)) (sym (entry f)) (sym (params f)) (st-r f (susp-r g ∷ʳ ss))
      where
        fix : ∀ {a a′ x x′ ps ps′} → a ≡ a′ → x ≡ x′ → ps ≡ ps′
            → StR (vstate (fr f) (VFun.blocks f) (VFun.entry f) (sets ∅ (VFun.params f) ws) (enterM (fr f) m) (susp frm (VFun.blocks g) e c₁ rs ∷ st))
                  (vstate a (VFun.blocks (φ f)) x (sets ∅ ps ws) (enterM a m) (susp frm (VFun.blocks (φ g)) e (relK (ρ g) c₁) rs ∷ st′))
            → StR (vstate (fr f) (VFun.blocks f) (VFun.entry f) (sets ∅ (VFun.params f) ws) (enterM (fr f) m) (susp frm (VFun.blocks g) e c₁ rs ∷ st))
                  (vstate a′ (VFun.blocks (φ f)) x′ (sets ∅ ps′ ws) (enterM a′ m) (susp frm (VFun.blocks (φ g)) e (relK (ρ g) c₁) rs ∷ st′))
        fix refl refl refl r = r

    -- a jump's state, its block found in both functions
    jump-r : ∀ g {frm c e m st st′} → StkR st st′ → (mb mb′ : Maybe (VBlock ℕ)) → mb′ ≡ Data.Maybe.Base.map (relB (ρ g)) mb → ∀ as
           → StR (maybe′ (λ b → maybe′ (λ ws → vstate frm (VFun.blocks g) (VBlock.body b) (sets e (VBlock.params b) ws) m st)
                                       (vstate frm (VFun.blocks g) c e (faultM m) st) (gets e as))
                         (vstate frm (VFun.blocks g) c e (faultM m) st) mb)
                 (maybe′ (λ b → maybe′ (λ ws → vstate frm (VFun.blocks (φ g)) (VBlock.body b) (sets e (VBlock.params b) ws) m st′)
                                       (vstate frm (VFun.blocks (φ g)) (relK (ρ g) c) e (faultM m) st′) (gets e as))
                         (vstate frm (VFun.blocks (φ g)) (relK (ρ g) c) e (faultM m) st′) mb′)
    jump-r g ss nothing  .nothing  refl as = st-r g ss
    jump-r g ss (just b) .(just (relB (ρ g) b)) refl as = maybe-r (gets _ as) (λ ws → st-r g ss) (st-r g ss)

    jmp-r : ∀ g {frm c e m st st′} → StkR st st′ → ∀ l as
          → StR (jumpS (vstate frm (VFun.blocks g) c e m st) l as) (jumpS (vstate frm (VFun.blocks (φ g)) (relK (ρ g) c) e m st′) (ρ g l) as)
    jmp-r g ss l as = jump-r g ss (blockAt (VFun.blocks g) l) (blockAt (VFun.blocks (φ g)) (ρ g l)) (block-at g l) as

    -- a return's state, the caller popped from both stacks
    ret-r : ∀ g {frm c e m st st′} → StkR st st′ → (mw : Maybe (List (Step.W {FS} {ℕ} Data.Nat._≟_ ldConst)))
          → StR (retS (vstate frm (VFun.blocks g) c e m st) st mw) (retS (vstate frm (VFun.blocks (φ g)) (relK (ρ g) c) e m st′) st′ mw)
    ret-r g []ʳ mw = st-r g []ʳ
    ret-r g (susp-r g′ ∷ʳ ss) nothing   = st-r g (susp-r g′ ∷ʳ ss)
    ret-r g (susp-r g′ ∷ʳ ss) (just ws) = st-r g′ ss

  -- ★ every code, every head
  code-r : ∀ g {frm e m st st′} c → StkR st st′
         → StR (stepS P (vstate frm (VFun.blocks g) c e m st)) (stepS P′ (vstate frm (VFun.blocks (φ g)) (relK (ρ g) c) e m st′))
  code-r g {m = m} (vmov _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vld _ _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vst _ _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vaddr _ _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (valloc _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vfree _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vlit _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vtag _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vcode _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vop _ _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vnz _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vz _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vfreec _ _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vpush _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vpop _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vpushz _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vtake _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vgive _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vbump _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vbumpt _ _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vfits ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vroom _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {m = m} (vkeep _ ⨾ c) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)
  code-r g {e = e} {m = m} (vcall f as rs ⨾ c) ss =
    ifR (LocState.halted (Mem.loc m)) (st-r g ss)
        (maybe-r (gets e as) (λ ws → call-r g ss (findFn P (e-fn f)) (findFn P′ (e-fn f)) (find-map P (e-fn f)) ws c rs) (st-r g ss))
  code-r g {e = e} {m = m} (vcallt f as rs ⨾ c) ss =
    ifR (LocState.halted (Mem.loc m)) (st-r g ss)
        (maybe-r (gets e as) (λ ws → call-r g ss (findFn P (e-fn f)) (findFn P′ (e-fn f)) (find-map P (e-fn f)) ws c rs) (st-r g ss))
  code-r g {e = e} {m = m} (vcallc x w as rs ⨾ c) ss =
    ifR (LocState.halted (Mem.loc m)) (st-r g ss)
        (maybe-r (e x)
          (λ p → maybe-r (gets e as)
                   (λ ws → maybe-r (codeEntry (Step.run {FS} {ℕ} Data.Nat._≟_ ldConst (load-at w) (Step.withI {FS} {ℕ} Data.Nat._≟_ ldConst p m)))
                             (λ q → call-r g ss (findFn P q) (findFn P′ q) (find-map P q) ws c rs)
                             (st-r g ss))
                   (st-r g ss))
          (st-r g ss))
  code-r g {e = e} {m = m} (jmp l as) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (jmp-r g ss l as)
  code-r g {e = e} {m = m} (brt t l₀ a₀ l₁ a₁) ss =
    ifR (LocState.halted (Mem.loc m)) (st-r g ss)
        (maybe-r (e t)
          (λ x → maybe-r (FlatTag.tag-test (just x)) (λ z → ifR z (jmp-r g ss l₀ a₀) (jmp-r g ss l₁ a₁)) (st-r g ss))
          (st-r g ss))
    where module FlatTag = Once.CCC.Machine.Flat.FlatMachine {FS}
  code-r g {e = e} {m = m} (ret xs) ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (ret-r g ss (gets e xs))
  code-r g {m = m} leave ss = ifR (LocState.halted (Mem.loc m)) (st-r g ss) (st-r g ss)

  step-r : ∀ {σ σ′} → StR σ σ′ → StR (stepS P σ) (stepS P′ σ′)
  step-r (st-r g {c = c} ss) = code-r g c ss

  steps-r : ∀ N {σ σ′} → StR σ σ′ → StR (stepsS P N σ) (stepsS P′ N σ′)
  steps-r zero    r = r
  steps-r (suc N) r = steps-r N (step-r r)

  ----------------------------------------------------------------------
  -- ★ so the observables, the control steps and the residue's trace are the same
  ----------------------------------------------------------------------

  loc-eq : ∀ {σ σ′} → StR σ σ′ → L.locOf {FS} ldConst fr σ′ ≡ L.locOf {FS} ldConst fr σ
  loc-eq (st-r g ss) = refl

  ctrl-eq : ∀ {σ σ′} → StR σ σ′ → L.vctrl {FS} ldConst fr σ′ ≡ L.vctrl {FS} ldConst fr σ
  ctrl-eq (st-r g {c = c} {m = m} ss) =
    cong (λ n → if LocState.halted (Mem.loc m) then 0 else n) (ctrl-rel (ρ g) {FS} ldConst fr c)

  ctrls-eq : ∀ N {σ σ′} → StR σ σ′ → L.vctrls {FS} ldConst fr P′ N σ′ ≡ L.vctrls {FS} ldConst fr P N σ
  ctrls-eq zero    r = refl
  ctrls-eq (suc N) r = cong₂ _+_ (ctrl-eq r) (ctrls-eq N (step-r r))

  -- ★ the residue at a related state: only a cell call's reads the program (its thunk found, `φ` of the old one)
  private
    resL-rel : ∀ g p j c (e : Env) m → VR.ResL P p j c e m → VR.ResL P′ p j (relK (ρ g) c) e m
    resL-rel g p j (vop _ _ _ ⨾ c) e m r = r
    resL-rel g p j (vmov _ _ ⨾ c) e m r = tt
    resL-rel g p j (vld _ _ _ ⨾ c) e m r = tt
    resL-rel g p j (vst _ _ _ ⨾ c) e m r = tt
    resL-rel g p j (vaddr _ _ _ ⨾ c) e m r = tt
    resL-rel g p j (valloc _ _ ⨾ c) e m r = tt
    resL-rel g p j (vfree _ _ ⨾ c) e m r = tt
    resL-rel g p j (vlit _ _ ⨾ c) e m r = tt
    resL-rel g p j (vtag _ _ ⨾ c) e m r = tt
    resL-rel g p j (vcode _ _ ⨾ c) e m r = tt
    resL-rel g p j (vnz _ _ ⨾ c) e m r = tt
    resL-rel g p j (vz _ _ ⨾ c) e m r = tt
    resL-rel g p j (vcall _ _ _ ⨾ c) e m r = tt
    resL-rel g p j (vcallc _ _ _ _ ⨾ c) e m r = tt
    resL-rel g p j (vfreec _ _ _ ⨾ c) e m r = tt
    resL-rel g p j (vpush _ ⨾ c) e m r = tt
    resL-rel g p j (vpop _ ⨾ c) e m r = tt
    resL-rel g p j (vpushz _ _ ⨾ c) e m r = tt
    resL-rel g p j (vtake _ _ ⨾ c) e m r = tt
    resL-rel g p j (vgive _ _ ⨾ c) e m r = tt
    resL-rel g p j (vbump _ _ ⨾ c) e m r = tt
    resL-rel g p j (vbumpt _ _ ⨾ c) e m r = tt
    resL-rel g p j (vfits ⨾ c) e m r = tt
    resL-rel g p j (vroom _ ⨾ c) e m r = tt
    resL-rel g p j (vkeep _ ⨾ c) e m r = tt
    resL-rel g p j (vcallt _ _ _ ⨾ c) e m r = tt
    resL-rel g p j (jmp _ _) e m r = tt
    resL-rel g p j (brt _ _ _ _ _) e m r = tt
    resL-rel g p j (ret _) e m r = tt
    resL-rel g p j leave e m r = tt

    callok-rel : ∀ (e : Env) m x w as rs → VR.CallOK P e m x w as rs → VR.CallOK P′ e m x w as rs
    callok-rel e m x w as rs (hl , ℓ , F , ex , le , hm , ib , fd , la , rt) =
      hl , ℓ , φ F , ex , le , hm , ib
         , trans (find-map P (e-thunk ℓ)) (cong (Data.Maybe.Base.map φ) fd)
         , trans la (sym (cong length (params F)))
         , rets _ F rt

    -- (a register SigOp's shape is the module's, under its program parameter: equal at any two)
    pureS-eq : ∀ {B} (x : EffectShape B) → VR.pureS P x ≡ VR.pureS P′ x
    pureS-eq Pure      = refl
    pureS-eq (Emits _) = refl
    pureS-eq (Halts _) = refl
    pureS-eq Answers   = refl

    wordsS-eq : ∀ {A} (b : ST.Base ST.∅ₖ A) → VR.wordsS P b ≡ VR.wordsS P′ b
    wordsS-eq (ST.b-var {i = ()} _)
    wordsS-eq ST.b-Unit    = refl
    wordsS-eq ST.b-Void    = refl
    wordsS-eq ST.b-Int     = refl
    wordsS-eq ST.b-Float   = refl
    wordsS-eq (ST.b-* l r) = cong₂ _∧_ (wordsS-eq l) (wordsS-eq r)
    wordsS-eq (ST.b-+ l r) = refl

    regKS-eq : ∀ k → VR.regKS P k ≡ VR.regKS P′ k
    regKS-eq k-reg  = refl
    regKS-eq k-mem  = refl
    regKS-eq k-none = refl

    regShape-eq : ∀ s → VR.regShape P s ≡ VR.regShape P′ s
    regShape-eq s = cong₂ _∧_ (pureS-eq (effect (Sig.info s)))
                      (cong₂ _∧_ (wordsS-eq (SigOpInfo.baseA (Sig.info s))) (regKS-eq (kind (SigOpInfo.conB (Sig.info s)))))

    resop-rel : ∀ s as (e : Env) m → VR.ResOp P s as e m → VR.ResOp P′ s as e m
    resop-rel s as e m r g = proj₁ (r g) , λ q → proj₂ (r g) (trans (regShape-eq s) q)

    res-code : ∀ g c (e : Env) m → VR.ResC P c e m → VR.ResC P′ (relK (ρ g) c) e m
    res-code g (vop s as _ ⨾ c) e m r = resop-rel s as e m r
    res-code g (vcallc x w as rs ⨾ c) e m r = callok-rel e m x w as rs r
    res-code g (vld _ p j ⨾ c) e m r = resL-rel g p j c e m r
    res-code g (vmov _ _ ⨾ c) e m r = tt
    res-code g (vst _ _ _ ⨾ c) e m r = tt
    res-code g (vaddr _ _ _ ⨾ c) e m r = tt
    res-code g (valloc _ _ ⨾ c) e m r = tt
    res-code g (vfree _ _ ⨾ c) e m r = tt
    res-code g (vlit _ _ ⨾ c) e m r = tt
    res-code g (vtag _ _ ⨾ c) e m r = tt
    res-code g (vcode _ _ ⨾ c) e m r = tt
    res-code g (vnz _ _ ⨾ c) e m r = tt
    res-code g (vz _ _ ⨾ c) e m r = tt
    res-code g (vcall _ _ _ ⨾ c) e m r = tt
    res-code g (vfreec _ _ _ ⨾ c) e m r = tt
    res-code g (vpush _ ⨾ c) e m r = tt
    res-code g (vpop _ ⨾ c) e m r = tt
    res-code g (vpushz _ _ ⨾ c) e m r = tt
    res-code g (vtake _ _ ⨾ c) e m r = tt
    res-code g (vgive _ _ ⨾ c) e m r = tt
    res-code g (vbump _ _ ⨾ c) e m r = tt
    res-code g (vbumpt _ _ ⨾ c) e m r = tt
    res-code g (vfits ⨾ c) e m r = tt
    res-code g (vroom _ ⨾ c) e m r = tt
    res-code g (vkeep _ ⨾ c) e m r = tt
    res-code g (vcallt _ _ _ ⨾ c) e m r = tt
    res-code g (jmp _ _) e m r = tt
    res-code g (brt _ _ _ _ _) e m r = tt
    res-code g (ret _) e m r = tt
    res-code g leave e m r = tt

  res-r : ∀ {σ σ′} → StR σ σ′ → VR.VResR P σ → VR.VResR P′ σ′
  res-r (st-r g {c = c} {e = e} {m = m} ss) v run = res-code g c e m (v run)

  tr-r : ∀ N {σ σ′} → StR σ σ′ → VR.Tr P N σ → VR.Tr P′ N σ′
  tr-r N r t j lt = res-r (steps-r j r) (t j lt)

  -- ★★ THE PASS'S SIMULATION: step for step
  relabel-sim : ∀ {σ σ′} → StR σ σ′ → Once.LinCore.VCode.Passes.Follow.PassSim fmt ans bw {FS} ldConst fr fr P P′ σ σ′
  relabel-sim {σ} {σ′} r = record
    { K    = 0
    ; at   = λ N → N
    ; obs  = λ N → cong (L.Obs {FS} ldConst fr) (loc-eq (steps-r N r))
    ; ctrl = λ N → subst (λ x → L.vctrls {FS} ldConst fr P N σ ≤ x) (sym (+-identityʳ (L.vctrls {FS} ldConst fr P′ N σ′)))
                         (≤-reflexive (sym (ctrls-eq N r)))
    ; tr   = λ N t → tr-r N r t
    }

  -- ★ the starts at a function and at its relabelled one are related (any memory)
  start-r : ∀ g m → StR (vstate (fr g) (VFun.blocks g) (VFun.entry g) ∅ m []) (vstate (fr (φ g)) (VFun.blocks (φ g)) (VFun.entry (φ g)) ∅ m [])
  start-r g m =
    subst (λ x → StR (vstate (fr g) (VFun.blocks g) (VFun.entry g) ∅ m []) (vstate x (VFun.blocks (φ g)) (VFun.entry (φ g)) ∅ m [])) (sym (fr-eq g))
      (subst (λ c → StR (vstate (fr g) (VFun.blocks g) (VFun.entry g) ∅ m []) (vstate (fr g) (VFun.blocks (φ g)) c ∅ m [])) (sym (entry g))
        (st-r g []ʳ))
