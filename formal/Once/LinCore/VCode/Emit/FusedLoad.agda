-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FusedLoad (was `EmitFuse`, T4b) — plan 0.159 R4 (D652): ★ THE FUSED LOAD.
--
-- Where `VCode.Compile.Emit` fuses a load into the register SigOp after it (D635's
-- `fuse?`: the load's word has its one use there, its block pointer in a
-- register; the SigOp's operands placed, one answer), the pair's code is
-- the SigOp's alone: the loaded name's operand is read from memory (in
-- place, or loaded straight into a spill register: `opRegs (atH h …)`),
-- and the name gets no location. The VCode machine takes two steps (the
-- load, then the SigOp); the flat machine runs one stretch.
--
-- `fused-core` relates them: from a related running state, the two VCode
-- steps and the flat run of the fused code end related, the code after
-- the pair at the pc. What it asks of the VCode run is the residue
-- `FzEx`: the load does not fault (the word at the offset), the register
-- SigOp's answer fact (`RegEx`) at the loaded state, the target's memory
-- operands where the emission reads them, and the loaded name dead after
-- the SigOp.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_)
import Data.Bool.Properties
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Maybe.Properties using (just-injective)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Nat
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine; litsOf)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (offsetHL)
open import Once.LinCore.Core.FlatTypes using (Lit; int)
open import Data.Integer using (+_)
open import Once.Type using (fits-int)
open import Once.Type using (fits-in-reg?)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.FusedLoad (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; VCode; VIns; VBlock; _⨾_; vld; vop; vlit)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Check
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; loud; module Walk; defI; copyOf)
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; At; At-++ˡ; At-++ʳ; run-straight; st-load; st-store)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap; heapOf; ldOut; heap-same; HeapNS; module Words)
open import Once.LinCore.VCode.Emit.Load fmt {FS} using (module LoadStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.RegisterSigop fmt {FS} using (module RegAns; module RSigStep; st-rsig; kp-rsig)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (module RegExOf)
open import Once.LinCore.VCode.Emit.Into fmt {FS} using (module IntoStep; c-lit)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; kp-load; kp-store; mem-union; runS-pc; runS-keeps; Keeps)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; module OnWalk; not-one; ∧-l; ∧-r; mem-unionˡ; mem-minus; minus-mem; refl-ᵇ; ≢⇒≡ᵇ)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (lit-value)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)

-- a load through a no-stack-pointer word that reads a word: a heap pointer, the word at the offset
ptr-of : ∀ {x j w s} → NS x → ldOut j (heapOf x) s ≡ just w
       → Σ _ λ hl → x ≡ SV-Ptr (AtDynamic hl) × LocState.heapMem s (offsetHL hl j) ≡ just w
ptr-of ns-lit  ()
ptr-of ns-tag  ()
ptr-of ns-code ()
ptr-of (ns-heap {hl}) q = hl , refl , q

private
  true≢false : true ≡ false → ⊥
  true≢false ()

  hd-mem : ∀ a bs → memN a (a ∷ bs) ≡ true
  hd-mem a bs = cong (_∨ memN a bs) (refl-ᵇ a)

  tl-mem : ∀ y a bs → memN y bs ≡ true → memN y (a ∷ bs) ≡ true
  tl-mem y a bs m = trans (cong ((y ≡ᵇ a) ∨_) m) (Data.Bool.Properties.∨-zeroʳ (y ≡ᵇ a))

module JointFuse (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                 (image : AbstractTrace) (FR : ℕ)
                 (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                 (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; opRun; stepI; set; outOf; faultM; run)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; Susp)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Run; module Run; fits; step-eq; vm-runs; set-other; set-same; FallAt; fall-++; one-in; one-is; one-not; Defined)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open RSigStep ldConst k ro B owner fb col us using (rsig-run; vopR-allM; tailR; st-reg; OpRd; RdM; MemW)
  open RegAns ldConst using (RegEx; rAns; rv-ns)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; regSig; regSigL)
  open InFun owner B fb col us using (insC; codeC; opRegs; spillRegs; spillFor; atH; gp; inReg; fuse?; fuseC; consT; once; litM; regM; orC; litsM)
  open IntoStep ldConst k ro B owner fb col us using (run-const)
  open Words ldConst using (run-hns)
  open LoadStep ldConst k ro B owner fb col us using (vldM; vld-eq; vld-hns)
  open OpStep ldConst k ro B owner fb col us using (op-hns; gets-cons)
  open RegExOf ldConst k ro B owner fb col us using (RegIn)
  open P ldConst k ro B col using (rel-regs; rd-regs)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)
  open Walk loud LI Pm using (walk)
  open OnWalk LI Pm col using (def-live; def-sep)
  open Once.LinCore.VCode.Compile.Check.Defd fmt LI Pm using (codeD)

  -- ★ THE RESIDUE at a fused load (VCode alone): the load reads a word; the SigOp's words decode (D656: the
  -- target's memory operands and inline bodies are the instantiation's, `Inst`; D655: its answer, `RegEx`,
  -- from the VCode run, `VCode.Emit.RegisterResidue`; D653: the name's deadness after the SigOp is the program's check,
  -- `FuseCheck`)
  FzEx : Env → Mem → ℕ → ℕ → ℕ → VCode ℕ → Set
  FzEx e m h p j (vop s as rs ⨾ c′) =
    ∀ {x} → e p ≡ just x → Σ _ λ w → ldOut j (heapOf x) (Mem.loc m) ≡ just w
            × (∀ {ws} → gets (set e h w) as ≡ just ws → RegIn s ws)
  {-# CATCHALL #-}
  FzEx e m h p j c = ⊤

  -- (plan 0.159) THE RESIDUE at a literal folded into the register SigOp after it, as its immediate: the SigOp's
  -- words decode at the literal's state
  litW : ℕ → StoredValue FS
  litW n = SV-Lit fits-int (lit-value fits-int (+ n))

  LitEx : Env → ℕ → ℕ → VCode ℕ → Set
  LitEx e d n (vop s as rs ⨾ c′) = ∀ {ws} → gets (set e d (litW n)) as ≡ just ws → RegIn s ws
  {-# CATCHALL #-}
  LitEx e d n c = ⊤

  -- the folded code: the SigOp's (the literal its immediate), then the rest's
  lt-code : ∀ nx lb d n s as r c′ c₀ ars → (once d ∧ memN d as ∧ (n <ᵇ 2147483648)) ≡ true
          → (∀ nx′ lb′ → litM ps nx′ lb′ (atH d (ro-lit n)) s as (r ∷ []) c′
                         ≡ regM ps nx′ lb′ s as (r ∷ []) c′ (if regSigL s (litsM (atH d (ro-lit n)) as) then opRegs (atH d (ro-lit n)) (spillFor s (litsM (atH d (ro-lit n)) as)) as else nothing))
          → regSigL s (litsM (atH d (ro-lit n)) as) ≡ true → opRegs (atH d (ro-lit n)) (spillFor s (litsM (atH d (ro-lit n)) as)) as ≡ just (c₀ , ars)
          → proj₁ (codeC ps nx lb (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c′)) ≡ (c₀ ++ tailR s ars r) ++ proj₁ (codeC ps nx lb c′)
  lt-code nx lb d n s as r c′ c₀ ars cd lq rg oe =
    let mf   = atH d (ro-lit n)
        dflt = consT (insC (vlit {b = int} d (+ n))) (codeC ps nx lb (vop s as (r ∷ []) ⨾ c′))
    in trans (cong (λ b → proj₁ (orC (if b then litM ps nx lb mf s as (r ∷ []) c′ else nothing) dflt)) cd)
         (trans (cong (λ z → proj₁ (orC z dflt)) (lq nx lb))
           (trans (cong (λ b → proj₁ (orC (regM ps nx lb s as (r ∷ []) c′ (if b then opRegs mf (spillFor s (litsM mf as)) as else nothing)) dflt)) rg)
                  (cong (λ M → proj₁ (orC (regM ps nx lb s as (r ∷ []) c′ M) dflt)) oe)))

  -- the fused code: the SigOp's (its `h` operand read from memory), then the rest's
  fz-code : ∀ nx lb h p j s as r c′ c₀ ars → fuse? h p s as ≡ true → opRegs (atH h (ro-at (gp p) j)) (spillFor s (litsM (atH h (ro-at (gp p) j)) as)) as ≡ just (c₀ , ars)
          → proj₁ (codeC ps nx lb (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′)) ≡ (c₀ ++ tailR s ars r) ++ proj₁ (codeC ps nx lb c′)
  fz-code nx lb h p j s as r c′ c₀ ars fq oe =
    trans (cong (λ b → proj₁ (if b then fuseC ps nx lb (vld h p j) s as (r ∷ []) c′ (vop s as (r ∷ []) ⨾ c′) (opRegs (atH h (ro-at (gp p) j)) (spillFor s (litsM (atH h (ro-at (gp p) j)) as)) as)
                             else consT (insC (vld h p j)) (codeC ps nx lb (vop s as (r ∷ []) ⨾ c′)))) fq)
          (cong (λ M → proj₁ (fuseC ps nx lb (vld h p j) s as (r ∷ []) c′ (vop s as (r ∷ []) ⨾ c′) M)) oe)

  -- a definition keeps the defined names defined, and their words no stack pointers
  def-set : ∀ (e : Env) d w D → Defined e D → Defined (set e d w) (unionN (d ∷ []) D)
  def-set e d w D df n mn = byD (n Data.Nat.≟ d)
    where
      inD : n ≢ d → (memN n (d ∷ []) ≡ true) ⊎ (memN n D ≡ true) → memN n D ≡ true
      inD ne (inj₁ q) = ⊥-elim (ne (one-is q))
      inD ne (inj₂ q) = q
      byD : Dec (n ≡ d) → Σ _ λ w′ → set e d w n ≡ just w′
      byD (yes refl) = w , set-same e n w
      byD (no ne)    = let (w′ , ew) = df n (inD ne (mem-union n (d ∷ []) D mn)) in w′ , trans (set-other e d w n ne) ew

  ns-set : ∀ (e : Env) d w → (∀ n w′ → e n ≡ just w′ → NS w′) → NS w → ∀ n w′ → set e d w n ≡ just w′ → NS w′
  ns-set e d w nsE nw n w′ en = byD (n Data.Nat.≟ d)
    where
      byD : Dec (n ≡ d) → NS w′
      byD (yes refl) = subst NS (just-injective (trans (sym (set-same e n w)) en)) nw
      byD (no ne)    = nsE n w′ (trans (sym (set-other e d w n ne)) en)

  -- ★ (D655) the fused load's state: running, the allocator as it was
  vld-ok : ∀ {σ fs} → Run σ fs → ∀ p j {x w} → VState.env σ p ≡ just x → ldOut j (heapOf x) (Mem.loc (VState.vmem σ)) ≡ just w
         → LocState.halted (Mem.loc (vldM x j (VState.vmem σ))) ≡ false × Mem.alloc (vldM x j (VState.vmem σ)) ≡ Mem.alloc (VState.vmem σ)
  vld-ok {σ} {fs} Rn p j {x} {w} ep lw = trans (cong (λ z → LocState.halted (Mem.loc z)) m₁-eq) (vm-runs Rn) , cong Mem.alloc m₁-eq
    where
      m = VState.vmem σ
      lm = Mem.loc m
      alm = Mem.alloc m
      rg₀ = LocState.regs lm
      ns-x : NS x
      ns-x = Run.ns Rn p x ep
      ld-eq : ldOut j (heapOf x) (record lm { regs = writeReg rg₀ Input1 x }) ≡ just w
      ld-eq = trans (heap-same ns-x j _ lm (λ l pl → rd-regs lm _ l)) lw
      m₁-eq : vldM x j m ≡ mem (record lm { regs = writeReg (writeReg rg₀ Input1 x) Output w }) alm
      m₁-eq = trans (vld-eq x j m ns-x) (cong (λ mv → mem (ExecFinal.exec-load-with-value {FS} Output mv (record lm { regs = writeReg rg₀ Input1 x })) alm) ld-eq)

  -- ★ (plan 0.159) A DEFINITION THE EMISSION FOLDS INTO THE REGISTER SIGOP AFTER IT, as its operand `o` (a
  -- word in memory, D652; a literal, the immediate): its step (the name's word, the memory past it), the
  -- relation and the run kept, the operand's word where the SigOp reads it, the definedness after it
  record Known (i₀ : VIns ℕ) (h : ℕ) (c₁ : VCode ℕ) (e : Env) (m : Mem) (fs : FlatState) (D : List ℕ) : Set where
    field
      w      : StoredValue FS
      m₁     : Mem
      o      : ROpnd
      k-def  : defI i₀ ≡ h ∷ []
      k-copy : copyOf i₀ ≡ []
      k-step : ∀ frm bl c st → stepS VP (vstate frm bl (i₀ ⨾ c) e m st) ≡ vstate frm bl c (set e h w) m₁ st
      k-rel  : MemRel B m₁ fs
      k-runs : LocState.halted (Mem.loc m₁) ≡ false
      k-rd   : OpRd (just o) fs h w
      k-ns   : NS w
      k-hns  : HeapNS (Mem.loc m₁)
      k-defd : codeD (unionN (h ∷ []) D) c₁ ≡ true

  -- ★ the operands past a known definition: `h` the known operand, the rest at their locations
  module KnownRd (i₀ : VIns ℕ) (h : ℕ) (c₁ : VCode ℕ) (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp) (fs : FlatState)
                 (Rn : Run (vstate frm bl (i₀ ⨾ c₁) e m st) fs) (K : Known i₀ h c₁ e m fs (Run.D Rn))
                 (as : List ℕ) (uz : ∀ n → memN n as ≡ true → memN n (proj₁ (walk c₁)) ≡ true) where
    open Known K
    e₁ = set e h w
    in-c₁ : ∀ n → memN n (proj₁ (walk c₁)) ≡ true → n ≢ h → memN n (proj₁ (walk (i₀ ⨾ c₁))) ≡ true
    in-c₁ n mn ne = def-live i₀ c₁ h k-def n mn ne
    -- a name live after the definition, not `h`: its word at its location
    rd-c₁ : ∀ n → memN n (proj₁ (walk c₁)) ≡ true → n ≢ h → ∀ w′ → e₁ n ≡ just w′ → rdC fs (col n) ≡ just w′
    rd-c₁ n mn ne w′ en = Run.names Rn n (in-c₁ n mn ne) w′ (trans (sym (set-other e h w n ne)) en)
    oneBy : ∀ a wa → e₁ a ≡ just wa → memN a as ≡ true → Dec (a ≡ h) → OpRd (atH h o a) fs a wa
    oneBy a wa ea ma (yes refl) = subst (λ b → OpRd (if b then just o else nothing) fs a wa) (sym (refl-ᵇ a))
                                    (subst (OpRd (just o) fs a) (just-injective (trans (sym (set-same e a w)) ea)) k-rd)
    oneBy a wa ea ma (no ne)    = subst (λ b → OpRd (if b then just o else nothing) fs a wa) (sym (≢⇒≡ᵇ (λ q → ne (sym q))))
                                    (rd-c₁ a (uz a ma) ne wa ea)
    rdm : ∀ bs {ws′} → gets e₁ bs ≡ just ws′ → (∀ a → memN a bs ≡ true → memN a as ≡ true) → RdM (atH h o) fs bs ws′
    rdm []       refl sub = tt
    rdm (a ∷ bs) {ws′} g′ sub =
      let (wa , ws″ , ea , eg , ew) = gets-cons e₁ a bs g′ in
      subst (RdM (atH h o) fs (a ∷ bs)) (sym ew)
            (oneBy a wa ea (sub a (hd-mem a bs)) (a Data.Nat.≟ h) , rdm bs eg (λ y my → sub y (tl-mem y a bs my)))

  -- ★★ THE FOLDED PAIR: the definition and the SigOp, against one flat run of the SigOp's code
  module KnownAt (i₀ : VIns ℕ) (h : ℕ) (s : Sig) (as : List ℕ) (r : ℕ) (c′ : VCode ℕ) (c₀ : AbstractTrace) (ars : List ROpnd)
                 (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp) (fs : FlatState) {ws : List (StoredValue FS)}
                 (Rn : Run (vstate frm bl (i₀ ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
                 (K : Known i₀ h (vop s as (r ∷ []) ⨾ c′) e m fs (Run.D Rn))
                 (cq : ∀ nx lb → proj₁ (codeC ps nx lb (i₀ ⨾ vop s as (r ∷ []) ⨾ c′)) ≡ (c₀ ++ tailR s ars r) ++ proj₁ (codeC ps nx lb c′))
                 (oe : opRegs (atH h (Known.o K)) (spillFor s (litsM (atH h (Known.o K)) as)) as ≡ just (c₀ , ars))
                 (dead : memN h (proj₁ (walk c′)) ≡ false)
                 (g : gets (set e h (Known.w K)) as ≡ just ws) (X : RegEx s ws (Known.m₁ K))
                 (rs : FrameSemantics.fs-rsig FS (Sig.info s) (litsOf ars) ≡ true)
                 (rk : FrameSemantics.fs-rkill FS (Sig.info s) (litsOf ars) ≡ RegOps.rkill ro (Sig.info s) (litsM (atH h (Known.o K)) as)) where
    open Known K
    i₁ = vop s as (r ∷ [])
    c₁ = i₁ ⨾ c′
    open KnownRd i₀ h c₁ frm bl e m st fs Rn K as (λ a ma → mem-unionˡ a as _ ma)
    v  = rAns s ws
    m₂ = proj₂ (opRun s ws 1 m₁)
    t  = c₀ ++ tailR s ars r
    D  = Run.D Rn
    st₁ : stepS VP (vstate frm bl (i₀ ⨾ c₁) e m st) ≡ vstate frm bl c₁ e₁ m₁ st
    st₁ = k-step frm bl c₁ st
    st₂ : stepS VP (vstate frm bl c₁ e₁ m₁ st) ≡ vstate frm bl c′ (set e₁ r v) m₂ st
    st₂ = trans (step-eq {X = vstate frm bl c′ (proj₁ (stepI i₁ e₁ m₁)) (proj₂ (stepI i₁ e₁ m₁)) st} refl k-runs)
                (cong (λ z → vstate frm bl c′ (proj₁ z) (proj₂ z) st) (st-reg s as r e₁ m₁ g X))
    -- ★ the names: live after the pair, live before it (not `h`: dead), apart from `r`
    out = proj₁ (walk c′)
    not-h : ∀ n → memN n out ≡ true → n ≢ h
    not-h n mn q = true≢false (trans (sym (subst (λ z → memN z out ≡ true) q mn)) dead)
    Lin₁ = minusN out (r ∷ [])
    nm₁ : NamesAt e₁ fs Lin₁
    nm₁ n mn w′ en =
      let mm = minus-mem n out (r ∷ []) mn
          nh = not-h n (proj₁ mm)
      in Run.names Rn n (in-c₁ n (def-live i₁ c′ r refl n (proj₁ mm) (one-not (proj₂ mm))) nh) w′ (trans (sym (set-other e h w n nh)) en)
    live : ∀ n → memN n out ≡ true → n ≢ r → memN n Lin₁ ≡ true
    live n mn nr = mem-minus n out (r ∷ []) mn (not-one nr)
    ap₁ = def-sep i₀ c₁ h k-def k-copy (Run.apartC Rn)
    ap₂ = def-sep i₁ c′ r refl refl (proj₂ ap₁)
    PO = rsig-run (atH h o) s as r c₀ ars e₁ m₁ fs {ws} {Lin₁} {out} oe (rdm as g (λ a ma → ma)) X rs rk k-rel (Run.runs Rn)
                  (fits fs (Run.slots Rn)) nm₁ live (proj₁ ap₂)
    -- ★ the flat run: the folded code at the pc, the rest after it
    rest = proj₁ (codeC ps (Run.nx Rn) (Run.lab Rn) c′)
    cqR = cq (Run.nx Rn) (Run.lab Rn)
    atT : At image (fpc fs) (t ++ rest)
    atT = subst (At image (fpc fs)) cqR (Run.at Rn)
    ch = run-straight image t fs (λ _ → At-++ˡ image (fpc fs) t rest atT)
           (vopR-allM st-load st-rsig (atH h o) s as r c₀ ars (st-store Output _) oe)
    Kp = vopR-allM {Keeps} kp-load kp-rsig (atH h o) s as r c₀ ars (kp-store Output _) oe
    pc′ = runS-pc t fs (proj₂ (proj₂ PO))
    ns-v : NS v
    ns-v = rv-ns (Sig.info s) (effect (Sig.info s)) (fits-in-reg? (Sig.sB s)) (decodeWs (SigOpInfo.baseA (Sig.info s)) ws)
    run₂ : Run (vstate frm bl c′ (set e₁ r v) m₂ st) (runS t fs)
    run₂ = record
      { rel    = proj₁ PO
      ; runs   = proj₂ (proj₂ PO)
      ; slots  = trans (proj₁ (runS-keeps t Kp fs)) (Run.slots Rn)
      ; names  = proj₁ (proj₂ PO)
      ; apartC = proj₂ ap₂
      ; D      = unionN (r ∷ []) (unionN (h ∷ []) D)
      ; defd   = ∧-r (Once.LinCore.VCode.Compile.Check.subN fmt as (unionN (h ∷ []) D)) k-defd
      ; dfn    = def-set e₁ r v (unionN (h ∷ []) D) (def-set e h w D (Run.dfn Rn))
      ; ns     = ns-set e₁ r v (ns-set e h w (Run.ns Rn) k-ns) ns-v
      ; hns    = op-hns s ws 1 m₁ k-hns
      ; nx     = Run.nx Rn
      ; lab    = Run.lab Rn
      ; at     = subst (λ q → At image q rest) (sym pc′) (At-++ʳ image (fpc fs) t rest atT)
      ; fall   = subst (λ q → FallAt q (Run.nx Rn) rest) (sym pc′)
                       (fall-++ (fpc fs) (Run.nx Rn) t rest (subst (FallAt (fpc fs) (Run.nx Rn)) cqR (Run.fall Rn))) }
    result : stepS VP (vstate frm bl (i₀ ⨾ c₁) e m st) ≡ vstate frm bl c₁ e₁ m₁ st
             × stepS VP (vstate frm bl c₁ e₁ m₁ st) ≡ vstate frm bl c′ (set e₁ r v) m₂ st
             × Σ ℕ λ M → Σ (FlatSteps image M fs (runS t fs)) λ ch′ → chain-ctrls ch′ ≡ 0
               × Run (vstate frm bl c′ (set e₁ r v) m₂ st) (runS t fs)
    result = st₁ , st₂ , proj₁ ch , proj₁ (proj₂ ch) , proj₂ (proj₂ ch) , run₂

  -- ★ (D652) the load's case: the word read through `p`'s register, the operand in memory
  module LoadAt (h p j : ℕ) (s : Sig) (as : List ℕ) (r : ℕ) (c′ : VCode ℕ) (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp)
                (fs : FlatState) {x w : StoredValue FS}
                (Rn : Run (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs)
                (fq : fuse? h p s as ≡ true) (ep : e p ≡ just x) (lw : ldOut j (heapOf x) (Mem.loc m) ≡ just w)
                (mo : RegOps.mem-opnd ro ≡ true → FrameSemantics.fs-memop FS ≡ true) where
    i₀ = vld h p j
    c₁ = vop s as (r ∷ []) ⨾ c′
    m₁ = vldM x j m
    lm  = Mem.loc m
    alm = Mem.alloc m
    rg₀ = LocState.regs lm
    ns-x : NS x
    ns-x = Run.ns Rn p x ep
    hp = ptr-of {x} {j} {w} {lm} ns-x lw
    hl = proj₁ hp
    -- ★ the VCode load: the word, no fault
    ld-eq : ldOut j (heapOf x) (record lm { regs = writeReg rg₀ Input1 x }) ≡ just w
    ld-eq = trans (heap-same ns-x j _ lm (λ l pl → rd-regs lm _ l)) lw
    m₁-eq : m₁ ≡ mem (record lm { regs = writeReg (writeReg rg₀ Input1 x) Output w }) alm
    m₁-eq = trans (vld-eq x j m ns-x) (cong (λ mv → mem (ExecFinal.exec-load-with-value {FS} Output mv (record lm { regs = writeReg rg₀ Input1 x })) alm) ld-eq)
    out-eq : outOf m₁ ≡ w
    out-eq = cong outOf m₁-eq
    sI₀ : stepI i₀ e m ≡ (set e h w , m₁)
    sI₀ = trans (cong (Data.Maybe.maybe′ (λ y → set e h (outOf (vldM y j m)) , vldM y j m) (e , faultM m)) ep)
                (cong (λ z → set e h z , m₁) out-eq)
    -- the word in memory, through `p`'s register
    inR : inReg p ≡ true
    inR = ∧-l (inReg p) (∧-r (regSig s) fq)
    cp = col p
    rg = LocState.regs (floc fs)
    rp : rdC fs cp ≡ just x
    rp = Run.names Rn p (mem-unionˡ p (p ∷ []) (minusN (proj₁ (walk c₁)) (h ∷ [])) (one-in p)) x ep
    ov = okval (Registers.gp-ok rg cp) (Registers.gp rg cp) x
           (subst (λ b → (if b then (if Registers.gp-ok rg cp then just (Registers.gp rg cp) else nothing)
                          else readLoc (floc fs) (AtStack (cur (falloc fs)) (slot k B cp))) ≡ just x) inR rp)
    MW : MemW fs cp j w
    MW = hl , trans (proj₂ ov) (proj₁ (proj₂ hp)) , ∧-t (proj₁ (fits fs (Run.slots Rn) p) inR) (proj₁ ov)
            , trans (sym (MemRel.pub (Run.rel Rn) (AtDynamic (offsetHL hl j)) tt)) (proj₂ (proj₂ hp))
    sS : ∀ frm′ bl′ c st′ → stepS VP (vstate frm′ bl′ (i₀ ⨾ c) e m st′) ≡ vstate frm′ bl′ c (set e h w) m₁ st′
    sS frm′ bl′ c st′ = trans (step-eq {X = vstate frm′ bl′ c (proj₁ (stepI i₀ e m)) (proj₂ (stepI i₀ e m)) st′} refl (vm-runs Rn))
                              (cong (λ z → vstate frm′ bl′ c (proj₁ z) (proj₂ z) st′) sI₀)
    K : Known i₀ h c₁ e m fs (Run.D Rn)
    K = record
      { w = w ; m₁ = m₁ ; o = ro-at (gp p) j ; k-def = refl ; k-copy = refl ; k-step = sS
      ; k-rel  = subst (λ z → MemRel B z fs) (sym m₁-eq) (rel-regs (writeReg (writeReg rg₀ Input1 x) Output w) (Run.rel Rn))
      ; k-runs = trans (cong (λ z → LocState.halted (Mem.loc z)) m₁-eq) (vm-runs Rn)
      ; k-rd   = MW , mo
      ; k-ns   = Run.hns Rn (offsetHL hl j) w (proj₂ (proj₂ hp))
      ; k-hns  = vld-hns x j m (Run.hns Rn)
      ; k-defd = ∧-r (Once.LinCore.VCode.Compile.Check.subN fmt (p ∷ []) (Run.D Rn)) (Run.defd Rn) }

  -- ★ (plan 0.159) the literal's case: the word the literal, the operand the immediate
  module LitAt (d n : ℕ) (c₁ : VCode ℕ) (frm : ℕ) (bl : List (VBlock ℕ)) (e : Env) (m : Mem) (st : List Susp) (fs : FlatState)
               (Rn : Run (vstate frm bl (vlit {b = int} d (+ n) ⨾ c₁) e m st) fs)
               (lc : ldConst {int} (+ n) ≡ instr-load-const fits-int (+ n))
               (im : RegOps.imm-opnd ro ≡ true → FrameSemantics.fs-memop FS ≡ true) where
    i₀ = vlit {b = int} d (+ n)
    m₁ = run (ldConst {int} (+ n)) m
    lm = Mem.loc m
    mq : m₁ ≡ mem (record lm { regs = writeReg (LocState.regs lm) Output (litW n) }) (Mem.alloc m)
    mq = trans (cong (λ I → run I m) lc) (run-const (c-lit fits-int (+ n)) m)
    sS : ∀ frm′ bl′ c st′ → stepS VP (vstate frm′ bl′ (i₀ ⨾ c) e m st′) ≡ vstate frm′ bl′ c (set e d (litW n)) m₁ st′
    sS frm′ bl′ c st′ = trans (step-eq {X = vstate frm′ bl′ c (proj₁ (stepI i₀ e m)) (proj₂ (stepI i₀ e m)) st′} refl (vm-runs Rn))
                              (cong (λ z → vstate frm′ bl′ c (set e d z) m₁ st′) (cong outOf mq))
    K : Known i₀ d c₁ e m fs (Run.D Rn)
    K = record
      { w = litW n ; m₁ = m₁ ; o = ro-lit n ; k-def = refl ; k-copy = refl ; k-step = sS
      ; k-rel  = subst (λ z → MemRel B z fs) (sym mq) (rel-regs (writeReg (LocState.regs lm) Output (litW n)) (Run.rel Rn))
      ; k-runs = trans (cong (λ z → LocState.halted (Mem.loc z)) mq) (vm-runs Rn)
      ; k-rd   = refl , im
      ; k-ns   = ns-lit
      ; k-hns  = subst (λ I → HeapNS (Mem.loc (run I m))) (sym lc) (run-hns (instr-load-const fits-int (+ n)) lm (Mem.alloc m) (Run.hns Rn) (λ H′ → H′))
      ; k-defd = ∧-r (Once.LinCore.VCode.Compile.Check.subN fmt [] (Run.D Rn)) (Run.defd Rn) }

  -- ★★ THE FUSED PAIR: the load and the SigOp, against one flat run of the SigOp's code
  fused-core : ∀ h p j s as r c′ c₀ ars frm bl e m st fs {x w ws}
             → Run (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st) fs
             → fuse? h p s as ≡ true → opRegs (atH h (ro-at (gp p) j)) (spillFor s (litsM (atH h (ro-at (gp p) j)) as)) as ≡ just (c₀ , ars)
             → memN h (proj₁ (walk c′)) ≡ false
             → e p ≡ just x → ldOut j (heapOf x) (Mem.loc m) ≡ just w → (RegOps.mem-opnd ro ≡ true → FrameSemantics.fs-memop FS ≡ true)
             → gets (set e h w) as ≡ just ws → RegEx s ws (vldM x j m) → FrameSemantics.fs-rsig FS (Sig.info s) (litsOf ars) ≡ true
             → FrameSemantics.fs-rkill FS (Sig.info s) (litsOf ars) ≡ RegOps.rkill ro (Sig.info s) (litsM (atH h (ro-at (gp p) j)) as)
             → stepS VP (vstate frm bl (vld h p j ⨾ vop s as (r ∷ []) ⨾ c′) e m st)
                 ≡ vstate frm bl (vop s as (r ∷ []) ⨾ c′) (set e h w) (vldM x j m) st
               × stepS VP (vstate frm bl (vop s as (r ∷ []) ⨾ c′) (set e h w) (vldM x j m) st)
                 ≡ vstate frm bl c′ (set (set e h w) r (rAns s ws)) (proj₂ (opRun s ws 1 (vldM x j m))) st
               × Σ ℕ λ M → Σ (FlatSteps image M fs (runS (c₀ ++ tailR s ars r) fs)) λ ch → chain-ctrls ch ≡ 0
                 × Run (vstate frm bl c′ (set (set e h w) r (rAns s ws)) (proj₂ (opRun s ws 1 (vldM x j m))) st) (runS (c₀ ++ tailR s ars r) fs)
  fused-core h p j s as r c′ c₀ ars frm bl e m st fs {x} {w} {ws} Rn fq oe dead ep lw mo g X rs rk =
    KnownAt.result (vld h p j) h s as r c′ c₀ ars frm bl e m st fs {ws} Rn
      (LoadAt.K h p j s as r c′ frm bl e m st fs {x} {w} Rn fq ep lw mo)
      (λ nx lb → fz-code nx lb h p j s as r c′ c₀ ars fq oe) oe dead g X rs rk
