-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.RegisterSigop (was `EmitRSig`, T4b) — plan 0.159 R4 (D650): ★ THE REGISTER SIGOP.
--
-- `VCode.Compile.Emit` inlines a register SigOp (`regSig`): its operands' words in
-- registers (a name in a register its own, one in a slot loaded into
-- `Output`, then `Input1`: `opRegs noMem spillRegs`), then `r-sigop`
-- writing the answer into the result's register, or into `Output` stored
-- at its slot (`vopReg`). The VCode machine runs the SigOp through the
-- buffer (`opRun`).
--
-- What the two agree on is the residue `RegEx` (D650, like `AnsEx`): the
-- VCode run's answer is `rSigopVal` of the operand words, they decode,
-- the target computes the body inline, and the run keeps the related
-- state (the allocator, the flags, the log, the public memory). The flat
-- side is proved here: the loads (`ld-go`), the `r-sigop`'s gate and
-- answer (`rsig-post`), the step with its names (`vopR-step`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Bool.Properties using (∨-zeroʳ)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
import Data.Nat
open import Data.Sum.Base using (inj₁)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine; litsOf; litOf; offIO; rk-ok; isIn1)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (fits-in-reg?; fits-int)
open import Once.Spec.Type using (Int)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; Pure; Emits; Halts; Answers)
open import Once.Res using (stopped; returns)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.RegisterSigop (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vop)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
import Once.LinCore.VCode.Emit.View
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open import Once.LinCore.VCode.Emit.Free fmt {FS} using (module FreeStep)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module BufStep)
import Once.LinCore.VCode.Emit.Op
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; present; opnds-gated; opnds-fit)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (reg-in; reg-guard; lit-value)
open import Once.IR.Semantics.Boundary using (atTarget)
open import Once.CCC.FrameSemantics using (fs-numerics)
import Data.Integer
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.Memory.HeapAddress using (offsetHL)

------------------------------------------------------------------------
-- ★ THE RESIDUE (the VCode machine alone): the buffer SigOp's answer is the register SigOp's
------------------------------------------------------------------------

module RegAns (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; opRun)

  -- the register SigOp's answer on words
  rAns : Sig → List (StoredValue FS) → StoredValue FS
  rAns s ws = rSigopVal (Sig.info s) (effect (Sig.info s)) (fits-in-reg? (Sig.sB s)) (decodeWs (SigOpInfo.baseA (Sig.info s)) ws)

  record RegEx (s : Sig) (ws : List (StoredValue FS)) (m : Mem) : Set where
    field
      r-dec  : present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true
      r-word : proj₁ (opRun s ws 1 m) ≡ rAns s ws ∷ []
      r-al   : Mem.alloc (proj₂ (opRun s ws 1 m)) ≡ Mem.alloc m
      r-hlt  : LocState.halted (Mem.loc (proj₂ (opRun s ws 1 m))) ≡ LocState.halted (Mem.loc m)
      r-flt  : LocState.faulted (Mem.loc (proj₂ (opRun s ws 1 m))) ≡ LocState.faulted (Mem.loc m)
      r-lft  : LocState.left (Mem.loc (proj₂ (opRun s ws 1 m))) ≡ LocState.left (Mem.loc m)
      r-log  : LocState.ev-log (Mem.loc (proj₂ (opRun s ws 1 m))) ≡ LocState.ev-log (Mem.loc m)
      r-pub  : ∀ l → Pub l → readLoc (Mem.loc (proj₂ (opRun s ws 1 m))) l ≡ readLoc (Mem.loc m) l

  -- ★ (D816) a register SigOp's residue at the VCode step: its argument decodes (the step is then its value, the
  -- memory untouched: `VCode.Syntax.Step.wordRun`)
  RegD : Sig → List (StoredValue FS) → Set
  RegD s ws = present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws) ≡ true

  -- (plan 0.159 route 1) the add at the VCode step, at any frame: a word SigOp whose argument decodes (it steps with no
  -- frame, D816)
  -- (a record: a goal's `RegX` gives a lemma its SigOp and words)
  record RegX (s : Sig) (ws : List (StoredValue FS)) (m : Mem) : Set where
    constructor regx
    field
      x-word : Step.pureW {FS} {ℕ} Data.Nat._≟_ ldConst s ≡ true
      x-dec  : RegD s ws

  -- the answer is a literal
  private
    res-ns : ∀ {B} (f : Once.Type.FitsInReg B) r → NS (rSigopRes {FS} f r)
    res-ns f (returns v) = ns-lit
    res-ns f stopped     = ns-lit

  rv-ns : ∀ {A B} (si : SigOpInfo A B) e f (a : Maybe _) → NS (rSigopVal {FS} si e f a)
  rv-ns si Pure        (just f) (just (a , _)) = res-ns f _
  rv-ns si Pure        (just f) nothing        = ns-lit
  rv-ns si Pure        nothing  a              = ns-lit
  rv-ns si (Emits x)   f        a              = ns-lit
  rv-ns si (Halts x)   f        a              = ns-lit
  rv-ns si Answers     f        a              = ns-lit

------------------------------------------------------------------------
-- ★ THE FLAT SIDE
------------------------------------------------------------------------

module RSigStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; opRun; stepI; Env; set; gets)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (vopRun; wordRun; pureW)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs; Post; module Post; module At)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open FreeStep ldConst k ro B owner fb col us using (get-eq)
  open BufStep ldConst k ro B owner fb col us using (Rd; rd-same)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC; opRegs; opAt; opKn; okO; opLd; noMem; spillRegs; spillFor; inReg; gp; sl; get; consR; vopReg; Mem′; litsM; litO)
  open RegAns ldConst using (RegEx; module RegEx; rAns; RegD)
  open Once.LinCore.VCode.Emit.Op.Kinds fmt {FS} ldConst k ro using (reg-word)

  -- the free registers `opRegs` hands along
  data FreeL : List AbstractReg → Set where
    f0 : FreeL []
    f1 : FreeL (Input1 ∷ [])
    f2 : FreeL (Output ∷ Input1 ∷ [])

  inO inI : ∀ {fr} → FreeL fr → Bool
  inO f0 = false
  inO f1 = false
  inO f2 = true
  inI f0 = false
  inI f1 = true
  inI f2 = true

  -- ★ (D652) a word in memory, read through `Gp cb`: a heap pointer, the word at offset `kk`
  MemW : FlatState → ℕ → ℕ → StoredValue FS → Set
  MemW fs cb kk w = Σ _ λ hl → Registers.gp (LocState.regs (floc fs)) cb ≡ SV-Ptr (AtDynamic hl)
                    × regRd (floc fs) (Gp cb) ≡ true × LocState.heapMem (floc fs) (offsetHL hl kk) ≡ just w

  -- an operand's word: its name's location, or (D635) the memory word `mf` gives it, the target reading it
  -- where the emission does
  -- (prototype) or a literal `n`: its word as a load of the literal makes it (`LitW`), the word the
  -- target reads as the immediate (`lit-agree`: both the literal at the target's width)
  lit-agree : ∀ n → atTarget (fs-numerics FS) {0} Int n ≡ lit-value fits-int (Data.Integer.+ n)
  lit-agree n = refl

  LitW : ℕ → StoredValue FS → Set
  LitW n w = w ≡ SV-Lit fits-int (lit-value fits-int (Data.Integer.+ n))

  OpRd : Mem′ → FlatState → ℕ → StoredValue FS → Set
  OpRd nothing                    fs a w = rdC fs (col a) ≡ just w
  OpRd (just (ro-at (Gp cb) kk))  fs a w = MemW fs cb kk w × (RegOps.mem-opnd ro ≡ true → FrameSemantics.fs-memop FS ≡ true)
  OpRd (just (ro-at Input1 kk))   fs a w = ⊥
  OpRd (just (ro-at Output kk))   fs a w = ⊥
  OpRd (just (ro-lit n))          fs a w = LitW n w × (RegOps.imm-opnd ro ≡ true → FrameSemantics.fs-immop FS ≡ true)
  OpRd (just (ro-reg r))          fs a w = ⊥

  RdM : (ℕ → Mem′) → FlatState → List ℕ → List (StoredValue FS) → Set
  RdM mf fs []       []       = ⊤
  RdM mf fs (a ∷ as) (w ∷ ws) = OpRd (mf a) fs a w × RdM mf fs as ws
  RdM mf fs []       (_ ∷ _)  = ⊥
  RdM mf fs (_ ∷ _)  []       = ⊥

  rd-noMem : ∀ fs as ws → Rd fs as ws → RdM noMem fs as ws
  rd-noMem fs []       []       r        = tt
  rd-noMem fs (a ∷ as) (w ∷ ws) (r₁ , r) = r₁ , rd-noMem fs as ws r
  rd-noMem fs []       (_ ∷ _)  ()
  rd-noMem fs (_ ∷ _)  []       ()

  -- the state with `Input1` and `Output` rewritten
  fsW : FlatState → StoredValue FS → Bool → StoredValue FS → Bool → ℕ → FlatState
  fsW fs i₁ bi o₁ bo n = record fs { floc = record (floc fs) { regs = record (LocState.regs (floc fs)) { input1 = i₁ ; in1-ok = bi ; output = o₁ ; out-ok = bo } } ; fpc = n }

  -- ★ the operands' loads: the spill registers rewritten, the operands' words read off the end, the gate's checks
  record Loaded {fr} (F : FreeL fr) (fs : FlatState) (c : AbstractTrace) (ars : List ROpnd) (ws : List (StoredValue FS)) : Set where
    field
      i₁ o₁  : StoredValue FS
      bi bo  : Bool
      pc     : ℕ
      run-eq : runS c fs ≡ fsW fs i₁ bi o₁ bo pc
      keepI  : inI F ≡ false → i₁ ≡ Registers.input1 (LocState.regs (floc fs))
      keepBi : inI F ≡ false → bi ≡ Registers.in1-ok (LocState.regs (floc fs))
      keepO  : inO F ≡ false → o₁ ≡ Registers.output (LocState.regs (floc fs))
      keepBo : inO F ≡ false → bo ≡ Registers.out-ok (LocState.regs (floc fs))
      words  : opndWords (floc (fsW fs i₁ bi o₁ bo pc)) ars ≡ just ws
      gated  : opnds-gated (falloc fs) (floc (fsW fs i₁ bi o₁ bo pc)) ars ≡ true
      fit    : opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) ars ≡ true
      -- (the x86 divide) with no spill register given, no operand in `Output`/`Input1`
      off    : inI F ∨ offIO ars ≡ true

  LdOK : ∀ {fr} → FreeL fr → FlatState → List (StoredValue FS) → Maybe (AbstractTrace × List ROpnd) → Set
  LdOK F fs ws nothing          = ⊤
  LdOK F fs ws (just (c , ars)) = Loaded F fs c ars ws

  private
    fit-reg : ∀ b i r os → opnds-fit b i os ≡ true → opnds-fit b i (ro-reg r ∷ os) ≡ true
    fit-reg true  i r os q = refl
    fit-reg false i r os q = q

    fit-lit : ∀ b n os → opnds-fit b true os ≡ true → opnds-fit b true (ro-lit n ∷ os) ≡ true
    fit-lit true  n os q = refl
    fit-lit false n os q = q

    fit-nil : ∀ b i → opnds-fit b i [] ≡ true
    fit-nil true  i = refl
    fit-nil false i = refl

    -- a register operand in front
    cons-reg : ∀ {fr} (F : FreeL fr) fs a w ws → opndWord {FS} (floc fs) (ro-reg (gp a)) ≡ just w
             → ∀ M → LdOK F fs ws M → LdOK F fs (w ∷ ws) (consR (ro-reg (gp a)) [] M)
    cons-reg F fs a w ws ow nothing          L = tt
    cons-reg F fs a w ws ow (just (c , ars)) L = record
      { i₁ = Loaded.i₁ L ; o₁ = Loaded.o₁ L ; bi = Loaded.bi L ; bo = Loaded.bo L ; pc = Loaded.pc L ; run-eq = Loaded.run-eq L
      ; keepI = Loaded.keepI L ; keepO = Loaded.keepO L ; keepBi = Loaded.keepBi L ; keepBo = Loaded.keepBo L
      ; words = cong₂ consW ow (Loaded.words L) ; gated = Loaded.gated L ; fit = fit-reg (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) (gp a) ars (Loaded.fit L) ; off = Loaded.off L }

    -- (D635) a memory operand, read in place
    cons-at : ∀ {fr} (F : FreeL fr) fs cb kk w ws → MemW fs cb kk w → FrameSemantics.fs-memop FS ≡ true
            → ∀ M → LdOK F fs ws M → LdOK F fs (w ∷ ws) (consR (ro-at (Gp cb) kk) [] M)
    cons-at F fs cb kk w ws mw mo nothing          L = tt
    cons-at F fs cb kk w ws (hl , rr , rd , hm) mo (just (c , ars)) L = record
      { i₁ = Loaded.i₁ L ; o₁ = Loaded.o₁ L ; bi = Loaded.bi L ; bo = Loaded.bo L ; pc = Loaded.pc L ; run-eq = Loaded.run-eq L
      ; keepI = Loaded.keepI L ; keepO = Loaded.keepO L ; keepBi = Loaded.keepBi L ; keepBo = Loaded.keepBo L
      ; words = cong₂ consW (subst (λ Y → ifRd Y (atWord sF kk (Registers.gp rg cb)) ≡ just w) (sym rd) (trans (cong (atWord sF kk) rr) hm)) (Loaded.words L)
      ; gated = subst (λ v → present (ExecFinal.frame-gate {FS} (falloc fs) kk (sv-as-loc v)) ∧ opnds-gated (falloc fs) sF ars ≡ true) (sym rr) (Loaded.gated L)
      ; fit = subst (λ b → opnds-fit b (FrameSemantics.fs-immop FS) (ro-at (Gp cb) kk ∷ ars) ≡ true) (sym mo) refl ; off = Loaded.off L }
      where
        rg = LocState.regs (floc fs)
        sF = floc (fsW fs (Loaded.i₁ L) (Loaded.bi L) (Loaded.o₁ L) (Loaded.bo L) (Loaded.pc L))

    -- a literal operand, the target reading the immediate (D917: at its immediate flag)
    cons-lit : ∀ {fr} (F : FreeL fr) fs n w ws → LitW n w → FrameSemantics.fs-immop FS ≡ true
             → ∀ M → LdOK F fs ws M → LdOK F fs (w ∷ ws) (consR (ro-lit n) [] M)
    cons-lit F fs n w ws ew mo nothing          L = tt
    cons-lit F fs n w ws ew mo (just (c , ars)) L = record
      { i₁ = Loaded.i₁ L ; o₁ = Loaded.o₁ L ; bi = Loaded.bi L ; bo = Loaded.bo L ; pc = Loaded.pc L ; run-eq = Loaded.run-eq L
      ; keepI = Loaded.keepI L ; keepO = Loaded.keepO L ; keepBi = Loaded.keepBi L ; keepBo = Loaded.keepBo L
      ; words = cong₂ consW (cong just (sym ew)) (Loaded.words L)
      ; gated = Loaded.gated L
      ; fit = subst (λ i → opnds-fit (FrameSemantics.fs-memop FS) i (ro-lit n ∷ ars) ≡ true) (sym mo)
                (fit-lit (FrameSemantics.fs-memop FS) n ars (subst (λ i → opnds-fit (FrameSemantics.fs-memop FS) i ars ≡ true) mo (Loaded.fit L)))
      ; off = Loaded.off L }

    -- a word loaded into `Input1` (`Output` already taken, or `Input1` the last)
    cons-i : ∀ fs fsY src w ws → (∀ c′ → runS (instr-load src Input1 ∷ c′) fs ≡ runS c′ fsY)
           → fsY ≡ record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Input1 w } ; fpc = suc (fpc fs) }
           → ∀ M → LdOK f0 fsY ws M → LdOK f1 fs (w ∷ ws) (consR (ro-reg Input1) (instr-load src Input1 ∷ []) M)
    cons-i fs fsY src w ws ld refl nothing          L = tt
    cons-i fs fsY src w ws ld refl (just (c , ars)) L = record
      { i₁ = Loaded.i₁ L ; o₁ = Loaded.o₁ L ; bi = Loaded.bi L ; bo = Loaded.bo L ; pc = Loaded.pc L
      ; run-eq = trans (ld c) (Loaded.run-eq L)
      ; keepI = λ () ; keepBi = λ ()
      ; keepO = λ _ → Loaded.keepO L refl ; keepBo = λ _ → Loaded.keepBo L refl
      ; words = cong₂ consW (cong₂ (λ b v → ifRd b (just v)) (Loaded.keepBi L refl) (Loaded.keepI L refl)) (Loaded.words L) ; gated = Loaded.gated L ; fit = fit-reg (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) Input1 ars (Loaded.fit L) ; off = refl }

    cons-o : ∀ fs fsY src w ws → (∀ c′ → runS (instr-load src Output ∷ c′) fs ≡ runS c′ fsY)
           → fsY ≡ record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Output w } ; fpc = suc (fpc fs) }
           → ∀ M → LdOK f1 fsY ws M → LdOK f2 fs (w ∷ ws) (consR (ro-reg Output) (instr-load src Output ∷ []) M)
    cons-o fs fsY src w ws ld refl nothing          L = tt
    cons-o fs fsY src w ws ld refl (just (c , ars)) L = record
      { i₁ = Loaded.i₁ L ; o₁ = Loaded.o₁ L ; bi = Loaded.bi L ; bo = Loaded.bo L ; pc = Loaded.pc L
      ; run-eq = trans (ld c) (Loaded.run-eq L)
      ; keepI = λ () ; keepBi = λ ()
      ; keepO = λ () ; keepBo = λ ()
      ; words = cong₂ consW (cong₂ (λ b v → ifRd b (just v)) (Loaded.keepBo L refl) (Loaded.keepO L refl)) (Loaded.words L) ; gated = Loaded.gated L ; fit = fit-reg (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) Output ars (Loaded.fit L) ; off = refl }

  -- ★ (D637) a memory word loaded into `r`: the code after it runs as from the state with `r` holding it
  ldp-eq : ∀ r cb kk w fs T → reg-in r ≡ true → LocState.halted (floc fs) ≡ false → MemW fs cb kk w
         → runS (instr-load (s-word (p-at (Gp cb) kk)) r ∷ T) fs
           ≡ runS T (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) r w } ; fpc = suc (fpc fs) })
  ldp-eq r cb kk w fs T ri h (hl , rr , rd , hm) =
    subst (λ b′ → (if b′ then fs else runS T (flat-step-straight i fs)) ≡ runS T fsX) (sym h)
      (cong (λ L → runS T (record fs { floc = L ; fpc = suc (fpc fs) })) loc-eq)
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      i  = instr-load (s-word (p-at (Gp cb) kk)) r
      fsX = record fs { floc = record s₀ { regs = writeReg rg r w } ; fpc = suc (fpc fs) }
      loc-eq : reg-guard (regRd s₀ (Gp cb) ∧ reg-in r) s₀ (ExecFinal.exec-load-at-resolved {FS} kk r (ExecFinal.frame-gate {FS} al kk (sv-as-loc (Registers.gp rg cb))) s₀)
             ≡ record s₀ { regs = writeReg rg r w }
      loc-eq = subst (λ Y → reg-guard Y s₀ (ExecFinal.exec-load-at-resolved {FS} kk r (ExecFinal.frame-gate {FS} al kk (sv-as-loc (Registers.gp rg cb))) s₀)
                            ≡ record s₀ { regs = writeReg rg r w }) (sym (∧-t rd ri))
                 (trans (cong (λ v → ExecFinal.exec-load-at-resolved {FS} kk r (ExecFinal.frame-gate {FS} al kk (sv-as-loc v)) s₀) rr)
                        (cong (λ mv → ExecFinal.exec-load-with-value {FS} r mv s₀) hm))

  -- (prototype) a literal loaded into `r`
  ldc-eq : ∀ r n w fs T → reg-in r ≡ true → LocState.halted (floc fs) ≡ false → w ≡ SV-Lit fits-int (lit-value fits-int (Data.Integer.+ n))
         → runS (instr-load (s-const fits-int (Data.Integer.+ n)) r ∷ T) fs
           ≡ runS T (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) r w } ; fpc = suc (fpc fs) })
  ldc-eq r n w fs T ri h ew =
    subst (λ b′ → (if b′ then fs else runS T (flat-step-straight (instr-load (s-const fits-int (Data.Integer.+ n)) r) fs))
                  ≡ runS T (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) r w } ; fpc = suc (fpc fs) })) (sym h)
      (subst (λ Y → runS T (record fs { floc = reg-guard Y (floc fs) (record (floc fs) { regs = writeReg (LocState.regs (floc fs)) r (SV-Lit fits-int (lit-value fits-int (Data.Integer.+ n))) }) ; fpc = suc (fpc fs) })
                    ≡ runS T (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) r w } ; fpc = suc (fpc fs) })) (sym ri)
         (cong (λ v → runS T (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) r v } ; fpc = suc (fpc fs) })) (sym ew)))

  private
    opRd-I : ∀ M fs a w x → OpRd M fs a w → OpRd M (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Input1 x } ; fpc = suc (fpc fs) }) a w
    opRd-I nothing                   fs a w x q = q
    opRd-I (just (ro-at (Gp cb) kk)) fs a w x q = q
    opRd-I (just (ro-at Input1 kk))  fs a w x ()
    opRd-I (just (ro-at Output kk))  fs a w x ()
    opRd-I (just (ro-lit n))         fs a w x q = q
    opRd-I (just (ro-reg r))         fs a w x ()

    opRd-O : ∀ M fs a w x → OpRd M fs a w → OpRd M (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Output x } ; fpc = suc (fpc fs) }) a w
    opRd-O nothing                   fs a w x q = q
    opRd-O (just (ro-at (Gp cb) kk)) fs a w x q = q
    opRd-O (just (ro-at Input1 kk))  fs a w x ()
    opRd-O (just (ro-at Output kk))  fs a w x ()
    opRd-O (just (ro-lit n))         fs a w x q = q
    opRd-O (just (ro-reg r))         fs a w x ()

    rdm-I : ∀ mf fs as ws x → RdM mf fs as ws → RdM mf (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Input1 x } ; fpc = suc (fpc fs) }) as ws
    rdm-I mf fs []       []       x r        = tt
    rdm-I mf fs (a ∷ as) (w ∷ ws) x (r₁ , r) = opRd-I (mf a) fs a w x r₁ , rdm-I mf fs as ws x r
    rdm-I mf fs []       (_ ∷ _)  x ()
    rdm-I mf fs (_ ∷ _)  []       x ()

    rdm-O : ∀ mf fs as ws x → RdM mf fs as ws → RdM mf (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Output x } ; fpc = suc (fpc fs) }) as ws
    rdm-O mf fs []       []       x r        = tt
    rdm-O mf fs (a ∷ as) (w ∷ ws) x (r₁ , r) = opRd-O (mf a) fs a w x r₁ , rdm-O mf fs as ws x r
    rdm-O mf fs []       (_ ∷ _)  x ()
    rdm-O mf fs (_ ∷ _)  []       x ()

  -- ★★ the loads of `opRegs mf`, from a running state whose operands read their words
  ld-go : ∀ {fr} (F : FreeL fr) mf as ws fs → LocState.halted (floc fs) ≡ false → (∀ n → FitsC (col n) fs) → RdM mf fs as ws
        → LdOK F fs ws (opRegs mf fr as)
  ld-go F mf []       []       fs h Fi rd = record
    { i₁ = Registers.input1 (LocState.regs (floc fs)) ; o₁ = Registers.output (LocState.regs (floc fs)) ; bi = Registers.in1-ok (LocState.regs (floc fs)) ; bo = Registers.out-ok (LocState.regs (floc fs)) ; pc = fpc fs
    ; run-eq = refl ; keepI = λ _ → refl ; keepO = λ _ → refl ; keepBi = λ _ → refl ; keepBo = λ _ → refl ; words = refl ; gated = refl ; fit = fit-nil (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) ; off = ∨-zeroʳ (inI F) }
  ld-go F mf []       (_ ∷ _)  fs h Fi ()
  ld-go F mf (_ ∷ _)  []       fs h Fi ()
  ld-go {fr} F mf (a ∷ as) (w ∷ ws) fs h Fi (ra , rd) = at (mf a) ra
    where
      rg = LocState.regs (floc fs)
      ca = col a
      fsR : AbstractReg → FlatState
      fsR r = record fs { floc = record (floc fs) { regs = writeReg rg r w } ; fpc = suc (fpc fs) }
      -- a word into the spill registers left, by `ld r` (`Input1`, or `Output` then `Input1`)
      spill : ∀ src → (∀ r → reg-in r ≡ true → ∀ c′ → runS (instr-load src r ∷ c′) fs ≡ runS c′ (fsR r))
            → ∀ {fr′} (F′ : FreeL fr′) → LdOK F′ fs (w ∷ ws) (opLd mf src fr′ as)
      spill src ld f0 = tt
      spill src ld f1 = cons-i fs (fsR Input1) src w ws (ld Input1 refl) refl (opRegs mf [] as) (ld-go f0 mf as ws (fsR Input1) h Fi (rdm-I mf fs as ws w rd))
      spill src ld f2 = cons-o fs (fsR Output) src w ws (ld Output refl) refl (opRegs mf (Input1 ∷ []) as) (ld-go f1 mf as ws (fsR Output) h Fi (rdm-O mf fs as ws w rd))
      at : ∀ M → OpRd M fs a w → LdOK F fs (w ∷ ws) (opAt mf M a fr as)
      at nothing ra′ = go (inReg a) refl
        where
          src = s-word (p-slot (sl a))
          ld : inReg a ≡ false → ∀ r → reg-in r ≡ true → ∀ c′ → runS (instr-load src r ∷ c′) fs ≡ runS c′ (fsR r)
          ld e r ri c′ = trans (cong (λ b → runS ((if b then instr-load (s-reg (gp a)) r else instr-load src r) ∷ c′) fs) (sym e))
                               (get-eq r a w fs c′ ri h (Fi a) ra′)
          ow : inReg a ≡ true → opndWord {FS} (floc fs) (ro-reg (gp a)) ≡ just w
          ow e = let ov = okval (Registers.gp-ok rg ca) (Registers.gp rg ca) w
                                (subst (λ b → (if b then (if Registers.gp-ok rg ca then just (Registers.gp rg ca) else nothing)
                                               else readLoc (floc fs) (AtStack (cur (falloc fs)) (slot k B ca))) ≡ just w) e ra′) in
                 subst (λ Y → ifRd Y (just (Registers.gp rg ca)) ≡ just w) (sym (∧-t (proj₁ (Fi a) e) (proj₁ ov))) (cong just (proj₂ ov))
          go : ∀ b → inReg a ≡ b
             → LdOK F fs (w ∷ ws) (if b then consR (ro-reg (gp a)) [] (opRegs mf fr as) else opLd mf src fr as)
          go true  e = cons-reg F fs a w ws (ow e) (opRegs mf fr as) (ld-go F mf as ws fs h Fi rd)
          go false e = spill src (ld e) F
      at (just (ro-at (Gp cb) kk)) (mw , mo) = mop (RegOps.mem-opnd ro) refl
        where
          mop : ∀ b → RegOps.mem-opnd ro ≡ b → LdOK F fs (w ∷ ws) (opKn mf b (ro-at (Gp cb) kk) fr as)
          mop true  e = cons-at F fs cb kk w ws mw (mo e) (opRegs mf fr as) (ld-go F mf as ws fs h Fi rd)
          mop false e = spill (s-word (p-at (Gp cb) kk)) (λ r ri c′ → ldp-eq r cb kk w fs c′ ri h mw) F
      at (just (ro-at Input1 kk)) ()
      at (just (ro-at Output kk)) ()
      at (just (ro-lit n)) (lw , io) = lop (RegOps.imm-opnd ro) refl
        where
          lop : ∀ b → RegOps.imm-opnd ro ≡ b → LdOK F fs (w ∷ ws) (opKn mf b (ro-lit n) fr as)
          lop true  e = cons-lit F fs n w ws lw (io e) (opRegs mf fr as) (ld-go F mf as ws fs h Fi rd)
          lop false e = spill (s-const fits-int (Data.Integer.+ n)) (λ r ri c′ → ldc-eq r n w fs c′ ri h lw) F
      at (just (ro-reg r)) ()

  ----------------------------------------------------------------------
  -- ★★ the `r-sigop`: its gate passes, its answer in the result's location
  ----------------------------------------------------------------------

  gate-r : ∀ {A Bt} (si : SigOpInfo A Bt) ars d (sL : LocState FS) al ws
         → opnds-gated al sL ars ≡ true → opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) ars ≡ true → opndWords sL ars ≡ just ws
         → present (decodeWs (SigOpInfo.baseA si) ws) ≡ true → regIn FS d ≡ true → FrameSemantics.fs-rsig FS si (litsOf ars) ≡ true
         → rk-ok (FrameSemantics.fs-rkill FS si (litsOf ars)) ars d ≡ true
         → FlatMachine.gate-ok {FS} (instr-reg-op (r-sigop si ars d)) sL al ≡ true
  gate-r si ars d sL al ws gd ft wd pd ri rs rk =
    ∧-t gd (∧-t (subst (λ o → present (decodeM (SigOpInfo.baseA si) o) ≡ true) (sym wd) pd) (∧-t ri (∧-t rs (∧-t ft rk))))

  -- (the x86 divide) the kill's gate: no operand in `Output`/`Input1` where the code writes them
  rk-t : ∀ as d → offIO as ≡ true → isIn1 d ≡ false → rk-ok true as d ≡ true
  rk-t as d o i = cong₂ (λ x y → x ∧ not y) o i

  -- an r-sigop's spill registers by the kill (`Emit.spillFor`), none where it kills
  freeFor : ∀ b → FreeL (if b then [] else Output ∷ Input1 ∷ [])
  freeFor true  = f0
  freeFor false = f2

  rk-from : ∀ b {ars} → inI (freeFor b) ∨ offIO ars ≡ true → ∀ {b′} → b′ ≡ b → ∀ d → isIn1 d ≡ false → rk-ok b′ ars d ≡ true
  rk-from true  {ars} o refl d i = rk-t ars d o i
  rk-from false       o refl d i = refl

  rsig-post : ∀ {A Bt} (si : SigOpInfo A Bt) ars ws r m fsL → MemRel B m fsL → LocState.halted (floc fsL) ≡ false → FitsC (col r) fsL
            → opnds-gated (falloc fsL) (floc fsL) ars ≡ true → opnds-fit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS) ars ≡ true
            → opndWords (floc fsL) ars ≡ just ws → present (decodeWs (SigOpInfo.baseA si) ws) ≡ true
            → FrameSemantics.fs-rsig FS si (litsOf ars) ≡ true
            → (∀ d → isIn1 d ≡ false → rk-ok (FrameSemantics.fs-rkill FS si (litsOf ars)) ars d ≡ true)
            → Post m fsL (runS (if inReg r then instr-reg-op (r-sigop si ars (gp r)) ∷ []
                                else instr-reg-op (r-sigop si ars Output) ∷ store-at-slot (sl r) ∷ []) fsL) r
                   (rSigopVal si (effect si) (fits-in-reg? Bt) (decodeWs (SigOpInfo.baseA si) ws))
  rsig-post {A} {Bt} si ars ws r m fsL R h Fr gd ft wd pd rs rkd = go (col r <ᵇ k) refl
    where
      v  = rSigopVal si (effect si) (fits-in-reg? Bt) (decodeWs (SigOpInfo.baseA si) ws)
      open At m fsL R h r v using (postGpK; postSl)
      s₀ = floc fsL
      rg = LocState.regs s₀
      kb = FrameSemantics.fs-rkill FS si (litsOf ars)
      al = falloc fsL
      cr = col r
      jr = slot k B cr
      x′ = rSigopVal si (effect si) (fits-in-reg? Bt) (decodeM (SigOpInfo.baseA si) (opndWords s₀ ars))
      xe : x′ ≡ v
      xe = cong (λ o → rSigopVal si (effect si) (fits-in-reg? Bt) (decodeM (SigOpInfo.baseA si) o)) wd
      op : AbstractReg → AbstractInstr
      op d = instr-reg-op (r-sigop si ars d)
      gt : ∀ d → regIn FS d ≡ true → isIn1 d ≡ false → FlatMachine.gate-ok {FS} (op d) s₀ al ≡ true
      gt d ri i1 = gate-r si ars d s₀ al ws gd ft wd pd ri rs (rkd d i1)
      f₁ : FlatState
      f₁ = record fsL { floc = record s₀ { regs = writeReg (rkill kb rg) Output x′ } ; fpc = suc (fpc fsL) }
      go : ∀ b → (cr <ᵇ k) ≡ b → Post m fsL (runS (if b then op (Gp cr) ∷ [] else op Output ∷ store-at-slot jr ∷ []) fsL) r v
      go true ed =
        subst (λ b′ → Post m fsL (if b′ then fsL else flat-step-straight (op (Gp cr)) fsL) r v) (sym h)
          (subst (λ G → Post m fsL (straight-at G (op (Gp cr)) fsL) r v) (sym (gt (Gp cr) (proj₁ Fr ed) refl))
             (postGpK kb x′ xe ed (suc (fpc fsL))))
      go false ed =
        subst (λ b′ → Post m fsL (if b′ then fsL else runS (store-at-slot jr ∷ []) (flat-step-straight (op Output) fsL)) r v) (sym h)
          (subst (λ G → Post m fsL (runS (store-at-slot jr ∷ []) (straight-at G (op Output) fsL)) r v) (sym (gt Output refl refl))
            (subst (λ b′ → Post m fsL (if b′ then f₁ else flat-step-straight (store-at-slot jr) f₁) r v) (sym h)
               (subst (λ G → Post m fsL (straight-at G (store-at-slot jr) f₁) r v) (sym (proj₂ Fr ed))
                  (postSl (writeReg (rkill kb rg) Output x′) refl refl x′ xe ed (suc (suc (fpc fsL)))))))

  ----------------------------------------------------------------------
  -- ★★★ THE REGISTER SIGOP'S STEP, its names
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (sets; faultM)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; def-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
  open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
  open OpStep ldConst k ro B owner fb col us using (gets-rd)
  module E = Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro

  -- the code after the loads
  tailR : Sig → List ROpnd → ℕ → AbstractTrace
  tailR s ars r = if inReg r then instr-reg-op (r-sigop (Sig.info s) ars (gp r)) ∷ []
                  else instr-reg-op (r-sigop (Sig.info s) ars Output) ∷ store-at-slot (sl r) ∷ []

  ins-reg : ∀ s as r c ars → E.regSig s ≡ true → opRegs noMem (spillFor s (litsM noMem as)) as ≡ just (c , ars)
          → insC (vop s as (r ∷ [])) ≡ c ++ tailR s ars r
  ins-reg s as r c ars rg oe =
    trans (cong (λ b → if b then vopReg s as (r ∷ []) (opRegs noMem (spillFor s (litsM noMem as)) as) else InFun.vopBuf owner B fb col us s as (r ∷ [])) rg)
          (cong (vopReg s as (r ∷ [])) oe)

  -- (D816) a register SigOp's VCode step is its value, the memory untouched
  st-reg : ∀ s as r (e : Env) m {ws} → pureW s ≡ true → gets e as ≡ just ws → RegD s ws
         → stepI (vop s as (r ∷ [])) e m ≡ (set e r (rAns s ws) , m)
  st-reg s as r e m {ws} pw g D =
    trans (cong (Data.Maybe.maybe′ (λ ws′ → sets e (r ∷ []) (proj₁ (vopRun s ws′ 1 m)) , proj₂ (vopRun s ws′ 1 m)) (e , faultM m)) g)
          (trans (cong (λ b → sets e (r ∷ []) (proj₁ (if b then wordRun s ws m else opRun s ws 1 m))
                            , proj₂ (if b then wordRun s ws m else opRun s ws 1 m)) pw)
                 (cong (λ b → set e r (rAns s ws) , (if b then m else faultM m)) D))

  -- ★ (D652) the loads (any operand map), the `r-sigop`, the result's store: from a running state whose
  -- operands read their words, the residue's answer in the result's location
  rsig-run : ∀ mf s as r c ars (e : Env) m fs {ws} {Lin out : List ℕ}
           → opRegs mf (spillFor s (litsM mf as)) as ≡ just (c , ars) → RdM mf fs as ws → RegD s ws
           → FrameSemantics.fs-rsig FS (Sig.info s) (litsOf ars) ≡ true
           → FrameSemantics.fs-rkill FS (Sig.info s) (litsOf ars) ≡ RegOps.rkill ro (Sig.info s) (litsM mf as)
           → MemRel B m fs → LocState.halted (floc fs) ≡ false → (∀ n → FitsC (col n) fs)
           → NamesAt e fs Lin
           → (∀ n → memN n out ≡ true → n ≢ r → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ r → col n ≢ col r)
           → MemRel B m (runS (c ++ tailR s ars r) fs)
             × NamesAt (set e r (rAns s ws)) (runS (c ++ tailR s ars r) fs) out × LocState.halted (floc (runS (c ++ tailR s ars r) fs)) ≡ false
  rsig-run mf s as r c ars e m fs {ws} {Lin} {out} oe rd D rs rk R h Fi nm live sep =
    subst (λ f → MemRel B m f × NamesAt (set e r v) f out × LocState.halted (floc f) ≡ false) (sym fs-eq)
      (Post.rel PO , def-step {e} {fs} {fsE} {r} {v} {Lin} {out} nm (Post.at-d PO) (Post.others PO) live sep , Post.runs PO)
    where
      v  = rAns s ws
      T  = tailR s ars r
      bK = RegOps.rkill ro (Sig.info s) (litsM mf as)
      Ld : Loaded (freeFor bK) fs c ars ws
      Ld = subst (LdOK (freeFor bK) fs ws) oe (ld-go (freeFor bK) mf as ws fs h Fi rd)
      fsL = fsW fs (Loaded.i₁ Ld) (Loaded.bi Ld) (Loaded.o₁ Ld) (Loaded.bo Ld) (Loaded.pc Ld)
      RL : MemRel B m fsL
      RL = rel-flat R _ (Loaded.pc Ld)
      PO = rsig-post (Sig.info s) ars ws r m fsL RL h (Fi r) (Loaded.gated Ld) (Loaded.fit Ld) (Loaded.words Ld) D rs (rk-from bK (Loaded.off Ld) rk)
      fsE = runS T fsL
      fs-eq : runS (c ++ T) fs ≡ fsE
      fs-eq = trans (runS-++ c T fs) (cong (runS T) (Loaded.run-eq Ld))

  vopR-step : ∀ s as r c ars (e : Env) m fs {ws} {Lin out : List ℕ}
            → E.regSig s ≡ true → opRegs noMem (spillFor s (litsM noMem as)) as ≡ just (c , ars) → gets e as ≡ just ws → RegD s ws
            → (∀ ls → FrameSemantics.fs-rsig FS (Sig.info s) ls ≡ true)
            → FrameSemantics.fs-rkill FS (Sig.info s) (litsOf ars) ≡ RegOps.rkill ro (Sig.info s) (litsM noMem as)
            → MemRel B m fs → LocState.halted (floc fs) ≡ false → (∀ n → FitsC (col n) fs)
            → (∀ n → memN n as ≡ true → memN n Lin ≡ true) → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ r → memN n Lin ≡ true) → (∀ n → memN n out ≡ true → n ≢ r → col n ≢ col r)
            → let st = stepI (vop s as (r ∷ [])) e m ; fs′ = runS (insC (vop s as (r ∷ []))) fs in
              MemRel B (proj₂ st) fs′ × NamesAt (proj₁ st) fs′ out × LocState.halted (floc fs′) ≡ false
  vopR-step s as r c ars e m fs {ws} {Lin} {out} rg oe g D rsI rk R h Fi uz nm live sep =
    subst (λ z → MemRel B (proj₂ z) fs′ × NamesAt (proj₁ z) fs′ out × LocState.halted (floc fs′) ≡ false) (sym (st-reg s as r e m (reg-word s rg) g D))
      (subst (λ f → MemRel B m f × NamesAt (set e r (rAns s ws)) f out × LocState.halted (floc f) ≡ false)
             (sym (cong (λ t → runS t fs) (ins-reg s as r c ars rg oe)))
             (rsig-run noMem s as r c ars e m fs {ws} {Lin} {out} oe (rd-noMem fs as ws (gets-rd e as {ws} {fs} {Lin} g uz nm)) D (rsI (litsOf ars)) rk R h Fi nm live sep))
    where
      fs′ = runS (insC (vop s as (r ∷ []))) fs

  ----------------------------------------------------------------------
  -- ★ (plan 0.159) the emitted operands carry the literals the emission saw (`litsM`), on a target that
  -- takes immediates: what the machine's gate reads (`litsOf`) is what the emission decided on
  ----------------------------------------------------------------------

  consV : ∀ o t mx {c ars} → consR o t mx ≡ just (c , ars) → Σ _ λ c′ → Σ (List ROpnd) λ ars′ → mx ≡ just (c′ , ars′) × ars ≡ o ∷ ars′
  consV o t (just (c′ , rs′)) refl = c′ , rs′ , refl , refl
  consV o t nothing ()

  litOf-O : ∀ o → litOf o ≡ litO (just o)
  litOf-O (ro-reg r)  = refl
  litOf-O (ro-at r j) = refl
  litOf-O (ro-lit n)  = refl

  tf : true ≡ false → ⊥
  tf ()

  litO-ld : RegOps.imm-opnd ro ≡ true → ∀ o → okO o ≡ false → nothing ≡ litO (just o)
  litO-ld im (ro-reg r)  ()
  litO-ld im (ro-at r j) _  = refl
  litO-ld im (ro-lit n)  ok = ⊥-elim (tf (trans (sym im) ok))

  lits-agree : RegOps.imm-opnd ro ≡ true → ∀ mf free as {c ars} → opRegs mf free as ≡ just (c , ars) → ∀ i → litsOf ars i ≡ litsM mf as i
  lits-cons : RegOps.imm-opnd ro ≡ true → ∀ mf free a as o t {c ars} → litOf o ≡ litO (mf a)
            → consR o t (opRegs mf free as) ≡ just (c , ars) → ∀ i → litsOf ars i ≡ litsM mf (a ∷ as) i
  lits-ld : RegOps.imm-opnd ro ≡ true → ∀ mf src free a as {c ars} → nothing ≡ litO (mf a)
          → opLd mf src free as ≡ just (c , ars) → ∀ i → litsOf ars i ≡ litsM mf (a ∷ as) i
  lits-at : RegOps.imm-opnd ro ≡ true → ∀ mf free a as M {c ars} → mf a ≡ M
          → opAt mf M a free as ≡ just (c , ars) → ∀ i → litsOf ars i ≡ litsM mf (a ∷ as) i
  lits-reg : RegOps.imm-opnd ro ≡ true → ∀ mf free a as b {c ars} → mf a ≡ nothing
           → (if b then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as) ≡ just (c , ars)
           → ∀ i → litsOf ars i ≡ litsM mf (a ∷ as) i
  lits-kn : RegOps.imm-opnd ro ≡ true → ∀ mf free a as o b {c ars} → mf a ≡ just o → okO o ≡ b
          → opKn mf b o free as ≡ just (c , ars) → ∀ i → litsOf ars i ≡ litsM mf (a ∷ as) i
  lits-agree im mf free []       refl i = refl
  lits-agree im mf free (a ∷ as) e    i = lits-at im mf free a as (mf a) refl e i
  lits-cons im mf free a as o t q e zero =
    trans (cong (λ z → litsOf z zero) (proj₂ (proj₂ (proj₂ (consV o t (opRegs mf free as) e))))) q
  lits-cons im mf free a as o t q e (suc i) =
    let V = consV o t (opRegs mf free as) e
    in trans (cong (λ z → litsOf z (suc i)) (proj₂ (proj₂ (proj₂ V)))) (lits-agree im mf free as (proj₁ (proj₂ (proj₂ V))) i)
  lits-ld im mf src []       a as q () i
  lits-ld im mf src (f ∷ fs) a as q e i = lits-cons im mf fs a as (ro-reg f) _ q e i
  lits-at im mf free a as nothing  mq e i = lits-reg im mf free a as (inReg a) mq e i
  lits-at im mf free a as (just o) mq e i = lits-kn im mf free a as o (okO o) mq refl e i
  lits-reg im mf free a as true  mq e i = lits-cons im mf free a as (ro-reg (gp a)) [] (cong litO (sym mq)) e i
  lits-reg im mf free a as false mq e i = lits-ld im mf _ free a as (cong litO (sym mq)) e i
  lits-kn im mf free a as o true  mq ok e i = lits-cons im mf free a as o [] (trans (litOf-O o) (cong litO (sym mq))) e i
  lits-kn im mf free a as o false mq ok e i = lits-ld im mf _ free a as (trans (litO-ld im o ok) (cong litO (sym mq))) e i

  ----------------------------------------------------------------------
  -- the code's instructions: loads, the `r-sigop`, a store
  ----------------------------------------------------------------------

  AllM : (AbstractInstr → Set) → Maybe (AbstractTrace × List ROpnd) → Set
  AllM Q nothing        = ⊤
  AllM Q (just (c , _)) = All Q c

  private
    cons-all : ∀ {Q : AbstractInstr → Set} ro′ t M → All Q t → AllM Q M → AllM Q (consR ro′ t M)
    cons-all ro′ t nothing        qt qm = tt
    cons-all ro′ t (just (c , _)) qt qm = Data.List.Relation.Unary.All.Properties.++⁺ qt qm

  ld-allM : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ mf fr as → AllM Q (opRegs mf fr as)
  ld-allM {Q} ql mf fr []       = []
  ld-allM {Q} ql mf fr (a ∷ as) = at (mf a)
    where
      ldA : ∀ src fr′ → AllM Q (opLd mf src fr′ as)
      ldA src []        = tt
      ldA src (f ∷ fr′) = cons-all (ro-reg f) (instr-load src f ∷ []) (opRegs mf fr′ as) (ql src f ∷ []) (ld-allM ql mf fr′ as)
      go : ∀ b → AllM Q (if b then consR (ro-reg (gp a)) [] (opRegs mf fr as) else opLd mf (s-word (p-slot (sl a))) fr as)
      go true  = cons-all (ro-reg (gp a)) [] (opRegs mf fr as) [] (ld-allM ql mf fr as)
      go false = ldA _ fr
      mo : ∀ b o → AllM Q (opKn mf b o fr as)
      mo true  o = cons-all o [] (opRegs mf fr as) [] (ld-allM ql mf fr as)
      mo false o = ldA _ fr
      at : ∀ M → AllM Q (opAt mf M a fr as)
      at nothing  = go (inReg a)
      at (just o) = mo (okO o) o

  ld-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → ∀ fr as → AllM Q (opRegs noMem fr as)
  ld-all ql fr as = ld-allM ql noMem fr as

  tail-all : ∀ {Q : AbstractInstr → Set} s ars r → (∀ d → Q (instr-reg-op (r-sigop (Sig.info s) ars d))) → Q (store-at-slot (sl r))
           → All Q (tailR s ars r)
  tail-all {Q} s ars r qo qs = go (inReg r)
    where
      go : ∀ b → All Q (if b then instr-reg-op (r-sigop (Sig.info s) ars (gp r)) ∷ []
                        else instr-reg-op (r-sigop (Sig.info s) ars Output) ∷ store-at-slot (sl r) ∷ [])
      go true  = qo (gp r) ∷ []
      go false = qo Output ∷ qs ∷ []

  -- the whole code
  -- (D652) over any operand map: the loads, then the tail
  vopR-allM : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ {A B} (si : SigOpInfo A B) ars d → Q (instr-reg-op (r-sigop si ars d)))
            → ∀ mf s as r c ars → Q (store-at-slot (sl r)) → opRegs mf (spillFor s (litsM mf as)) as ≡ just (c , ars) → All Q (c ++ tailR s ars r)
  vopR-allM {Q} ql qo mf s as r c ars qs oe =
    Data.List.Relation.Unary.All.Properties.++⁺ (subst (AllM Q) oe (ld-allM ql mf (spillFor s (litsM mf as)) as)) (tail-all s ars r (qo (Sig.info s) ars) qs)


  vopR-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ {A B} (si : SigOpInfo A B) ars d → Q (instr-reg-op (r-sigop si ars d)))
           → ∀ s as r c ars → Q (store-at-slot (sl r)) → E.regSig s ≡ true → opRegs noMem (spillFor s (litsM noMem as)) as ≡ just (c , ars) → All Q (insC (vop s as (r ∷ [])))
  vopR-all {Q} ql qo s as r c ars qs rg oe =
    subst (All Q) (sym (ins-reg s as r c ars rg oe)) (vopR-allM ql qo noMem s as r c ars qs oe)

------------------------------------------------------------------------
-- ★★★ (D650) THE REGISTER SIGOP IN THE JOINT
------------------------------------------------------------------------

open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; _⨾_)
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight; st-load; st-store)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; keeps-of; kp-load; kp-store)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps)
open FlatEventTrace {FS} using (chain-ctrls)

st-rsig : ∀ {A B} (si : SigOpInfo A B) ars d → Straight (instr-reg-op (r-sigop si ars d))
st-rsig si ars d = record { s-exec = λ _ _ → refl ; s-ctrl = refl }

kp-rsig : ∀ {A B} (si : SigOpInfo A B) ars d → Keeps (instr-reg-op (r-sigop si ars d))
kp-rsig si ars d = keeps-of (instr-reg-op (r-sigop si ars d)) (λ _ _ → refl) (λ _ _ → refl)

module JointRSig (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                 (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
                 (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                 (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; Env; gets; opRun; stepI; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit
    using (Run; module Run; fits; straight; InsFacts; step-eq; vm-runs; Ends; set-other; set-same)
  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (seqI)
  open RSigStep ldConst k ro B owner fb col us using (vopR-step; vopR-all; st-reg; module E)
  open RegAns ldConst using (RegD; rAns; rv-ns)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC; opRegs; noMem; spillRegs; spillFor; litsM)
  open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (HeapNS)

  joint-vopR : ∀ s as r c₀ ars c frm bl e m st fs {ws} → E.regSig s ≡ true → opRegs noMem (spillFor s (litsM noMem as)) as ≡ just (c₀ , ars)
             → gets e as ≡ just ws → RegD s ws → (∀ ls → FrameSemantics.fs-rsig FS (Sig.info s) ls ≡ true)
             → FrameSemantics.fs-rkill FS (Sig.info s) (litsOf ars) ≡ RegOps.rkill ro (Sig.info s) (litsM noMem as)
             → Run (vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st) fs
             → seqI (vop s as (r ∷ [])) c ≡ true
             → Σ ℕ λ M → Σ (FlatSteps image M fs (runS (insC (vop s as (r ∷ []))) fs)) λ ch
               → chain-ctrls ch ≡ 0 × Ends (stepS VP (vstate frm bl (vop s as (r ∷ []) ⨾ c) e m st)) (runS (insC (vop s as (r ∷ []))) fs)
  joint-vopR s as r c₀ ars c frm bl e m st fs {ws} rg oe g D rsI rk Rn sq =
    straight (vop s as (r ∷ [])) r c frm bl e m st fs Rn sq facts (step-eq refl (vm-runs Rn))
    where
      i = vop s as (r ∷ [])
      v = rAns s ws
      st-eq = st-reg s as r e m (Once.LinCore.VCode.Emit.Op.Kinds.reg-word fmt {FS} ldConst k ro s rg) g D
      facts : InsFacts i r e m fs
      facts = record
        { f-def  = refl
        ; f-copy = refl
        ; f-str  = vopR-all st-load st-rsig s as r c₀ ars (st-store Output _) rg oe
        ; f-keep = vopR-all kp-load kp-rsig s as r c₀ ars (kp-store Output _) rg oe
        ; f-step = λ {Lin} {out} nsE uz nm live sep →
                     inj₁ (vopR-step s as r c₀ ars e m fs {ws} {Lin} {out} rg oe g D rsI rk (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn)) uz nm live sep)
        ; f-env  = λ n ne → trans (cong (λ z → proj₁ z n) st-eq) (set-other e r v n ne)
        ; f-dn   = v , trans (cong (λ z → proj₁ z r) st-eq) (set-same e r v)
        ; f-ns   = λ _ _ _ → rv-ns (Sig.info s) (effect (Sig.info s)) (fits-in-reg? (Sig.sB s)) (decodeWs (SigOpInfo.baseA (Sig.info s)) ws)
        ; f-hns  = λ nsE H → subst (λ z → HeapNS (Mem.loc (proj₂ z))) (sym st-eq) H }
