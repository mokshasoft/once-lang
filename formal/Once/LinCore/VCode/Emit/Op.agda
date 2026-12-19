-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Op (was `EmitOp`, T4b) — plan 0.159 R4 (g) (D562): ★ `vop s as rs`, A
-- SIGOP.
--
-- The emission: the operands into the buffer (`toBuf 0 as`), the argument
-- register (`argC`: a scalar's word, else the buffer's address), the answer
-- register (`ansC`: a structured answer's buffer), the sigop, the answer
-- into the results (`outC`). The VCode machine: `bufIn`, `argM`, `ansM`, the
-- sigop, `ansOut`. Between the instructions the two machines are `Mid`:
-- related, agreeing on the buffer's window, the names as they were. The
-- sigop step is `Machine.ReadLocal.SigStep` on the two states.
--
-- `Kinds`: the emission's and the VCode machine's kinds of a base agree, and
-- a kind says what the sigop does with `Output` (`in-memory?`, `fits-in-reg?`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Nullary using (does; yes; no)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
import Data.Nat
import Data.Nat.Properties
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Type using (fits-in-reg?)
import Once.Type
import Once.Spec.Type as ST

module Once.LinCore.VCode.Emit.Op (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Bounds
import Data.Bool.ListAction
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++; runS-halted)
open import Once.LinCore.VCode.Emit.Output fmt {FS} using (module OutStep)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel; stack-other; Pub)
open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past; slot-apart; slot-above)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (module BufStep; module VBufRun; Holds)
open import Once.LinCore.VCode.Emit.Names fmt using (module Sets; module Def; ∨-l; refl-ᵇ; minus-mem; mem-minus)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap; module Words; HeapNS; module Stopped; lw-hns)
open import Once.LinCore.Machine.ReadLocal {FS} using (Win; module SigStep; Hi; store-hi; store-fill; Plain; typed-plain)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect; SigOpSem; Internal; External; sigop-owner)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.Memory.HeapAddress using (offsetHL)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (reg-guard; exec-abstract; tsize; sigop-store-at; sigop-answer; sigop-regs-ok)
open ExecFinal {FS} using (exec-load-with-value)

------------------------------------------------------------------------
-- ★ THE KINDS: the emission's and the VCode machine's agree; what each
-- says of the sigop's `Output`
------------------------------------------------------------------------

module Kinds (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  module V = Step {FS} {ℕ} Data.Nat._≟_ ldConst
  module E = Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro

  toE : V.Kind → E.Kind
  toE V.k-reg  = E.k-reg
  toE V.k-mem  = E.k-mem
  toE V.k-none = E.k-none

  kinds : ∀ {A} (b : ST.Base ST.∅ₖ A) → E.kind b ≡ toE (V.kind b)
  kinds (ST.b-var {i = ()} _)
  kinds ST.b-Unit    = refl
  kinds ST.b-Void    = refl
  kinds ST.b-Int     = refl
  kinds ST.b-Float   = refl
  kinds (ST.b-* _ _) = refl
  kinds (ST.b-+ _ _) = refl

  -- ★ (D816) the emission's register SigOps are word SigOps (`VCode.Syntax.Step.pureW`)
  shape-eq : ∀ s → (E.pureE (effect (Sig.info s)) ∧ E.wordsB (SigOpInfo.baseA (Sig.info s)) ∧ E.regK (E.kind (SigOpInfo.conB (Sig.info s))))
                   ≡ V.pureW s
  shape-eq s = cong₂ Data.Bool._∧_ (pe (effect (Sig.info s))) (cong₂ Data.Bool._∧_ (wb (SigOpInfo.baseA (Sig.info s))) (rk (SigOpInfo.conB (Sig.info s))))
    where
      open import Relation.Binary.PropositionalEquality using (cong₂)
      pe : ∀ {B} (x : Once.SigOp.Info.EffectShape B) → E.pureE x ≡ V.pureS x
      pe Once.SigOp.Info.Pure      = refl
      pe (Once.SigOp.Info.Emits _) = refl
      pe (Once.SigOp.Info.Halts _) = refl
      pe Once.SigOp.Info.Answers   = refl
      wb : ∀ {A} (b : ST.Base ST.∅ₖ A) → E.wordsB b ≡ V.wordsA b
      wb (ST.b-var {i = ()} _)
      wb ST.b-Unit    = refl
      wb ST.b-Void    = refl
      wb ST.b-Int     = refl
      wb ST.b-Float   = refl
      wb (ST.b-* l r) = cong₂ Data.Bool._∧_ (wb l) (wb r)
      wb (ST.b-+ _ _) = refl
      rk : ∀ {A} (b : ST.Base ST.∅ₖ A) → E.regK (E.kind b) ≡ V.regA (V.kind b)
      rk (ST.b-var {i = ()} _)
      rk ST.b-Unit    = refl
      rk ST.b-Void    = refl
      rk ST.b-Int     = refl
      rk ST.b-Float   = refl
      rk (ST.b-* _ _) = refl
      rk (ST.b-+ _ _) = refl

  reg-word : ∀ s → E.regSig s ≡ true → V.pureW s ≡ true
  reg-word s q = trans (sym (shape-eq s)) (∧-r (E.inlOp (Sig.info s)) q)
    where
      ∧-r : ∀ a {b} → (a Data.Bool.∧ b) ≡ true → b ≡ true
      ∧-r true  q′ = q′
      ∧-r false ()

  -- a register answer: not in memory, and a register's
  kind-reg : ∀ {B} (b : ST.Base ST.∅ₖ B) → V.kind b ≡ V.k-reg → (in-memory? B ≡ false) × (fits-in-reg? B ≡ nothing → ⊥)
  kind-reg (ST.b-var {i = ()} _)
  kind-reg ST.b-Int     _ = refl , λ ()
  kind-reg ST.b-Float   _ = refl , λ ()
  kind-reg ST.b-Unit    ()
  kind-reg ST.b-Void    ()
  kind-reg (ST.b-* _ _) ()
  kind-reg (ST.b-+ _ _) ()

  -- no answer: not in memory
  kind-none : ∀ {B} (b : ST.Base ST.∅ₖ B) → V.kind b ≡ V.k-none → in-memory? B ≡ false
  kind-none (ST.b-var {i = ()} _)
  kind-none ST.b-Unit    _ = refl
  kind-none ST.b-Void    _ = refl
  kind-none ST.b-Int     ()
  kind-none ST.b-Float   ()
  kind-none (ST.b-* _ _) ()
  kind-none (ST.b-+ _ _) ()

  -- a structured answer: in memory
  kind-mem : ∀ {B} (b : ST.Base ST.∅ₖ B) → V.kind b ≡ V.k-mem → in-memory? B ≡ true
  kind-mem (ST.b-var {i = ()} _)
  kind-mem (ST.b-* _ _) _ = refl
  kind-mem (ST.b-+ _ _) _ = refl
  kind-mem ST.b-Unit    ()
  kind-mem ST.b-Void    ()
  kind-mem ST.b-Int     ()
  kind-mem ST.b-Float   ()

------------------------------------------------------------------------
-- ★ (D564) a register answer is a literal: `NS`
------------------------------------------------------------------------

module _ where
  open AbstractExec {FS} using (exec-sigop-output; exec-sigop-output-of; pure-sigop-out-aux; pure-sigop-out-val; res-sv;
                                call-sigop-val; call-sigop-ans; call-sigop-ans-at; call-sigop-dec; decode-at; readTyped; readReg-typed)
  open import Once.SigOp.Info using (EffectShape; Pure; Emits; Halts; Answers; semM)
  open import Once.Res using (returns; stopped)
  open import Relation.Nullary using (yes; no)

  out-ns : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) s f → fits-in-reg? Bt ≡ just f → NS (exec-sigop-output si s)
  out-ns {At} {Bt} si s f e = go (effect si)
    where
      rs : ∀ r → NS (res-sv f r)
      rs (returns v) = ns-lit
      rs stopped     = ns-lit
      val : ∀ ma → NS (pure-sigop-out-val si f ma)
      val (just a) = rs (semM (Once.CCC.FrameSemantics.fs-ffi FS) si (Once.CCC.FrameSemantics.fs-numerics FS) a)
      val nothing  = ns-lit
      aux : ∀ ml → NS (pure-sigop-out-aux si s (just f) ml)
      aux (just l) = val (readTyped At l s)
      aux nothing  = val (readReg-typed At (readReg (LocState.regs s) Input1))
      at : ∀ p ma → NS (call-sigop-ans-at si s f p ma)
      at p (just a) = ns-lit
      at p nothing  = ns-lit
      ans : ∀ d → NS (call-sigop-ans si s f d)
      ans (yes p) = at p (decode-at (SigOpInfo.baseA si) (readReg (LocState.regs s) Input1) s)
      ans (no _)  = ns-lit
      go : ∀ eff → NS (exec-sigop-output-of eff si s)
      go Pure      = subst (λ fit → NS (pure-sigop-out-aux si s fit (sv-as-loc (readReg (LocState.regs s) Input1)))) (sym e)
                           (aux (sv-as-loc (readReg (LocState.regs s) Input1)))
      go (Emits _) = ns-lit
      go (Halts _) = ns-lit
      go Answers   = subst (λ fit → NS (call-sigop-val si s fit)) (sym e) (ans (call-sigop-dec si))

------------------------------------------------------------------------
-- ★★ BETWEEN THE INSTRUCTIONS: `Mid`
------------------------------------------------------------------------

module OpStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; withI; withO; faultM; outOf; bufOut; Env; set; sets; gets)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs; rel-regs; module At; Post)
  open StoreStep ldConst k ro B owner fb col us using (rel-flat)
  open BufStep ldConst k ro B owner fb col us using (BufW; module BufW; buf-rel; buf-agree; toBuf-core; fits-al)
  open VBufRun ldConst B using (VBuf; module VBuf; bufIn-core; holds-below; bufOut-core)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (get; fromSlot; fromBuf; toBuf; argC; ansC; outC; put; insC)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (Kind; k-reg; k-mem; k-none)

  -- ★ related, agreeing on the buffer's first `a` slots, the names as at `fs₀`, running
  record Mid (m : Mem) (fs₀ fs : FlatState) (a : ℕ) : Set where
    field
      rel    : MemRel B m fs
      win    : ∀ i → i < a → readLoc (Mem.loc m) (AtStack (cur (falloc fs₀)) i) ≡ readLoc (floc fs) (AtStack (cur (falloc fs₀)) i)
      others : ∀ c → rdC fs c ≡ rdC fs₀ c
      alloc  : falloc fs ≡ falloc fs₀
      runs   : LocState.halted (floc fs) ≡ false

  -- the buffers written
  mid-buf : ∀ {m m′ fs fs′ ws} → MemRel B m fs → BufW m fs fs′ 0 ws → VBuf m m′ 0 ws → Mid m′ fs fs′ (length ws)
  mid-buf R W V = record
    { rel = buf-rel R W V ; win = buf-agree R W V ; others = BufW.others W ; alloc = BufW.alloc W ; runs = BufW.runs W }

  -- ★ registers rewritten on both machines (the flat one's `Gp` as they were)
  mid-regs : ∀ {m fs₀ fs a} → Mid m fs₀ fs a → ∀ rgV rgF p
           → Registers.gp rgF ≡ Registers.gp (LocState.regs (floc fs)) → Registers.gp-ok rgF ≡ Registers.gp-ok (LocState.regs (floc fs))
           → Mid (mem (record (Mem.loc m) { regs = rgV }) (Mem.alloc m)) fs₀ (record fs { floc = record (floc fs) { regs = rgF } ; fpc = p }) a
  mid-regs {m} {fs₀} {fs} {a} M rgV rgF p eg eo = record
    { rel    = rel-flat (rel-regs rgV (Mid.rel M)) rgF p
    ; win    = λ i lt → trans (rd-regs (Mem.loc m) rgV (AtStack (cur (falloc fs₀)) i)) (trans (Mid.win M i lt) (sym (rd-regs (floc fs) rgF (AtStack (cur (falloc fs₀)) i))))
    ; others = λ c → trans (rdC-eq fs′ c refl (cong (λ f → f c) eo) (cong (λ f → f c) eg) (λ _ → rd-regs (floc fs) rgF (AtStack (cur (falloc fs)) (slot k B c)))) (Mid.others M c)
    ; alloc  = Mid.alloc M
    ; runs   = Mid.runs M }
    where
      open At m fs (Mid.rel M) (Mid.runs M) 0 (readReg (LocState.regs (floc fs)) Output) using (rdC-eq)
      fs′ : FlatState
      fs′ = record fs { floc = record (floc fs) { regs = rgF } ; fpc = p }

  ----------------------------------------------------------------------
  -- ★ the role registers: a name's word into `Input1`; a slot's address into `Output`; `Output` into `Input1`
  ----------------------------------------------------------------------

  RegEq : Mem → FlatState → AbstractReg → Set
  RegEq m fs r = readReg (LocState.regs (Mem.loc m)) r ≡ readReg (LocState.regs (floc fs)) r

  -- D769: a register's validity bit set on both machines (the role registers'
  -- bits are model state: a write sets them, an external call clears them)
  Ok : AbstractReg → Mem → FlatState → Set
  Ok r m fs = reg-ok (LocState.regs (Mem.loc m)) r ≡ true × reg-ok (LocState.regs (floc fs)) r ≡ true

  -- ★ `get Input1 n`, the VCode machine's `withI w`
  get-in : ∀ {m fs₀ fs a} n w → Mid m fs₀ fs a → FitsC (col n) fs → rdC fs (col n) ≡ just w
         → Mid (withI w m) fs₀ (runS (get Input1 n ∷ []) fs) a × RegEq (withI w m) (runS (get Input1 n ∷ []) fs) Input1
           × Ok Input1 (withI w m) (runS (get Input1 n ∷ []) fs)
  get-in {m} {fs₀} {fs} {a} n w M Fn rn = go (col n <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cn = col n
      jn = slot k B cn
      h = Mid.runs M
      iR : AbstractInstr
      iR = instr-load (s-reg (Gp cn)) Input1
      iS : AbstractInstr
      iS = instr-load (s-word (p-slot jn)) Input1
      Goal : FlatState → Set
      Goal z = Mid (withI w m) fs₀ z a × RegEq (withI w m) z Input1 × Ok Input1 (withI w m) z
      fin : ∀ w′ → w′ ≡ w → Goal (record fs { floc = record s₀ { regs = writeReg rg Input1 w′ } ; fpc = suc (fpc fs) })
      fin w′ e = mid-regs M (writeReg (LocState.regs (Mem.loc m)) Input1 w) (writeReg rg Input1 w′) (suc (fpc fs)) refl refl , sym e , refl , refl
      rd : ∀ b → (cn <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cn then just (Registers.gp rg cn) else nothing)
                                   else readLoc s₀ (AtStack (cur al) jn)) ≡ just w
      rd b en = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cn then just (Registers.gp rg cn) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jn)) ≡ just w) en rn
      go : ∀ b → (cn <ᵇ k) ≡ b → Goal (runS ((if b then iR else iS) ∷ []) fs)
      go true en =
        let ov = okval (Registers.gp-ok rg cn) (Registers.gp rg cn) w (rd true en) in
        subst (λ b′ → Goal (if b′ then fs else flat-step-straight iR fs)) (sym h)
          (subst (λ Y → Goal (record fs { floc = reg-guard Y s₀ (record s₀ { regs = writeReg rg Input1 (Registers.gp rg cn) }) ; fpc = suc (fpc fs) }))
                 (sym (∧-t (∧-t (proj₁ Fn en) (proj₁ ov)) refl))
                 (fin (Registers.gp rg cn) (proj₂ ov)))
      go false en =
        subst (λ b′ → Goal (if b′ then fs else flat-step-straight iS fs)) (sym h)
          (subst (λ G → Goal (straight-at G iS fs)) (sym (proj₂ Fn en))
            (subst (λ mv → Goal (record fs { floc = exec-load-with-value Input1 mv s₀ ; fpc = suc (fpc fs) })) (sym (rd false en))
                   (fin w refl)))

  -- ★ `lea-slot j` on both machines: the same slot's address in `Output`
  lea : ∀ {m fs₀ fs a} j → Mid m fs₀ fs a → (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
      → Mid (run (lea-slot j) m) fs₀ (runS (lea-slot j ∷ []) fs) a × RegEq (run (lea-slot j) m) (runS (lea-slot j ∷ []) fs) Output
        × Ok Output (run (lea-slot j) m) (runS (lea-slot j ∷ []) fs)
  lea {m} {fs₀} {fs} {a} j M bj =
    subst (λ z → Goal z (runS (lea-slot j ∷ []) fs)) (sym v-eq)
      (subst (λ b′ → Goal mV (if b′ then fs else flat-step-straight (lea-slot j) fs)) (sym (Mid.runs M))
        (subst (λ G → Goal mV (straight-at G (lea-slot j) fs)) (sym bj)
          (mid-regs M (writeReg (LocState.regs lm) Output (SV-Ptr (AtStack (cur alm) j))) (writeReg rg Output (SV-Ptr (AtStack (cur al) j))) (suc (fpc fs)) refl refl
          , cong (λ q → SV-Ptr (AtStack (cur q) j)) (MemRel.al-eq (Mid.rel M)) , refl , refl)))
    where
      lm = Mem.loc m
      alm = Mem.alloc m
      rg = LocState.regs (floc fs)
      al = falloc fs
      mV : Mem
      mV = mem (record lm { regs = writeReg (LocState.regs lm) Output (SV-Ptr (AtStack (cur alm) j)) }) alm
      Goal : Mem → FlatState → Set
      Goal z y = Mid z fs₀ y a × RegEq z y Output × Ok Output z y
      v-eq : run (lea-slot j) m ≡ mV
      v-eq = cong (λ G → if G then mem (proj₁ (exec-abstract (lea-slot j) lm alm)) (proj₂ (exec-abstract (lea-slot j) lm alm)) else faultM m)
                  (trans (cong (λ q → j <ᵇ AllocState.frame-slots q) (MemRel.al-eq (Mid.rel M))) bj)

  -- ★ `mov-to-input` on both machines: `Output`'s word, alike, in `Input1`
  -- (D769: the move carries `Output`'s bit, `mv-reg`: set on both, so is `Input1`'s)
  mov-in : ∀ {m fs₀ fs a} → Mid m fs₀ fs a → RegEq m fs Output → Ok Output m fs
         → Mid (run mov-to-input m) fs₀ (runS (mov-to-input ∷ []) fs) a × RegEq (run mov-to-input m) (runS (mov-to-input ∷ []) fs) Input1
           × Ok Input1 (run mov-to-input m) (runS (mov-to-input ∷ []) fs)
  mov-in {m} {fs₀} {fs} {a} M eo (oV , oF) =
    subst (λ b′ → Goal mR (if b′ then fs else flat-step-straight mov-to-input fs)) (sym (Mid.runs M))
      (subst (λ o → Goal mR (record fs { floc = record s₀ { regs = record rg { input1 = readReg rg Output ; in1-ok = o } } ; fpc = suc (fpc fs) })) (sym oF)
        (subst (λ o → Goal (mem (record lm { regs = record (LocState.regs lm) { input1 = readReg (LocState.regs lm) Output ; in1-ok = o } }) (Mem.alloc m)) fsW) (sym oV)
          (mid-regs M (writeReg (LocState.regs lm) Input1 (readReg (LocState.regs lm) Output))
                      (writeReg rg Input1 (readReg rg Output)) (suc (fpc fs)) refl refl
          , eo , refl , refl)))
    where
      lm = Mem.loc m
      s₀ = floc fs
      rg = LocState.regs s₀
      mR = run mov-to-input m
      fsW : FlatState
      fsW = record fs { floc = record s₀ { regs = writeReg rg Input1 (readReg rg Output) } ; fpc = suc (fpc fs) }
      Goal : Mem → FlatState → Set
      Goal z y = Mid z fs₀ y a × RegEq z y Input1 × Ok Input1 z y

  ----------------------------------------------------------------------
  -- ★ the sigop's argument window: a heap word's (public), the buffer's
  ----------------------------------------------------------------------

  win-heap : ∀ {m fs₀ fs a} → Mid m fs₀ fs a → ∀ w → NS w → ∀ loc → w ≡ SV-Ptr loc → ∀ n → Win (Mem.loc m) (floc fs) loc n
  win-heap M .(SV-Ptr (AtDynamic hl)) (ns-heap {hl}) .(AtDynamic hl) refl n i lt = MemRel.pub (Mid.rel M) (AtDynamic (offsetHL hl i)) tt
  win-heap M _ ns-lit  loc () n
  win-heap M _ ns-tag  loc () n
  win-heap M _ ns-code loc () n

  win-buf : ∀ {m fs₀ fs a} → Mid m fs₀ fs a → ∀ n → n Data.Nat.≤ a → Win (Mem.loc m) (floc fs) (AtStack (cur (falloc fs₀)) 0) n
  win-buf {m} {fs₀} {fs} M n le i lt =
    subst (λ j → readLoc (Mem.loc m) (AtStack (cur (falloc fs₀)) j) ≡ readLoc (floc fs) (AtStack (cur (falloc fs₀)) j))
          (sym (Data.Nat.Properties.+-identityʳ i)) (Mid.win M i (Data.Nat.Properties.<-≤-trans lt le))

  -- `lea-slot j` on the VCode machine: the slot's address in `Output`
  lea-out : ∀ {m fs₀ fs a} j → Mid m fs₀ fs a → (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
          → readReg (LocState.regs (Mem.loc (run (lea-slot j) m))) Output ≡ SV-Ptr (AtStack (cur (Mem.alloc m)) j)
  lea-out {m} j M bj =
    cong (λ G → readReg (LocState.regs (Mem.loc (if G then mem (proj₁ (exec-abstract (lea-slot j) lm alm)) (proj₂ (exec-abstract (lea-slot j) lm alm)) else faultM m))) Output)
         (trans (cong (λ q → j <ᵇ AllocState.frame-slots q) (MemRel.al-eq (Mid.rel M))) bj)
    where
      lm = Mem.loc m
      alm = Mem.alloc m

  -- `mov-to-input` on the VCode machine: `Output`'s word in `Input1`
  mv-val : ∀ m → readReg (LocState.regs (Mem.loc (run mov-to-input m))) Input1 ≡ readReg (LocState.regs (Mem.loc m)) Output
  mv-val m = refl

  ptr-inj : ∀ {x y : ValueLocation FS} → SV-Ptr x ≡ SV-Ptr y → x ≡ y
  ptr-inj refl = refl

  -- ★ a structured (or no) argument: the buffer's address in `Input1`, its first `n` words alike
  arg-mem : ∀ {m fs₀ fs a} → Mid m fs₀ fs a → (0 <ᵇ AllocState.frame-slots (falloc fs)) ≡ true → ∀ n → n Data.Nat.≤ a
          → Mid (run mov-to-input (run (lea-slot 0) m)) fs₀ (runS (lea-slot 0 ∷ mov-to-input ∷ []) fs) a
            × RegEq (run mov-to-input (run (lea-slot 0) m)) (runS (lea-slot 0 ∷ mov-to-input ∷ []) fs) Input1
            × Ok Input1 (run mov-to-input (run (lea-slot 0) m)) (runS (lea-slot 0 ∷ mov-to-input ∷ []) fs)
            × (∀ loc → readReg (LocState.regs (Mem.loc (run mov-to-input (run (lea-slot 0) m)))) Input1 ≡ SV-Ptr loc
                     → Win (Mem.loc (run mov-to-input (run (lea-slot 0) m))) (floc (runS (lea-slot 0 ∷ mov-to-input ∷ []) fs)) loc n)
  arg-mem {m} {fs₀} {fs} {a} M b0 n le =
    subst (λ z → Mid mV fs₀ z a × RegEq mV z Input1 × Ok Input1 mV z × (∀ loc → readReg (LocState.regs (Mem.loc mV)) Input1 ≡ SV-Ptr loc → Win (Mem.loc mV) (floc z) loc n))
          (sym (runS-++ (lea-slot 0 ∷ []) (mov-to-input ∷ []) fs))
          (M2 , e2 , ok2 , wn)
    where
      L = lea 0 M b0
      M1 = proj₁ L
      R = mov-in M1 (proj₁ (proj₂ L)) (proj₂ (proj₂ L))
      M2 = proj₁ R
      e2 = proj₁ (proj₂ R)
      ok2 = proj₂ (proj₂ R)
      mV = run mov-to-input (run (lea-slot 0) m)
      at : readReg (LocState.regs (Mem.loc mV)) Input1 ≡ SV-Ptr (AtStack (cur (falloc fs₀)) 0)
      at = trans (mv-val (run (lea-slot 0) m))
                 (trans (lea-out 0 M b0) (cong (λ q → SV-Ptr (AtStack (cur q) 0)) (trans (MemRel.al-eq (Mid.rel M)) (Mid.alloc M))))
      wn : ∀ loc → readReg (LocState.regs (Mem.loc mV)) Input1 ≡ SV-Ptr loc
         → Win (Mem.loc mV) (floc (runS (mov-to-input ∷ []) (runS (lea-slot 0 ∷ []) fs))) loc n
      wn loc e = subst (λ l → Win (Mem.loc mV) (floc (runS (mov-to-input ∷ []) (runS (lea-slot 0 ∷ []) fs))) l n)
                       (ptr-inj (trans (sym at) e)) (win-buf M2 n le)

  -- ★ a scalar argument: the name's word in `Input1`; a pointer there a heap one (NS), public
  arg-reg : ∀ {m fs₀ fs a} n w → Mid m fs₀ fs a → FitsC (col n) fs → rdC fs₀ (col n) ≡ just w → NS w → ∀ t
          → Mid (withI w m) fs₀ (runS (get Input1 n ∷ []) fs) a
            × RegEq (withI w m) (runS (get Input1 n ∷ []) fs) Input1
            × Ok Input1 (withI w m) (runS (get Input1 n ∷ []) fs)
            × (∀ loc → readReg (LocState.regs (Mem.loc (withI w m))) Input1 ≡ SV-Ptr loc
                     → Win (Mem.loc (withI w m)) (floc (runS (get Input1 n ∷ []) fs)) loc t)
  arg-reg n w M Fn rn ns t =
    let G = get-in n w M Fn (trans (Mid.others M (col n)) rn) in
    proj₁ G , proj₁ (proj₂ G) , proj₂ (proj₂ G) , λ loc e → win-heap (proj₁ G) w ns loc e t

  ----------------------------------------------------------------------
  -- ★★ THE SIGOP on both machines (`Machine.ReadLocal.SigStep`)
  ----------------------------------------------------------------------

  -- after it: related, the names as at `fs₀`, the allocator kept
  -- plan 0.166 (D788): a colour a buffer SigOp keeps — a slot, or a register at or above the block it clears
  KeptC : ℕ → Set
  KeptC c = (c <ᵇ k) ≡ true → (FrameSemantics.fs-sclob FS Data.Nat.≤ᵇ c) ≡ true

  record PostS (mT : Mem) (fs₀ fsT : FlatState) : Set where
    field
      rel    : MemRel B mT fsT
      others : ∀ c → KeptC c → rdC fsT c ≡ rdC fs₀ c
      alloc  : falloc fsT ≡ falloc fs₀

  -- where a structured answer goes: a buffer slot `q` of the frame, its words below the names'
  AnsAt : ∀ {Bt : ST.Ty 0} → FlatState → FlatState → Set
  AnsAt {Bt} fs₀ fs = in-memory? Bt ≡ true
                    → Σ ℕ λ q → readReg (LocState.regs (floc fs)) Output ≡ SV-Ptr (AtStack (cur (falloc fs₀)) q) × tsize Bt + q Data.Nat.≤ suc B

  module Sigop {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) {m : Mem} {fs₀ fs : FlatState} {a : ℕ} (M : Mid m fs₀ fs a)
               (i1 : RegEq m fs Input1) (o1 : in-memory? Bt ≡ true → RegEq m fs Output)
               (wn : ∀ loc → readReg (LocState.regs (Mem.loc m)) Input1 ≡ SV-Ptr loc → Win (Mem.loc m) (floc fs) loc (tsize At))
               (place : AnsAt {Bt} fs₀ fs)
               (rk : sigop-regs-ok Bt (Mem.loc m) ≡ sigop-regs-ok Bt (floc fs)) where
    R = Mid.rel M
    s₁ = Mem.loc m
    s₂ = floc fs
    al = falloc fs
    private
      module SS = SigStep si s₁ s₂ al i1 o1 (MemRel.log-eq R) (MemRel.flt-eq R) wn rk
    T₁ = proj₁ (exec-abstract (instr-sigop si) s₁ al)
    T₂ = proj₁ (exec-abstract (instr-sigop si) s₂ al)
    mT : Mem
    mT = mem T₁ al
    fsT : FlatState
    fsT = record fs { floc = T₂ ; fpc = suc (fpc fs) }

    -- the two machines' steps
    v-eq : run (instr-sigop si) m ≡ mT
    v-eq = cong (λ q → mem (proj₁ (exec-abstract (instr-sigop si) s₁ q)) q) (MemRel.al-eq R)

    f-eq : runS (instr-sigop si ∷ []) fs ≡ fsT
    f-eq = cong (λ b → if b then fs else fsT) (Mid.runs M)

    -- the flat store keeps the names' slots and the heap
    keep : ∀ l → (∀ q → tsize Bt + q Data.Nat.≤ suc B → Hi (tsize Bt + q) l) → readLoc T₂ l ≡ readLoc s₂ l
    keep l hi = trans (rd-t l) (go (in-memory? Bt) refl)
      where
        rd-t : ∀ l′ → readLoc T₂ l′ ≡ readLoc (sigop-store-at {B = Bt} (in-memory? Bt) (sv-as-loc (readReg (LocState.regs s₂) Output)) (sigop-answer si s₂) s₂) l′
        rd-t (AtStack f j)  = refl
        rd-t (AtDynamic hl) = refl
        Out₂ = readReg (LocState.regs s₂) Output
        go : ∀ b → in-memory? Bt ≡ b → readLoc (sigop-store-at {B = Bt} (in-memory? Bt) (sv-as-loc Out₂) (sigop-answer si s₂) s₂) l ≡ readLoc s₂ l
        go false e = subst (λ b → readLoc (sigop-store-at {B = Bt} b (sv-as-loc Out₂) (sigop-answer si s₂) s₂) l ≡ readLoc s₂ l) (sym e) refl
        go true  e =
          let P = place e ; q = proj₁ P in
          subst (λ b → readLoc (sigop-store-at {B = Bt} b (sv-as-loc Out₂) (sigop-answer si s₂) s₂) l ≡ readLoc s₂ l) (sym e)
            (subst (λ w → readLoc (sigop-store-at {B = Bt} true (sv-as-loc w) (sigop-answer si s₂) s₂) l ≡ readLoc s₂ l) (sym (proj₁ (proj₂ P)))
                   (store-hi true (cur (falloc fs₀)) q (sigop-answer si s₂) s₂ l (hi q (proj₂ (proj₂ P)))))

    post : PostS mT fs₀ fsT
    post = record
      { rel    = record { al-eq = refl ; hlt-eq = SS.halted ; flt-eq = SS.faulted ; lft-eq = MemRel.lft-eq R
                        ; log-eq = SS.log ; pub = SS.mem (MemRel.pub R) }
      ; others = λ c kc → trans (nm c kc) (Mid.others M c)
      ; alloc  = Mid.alloc M }
      where
        ite : ∀ {X : Set} b {x x′ y y′ : X} → (b ≡ true → x ≡ x′) → y ≡ y′ → (if b then x else y) ≡ (if b then x′ else y′)
        ite true  f _ = f refl
        ite false _ g = g
        -- a register the SigOp keeps: its bit as it was (`sigop-regs` clears only below `fs-sclob`)
        nm : ∀ c → KeptC c → rdC fsT c ≡ rdC fs c
        nm c kc = ite (c <ᵇ k)
                    (λ e → cong (λ b → if b then just (readReg (LocState.regs s₂) (Gp c)) else nothing)
                                (cong (λ x → x ∧ Registers.gp-ok (LocState.regs s₂) c) (kc e)))
                    (keep (AtStack (cur al) (slot k B c))
                          (λ q le → Data.Nat.Properties.≤-trans le (slot-above k B c)))

    -- ★ a register answer (or none), alike
    reg-out : (fits-in-reg? Bt ≡ nothing → in-memory? Bt ≡ true) → RegEq mT fsT Output
    reg-out ok = SS.out ok

    -- D769: an answer with a word leaves `Output`'s bit set, whoever owns the sigop
    out-okT : ans-word Bt ≡ true → Registers.out-ok (LocState.regs T₂) ≡ true
    out-okT aw = ba (sigop-owner (SigOpInfo.sem si))
      where
        ba : ∀ {sm : SigOpSem At Bt} (o : Internal sm ⊎ External sm)
           → bit-after o (ans-word Bt ∨ Registers.out-ok (LocState.regs s₂)) (ans-word Bt) ≡ true
        ba (inj₁ _) = cong (_∨ Registers.out-ok (LocState.regs s₂)) aw
        ba (inj₂ _) = aw

    -- ★ a structured answer, its words alike (D562, for review: the answer is assumed to exist, `aj`)
    ans : ∀ (ib : in-memory? Bt ≡ true) v → sigop-answer si s₁ ≡ just v
        → ∀ j → proj₁ (place ib) Data.Nat.≤ j → j < tsize Bt + proj₁ (place ib)
        → readLoc T₁ (AtStack (cur (falloc fs₀)) j) ≡ readLoc T₂ (AtStack (cur (falloc fs₀)) j)
    ans ib v aj j le lt =
      fill (in-memory? Bt) ib (sv-as-loc (readReg (LocState.regs s₁) Output)) (sv-as-loc (readReg (LocState.regs s₂) Output))
           (cong sv-as-loc (trans (o1 ib) (proj₁ (proj₂ P)))) (cong sv-as-loc (proj₁ (proj₂ P)))
           (sigop-answer si s₁) (sigop-answer si s₂) aj (trans (sym (SS.S.answer (effect si))) aj)
      where
        P = place ib
        q = proj₁ P
        F = cur (falloc fs₀)
        fill : ∀ b → b ≡ true → ∀ (L₁ L₂ : Maybe (ValueLocation FS)) → L₁ ≡ just (AtStack F q) → L₂ ≡ just (AtStack F q)
             → ∀ (x₁ x₂ : Maybe ⟦ Bt ⟧) → x₁ ≡ just v → x₂ ≡ just v
             → readLoc (sigop-store-at {B = Bt} b L₁ x₁ s₁) (AtStack F j) ≡ readLoc (sigop-store-at {B = Bt} b L₂ x₂ s₂) (AtStack F j)
        fill .true refl .(just (AtStack F q)) .(just (AtStack F q)) refl refl .(just v) .(just v) refl refl =
          store-fill (λ _ → ⊥) (SigOpInfo.conB si) F q v (λ l ()) (AtStack F j) (inj₂ (refl , le , lt))

    -- (D564) a structured answer's words: plain, in the flat machine's buffer
    ans-plain : ∀ (ib : in-memory? Bt ≡ true) v → sigop-answer si s₁ ≡ just v → Plain T₂ (cur (falloc fs₀)) (proj₁ (place ib)) (tsize Bt)
    ans-plain ib v aj j′ le lt =
      go (in-memory? Bt) ib (sv-as-loc (readReg (LocState.regs s₂) Output)) (cong sv-as-loc (proj₁ (proj₂ P)))
         (sigop-answer si s₂) (trans (sym (SS.S.answer (effect si))) aj)
      where
        open AbstractExec {FS} using (PlainWord)
        P = place ib
        q = proj₁ P
        F = cur (falloc fs₀)
        go : ∀ b → b ≡ true → ∀ (L : Maybe (ValueLocation FS)) → L ≡ just (AtStack F q) → ∀ (x : Maybe ⟦ Bt ⟧) → x ≡ just v
           → Σ (StoredValue FS) λ w → readLoc (sigop-store-at {B = Bt} b L x s₂) (AtStack F j′) ≡ just w × PlainWord w
        go .true refl .(just (AtStack F q)) refl .(just v) refl = typed-plain (SigOpInfo.conB si) v F q s₂ j′ le lt

    -- (D564) a structured answer's sigop halts only faulting (`Halts` answers `Void`)
    halt-faults : ∀ s al → in-memory? Bt ≡ true → LocState.halted (proj₁ (exec-abstract (instr-sigop si) s al)) ≡ true
                → LocState.faulted (proj₁ (exec-abstract (instr-sigop si) s al)) ≡ true
    halt-faults s al im hh = go (effect si) hh
      where
        open AbstractExec {FS} using (exec-sigop-halts-of; exec-sigop-faults-of; sigop-gate)
        open import Once.SigOp.Info using (EffectShape; Pure; Emits; Halts; Answers)
        ng = Data.Bool.not (sigop-gate al si s)
        f₀ = LocState.faulted s
        lift : ∀ x g f → x Data.Bool.∨ g ≡ true → x Data.Bool.∨ (g Data.Bool.∨ f) ≡ true
        lift true  g     f e = refl
        lift false true  f e = refl
        lift false false f ()
        go : ∀ eff → exec-sigop-halts-of eff si s Data.Bool.∨ ng ≡ true → exec-sigop-faults-of eff si s Data.Bool.∨ (ng Data.Bool.∨ f₀) ≡ true
        go Pure      e = lift _ ng f₀ e
        go Answers   e = lift _ ng f₀ e
        go (Emits q) e = lift _ ng f₀ e
        go (Halts q) e = ⊥-elim (f≢t (trans (sym (cong in-memory? q)) im))
          where
            f≢t : false ≡ true → ⊥
            f≢t ()

    -- (D564) the VCode machine's heap kept by the sigop (an answer goes to the buffer)
    hns₁ : HeapNS s₁ → HeapNS T₁
    hns₁ H hl w e = H hl w (trans (sym (go (in-memory? Bt) refl)) e)
      where
        Out₁ = readReg (LocState.regs s₁) Output
        go : ∀ b → in-memory? Bt ≡ b
           → LocState.heapMem (sigop-store-at {B = Bt} (in-memory? Bt) (sv-as-loc Out₁) (sigop-answer si s₁) s₁) hl ≡ LocState.heapMem s₁ hl
        go false q = subst (λ b → LocState.heapMem (sigop-store-at {B = Bt} b (sv-as-loc Out₁) (sigop-answer si s₁) s₁) hl ≡ LocState.heapMem s₁ hl) (sym q) refl
        go true  q =
          let P = place q in
          subst (λ b → LocState.heapMem (sigop-store-at {B = Bt} b (sv-as-loc Out₁) (sigop-answer si s₁) s₁) hl ≡ LocState.heapMem s₁ hl) (sym q)
            (subst (λ x → LocState.heapMem (sigop-store-at {B = Bt} true (sv-as-loc x) (sigop-answer si s₁) s₁) hl ≡ LocState.heapMem s₁ hl)
                   (sym (trans (o1 q) (proj₁ (proj₂ P))))
                   (store-hi true (cur (falloc fs₀)) (proj₁ P) (sigop-answer si s₁) s₁ (AtDynamic hl) tt))

  ----------------------------------------------------------------------
  -- ★★ THE ANSWER OUT: a buffer slot's word into a name
  ----------------------------------------------------------------------

  record FromW (m : Mem) (fs fs′ : FlatState) (n : ℕ) (x : StoredValue FS) : Set where
    field
      post  : Post m fs fs′ n x
      buf   : ∀ j′ → j′ < suc B → readLoc (floc fs′) (AtStack (cur (falloc fs)) j′) ≡ readLoc (floc fs) (AtStack (cur (falloc fs)) j′)
      alloc : falloc fs′ ≡ falloc fs

  -- ★ `fromSlot j n`, slot `j` of the buffer holding `x`
  fromSlot-core : ∀ j n x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col n) fs
                → (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
                → readLoc (floc fs) (AtStack (cur (falloc fs)) j) ≡ just x → FromW m fs (runS (fromSlot j n) fs) n x
  fromSlot-core j n x m fs R h Fn bj rx = go (col n <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cn = col n
      jn = slot k B cn
      open At m fs R h n x using (postGp; postSl)
      iR : AbstractInstr
      iR = instr-load (s-word (p-slot j)) (Gp cn)
      iL : AbstractInstr
      iL = instr-load (s-word (p-slot j)) Output
      iO : AbstractInstr
      iO = instr-store Output (p-slot jn)
      go : ∀ b → (cn <ᵇ k) ≡ b → FromW m fs (runS (if b then iR ∷ [] else iL ∷ iO ∷ []) fs) n x
      go true en =
        subst (λ b′ → FromW m fs (if b′ then fs else flat-step-straight iR fs) n x) (sym h)
          (subst (λ G → FromW m fs (straight-at G iR fs) n x) (sym bj)
            (subst (λ Y → FromW m fs (record fs { floc = reg-guard Y s₀ (exec-load-with-value (Gp cn) (readLoc s₀ (AtStack (cur al) j)) s₀) ; fpc = suc (fpc fs) }) n x)
                   (sym (∧-t refl (proj₁ Fn en)))
              (subst (λ mv → FromW m fs (record fs { floc = exec-load-with-value (Gp cn) mv s₀ ; fpc = suc (fpc fs) }) n x) (sym rx)
                     (record { post = postGp x refl en (suc (fpc fs))
                             ; buf = λ j′ _ → rd-regs s₀ (writeReg rg (Gp cn) x) (AtStack (cur al) j′)
                             ; alloc = refl }))))
      go false en =
        subst (λ b′ → FromW m fs (if b′ then fs else runS (iO ∷ []) (flat-step-straight iL fs)) n x) (sym h)
          (subst (λ G → FromW m fs (runS (iO ∷ []) (straight-at G iL fs)) n x) (sym bj)
            (subst (λ mv → FromW m fs (runS (iO ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) n x) (sym rx)
              (subst (λ b′ → FromW m fs (if b′ then fs₁ else flat-step-straight iO fs₁) n x) (sym h)
                (subst (λ G → FromW m fs (straight-at G iO fs₁) n x) (sym (proj₂ Fn en))
                  (record { post = postSl (writeReg rg Output x) refl refl x refl en (suc (suc (fpc fs)))
                          ; buf = λ j′ lt → trans (stack-other sB (cur al) jn x (cur al) j′ (λ e → slot-past k B cn lt (sym e)))
                                                  (rd-regs s₀ (writeReg rg Output x) (AtStack (cur al) j′))
                          ; alloc = refl })))))
        where
          sB = record s₀ { regs = writeReg rg Output x }
          fs₁ : FlatState
          fs₁ = record fs { floc = sB ; fpc = suc (fpc fs) }

  ----------------------------------------------------------------------
  -- ★★ THE ANSWER'S WORDS OUT of the buffer, on both machines
  ----------------------------------------------------------------------

  open Sets {FlatState} {StoredValue FS} rdC col using (Chain)

  -- ★ the flat machine: `fromBuf j rs` puts each word the buffer holds at its name's colour, in turn
  -- (D812: the slots it reads, only)
  fromBuf-core : ∀ rs xs j m fs → length rs ≡ length xs → MemRel B m fs → LocState.halted (floc fs) ≡ false
               → (∀ n → FitsC (col n) fs) → (∀ j′ → j′ < j + length xs → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
               → j + length xs Data.Nat.≤ suc B → Holds (floc fs) (cur (falloc fs)) j xs
               → Chain fs rs xs (runS (fromBuf j rs) fs) × MemRel B m (runS (fromBuf j rs) fs)
                 × LocState.halted (floc (runS (fromBuf j rs) fs)) ≡ false × falloc (runS (fromBuf j rs) fs) ≡ falloc fs
  fromBuf-core []       []       j m fs ln R h F bf le H = (λ c → refl) , R , h , refl
  fromBuf-core (r ∷ rs) (x ∷ xs) j m fs ln R h F bf le (hx , H) =
    subst (λ z → Chain fs (r ∷ rs) (x ∷ xs) z × MemRel B m z × LocState.halted (floc z) ≡ false × falloc z ≡ falloc fs)
          (sym (runS-++ (fromSlot j r) (fromBuf (suc j) rs) fs))
          ((fs₁ , (Post.at-d (FromW.post W) , Post.others (FromW.post W)) , proj₁ IH)
           , proj₁ (proj₂ IH) , proj₁ (proj₂ (proj₂ IH)) , trans (proj₂ (proj₂ (proj₂ IH))) (FromW.alloc W))
    where
      le′ : suc j + length xs Data.Nat.≤ suc B
      le′ = subst (Data.Nat._≤ suc B) (Data.Nat.Properties.+-suc j (length xs)) le
      bj : (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
      bj = bf j (Data.Nat.Properties.m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))
      W = fromSlot-core j r x m fs R h (F r) bj hx
      fs₁ = runS (fromSlot j r) fs
      ea : falloc fs₁ ≡ falloc fs
      ea = FromW.alloc W
      F₁ : ∀ n → FitsC (col n) fs₁
      F₁ n = subst (λ q → FitsC (col n) (record fs₁ { falloc = q })) (sym ea) (F n)
      IH = fromBuf-core rs xs (suc j) m fs₁ (Data.Nat.Properties.suc-injective ln) (Post.rel (FromW.post W)) (Post.runs (FromW.post W)) F₁
             (λ j′ lt → subst (λ q → (j′ <ᵇ AllocState.frame-slots q) ≡ true) (sym ea) (bf j′ (subst (j′ <_) (sym (Data.Nat.Properties.+-suc j (length xs))) lt))) le′
             (subst (λ q → Holds (floc fs₁) (cur q) (suc j) xs) (sym ea) (holds-below (suc j) xs le′ (FromW.buf W) H))

  -- D812: the buffer's code, when it reads a word, reaches the frame (a bare function reads none)
  fromBuf-bf : ∀ (fs : FlatState) (rs : List ℕ) {X : Set} (xs : List X) → length rs ≡ length xs
             → (Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (fromBuf 0 rs) ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
             → length xs Data.Nat.≤ suc B → ∀ j′ → j′ < 0 + length xs → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
  fromBuf-bf fs []       []       ln bf le j′ ()
  fromBuf-bf fs (r ∷ rs) (x ∷ xs) ln bf le j′ lt =
    bf (Once.LinCore.VCode.Compile.Bounds.fr-++ˡ (fromSlot 0 r) (fromBuf 1 rs) (Once.LinCore.VCode.Compile.Bounds.fr-if (InFun.inReg owner B fb col us r) refl refl))
       j′ (Data.Nat.Properties.<-≤-trans lt le)

  ----------------------------------------------------------------------
  -- ★ a vop's code: loads, stores, the sigop
  ----------------------------------------------------------------------

  record LSQ (Q : AbstractInstr → Set) : Set₁ where
    field
      q-ld  : ∀ src r → Q (instr-load src r)
      q-st  : ∀ r p → Q (instr-store r p)
      q-sig : ∀ {A₀ B₀ : ST.Ty 0} (si : SigOpInfo A₀ B₀) → Q (instr-sigop si)

  module _ {Q : AbstractInstr → Set} (L : LSQ Q) where
    open LSQ L

    toBuf-all : ∀ j ns → All Q (toBuf j ns)
    toBuf-all j []       = []
    toBuf-all j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (toBuf-all (suc j) ns)
      where
        go : ∀ b → All Q (if b then instr-store (Gp (col n)) (p-slot j) ∷ [] else load-from-slot (slot k B (col n)) ∷ store-at-slot j ∷ [])
        go true  = q-st _ _ ∷ []
        go false = q-ld _ _ ∷ q-st _ _ ∷ []

    fromBuf-all : ∀ j ns → All Q (fromBuf j ns)
    fromBuf-all j []       = []
    fromBuf-all j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (fromBuf-all (suc j) ns)
      where
        go : ∀ b → All Q (if b then instr-load (s-word (p-slot j)) (Gp (col n)) ∷ []
                          else instr-load (s-word (p-slot j)) Output ∷ store-at-slot (slot k B (col n)) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-ld _ _ ∷ q-st _ _ ∷ []

    get-one : ∀ r n → Q (get r n)
    get-one r n = go (col n <ᵇ k)
      where
        go : ∀ b → Q (if b then instr-load (s-reg (Gp (col n))) r else instr-load (s-word (p-slot (slot k B (col n)))) r)
        go true  = q-ld _ _
        go false = q-ld _ _

    put-all′ : ∀ n → All Q (put n)
    put-all′ n = go (col n <ᵇ k)
      where
        go : ∀ b → All Q (if b then instr-load (s-reg Output) (Gp (col n)) ∷ [] else store-at-slot (slot k B (col n)) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-st _ _ ∷ []

    argC-all : ∀ kd as → All Q (argC kd as)
    argC-all k-reg  (a ∷ _) = get-one Input1 a ∷ []
    argC-all k-reg  []      = q-ld _ _ ∷ q-ld _ _ ∷ []
    argC-all k-mem  as      = q-ld _ _ ∷ q-ld _ _ ∷ []
    argC-all k-none as      = q-ld _ _ ∷ q-ld _ _ ∷ []

    ansC-all : ∀ kd a → All Q (ansC kd a)
    ansC-all k-mem  a = q-ld _ _ ∷ []
    ansC-all k-reg  a = []
    ansC-all k-none a = []

    outC-all : ∀ kd a rs → All Q (outC kd a rs)
    outC-all k-reg  a (r ∷ _) = put-all′ r
    outC-all k-reg  a []      = []
    outC-all k-mem  a rs      = fromBuf-all a rs
    outC-all k-none a rs      = []

  ----------------------------------------------------------------------
  -- ★★ (D564) BEFORE THE SIGOP: the argument in `Input1` (its window alike), a structured answer's buffer in `Output`
  ----------------------------------------------------------------------

  -- the argument set
  record Armed (At : ST.Ty 0) (fs₀ : FlatState) (mR : Mem) (fsR : FlatState) (a : ℕ) : Set where
    field
      mid : Mid mR fs₀ fsR a
      i1  : RegEq mR fsR Input1
      i1ok : Ok Input1 mR fsR
      wn  : ∀ loc → readReg (LocState.regs (Mem.loc mR)) Input1 ≡ SV-Ptr loc → Win (Mem.loc mR) (floc fsR) loc (tsize At)

  -- and the answer's place
  record Ready {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) (fs₀ : FlatState) (mR : Mem) (fsR : FlatState) (a : ℕ) : Set where
    field
      armed : Armed At fs₀ mR fsR a
      o1    : in-memory? Bt ≡ true → RegEq mR fsR Output
      o1ok  : in-memory? Bt ≡ true → Ok Output mR fsR
      place : in-memory? Bt ≡ true → readReg (LocState.regs (floc fsR)) Output ≡ SV-Ptr (AtStack (cur (falloc fs₀)) a) × tsize Bt + a Data.Nat.≤ suc B

  -- D769: the gate's register checks pass on both machines
  sro-t : ∀ {Bt : ST.Ty 0} (s : LocState FS) → reg-ok (LocState.regs s) Input1 ≡ true
        → (in-memory? Bt ≡ true → reg-ok (LocState.regs s) Output ≡ true) → sigop-regs-ok Bt s ≡ true
  sro-t {Bt} s i o = subst (λ x → x ∧ (not (in-memory? Bt) ∨ reg-ok (LocState.regs s) Output) ≡ true) (sym i) (go (in-memory? Bt) refl)
    where
      go : ∀ b → in-memory? Bt ≡ b → (not (in-memory? Bt) ∨ reg-ok (LocState.regs s) Output) ≡ true
      go false e = subst (λ b → (not b ∨ reg-ok (LocState.regs s) Output) ≡ true) (sym e) refl
      go true  e = subst (λ b → (not b ∨ reg-ok (LocState.regs s) Output) ≡ true) (sym e) (o e)

  rkOf : ∀ {At Bt : ST.Ty 0} {si : SigOpInfo At Bt} {fs₀ mR fsR a} → Ready si fs₀ mR fsR a
       → sigop-regs-ok Bt (Mem.loc mR) ≡ sigop-regs-ok Bt (floc fsR)
  rkOf {mR = mR} {fsR = fsR} RD =
    trans (sro-t (Mem.loc mR) (proj₁ i) (λ e → proj₁ (Ready.o1ok RD e)))
          (sym (sro-t (floc fsR) (proj₂ i) (λ e → proj₂ (Ready.o1ok RD e))))
    where i = Armed.i1ok (Ready.armed RD)

  -- the answer's place, as `Sigop` asks it
  placeOf : ∀ {At Bt : ST.Ty 0} {si : SigOpInfo At Bt} {fs₀ mR fsR a} → Ready si fs₀ mR fsR a → AnsAt {Bt} fs₀ fsR
  placeOf {a = a} RD ib = a , Ready.place RD ib

  -- the flat `lea-slot j`, running and gated: `Output` its address, nothing else changed
  lea-eqF : ∀ j fs → LocState.halted (floc fs) ≡ false → (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
          → runS (lea-slot j ∷ []) fs
            ≡ record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Output (SV-Ptr (AtStack (cur (falloc fs)) j)) } ; fpc = suc (fpc fs) }
  lea-eqF j fs h bj = trans (cong (λ b → if b then fs else flat-step-straight (lea-slot j) fs) h)
                            (cong (λ G → straight-at G (lea-slot j) fs) bj)

  win-regs : ∀ s₁ s₂ rg₁ rg₂ loc n → Win s₁ s₂ loc n → Win (record s₁ { regs = rg₁ }) (record s₂ { regs = rg₂ }) loc n
  win-regs s₁ s₂ rg₁ rg₂ loc n w i lt = trans (rd-regs s₁ rg₁ (offsetLoc loc i)) (trans (w i lt) (sym (rd-regs s₂ rg₂ (offsetLoc loc i))))

  -- no answer in memory: nothing to place
  ans-none : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) {fs₀ mR fsR a} → in-memory? Bt ≡ false → Armed At fs₀ mR fsR a → Ready si fs₀ mR fsR a
  ans-none si nm A = record { armed = A ; o1 = λ e → ⊥-elim (t≢f (trans (sym e) nm)) ; o1ok = λ e → ⊥-elim (t≢f (trans (sym e) nm))
                            ; place = λ e → ⊥-elim (t≢f (trans (sym e) nm)) }
    where
      t≢f : true ≡ false → ⊥
      t≢f ()

  -- ★ a structured answer: its buffer `a` in `Output`, on both machines
  ans-mem : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) {fs₀ mR fsR a} → tsize Bt + a Data.Nat.≤ suc B
          → (a <ᵇ AllocState.frame-slots (falloc fsR)) ≡ true → Armed At fs₀ mR fsR a
          → Ready si fs₀ (run (lea-slot a) mR) (runS (lea-slot a ∷ []) fsR) a
  ans-mem {At} {Bt} si {fs₀} {mR} {fsR} {a} le ba A =
    subst (λ z → Ready si fs₀ (run (lea-slot a) mR) z a) (sym (lea-eqF a fsR (Mid.runs M) ba))
      (subst (λ z → Ready si fs₀ z fsL a) (sym (lea-v)) R)
    where
      M = Armed.mid A
      lm = Mem.loc mR
      alm = Mem.alloc mR
      s₀ = floc fsR
      al = falloc fsR
      vL : StoredValue FS
      vL = SV-Ptr (AtStack (cur alm) a)
      fL : StoredValue FS
      fL = SV-Ptr (AtStack (cur al) a)
      mL : Mem
      mL = mem (record lm { regs = writeReg (LocState.regs lm) Output vL }) alm
      fsL : FlatState
      fsL = record fsR { floc = record s₀ { regs = writeReg (LocState.regs s₀) Output fL } ; fpc = suc (fpc fsR) }
      lea-v : run (lea-slot a) mR ≡ mL
      lea-v = cong (λ G → if G then mem (proj₁ (exec-abstract (lea-slot a) lm alm)) (proj₂ (exec-abstract (lea-slot a) lm alm)) else faultM mR)
                   (trans (cong (λ q → a <ᵇ AllocState.frame-slots q) (MemRel.al-eq (Mid.rel M))) ba)
      ea : alm ≡ al
      ea = MemRel.al-eq (Mid.rel M)
      e₀ : al ≡ falloc fs₀
      e₀ = Mid.alloc M
      R : Ready si fs₀ mL fsL a
      R = record
        { armed = record
            { mid = mid-regs M (writeReg (LocState.regs lm) Output vL) (writeReg (LocState.regs s₀) Output fL) (suc (fpc fsR)) refl refl
            ; i1  = Armed.i1 A
            ; i1ok = Armed.i1ok A
            ; wn  = λ loc e → win-regs lm s₀ _ _ loc (tsize At) (Armed.wn A loc e) }
        ; o1    = λ _ → cong (λ q → SV-Ptr (AtStack (cur q) a)) ea
        ; o1ok  = λ _ → refl , refl
        ; place = λ _ → cong (λ q → SV-Ptr (AtStack (cur q) a)) e₀ , le }

  ----------------------------------------------------------------------
  -- ★ the environment: the operands' words, the results set
  ----------------------------------------------------------------------

  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt)
  open BufStep ldConst k ro B owner fb col us using (Rd)

  gets-cons : ∀ (e : Env) n ns {ws} → gets e (n ∷ ns) ≡ just ws
            → Σ (StoredValue FS) λ w → Σ (List (StoredValue FS)) λ ws′ → e n ≡ just w × gets e ns ≡ just ws′ × ws ≡ w ∷ ws′
  gets-cons e n ns {ws} g = go (e n) refl (gets e ns) refl
    where
      go : ∀ mw → e n ≡ mw → ∀ mws → gets e ns ≡ mws
         → Σ (StoredValue FS) λ w → Σ (List (StoredValue FS)) λ ws′ → e n ≡ just w × gets e ns ≡ just ws′ × ws ≡ w ∷ ws′
      go (just w) en (just ws′) eg = w , ws′ , en , eg , just-inj (trans (sym g) (trans (cong (λ x → Data.Maybe.maybe′ (λ w′ → Data.Maybe.maybe′ (λ ws″ → just (w′ ∷ ws″)) nothing (gets e ns)) nothing x) en)
                                                                                     (cong (Data.Maybe.maybe′ (λ ws″ → just (w ∷ ws″)) nothing) eg)))
        where
          just-inj : ∀ {x y : List (StoredValue FS)} → just x ≡ just y → x ≡ y
          just-inj refl = refl
      go (just w) en nothing eg = ⊥-elim (nj (trans (sym g) (trans (cong (λ x → Data.Maybe.maybe′ (λ w′ → Data.Maybe.maybe′ (λ ws″ → just (w′ ∷ ws″)) nothing (gets e ns)) nothing x) en)
                                                                   (cong (Data.Maybe.maybe′ (λ ws″ → just (w ∷ ws″)) nothing) eg))))
        where
          nj : ∀ {x : List (StoredValue FS)} → just x ≡ nothing → ⊥
          nj ()
      go nothing en mws eg = ⊥-elim (nj (trans (sym g) (cong (λ x → Data.Maybe.maybe′ (λ w′ → Data.Maybe.maybe′ (λ ws″ → just (w′ ∷ ws″)) nothing (gets e ns)) nothing x) en)))
        where
          nj : ∀ {x : List (StoredValue FS)} → just x ≡ nothing → ⊥
          nj ()

  gets-len : ∀ (e : Env) ns {ws} → gets e ns ≡ just ws → length ns ≡ length ws
  gets-len e []       refl = refl
  gets-len e (n ∷ ns) g =
    let (w , ws′ , en , eg , ew) = gets-cons e n ns g in trans (cong suc (gets-len e ns eg)) (cong length (sym ew))

  -- the names hold their words
  gets-rd : ∀ (e : Env) ns {ws} {fs : FlatState} {Lin : List ℕ} → gets e ns ≡ just ws → (∀ n → memN n ns ≡ true → memN n Lin ≡ true)
          → NamesAt e fs Lin → Rd fs ns ws
  gets-rd e []       refl us nm = tt
  gets-rd e (n ∷ ns) {ws} {fs} {Lin} g us nm =
    let (w , ws′ , en , eg , ew) = gets-cons e n ns g in
    subst (Rd fs (n ∷ ns)) (sym ew)
          (nm n (us n (cong (Data.Bool._∨ memN n ns) (refl-ᵇ n))) w en , gets-rd e ns {fs = fs} {Lin = Lin} eg (λ x mx → us x (∨-l (x Data.Nat.≡ᵇ n) mx)) nm)

  -- the results set
  sets-other : ∀ (e : Env) ns ws n → memN n ns ≡ false → sets e ns ws n ≡ e n
  sets-other e []       ws       n q = refl
  sets-other e (d ∷ ds) []       n q = refl
  sets-other e (d ∷ ds) (w ∷ ws) n q =
    trans (sets-other (set e d w) ds ws n (∨f₂ (n Data.Nat.≡ᵇ d) q))
          (cong (λ b → if b then just w else e n) (dne))
    where
      nd : (n Data.Nat.≡ᵇ d) ≡ false
      nd = ∨f (n Data.Nat.≡ᵇ d) q
        where
          ∨f : ∀ b {c} → b Data.Bool.∨ c ≡ false → b ≡ false
          ∨f false _ = refl
          ∨f true  ()
      ∨f₂ : ∀ b {c} → b Data.Bool.∨ c ≡ false → c ≡ false
      ∨f₂ false e = e
      ∨f₂ true  ()
      dne : does (n Data.Nat.≟ d) ≡ false
      dne = nd

  open Sets {FlatState} {StoredValue FS} rdC col using (setsE)

  sets-eq : ∀ (e : Env) ns ws → sets e ns ws ≡ setsE e ns ws
  sets-eq e (n ∷ ns) (w ∷ ws) = sets-eq (set e n w) ns ws
  sets-eq e []       ws       = refl
  sets-eq e (n ∷ ns) []       = refl

  -- a result named: its word
  sets-def : ∀ (e : Env) ns ws d → length ns Data.Nat.≤ length ws → memN d ns ≡ true → Σ (StoredValue FS) λ w → sets e ns ws d ≡ just w
  sets-def e (n ∷ ns) (w ∷ ws) d le q = go (memN d ns) refl
    where
      go : ∀ b → memN d ns ≡ b → Σ (StoredValue FS) λ w′ → sets (set e n w) ns ws d ≡ just w′
      go true  e′ = sets-def (set e n w) ns ws d (Data.Nat.Properties.≤-pred le) e′
      go false e′ = w , trans (sets-other (set e n w) ns ws d e′) (cong (λ b → if b then just w else e d) (∨-r′ (d Data.Nat.≡ᵇ n) q e′))
        where
          ∨-r′ : ∀ b {c} → b Data.Bool.∨ c ≡ true → c ≡ false → b ≡ true
          ∨-r′ true  _ _ = refl
          ∨-r′ false x y = ⊥-elim (t≢f (trans (sym x) y))
            where
              t≢f : true ≡ false → ⊥
              t≢f ()
  sets-def e []       ws       d le ()
  sets-def e (n ∷ ns) []       d () q

  -- every word named `NS`
  sets-ns : ∀ (e : Env) ns ws → (∀ n w → e n ≡ just w → NS w) → All NS ws → ∀ n w → sets e ns ws n ≡ just w → NS w
  sets-ns e (d ∷ ds) (x ∷ xs) nsE (px ∷ pxs) = sets-ns (set e d x) ds xs nsE′ pxs
    where
      nsE′ : ∀ n w → set e d x n ≡ just w → NS w
      nsE′ n w en = go (does (n Data.Nat.≟ d)) refl
        where
          go : ∀ b → does (n Data.Nat.≟ d) ≡ b → NS w
          go true  q = subst NS (just-inj (trans (sym (cong (λ b → if b then just x else e n) q)) en)) px
            where
              just-inj : ∀ {a b : StoredValue FS} → just a ≡ just b → a ≡ b
              just-inj refl = refl
          go false q = nsE n w (trans (sym (cong (λ b → if b then just x else e n) q)) en)
  sets-ns e []       ws       nsE A = nsE
  sets-ns e (d ∷ ds) []       nsE A = nsE

  -- ★ the argument set: a scalar's word, or the buffer's address
  arm-reg : ∀ {At : ST.Ty 0} n w {m fs₀ fs a} → Mid m fs₀ fs a → FitsC (col n) fs → rdC fs₀ (col n) ≡ just w → NS w
          → Armed At fs₀ (withI w m) (runS (get Input1 n ∷ []) fs) a
  arm-reg {At} n w M Fn rn ns = let G = arg-reg n w M Fn rn ns (tsize At) in
    record { mid = proj₁ G ; i1 = proj₁ (proj₂ G) ; i1ok = proj₁ (proj₂ (proj₂ G)) ; wn = proj₂ (proj₂ (proj₂ G)) }

  arm-mem : ∀ {At : ST.Ty 0} {m fs₀ fs a} → Mid m fs₀ fs a → (0 <ᵇ AllocState.frame-slots (falloc fs)) ≡ true → tsize At Data.Nat.≤ a
          → Armed At fs₀ (run mov-to-input (run (lea-slot 0) m)) (runS (lea-slot 0 ∷ mov-to-input ∷ []) fs) a
  arm-mem {At} M b0 le = let G = arg-mem M b0 (tsize At) le in
    record { mid = proj₁ G ; i1 = proj₁ (proj₂ G) ; i1ok = proj₁ (proj₂ (proj₂ G)) ; wn = proj₂ (proj₂ (proj₂ G)) }

  ----------------------------------------------------------------------
  -- ★ the answer's words: held, `NS`, on both machines
  ----------------------------------------------------------------------

  open AbstractExec {FS} using (PlainWord; pw-lit; pw-tag)

  pw-ns : ∀ {w} → PlainWord w → NS w
  pw-ns pw-lit = ns-lit
  pw-ns pw-tag = ns-tag

  -- a window of plain words: a list it holds
  plain-holds : ∀ s f j n → Plain s f j n → Σ (List (StoredValue FS)) λ xs → length xs ≡ n × Holds s f j xs × All NS xs
  plain-holds s f j zero    p = [] , refl , tt , []
  plain-holds s f j (suc n) p =
    let (w , r , pw) = p j Data.Nat.Properties.≤-refl (Data.Nat.s≤s (Data.Nat.Properties.m≤n+m j n))
        (xs , ln , H , A) = plain-holds s f (suc j) n
                              (λ j′ le lt → p j′ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n j) le)
                                               (subst (j′ <_) (Data.Nat.Properties.+-suc n j) lt))
    in w ∷ xs , cong suc ln , (r , H) , pw-ns pw ∷ A

  -- a list held by one state, held by another agreeing on its slots
  holds-agree′ : ∀ {s₁ s₂ f} j xs → (∀ j′ → j Data.Nat.≤ j′ → j′ < length xs + j → readLoc s₂ (AtStack f j′) ≡ readLoc s₁ (AtStack f j′))
               → Holds s₁ f j xs → Holds s₂ f j xs
  holds-agree′ j []       e H        = tt
  holds-agree′ j (x ∷ xs) e (h , H) =
    trans (e j Data.Nat.Properties.≤-refl (Data.Nat.s≤s (Data.Nat.Properties.m≤n+m j (length xs)))) h
    , holds-agree′ (suc j) xs (λ j′ le lt → e j′ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n j) le)
                                                (subst (j′ <_) (Data.Nat.Properties.+-suc (length xs) j) lt)) H

  -- ★ on a halted, faulted machine `bufOut` changes how it ends nothing
  bufOut-stop : ∀ j n m → LocState.halted (Mem.loc m) ≡ true → LocState.faulted (Mem.loc m) ≡ true
              → (LocState.halted (Mem.loc (proj₂ (bufOut j n m))) ≡ true) × (LocState.faulted (Mem.loc (proj₂ (bufOut j n m))) ≡ true)
                × (LocState.left (Mem.loc (proj₂ (bufOut j n m))) ≡ LocState.left (Mem.loc m))
                × (LocState.ev-log (Mem.loc (proj₂ (bufOut j n m))) ≡ LocState.ev-log (Mem.loc m))
  bufOut-stop j zero    m h f = h , f , refl , refl
  bufOut-stop j (suc n) m h f =
    let (h′ , f′ , l′ , g′) = one in
    let (h″ , f″ , l″ , g″) = bufOut-stop (suc j) n m₁ h′ f′ in h″ , f″ , trans l″ l′ , trans g″ g′
    where
      open Words ldConst using (run-by)
      m₁ = run (load-from-slot j) m
      P : Mem → Set
      P z = (LocState.halted (Mem.loc z) ≡ true) × (LocState.faulted (Mem.loc z) ≡ true)
            × (LocState.left (Mem.loc z) ≡ LocState.left (Mem.loc m)) × (LocState.ev-log (Mem.loc z) ≡ LocState.ev-log (Mem.loc m))
      lw : ∀ mv → P (mem (exec-load-with-value Output mv (Mem.loc m)) (Mem.alloc m))
      lw (just v) = h , f , refl , refl
      lw nothing  = refl , refl , refl , refl
      one : P m₁
      one = run-by (load-from-slot j) P (Mem.loc m) (Mem.alloc m)
                   (lw (readLoc (Mem.loc m) (AtStack (AllocState.current-frame (Mem.alloc m)) j))) (refl , refl , refl , refl)

  ----------------------------------------------------------------------
  -- ★★ (D564) THE OPERANDS INTO THE BUFFER AND THE ARGUMENT SET
  ----------------------------------------------------------------------

  -- the layout's facts at the start: every name placed, the buffer's slots in the frame, below the names
  record Frame (fs : FlatState) : Set where
    field
      fit : ∀ n → FitsC (col n) fs
      bf  : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true

  frame-al : ∀ {fs fs′} → falloc fs′ ≡ falloc fs → Frame fs → Frame fs′
  frame-al {fs} {fs′} ea Fr = record { fit = λ n → fits-al {fs} {fs′} (col n) ea (Frame.fit Fr n)
                          ; bf = λ j′ lt → subst (λ q → (j′ <ᵇ AllocState.frame-slots q) ≡ true) (sym ea) (Frame.bf Fr j′ lt) }

  -- the buffer written: `Mid` with the operands' words in it
  buffered : ∀ as ws m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → Frame fs → length as ≡ length ws → length ws Data.Nat.≤ suc B
           → Rd fs as ws → Mid (Step.bufIn {FS} {ℕ} Data.Nat._≟_ ldConst 0 ws m) fs (runS (toBuf 0 as) fs) (length ws)
  buffered as ws m fs R h Fr ln le rd =
    mid-buf R (toBuf-core 0 as ws m fs R h (Frame.fit Fr) (λ j′ lt → Frame.bf Fr j′ (Data.Nat.Properties.<-≤-trans lt (subst (Data.Nat._≤ suc B) (sym ln) le))) (subst (Data.Nat._≤ suc B) (sym ln) le) rd)
              (bufIn-core 0 ws m (λ j′ lt → subst (λ q → (j′ <ᵇ AllocState.frame-slots q) ≡ true) (sym (MemRel.al-eq R)) (Frame.bf Fr j′ lt)) le)

  -- ★ a scalar argument
  armed-reg : ∀ {At : ST.Ty 0} a₀ rest w₀ ws′ m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → Frame fs
            → length rest ≡ length ws′ → suc (length ws′) Data.Nat.≤ suc B → Rd fs (a₀ ∷ rest) (w₀ ∷ ws′) → NS w₀
            → Armed At fs (withI w₀ (Step.bufIn {FS} {ℕ} Data.Nat._≟_ ldConst 0 (w₀ ∷ ws′) m))
                          (runS (get Input1 a₀ ∷ []) (runS (toBuf 0 (a₀ ∷ rest)) fs)) (suc (length ws′))
  armed-reg a₀ rest w₀ ws′ m fs R h Fr ln le rd ns =
    arm-reg a₀ w₀ M₁ (Frame.fit (frame-al {fs} {runS (toBuf 0 (a₀ ∷ rest)) fs} (Mid.alloc M₁) Fr) a₀) (proj₁ rd) ns
    where
      M₁ = buffered (a₀ ∷ rest) (w₀ ∷ ws′) m fs R h Fr (cong suc ln) le rd

  -- ★ a structured (or no) argument
  armed-mem : ∀ {At : ST.Ty 0} as ws m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → Frame fs
            → length as ≡ length ws → length ws Data.Nat.≤ suc B → Rd fs as ws → tsize At Data.Nat.≤ length ws
            → Armed At fs (run mov-to-input (run (lea-slot 0) (Step.bufIn {FS} {ℕ} Data.Nat._≟_ ldConst 0 ws m)))
                          (runS (lea-slot 0 ∷ mov-to-input ∷ []) (runS (toBuf 0 as) fs)) (length ws)
  armed-mem as ws m fs R h Fr ln le rd lt =
    arm-mem M₁ (Frame.bf (frame-al {fs} {runS (toBuf 0 as) fs} (Mid.alloc M₁) Fr) 0 (Data.Nat.s≤s Data.Nat.z≤n)) lt
    where
      M₁ = buffered as ws m fs R h Fr ln le rd

  ----------------------------------------------------------------------
  -- ★★ (D564) THE SIGOP AND ITS ANSWER OUT
  ----------------------------------------------------------------------

  open Stopped ldConst using (Stop; module Stop)
  open OutStep ldConst k ro B owner fb col us using (put-core)
  open Def {FlatState} {StoredValue FS} rdC col using (keep-step; keep-on)
  open Sets {FlatState} {StoredValue FS} rdC col using (sets-step)

  Done : Mem → FlatState → Env → List ℕ → Set
  Done m′ fs′ e′ out = (MemRel B m′ fs′ × NamesAt e′ fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop m′ fs′

  -- ★ (D816) two memories alike to the relation: the same allocator, ends, log and public words (a word SigOp's
  -- buffered run and its value differ only in the frame's slots)
  record Alike (m₁ m₂ : Mem) : Set where
    field
      a-al  : Mem.alloc m₁ ≡ Mem.alloc m₂
      a-hlt : LocState.halted (Mem.loc m₁) ≡ LocState.halted (Mem.loc m₂)
      a-flt : LocState.faulted (Mem.loc m₁) ≡ LocState.faulted (Mem.loc m₂)
      a-lft : LocState.left (Mem.loc m₁) ≡ LocState.left (Mem.loc m₂)
      a-log : LocState.ev-log (Mem.loc m₁) ≡ LocState.ev-log (Mem.loc m₂)
      a-pub : ∀ l → Pub l → readLoc (Mem.loc m₁) l ≡ readLoc (Mem.loc m₂) l

  done-alike : ∀ {m₁ m₂ fs′ e′ out} → Alike m₁ m₂ → Done m₁ fs′ e′ out → Done m₂ fs′ e′ out
  done-alike A (inj₁ (R , N , h)) =
    inj₁ (record { al-eq = trans (sym (Alike.a-al A)) (MemRel.al-eq R) ; hlt-eq = trans (sym (Alike.a-hlt A)) (MemRel.hlt-eq R)
                 ; flt-eq = trans (sym (Alike.a-flt A)) (MemRel.flt-eq R) ; lft-eq = trans (sym (Alike.a-lft A)) (MemRel.lft-eq R)
                 ; log-eq = trans (sym (Alike.a-log A)) (MemRel.log-eq R) ; pub = λ l p → trans (sym (Alike.a-pub A l p)) (MemRel.pub R l p) }
         , N , h)
  done-alike A (inj₂ S) =
    inj₂ (record { v-halted = trans (sym (Alike.a-hlt A)) (Stop.v-halted S) ; f-halted = Stop.f-halted S
                 ; end-eq = trans (cong₂ _,_ (sym (Alike.a-lft A)) (sym (Alike.a-flt A))) (Stop.end-eq S)
                 ; log-eq = trans (sym (Alike.a-log A)) (Stop.log-eq S) })
    where open import Relation.Binary.PropositionalEquality using (cong₂)

  -- what the defined names ask of the names live after them
  record Seps (ds : List ℕ) (Lin out : List ℕ) : Set where
    field
      live : ∀ n → memN n out ≡ true → memN n ds ≡ false → memN n Lin ≡ true
      sepO : ∀ n → memN n out ≡ true → memN n ds ≡ false → ∀ d → memN d ds ≡ true → col n ≢ col d
      sepD : ∀ d d′ → memN d ds ≡ true → memN d′ ds ≡ true → d′ ≢ d → col d′ ≢ col d
      -- plan 0.166 (D788): a name live across, at a colour the SigOp keeps (the checker's `cross-sig`)
      kept : ∀ n → memN n out ≡ true → memN n ds ≡ false → KeptC (col n)

  -- both machines stopped after the sigop: how they end agrees
  stop-T : ∀ {m′ fs′} → MemRel B m′ fs′ → LocState.halted (floc fs′) ≡ true → Stop m′ fs′
  stop-T R h = record { v-halted = trans (MemRel.hlt-eq R) h ; f-halted = h
                      ; end-eq = cong₂ _,_ (MemRel.lft-eq R) (MemRel.flt-eq R) ; log-eq = MemRel.log-eq R }
    where open import Relation.Binary.PropositionalEquality using (cong₂)

  -- ★ a register answer, named `r`
  out-reg : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) {fs mR fsR a} → Ready si fs mR fsR a → Frame fs
          → (fits-in-reg? Bt ≡ nothing → ⊥) → ∀ (e : Env) r {Lin out : List ℕ} → NamesAt e fs Lin → Seps (r ∷ []) Lin out
          → Done (run (instr-sigop si) mR) (runS (put r) (runS (instr-sigop si ∷ []) fsR)) (sets e (r ∷ []) (outOf (run (instr-sigop si) mR) ∷ [])) out
  out-reg {At} {Bt} si {fs} {mR} {fsR} {a} RD Fr nf e r {Lin} {out} nm S =
    subst (λ z → Done (run (instr-sigop si) mR) (runS (put r) z) (sets e (r ∷ []) (outOf (run (instr-sigop si) mR) ∷ [])) out) (sym f-eq)
      (subst (λ z → Done z (runS (put r) fsT) (sets e (r ∷ []) (outOf z ∷ [])) out) (sym v-eq) (go (LocState.halted T₂) refl))
    where
      A = Ready.armed RD
      open Sigop si (Armed.mid A) (Armed.i1 A) (Ready.o1 RD) (Armed.wn A) (placeOf RD) (rkOf RD)
      PT = post
      fits-word : ∀ {X} → Once.Type.FitsInReg X → ans-word X ≡ true
      fits-word Once.Type.fits-int   = refl
      fits-word Once.Type.fits-float = refl
      aw : ans-word Bt ≡ true
      aw = fw (fits-in-reg? Bt) refl
        where
          fw : ∀ mf → fits-in-reg? Bt ≡ mf → ans-word Bt ≡ true
          fw nothing  q = ⊥-elim (nf q)
          fw (just f) q = fits-word f
      go : ∀ b → LocState.halted T₂ ≡ b → Done mT (runS (put r) fsT) (sets e (r ∷ []) (outOf mT ∷ [])) out
      go true  hT = inj₂ (subst (Stop mT) (sym (runS-halted (put r) fsT hT)) (stop-T (PostS.rel PT) hT))
      go false hT = inj₁ (Post.rel Q , subst (λ e′ → NamesAt e′ fsE out) (sym (sets-eq e (r ∷ []) (outOf mT ∷ []))) nmE , Post.runs Q)
        where
          Q = put-core r mT fsT (PostS.rel PT) hT (Frame.fit (frame-al {fs} {fsT} (PostS.alloc PT) Fr) r) (out-okT aw)
          fsE = runS (put r) fsT
          oT : outOf mT ≡ readReg (LocState.regs (floc fsT)) Output
          oT = reg-out (λ f → ⊥-elim (nf f))
          -- (D788) the names live across the SigOp, at colours it keeps
          Lx = minusN out (r ∷ [])
          nmT : NamesAt e fsT Lx
          nmT = keep-on {e} {fs} {fsT} {Lin = Lin} {out = Lx} KeptC nm (PostS.others PT)
                  (λ n m → let p = minus-mem n out (r ∷ []) m in Seps.live S n (proj₁ p) (proj₂ p))
                  (λ n m → let p = minus-mem n out (r ∷ []) m in Seps.kept S n (proj₁ p) (proj₂ p))
          nmE = sets-step (r ∷ []) (outOf mT ∷ []) {e} {fsT} {fsE} {Lin = Lx} {out = out}
                  (fsE , (trans (Post.at-d Q) (cong just (sym oT)) , Post.others Q) , (λ c → refl))
                  nmT (λ n m nd → mem-minus n out (r ∷ []) m nd) (Seps.sepO S) (Seps.sepD S)

  -- ★ no answer, no names
  out-none : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) {fs mR fsR a} → Ready si fs mR fsR a
           → ∀ (e : Env) {Lin out : List ℕ} → NamesAt e fs Lin → Seps [] Lin out
           → Done (run (instr-sigop si) mR) (runS [] (runS (instr-sigop si ∷ []) fsR)) e out
  out-none {At} {Bt} si {fs} {mR} {fsR} {a} RD e {Lin} {out} nm S =
    subst (λ z → Done (run (instr-sigop si) mR) z e out) (sym f-eq)
      (subst (λ z → Done z fsT e out) (sym v-eq) (go (LocState.halted T₂) refl))
    where
      A = Ready.armed RD
      open Sigop si (Armed.mid A) (Armed.i1 A) (Ready.o1 RD) (Armed.wn A) (placeOf RD) (rkOf RD)
      PT = post
      go : ∀ b → LocState.halted T₂ ≡ b → Done mT fsT e out
      go true  hT = inj₂ (stop-T (PostS.rel PT) hT)
      go false hT = inj₁ (PostS.rel PT , keep-on {e} {fs} {fsT} {Lin = Lin} {out = out} KeptC nm (PostS.others PT)
                                           (λ n m → Seps.live S n m refl) (λ n m → Seps.kept S n m refl) , hT)

  -- ★ a register answer is NS
  ns-reg : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) {fs mR fsR a} → Ready si fs mR fsR a → (fits-in-reg? Bt ≡ nothing → ⊥)
         → All NS (outOf (run (instr-sigop si) mR) ∷ [])
  ns-reg {At} {Bt} si {fs} {mR} {fsR} {a} RD nf = subst (λ z → NS (outOf z)) (sym v-eq) (go (fits-in-reg? Bt) refl) ∷ []
    where
      A = Ready.armed RD
      open Sigop si (Armed.mid A) (Armed.i1 A) (Ready.o1 RD) (Armed.wn A) (placeOf RD) (rkOf RD)
      go : ∀ mf → fits-in-reg? Bt ≡ mf → NS (outOf mT)
      go nothing  q = ⊥-elim (nf q)
      go (just f) q = out-ns si s₁ f q

  -- ★ a structured answer, its words read back into the names `rs`
  out-mem : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) {fs mR fsR a} (RD : Ready si fs mR fsR a) → Frame fs
          → (ib : in-memory? Bt ≡ true) → (v : ⟦ Bt ⟧) → sigop-answer si (Mem.loc mR) ≡ just v
          → ∀ (e : Env) rs {Lin out : List ℕ} → length rs ≡ tsize Bt → NamesAt e fs Lin → Seps rs Lin out
          → Done (proj₂ (bufOut a (length rs) (run (instr-sigop si) mR))) (runS (fromBuf a rs) (runS (instr-sigop si ∷ []) fsR))
                 (sets e rs (proj₁ (bufOut a (length rs) (run (instr-sigop si) mR)))) out
            × (LocState.halted (Mem.loc (proj₂ (bufOut a (length rs) (run (instr-sigop si) mR)))) ≡ false
               → All NS (proj₁ (bufOut a (length rs) (run (instr-sigop si) mR))))
  out-mem {At} {Bt} si {fs} {mR} {fsR} {a} RD Fr ib v aj e rs {Lin} {out} lrs nm S =
    subst (λ z → G mR′ z) (sym f-eq) (subst (λ z → G z fsT) (sym v-eq) (go (LocState.halted T₂) refl))
    where
      A = Ready.armed RD
      open Sigop si (Armed.mid A) (Armed.i1 A) (Ready.o1 RD) (Armed.wn A) (placeOf RD) (rkOf RD)
      PT = post
      mR′ = run (instr-sigop si) mR
      G : Mem → FlatState → Set
      G z y = Done (proj₂ (bufOut a (length rs) z)) (runS (fromBuf a rs) y) (sets e rs (proj₁ (bufOut a (length rs) z))) out
              × (LocState.halted (Mem.loc (proj₂ (bufOut a (length rs) z))) ≡ false → All NS (proj₁ (bufOut a (length rs) z)))
      M = Armed.mid A
      F = cur (falloc fs)
      bound : tsize Bt + a Data.Nat.≤ suc B
      bound = proj₂ (Ready.place RD ib)
      go : ∀ b → LocState.halted T₂ ≡ b → G mT fsT
      go true hT = inj₂ stp , λ hv → ⊥-elim (t≢f (trans (sym (proj₁ BS)) hv))
        where
          t≢f : true ≡ false → ⊥
          t≢f ()
          fT : LocState.faulted T₂ ≡ true
          fT = halt-faults s₂ al ib hT
          RT = PostS.rel PT
          BS = bufOut-stop a (length rs) mT (trans (MemRel.hlt-eq RT) hT) (trans (MemRel.flt-eq RT) fT)
          stp : Stop (proj₂ (bufOut a (length rs) mT)) (runS (fromBuf a rs) fsT)
          stp = subst (Stop (proj₂ (bufOut a (length rs) mT))) (sym (runS-halted (fromBuf a rs) fsT hT))
                  (record { v-halted = proj₁ BS ; f-halted = hT
                          ; end-eq = cong₂ _,_ (trans (proj₁ (proj₂ (proj₂ BS))) (MemRel.lft-eq RT)) (trans (proj₁ (proj₂ BS)) (sym fT))
                          ; log-eq = trans (proj₂ (proj₂ (proj₂ BS))) (MemRel.log-eq RT) })
            where open import Relation.Binary.PropositionalEquality using (cong₂)
      go false hT = subst H (sym lnr) (inj₁ (relE , namesE , proj₁ (proj₂ (proj₂ FB))) , λ _ → subst (All NS) (sym (proj₁ BO)) AN)
        where
          PP : Plain T₂ F a (tsize Bt)
          PP = ans-plain ib v aj
          PH = plain-holds T₂ F a (tsize Bt) PP
          xs = proj₁ PH
          lnx : length xs ≡ tsize Bt
          lnx = proj₁ (proj₂ PH)
          Hf : Holds T₂ F a xs
          Hf = proj₁ (proj₂ (proj₂ PH))
          AN : All NS xs
          AN = proj₂ (proj₂ (proj₂ PH))
          lnr : length rs ≡ length xs
          lnr = trans lrs (sym lnx)
          le : a + length xs Data.Nat.≤ suc B
          le = subst (λ n → a + n Data.Nat.≤ suc B) (sym lnx) (subst (Data.Nat._≤ suc B) (Data.Nat.Properties.+-comm (tsize Bt) a) bound)
          alT : falloc fsT ≡ falloc fs
          alT = PostS.alloc PT
          FrT = frame-al {fs} {fsT} alT Fr
          HfT : Holds (floc fsT) (cur (falloc fsT)) a xs
          HfT = subst (λ q → Holds T₂ (cur q) a xs) (sym alT) Hf
          fsE = runS (fromBuf a rs) fsT
          FB = fromBuf-core rs xs a mT fsT lnr (PostS.rel PT) hT (Frame.fit FrT) (λ j′ lt → Frame.bf FrT j′ (Data.Nat.Properties.<-≤-trans lt le)) le HfT
          HV₀ : Holds T₁ F a xs
          HV₀ = holds-agree′ a xs
                  (λ j′ le′ lt′ → ans ib v aj j′ le′ (subst (λ n → j′ < n + a) lnx lt′)) Hf
          HV : Holds (Mem.loc mT) (cur (Mem.alloc mT)) a xs
          HV = subst (λ q → Holds T₁ (cur q) a xs) (sym (Mid.alloc M)) HV₀
          BO = bufOut-core a xs mT HV (Frame.bf (frame-al {fs} {fsR} (Mid.alloc M) Fr)) le
          -- (D788) the names live across the SigOp, at colours it keeps
          Lx = minusN out rs
          nmT : NamesAt e fsT Lx
          nmT = keep-on {e} {fs} {fsT} {Lin = Lin} {out = Lx} KeptC nm (PostS.others PT)
                  (λ n m → let p = minus-mem n out rs m in Seps.live S n (proj₁ p) (proj₂ p))
                  (λ n m → let p = minus-mem n out rs m in Seps.kept S n (proj₁ p) (proj₂ p))
          relE : MemRel B (proj₂ (bufOut a (length xs) mT)) fsE
          relE = subst (λ z → MemRel B z fsE) (sym (proj₂ (proj₂ BO))) (rel-regs (proj₁ (proj₂ BO)) (proj₁ (proj₂ FB)))
          namesE : NamesAt (sets e rs (proj₁ (bufOut a (length xs) mT))) fsE out
          namesE = subst (λ ws → NamesAt (sets e rs ws) fsE out) (sym (proj₁ BO))
                     (subst (λ e′ → NamesAt e′ fsE out) (sym (sets-eq e rs xs))
                       (sets-step rs xs {e} {fsT} {fsE} {Lin = Lx} {out = out} (proj₁ FB) nmT (λ n m nd → mem-minus n out rs m nd) (Seps.sepO S) (Seps.sepD S)))
          H : ℕ → Set
          H n = Done (proj₂ (bufOut a n mT)) fsE (sets e rs (proj₁ (bufOut a n mT))) out
                × (LocState.halted (Mem.loc (proj₂ (bufOut a n mT))) ≡ false → All NS (proj₁ (bufOut a n mT)))

  ----------------------------------------------------------------------
  -- ★ (D564) THE VCODE MACHINE'S HEAP STAYS NS through a vop
  ----------------------------------------------------------------------

  open Words ldConst using (run-hns)
  open AbstractExec {FS} using (writeTyped-keeps; sigop-store)
  open MemOps {FS} using (writeLoc)

  -- a plain word written anywhere keeps the heap NS
  plain-hns : ∀ s loc w → PlainWord w → HeapNS s → HeapNS (writeLoc s loc w)
  plain-hns s (AtStack f j)  w pw H = H
  plain-hns s (AtDynamic hl) .(SV-Lit _ _) pw-lit H hl′ w′ e = go (Once.Memory.HeapAddress._≟HL_ hl hl′) e
    where
      go : ∀ d → MemOps.writeHeapMem-aux {FS} d (LocState.heapMem s hl′) _ ≡ just w′ → NS w′
      go (yes _) refl = ns-lit
      go (no _)  q    = H hl′ w′ q
  plain-hns s (AtDynamic hl) .(SV-Tag _) pw-tag H hl′ w′ e = go (Once.Memory.HeapAddress._≟HL_ hl hl′) e
    where
      go : ∀ d → MemOps.writeHeapMem-aux {FS} d (LocState.heapMem s hl′) _ ≡ just w′ → NS w′
      go (yes _) refl = ns-tag
      go (no _)  q    = H hl′ w′ q

  -- the sigop: its store writes plain words
  sig-hns : ∀ {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) s al → HeapNS s → HeapNS (proj₁ (exec-abstract (instr-sigop si) s al))
  sig-hns {At} {Bt} si s al H = go (in-memory? Bt) (sv-as-loc (readReg (LocState.regs s) Output)) (sigop-answer si s)
    where
      go : ∀ b L (x : Maybe ⟦ Bt ⟧) → HeapNS (sigop-store-at {B = Bt} b L x s)
      go false L        x        = H
      go true  (just l) (just v) = writeTyped-keeps HeapNS (λ s′ loc w pw h → plain-hns s′ loc w pw h) Bt v l s H
      go true  (just l) nothing  = H
      go true  nothing  x        = H

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (bufIn; argM; ansM; ansOut; Kind; opRun)
  open Step.Kind

  -- the buffer's instructions keep the heap
  bufIn-hns : ∀ j ws m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (bufIn j ws m))
  bufIn-hns j []       m H = H
  bufIn-hns j (w ∷ ws) m H =
    bufIn-hns (suc j) ws (run (store-at-slot j) (withO w m)) (run-hns (store-at-slot j) (Mem.loc (withO w m)) (Mem.alloc m) H (λ H′ → H′))

  bufOut-hns : ∀ j n m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (bufOut j n m)))
  bufOut-hns j zero    m H = H
  bufOut-hns j (suc n) m H =
    bufOut-hns (suc j) n (run (load-from-slot j) m)
               (run-hns (load-from-slot j) (Mem.loc m) (Mem.alloc m) H (λ H′ → lw-hns Output (readLoc (Mem.loc m) (AtStack (AllocState.current-frame (Mem.alloc m)) j)) (Mem.loc m) H′))

  -- `mov-to-input` writes a register only
  mv-hns : ∀ s al → HeapNS s → HeapNS (proj₁ (exec-abstract mov-to-input s al))
  mv-hns s al H = H

  argM-hns : ∀ kd ws m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (argM kd ws m))
  argM-hns k-reg  (w ∷ _) m H = H
  argM-hns k-reg  []      m H = H
  argM-hns k-mem  ws      m H = run-hns mov-to-input (Mem.loc (run (lea-slot 0) m)) (Mem.alloc (run (lea-slot 0) m))
                                        (run-hns (lea-slot 0) (Mem.loc m) (Mem.alloc m) H (λ H′ → H′)) (mv-hns (Mem.loc (run (lea-slot 0) m)) (Mem.alloc (run (lea-slot 0) m)))
  argM-hns k-none ws      m H = run-hns mov-to-input (Mem.loc (run (lea-slot 0) m)) (Mem.alloc (run (lea-slot 0) m))
                                        (run-hns (lea-slot 0) (Mem.loc m) (Mem.alloc m) H (λ H′ → H′)) (mv-hns (Mem.loc (run (lea-slot 0) m)) (Mem.alloc (run (lea-slot 0) m)))

  ansM-hns : ∀ kd a m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (ansM kd a m))
  ansM-hns k-mem  a m H = run-hns (lea-slot a) (Mem.loc m) (Mem.alloc m) H (λ H′ → H′)
  ansM-hns k-reg  a m H = H
  ansM-hns k-none a m H = H

  ansOut-hns : ∀ kd a r m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (ansOut kd a r m)))
  ansOut-hns k-reg  a r m H = H
  ansOut-hns k-mem  a r m H = bufOut-hns a r m H
  ansOut-hns k-none a r m H = H

  -- ★ a vop
  op-hns : ∀ sg ws r m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (proj₂ (opRun sg ws r m)))
  op-hns sg ws r m H =
    ansOut-hns kB (length ws) r (run (instr-sigop (Sig.info sg)) m₂)
      (run-hns (instr-sigop (Sig.info sg)) (Mem.loc m₂) (Mem.alloc m₂) (ansM-hns kB (length ws) m₁ (argM-hns kA ws m₀ (bufIn-hns 0 ws m H)))
               (sig-hns (Sig.info sg) (Mem.loc m₂) (Mem.alloc m₂)))
    where
      kA = Step.kind {FS} {ℕ} Data.Nat._≟_ ldConst (SigOpInfo.baseA (Sig.info sg))
      kB = Step.kind {FS} {ℕ} Data.Nat._≟_ ldConst (SigOpInfo.conB (Sig.info sg))
      m₀ = bufIn 0 ws m
      m₁ = argM kA ws m₀
      m₂ = ansM kB (length ws) m₁
