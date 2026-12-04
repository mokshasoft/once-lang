-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitOp — plan 0.159 R4 (g) (D562): ★ `vop s as rs`, A
-- SIGOP.
--
-- The emission: the operands into the buffer (`toBuf 0 as`), the argument
-- register (`argC`: a scalar's word, else the buffer's address), the answer
-- register (`ansC`: a structured answer's buffer), the sigop, the answer
-- into the results (`outC`). The VCode machine: `bufIn`, `argM`, `ansM`, the
-- sigop, `ansOut`. Between the instructions the two machines are `Mid`:
-- related, agreeing on the buffer's window, the names as they were. The
-- sigop step is `ReadLocal.SigStep` on the two states.
--
-- `Kinds`: the emission's and the VCode machine's kinds of a base agree, and
-- a kind says what the sigop does with `Output` (`in-memory?`, `fits-in-reg?`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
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
open import Once.LinCore.Flat using (Lit)
open import Once.Type using (fits-in-reg?)
import Once.Spec.Type as ST

module Once.LinCore.EmitOp (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode fmt using (module Step)
import Once.LinCore.VEmit
open import Once.LinCore.EmitFlat {FS} using (runS; runS-++)
open import Once.LinCore.EmitLit fmt {FS} using (Pub; module Rel; stack-other)
open import Once.LinCore.EmitPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.EmitStore fmt {FS} using (module StoreStep)
open import Once.LinCore.EmitBuf fmt {FS} using (module BufStep; buf-apart; Holds)
open import Once.LinCore.EmitNames fmt using (module Sets)
open import Once.LinCore.EmitStop fmt {FS} using (NS; ns-lit; ns-tag; ns-code; ns-heap)
open import Once.LinCore.ReadLocal {FS} using (Win; module SigStep; Hi; store-hi; store-fill; InW; Or)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; effect)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Once.Semantics.Machine using (module Value)
open Value using (⟦_⟧)
open import Once.Memory.HeapAddress using (offsetHL)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc)
open AbstractExec {FS} using (reg-guard; exec-abstract; tsize; sigop-store-at; sigop-answer)
open ExecFinal {FS} using (exec-load-with-value)

------------------------------------------------------------------------
-- ★ THE KINDS: the emission's and the VCode machine's agree; what each
-- says of the sigop's `Output`
------------------------------------------------------------------------

module Kinds (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) where
  module V = Step {FS} {ℕ} Data.Nat._≟_ ldConst
  module E = Once.LinCore.VEmit.Emit fmt ldConst k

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
-- ★★ BETWEEN THE INSTRUCTIONS: `Mid`
------------------------------------------------------------------------

module OpStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; withI; withO; faultM; outOf; bufOut)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k B col using (FitsC; rd-regs; rel-regs; module At; Post)
  open StoreStep ldConst k B owner fb col using (rel-flat)
  open BufStep ldConst k B owner fb col using (BufW; module BufW; VBuf; module VBuf; buf-rel; buf-agree)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (get; fromSlot; fromBuf; toBuf; argC; ansC; outC; put; insC)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (Kind; k-reg; k-mem; k-none)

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
    ; others = λ c → trans (rdC-eq fs′ c refl (cong (λ f → f c) eo) (cong (λ f → f c) eg) (rd-regs (floc fs) rgF (AtStack (cur (falloc fs)) (suc (B + c))))) (Mid.others M c)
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

  -- ★ `get Input1 n`, the VCode machine's `withI w`
  get-in : ∀ {m fs₀ fs a} n w → Mid m fs₀ fs a → FitsC (col n) fs → rdC fs (col n) ≡ just w
         → Mid (withI w m) fs₀ (runS (get Input1 n ∷ []) fs) a × RegEq (withI w m) (runS (get Input1 n ∷ []) fs) Input1
  get-in {m} {fs₀} {fs} {a} n w M Fn rn = go (col n <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cn = col n
      jn = suc (B + cn)
      h = Mid.runs M
      iR : AbstractInstr
      iR = instr-load (s-reg (Gp cn)) Input1
      iS : AbstractInstr
      iS = instr-load (s-word (p-slot jn)) Input1
      Goal : FlatState → Set
      Goal z = Mid (withI w m) fs₀ z a × RegEq (withI w m) z Input1
      fin : ∀ w′ → w′ ≡ w → Goal (record fs { floc = record s₀ { regs = writeReg rg Input1 w′ } ; fpc = suc (fpc fs) })
      fin w′ e = mid-regs M (writeReg (LocState.regs (Mem.loc m)) Input1 w) (writeReg rg Input1 w′) (suc (fpc fs)) refl refl , sym e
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
  lea {m} {fs₀} {fs} {a} j M bj =
    subst (λ z → Goal z (runS (lea-slot j ∷ []) fs)) (sym v-eq)
      (subst (λ b′ → Goal mV (if b′ then fs else flat-step-straight (lea-slot j) fs)) (sym (Mid.runs M))
        (subst (λ G → Goal mV (straight-at G (lea-slot j) fs)) (sym bj)
          (mid-regs M (writeReg (LocState.regs lm) Output (SV-Ptr (AtStack (cur alm) j))) (writeReg rg Output (SV-Ptr (AtStack (cur al) j))) (suc (fpc fs)) refl refl
          , cong (λ q → SV-Ptr (AtStack (cur q) j)) (MemRel.al-eq (Mid.rel M)))))
    where
      lm = Mem.loc m
      alm = Mem.alloc m
      rg = LocState.regs (floc fs)
      al = falloc fs
      mV : Mem
      mV = mem (record lm { regs = writeReg (LocState.regs lm) Output (SV-Ptr (AtStack (cur alm) j)) }) alm
      Goal : Mem → FlatState → Set
      Goal z y = Mid z fs₀ y a × RegEq z y Output
      v-eq : run (lea-slot j) m ≡ mV
      v-eq = cong (λ G → if G then mem (proj₁ (exec-abstract (lea-slot j) lm alm)) (proj₂ (exec-abstract (lea-slot j) lm alm)) else faultM m)
                  (trans (cong (λ q → j <ᵇ AllocState.frame-slots q) (MemRel.al-eq (Mid.rel M))) bj)

  -- ★ `mov-to-input` on both machines: `Output`'s word, alike, in `Input1`
  mov-in : ∀ {m fs₀ fs a} → Mid m fs₀ fs a → RegEq m fs Output
         → Mid (run mov-to-input m) fs₀ (runS (mov-to-input ∷ []) fs) a × RegEq (run mov-to-input m) (runS (mov-to-input ∷ []) fs) Input1
  mov-in {m} {fs₀} {fs} {a} M eo =
    subst (λ b′ → Goal (if b′ then fs else flat-step-straight mov-to-input fs)) (sym (Mid.runs M))
      (mid-regs M (writeReg (LocState.regs (Mem.loc m)) Input1 (readReg (LocState.regs (Mem.loc m)) Output))
                  (writeReg (LocState.regs (floc fs)) Input1 (readReg (LocState.regs (floc fs)) Output)) (suc (fpc fs)) refl refl
      , eo)
    where
      Goal : FlatState → Set
      Goal y = Mid (run mov-to-input m) fs₀ y a × RegEq (run mov-to-input m) y Input1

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

  ptr-inj : ∀ {x y : ValueLocation FS} → SV-Ptr x ≡ SV-Ptr y → x ≡ y
  ptr-inj refl = refl

  -- ★ a structured (or no) argument: the buffer's address in `Input1`, its first `n` words alike
  arg-mem : ∀ {m fs₀ fs a} → Mid m fs₀ fs a → (0 <ᵇ AllocState.frame-slots (falloc fs)) ≡ true → ∀ n → n Data.Nat.≤ a
          → Mid (run mov-to-input (run (lea-slot 0) m)) fs₀ (runS (lea-slot 0 ∷ mov-to-input ∷ []) fs) a
            × RegEq (run mov-to-input (run (lea-slot 0) m)) (runS (lea-slot 0 ∷ mov-to-input ∷ []) fs) Input1
            × (∀ loc → readReg (LocState.regs (Mem.loc (run mov-to-input (run (lea-slot 0) m)))) Input1 ≡ SV-Ptr loc
                     → Win (Mem.loc (run mov-to-input (run (lea-slot 0) m))) (floc (runS (lea-slot 0 ∷ mov-to-input ∷ []) fs)) loc n)
  arg-mem {m} {fs₀} {fs} {a} M b0 n le =
    subst (λ z → Mid mV fs₀ z a × RegEq mV z Input1 × (∀ loc → readReg (LocState.regs (Mem.loc mV)) Input1 ≡ SV-Ptr loc → Win (Mem.loc mV) (floc z) loc n))
          (sym (runS-++ (lea-slot 0 ∷ []) (mov-to-input ∷ []) fs))
          (M2 , e2 , wn)
    where
      L = lea 0 M b0
      M1 = proj₁ L
      R = mov-in M1 (proj₂ L)
      M2 = proj₁ R
      e2 = proj₂ R
      mV = run mov-to-input (run (lea-slot 0) m)
      at : readReg (LocState.regs (Mem.loc mV)) Input1 ≡ SV-Ptr (AtStack (cur (falloc fs₀)) 0)
      at = trans (lea-out 0 M b0) (cong (λ q → SV-Ptr (AtStack (cur q) 0)) (trans (MemRel.al-eq (Mid.rel M)) (Mid.alloc M)))
      wn : ∀ loc → readReg (LocState.regs (Mem.loc mV)) Input1 ≡ SV-Ptr loc
         → Win (Mem.loc mV) (floc (runS (mov-to-input ∷ []) (runS (lea-slot 0 ∷ []) fs))) loc n
      wn loc e = subst (λ l → Win (Mem.loc mV) (floc (runS (mov-to-input ∷ []) (runS (lea-slot 0 ∷ []) fs))) l n)
                       (ptr-inj (trans (sym at) e)) (win-buf M2 n le)

  -- ★ a scalar argument: the name's word in `Input1`; a pointer there a heap one (NS), public
  arg-reg : ∀ {m fs₀ fs a} n w → Mid m fs₀ fs a → FitsC (col n) fs → rdC fs₀ (col n) ≡ just w → NS w → ∀ t
          → Mid (withI w m) fs₀ (runS (get Input1 n ∷ []) fs) a
            × RegEq (withI w m) (runS (get Input1 n ∷ []) fs) Input1
            × (∀ loc → readReg (LocState.regs (Mem.loc (withI w m))) Input1 ≡ SV-Ptr loc
                     → Win (Mem.loc (withI w m)) (floc (runS (get Input1 n ∷ []) fs)) loc t)
  arg-reg n w M Fn rn ns t =
    let G = get-in n w M Fn (trans (Mid.others M (col n)) rn) in
    proj₁ G , proj₂ G , λ loc e → win-heap (proj₁ G) w ns loc e t

  ----------------------------------------------------------------------
  -- ★★ THE SIGOP on both machines (`ReadLocal.SigStep`)
  ----------------------------------------------------------------------

  -- after it: related, the names as at `fs₀`, the allocator kept
  record PostS (mT : Mem) (fs₀ fsT : FlatState) : Set where
    field
      rel    : MemRel B mT fsT
      others : ∀ c → rdC fsT c ≡ rdC fs₀ c
      alloc  : falloc fsT ≡ falloc fs₀

  -- where a structured answer goes: a buffer slot `q` of the frame, its words below the names'
  AnsAt : ∀ {Bt : ST.Ty 0} → FlatState → FlatState → Set
  AnsAt {Bt} fs₀ fs = in-memory? Bt ≡ true
                    → Σ ℕ λ q → readReg (LocState.regs (floc fs)) Output ≡ SV-Ptr (AtStack (cur (falloc fs₀)) q) × tsize Bt + q Data.Nat.≤ suc B

  module Sigop {At Bt : ST.Ty 0} (si : SigOpInfo At Bt) {m : Mem} {fs₀ fs : FlatState} {a : ℕ} (M : Mid m fs₀ fs a)
               (i1 : RegEq m fs Input1) (o1 : in-memory? Bt ≡ true → RegEq m fs Output)
               (wn : ∀ loc → readReg (LocState.regs (Mem.loc m)) Input1 ≡ SV-Ptr loc → Win (Mem.loc m) (floc fs) loc (tsize At))
               (place : AnsAt {Bt} fs₀ fs) where
    R = Mid.rel M
    s₁ = Mem.loc m
    s₂ = floc fs
    al = falloc fs
    module SS = SigStep si s₁ s₂ al i1 o1 (MemRel.log-eq R) (MemRel.flt-eq R) wn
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
      ; others = λ c → trans (nm c) (Mid.others M c)
      ; alloc  = Mid.alloc M }
      where
        nm : ∀ c → rdC fsT c ≡ rdC fs c
        nm c = cong (λ x → if c <ᵇ k then (if reg-ok (LocState.regs s₂) (Gp c) then just (readReg (LocState.regs s₂) (Gp c)) else nothing) else x)
                    (keep (AtStack (cur al) (suc (B + c)))
                          (λ q le → Data.Nat.Properties.≤-trans le (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n B c))))

    -- ★ a register answer (or none), alike
    out : (fits-in-reg? Bt ≡ nothing → in-memory? Bt ≡ true) → RegEq mT fsT Output
    out ok = SS.out ok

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
      jn = suc (B + cn)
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
                          ; buf = λ j′ lt → trans (stack-other sB (cur al) jn x (cur al) j′ (λ e → buf-apart B j′ cn lt (sym e)))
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

  -- holding, below the names, is kept by what keeps the buffer
  holds-below : ∀ {s₁ s₂ f} j ws → j + length ws Data.Nat.≤ suc B
              → (∀ j′ → j′ < suc B → readLoc s₂ (AtStack f j′) ≡ readLoc s₁ (AtStack f j′)) → Holds s₁ f j ws → Holds s₂ f j ws
  holds-below j []       le e H        = tt
  holds-below j (w ∷ ws) le e (h₁ , H) =
    trans (e j (Data.Nat.Properties.≤-trans (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length ws))) (subst (Data.Nat._≤ suc B) (Data.Nat.Properties.+-suc j (length ws)) le))) h₁
    , holds-below (suc j) ws (subst (Data.Nat._≤ suc B) (Data.Nat.Properties.+-suc j (length ws)) le) e H

  -- ★ the VCode machine: `bufOut j` reads the words its buffer holds, only its registers changed
  bufOut-core : ∀ j xs m → Holds (Mem.loc m) (cur (Mem.alloc m)) j xs
              → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true) → j + length xs Data.Nat.≤ suc B
              → (proj₁ (bufOut j (length xs) m) ≡ xs)
                × Σ (Registers FS) λ rg → proj₂ (bufOut j (length xs) m) ≡ mem (record (Mem.loc m) { regs = rg }) (Mem.alloc m)
  bufOut-core j []       m H bf le = refl , LocState.regs (Mem.loc m) , refl
  bufOut-core j (x ∷ xs) m (h , H) bf le =
    subst (λ m₁ → (outOf m₁ ∷ proj₁ (bufOut (suc j) (length xs) m₁) ≡ x ∷ xs)
                  × Σ (Registers FS) λ rg → proj₂ (bufOut (suc j) (length xs) m₁) ≡ mem (record (Mem.loc m) { regs = rg }) (Mem.alloc m))
          (sym m₁-eq)
          (cong (x ∷_) (proj₁ IH) , proj₁ (proj₂ IH) , proj₂ (proj₂ IH))
    where
      lm = Mem.loc m
      alm = Mem.alloc m
      le′ : suc j + length xs Data.Nat.≤ suc B
      le′ = subst (Data.Nat._≤ suc B) (Data.Nat.Properties.+-suc j (length xs)) le
      bj : (j <ᵇ AllocState.frame-slots alm) ≡ true
      bj = bf j (Data.Nat.Properties.≤-trans (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length xs))) le′)
      m₁ : Mem
      m₁ = mem (record lm { regs = writeReg (LocState.regs lm) Output x }) alm
      m₁-eq : run (load-from-slot j) m ≡ m₁
      m₁-eq = trans (cong (λ G → if G then mem (proj₁ (exec-abstract (load-from-slot j) lm alm)) alm else faultM m) bj)
                    (cong (λ mv → mem (exec-load-with-value Output mv lm) alm) h)
      IH = bufOut-core (suc j) xs m₁ (holds-below (suc j) xs le′ (λ j′ _ → rd-regs lm (writeReg (LocState.regs lm) Output x) (AtStack (cur alm) j′)) H) bf le′

  -- ★ the flat machine: `fromBuf j rs` puts each word the buffer holds at its name's colour, in turn
  fromBuf-core : ∀ rs xs j m fs → length rs ≡ length xs → MemRel B m fs → LocState.halted (floc fs) ≡ false
               → (∀ n → FitsC (col n) fs) → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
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
      bj = bf j (Data.Nat.Properties.≤-trans (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length xs))) le′)
      W = fromSlot-core j r x m fs R h (F r) bj hx
      fs₁ = runS (fromSlot j r) fs
      ea : falloc fs₁ ≡ falloc fs
      ea = FromW.alloc W
      F₁ : ∀ n → FitsC (col n) fs₁
      F₁ n = subst (λ q → FitsC (col n) (record fs₁ { falloc = q })) (sym ea) (F n)
      IH = fromBuf-core rs xs (suc j) m fs₁ (Data.Nat.Properties.suc-injective ln) (Post.rel (FromW.post W)) (Post.runs (FromW.post W)) F₁
             (λ j′ lt → subst (λ q → (j′ <ᵇ AllocState.frame-slots q) ≡ true) (sym ea) (bf j′ lt)) le′
             (subst (λ q → Holds (floc fs₁) (cur q) (suc j) xs) (sym ea) (holds-below (suc j) xs le′ (FromW.buf W) H))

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
        go : ∀ b → All Q (if b then instr-store (Gp (col n)) (p-slot j) ∷ [] else load-from-slot (suc (B + col n)) ∷ store-at-slot j ∷ [])
        go true  = q-st _ _ ∷ []
        go false = q-ld _ _ ∷ q-st _ _ ∷ []

    fromBuf-all : ∀ j ns → All Q (fromBuf j ns)
    fromBuf-all j []       = []
    fromBuf-all j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (fromBuf-all (suc j) ns)
      where
        go : ∀ b → All Q (if b then instr-load (s-word (p-slot j)) (Gp (col n)) ∷ []
                          else instr-load (s-word (p-slot j)) Output ∷ store-at-slot (suc (B + col n)) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-ld _ _ ∷ q-st _ _ ∷ []

    get-one : ∀ r n → Q (get r n)
    get-one r n = go (col n <ᵇ k)
      where
        go : ∀ b → Q (if b then instr-load (s-reg (Gp (col n))) r else instr-load (s-word (p-slot (suc (B + col n)))) r)
        go true  = q-ld _ _
        go false = q-ld _ _

    put-all′ : ∀ n → All Q (put n)
    put-all′ n = go (col n <ᵇ k)
      where
        go : ∀ b → All Q (if b then instr-load (s-reg Output) (Gp (col n)) ∷ [] else store-at-slot (suc (B + col n)) ∷ [])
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
