-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Free (was `EmitFree`, T4b) — plan 0.159 R4 (g) (D555): ★ `vfree p j`, A
-- BLOCK FREED THROUGH A NAME'S POINTER.
--
-- The emission loads `p`'s word into `Input1` (its register, or its slot),
-- then `instr-free-heap j`. Both machines gate the free on the same word
-- and equal allocators (`block-base?`: a live block's base of size `j`) and
-- clear the same cells: so both free alike, no colour moving (`Kept`), or
-- both stop alike. No `NS` hypothesis: the gate faults on anything else.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Bool using (true; false; if_then_else_; _∧_)
import Data.Bool
open import Data.List.Base using (List; []; _∷_)
import Data.List.Base
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
import Data.Nat
import Data.Bool.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Memory.HeapAddress using (module HeapRef; module HeapLocation; offsetHL)
open import Data.Unit.Base using (tt)

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.Free (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step; vfree; vfreec)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.Store fmt {FS} using (module StoreStep)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at; straight-go; block-base?)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; clearBlock-aux)
open AbstractExec {FS} using (reg-guard; reg-rd; freeBlock; freeMem; freeMark; freeAtMem; heapRefOf; freeMem-just; chainFree; chainStep; baseOk; linkOf; sameBlock; chain-heap; reg-in; chain-keeps; chain-alloc; chain-one)
open ExecFinal {FS} using (exec-load-with-value)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (module Stopped; HeapNS; module Words)

open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

-- a free clears cell by cell: agreeing cells stay agreeing
free-at : ∀ o (m₁ m₂ : HeapMem FS) hl → m₁ hl ≡ m₂ hl → freeAtMem o m₁ hl ≡ freeAtMem o m₂ hl
free-at (just r) m₁ m₂ hl e = cong (clearBlock-aux (HeapRef.ref-id (HeapLocation.heap-ref hl) Data.Nat.≟ r)) e
free-at nothing  m₁ m₂ hl e = e

free-agree : ∀ v (s₁ s₂ : LocState FS) → (∀ l → Pub l → readLoc s₁ l ≡ readLoc s₂ l)
           → ∀ l → Pub l → readLoc (record s₁ { heapMem = freeMem v (LocState.heapMem s₁) }) l ≡ readLoc (record s₂ { heapMem = freeMem v (LocState.heapMem s₂) }) l
free-agree v s₁ s₂ a (AtStack f j) ()
free-agree v s₁ s₂ a (AtDynamic hl) p = free-at (heapRefOf v) (LocState.heapMem s₁) (LocState.heapMem s₂) hl (a (AtDynamic hl) p)

----------------------------------------------------------------------
-- ★ D650: the chain free from two states agreeing on the heap, the flags and the log: the same walk
-- (its gates read the allocator, its links the heap), so they agree after it, the allocator alike
----------------------------------------------------------------------

record Ag (s₁ s₂ : LocState FS) : Set where
  field
    ag-pub : ∀ l → Pub l → readLoc s₁ l ≡ readLoc s₂ l
    ag-hlt : LocState.halted s₁ ≡ LocState.halted s₂
    ag-flt : LocState.faulted s₁ ≡ LocState.faulted s₂
    ag-lft : LocState.left s₁ ≡ LocState.left s₂
    ag-log : LocState.ev-log s₁ ≡ LocState.ev-log s₂

AgR : LocState FS × AllocState {FS} → LocState FS × AllocState {FS} → Set
AgR r₁ r₂ = Ag (proj₁ r₁) (proj₁ r₂) × proj₂ r₁ ≡ proj₂ r₂

private
  -- a live block's base is a heap pointer: its link a public word
  link-agree : ∀ n v al (s₁ s₂ : LocState FS) → (∀ l → Pub l → readLoc s₁ l ≡ readLoc s₂ l) → baseOk n v al ≡ true
             → linkOf v s₁ ≡ linkOf v s₂
  link-agree n (SV-Ptr (AtDynamic hl)) al s₁ s₂ a _ = a (AtDynamic (offsetHL hl free-link)) tt
  link-agree n (SV-Ptr (AtStack f j))  al s₁ s₂ a ()
  link-agree n (SV-Tag _)              al s₁ s₂ a ()
  link-agree n (SV-Lit _ _)            al s₁ s₂ a ()
  link-agree n (SV-Code _)             al s₁ s₂ a ()

  fault-ag : ∀ (s₁ s₂ : LocState FS) → Ag s₁ s₂ → Ag (record s₁ { halted = true ; faulted = true }) (record s₂ { halted = true ; faulted = true })
  fault-ag s₁ s₂ a = record { ag-pub = pub ; ag-hlt = refl ; ag-flt = refl
                             ; ag-lft = Ag.ag-lft {s₁} {s₂} a ; ag-log = Ag.ag-log {s₁} {s₂} a }
    where
      pub : ∀ l → Pub l → readLoc (record s₁ { halted = true ; faulted = true }) l ≡ readLoc (record s₂ { halted = true ; faulted = true }) l
      pub (AtDynamic hl) pl = Ag.ag-pub {s₁} {s₂} a (AtDynamic hl) pl
      pub (AtStack f j)  ()

  free-ag : ∀ v (s₁ s₂ : LocState FS) al → Ag s₁ s₂ → AgR (freeBlock v s₁ al) (freeBlock v s₂ al)
  free-ag v s₁ s₂ al a =
    record { ag-pub = free-agree v s₁ s₂ (Ag.ag-pub {s₁} {s₂} a) ; ag-hlt = Ag.ag-hlt {s₁} {s₂} a ; ag-flt = Ag.ag-flt {s₁} {s₂} a
           ; ag-lft = Ag.ag-lft {s₁} {s₂} a ; ag-log = Ag.ag-log {s₁} {s₂} a }
    , refl

chain-ag : ∀ n f v l (s₁ s₂ : LocState FS) al → Ag s₁ s₂ → AgR (chainFree n f v l s₁ al) (chainFree n f v l s₂ al)
step-ag  : ∀ n f v l g b mn (s₁ s₂ : LocState FS) al → Ag s₁ s₂ → AgR (chainStep n f v l g b mn s₁ al) (chainStep n f v l g b mn s₂ al)
chain-ag n zero    v l s₁ s₂ al a = fault-ag s₁ s₂ a , refl
chain-ag n (suc f) v l s₁ s₂ al a = go (baseOk n v al) refl
  where
    b = sameBlock (heapRefOf v) (heapRefOf l)
    go : ∀ g → baseOk n v al ≡ g → AgR (chainStep n f v l g b (linkOf v s₁) s₁ al) (chainStep n f v l g b (linkOf v s₂) s₂ al)
    go false _ = fault-ag s₁ s₂ a , refl
    go true  e = subst (λ mn → AgR (chainStep n f v l true b (linkOf v s₁) s₁ al) (chainStep n f v l true b mn s₂ al))
                       (link-agree n v al s₁ s₂ (Ag.ag-pub {s₁} {s₂} a) e)
                       (step-ag n f v l true b (linkOf v s₁) s₁ s₂ al a)
step-ag n f v l false b     mn        s₁ s₂ al a = fault-ag s₁ s₂ a , refl
step-ag n f v l true  true  mn        s₁ s₂ al a = free-ag v s₁ s₂ al a
step-ag n f v l true  false (just nx) s₁ s₂ al a =
  chain-ag n f nx l (proj₁ (freeBlock v s₁ al)) (proj₁ (freeBlock v s₂ al)) (proj₂ (freeBlock v s₁ al)) (proj₁ (free-ag v s₁ s₂ al a))
step-ag n f v l true  false nothing   s₁ s₂ al a = fault-ag s₁ s₂ a , refl

module FreeStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; run; withI; withO; faultM)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs)
  open StoreStep ldConst k ro B owner fb col us using (Kept; Res; from-fs; rel-flat)
  open Stopped ldConst using (Stop)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC; get)

  -- ★ the VCode machine's free of `x`'s block
  vfrM : StoredValue FS → ℕ → Mem → Mem
  vfrM x j m = run (instr-free-heap j) (withI x m)

  open Words ldConst using (run-hns)

  -- ★ D557: a free only clears cells
  vfree-hns : ∀ x j m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (vfrM x j m))
  vfree-hns x j m H = run-hns (instr-free-heap j) s′ alm H (λ H′ hl w e → H′ hl w (freeMem-just x (LocState.heapMem s′) hl e))
    where
      alm = Mem.alloc m
      s′  = record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Input1 x }

  ----------------------------------------------------------------------
  -- the names' machinery (the frees' steps below)
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; Env; use)
  open import Once.LinCore.VCode.Emit.Names fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)

  ----------------------------------------------------------------------
  -- ★★ D650: `vfreec f l j`, the chain from `f`'s block to `l`'s freed whole
  ----------------------------------------------------------------------

  -- ★ the VCode machine's chain free
  vfcM : StoredValue FS → StoredValue FS → ℕ → Mem → Mem
  vfcM x y j m = run (instr-free-chain j Output Input1) (withI y (withO x m))

  -- ★ the chain only clears cells
  vfreec-hns : ∀ x y j m → HeapNS (Mem.loc m) → HeapNS (Mem.loc (vfcM x y j m))
  vfreec-hns x y j m H =
    run-hns (instr-free-chain j Output Input1) s′ alm H
      (λ H′ hl w e → H′ hl w (chain-heap j (suc (AllocState.next-heap-ref alm)) (readReg (LocState.regs s′) Output) (readReg (LocState.regs s′) Input1) s′ alm hl {w} e))
    where
      alm = Mem.alloc m
      s₁  = record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output x }
      s′  = record s₁ { regs = writeReg (LocState.regs s₁) Input1 y }

  -- a name's word loaded into `r`: the code after it runs as from the state with `r` holding it
  get-eq : ∀ r n x fs T → reg-in r ≡ true → LocState.halted (floc fs) ≡ false → FitsC (col n) fs → rdC fs (col n) ≡ just x
         → runS (get r n ∷ T) fs ≡ runS T (record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) r x } ; fpc = suc (fpc fs) })
  get-eq r n x fs T ri h Fn rn = go (col n <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cn = col n
      jn = slot k B cn
      fsX = record fs { floc = record s₀ { regs = writeReg rg r x } ; fpc = suc (fpc fs) }
      rd : ∀ b → (cn <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cn then just (Registers.gp rg cn) else nothing)
                                    else readLoc s₀ (AtStack (cur al) jn)) ≡ just x
      rd b ep = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cn then just (Registers.gp rg cn) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jn)) ≡ just x) ep rn
      go : ∀ b → (cn <ᵇ k) ≡ b
         → runS ((if b then instr-load (s-reg (Gp cn)) r else instr-load (s-word (p-slot jn)) r) ∷ T) fs ≡ runS T fsX
      go true ep =
        let ov = okval (Registers.gp-ok rg cn) (Registers.gp rg cn) x (rd true ep) in
        subst (λ b′ → (if b′ then fs else runS T (flat-step-straight (instr-load (s-reg (Gp cn)) r) fs)) ≡ runS T fsX) (sym h)
          (subst (λ Y → runS T (record fs { floc = reg-guard Y s₀ (record s₀ { regs = writeReg rg r (Registers.gp rg cn) }) ; fpc = suc (fpc fs) })
                        ≡ runS T fsX)
                 (sym (∧-t (∧-t (proj₁ Fn ep) (proj₁ ov)) ri))
                 (cong (λ w → runS T (record fs { floc = record s₀ { regs = writeReg rg r w } ; fpc = suc (fpc fs) })) (proj₂ ov)))
      go false ep =
        subst (λ b′ → (if b′ then fs else runS T (flat-step-straight (instr-load (s-word (p-slot jn)) r) fs)) ≡ runS T fsX) (sym h)
          (subst (λ G → runS T (straight-at G (instr-load (s-word (p-slot jn)) r) fs) ≡ runS T fsX) (sym (proj₂ Fn ep))
            (subst (λ Y → runS T (record fs { floc = reg-guard Y s₀ (exec-load-with-value r (readLoc s₀ (AtStack (cur al) jn)) s₀) ; fpc = suc (fpc fs) })
                          ≡ runS T fsX) (sym ri)
              (subst (λ mv → runS T (record fs { floc = exec-load-with-value r mv s₀ ; fpc = suc (fpc fs) }) ≡ runS T fsX)
                     (sym (rd false ep)) refl)))

  -- a colour read through the registers, the stack and the current frame alone
  private
    rdC-by : ∀ (fs₁ fs₂ : FlatState) → LocState.regs (floc fs₁) ≡ LocState.regs (floc fs₂)
           → LocState.stackMem (floc fs₁) ≡ LocState.stackMem (floc fs₂) → cur (falloc fs₁) ≡ cur (falloc fs₂)
           → ∀ c → rdC fs₁ c ≡ rdC fs₂ c
    rdC-by fs₁ fs₂ er es ef c =
      trans (cong (λ rg′ → if c <ᵇ k then (if reg-ok rg′ (Gp c) then just (readReg rg′ (Gp c)) else nothing)
                           else LocState.stackMem (floc fs₁) (cur (falloc fs₁)) (slot k B c)) er)
            (cong₂ (λ sm f′ → if c <ᵇ k then (if reg-ok (LocState.regs (floc fs₂)) (Gp c) then just (readReg (LocState.regs (floc fs₂)) (Gp c)) else nothing)
                              else sm f′ (slot k B c)) es ef)

  -- ★★ from a state whose registers `rf`, `rl` hold the chain's ends: the chain free (D813: the ends where
  -- the names live, a colour's register or the one loaded)
  fc-core : ∀ j rf rl m fsB → MemRel B m fsB → LocState.halted (floc fsB) ≡ false
          → regRd (floc fsB) rf ≡ true → regRd (floc fsB) rl ≡ true
          → Res (vfcM (readReg (LocState.regs (floc fsB)) rf) (readReg (LocState.regs (floc fsB)) rl) j m) fsB
                (runS (instr-free-chain j rf rl ∷ []) fsB)
  fc-core j rf rl m fsB R h oo io =
    subst (λ b′ → Res V fsB (if b′ then fsB else flat-step-straight i fsB)) (sym h) (go (block-base? j x alm ∧ block-base? j y alm) refl)
    where
      sB  = floc fsB
      al  = falloc fsB
      x   = readReg (LocState.regs sB) rf
      y   = readReg (LocState.regs sB) rl
      i   = instr-free-chain j rf rl
      lm  = Mem.loc m
      alm = Mem.alloc m
      s₁  = record lm { regs = writeReg (LocState.regs lm) Output x }
      s′  = record s₁ { regs = writeReg (LocState.regs s₁) Input1 y }
      V   = vfcM x y j m
      C₁  = chainFree j (suc (AllocState.next-heap-ref alm)) x y s′ alm
      C₂  = chainFree j (suc (AllocState.next-heap-ref al)) x y sB al
      V₁ : Mem
      V₁ = mem (proj₁ C₁) (proj₂ C₁)
      ag₀ : Ag s′ sB
      ag₀ = record { ag-pub = λ l pl → trans (rd-regs lm _ l) (MemRel.pub R l pl) ; ag-hlt = MemRel.hlt-eq R ; ag-flt = MemRel.flt-eq R
                   ; ag-lft = MemRel.lft-eq R ; ag-log = MemRel.log-eq R }
      agC : AgR C₁ C₂
      agC = subst (λ a → AgR C₁ (chainFree j (suc (AllocState.next-heap-ref a)) x y sB a)) (MemRel.al-eq R)
                  (chain-ag j (suc (AllocState.next-heap-ref alm)) x y s′ sB alm ag₀)
      fs′ = straight-go i fsB
      ag  = proj₁ agC
      -- the walk keeps the registers, the stack and the frames
      kc : ∀ c → rdC fs′ c ≡ rdC fsB c
      kc = rdC-by fs′ fsB (chain-keeps LocState.regs (λ _ _ → refl) (λ _ → refl) j (suc (AllocState.next-heap-ref al)) x y sB al)
                          (chain-keeps LocState.stackMem (λ _ _ → refl) (λ _ → refl) j (suc (AllocState.next-heap-ref al)) x y sB al)
                          (cong cur (proj₂ (chain-alloc j (suc (AllocState.next-heap-ref al)) x y sB al)))
      R′ : MemRel B V₁ fs′
      R′ = record { al-eq = proj₂ agC ; hlt-eq = Ag.ag-hlt ag ; flt-eq = Ag.ag-flt ag ; lft-eq = Ag.ag-lft ag ; log-eq = Ag.ag-log ag
                  ; pub = Ag.ag-pub ag }
      done : ∀ b → LocState.halted (proj₁ C₂) ≡ b → Res V₁ fsB fs′
      done false e = inj₁ (R′ , kc , e)
      done true  e = inj₂ (record { v-halted = trans (Ag.ag-hlt ag) e ; f-halted = e
                                  ; end-eq = cong₂ _,_ (Ag.ag-lft ag) (Ag.ag-flt ag) ; log-eq = Ag.ag-log ag })
      fin : ∀ b → Res (if b then V₁ else faultM (mem s′ alm)) fsB (straight-at b i fsB)
      fin true  = done (LocState.halted (proj₁ C₂)) refl
      fin false = inj₂ (record
        { v-halted = refl ; f-halted = refl
        ; end-eq = cong (λ b → b , true) (MemRel.lft-eq R) ; log-eq = MemRel.log-eq R })
      -- D769: the gate also checks both registers' bits (set by the VCode writes, `oo`/`io` on the flat side)
      rgB = LocState.regs sB
      gB  = block-base? j x al ∧ (block-base? j y al ∧ (regRd sB rf ∧ regRd sB rl))
      go : ∀ b → (block-base? j x alm ∧ block-base? j y alm) ≡ b → Res V fsB (straight-at gB i fsB)
      go b eb =
        subst (λ b′ → Res (if b′ then V₁ else faultM (mem s′ alm)) fsB (straight-at gB i fsB)) (sym eb′)
          (subst (λ b′ → Res (if b then V₁ else faultM (mem s′ alm)) fsB (straight-at b′ i fsB))
                 (sym (trans flat-eq eb′))
                 (fin b))
        where
          eb′ : (block-base? j x alm ∧ (block-base? j y alm ∧ true)) ≡ b
          eb′ = trans (cong (block-base? j x alm ∧_) (Data.Bool.Properties.∧-identityʳ _)) eb
          flat-eq : gB ≡ (block-base? j x alm ∧ (block-base? j y alm ∧ true))
          flat-eq = trans (cong (λ a → block-base? j x a ∧ (block-base? j y a ∧ (regRd sB rf ∧ regRd sB rl))) (sym (MemRel.al-eq R)))
                          (cong₂ (λ u v → block-base? j x alm ∧ (block-base? j y alm ∧ (u ∧ v))) oo io)

  -- a name in a colour's register: that register holds its word
  in-reg : ∀ n x fs → (col n <ᵇ k) ≡ true → rdC fs (col n) ≡ just x
         → (reg-ok (LocState.regs (floc fs)) (Gp (col n)) ≡ true) × (readReg (LocState.regs (floc fs)) (Gp (col n)) ≡ x)
  in-reg n x fs ep rn =
    okval (Registers.gp-ok rg (col n)) (Registers.gp rg (col n)) x
          (subst (λ b → (if b then (if Registers.gp-ok rg (col n) then just (Registers.gp rg (col n)) else nothing)
                          else readLoc (floc fs) (AtStack (cur (falloc fs)) (slot k B (col n)))) ≡ just x) ep rn)
    where rg = LocState.regs (floc fs)

  -- ★★ `vfreec f l j`'s code (D813): a name in a register is the chain's end there, one on the stack loaded into
  -- `Output` (`f`) or `Input1` (`l`) first; four cases, each the chain free from the state the loads leave
  vfreec-core : (∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
              → ∀ f l j x y m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col f) fs → FitsC (col l) fs
              → rdC fs (col f) ≡ just x → rdC fs (col l) ≡ just y → Res (vfcM x y j m) fs (runS (insC (vfreec f l j)) fs)
  vfreec-core gpfit f l j x y m fs R h Ff Fl rf rl = go (col f <ᵇ k) (col l <ᵇ k) refl refl
    where
      s₀  = floc fs
      rg  = LocState.regs s₀
      V   = vfcM x y j m
      Code : Data.Bool.Bool → Data.Bool.Bool → List AbstractInstr
      Code bf bl = Data.List.Base._++_ (if bf then [] else get Output f ∷ [])
                     (Data.List.Base._++_ (if bl then [] else get Input1 l ∷ [])
                       (instr-free-chain j (if bf then Gp (col f) else Output) (if bl then Gp (col l) else Input1) ∷ []))
      -- the chain from a state `fsB` whose colours read as `fs`'s, its ends `rF`, `rL` holding `x`, `y`
      fin : ∀ fsB rF rL → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → (∀ c → rdC fsB c ≡ rdC fs c)
          → regRd (floc fsB) rF ≡ true → regRd (floc fsB) rL ≡ true
          → readReg (LocState.regs (floc fsB)) rF ≡ x → readReg (LocState.regs (floc fsB)) rL ≡ y
          → Res V fs (runS (instr-free-chain j rF rL ∷ []) fsB)
      fin fsB rF rL RB hB kc oF oL ex ey =
        from-fs {fsB = fsB} {fs = fs} kc
          (subst (λ a → Res (vfcM a y j m) fsB (runS (instr-free-chain j rF rL ∷ []) fsB)) ex
            (subst (λ b → Res (vfcM (readReg (LocState.regs (floc fsB)) rF) b j m) fsB (runS (instr-free-chain j rF rL ∷ []) fsB)) ey
              (fc-core j rF rL m fsB RB hB oF oL)))
      fsO = record fs { floc = record s₀ { regs = writeReg rg Output x } ; fpc = suc (fpc fs) }
      -- (D641: a colour's register is the machine's, `gpfit`)
      rd-gp : ∀ n z fs′ → (col n <ᵇ k) ≡ true → rdC fs′ (col n) ≡ just z → regRd (floc fs′) (Gp (col n)) ≡ true
      rd-gp n z fs′ ep rn = cong₂ _∧_ (gpfit n ep) (proj₁ (in-reg n z fs′ ep rn))
      body : ∀ bf bl → (col f <ᵇ k) ≡ bf → (col l <ᵇ k) ≡ bl → Res V fs (runS (Code bf bl) fs)
      body true true ef el =
        fin fs (Gp (col f)) (Gp (col l)) R h (λ _ → refl)
            (rd-gp f x fs ef rf) (rd-gp l y fs el rl) (proj₂ (in-reg f x fs ef rf)) (proj₂ (in-reg l y fs el rl))
      body false true ef el =
        subst (Res V fs) (sym (get-eq Output f x fs (instr-free-chain j Output (Gp (col l)) ∷ []) refl h Ff rf))
          (fin fsO Output (Gp (col l)) (rel-flat R (writeReg rg Output x) (suc (fpc fs))) h (λ _ → refl)
               refl (rd-gp l y fs el rl) refl (proj₂ (in-reg l y fs el rl)))
      body true false ef el =
        subst (Res V fs) (sym (get-eq Input1 l y fs (instr-free-chain j (Gp (col f)) Input1 ∷ []) refl h Fl rl))
          (fin (record fs { floc = record s₀ { regs = writeReg rg Input1 y } ; fpc = suc (fpc fs) }) (Gp (col f)) Input1
               (rel-flat R (writeReg rg Input1 y) (suc (fpc fs))) h (λ _ → refl)
               (rd-gp f x fs ef rf) refl (proj₂ (in-reg f x fs ef rf)) refl)
      body false false ef el =
        subst (Res V fs) (sym (trans (get-eq Output f x fs (get Input1 l ∷ C) refl h Ff rf) (get-eq Input1 l y fsO C refl h Fl rl)))
          (fin (record fs { floc = record s₀ { regs = writeReg (writeReg rg Output x) Input1 y } ; fpc = suc (suc (fpc fs)) }) Output Input1
               (rel-flat R (writeReg (writeReg rg Output x) Input1 y) (suc (suc (fpc fs)))) h (λ _ → refl) refl refl refl refl)
        where C = instr-free-chain j Output Input1 ∷ []
      go : ∀ bf bl → (col f <ᵇ k) ≡ bf → (col l <ᵇ k) ≡ bl → Res V fs (runS (insC (vfreec f l j)) fs)
      go bf bl ef el = subst (λ c → Res V fs (runS c fs)) (sym (cong₂ Code ef el)) (body bf bl ef el)

  -- ★★ `vfreec f l j` with the names: all kept, or both stopped alike
  vfreec-step : (∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
              → ∀ f l j (e : Env) m fs {Lin out : List ℕ} {x y} → e f ≡ just x → e l ≡ just y
              → memN f Lin ≡ true → memN l Lin ≡ true
              → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col f) fs → FitsC (col l) fs
              → NamesAt e fs Lin → (∀ n → memN n out ≡ true → memN n Lin ≡ true)
              → let r = stepI (vfreec f l j) e m ; fs′ = runS (insC (vfreec f l j)) fs in
                (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′
  vfreec-step gpfit f l j e m fs {Lin} {out} {x} {y} ef el fL lL R h Ff Fl nm live =
    subst (λ o → let r = Data.Maybe.maybe′ (λ x′ → use e l m (λ y′ → e , vfcM x′ y′ j m) (e ,_)) (e , faultM m) o in
                 (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′)
          (sym ef)
      (subst (λ o → let r = Data.Maybe.maybe′ (λ y′ → e , vfcM x y′ j m) (e , faultM m) o in
                    (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′)
             (sym el)
             (fin (vfreec-core gpfit f l j x y m fs R h Ff Fl (nm f fL x ef) (nm l lL y el))))
    where
      fs′ = runS (insC (vfreec f l j)) fs
      m′ = vfcM x y j m
      fin : Res m′ fs fs′ → (MemRel B m′ fs′ × NamesAt e fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop m′ fs′
      fin (inj₁ (R′ , kc , h′)) = inj₁ (R′ , keep-step {e} {fs} {fs′} {Lin} {out} nm kc live , h′)
      fin (inj₂ S) = inj₂ S

  ----------------------------------------------------------------------
  -- ★★ plan 0.159: `vfree p j`, a block freed as a chain of one — its first and its last the same register (the
  -- hand's FREE2): the chain of one live block is that block's free (`chain-one`), so the VCode machine's free of
  -- the word is related as the chain's
  ----------------------------------------------------------------------

  -- ★★ from a state whose register `r` holds the word: the chain of one
  fr1-core : ∀ j r m fsB → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → regRd (floc fsB) r ≡ true
           → Res (vfrM (readReg (LocState.regs (floc fsB)) r) j m) fsB (runS (instr-free-chain j r r ∷ []) fsB)
  fr1-core j r m fsB R h rr =
    subst (λ b′ → Res (vfrM x j m) fsB (if b′ then fsB else flat-step-straight i fsB)) (sym h) (go (block-base? j x alm) refl)
    where
      sB  = floc fsB
      al  = falloc fsB
      x   = readReg (LocState.regs sB) r
      i   = instr-free-chain j r r
      lm  = Mem.loc m
      alm = Mem.alloc m
      s′  = record lm { regs = writeReg (LocState.regs lm) Input1 x }
      V₁ : Mem
      V₁ = mem (proj₁ (freeBlock x s′ alm)) (proj₂ (freeBlock x s′ alm))
      gB = block-base? j x al ∧ (block-base? j x al ∧ (regRd sB r ∧ regRd sB r))
      -- the free of the block, on the flat side
      okF : Res V₁ fsB (record fsB { floc = proj₁ (freeBlock x sB al) ; falloc = proj₂ (freeBlock x sB al) ; fpc = suc (fpc fsB) })
      okF = inj₁ (record
        { al-eq = cong (λ a → record a { freed = freeMark x (AllocState.freed a) }) (MemRel.al-eq R)
        ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R
        ; pub = free-agree x s′ sB (λ l pl → trans (rd-regs lm _ l) (MemRel.pub R l pl)) }
        , (λ c → refl) , h)
      fin : ∀ b → block-base? j x al ≡ b → Res (if b then V₁ else faultM (mem s′ alm)) fsB (straight-at gB i fsB)
      fin true e =
        subst (λ g → Res V₁ fsB (straight-at g i fsB)) (sym (cong₂ (λ u v → u ∧ (u ∧ (v ∧ v))) e rr))
          (subst (λ c → Res V₁ fsB (record fsB { floc = proj₁ c ; falloc = proj₂ c ; fpc = suc (fpc fsB) }))
                 (sym (chain-one j (AllocState.next-heap-ref al) x sB al e)) okF)
      fin false e =
        subst (λ g → Res (faultM (mem s′ alm)) fsB (straight-at g i fsB)) (sym (cong (λ u → u ∧ (u ∧ (regRd sB r ∧ regRd sB r))) e))
          (inj₂ (record
            { v-halted = refl ; f-halted = refl
            ; end-eq = cong (λ b → b , true) (MemRel.lft-eq R) ; log-eq = MemRel.log-eq R }))
      go : ∀ b → block-base? j x alm ≡ b → Res (vfrM x j m) fsB (straight-at gB i fsB)
      go b eb =
        subst (λ b′ → Res (if b′ then V₁ else faultM (mem s′ alm)) fsB (straight-at gB i fsB)) (sym eb′)
          (fin b (trans (cong (block-base? j x) (sym (MemRel.al-eq R))) eb))
        where
          eb′ : (block-base? j x alm ∧ true) ≡ b
          eb′ = trans (Data.Bool.Properties.∧-identityʳ _) eb

  -- ★★ `vfree p j`'s code: a name in a register is the chain's ends there, one on the stack loaded into `Input1` first
  vfree-core : (∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
             → ∀ p j x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col p) fs
             → rdC fs (col p) ≡ just x → Res (vfrM x j m) fs (runS (insC (vfree p j)) fs)
  vfree-core gpfit p j x m fs R h Fp rp = go (col p <ᵇ k) refl
    where
      s₀  = floc fs
      rg  = LocState.regs s₀
      V   = vfrM x j m
      Code : Data.Bool.Bool → List AbstractInstr
      Code b = Data.List.Base._++_ (if b then [] else get Input1 p ∷ [])
                 (instr-free-chain j (if b then Gp (col p) else Input1) (if b then Gp (col p) else Input1) ∷ [])
      fin : ∀ fsB rP → MemRel B m fsB → LocState.halted (floc fsB) ≡ false → (∀ c → rdC fsB c ≡ rdC fs c)
          → regRd (floc fsB) rP ≡ true → readReg (LocState.regs (floc fsB)) rP ≡ x
          → Res V fs (runS (instr-free-chain j rP rP ∷ []) fsB)
      fin fsB rP RB hB kc oP ex =
        from-fs {fsB = fsB} {fs = fs} kc
          (subst (λ a → Res (vfrM a j m) fsB (runS (instr-free-chain j rP rP ∷ []) fsB)) ex (fr1-core j rP m fsB RB hB oP))
      body : ∀ b → (col p <ᵇ k) ≡ b → Res V fs (runS (Code b) fs)
      body true ep =
        fin fs (Gp (col p)) R h (λ _ → refl) (cong₂ _∧_ (gpfit p ep) (proj₁ (in-reg p x fs ep rp))) (proj₂ (in-reg p x fs ep rp))
      body false ep =
        subst (Res V fs) (sym (get-eq Input1 p x fs (instr-free-chain j Input1 Input1 ∷ []) refl h Fp rp))
          (fin (record fs { floc = record s₀ { regs = writeReg rg Input1 x } ; fpc = suc (fpc fs) }) Input1
               (rel-flat R (writeReg rg Input1 x) (suc (fpc fs))) h (λ _ → refl) refl refl)
      go : ∀ b → (col p <ᵇ k) ≡ b → Res V fs (runS (insC (vfree p j)) fs)
      go b ep = subst (λ c → Res V fs (runS c fs)) (sym (cong Code ep)) (body b ep)

  -- ★★ `vfree p j` with the names: all kept, or both stopped alike
  vfree-step : (∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
             → ∀ p j (e : Env) m fs {Lin out : List ℕ} {x} → e p ≡ just x → memN p Lin ≡ true
             → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col p) fs
             → NamesAt e fs Lin → (∀ n → memN n out ≡ true → memN n Lin ≡ true)
             → let r = stepI (vfree p j) e m ; fs′ = runS (insC (vfree p j)) fs in
               (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′
  vfree-step gpfit p j e m fs {Lin} {out} {x} ep pL R h Fp nm live =
    subst (λ o → let r = Data.Maybe.maybe′ (λ x′ → e , vfrM x′ j m) (e , Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m) o in
                 (MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop (proj₂ r) fs′)
          (sym ep) (fin (vfree-core gpfit p j x m fs R h Fp (nm p pL x ep)))
    where
      fs′ = runS (insC (vfree p j)) fs
      m′ = vfrM x j m
      fin : Res m′ fs fs′ → (MemRel B m′ fs′ × NamesAt e fs′ out × LocState.halted (floc fs′) ≡ false) ⊎ Stop m′ fs′
      fin (inj₁ (R′ , kc , h′)) = inj₁ (R′ , keep-step {e} {fs} {fs′} {Lin} {out} nm kc live , h′)
      fin (inj₂ S) = inj₂ S
