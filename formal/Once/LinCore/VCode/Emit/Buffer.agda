-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Buffer (was `EmitBuf`, T4b) — plan 0.159 R4 (g) (D560): ★ THE BUFFER.
--
-- A sigop's operands, a jump's arguments and a call's pass through the
-- frame's buffer, slots `0 … B` (the names' slots are `slot k B c`, past
-- it). The emission writes a name's word to a buffer slot (`toSlot`: its
-- register stored, or its slot loaded into `Output` and stored); the VCode
-- machine stores the word there itself (`bufIn`). Both write their own
-- stack, which R4's relation leaves apart (`VCode.Emit.Lit.Pub`: the heap) — so a
-- step through the buffer is related on the buffer's window (`Machine.ReadLocal.Win`)
-- besides: `SlotW` says what one write leaves on the flat side (the slot its
-- word, every other slot and every colour as they were, still related).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _<ᵇ_)
open import Data.Bool using (true; false; if_then_else_)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
import Data.Nat
import Data.Nat.Properties
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.Buffer (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Bounds
import Data.Bool.ListAction
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel; stack-same; stack-other)
open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (reg-guard)

-- ★ slots `j …` of frame `f` hold the words `ws`
Holds : LocState FS → FrameSemantics.Frame FS → ℕ → List (StoredValue FS) → Set
Holds s f j []       = ⊤
Holds s f j (w ∷ ws) = readLoc s (AtStack f j) ≡ just w × Holds s f (suc j) ws

-- two states holding the same words agree on those slots
holds-agree : ∀ {s₁ s₂ f} j ws → Holds s₁ f j ws → Holds s₂ f j ws
            → ∀ i → i < Data.List.length ws → readLoc s₁ (AtStack f (j + i)) ≡ readLoc s₂ (AtStack f (j + i))
holds-agree {s₁} {s₂} {f} j (w ∷ ws) (e₁ , h₁) (e₂ , h₂) zero    lt =
  subst (λ q → readLoc s₁ (AtStack f q) ≡ readLoc s₂ (AtStack f q)) (sym (Data.Nat.Properties.+-identityʳ j)) (trans e₁ (sym e₂))
holds-agree {s₁} {s₂} {f} j (w ∷ ws) (e₁ , h₁) (e₂ , h₂) (suc i) lt =
  subst (λ q → readLoc s₁ (AtStack f q) ≡ readLoc s₂ (AtStack f q)) (sym (Data.Nat.Properties.+-suc j i))
        (holds-agree (suc j) ws h₁ h₂ i (Data.Nat.Properties.≤-pred lt))

-- holding is a matter of the slots alone
holds-same : ∀ {s₁ s₂ f} j ws → (∀ j′ → readLoc s₂ (AtStack f j′) ≡ readLoc s₁ (AtStack f j′)) → Holds s₁ f j ws → Holds s₂ f j ws
holds-same j []       e H        = tt
holds-same j (w ∷ ws) e (h₁ , H) = trans (e j) h₁ , holds-same (suc j) ws e H

------------------------------------------------------------------------
-- ★ (D737) THE VCODE MACHINE'S BUFFER, ALONE: `bufIn` stores the words at slots `j …` of its own stack,
-- `bufOut` reads them back (the frame's slots below `suc B` gated in)
------------------------------------------------------------------------

module VBufRun (ldConst : ∀ {b} → Lit b → AbstractInstr) (B : ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; bufIn; bufOut; run; withO; outOf; faultM)
  open AbstractExec {FS} using (exec-abstract)
  open Rel ldConst using (cur)
  open ExecFinal {FS} using (exec-load-with-value)

  private
    rd-regs : ∀ (s′ : LocState FS) rg′ l → readLoc (record s′ { regs = rg′ }) l ≡ readLoc s′ l
    rd-regs s′ rg′ (AtStack f j)  = refl
    rd-regs s′ rg′ (AtDynamic hl) = refl



  record VBuf (m m′ : Mem) (j : ℕ) (ws : List (StoredValue FS)) : Set where
    field
      v-holds : Holds (Mem.loc m′) (cur (Mem.alloc m)) j ws
      v-keep  : ∀ j′ → j′ < j → readLoc (Mem.loc m′) (AtStack (cur (Mem.alloc m)) j′) ≡ readLoc (Mem.loc m) (AtStack (cur (Mem.alloc m)) j′)
      v-alloc : Mem.alloc m′ ≡ Mem.alloc m
      v-pub   : ∀ l → Pub l → readLoc (Mem.loc m′) l ≡ readLoc (Mem.loc m) l
      v-hlt   : LocState.halted (Mem.loc m′) ≡ LocState.halted (Mem.loc m)
      v-flt   : LocState.faulted (Mem.loc m′) ≡ LocState.faulted (Mem.loc m)
      v-lft   : LocState.left (Mem.loc m′) ≡ LocState.left (Mem.loc m)
      v-log   : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m)
      v-hp    : LocState.heapMem (Mem.loc m′) ≡ LocState.heapMem (Mem.loc m)

  -- one store: the gate passes, the slot written
  v-store : ∀ j w m → (j <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true
          → run (store-at-slot j) (withO w m)
            ≡ mem (writeLocToStack (record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output w }) (cur (Mem.alloc m)) j w) (Mem.alloc m)
  v-store j w m bj =
    cong (λ G → if G then mem (proj₁ (exec-abstract (store-at-slot j) s′ (Mem.alloc m))) (proj₂ (exec-abstract (store-at-slot j) s′ (Mem.alloc m)))
                else faultM (mem s′ (Mem.alloc m))) bj
    where
      s′ = record (Mem.loc m) { regs = writeReg (LocState.regs (Mem.loc m)) Output w }

  -- ★★ `bufIn j ws`
  bufIn-core : ∀ j ws m → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true) → j + Data.List.length ws Data.Nat.≤ suc B
             → VBuf m (bufIn j ws m) j ws
  bufIn-core j []       m bf le = record
    { v-holds = tt ; v-keep = λ _ _ → refl ; v-alloc = refl ; v-pub = λ _ _ → refl ; v-hlt = refl ; v-flt = refl ; v-lft = refl ; v-log = refl ; v-hp = refl }
  bufIn-core j (w ∷ ws) m bf le =
    subst (λ z → VBuf m (bufIn (suc j) ws z) j (w ∷ ws)) (sym (v-store j w m (bf j lt))) vb
    where
      open Data.Nat.Properties using (≤-trans; n≤1+n; +-suc; m≤m+n)
      lt : j < suc B
      lt = ≤-trans (subst (λ q → suc j Data.Nat.≤ q) (sym (+-suc j (Data.List.length ws))) (Data.Nat.s≤s (m≤m+n j (Data.List.length ws)))) le
      lm = Mem.loc m
      alm = Mem.alloc m
      s′ = record lm { regs = writeReg (LocState.regs lm) Output w }
      m₁ = mem (writeLocToStack s′ (cur alm) j w) alm
      IH : VBuf m₁ (bufIn (suc j) ws m₁) (suc j) ws
      IH = bufIn-core (suc j) ws m₁ bf (subst (λ q → q Data.Nat.≤ suc B) (+-suc j (Data.List.length ws)) le)
      m₂ = bufIn (suc j) ws m₁
      pub₁ : ∀ l → Pub l → readLoc (writeLocToStack s′ (cur alm) j w) l ≡ readLoc lm l
      pub₁ (AtStack f j′) ()
      pub₁ (AtDynamic hl) _ = refl
      vb : VBuf m m₂ j (w ∷ ws)
      vb = record
        { v-holds = trans (VBuf.v-keep IH j (Data.Nat.Properties.n<1+n j)) (stack-same s′ (cur alm) j w) , VBuf.v-holds IH
        ; v-keep  = λ j′ q → trans (VBuf.v-keep IH j′ (≤-trans q (n≤1+n j)))
                                   (stack-other s′ (cur alm) j w (cur alm) j′ (λ e → Data.Nat.Properties.<-irrefl (sym e) q))
        ; v-alloc = VBuf.v-alloc IH
        ; v-pub   = λ l pl → trans (VBuf.v-pub IH l pl) (pub₁ l pl)
        ; v-hlt   = VBuf.v-hlt IH
        ; v-flt   = VBuf.v-flt IH
        ; v-lft   = VBuf.v-lft IH
        ; v-log   = VBuf.v-log IH
        ; v-hp    = VBuf.v-hp IH }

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


module BufStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs; module At)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (toSlot)

  -- ★ a buffer slot written: related, the slot its word, every other slot and every colour as they were
  record SlotW (m : Mem) (fs fs′ : FlatState) (j : ℕ) (x : StoredValue FS) : Set where
    field
      rel    : MemRel B m fs′
      at-j   : readLoc (floc fs′) (AtStack (cur (falloc fs)) j) ≡ just x
      keep   : ∀ j′ → j′ ≢ j → readLoc (floc fs′) (AtStack (cur (falloc fs)) j′) ≡ readLoc (floc fs) (AtStack (cur (falloc fs)) j′)
      others : ∀ c → rdC fs′ c ≡ rdC fs c
      alloc  : falloc fs′ ≡ falloc fs
      runs   : LocState.halted (floc fs′) ≡ false

  -- ★★ `toSlot n j`, from a related running state with `n`'s colour holding `x`
  toSlot-core : ∀ n j x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col n) fs
              → (j <ᵇ AllocState.frame-slots (falloc fs)) ≡ true → j < suc B
              → rdC fs (col n) ≡ just x → SlotW m fs (runS (toSlot n j) fs) j x
  toSlot-core n j x m fs R h Fn bj lt rn = go (col n <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cn = col n
      jn = slot k B cn
      open At m fs R h n x using (rel-keep; rdC-eq)

      -- the slot written from registers `rgB` (as `rg` but for `Output`)
      slotW : ∀ rgB → Registers.gp rgB ≡ Registers.gp rg → Registers.gp-ok rgB ≡ Registers.gp-ok rg
            → ∀ x′ → x′ ≡ x → ∀ p → SlotW m fs (record fs { floc = writeLocToStack (record s₀ { regs = rgB }) (cur al) j x′ ; fpc = p }) j x
      slotW rgB eg eo x′ xe p = record
        { rel    = rel-keep fS refl refl refl refl refl (λ l pl → trans (pub-write l pl) (rd-regs s₀ rgB l))
        ; at-j   = trans (stack-same sB (cur al) j x′) (cong just xe)
        ; keep   = λ j′ ne → trans (stack-other sB (cur al) j x′ (cur al) j′ (λ e → ne (sym e))) (rd-regs s₀ rgB (AtStack (cur al) j′))
        ; others = λ c → rdC-eq fS c refl (cong (λ f → f c) eo) (cong (λ f → f c) eg)
                           (λ _ → trans (stack-other sB (cur al) j x′ (cur al) (slot k B c) (slot-past k B c lt)) (rd-regs s₀ rgB (AtStack (cur al) (slot k B c))))
        ; alloc  = refl
        ; runs   = h }
        where
          sB = record s₀ { regs = rgB }
          fS : FlatState
          fS = record fs { floc = writeLocToStack sB (cur al) j x′ ; fpc = p }
          pub-write : ∀ l → Pub l → readLoc (writeLocToStack sB (cur al) j x′) l ≡ readLoc sB l
          pub-write (AtStack f j′) ()
          pub-write (AtDynamic hl) _ = refl

      rd : ∀ b → (cn <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cn then just (Registers.gp rg cn) else nothing)
                                   else readLoc s₀ (AtStack (cur al) jn)) ≡ just x
      rd b en = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cn then just (Registers.gp rg cn) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jn)) ≡ just x) en rn

      iS : AbstractInstr
      iS = instr-store (Gp cn) (p-slot j)
      iL : AbstractInstr
      iL = instr-load (s-word (p-slot jn)) Output
      iO : AbstractInstr
      iO = instr-store Output (p-slot j)

      go : ∀ b → (cn <ᵇ k) ≡ b
         → SlotW m fs (runS (if b then iS ∷ [] else iL ∷ iO ∷ []) fs) j x
      go true en =
        let ov = okval (Registers.gp-ok rg cn) (Registers.gp rg cn) x (rd true en) in
        subst (λ b′ → SlotW m fs (if b′ then fs else flat-step-straight iS fs) j x) (sym h)
          (subst (λ G → SlotW m fs (straight-at G iS fs) j x) (sym bj)
            (subst (λ Y → SlotW m fs (record fs { floc = reg-guard Y s₀ (writeLocToStack s₀ (cur al) j (Registers.gp rg cn)) ; fpc = suc (fpc fs) }) j x)
                   (sym (∧-t (∧-t (proj₁ Fn en) (proj₁ ov)) refl))
                   (slotW rg refl refl (Registers.gp rg cn) (proj₂ ov) (suc (fpc fs)))))
      go false en =
        subst (λ b′ → SlotW m fs (if b′ then fs else runS (iO ∷ []) (flat-step-straight iL fs)) j x) (sym h)
          (subst (λ G → SlotW m fs (runS (iO ∷ []) (straight-at G iL fs)) j x) (sym (proj₂ Fn en))
            (subst (λ mv → SlotW m fs (runS (iO ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) j x)
                   (sym (rd false en))
              (subst (λ b′ → SlotW m fs (if b′ then fs₁ else flat-step-straight iO fs₁) j x) (sym h)
                (subst (λ G → SlotW m fs (straight-at G iO fs₁) j x) (sym bj)
                  (slotW (writeReg rg Output x) refl refl x refl (suc (suc (fpc fs))))))))
        where
          open ExecFinal {FS} using (exec-load-with-value)
          fs₁ : FlatState
          fs₁ = record fs { floc = record s₀ { regs = writeReg rg Output x } ; fpc = suc (fpc fs) }

  -- ★ the names `ns` hold the words `ws`
  Rd : FlatState → List ℕ → List (StoredValue FS) → Set
  Rd fs []       []       = ⊤
  Rd fs (n ∷ ns) (w ∷ ws) = rdC fs (col n) ≡ just w × Rd fs ns ws
  Rd fs []       (_ ∷ _)  = ⊥
  Rd fs (_ ∷ _)  []       = ⊥

  rd-same : ∀ {fs fs′} ns ws → (∀ c → rdC fs′ c ≡ rdC fs c) → Rd fs ns ws → Rd fs′ ns ws
  rd-same []       []       e r        = tt
  rd-same (n ∷ ns) (w ∷ ws) e (r₁ , r) = trans (e (col n)) r₁ , rd-same ns ws e r
  rd-same []       (_ ∷ _)  e ()
  rd-same (_ ∷ _)  []       e ()

  -- ★ the buffer written from slot `j`: related, the slots `j …` the words, the slots below `j` and every colour as they were
  record BufW (m : Mem) (fs fs′ : FlatState) (j : ℕ) (ws : List (StoredValue FS)) : Set where
    field
      rel    : MemRel B m fs′
      holds  : Holds (floc fs′) (cur (falloc fs)) j ws
      keep   : ∀ j′ → j′ < j → readLoc (floc fs′) (AtStack (cur (falloc fs)) j′) ≡ readLoc (floc fs) (AtStack (cur (falloc fs)) j′)
      others : ∀ c → rdC fs′ c ≡ rdC fs c
      alloc  : falloc fs′ ≡ falloc fs
      runs   : LocState.halted (floc fs′) ≡ false

  open InFun owner B fb col us using (toBuf)

  -- the layout's facts move with the allocator
  fits-al : ∀ {fs fs′} c → falloc fs′ ≡ falloc fs → FitsC c fs → FitsC c fs′
  fits-al c ea F = proj₁ F , λ q → subst (λ a → (slot k B c <ᵇ AllocState.frame-slots a) ≡ true) (sym ea) (proj₂ F q)

  -- ★★ `toBuf j ns`, from a related running state with the names holding `ws`
  -- (D812: the slots it writes, only)
  toBuf-core : ∀ j ns ws m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → (∀ n → FitsC (col n) fs)
             → (∀ j′ → j′ < j + Data.List.length ns → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true) → j + Data.List.length ns Data.Nat.≤ suc B
             → Rd fs ns ws → BufW m fs (runS (toBuf j ns) fs) j ws
  toBuf-core j []       []       m fs R h F bf le r = record
    { rel = R ; holds = tt ; keep = λ _ _ → refl ; others = λ _ → refl ; alloc = refl ; runs = h }
  toBuf-core j []       (_ ∷ _)  m fs R h F bf le ()
  toBuf-core j (_ ∷ _)  []       m fs R h F bf le ()
  toBuf-core j (n ∷ ns) (w ∷ ws) m fs R h F bf le (r₁ , r) =
    subst (λ z → BufW m fs z j (w ∷ ws)) (sym (runS-++ (toSlot n j) (toBuf (suc j) ns) fs)) bw
    where
      open Data.Nat.Properties using (≤-trans; n≤1+n; +-suc; m≤m+n)
      lt : j < suc B
      lt = ≤-trans (subst (λ q → suc j Data.Nat.≤ q) (sym (+-suc j (Data.List.length ns))) (Data.Nat.s≤s (m≤m+n j (Data.List.length ns)))) le
      S = toSlot-core n j w m fs R h (F n) (bf j (Data.Nat.Properties.m<m+n j (Data.Nat.s≤s Data.Nat.z≤n))) lt r₁
      fs₁ = runS (toSlot n j) fs
      ea = SlotW.alloc S
      IH : BufW m fs₁ (runS (toBuf (suc j) ns) fs₁) (suc j) ws
      IH = toBuf-core (suc j) ns ws m fs₁ (SlotW.rel S) (SlotW.runs S) (λ n′ → fits-al {fs} {fs₁} (col n′) ea (F n′))
             (λ j′ q → subst (λ a → (j′ <ᵇ AllocState.frame-slots a) ≡ true) (sym ea) (bf j′ (subst (j′ <_) (sym (+-suc j (Data.List.length ns))) q)))
             (subst (λ q → q Data.Nat.≤ suc B) (+-suc j (Data.List.length ns)) le)
             (rd-same ns ws (SlotW.others S) r)
      fs₂ = runS (toBuf (suc j) ns) fs₁
      cu : cur (falloc fs₁) ≡ cur (falloc fs)
      cu = cong cur ea
      bw : BufW m fs fs₂ j (w ∷ ws)
      bw = record
        { rel    = BufW.rel IH
        ; holds  = trans (subst (λ f → readLoc (floc fs₂) (AtStack f j) ≡ readLoc (floc fs₁) (AtStack f j)) cu (BufW.keep IH j (Data.Nat.Properties.n<1+n j)))
                         (SlotW.at-j S)
                 , subst (λ f → Holds (floc fs₂) f (suc j) ws) cu (BufW.holds IH)
        ; keep   = λ j′ q → trans (subst (λ f → readLoc (floc fs₂) (AtStack f j′) ≡ readLoc (floc fs₁) (AtStack f j′)) cu (BufW.keep IH j′ (≤-trans q (n≤1+n j))))
                                  (SlotW.keep S j′ (λ e → Data.Nat.Properties.<-irrefl e q))
        ; others = λ c → trans (BufW.others IH c) (SlotW.others S c)
        ; alloc  = trans (BufW.alloc IH) ea
        ; runs   = BufW.runs IH }

  -- D812: the buffer's code, when it writes a word, reaches the frame (a bare function writes none)
  toSlot-fr : ∀ n j → Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (toSlot n j) ≡ false
  toSlot-fr n j = Once.LinCore.VCode.Compile.Bounds.fr-if (InFun.inReg owner B fb col us n) refl refl

  toBuf-bf : ∀ (fs : FlatState) ns → (Data.Bool.ListAction.all Once.LinCore.VCode.Compile.Bounds.frameless (toBuf 0 ns) ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
           → Data.List.length ns Data.Nat.≤ suc B → ∀ j′ → j′ < 0 + Data.List.length ns → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
  toBuf-bf fs []       bf le j′ ()
  toBuf-bf fs (n ∷ ns) bf le j′ lt =
    bf (Once.LinCore.VCode.Compile.Bounds.fr-++ˡ (toSlot n 0) (toBuf 1 ns) (toSlot-fr n 0)) j′ (Data.Nat.Properties.<-≤-trans lt le)

  open VBufRun ldConst B using (VBuf; module VBuf; bufIn-core)

  -- ★★ both buffers written: still related, and the two agree on the buffer's window
  buf-rel : ∀ {m m′ fs fs′ j ws} → MemRel B m fs → BufW m fs fs′ j ws → VBuf m m′ j ws → MemRel B m′ fs′
  buf-rel R W V = record
    { al-eq  = trans (VBuf.v-alloc V) (MemRel.al-eq (BufW.rel W))
    ; hlt-eq = trans (VBuf.v-hlt V) (MemRel.hlt-eq (BufW.rel W))
    ; flt-eq = trans (VBuf.v-flt V) (MemRel.flt-eq (BufW.rel W))
    ; lft-eq = trans (VBuf.v-lft V) (MemRel.lft-eq (BufW.rel W))
    ; log-eq = trans (VBuf.v-log V) (MemRel.log-eq (BufW.rel W))
    ; pub    = λ l pl → trans (VBuf.v-pub V l pl) (MemRel.pub (BufW.rel W) l pl) }

  buf-agree : ∀ {m m′ fs fs′ j ws} → MemRel B m fs → BufW m fs fs′ j ws → VBuf m m′ j ws
            → ∀ i → i < Data.List.length ws → readLoc (Mem.loc m′) (AtStack (cur (falloc fs)) (j + i)) ≡ readLoc (floc fs′) (AtStack (cur (falloc fs)) (j + i))
  buf-agree {m} {m′} {fs} {fs′} {j} {ws} R W V =
    holds-agree j ws (subst (λ a → Holds (Mem.loc m′) (cur a) j ws) (MemRel.al-eq R) (VBuf.v-holds V)) (BufW.holds W)
