-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.CmpLit — plan 0.159 (plan 0.165 C1): a literal folded into the comparison cased at
-- once after it, as its immediate (`litM` at the compare's shape: `cmp $n, r ; jcc`).
--
-- The compare-and-branch segment (`CmpBranch.CmpAt`) reads the state at the SigOp through `CmpIn`. Here the
-- flat machine has not run the literal: `CmpIn` holds at the literal's VCode state by the known operand's facts
-- (`FusedLoad.Known`, `KnownRd`), the arms' names kept because the literal's name is dead past the SigOp.
------------------------------------------------------------------------

open import Data.Nat using (ℕ; suc; _<_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Integer using (+_)
import Data.Nat
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Lit; int)
open import Once.LinCore.VCode.Compile.Slot using (slot)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.RegisterSigop

module Once.LinCore.VCode.Emit.CmpLit (fmt : TargetNum) {FS : FrameSemantics} where
open import Once.LinCore.VCode.Emit.Straight {FS} using (At)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; vlit; vop; vnz; brt; _⨾_)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionˡ)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint)
open import Once.LinCore.VCode.Emit.FusedLoad fmt {FS} using (module JointFuse)
open import Once.LinCore.VCode.Emit.CmpBranch fmt {FS} using (module JointCmpJ)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (fpc)

private
  t≢f : true ≡ false → ⊥
  t≢f ()

module JointCmpL (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                 (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                 (image : AbstractTrace) (FR : ℕ)
                 (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                 (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                 (bufit : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit using (Run; module Run; FallAt)
  open JointFuse ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Known; module Known; module KnownRd; def-set; ns-set)
  open JointCmpJ ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit bufit using (CmpIn; module ArmNames)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (codeC; insC; consT; orC; cmpC; once; atH; spillRegs; opRegs; cmpOfE; movesTo; brc; brtK)

  -- ★ the run at the literal gives what the segment reads at the SigOp: the literal's name the immediate, the
  -- other operands and the arms' names at their locations, the code `litM`'s
  ofLit : ∀ {d n s as a t a′ t′ l₀ a₀ l₁ a₁ frm bl e m st fs}
        → (Rn : Run (vstate frm bl (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m st) fs)
        → (K : Known (vlit {b = int} d (+ n)) d (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) e m fs (Run.D Rn))
        → Known.o K ≡ ro-lit n
        → ∀ {o pre r x ws} → (once d ∧ memN d as ∧ (n <ᵇ 2147483648)) ≡ true
        → ((a ≡ᵇ a′) ∧ (t ≡ᵇ t′) ∧ once a ∧ once t) ≡ true → cmpOfE (SigOpInfo.sem (Sig.info s)) ≡ just o
        → opRegs (atH d (ro-lit n)) spillRegs as ≡ just (pre , ro-reg r ∷ x ∷ [])
        → gets (KnownRd.e₁ (vlit {b = int} d (+ n)) d _ frm bl e m st fs Rn K as (λ y my → mem-unionˡ y as _ my)) as ≡ just ws
        → (∀ b → memN d (ArmNames.armL as a t a′ t′ l₀ a₀ l₁ a₁ b) ≡ false)
        → CmpIn (atH d (ro-lit n)) s as a t a′ t′ l₀ a₀ l₁ a₁
                (KnownRd.e₁ (vlit {b = int} d (+ n)) d _ frm bl e m st fs Rn K as (λ y my → mem-unionˡ y as _ my)) (Known.m₁ K) fs ws o pre r x
  ofLit {d} {n} {s} {as} {a} {t} {a′} {t′} {l₀} {a₀} {l₁} {a₁} {frm} {bl} {e} {m} {st} {fs} Rn K oK {o} {pre} {r} {x} {ws} cd oq co oe g deadD = record
    { vruns = Known.k-runs K ; rel = Known.k-rel K ; runs = Run.runs Rn ; slots = Run.slots Rn
    ; rd    = subst (λ o′ → KRdM o′) oK (KR.rdm as g (λ _ my → my))
    ; names = λ b y my nt na → KR.rd-c₁ y (AN.lσ b y my nt na) (λ q → t≢f (trans (sym (subst (λ z → memN z (AN.armL b) ≡ true) q my)) (deadD b)))
    ; D = unionN (d ∷ []) (Run.D Rn) ; defd = Known.k-defd K
    ; dfn = def-set e d (Known.w K) (Run.D Rn) (Run.dfn Rn) ; ns = ns-set e d (Known.w K) (Run.ns Rn) (Known.k-ns K) ; hns = Known.k-hns K
    ; nx = Run.nx Rn ; lb = Run.lab Rn
    ; at   = subst (At image (fpc fs)) code-eq (Run.at Rn)
    ; fall = subst (FallAt (fpc fs) (Run.nx Rn)) code-eq (Run.fall Rn) }
    where
      module AN = ArmNames as a t a′ t′ l₀ a₀ l₁ a₁
      c₂ = vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁
      c₁ = vop s as (a ∷ []) ⨾ c₂
      module KR = KnownRd (vlit {b = int} d (+ n)) d c₁ frm bl e m st fs Rn K as (λ y my → mem-unionˡ y as (minusN AN.W₁ (a ∷ [])) my)
      open Once.LinCore.VCode.Emit.RegisterSigop.RSigStep fmt {FS} ldConst k ro B owner fb col us using (RdM)
      KRdM : ROpnd → Set
      KRdM o′ = RdM (atH d o′) fs as ws
      nx = Run.nx Rn
      lb = Run.lab Rn
      dflt = consT (insC (vlit {b = int} d (+ n))) (codeC ps nx lb c₁)
      O-eq : (if (a ≡ᵇ a′) ∧ (t ≡ᵇ t′) ∧ once a ∧ once t then cmpOfE (SigOpInfo.sem (Sig.info s)) else nothing) ≡ just o
      O-eq = trans (cong (λ b → if b then cmpOfE (SigOpInfo.sem (Sig.info s)) else nothing) oq) co
      code-eq : proj₁ (codeC ps nx lb (vlit {b = int} d (+ n) ⨾ c₁)) ≡ proj₁ (brtK nx lb pre (brc o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁))
      code-eq = trans (cong (λ b → proj₁ (orC (if b then cmpC ps nx lb (if (a ≡ᵇ a′) ∧ (t ≡ᵇ t′) ∧ once a ∧ once t then cmpOfE (SigOpInfo.sem (Sig.info s)) else nothing)
                                                               (opRegs (atH d (ro-lit n)) spillRegs as) l₀ a₀ l₁ a₁ else nothing) dflt)) cd)
                      (cong₂ (λ O′ M′ → proj₁ (orC (cmpC ps nx lb O′ M′ l₀ a₀ l₁ a₁) dflt)) O-eq oe)
