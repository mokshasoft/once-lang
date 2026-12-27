-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Expr — plan 0.159 arm 2 B (R4d): ★★ A STRAIGHT EXPRESSION'S CODE RUNS AS ITS
-- MEANING. `Lowering.svCE e en fr` is the code of a normal form `e` (`CoreOpt.Normalise.SV`): each variable's word
-- in a name (`en`), a literal loaded, an op on its operands' names, fresh names from `fr`. Where `e` stands for a value
-- `v` over the symbols `ss` (`NormaliseSound.Mt (σS ss)`) and the environment holds each symbol's word (`EnvS`), the
-- code runs to its names holding `v`'s words (`xrun`), nothing below `fr` touched, the memory kept, its residue
-- nothing but the ops' own (`Tr`).
--
-- An op is a word op (`plainS`: not a comparison, its answer one register word): the machine's answer is the
-- contract's (`OpRun.op-runW`, from the world's contract at a returning op, `oV`), so no op is computed here. Where a
-- sum's or a product's literal is moved after the other operand (`svCL`), the op commutes (`add-comm`, `mul-comm`:
-- the target's word add and multiply).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′; is-nothing)
import Data.Maybe.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (inj₁; inj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers; ret)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int; FTy; funit; fvoid; fw; _f*_; _f+_)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.SigOp.Info using (SigOpSem; SigOpInfo; module SigOpInfo; mk-info'; primV)
open import Once.Spec.Type using (Int; _*_; b-Int; b-*; b-+; b-Unit)
import Once.Spec.Word

module Once.LinCore.VCode.Arm.Recursion.Expr (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; module Sig; sdom; scod; ⌜_⌝; toF; LTy; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu; μt; Bt; lit)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; mbase; minl; minr; mvF; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-unit; m-pair; m-inl; m-inr; m-var; m-hidden; m-app; m-lit; m-op;
  m-lam1; m-lamω; m-lamωᶜ; m-ct; m-in; m-condˡ; m-condʳ)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul; isAddSem; isMulSem)
open import Once.LinCore.CoreOpt.IsAdd fmt using (IsAdd; add-01; add-10; isAdd-inv)
open import Once.LinCore.CoreOpt.IsMul fmt using (IsMul; mul-01; mul-10; isMul-inv)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig; inMem)
open import Once.LinCore.VCode.Arm.Recursion.Range fmt ans using (cmpS; cmpView; IsCmp; is-cmp)
open import Once.Arith.SigOp.Compare using (CmpAt; int-c)
open import Once.Arith.Prim using (p-cmp)
open import Once.Type using (fits-int)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; _⨾_; vop; vnz; vlit; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; freshV)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS; σS₀; atW)
open import Once.LinCore.Machine.OpStep fmt ans bw using (module Agree)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Machine.OpRun
import Once.LinCore.VCode.Trace.OpResidue
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Sim.Names

------------------------------------------------------------------------
-- 1. The word add and multiply commute
------------------------------------------------------------------------

private
  normW : ℕ → ℕ
  normW = Once.Spec.Word.Width.norm (TargetNum.int-bits fmt)

add-comm : ∀ n (e : SigOpSem (Int * Int) Int) → IsAdd e → (a b : ℕ)
         → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (a , b) ≡ opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (b , a)
add-comm n _ add-01 a b = cong (λ z → ret (normW z)) (Data.Nat.Properties.+-comm a b)
add-comm n _ add-10 a b = cong (λ z → ret (normW z)) (Data.Nat.Properties.+-comm b a)

mul-comm : ∀ n (e : SigOpSem (Int * Int) Int) → IsMul e → (a b : ℕ)
         → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (a , b) ≡ opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (b , a)
mul-comm n _ mul-01 a b = cong (λ z → ret (normW z)) (Data.Nat.Properties.*-comm a b)
mul-comm n _ mul-10 a b = cong (λ z → ret (normW z)) (Data.Nat.Properties.*-comm b a)

------------------------------------------------------------------------
-- 2. Small facts
------------------------------------------------------------------------

∧₁ : ∀ a {b} → a ∧ b ≡ true → a ≡ true
∧₁ true  _ = refl
∧₁ false ()

∧₂ : ∀ a {b} → a ∧ b ≡ true → b ≡ true
∧₂ true  q = q
∧₂ false ()

isn : ∀ {X : Set} (m : Maybe X) → is-nothing m ≡ true → m ≡ nothing
isn nothing  _ = refl
isn (just _) ()

just≢nothing : ∀ {X : Set} {x : X} → nothing ≡ just x → ⊥
just≢nothing ()

-- a base word's type
isW : FTy Base → Bool
isW (fw b) = true
isW funit   = false
isW fvoid   = false
isW (a f* b) = false
isW (a f+ b) = false

------------------------------------------------------------------------
-- 3. The run
------------------------------------------------------------------------

-- ★ the word ops (plan 0.159 arm 3: outside `EX`, so a decision over them is one type at every machine's `fr`, `Pv`)
module PL {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (pureW)

  -- ★ a word op: not a comparison, its answer one word in a register
  plainS : Sig → Bool
  plainS s = is-nothing (cmpOf s) ∧ (pureW s ∧ isW (scod s))

  -- (plan 0.159 height B H6) ★ a test: an integer comparison whose compare block is a register op (`opCode`'s compare
  -- branch: the block's sigop, then its truth)
  testS : Sig → Bool
  testS s = cmpS s ∧ pureW (opSig s (cmpOf s))

  -- every op of an expression a word op, or a test
  plainE : SV → Bool
  plainE (sv-pair a b) = plainE a ∧ plainE b
  plainE (sv-op s a)   = (plainS s ∨ testS s) ∧ plainE a
  plainE sv-unit       = true
  plainE (sv-var _)    = true
  plainE (sv-lit _)    = true
  plainE (sv-inl _)    = false
  plainE (sv-inr _)    = false
  plainE sv-hidden     = false
  plainE (sv-lam1 _ _ _)  = false
  plainE (sv-lamω _ _ _)  = false
  plainE (sv-lamωᶜ _ _ _) = false
  plainE (sv-ct _)     = false
  plainE (sv-in _)     = false
  plainE (sv-cond _ _ _) = false
  plainE (sv-app _ _)  = false

module EX {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; vone; vpair; vbase; vw-len)
  open Lowering U ncty using (seqI; svCE; svCL; svC2; svCat; svOp; svOpC; svVar; opCode)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; vopRun; wordRun; opRun; pureW; wAns; faultM; outOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; Susp)
  open FlatMachine {FS} using (module FlatState)
  open Agree {FS} U wordOf using (OpVal; OpValN)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK; lit-step; outM; step-run; op-step; cmp-steps; nz-lit)
  open Once.LinCore.VCode.Machine.OpRun.O fmt ans bw {FS} U wordOf ldConst using (op-runW; OpOut; module OpOut; cmp-runW; CmpOut; module CmpOut)
  open Once.LinCore.VCode.Trace.OpResidue.OR fmt ans bw {FS} U wordOf ldConst fr Pv using (op-resW; cmp-resW)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0; tr-1; tr-+; steps-+; res-at; tr-step; ResOp; AnsExV; RegInV)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Kept; kept-refl; kept-trans)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; sets-miss; gets-cong; gets-len;
    freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh)

  -- (the word ops, `PL`'s: decided facts over them are stated once, whatever the machine's parameters)
  plainS : Sig → Bool
  plainS = PL.plainS {FS} ldConst

  plainE : SV → Bool
  plainE = PL.plainE {FS} ldConst

  testS : Sig → Bool
  testS = PL.testS {FS} ldConst

  -- the environment holds each symbol's word; its names are below `c`
  EnvS : Syms → (ℕ → Maybe ℕ) → Env → Set
  EnvS ss en e = ∀ {k b h x} → (k , (b , h)) ∈ ss → en k ≡ just x → e x ≡ just (wordOf h)

  BelowE : (ℕ → Maybe ℕ) → ℕ → Set
  BelowE en c = ∀ {k x} → en k ≡ just x → x < c

  -- ★ what a straight stretch's run gives
  record XOut (frm : ℕ) (bl : List (VBlock ℕ)) (k : VCode ℕ) (st : List Susp) (e₀ : Env) (m : Mem) (c : ℕ)
              {A} (v : MV A) (is : List (VIns ℕ)) (rs : List ℕ) (c′ : ℕ) : Set where
    field
      N    : ℕ
      e′   : Env
      m′   : Mem
      run  : stepsS Pv N (vstate frm bl (seqI is k) e₀ m st) ≡ vstate frm bl k e′ m′ st
      ws   : List W
      get  : gets e′ rs ≡ just ws
      val  : ∀ {rd} → VW rd v ws
      keep : ∀ x → x < c → e′ x ≡ e₀ x
      kept : Kept m m′
      -- (the other tree walks W6) the stack as it was: a literal, a load, a word op write registers alone
      stk  : ∀ f j → LocState.stackMem (Mem.loc m′) f j ≡ LocState.stackMem (Mem.loc m) f j
      tr   : Tr N (vstate frm bl (seqI is k) e₀ m st)
      rsB  : All (_< c′) rs
      up   : c ≤ c′

  ----------------------------------------------------------------------
  -- facts about code and names
  ----------------------------------------------------------------------

  seqI-++ : ∀ xs ys k → seqI (xs ++ ys) k ≡ seqI xs (seqI ys k)
  seqI-++ []       ys k = refl
  seqI-++ (x ∷ xs) ys k = cong (x ⨾_) (seqI-++ xs ys k)

  gets-∷ : ∀ e x xs {w ws} → e x ≡ just w → gets e xs ≡ just ws → gets e (x ∷ xs) ≡ just (w ∷ ws)
  gets-∷ e x xs {w} ex eg =
    trans (cong (λ mw → maybe′ (λ w′ → maybe′ (λ ws′ → just (w′ ∷ ws′)) nothing (gets e xs)) nothing mw) ex)
          (cong (maybe′ (λ ws′ → just (w ∷ ws′)) nothing) eg)

  gets-inv : ∀ e x xs {wx} → gets e (x ∷ xs) ≡ just wx
           → Σ W λ w → Σ (List W) λ ws → (e x ≡ just w) × (gets e xs ≡ just ws) × (wx ≡ w ∷ ws)
  gets-inv e x xs {wx} q = go (e x) (gets e xs) q refl refl
    where
      go : ∀ mw mws → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing mws) nothing mw ≡ just wx → e x ≡ mw → gets e xs ≡ mws
         → Σ W λ w → Σ (List W) λ ws → (e x ≡ just w) × (gets e xs ≡ just ws) × (wx ≡ w ∷ ws)
      go nothing  _          ()
      go (just w) nothing    ()
      go (just w) (just ws) refl ex eg = w , ws , ex , eg , refl

  gets-++ : ∀ e xs ys {wx wy} → gets e xs ≡ just wx → gets e ys ≡ just wy → gets e (xs ++ ys) ≡ just (wx ++ wy)
  gets-++ e [] ys refl gy = gy
  gets-++ e (x ∷ xs) ys gx gy =
    let (w , ws , ex , eg , ew) = gets-inv e x xs gx
    in subst (λ z → gets e (x ∷ xs ++ ys) ≡ just (z ++ _)) (sym ew) (gets-∷ e x (xs ++ ys) ex (gets-++ e xs ys eg gy))

  gets-1 : ∀ e x {w} → e x ≡ just w → gets e (x ∷ []) ≡ just (w ∷ [])
  gets-1 e x q = cong (λ mw → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (just [])) nothing mw) q

  all-up : ∀ {c c′} {ns : List ℕ} → All (_< c) ns → c ≤ c′ → All (_< c′) ns
  all-up []       le = []
  all-up (p ∷ ps) le = Data.Nat.Properties.<-≤-trans p le ∷ all-up ps le

  all-++ : ∀ {P : ℕ → Set} {xs ys : List ℕ} → All P xs → All P ys → All P (xs ++ ys)
  all-++ []       q = q
  all-++ (p ∷ ps) q = p ∷ all-++ ps q

  -- a name below `c` is none of the names from `c` on
  ne-ge : ∀ {c x} (ds : List ℕ) → All (c ≤_) ds → x < c → All (λ d → ¬ (x ≡ d)) ds
  ne-ge []       []       _  = []
  ne-ge (d ∷ ds) (p ∷ ps) lt = (λ { refl → Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.<-≤-trans lt p) }) ∷ ne-ge ds ps lt

  kept-out : ∀ m w → LocState.halted (Mem.loc m) ≡ false → Kept m (outM m w)
  kept-out (mem s al) w h = record { k-heap = λ _ → refl ; k-al = refl ; k-hlt = h ; k-log = refl ; k-flt = refl ; k-lft = refl }

  -- (H6) registers written alone
  kept-reg : ∀ m r → LocState.halted (Mem.loc m) ≡ false → Kept m (mem (record (Mem.loc m) { regs = r }) (Mem.alloc m))
  kept-reg (mem s al) r h = record { k-heap = λ _ → refl ; k-al = refl ; k-hlt = h ; k-log = refl ; k-flt = refl ; k-lft = refl }

  -- (H6) a truth's words: its value read off the contract's
  res-b : ∀ {B} (eB : ⌜ funit f+ funit ⌝ ≡ B) {w : MV B} {y} → er w ≡ er (subst MV eB (mvF (funit f+ funit) y))
        → ∀ {rd ws} → VW rd (mvF (funit f+ funit) y) ws → VW rd w ws
  res-b refl {minl mone} {inj₁ _} _ v = v
  res-b refl {minr mone} {inj₂ _} _ v = v
  res-b refl {minl _} {inj₂ _} () v
  res-b refl {minr _} {inj₁ _} () v

  hlt-of : ∀ {m m′} → Kept m m′ → LocState.halted (Mem.loc m′) ≡ false
  hlt-of K = Kept.k-hlt K

  -- a value's words, from the op's answer at a base word
  res-w : ∀ (t : FTy Base) {B} (eB : ⌜ t ⌝ ≡ B) {w : MV B} {y} → isW t ≡ true → er w ≡ er (subst MV eB (mvF t y))
        → ∀ {rd ws} → VW rd (mvF t y) ws → VW rd w ws
  res-w (fw b)   refl {mbase u} {y} _ eq {rd} vbase = subst (λ z → VW rd (mbase z) (wordOf y ∷ [])) (sym eq) vbase
  res-w funit    eB () _ _
  res-w fvoid    eB () _ _
  res-w (a f* b) eB () _ _
  res-w (a f+ b) eB () _ _

  -- a symbol's word
  varW : ∀ {A} {v : MV A} {b} {h : ⟦ b ⟧b} → atW h A (er v) → ∀ {rd} → VW rd v (wordOf h ∷ [])
  varW {Bt b′} {mbase u} refl = vbase
  varW {One}          ()
  varW {Zero}         ()
  varW {_ ⊗t _}       ()
  varW {_ ⊕t _}       ()
  varW {Ct _ _}       ()
  varW {Fn _ _ _ _}   ()
  varW {Nu _}         ()
  varW {μt _}         ()

  -- ★ the literal moved after the other operand, or not (`svCL`)
  data CLv (s : Sig) : SV → Set where
    cl-sw : ∀ {bl} (l : Lit bl) b → (isAdd s ∨ isMul s) ≡ true → CLv s (sv-pair (sv-lit l) b)
    cl-no : ∀ {a} → (∀ en c → svCL s a en c ≡ svCE a en c) → CLv s a

  clv-lit : ∀ s {bl} (l : Lit bl) b t → (isAdd s ∨ isMul s) ≡ t → CLv s (sv-pair (sv-lit l) b)
  clv-lit s l b true  q = cl-sw l b q
  clv-lit s l b false q = cl-no (λ en c → cong (λ t → if t then svC2 (svCE b en c) (sv-lit l) en else svC2 (svCE (sv-lit l) en c) b en) q)

  clv : ∀ s a → CLv s a
  clv s (sv-pair (sv-lit l) b)        = clv-lit s l b (isAdd s ∨ isMul s) refl
  clv s (sv-pair sv-unit b)           = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-pair _ _) b)     = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-inl _) b)        = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-inr _) b)        = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-var _) b)        = cl-no (λ _ _ → refl)
  clv s (sv-pair sv-hidden b)         = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-op _ _) b)       = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-lam1 _ _ _) b)   = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-lamω _ _ _) b)   = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-lamωᶜ _ _ _) b)  = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-ct _) b)         = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-in _) b)         = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-cond _ _ _) b)   = cl-no (λ _ _ → refl)
  clv s (sv-pair (sv-app _ _) b)      = cl-no (λ _ _ → refl)
  clv s sv-unit           = cl-no (λ _ _ → refl)
  clv s (sv-inl _)        = cl-no (λ _ _ → refl)
  clv s (sv-inr _)        = cl-no (λ _ _ → refl)
  clv s (sv-var _)        = cl-no (λ _ _ → refl)
  clv s sv-hidden         = cl-no (λ _ _ → refl)
  clv s (sv-lit _)        = cl-no (λ _ _ → refl)
  clv s (sv-op _ _)       = cl-no (λ _ _ → refl)
  clv s (sv-lam1 _ _ _)   = cl-no (λ _ _ → refl)
  clv s (sv-lamω _ _ _)   = cl-no (λ _ _ → refl)
  clv s (sv-lamωᶜ _ _ _)  = cl-no (λ _ _ → refl)
  clv s (sv-ct _)         = cl-no (λ _ _ → refl)
  clv s (sv-in _)         = cl-no (λ _ _ → refl)
  clv s (sv-cond _ _ _)   = cl-no (λ _ _ → refl)
  clv s (sv-app _ _)      = cl-no (λ _ _ → refl)

  -- ★ a sum or a product with its literal moved: the operands as the machine has them, the same answer
  private
    swap-add : ∀ n (e : SigOpSem (Int * Int) Int) → IsAdd e → ∀ {bl} (l : Lit bl) {B}
               (eD : ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝ ≡ Bt bl ⊗t B)
               {x₀ : MV ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝} {xb : MV B}
             → subst MV eD x₀ ≡ mpair (mbase (lit l)) xb → ∀ {y₀} → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (toF (sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int))) (er x₀)) ≡ ret y₀
             → Σ (MV ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝) λ x′ → (opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (toF (sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int))) (er x′)) ≡ ret y₀)
                 × (∀ {rd ws} → VW rd (mpair xb (mbase (lit l))) ws → VW rd x′ ws)
    swap-add n e ia l refl {xb = mbase u} refl eo = mpair (mbase u) (mbase (lit l)) , trans (sym (add-comm n e ia (lit l) u)) eo , λ v → v

    swap-mul : ∀ n (e : SigOpSem (Int * Int) Int) → IsMul e → ∀ {bl} (l : Lit bl) {B}
               (eD : ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝ ≡ Bt bl ⊗t B)
               {x₀ : MV ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝} {xb : MV B}
             → subst MV eD x₀ ≡ mpair (mbase (lit l)) xb → ∀ {y₀} → opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (toF (sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int))) (er x₀)) ≡ ret y₀
             → Σ (MV ⌜ sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) ⌝) λ x′ → (opF (sig (mk-info' n e (b-* b-Int b-Int) b-Int)) (toF (sdom (sig (mk-info' n e (b-* b-Int b-Int) b-Int))) (er x′)) ≡ ret y₀)
                 × (∀ {rd ws} → VW rd (mpair xb (mbase (lit l))) ws → VW rd x′ ws)
    swap-mul n e im l refl {xb = mbase u} refl eo = mpair (mbase u) (mbase (lit l)) , trans (sym (mul-comm n e im (lit l) u)) eo , λ v → v

    SwapT : Sig → Set
    SwapT s = ∀ {bl} (l : Lit bl) {B} (eD : ⌜ sdom s ⌝ ≡ Bt bl ⊗t B) {x₀ : MV ⌜ sdom s ⌝} {xb : MV B}
            → subst MV eD x₀ ≡ mpair (mbase (lit l)) xb → ∀ {y₀} → opF s (toF (sdom s) (er x₀)) ≡ ret y₀
            → Σ (MV ⌜ sdom s ⌝) λ x′ → (opF s (toF (sdom s) (er x′)) ≡ ret y₀) × (∀ {rd ws} → VW rd (mpair xb (mbase (lit l))) ws → VW rd x′ ws)

    swap-a : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsAdd e → SwapT (sig (mk-info' n e bA cB))
    swap-a n e (b-* b-Int b-Int) {b-Int} add-01 = swap-add n e add-01
    swap-a n e (b-* b-Int b-Int) {b-Int} add-10 = swap-add n e add-10

    swap-m : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsMul e → SwapT (sig (mk-info' n e bA cB))
    swap-m n e (b-* b-Int b-Int) {b-Int} mul-01 = swap-mul n e mul-01
    swap-m n e (b-* b-Int b-Int) {b-Int} mul-10 = swap-mul n e mul-10

    swap-by : ∀ n {A B} (e : SigOpSem A B) bA {cB} t → isAddSem e ≡ t
            → (t ∨ isMulSem e) ≡ true → SwapT (sig (mk-info' n e bA cB))
    swap-by n e bA true  qa _ = swap-a n e bA (isAdd-inv e qa)
    swap-by n e bA false _  q = swap-m n e bA (isMul-inv e q)

  swapOp : ∀ s → (isAdd s ∨ isMul s) ≡ true → SwapT s
  swapOp (sig (mk-info' n e bA cB)) q = swap-by n e bA (isAddSem e) refl q

  -- the world's contract at a returning op (the apex's `o-op` at `p-ret`)
  OpC : Set
  OpC = ∀ {s : Sig} {x : MV ⌜ sdom s ⌝} {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → ∀ fs → OpVal s x (mvF (scod s) y₀) [] fs

  -- (H6)
  ∨-r : ∀ a {b} → a ≡ false → a ∨ b ≡ true → b ≡ true
  ∨-r false refl q = q

  cmpIs : ∀ {A B} (e : SigOpSem A B) → Data.Maybe.Base.is-just (cmpView e) ≡ true → IsCmp e
  cmpIs e q = by (cmpView e) q
    where
      by : (mc : Maybe (IsCmp e)) → Data.Maybe.Base.is-just mc ≡ true → IsCmp e
      by (just ic) _ = ic
      by nothing ()

  -- (H6) ★ a test seen: its compare, its block pure, its truth's words, not a swap
  record TestV (s : Sig) : Set where
    field
      o   : CmpAt (Sig.sA s)
      ec  : cmpOf s ≡ just o
      pw  : pureW (opSig s (just o)) ≡ true
      nsw : (isAdd s ∨ isMul s) ≡ false
      fv  : ∀ {y₀ B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
          → ∀ {rd ws} → VW rd (mvF (scod s) y₀) ws → VW rd w ws

  testV′ : ∀ n {A B} (e : SigOpSem A B) bA cB → IsCmp e → testS (sig (mk-info' n e bA cB)) ≡ true → TestV (sig (mk-info' n e bA cB))
  testV′ n _ bA (b-+ b-Unit b-Unit) (is-cmp o) ts = record
    { o = int-c o ; ec = refl ; pw = ∧₂ (cmpS (sig (mk-info' n (primV (p-cmp o)) bA (b-+ b-Unit b-Unit)))) ts ; nsw = refl
    ; fv = λ { refl ew → res-b refl ew } }

  testV : ∀ s → testS s ≡ true → TestV s
  testV (sig (mk-info' n e bA cB)) ts = testV′ n e bA cB (cmpIs e (∧₁ (cmpS (sig (mk-info' n e bA cB))) ts)) ts

  t≢f : true ≡ false → ⊥
  t≢f ()

  module Run (lok : LitOK) (oV : OpC) where
    open Agree {FS} U wordOf using (OpValM)

    -- ★ a literal's load
    lit-run : ∀ frm bl k st (e₀ : Env) m c {b} (z : Lit b) → LocState.halted (Mem.loc m) ≡ false
            → XOut frm bl k st e₀ m c (mbase (lit z)) (vlit c z ∷ []) (c ∷ []) (suc c)
    lit-run frm bl k st e₀ m c z h = record
      { N = 1 ; e′ = set e₀ c (wordOf (lit z)) ; m′ = outM m (wordOf (lit z))
      ; run = lit-step frm bl k st c z e₀ m h (lok z m h)
      ; ws = wordOf (lit z) ∷ [] ; get = gets-1 (set e₀ c (wordOf (lit z))) c (set-hit e₀ c (wordOf (lit z))) ; val = vbase
      ; keep = λ x lt → set-miss e₀ c (wordOf (lit z)) x (λ eq → Data.Nat.Properties.<-irrefl eq lt)
      ; kept = kept-out m (wordOf (lit z)) h ; stk = λ _ _ → refl
      ; tr = tr-1 (λ _ → res-at (vstate frm bl (vlit c z ⨾ k) e₀ m st) refl tt)
      ; rsB = Data.Nat.Properties.n<1+n c ∷ [] ; up = Data.Nat.Properties.n≤1+n c }

    -- ★ a word op's step: the contract's answer, the memory as it was
    op-run : ∀ (s : Sig) (x : MV ⌜ sdom s ⌝) {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → cmpOf s ≡ nothing → pureW s ≡ true
           → ∀ frm bl k st (e : Env) m as rs {ws} → gets e as ≡ just ws → (∀ {rd} → VW rd x ws) → LocState.halted (Mem.loc m) ≡ false
           → Σ (List W) λ wy → (stepsS Pv 1 (vstate frm bl (vop s as rs ⨾ k) e m st) ≡ vstate frm bl k (sets e rs wy) m st)
               × (∀ {rd} → VW rd (mvF (scod s) y₀) wy) × Tr 1 (vstate frm bl (vop s as rs ⨾ k) e m st)
    op-run s x {y₀} eo ec pw frm bl k st e m as rs {ws} g vx h =
      wAns s ws ∷ [] , EQ , OpOut.o-val O′ , tr-1 {vstate frm bl (vop s as rs ⨾ k) e m st} (λ _ → res-at (vstate frm bl (vop s as rs ⨾ k) e m st) {vop s as rs} {k} refl resO)
      where
        Cn : ∀ fs → LocState.ev-log (FlatState.floc fs) ≡ LocState.ev-log (Mem.loc m)
           → OpValN (inMem (SigOpInfo.conB (Sig.info s))) s x (mvF (scod s) y₀) [] fs
        Cn fs _ = subst (λ mo → OpValM s mo x (mvF (scod s) y₀) [] fs) ec (oV {s} {x} eo fs)
        R = op-resW s ws m h vx Cn pw
        d = proj₂ R pw
        vr : ∀ K → vopRun s ws K m ≡ (wAns s ws ∷ [] , m)
        vr K = trans (cong (λ b → if b then wordRun s ws m else opRun s ws K m) pw) (cong (λ b → wAns s ws ∷ [] , (if b then m else faultM m)) d)
        O′ : OpOut s (mvF (scod s) y₀) [] m (wAns s ws ∷ [] , m)
        O′ = subst (OpOut s (mvF (scod s) y₀) [] m) (vr (wsz ⌜ scod s ⌝)) (op-runW s ws m h vx Cn pw d)
        EQ : stepsS Pv 1 (vstate frm bl (vop s as rs ⨾ k) e m st) ≡ vstate frm bl k (sets e rs (wAns s ws ∷ [])) m st
        EQ = trans (step-run refl h)
                   (trans (cong (λ z → let q = maybe′ (λ ws′ → let r = vopRun s ws′ (length rs) m in sets e rs (proj₁ r) , proj₂ r) (e , faultM m) z
                                       in vstate frm bl k (proj₁ q) (proj₂ q) st) g)
                          (cong (λ r → vstate frm bl k (sets e rs (proj₁ r)) (proj₂ r) st) (vr (length rs))))
        resO : Once.LinCore.VCode.Trace.Residue.VR.ResOp fmt {FS} ldConst fr Pv s as e m
        resO {ws′} g′ = subst (λ z → Once.LinCore.VCode.Trace.Residue.VR.AnsExV fmt {FS} ldConst fr Pv s z m
                                       × (pureW s ≡ true → Once.LinCore.VCode.Trace.Residue.VR.RegInV fmt {FS} ldConst fr Pv s z))
                                  (Data.Maybe.Properties.just-injective (trans (sym g) g′)) R

    -- ★ two stretches, one after the other
    pairX : ∀ {frm bl k st e₀ m c A B} {va : MV A} {vb : MV B} {isa rsa ca isb rsb cb}
          → (Oa : XOut frm bl (seqI isb k) st e₀ m c va isa rsa ca)
          → XOut frm bl k st (XOut.e′ Oa) (XOut.m′ Oa) ca vb isb rsb cb
          → XOut frm bl k st e₀ m c (mpair va vb) (isa ++ isb) (rsa ++ rsb) cb
    pairX {frm} {bl} {k} {st} {e₀} {m} {isa = isa} {rsa} {isb = isb} {rsb} Oa Ob = record
      { N = XOut.N Oa + XOut.N Ob ; e′ = XOut.e′ Ob ; m′ = XOut.m′ Ob
      ; run = trans (cong (λ cd → stepsS Pv (XOut.N Oa + XOut.N Ob) (vstate frm bl cd e₀ m st)) (seqI-++ isa isb k))
                (trans (steps-+ (XOut.N Oa) (XOut.N Ob) _) (trans (cong (stepsS Pv (XOut.N Ob)) (XOut.run Oa)) (XOut.run Ob)))
      ; ws = XOut.ws Oa ++ XOut.ws Ob
      ; get = gets-++ (XOut.e′ Ob) rsa rsb
                (trans (gets-cong (XOut.e′ Oa) (XOut.e′ Ob) rsa (Data.List.Relation.Unary.All.map (λ {x} lt → XOut.keep Ob x lt) (XOut.rsB Oa))) (XOut.get Oa))
                (XOut.get Ob)
      ; val = vpair (XOut.val Oa) (XOut.val Ob)
      ; keep = λ x lt → trans (XOut.keep Ob x (Data.Nat.Properties.<-≤-trans lt (XOut.up Oa))) (XOut.keep Oa x lt)
      ; kept = kept-trans (XOut.kept Oa) (XOut.kept Ob) ; stk = λ f j → trans (XOut.stk Ob f j) (XOut.stk Oa f j)
      ; tr = subst (λ cd → Tr (XOut.N Oa + XOut.N Ob) (vstate frm bl cd e₀ m st)) (sym (seqI-++ isa isb k))
               (tr-+ (XOut.tr Oa) (subst (Tr (XOut.N Ob)) (sym (XOut.run Oa)) (XOut.tr Ob)))
      ; rsB = all-++ (all-up (XOut.rsB Oa) (XOut.up Ob)) (XOut.rsB Ob)
      ; up = Data.Nat.Properties.≤-trans (XOut.up Oa) (XOut.up Ob) }

    -- (H6) ★ a compare block's run over plain variables: the block's sigop, then its truth (`opCode`'s compare branch,
    -- as Sim.Step.Op.cmpB, at the contract `oV`)
    cmp-run : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) (x : MV ⌜ sdom s ⌝) {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀
            → cmpOf s ≡ just o → pureW (opSig s (just o)) ≡ true
            → ∀ frm bl k st (e : Env) m as c {ws} → gets e as ≡ just ws → (∀ {rd} → VW rd x ws) → LocState.halted (Mem.loc m) ≡ false
            → Σ (List W) λ w1 → Σ W λ wn → Σ Mem λ m₂ →
                (stepsS Pv 2 (vstate frm bl (vop (opSig s (just o)) as (c ∷ []) ⨾ vnz (suc c) c ⨾ k) e m st)
                   ≡ vstate frm bl k (set (sets e (c ∷ []) w1) (suc c) wn) m₂ st)
              × (∀ {rd} → VW rd (mvF (scod s) y₀) (wn ∷ [])) × Kept m m₂
              × (∀ f j → LocState.stackMem (Mem.loc m₂) f j ≡ LocState.stackMem (Mem.loc m) f j)
              × Tr 2 (vstate frm bl (vop (opSig s (just o)) as (c ∷ []) ⨾ vnz (suc c) c ⨾ k) e m st)
              × (Σ (Registers FS) λ rg → (Mem.loc m₂ ≡ record (Mem.loc m) { regs = rg }) × (Mem.alloc m₂ ≡ Mem.alloc m))
    cmp-run s o x {y₀} eo ec pw frm bl k st e m as c {ws} g vx h =
      proj₁ q , wn , m₂ , EQ , CmpOut.c-val Q , KP , (λ f j → cong (λ M → LocState.stackMem (Mem.loc M) f j) (cong proj₂ vr)) , T2
      , rg₂ , cong (λ M → record (Mem.loc M) { regs = rg₂ }) (cong proj₂ vr) , cong Mem.alloc (cong proj₂ vr)
      where
        s′ = opSig s (just o)
        C : ∀ fs → LocState.ev-log (FlatState.floc fs) ≡ LocState.ev-log (Mem.loc m) → OpValM s (just o) x (mvF (scod s) y₀) [] fs
        C fs _ = subst (λ mo → OpValM s mo x (mvF (scod s) y₀) [] fs) ec (oV {s} {x} eo fs)
        R = cmp-resW s o ws m h vx C
        Q = cmp-runW s o ws m h vx C pw (proj₂ R pw)
        vr : vopRun s′ ws 1 m ≡ (wAns s′ ws ∷ [] , m)
        vr = trans (cong (λ b → if b then wordRun s′ ws m else opRun s′ ws 1 m) pw) (cong (λ b → wAns s′ ws ∷ [] , (if b then m else faultM m)) (proj₂ R pw))
        q  = vopRun s′ ws 1 m
        m₁ = proj₂ q
        w₁ = SV-Lit {FS} fits-int (CmpOut.c-k Q)
        wn = sv-nz w₁
        g₁ : sets e (c ∷ []) (proj₁ q) c ≡ just w₁
        g₁ = trans (cong (λ ws′ → sets e (c ∷ []) ws′ c) (CmpOut.c-wd Q)) (set-hit e c w₁)
        rg₂ = writeReg (writeReg (LocState.regs (Mem.loc m₁)) Output w₁) Output wn
        m₂ = mem (record (Mem.loc m₁) { regs = rg₂ }) (Mem.alloc m₁)
        EQ = trans (cmp-steps frm bl k st s′ as c e m g h g₁ (CmpOut.c-hlt Q))
                   (cong (λ M → vstate frm bl k (set (sets e (c ∷ []) (proj₁ q)) (suc c) (outOf M)) M st) (nz-lit (CmpOut.c-k Q) m₁ (CmpOut.c-wrd Q)))
        KP : Kept m m₂
        KP = subst (λ M → Kept m (mem (record (Mem.loc M) { regs = writeReg (writeReg (LocState.regs (Mem.loc M)) Output w₁) Output wn }) (Mem.alloc M)))
                   (sym (cong proj₂ vr)) (kept-reg m (writeReg (writeReg (LocState.regs (Mem.loc m)) Output w₁) Output wn) h)
        σx = vstate frm bl (vop s′ as (c ∷ []) ⨾ vnz (suc c) c ⨾ k) e m st
        resO : ResOp s′ as e m
        resO {ws′} g′ = subst (λ z → AnsExV s′ z m × (pureW s′ ≡ true → RegInV s′ z)) (Data.Maybe.Properties.just-injective (trans (sym g) g′)) R
        cd₁ : VState.code (stepS Pv σx) ≡ vnz (suc c) c ⨾ k
        cd₁ = cong VState.code (op-step frm bl (vnz (suc c) c ⨾ k) st s′ as (c ∷ []) e m g h)
        T2 : Tr 2 σx
        T2 = tr-step {1} {σx} (λ _ → res-at σx {vop s′ as (c ∷ [])} {vnz (suc c) c ⨾ k} refl resO)
               (tr-step {0} {stepS Pv σx} (λ _ → res-at (stepS Pv σx) cd₁ tt) (tr-0 {stepS Pv (stepS Pv σx)}))

    -- (H6) ★ a stretch, then another whose value and names stand for the whole
    thenX : ∀ {frm bl k st e₀ m c A B} {va : MV A} {vb : MV B} {isa rsa ca isb rsb cb}
          → (Oa : XOut frm bl (seqI isb k) st e₀ m c va isa rsa ca)
          → XOut frm bl k st (XOut.e′ Oa) (XOut.m′ Oa) ca vb isb rsb cb
          → XOut frm bl k st e₀ m c vb (isa ++ isb) rsb cb
    thenX {frm} {bl} {k} {st} {e₀} {m} {isa = isa} {isb = isb} Oa Ob = record
      { N = XOut.N Oa + XOut.N Ob ; e′ = XOut.e′ Ob ; m′ = XOut.m′ Ob
      ; run = trans (cong (λ cd → stepsS Pv (XOut.N Oa + XOut.N Ob) (vstate frm bl cd e₀ m st)) (seqI-++ isa isb k))
                (trans (steps-+ (XOut.N Oa) (XOut.N Ob) _) (trans (cong (stepsS Pv (XOut.N Ob)) (XOut.run Oa)) (XOut.run Ob)))
      ; ws = XOut.ws Ob ; get = XOut.get Ob ; val = XOut.val Ob
      ; keep = λ x lt → trans (XOut.keep Ob x (Data.Nat.Properties.<-≤-trans lt (XOut.up Oa))) (XOut.keep Oa x lt)
      ; kept = kept-trans (XOut.kept Oa) (XOut.kept Ob) ; stk = λ f j → trans (XOut.stk Ob f j) (XOut.stk Oa f j)
      ; tr = subst (λ cd → Tr (XOut.N Oa + XOut.N Ob) (vstate frm bl cd e₀ m st)) (sym (seqI-++ isa isb k))
               (tr-+ (XOut.tr Oa) (subst (Tr (XOut.N Ob)) (sym (XOut.run Oa)) (XOut.tr Ob)))
      ; rsB = XOut.rsB Ob
      ; up = Data.Nat.Properties.≤-trans (XOut.up Oa) (XOut.up Ob) }

    -- ★ an op as a stretch of its own, over plain variables
    opT : ∀ (s : Sig) (x : MV ⌜ sdom s ⌝) {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → cmpOf s ≡ nothing → pureW s ≡ true → isW (scod s) ≡ true
        → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
        → ∀ frm bl k st (e : Env) m as c {ws} → gets e as ≡ just ws → (∀ {rd} → VW rd x ws) → LocState.halted (Mem.loc m) ≡ false
        → XOut frm bl k st e m c w (vop s as (proj₁ (freshV (wsz ⌜ scod s ⌝) c)) ∷ []) (proj₁ (freshV (wsz ⌜ scod s ⌝) c)) (proj₂ (freshV (wsz ⌜ scod s ⌝) c))
    opT s x eo ec pw pws eB ew frm bl k st e m as c g vx h = record
      { N = 1 ; e′ = sets e rr wy ; m′ = m
      ; run = proj₁ (proj₂ O1)
      ; ws = wy
      ; get = gets-sets-fresh e K c wy (vw-len (proj₁ (proj₂ (proj₂ O1)) {rd = λ _ → nothing}))
      ; val = res-w (scod s) eB pws ew (proj₁ (proj₂ (proj₂ O1)))
      ; keep = λ z lt → sets-miss e rr wy z (ne-ge rr (freshV-ge K c) lt)
      ; kept = kept-refl m h ; stk = λ _ _ → refl
      ; tr = proj₂ (proj₂ (proj₂ O1))
      ; rsB = freshV-below K c
      ; up = subst (c ≤_) (sym (freshV-end K c)) (Data.Nat.Properties.m≤n+m c K) }
      where
        K  = wsz ⌜ scod s ⌝
        rr = proj₁ (freshV K c)
        O1 = op-run s x eo ec pw frm bl k st e m as rr g vx h
        wy = proj₁ O1

    -- ★ an op after its operands' stretch
    opX : ∀ {frm bl k st e₀ m c} (s : Sig) {x : MV ⌜ sdom s ⌝} {isx rsx cx}
        → XOut frm bl (vop s rsx (proj₁ (freshV (wsz ⌜ scod s ⌝) cx)) ⨾ k) st e₀ m c x isx rsx cx
        → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → cmpOf s ≡ nothing → pureW s ≡ true → isW (scod s) ≡ true
        → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
        → XOut frm bl k st e₀ m c w (isx ++ vop s rsx (proj₁ (freshV (wsz ⌜ scod s ⌝) cx)) ∷ [])
               (proj₁ (freshV (wsz ⌜ scod s ⌝) cx)) (proj₂ (freshV (wsz ⌜ scod s ⌝) cx))
    opX {frm} {bl} {k} {st} s {x} {rsx = rsx} {cx} Ox eo ec pw pws eB ew =
      thenX Ox (opT s x eo ec pw pws eB ew frm bl k st (XOut.e′ Ox) (XOut.m′ Ox) rsx cx (XOut.get Ox) (XOut.val Ox) (hlt-of (XOut.kept Ox)))

    -- (H6) ★ the compare block as a stretch of its own, over plain variables
    cmpT : ∀ (s : Sig) (o : CmpAt (Sig.sA s)) (x : MV ⌜ sdom s ⌝) {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀
         → cmpOf s ≡ just o → pureW (opSig s (just o)) ≡ true
         → ∀ {B} {w : MV B} → (∀ {rd ws} → VW rd (mvF (scod s) y₀) ws → VW rd w ws)
         → ∀ frm bl k st (e : Env) m as c {ws} → gets e as ≡ just ws → (∀ {rd} → VW rd x ws) → LocState.halted (Mem.loc m) ≡ false
         → XOut frm bl k st e m c w (vop (opSig s (just o)) as (c ∷ []) ∷ vnz (suc c) c ∷ []) (suc c ∷ []) (suc (suc c))
    cmpT s o x eo ec pw fv frm bl k st e m as c g vx h = record
      { N = 2 ; e′ = set e₁ (suc c) wn ; m′ = proj₁ (proj₂ (proj₂ O2))
      ; run = proj₁ P
      ; ws = wn ∷ [] ; get = gets-1 (set e₁ (suc c) wn) (suc c) (set-hit e₁ (suc c) wn) ; val = fv (proj₁ (proj₂ P))
      ; keep = λ z lt → trans (set-miss e₁ (suc c) wn z (λ eq → Data.Nat.Properties.<-irrefl eq (Data.Nat.Properties.<-trans lt (Data.Nat.Properties.n<1+n c))))
                         (sets-miss e (c ∷ []) w1 z (ne-ge (c ∷ []) (Data.Nat.Properties.≤-refl ∷ []) lt))
      ; kept = proj₁ (proj₂ (proj₂ P))
      ; stk = proj₁ (proj₂ (proj₂ (proj₂ P)))
      ; tr = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ P))))
      ; rsB = Data.Nat.Properties.n<1+n (suc c) ∷ []
      ; up = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n c) (Data.Nat.Properties.n≤1+n (suc c)) }
      where
        O2 = cmp-run s o x eo ec pw frm bl k st e m as c g vx h
        w1 = proj₁ O2
        wn = proj₁ (proj₂ O2)
        P  = proj₂ (proj₂ (proj₂ O2))
        e₁ = sets e (c ∷ []) w1

    -- (H6) ★ a comparison after its operands' stretch
    cmpX : ∀ {frm bl k st e₀ m c} (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {isx rsx cx}
         → XOut frm bl (vop (opSig s (just o)) rsx (cx ∷ []) ⨾ vnz (suc cx) cx ⨾ k) st e₀ m c x isx rsx cx
         → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → cmpOf s ≡ just o → pureW (opSig s (just o)) ≡ true
         → ∀ {B} {w : MV B} → (∀ {rd ws} → VW rd (mvF (scod s) y₀) ws → VW rd w ws)
         → XOut frm bl k st e₀ m c w (isx ++ vop (opSig s (just o)) rsx (cx ∷ []) ∷ vnz (suc cx) cx ∷ []) (suc cx ∷ []) (suc (suc cx))
    cmpX {frm} {bl} {k} {st} s o {x} {rsx = rsx} {cx} Ox eo ec pw fv =
      thenX Ox (cmpT s o x eo ec pw fv frm bl k st (XOut.e′ Ox) (XOut.m′ Ox) rsx cx (XOut.get Ox) (XOut.val Ox) (hlt-of (XOut.kept Ox)))

    just-out : ∀ {frm bl k st e₀ m c A} {v : MV A} {is rs c′ is′ rs′ c″} → just (is′ , rs′ , c″) ≡ just (is , rs , c′)
             → XOut frm bl k st e₀ m c v is′ rs′ c″ → XOut frm bl k st e₀ m c v is rs c′
    just-out refl O = O

    reval : ∀ {frm bl k st e₀ m c A A′} {v : MV A} {v′ : MV A′} {is rs c′} (O : XOut frm bl k st e₀ m c v is rs c′)
          → (∀ {rd} → VW rd v (XOut.ws O) → VW rd v′ (XOut.ws O)) → XOut frm bl k st e₀ m c v′ is rs c′
    reval O f = record
      { N = XOut.N O ; e′ = XOut.e′ O ; m′ = XOut.m′ O ; run = XOut.run O ; ws = XOut.ws O ; get = XOut.get O
      ; val = f (XOut.val O) ; keep = XOut.keep O ; kept = XOut.kept O ; stk = XOut.stk O ; tr = XOut.tr O ; rsB = XOut.rsB O ; up = XOut.up O }

    -- (H6) a test: the comparison's code — its operands' (by the run handed in), then the compare block and its truth
    RunX : SV → ∀ {A} → MV A → (ℕ → Maybe ℕ) → ℕ → ∀ frm bl st → Env → Mem → Set
    RunX sx x en c frm bl st e₀ m = ∀ {isx rsx cx} → svCE sx en c ≡ just (isx , rsx , cx) → ∀ k′ → XOut frm bl k′ st e₀ m c x isx rsx cx

    cmpQ : ∀ s {sx} {x : MV ⌜ sdom s ⌝} → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → testS s ≡ true
         → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
         → ∀ en c {is rs c′} → svOp s (svCL s sx en c) ≡ just (is , rs , c′)
         → ∀ {e₀} frm bl k st m → RunX sx x en c frm bl st e₀ m
         → XOut frm bl k st e₀ m c w is rs c′
    cmpQ s {sx} {x} eo ts eB ew en c q frm bl k st m rx = by (clv s sx) q
      where
        T = testV s ts
        o = TestV.o T
        by : CLv s sx → svOp s (svCL s sx en c) ≡ just _ → XOut frm bl k st _ m c _ _ _ _
        by (cl-sw l b hsw) _ = ⊥-elim (t≢f (trans (sym hsw) (TestV.nsw T)))
        by (cl-no hc) q′ = byX (svCE sx en c) refl (trans (cong (svOp s) (sym (hc en c))) q′)
          where
            byX : ∀ rx′ → svCE sx en c ≡ rx′ → svOp s rx′ ≡ just _ → XOut frm bl k st _ m c _ _ _ _
            byX nothing _ ()
            byX (just (isx , rsx , cx)) eqx q″ =
              just-out (trans (sym (cong (λ mo → svOpC (opCode s rsx cx mo) isx) (TestV.ec T))) q″)
                (cmpX s o (rx eqx (vop (opSig s (just o)) rsx (cx ∷ []) ⨾ vnz (suc cx) cx ⨾ k)) eo (TestV.ec T) (TestV.pw T) (TestV.fv T eB ew))

    module _ (ss : Syms) where
      -- ★★ THE EXPRESSION'S RUN
      xrun : ∀ {e A} {v : MV A} → Mt (σS ss) e A v → ∀ en c {is rs c′} → svCE e en c ≡ just (is , rs , c′) → plainE e ≡ true
           → ∀ {e₀} → EnvS ss en e₀ → BelowE en c → ∀ frm bl k st m → LocState.halted (Mem.loc m) ≡ false
           → XOut frm bl k st e₀ m c v is rs c′

      -- (the swapped op: its operands' derivation at a variable type, so that its pair is matched)
      swC : ∀ s {bl} (l : Lit bl) b → (isAdd s ∨ isMul s) ≡ true → ∀ {D} {xD : MV D} {x : MV ⌜ sdom s ⌝} (eD : ⌜ sdom s ⌝ ≡ D)
          → subst MV eD x ≡ xD → Mt (σS ss) (sv-pair (sv-lit l) b) D xD
          → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → plainS s ≡ true → plainE b ≡ true
          → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
          → ∀ en c {is rs c′} → svOp s (svC2 (svCE b en c) (sv-lit l) en) ≡ just (is , rs , c′)
          → ∀ {e₀} → EnvS ss en e₀ → BelowE en c → ∀ frm bl k st m → LocState.halted (Mem.loc m) ≡ false
          → XOut frm bl k st e₀ m c w is rs c′

      -- (the plain op: its operands' code is theirs)
      opP : ∀ s {sx} {x : MV ⌜ sdom s ⌝} → Mt (σS ss) sx ⌜ sdom s ⌝ x
          → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → plainS s ≡ true → plainE sx ≡ true
          → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
          → ∀ en c {is rs c′} → ∀ rx → svCE sx en c ≡ rx → svOp s rx ≡ just (is , rs , c′)
          → ∀ {e₀} → EnvS ss en e₀ → BelowE en c → ∀ frm bl k st m → LocState.halted (Mem.loc m) ≡ false
          → XOut frm bl k st e₀ m c w is rs c′

      -- (a pair: its first's code, then its second's)
      pairC : ∀ {a b A B} {va : MV A} {vb : MV B} → Mt (σS ss) a A va → Mt (σS ss) b B vb
            → ∀ en c {is rs c′} → ∀ ra → svCE a en c ≡ ra → svC2 ra b en ≡ just (is , rs , c′) → plainE a ≡ true → plainE b ≡ true
            → ∀ {e₀} → EnvS ss en e₀ → BelowE en c → ∀ frm bl k st m → LocState.halted (Mem.loc m) ≡ false
            → XOut frm bl k st e₀ m c (mpair va vb) is rs c′

      pairB : ∀ {a b A B} {va : MV A} {vb : MV B} → Mt (σS ss) a A va → Mt (σS ss) b B vb
            → ∀ en c {isa rsa ca is rs c′} → svCE a en c ≡ just (isa , rsa , ca) → ∀ rb → svCE b en ca ≡ rb
            → svCat isa rsa rb ≡ just (is , rs , c′) → plainE a ≡ true → plainE b ≡ true
            → ∀ {e₀} → EnvS ss en e₀ → BelowE en c → ∀ frm bl k st m → LocState.halted (Mem.loc m) ≡ false
            → XOut frm bl k st e₀ m c (mpair va vb) is rs c′

      -- (a symbol: its name)
      varC : ∀ {k A} {v : MV A} → σS₀ ss k A (er v) → ∀ en c {is rs c′} → ∀ mx → en k ≡ mx → svVar mx c ≡ just (is , rs , c′)
           → ∀ {e₀} → EnvS ss en e₀ → BelowE en c → ∀ frm bl kc st m → LocState.halted (Mem.loc m) ≡ false
           → XOut frm bl kc st e₀ m c v is rs c′

      xrun m-unit en c refl _ es be frm bl k st m h = record
        { N = 0 ; e′ = _ ; m′ = m ; run = refl ; ws = [] ; get = refl ; val = vone ; keep = λ _ _ → refl ; kept = kept-refl m h ; stk = λ _ _ → refl
        ; tr = tr-0 ; rsB = [] ; up = Data.Nat.Properties.≤-refl }
      xrun (m-pair {a = a} ma mb) en c q pl es be frm bl k st m h =
        pairC ma mb en c _ refl q (∧₁ (plainE a) pl) (∧₂ (plainE a) pl) es be frm bl k st m h
      xrun (m-var {k = kv} sv) en c q _ es be frm bl k st m h = varC sv en c (en kv) refl q es be frm bl k st m h
      xrun (m-lit {z = z}) en c refl _ es be frm bl k st m h = lit-run frm bl k st _ m c z h
      xrun (m-op {s = s} {sx = sx} eB mt eo ew) en c q pl es be frm bl k st m h = byT (plainS s) refl
        where
          pt = ∧₁ (plainS s ∨ testS s) pl
          px = ∧₂ (plainS s ∨ testS s) pl
          byT : ∀ b → plainS s ≡ b → XOut frm bl k st _ m c _ _ _ _
          byT false eP = cmpQ s {sx} eo (∨-r (plainS s) eP pt) eB ew en c q frm bl k st m (λ eqx k′ → xrun mt en c eqx px es be frm bl k′ st m h)
          byT true  ps = by (clv s sx) q
           where
            by : CLv s sx → svOp s (svCL s sx en c) ≡ just _ → XOut frm bl k st _ m c _ _ _ _
            by (cl-no hc)       q′ = opP s mt eo ps px eB ew en c (svCE sx en c) refl (trans (cong (svOp s) (sym (hc en c))) q′) es be frm bl k st m h
            by (cl-sw l b hsw)  q′ = swC s l b hsw refl refl mt eo ps px eB ew en c
                                        (trans (cong (λ t → svOp s (if t then svC2 (svCE b en c) (sv-lit l) en else svC2 (svCE (sv-lit l) en c) b en)) (sym hsw)) q′)
                                        es be frm bl k st m h
      xrun (m-inl _)   en c () _ es be frm bl k st m h
      xrun (m-inr _)   en c () _ es be frm bl k st m h
      xrun m-hidden    en c () _ es be frm bl k st m h
      xrun (m-app _ _ _)    en c () _ es be frm bl k st m h
      xrun (m-lam1 _)  en c () _ es be frm bl k st m h
      xrun (m-lamω _)  en c () _ es be frm bl k st m h
      xrun (m-lamωᶜ _) en c () _ es be frm bl k st m h
      xrun (m-ct _)    en c () _ es be frm bl k st m h
      xrun (m-in _)    en c () _ es be frm bl k st m h
      xrun (m-condˡ _ _) en c () _ es be frm bl k st m h
      xrun (m-condʳ _ _) en c () _ es be frm bl k st m h

      pairC ma mb en c nothing _ () pa pb es be frm bl k st m h
      pairC {b = b} ma mb en c (just (isa , rsa , ca)) eqa q pa pb es be frm bl k st m h =
        pairB ma mb en c eqa (svCE b en ca) refl q pa pb es be frm bl k st m h

      pairB ma mb en c eqa nothing _ () pa pb es be frm bl k st m h
      pairB ma mb en c {isa} {rsa} {ca} eqa (just (isb , rsb , cb)) eqb refl pa pb {e₀} es be frm bl k st m h =
        pairX Oa (xrun mb en ca eqb pb es′ be′ frm bl k st (XOut.m′ Oa) (hlt-of (XOut.kept Oa)))
        where
          Oa = xrun ma en c eqa pa es be frm bl (seqI isb k) st m h
          es′ : EnvS ss en (XOut.e′ Oa)
          es′ mb′ ek = trans (XOut.keep Oa _ (be ek)) (es mb′ ek)
          be′ : BelowE en ca
          be′ ek = Data.Nat.Properties.<-≤-trans (be ek) (XOut.up Oa)

      varC sv en c nothing  _  () es be frm bl kc st m h
      varC (_ , (b , hv) , mb′ , at) en c (just x) ek refl {e₀} es be frm bl kc st m h = record
        { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; ws = wordOf hv ∷ [] ; get = gets-1 e₀ x (es mb′ ek) ; val = varW at
        ; keep = λ _ _ → refl ; kept = kept-refl m h ; stk = λ _ _ → refl ; tr = tr-0 ; rsB = be ek ∷ [] ; up = Data.Nat.Properties.≤-refl }

      opP s mt eo ps px eB ew en c nothing _ () es be frm bl k st m h
      opP s {x = x} mt eo ps px eB ew en c (just (isx , rsx , cx)) eqx q es be frm bl k st m h =
        just-out (trans (sym (cong (λ mo → svOpC (opCode s rsx cx mo) isx) ec)) q)
          (opX s (xrun mt en c eqx px es be frm bl (vop s rsx (proj₁ (freshV (wsz ⌜ scod s ⌝) cx)) ⨾ k) st m h) eo ec pw pws eB ew)
        where
          ec  = isn (cmpOf s) (∧₁ _ ps)
          pw  = ∧₁ (pureW s) (∧₂ (is-nothing (cmpOf s)) ps)
          pws = ∧₂ (pureW s) (∧₂ (is-nothing (cmpOf s)) ps)

      swC s l b hsw eD ex (m-pair m-lit mb) eo ps pb eB ew en c q es be frm bl k st m h = byB (svCE b en c) refl q
        where
          ec  = isn (cmpOf s) (∧₁ _ ps)
          pw  = ∧₁ (pureW s) (∧₂ (is-nothing (cmpOf s)) ps)
          pws = ∧₂ (pureW s) (∧₂ (is-nothing (cmpOf s)) ps)
          SW  = swapOp s hsw l eD ex eo
          byB : ∀ rb → svCE b en c ≡ rb → svOp s (svC2 rb (sv-lit l) en) ≡ just _ → XOut frm bl k st _ m c _ _ _ _
          byB nothing _ ()
          byB (just (isb , rsb , cb)) eqb q′ =
            just-out (trans (sym (cong (λ mo → svOpC (opCode s (rsb ++ cb ∷ []) (suc cb) mo) (isb ++ vlit cb l ∷ [])) ec)) q′)
              (opX s (reval P (proj₂ (proj₂ SW))) (proj₁ (proj₂ SW)) ec pw pws eB ew)
            where
              kop = vop s (rsb ++ cb ∷ []) (proj₁ (freshV (wsz ⌜ scod s ⌝) (suc cb))) ⨾ k
              Ob  = xrun mb en c eqb pb es be frm bl (seqI (vlit cb l ∷ []) kop) st m h
              P   = pairX Ob (lit-run frm bl kop st (XOut.e′ Ob) (XOut.m′ Ob) cb l (hlt-of (XOut.kept Ob)))
