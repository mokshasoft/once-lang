-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Absorbed — plan 0.159 C12.4 (2026-12-17): ★ THE OP A LITERAL BEFORE IT IS PART OF.
--
-- The allocator keeps the names live across an op above what its call may change, unless the op is computed in line
-- (`Emit.quiet`). An op is in line by itself, or with the literal before it as an operand; the two are then one step,
-- and no step starts between them (`Own`). So an op that a step starts with and that is called is not in line
-- (`not-quiet`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Emit.Absorbed (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; suc; _≤_; s≤s; _<ᵇ_; _≤ᵇ_; _≡ᵇ_)
import Data.Nat.Properties as NP
open import Data.Bool using (Bool; true; false; _∧_; _∨_; T; not; if_then_else_)
open import Data.Integer using (+_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (EntryId)
open import Once.SigOp.Info using (effect; module SigOpInfo)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit; int)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt using (VCode; VIns; _⨾_; vop; vlit)
open import Once.LinCore.VCode.Emit.RegisterResidue fmt {FS} using (Inst; module Inst)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Check.QuietOps
import Once.Spec.Name
import Once.LinCore.VCode.Emit.View

module Ops (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (quiet; quietL; placed; slots; regSig; regSigL; litAt; countN; brNext; pureE; wordsB; regK; kind; module InFun)
  open Once.LinCore.VCode.Check.QuietOps.Regs fmt ldConst k ro H using (opOf; absorbed; after-none; OpV; an-op; no-op; opV; LitV; a-lit; no-lit; litV)

  private
    ∧t : ∀ a {b} → (a ∧ b) ≡ true → (a ≡ true) × (b ≡ true)
    ∧t true e = refl , e

    no : ∀ {A : Set} {b} → b ≡ true → b ≡ false → A
    no refl ()

    ite-t : ∀ {A : Set} {b} {x y : A} → b ≡ true → (if b then x else y) ≡ x
    ite-t refl = refl

    suc≤ : ∀ {n m} → suc n ≤ m → Σ ℕ λ m′ → m ≡ suc m′ × n ≤ m′
    suc≤ (s≤s {n = m′} le) = m′ , refl , le

  module At (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (I : Inst ro) where
    open InFun owner B fb col us using (opRegs; opAt; opLd; consR; inReg; gp; sl; okO; noMem; litsM; spillFor; spillRegs; Mem′; regO; atH)
    open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (seqI; litOk; lit-folds)

    private
      Ops⁺ : Maybe (AbstractTrace × List ROpnd) → Set
      Ops⁺ M = Σ (AbstractTrace × List ROpnd) λ oc → M ≡ just oc

      consR⁺ : ∀ r t {M} → Ops⁺ M → Ops⁺ (consR r t M)
      consR⁺ r t (oc , refl) = _ , refl

    -- ★ the operands found: no more in slots than the registers they may be loaded into (`reg`: the names that need none)
    ops-all : ∀ mf (reg : ℕ → Bool) → (∀ a o → mf a ≡ just o → okO o ≡ true) → (∀ a → mf a ≡ nothing → reg a ≡ true → inReg a ≡ true)
            → ∀ free as → slots reg as ≤ length free → Ops⁺ (opRegs mf free as)
    ops-all mf reg hk hn free []       le = _ , refl
    ops-all mf reg hk hn free (a ∷ as) le = at (mf a) refl (reg a) refl le
      where
        ld : ∀ src fs → suc (slots reg as) ≤ length fs → Ops⁺ (opLd mf src fs as)
        ld src (f ∷ fs) (s≤s le′) = consR⁺ (ro-reg f) (instr-load src f ∷ []) (ops-all mf reg hk hn fs as le′)
        one : ∀ b → (if b then 0 else 1) Data.Nat.+ slots reg as ≤ length free → slots reg as ≤ length free
        one true  l = l
        one false l = NP.≤-trans (NP.n≤1+n _) l
        at : ∀ o → mf a ≡ o → ∀ b → reg a ≡ b → (if b then 0 else 1) Data.Nat.+ slots reg as ≤ length free → Ops⁺ (opAt mf o a free as)
        at (just o) eo b     eb l =
          subst (λ z → Ops⁺ (InFun.opKn owner B fb col us mf z o free as)) (sym (hk a o eo)) (consR⁺ o [] (ops-all mf reg hk hn free as (one b l)))
        at nothing  eo true  eb l =
          subst (λ z → Ops⁺ (if z then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as))
                (sym (hn a eo eb)) (consR⁺ (ro-reg (gp a)) [] (ops-all mf reg hk hn free as l))
        at nothing  eo false eb l = go (inReg a)
          where
            go : ∀ z → Ops⁺ (if z then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as)
            go true  = consR⁺ (ro-reg (gp a)) [] (ops-all mf reg hk hn free as (one false l))
            go false = ld (s-word (p-slot (sl a))) free l

    -- `placed`: no more than the registers the op's code leaves, at the literals the emission sees
    spill-len : ∀ s as {lm lm′ : ℕ → Maybe ℕ} reg → (∀ i → lm i ≡ lm′ i) → placed reg s lm as ≡ true → slots reg as ≤ length (spillFor s lm′)
    spill-len s as {lm} {lm′} reg q e = go (RegOps.rkill ro (Sig.info s) lm) refl
      where
        go : ∀ b → RegOps.rkill ro (Sig.info s) lm ≡ b → slots reg as ≤ length (spillFor s lm′)
        go b eb = subst (λ z → slots reg as ≤ length (if z then [] else spillRegs)) (trans (sym eb) (Inst.rkill-ext I (Sig.info s) lm lm′ q))
                    (le b (subst (λ z → (slots reg as ≤ᵇ (if z then 0 else 2)) ≡ true) eb e))
          where
            le : ∀ b → (slots reg as ≤ᵇ (if b then 0 else 2)) ≡ true → slots reg as ≤ length (if b then [] else spillRegs)
            le true  q′ = NP.≤ᵇ⇒≤ (slots reg as) 0 (subst T (sym q′) tt)
            le false q′ = NP.≤ᵇ⇒≤ (slots reg as) 2 (subst T (sym q′) tt)

    noMem-lits : ∀ as i → nothing ≡ litsM noMem as i
    noMem-lits []       i                 = refl
    noMem-lits (a ∷ as) Data.Nat.zero     = refl
    noMem-lits (a ∷ as) (suc i)           = noMem-lits as i

    private
      sy : ∀ x y → (x ≡ᵇ y) ≡ (y ≡ᵇ x)
      sy Data.Nat.zero Data.Nat.zero = refl
      sy Data.Nat.zero (suc y)       = refl
      sy (suc x) Data.Nat.zero       = refl
      sy (suc x) (suc y)             = sy x y

    at-lits : ∀ d n as i → litAt d n as i ≡ litsM (atH d (ro-lit n)) as i
    at-lits d n []       i                 = refl
    at-lits d n (a ∷ as) (suc i)           = at-lits d n as i
    at-lits d n (a ∷ as) Data.Nat.zero     = go (d ≡ᵇ a)
      where
        go : ∀ b → (if b then just n else nothing) ≡ InFun.litO owner B fb col us (if b then just (ro-lit n) else nothing)
        go true  = refl
        go false = refl

    -- ★ an op in line by itself: its operands found
    own-ops : ∀ s as → placed inReg s (λ _ → nothing) as ≡ true → Ops⁺ (opRegs noMem (spillFor s (litsM noMem as)) as)
    own-ops s as e = ops-all noMem inReg (λ _ _ ()) (λ _ _ q → q) _ as (spill-len s as inReg (noMem-lits as) e)

    -- ★ an op in line with the literal before it: its operands found, the literal one of them
    lit-ops : ∀ d n s as → RegOps.imm-opnd ro ≡ true → regSigL s (litAt d n as) ≡ true
            → placed (λ a → (a ≡ᵇ d) ∨ inReg a) s (litAt d n as) as ≡ true → Ops⁺ (regO (atH d (ro-lit n)) s as)
    lit-ops d n s as im rg pl = proj₁ M , trans (ite-t rg′) (proj₂ M)
      where
        mf = atH d (ro-lit n)
        rg′ : regSigL s (litsM mf as) ≡ true
        rg′ = subst (λ z → ((RegOps.inline ro (Sig.info s) ∨ z) ∧ pureE (effect (Sig.info s)) ∧ wordsB (SigOpInfo.baseA (Sig.info s)) ∧ regK (kind (SigOpInfo.conB (Sig.info s)))) ≡ true)
                (Inst.inlL-ext I (Sig.info s) (litAt d n as) (litsM mf as) (at-lits d n as)) rg
        known : ∀ o b → (if b then just (ro-lit n) else nothing) ≡ just o → okO o ≡ true
        known _ true refl = im
        unknown : ∀ a b b′ → b ≡ b′ → (if b then just (ro-lit n) else nothing) ≡ nothing → (b′ ∨ inReg a) ≡ true → inReg a ≡ true
        unknown a false .false refl _ q = q
        M = ops-all mf (λ a → (a ≡ᵇ d) ∨ inReg a) (λ a o → known o (d ≡ᵇ a)) (λ a → unknown a (d ≡ᵇ a) (a ≡ᵇ d) (sy d a))
              (spillFor s (litsM mf as)) as (spill-len s as (λ a → (a ≡ᵇ d) ∨ inReg a) (at-lits d n as) pl)

    -- ★★ where a step starts after a literal, the literal is no part of the op that follows
    own-lit : ∀ d n s as r c → seqI (vlit {b = int} d (+ n)) (vop s as (r ∷ []) ⨾ c) ≡ true
            → quietL us inReg (just (vlit {b = int} d (+ n))) s as c ≡ false
    own-lit d n s as r c sq = go _ refl
      where
        all3 : ∀ {a b c} → a ≡ true → b ≡ true → c ≡ true → (a ∧ b ∧ c) ≡ true
        all3 refl refl refl = refl
        go : ∀ b → quietL us inReg (just (vlit {b = int} d (+ n))) s as c ≡ b → b ≡ false
        go false e = refl
        go true  e =
          let e₁ = ∧t (countN d us ≡ᵇ 1) e
              e₂ = ∧t (Once.LinCore.VCode.Compile.Alloc.memN fmt d as) (proj₂ e₁)
              e₃ = ∧t (n <ᵇ 2147483648) (proj₂ e₂)
              e₅ = ∧t (RegOps.imm-opnd ro) (proj₂ (∧t (not (brNext c)) (proj₂ e₃)))
              e₆ = ∧t (regSigL s (litAt d n as)) (proj₂ e₅)
          in no sq (lit-folds d n s as r c (all3 (proj₁ e₁) (proj₁ e₂) (proj₁ e₃)) (proj₂ (lit-ops d n s as (proj₁ e₅) (proj₁ e₆) (proj₂ e₆))))

    -- ★★ after any instruction a step has taken
    own-ins : ∀ i c → seqI i c ≡ true → absorbed us inReg (just i) c ≡ false
    own-ins i c sq = go (litV (just i)) refl
      where
        lit : ∀ d n c → OpV c → seqI (vlit {b = int} d (+ n)) c ≡ true → absorbed us inReg (just (vlit {b = int} d (+ n))) c ≡ false
        lit d n _ (an-op {s} {as} {r} {c}) q = own-lit d n s as r c q
        lit d n c (no-op _ none)           q =
          cong (maybe′ (λ o → quietL us inReg (just (vlit {b = int} d (+ n))) (proj₁ o) (proj₁ (proj₂ o)) (proj₂ (proj₂ o))) false) none
        go : ∀ {p} → LitV p → p ≡ just i → absorbed us inReg p c ≡ false
        go (a-lit {d} {n}) refl = lit d n c (opV c) sq
        go {p} (no-lit h)  e    = after-none us inReg p (h us inReg) c

  -- ★★ an op called, where a step starts: not in line
  not-quiet : ∀ us reg p s as rs c → quiet us reg nothing (vop s as rs ⨾ c) ≡ false → absorbed us reg p (vop s as rs ⨾ c) ≡ false
            → quiet us reg p (vop s as rs ⨾ c) ≡ false
  not-quiet us reg p s as []            c e a = refl
  not-quiet us reg p s as (r ∷ r′ ∷ rs) c e a = refl
  not-quiet us reg p s as (r ∷ [])      c e a = go _ e a
    where
      go : ∀ x {y} → (x ∨ false) ≡ false → y ≡ false → (x ∨ y) ≡ false
      go false _ q = q
