-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.View — plan 0.159: ★ THE EMISSION, SEEN ONCE. `Compile.Emit.codeC` emits an
-- instruction by its own code, or folds it and what follows into fewer instructions (`seqC`). `segV` says which,
-- for every instruction and rest of a code; what a proof needs to know of the folds it reads there:
--   * `v-seq`: the instruction's own code, then the rest's;
--   * `v-ld`, `v-im`: a load, or a literal, an operand of the register SigOp after it;
--   * `v-tag`: a comparison (with or without its literal) whose answer is kept as a tag, no 0/1 word between;
--   * `v-brk`: a comparison and the branch on it; `v-mem`: a word's load and the branch on it;
--   * `v-jmp`: a tag and the branch on it, one jump.
-- `Ind.codeI` is the induction over an emitted code: what holds of the six ways a code is put together holds of
-- it, so a fact of the image never names a fold.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Emit.View (fmt : TargetNum) where

open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_)
open import Data.Bool.Base using (Bool; true; false; _∧_; if_then_else_)
open import Data.Integer.Base using (+_; -[1+_])
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (EntryId; LabelId)
open import Once.CCC.Machine.SMCore
open import Once.Arith.CmpOp using (CmpOp)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN)
import Once.LinCore.VCode.Compile.Emit

module View (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
            (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; regSigL; inRegsN)
  open InFun owner B fb col us

  -- a branch on a condition
  brI : Cond → Bool → LabelId → AbstractInstr
  brI cd z ℓ = instr-ctrl (c-branch-reg cd z ℓ)

  -- the literal a fold takes: used once, by the SigOp, within an immediate
  litOk : ℕ → ℕ → List ℕ → Bool
  litOk d n as = once d ∧ memN d as ∧ (n <ᵇ 2147483648)

  -- the word a branch tests in memory
  memOk : ℕ → ℕ → ℕ → Bool
  memOk h t p = (h ≡ᵇ t) ∧ once h ∧ inReg p ∧ RegOps.mem-opnd ro

  -- the comparison a branch takes over
  cmpOk : ℕ → ℕ → ℕ → ℕ → Bool
  cmpOk a t a′ t′ = (a ≡ᵇ a′) ∧ (t ≡ᵇ t′) ∧ once a ∧ once t

  semOf : Sig → Maybe CmpOp
  semOf s = cmpOfE (SigOpInfo.sem (Sig.info s))

  -- ★ what a fold starts with: the SigOp, or a literal that is one of its operands (`mf`: the operands known)
  data Lead (s : Sig) (as rs : List ℕ) (c : VCode ℕ) : (ℕ → Mem′) → VIns ℕ → VCode ℕ → Set where
    l-none : Lead s as rs c noMem (vop s as rs) c
    l-lit  : ∀ {d n} → litOk d n as ≡ true → Lead s as rs c (atH d (ro-lit n)) (vlit {b = int} d (+ n)) (vop s as rs ⨾ c)

  -- the 0/1 word `a′` made the tag `t`; flipped (`true`) or not
  data TagI (t a′ : ℕ) : Bool → VIns ℕ → Set where
    t-nz : TagI t a′ false (vnz t a′)
    t-z  : TagI t a′ true  (vz t a′)

  -- a kept comparison's code
  tagT : Sig → List ℕ → ℕ → AbstractTrace → List ROpnd → AbstractTrace
  tagT s as t cc ars = vopReg s as (t ∷ []) (just (cc , ars)) ++ instr-reg-op (r-bit (gp t)) ∷ []

  data SegV : VIns ℕ → VCode ℕ → Set where
    v-seq : ∀ {i c} → (∀ ps nx m → codeC ps nx m (i ⨾ c) ≡ consT (insC i) (codeC ps nx m c)) → SegV i c
    v-ld  : ∀ {h p j s as r c cc ars} → fuse? h p s as ≡ true
          → opRegs (atH h (ro-at (gp p) j)) (spillFor s (litsM (atH h (ro-at (gp p) j)) as)) as ≡ just (cc , ars)
          → (∀ ps nx m → codeC ps nx m (vld h p j ⨾ vop s as (r ∷ []) ⨾ c) ≡ consT (vopReg s as (r ∷ []) (just (cc , ars))) (codeC ps nx m c))
          → SegV (vld h p j) (vop s as (r ∷ []) ⨾ c)
    v-im  : ∀ {d n s as r c cc ars} → litOk d n as ≡ true → regSigL s (litsM (atH d (ro-lit n)) as) ≡ true
          → opRegs (atH d (ro-lit n)) (spillFor s (litsM (atH d (ro-lit n)) as)) as ≡ just (cc , ars)
          → (∀ ps nx m → codeC ps nx m (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c)
                         ≡ consT (vopReg s as (r ∷ []) (just (cc , ars))) (codeC ps nx m c))
          → SegV (vlit {b = int} d (+ n)) (vop s as (r ∷ []) ⨾ c)
    v-tag : ∀ {mf s as a t a′ z T c i c₀ s′ cc ars} → Lead s as (a ∷ []) (T ⨾ c) mf i c₀ → TagI t a′ z T → tagS z s a t a′ ≡ just s′
          → regSigL s′ (litsM mf as) ≡ true → opRegs mf (spillFor s′ (litsM mf as)) as ≡ just (cc , ars)
          → (∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ consT (tagT s′ as t cc ars) (codeC ps nx m c))
          → SegV i c₀
    v-brk : ∀ {mf s as a t a′ t′ l₀ a₀ l₁ a₁ i c₀ o pre r x} → Lead s as (a ∷ []) (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) mf i c₀
          → cmpOk a t a′ t′ ≡ true → semOf s ≡ just o → opRegs mf spillRegs as ≡ just (pre , ro-reg r ∷ x ∷ [])
          → (∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ brtK nx m pre (brI (cd-cmp o r x)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁))
          → SegV i c₀
    v-mem : ∀ {h p j t l₀ a₀ l₁ a₁} → memOk h t p ≡ true
          → (∀ ps nx m → codeC ps nx m (vld h p j ⨾ brt t l₀ a₀ l₁ a₁)
                         ≡ brtK nx m [] (brI (cd-mem (gp p) j)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁))
          → SegV (vld h p j) (brt t l₀ a₀ l₁ a₁)
    v-jmp : ∀ {d n t l₀ a₀ l₁ a₁} → (d ≡ᵇ t) ≡ true
          → (∀ ps nx m → codeC ps nx m (vtag d n ⨾ brt t l₀ a₀ l₁ a₁) ≡ litC ps nx m d n (pickL n l₀ l₁) (pickL n a₀ a₁))
          → SegV (vtag d n) (brt t l₀ a₀ l₁ a₁)

  ----------------------------------------------------------------------
  -- which: the rest's first instruction decides
  ----------------------------------------------------------------------

  private
    Own : VIns ℕ → VCode ℕ → (ℕ → List ℕ) → ℕ → ℕ → AbstractTrace × ℕ
    Own i c ps nx m = consT (insC i) (codeC ps nx m c)

    -- a code no instruction folds into (each field: the emission's clause for it)
    record Apart (c : VCode ℕ) : Set where
      constructor ap
      field
        a-ld  : (λ ps nx m h p j → codeC ps nx m (vld h p j ⨾ c)) ≡ (λ ps nx m h p j → Own (vld h p j) c ps nx m)
        a-lit : (λ ps nx m d n → codeC ps nx m (vlit {b = int} d (+ n) ⨾ c)) ≡ (λ ps nx m d n → Own (vlit {b = int} d (+ n)) c ps nx m)
        a-op  : (λ ps nx m s as a → codeC ps nx m (vop s as (a ∷ []) ⨾ c)) ≡ (λ ps nx m s as a → Own (vop s as (a ∷ [])) c ps nx m)
        a-tag : (λ ps nx m d n → codeC ps nx m (vtag d n ⨾ c)) ≡ (λ ps nx m d n → Own (vtag d n) c ps nx m)
        a-im  : (λ ps nx m mf s as a → litM ps nx m mf s as (a ∷ []) c) ≡ (λ ps nx m mf s as a → regM ps nx m s as (a ∷ []) c (regO mf s as))

    data Next : VCode ℕ → Set where
      n-op : ∀ s as rs c → Next (vop s as rs ⨾ c)
      n-nz : ∀ t a c → Next (vnz t a ⨾ c)
      n-z  : ∀ t a c → Next (vz t a ⨾ c)
      n-br : ∀ t l₀ a₀ l₁ a₁ → Next (brt t l₀ a₀ l₁ a₁)
      n-ap : ∀ {c} → Apart c → Next c

    next : ∀ c → Next c
    next (vop s as rs ⨾ c)     = n-op s as rs c
    next (vnz t a ⨾ c)         = n-nz t a c
    next (vz t a ⨾ c)          = n-z t a c
    next (brt t l₀ a₀ l₁ a₁)   = n-br t l₀ a₀ l₁ a₁
    next (vmov d s ⨾ c)        = n-ap (ap refl refl refl refl refl)
    next (vld d p j ⨾ c)       = n-ap (ap refl refl refl refl refl)
    next (vst p j s ⨾ c)       = n-ap (ap refl refl refl refl refl)
    next (vaddr d p j ⨾ c)     = n-ap (ap refl refl refl refl refl)
    next (valloc d j ⨾ c)      = n-ap (ap refl refl refl refl refl)
    next (vfree p j ⨾ c)       = n-ap (ap refl refl refl refl refl)
    next (vfreec f l j ⨾ c)    = n-ap (ap refl refl refl refl refl)
    next (vpush s ⨾ c)         = n-ap (ap refl refl refl refl refl)
    next (vpop d ⨾ c)          = n-ap (ap refl refl refl refl refl)
    next (vpushz p j ⨾ c)      = n-ap (ap refl refl refl refl refl)
    next (vtake d j ⨾ c)       = n-ap (ap refl refl refl refl refl)
    next (vgive s j ⨾ c)       = n-ap (ap refl refl refl refl refl)
    next (vbump d j ⨾ c)       = n-ap (ap refl refl refl refl refl)
    next (vbumpt d j ⨾ c)      = n-ap (ap refl refl refl refl refl)
    next (vfits ⨾ c)           = n-ap (ap refl refl refl refl refl)
    next (vroom n ⨾ c)         = n-ap (ap refl refl refl refl refl)
    next (vkeep s ⨾ c)         = n-ap (ap refl refl refl refl refl)
    next (vlit d v ⨾ c)        = n-ap (ap refl refl refl refl refl)
    next (vtag d t ⨾ c)        = n-ap (ap refl refl refl refl refl)
    next (vcode d ℓ ⨾ c)       = n-ap (ap refl refl refl refl refl)
    next (vcall f as rs ⨾ c)   = n-ap (ap refl refl refl refl refl)
    next (vcallt f as rs ⨾ c)  = n-ap (ap refl refl refl refl refl)
    next (vcallc x w as rs ⨾ c) = n-ap (ap refl refl refl refl refl)
    next (jmp l as)            = n-ap (ap refl refl refl refl refl)
    next (ret xs)              = n-ap (ap refl refl refl refl refl)
    next leave                 = n-ap (ap refl refl refl refl refl)

    -- a comparison's rest: the branch on it, or no branch
    data Cased (c : VCode ℕ) : Set where
      c-br : ∀ t l₀ a₀ l₁ a₁ → c ≡ brt t l₀ a₀ l₁ a₁ → Cased c
      c-no : (λ ps nx m mf s as a t a′ → casedM ps nx m mf s as a t a′ c) ≡ (λ ps nx m mf s as a t a′ → nothing) → Cased c

    cased : ∀ c → Cased c
    cased (brt t l₀ a₀ l₁ a₁) = c-br t l₀ a₀ l₁ a₁ refl
    cased (i ⨾ c)             = c-no refl
    cased (jmp l as)          = c-no refl
    cased (ret xs)            = c-no refl
    cased leave               = c-no refl

    ----------------------------------------------------------------------
    -- the emission's decisions: taken, with what it found, or not
    ----------------------------------------------------------------------

    Res : Set
    Res = (ℕ → List ℕ) → ℕ → ℕ → Maybe (AbstractTrace × ℕ)

    data RegD (mf : ℕ → Mem′) (s : Sig) (as : List ℕ) : Set where
      r-yes : ∀ {cc ars} → regSigL s (litsM mf as) ≡ true → opRegs mf (spillFor s (litsM mf as)) as ≡ just (cc , ars)
            → regO mf s as ≡ just (cc , ars) → RegD mf s as
      r-no  : regO mf s as ≡ nothing → RegD mf s as

    regD : ∀ mf s as → RegD mf s as
    regD mf s as = go (regSigL s (litsM mf as)) refl (opRegs mf (spillFor s (litsM mf as)) as) refl
      where
        O = opRegs mf (spillFor s (litsM mf as)) as
        at : ∀ {b} → regSigL s (litsM mf as) ≡ b → regO mf s as ≡ (if b then O else nothing)
        at = cong (λ b → if b then O else nothing)
        go : ∀ b → regSigL s (litsM mf as) ≡ b → ∀ M → O ≡ M → RegD mf s as
        go false e M                  q = r-no (at e)
        go true  e nothing            q = r-no (trans (at e) q)
        go true  e (just (cc , ars))  q = r-yes e q (trans (at e) q)

    data TagD (mf : ℕ → Mem′) (z : Bool) (s : Sig) (as : List ℕ) (a t a′ : ℕ) : Set where
      t-yes : ∀ {s′ cc ars} → tagS z s a t a′ ≡ just s′ → regSigL s′ (litsM mf as) ≡ true
            → opRegs mf (spillFor s′ (litsM mf as)) as ≡ just (cc , ars)
            → (∀ ps nx m c → tagM ps nx m mf as t c (tagS z s a t a′) ≡ just (consT (tagT s′ as t cc ars) (codeC ps nx m c)))
            → TagD mf z s as a t a′
      t-no  : (∀ ps nx m c → tagM ps nx m mf as t c (tagS z s a t a′) ≡ nothing) → TagD mf z s as a t a′

    tagD : ∀ mf z s as a t a′ → TagD mf z s as a t a′
    tagD mf z s as a t a′ = go (tagS z s a t a′) refl
      where
        at : ∀ {M} → tagS z s a t a′ ≡ M → ∀ ps nx m c → tagM ps nx m mf as t c (tagS z s a t a′) ≡ tagM ps nx m mf as t c M
        at e ps nx m c = cong (tagM ps nx m mf as t c) e
        go : ∀ M → tagS z s a t a′ ≡ M → TagD mf z s as a t a′
        go nothing   e = t-no (at e)
        go (just s′) e = by (regD mf s′ as)
          where
            by : RegD mf s′ as → TagD mf z s as a t a′
            by (r-yes rg oe q) = t-yes e rg oe (λ ps nx m c → trans (at e ps nx m c) (cong (tagR ps nx m s′ as t c) q))
            by (r-no q)        = t-no (λ ps nx m c → trans (at e ps nx m c) (cong (tagR ps nx m s′ as t c) q))

    data CmpD (mf : ℕ → Mem′) (s : Sig) (as : List ℕ) (a t a′ t′ : ℕ) : Set where
      c-yes : ∀ {o pre r x} → cmpOk a t a′ t′ ≡ true → semOf s ≡ just o → opRegs mf spillRegs as ≡ just (pre , ro-reg r ∷ x ∷ [])
            → (∀ ps nx m l₀ a₀ l₁ a₁ → cmpM ps nx m mf s as a t a′ t′ l₀ a₀ l₁ a₁
                                       ≡ just (brtK nx m pre (brI (cd-cmp o r x)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)))
            → CmpD mf s as a t a′ t′
      c-not : (∀ ps nx m l₀ a₀ l₁ a₁ → cmpM ps nx m mf s as a t a′ t′ l₀ a₀ l₁ a₁ ≡ nothing) → CmpD mf s as a t a′ t′

    cmpD : ∀ mf s as a t a′ t′ → CmpD mf s as a t a′ t′
    cmpD mf s as a t a′ t′ = go (cmpOk a t a′ t′) refl (semOf s) refl (opRegs mf spillRegs as) refl
      where
        C : Bool → Maybe CmpOp → Maybe (AbstractTrace × List ROpnd) → (ℕ → List ℕ) → ℕ → ℕ → ℕ → List ℕ → ℕ → List ℕ → Maybe (AbstractTrace × ℕ)
        C b O M ps nx m = cmpC ps nx m (if b then O else nothing) M
        at : ∀ {b O M} → cmpOk a t a′ t′ ≡ b → semOf s ≡ O → opRegs mf spillRegs as ≡ M
           → ∀ ps nx m l₀ a₀ l₁ a₁ → cmpM ps nx m mf s as a t a′ t′ l₀ a₀ l₁ a₁ ≡ C b O M ps nx m l₀ a₀ l₁ a₁
        at refl refl refl ps nx m l₀ a₀ l₁ a₁ = refl
        go : ∀ b → cmpOk a t a′ t′ ≡ b → ∀ O → semOf s ≡ O → ∀ M → opRegs mf spillRegs as ≡ M → CmpD mf s as a t a′ t′
        go false e O        p M                                          q = c-not (at e p q)
        go true  e nothing  p M                                          q = c-not (at e p q)
        go true  e (just o) p nothing                                    q = c-not (at e p q)
        go true  e (just o) p (just (pre , []))                          q = c-not (at e p q)
        go true  e (just o) p (just (pre , ro-reg r ∷ []))               q = c-not (at e p q)
        go true  e (just o) p (just (pre , ro-reg r ∷ x ∷ []))           q = c-yes e p q (at e p q)
        go true  e (just o) p (just (pre , ro-reg r ∷ x ∷ y ∷ xs))       q = c-not (at e p q)
        go true  e (just o) p (just (pre , ro-at r j ∷ xs))              q = c-not (at e p q)
        go true  e (just o) p (just (pre , ro-lit n ∷ xs))               q = c-not (at e p q)

    ----------------------------------------------------------------------
    -- a comparison and what follows: the branch's, else the tag's, else `R`
    ----------------------------------------------------------------------

    orM-r : ∀ {A : Set} (x : Maybe A) → orM x nothing ≡ x
    orM-r (just x) = refl
    orM-r nothing  = refl

    tagC : ∀ {mf s as a T t a′ z c i c₀} → Lead s as (a ∷ []) (T ⨾ c) mf i c₀ → TagI t a′ z T → (R : Res)
         → (∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ orC (orM (tagM ps nx m mf as t c (tagS z s a t a′)) (R ps nx m)) (Own i c₀ ps nx m))
         → ((∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ orC (R ps nx m) (Own i c₀ ps nx m)) → SegV i c₀)
         → TagD mf z s as a t a′ → SegV i c₀
    tagC {c = c} {i} {c₀} L TI R e K (t-yes se rg oe q) =
      v-tag L TI se rg oe (λ ps nx m → trans (e ps nx m) (cong (λ M → orC (orM M (R ps nx m)) (Own i c₀ ps nx m)) (q ps nx m c)))
    tagC {c = c} {i} {c₀} L TI R e K (t-no q) =
      K (λ ps nx m → trans (e ps nx m) (cong (λ M → orC (orM M (R ps nx m)) (Own i c₀ ps nx m)) (q ps nx m c)))

    casB : ∀ {mf s as a t a′ t′ l₀ a₀ l₁ a₁ i c₀} → Lead s as (a ∷ []) (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) mf i c₀ → (R : Res)
         → (∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ orC (orM (cmpM ps nx m mf s as a t a′ t′ l₀ a₀ l₁ a₁) (R ps nx m)) (Own i c₀ ps nx m))
         → ((∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ orC (R ps nx m) (Own i c₀ ps nx m)) → SegV i c₀)
         → CmpD mf s as a t a′ t′ → SegV i c₀
    casB {l₀ = l₀} {a₀} {l₁} {a₁} {i} {c₀} L R e K (c-yes ok se oe q) =
      v-brk L ok se oe (λ ps nx m → trans (e ps nx m) (cong (λ M → orC (orM M (R ps nx m)) (Own i c₀ ps nx m)) (q ps nx m l₀ a₀ l₁ a₁)))
    casB {l₀ = l₀} {a₀} {l₁} {a₁} {i} {c₀} L R e K (c-not q) =
      K (λ ps nx m → trans (e ps nx m) (cong (λ M → orC (orM M (R ps nx m)) (Own i c₀ ps nx m)) (q ps nx m l₀ a₀ l₁ a₁)))

    casC : ∀ {mf s as a t a′ c i c₀} → Lead s as (a ∷ []) (vnz t a′ ⨾ c) mf i c₀ → (R : Res)
         → (∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ orC (orM (casedM ps nx m mf s as a t a′ c) (R ps nx m)) (Own i c₀ ps nx m))
         → ((∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ orC (R ps nx m) (Own i c₀ ps nx m)) → SegV i c₀)
         → Cased c → SegV i c₀
    casC {mf} {s} {as} {a} {t} {a′} {c} {i} {c₀} L R e K (c-no q) =
      K (λ ps nx m → trans (e ps nx m) (cong (λ f → orC (orM (f ps nx m mf s as a t a′) (R ps nx m)) (Own i c₀ ps nx m)) q))
    casC {mf} {s} {as} {a} {t} {a′} L R e K (c-br t′ l₀ a₀ l₁ a₁ refl) = casB L R e K (cmpD mf s as a t a′ t′)

    ----------------------------------------------------------------------
    -- the four instructions that fold
    ----------------------------------------------------------------------

    ldV : ∀ h p j c → Next c → SegV (vld h p j) c
    ldV h p j c (n-ap A)      = v-seq (λ ps nx m → cong (λ f → f ps nx m h p j) (Apart.a-ld A))
    ldV h p j _ (n-nz t a c)  = v-seq (λ _ _ _ → refl)
    ldV h p j _ (n-z t a c)   = v-seq (λ _ _ _ → refl)
    ldV h p j _ (n-br t l₀ a₀ l₁ a₁) = go (memOk h t p) refl
      where
        c = brt t l₀ a₀ l₁ a₁
        at : ∀ {b} → memOk h t p ≡ b → ∀ ps nx m → codeC ps nx m (vld h p j ⨾ c)
           ≡ (if b then brtK nx m [] (brI (cd-mem (gp p) j)) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) else Own (vld h p j) c ps nx m)
        at refl ps nx m = refl
        go : ∀ b → memOk h t p ≡ b → SegV (vld h p j) c
        go true  e = v-mem e (at e)
        go false e = v-seq (at e)
    ldV h p j _ (n-op s as rs c′) = go (fuse? h p s as) refl rs _ refl
      where
        mf = atH h (ro-at (gp p) j)
        O  = opRegs mf (spillFor s (litsM mf as)) as
        at : ∀ {b} → fuse? h p s as ≡ b → ∀ rs′ {M} → O ≡ M → ∀ ps nx m → codeC ps nx m (vld h p j ⨾ vop s as rs′ ⨾ c′)
           ≡ (if b then fuseC ps nx m (vld h p j) s as rs′ c′ (vop s as rs′ ⨾ c′) M else Own (vld h p j) (vop s as rs′ ⨾ c′) ps nx m)
        at refl rs′ refl ps nx m = refl
        go : ∀ b → fuse? h p s as ≡ b → ∀ rs′ M → O ≡ M → SegV (vld h p j) (vop s as rs′ ⨾ c′)
        go false e rs′            M                 q = v-seq (at e rs′ q)
        go true  e []             M                 q = v-seq (at e [] q)
        go true  e (r ∷ [])       nothing           q = v-seq (at e (r ∷ []) q)
        go true  e (r ∷ [])       (just (cc , ars)) q = v-ld e q (at e (r ∷ []) q)
        go true  e (r ∷ r′ ∷ rs′) M                 q = v-seq (at e (r ∷ r′ ∷ rs′) q)

    tagV : ∀ d n c → Next c → SegV (vtag d n) c
    tagV d n c (n-ap A)         = v-seq (λ ps nx m → cong (λ f → f ps nx m d n) (Apart.a-tag A))
    tagV d n _ (n-op s as rs c) = v-seq (λ _ _ _ → refl)
    tagV d n _ (n-nz t a c)     = v-seq (λ _ _ _ → refl)
    tagV d n _ (n-z t a c)      = v-seq (λ _ _ _ → refl)
    tagV d n _ (n-br t l₀ a₀ l₁ a₁) = go (d ≡ᵇ t) refl
      where
        c = brt t l₀ a₀ l₁ a₁
        at : ∀ {b} → (d ≡ᵇ t) ≡ b → ∀ ps nx m → codeC ps nx m (vtag d n ⨾ c)
           ≡ (if b then litC ps nx m d n (pickL n l₀ l₁) (pickL n a₀ a₁) else Own (vtag d n) c ps nx m)
        at refl ps nx m = refl
        go : ∀ b → (d ≡ᵇ t) ≡ b → SegV (vtag d n) c
        go true  e = v-jmp e (at e)
        go false e = v-seq (at e)

    opV : ∀ s as a c → Next c → SegV (vop s as (a ∷ [])) c
    opV s as a c (n-ap A)              = v-seq (λ ps nx m → cong (λ f → f ps nx m s as a) (Apart.a-op A))
    opV s as a _ (n-op s′ as′ rs′ c)   = v-seq (λ _ _ _ → refl)
    opV s as a _ (n-br t l₀ a₀ l₁ a₁)  = v-seq (λ _ _ _ → refl)
    opV s as a _ (n-z t a′ c)          =
      tagC l-none t-z (λ _ _ _ → nothing) (λ ps nx m → cong (λ M → orC M (Own (vop s as (a ∷ [])) (vz t a′ ⨾ c) ps nx m)) (sym (orM-r (tagM ps nx m noMem as t c (tagS true s a t a′))))) v-seq
        (tagD noMem true s as a t a′)
    opV s as a _ (n-nz t a′ c)         =
      casC l-none (λ ps nx m → tagM ps nx m noMem as t c (tagS false s a t a′)) (λ _ _ _ → refl)
        (λ e → tagC l-none t-nz (λ _ _ _ → nothing) (λ ps nx m → trans (e ps nx m) (cong (λ M → orC M (Own (vop s as (a ∷ [])) (vnz t a′ ⨾ c) ps nx m)) (sym (orM-r (tagM ps nx m noMem as t c (tagS false s a t a′)))))) v-seq
                (tagD noMem false s as a t a′))
        (cased c)

    -- a literal and the register SigOp after it (the last fold tried)
    litReg : ∀ d n s as r c → litOk d n as ≡ true
           → (∀ ps nx m → codeC ps nx m (vlit {b = int} d (+ n) ⨾ vop s as (r ∷ []) ⨾ c)
                          ≡ orC (regM ps nx m s as (r ∷ []) c (regO (atH d (ro-lit n)) s as)) (Own (vlit {b = int} d (+ n)) (vop s as (r ∷ []) ⨾ c) ps nx m))
           → RegD (atH d (ro-lit n)) s as → SegV (vlit {b = int} d (+ n)) (vop s as (r ∷ []) ⨾ c)
    litReg d n s as r c cd e = by
      where
        i  = vlit {b = int} d (+ n)
        c₀ = vop s as (r ∷ []) ⨾ c
        to : ∀ {M} → regO (atH d (ro-lit n)) s as ≡ M
           → ∀ ps nx m → codeC ps nx m (i ⨾ c₀) ≡ orC (regM ps nx m s as (r ∷ []) c M) (Own i c₀ ps nx m)
        to q ps nx m = trans (e ps nx m) (cong (λ M → orC (regM ps nx m s as (r ∷ []) c M) (Own i c₀ ps nx m)) q)
        by : RegD (atH d (ro-lit n)) s as → SegV i c₀
        by (r-yes rg oe q) = v-im cd rg oe (to q)
        by (r-no q)        = v-seq (to q)

    -- a literal and the SigOp of one answer after it, by the SigOp's rest
    litOne : ∀ d n s as a c → Next c → litOk d n as ≡ true
           → (∀ ps nx m → codeC ps nx m (vlit {b = int} d (+ n) ⨾ vop s as (a ∷ []) ⨾ c)
                          ≡ orC (litM ps nx m (atH d (ro-lit n)) s as (a ∷ []) c) (Own (vlit {b = int} d (+ n)) (vop s as (a ∷ []) ⨾ c) ps nx m))
           → SegV (vlit {b = int} d (+ n)) (vop s as (a ∷ []) ⨾ c)
    litOne d n s as a c (n-ap A)            cd e =
      litReg d n s as a c cd (λ ps nx m → trans (e ps nx m)
        (cong (λ f → orC (f ps nx m (atH d (ro-lit n)) s as a) (Own (vlit {b = int} d (+ n)) (vop s as (a ∷ []) ⨾ c) ps nx m)) (Apart.a-im A))) (regD (atH d (ro-lit n)) s as)
    litOne d n s as a _ (n-op s′ as′ rs′ c) cd e = litReg d n s as a _ cd e (regD (atH d (ro-lit n)) s as)
    litOne d n s as a _ (n-br t l₀ a₀ l₁ a₁) cd e = litReg d n s as a _ cd e (regD (atH d (ro-lit n)) s as)
    litOne d n s as a _ (n-z t a′ c)        cd e =
      tagC (l-lit cd) t-z (λ ps nx m → regM ps nx m s as (a ∷ []) (vz t a′ ⨾ c) (regO (atH d (ro-lit n)) s as)) e
        (λ e′ → litReg d n s as a _ cd e′ (regD (atH d (ro-lit n)) s as)) (tagD (atH d (ro-lit n)) true s as a t a′)
    litOne d n s as a _ (n-nz t a′ c)       cd e =
      casC (l-lit cd) (λ ps nx m → orM (tagM ps nx m (atH d (ro-lit n)) as t c (tagS false s a t a′)) (R ps nx m)) e
        (λ e′ → tagC (l-lit cd) t-nz R e′ (λ e″ → litReg d n s as a _ cd e″ (regD (atH d (ro-lit n)) s as)) (tagD (atH d (ro-lit n)) false s as a t a′))
        (cased c)
      where
        R : Res
        R ps nx m = regM ps nx m s as (a ∷ []) (vnz t a′ ⨾ c) (regO (atH d (ro-lit n)) s as)

    litOp : ∀ d n s as rs c b → litOk d n as ≡ b → SegV (vlit {b = int} d (+ n)) (vop s as rs ⨾ c)
    litV : ∀ d n c → Next c → SegV (vlit {b = int} d (+ n)) c
    litV d n c (n-ap A)              = v-seq (λ ps nx m → cong (λ f → f ps nx m d n) (Apart.a-lit A))
    litV d n _ (n-nz t a c)          = v-seq (λ _ _ _ → refl)
    litV d n _ (n-z t a c)           = v-seq (λ _ _ _ → refl)
    litV d n _ (n-br t l₀ a₀ l₁ a₁)  = v-seq (λ _ _ _ → refl)
    litV d n _ (n-op s as rs c)      = litOp d n s as rs c (litOk d n as) refl

    litOp d n s as rs c = go rs
      where
        at : ∀ rs {b} → litOk d n as ≡ b → ∀ ps nx m → codeC ps nx m (vlit {b = int} d (+ n) ⨾ vop s as rs ⨾ c)
           ≡ orC (if b then litM ps nx m (atH d (ro-lit n)) s as rs c else nothing) (Own (vlit {b = int} d (+ n)) (vop s as rs ⨾ c) ps nx m)
        at rs refl ps nx m = refl
        go : ∀ rs b → litOk d n as ≡ b → SegV (vlit {b = int} d (+ n)) (vop s as rs ⨾ c)
        go rs            false e = v-seq (at rs e)
        go []            true  e = v-seq (at [] e)
        go (a ∷ [])      true  e = litOne d n s as a c (next c) e (at (a ∷ []) e)
        go (a ∷ b ∷ rs)  true  e = v-seq (at (a ∷ b ∷ rs) e)

    opsV : ∀ s as rs c → SegV (vop s as rs) c
    opsV s as []            c = v-seq (λ _ _ _ → refl)
    opsV s as (a ∷ [])      c = opV s as a c (next c)
    opsV s as (a ∷ b ∷ rs)  c = v-seq (λ _ _ _ → refl)

    litsV : ∀ {b} d (v : Lit b) c → SegV (vlit d v) c
    litsV {int}   d (+ n)     c = litV d n c (next c)
    litsV {int}   d (-[1+ n ]) c = v-seq (λ _ _ _ → refl)
    litsV {float} d v         c = v-seq (λ _ _ _ → refl)

  -- ★★ what the emission does with an instruction and the rest
  segV : ∀ i c → SegV i c
  segV (vld h p j)         c = ldV h p j c (next c)
  segV (vtag d n)          c = tagV d n c (next c)
  segV (vop s as rs)       c = opsV s as rs c
  segV (vlit d v)          c = litsV d v c
  segV (vmov d s)          c = v-seq (λ _ _ _ → refl)
  segV (vst p j s)         c = v-seq (λ _ _ _ → refl)
  segV (vaddr d p j)       c = v-seq (λ _ _ _ → refl)
  segV (valloc d j)        c = v-seq (λ _ _ _ → refl)
  segV (vfree p j)         c = v-seq (λ _ _ _ → refl)
  segV (vfreec f l j)      c = v-seq (λ _ _ _ → refl)
  segV (vpush s)           c = v-seq (λ _ _ _ → refl)
  segV (vpop d)            c = v-seq (λ _ _ _ → refl)
  segV (vpushz p j)        c = v-seq (λ _ _ _ → refl)
  segV (vtake d j)         c = v-seq (λ _ _ _ → refl)
  segV (vgive s j)         c = v-seq (λ _ _ _ → refl)
  segV (vbump d j)         c = v-seq (λ _ _ _ → refl)
  segV (vbumpt d j)        c = v-seq (λ _ _ _ → refl)
  segV vfits               c = v-seq (λ _ _ _ → refl)
  segV (vroom n)           c = v-seq (λ _ _ _ → refl)
  segV (vkeep s)           c = v-seq (λ _ _ _ → refl)
  segV (vcode d ℓ)         c = v-seq (λ _ _ _ → refl)
  segV (vnz d s)           c = v-seq (λ _ _ _ → refl)
  segV (vz d s)            c = v-seq (λ _ _ _ → refl)
  segV (vcall f as rs)     c = v-seq (λ _ _ _ → refl)
  segV (vcallt f as rs)    c = v-seq (λ _ _ _ → refl)
  segV (vcallc x w as rs)  c = v-seq (λ _ _ _ → refl)

  ----------------------------------------------------------------------
  -- ★★ the induction over an emitted code
  ----------------------------------------------------------------------

  -- a branch's setup and condition: on a tag, on a comparison of two operands, on a word where it lies
  data Br : AbstractTrace → Cond → Set where
    b-tag : ∀ t → Br (testC t) (cd-tag (if inReg t then gp t else Output))
    b-cmp : ∀ mf as {pre r x} o → opRegs mf spillRegs as ≡ just (pre , ro-reg r ∷ x ∷ []) → Br pre (cd-cmp o r x)
    b-mem : ∀ r j → RegOps.mem-opnd ro ≡ true → Br [] (cd-mem r j)

  memOk-opnd : ∀ h t p → memOk h t p ≡ true → RegOps.mem-opnd ro ≡ true
  memOk-opnd h t p e = r3 (h ≡ᵇ t) (once h) (inReg p) e
    where
      r3 : ∀ a b c {d} → (a ∧ b ∧ c ∧ d) ≡ true → d ≡ true
      r3 true true true e = e

  -- what holds of a code (`H`) and is asked of what it emits (`P`), by the ways a code is put together
  record Ways (ps : ℕ → List ℕ) (nx m : ℕ) (H : VCode ℕ → Set) (P : AbstractTrace × ℕ → Set) : Set where
    field
      h-tail  : ∀ {i c} → H (i ⨾ c) → H c
      h-arm   : ∀ {t l₀ a₀ l₁ a₁} n → H (brt t l₀ a₀ l₁ a₁) → H (jmp (pickL n l₀ l₁) (pickL n a₀ a₁))
      w-ins   : ∀ {i c r} → H (i ⨾ c) → P r → P (consT (insC i) r)
      w-op    : ∀ mf s as {t cc ars r} → opRegs mf (spillFor s (litsM mf as)) as ≡ just (cc , ars)
              → P r → P (consT (vopReg s as (t ∷ []) (just (cc , ars))) r)
      w-bit   : ∀ mf s as {t cc ars r} → opRegs mf (spillFor s (litsM mf as)) as ≡ just (cc , ars)
              → P r → P (consT (tagT s as t cc ars) r)
      w-jmp   : ∀ {l as} → H (jmp l as) → P (jumpTo ps nx l as , m)
      w-brt   : ∀ {t l₀ a₀ l₁ a₁ pre cd} → H (brt t l₀ a₀ l₁ a₁) → Br pre cd
              → P (brtK nx m pre (brI cd) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁))
      w-ret   : ∀ xs → H (ret xs) → P ((if inRegsN (length xs) then namesToRegs 0 xs else restore-input B ∷ retOut 0 xs) ++ instr-ctrl (c-ret fb) ∷ [] , m)
      w-leave : P (instr-ctrl c-leave ∷ [] , m)

  module _ {ps : ℕ → List ℕ} {nx m : ℕ} {H : VCode ℕ → Set} {P : AbstractTrace × ℕ → Set} (W : Ways ps nx m H P) where
    open Ways W

    private
      lit : ∀ d n {l a c} → H (vtag d n ⨾ c) → H (jmp l a) → P (litC ps nx m d n l a)
      lit d n {l} {a} h j = go (once d)
        where
          go : ∀ b → P (consT (if b then [] else insC (vtag d n)) (jumpTo ps nx l a , m))
          go true  = w-jmp j
          go false = w-ins h (w-jmp j)

    codeI : ∀ c → H c → P (codeC ps nx m c)
    viewI : ∀ {i c} → SegV i c → H (i ⨾ c) → P (codeC ps nx m (i ⨾ c))
    codeI (i ⨾ c)             h = viewI (segV i c) h
    codeI (jmp l as)          h = w-jmp h
    codeI (brt t l₀ a₀ l₁ a₁) h = w-brt h (b-tag t)
    codeI (ret xs)            h = w-ret xs h
    codeI leave               h = w-leave
    viewI {i} {c} (v-seq e)            h = subst P (sym (e ps nx m)) (w-ins h (codeI c (h-tail h)))
    viewI (v-ld {s = s} {as = as} {c = c} _ oe e) h = subst P (sym (e ps nx m)) (w-op _ s as oe (codeI c (h-tail (h-tail h))))
    viewI (v-im {s = s} {as = as} {c = c} _ _ oe e) h = subst P (sym (e ps nx m)) (w-op _ s as oe (codeI c (h-tail (h-tail h))))
    viewI (v-tag {as = as} {c = c} {s′ = s′} l-none _ _ _ oe e)    h = subst P (sym (e ps nx m)) (w-bit _ s′ as oe (codeI c (h-tail (h-tail h))))
    viewI (v-tag {as = as} {c = c} {s′ = s′} (l-lit _) _ _ _ oe e) h = subst P (sym (e ps nx m)) (w-bit _ s′ as oe (codeI c (h-tail (h-tail (h-tail h)))))
    viewI (v-brk {as = as} {o = o} l-none _ _ oe e)      h = subst P (sym (e ps nx m)) (w-brt (h-tail (h-tail h)) (b-cmp _ as o oe))
    viewI (v-brk {as = as} {o = o} (l-lit _) _ _ oe e)   h = subst P (sym (e ps nx m)) (w-brt (h-tail (h-tail (h-tail h))) (b-cmp _ as o oe))
    viewI (v-mem {h} {p} {j} {t} ok e) g = subst P (sym (e ps nx m)) (w-brt (h-tail g) (b-mem (gp p) j (memOk-opnd h t p ok)))
    viewI (v-jmp {d} {n} _ e)          h = subst P (sym (e ps nx m)) (lit d n h (h-arm n (h-tail h)))

  -- an instruction that folds nothing
  own : ∀ {i c} → SegV i c → Bool
  own (v-seq _)             = true
  own (v-ld _ _ _)          = false
  own (v-im _ _ _ _)        = false
  own (v-tag _ _ _ _ _ _)   = false
  own (v-brk _ _ _ _ _)     = false
  own (v-mem _ _)           = false
  own (v-jmp _ _)           = false

  seqI : VIns ℕ → VCode ℕ → Bool
  seqI i c = own (segV i c)

  own-code : ∀ {i c} (v : SegV i c) → own v ≡ true → ∀ ps nx m → codeC ps nx m (i ⨾ c) ≡ consT (insC i) (codeC ps nx m c)
  own-code (v-seq e) _ = e

  ----------------------------------------------------------------------
  -- ★ a literal the SigOp after it can take: the two are one step
  ----------------------------------------------------------------------

  private
    tagC-own : ∀ {mf s as a T t a′ z c i c₀} (L : Lead s as (a ∷ []) (T ⨾ c) mf i c₀) (TI : TagI t a′ z T) R e K
             → (∀ e′ → own (K e′) ≡ false) → ∀ D → own (tagC L TI R e K D) ≡ false
    tagC-own L TI R e K h (t-yes _ _ _ _) = refl
    tagC-own L TI R e K h (t-no _)        = h _

    casB-own : ∀ {mf s as a t a′ t′ l₀ a₀ l₁ a₁ i c₀} (L : Lead s as (a ∷ []) (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) mf i c₀) R e K
             → (∀ e′ → own (K e′) ≡ false) → ∀ D → own (casB L R e K D) ≡ false
    casB-own L R e K h (c-yes _ _ _ _) = refl
    casB-own L R e K h (c-not _)       = h _

    casC-own : ∀ {mf s as a t a′ c i c₀} (L : Lead s as (a ∷ []) (vnz t a′ ⨾ c) mf i c₀) R e K
             → (∀ e′ → own (K e′) ≡ false) → ∀ D → own (casC L R e K D) ≡ false
    casC-own L R e K h (c-no _)                 = h _
    casC-own L R e K h (c-br t′ l₀ a₀ l₁ a₁ refl) = casB-own L R e K h (cmpD _ _ _ _ _ _ t′)

    litReg-own : ∀ d n s as r c {oc} cd e → regO (atH d (ro-lit n)) s as ≡ just oc → ∀ D → own (litReg d n s as r c cd e D) ≡ false
    litReg-own d n s as r c cd e j (r-yes _ _ _) = refl
    litReg-own d n s as r c cd e j (r-no q)      = absurd (trans (sym q) j)
      where
        absurd : ∀ {A : Set} {x : A} {B : Set} → nothing ≡ just x → B
        absurd ()

    litOne-own : ∀ d n s as a c {oc} (N : Next c) cd e → regO (atH d (ro-lit n)) s as ≡ just oc → own (litOne d n s as a c N cd e) ≡ false
    litOne-own d n s as a c (n-ap A)               cd e j = litReg-own d n s as a c cd _ j (regD (atH d (ro-lit n)) s as)
    litOne-own d n s as a _ (n-op s′ as′ rs′ c)    cd e j = litReg-own d n s as a _ cd _ j (regD (atH d (ro-lit n)) s as)
    litOne-own d n s as a _ (n-br t l₀ a₀ l₁ a₁)   cd e j = litReg-own d n s as a _ cd _ j (regD (atH d (ro-lit n)) s as)
    litOne-own d n s as a _ (n-z t a′ c)           cd e j =
      tagC-own (l-lit cd) t-z _ e _ (λ e′ → litReg-own d n s as a _ cd e′ j (regD (atH d (ro-lit n)) s as)) (tagD (atH d (ro-lit n)) true s as a t a′)
    litOne-own d n s as a _ (n-nz t a′ c)          cd e j =
      casC-own (l-lit cd) _ e _
        (λ e′ → tagC-own (l-lit cd) t-nz _ e′ _ (λ e″ → litReg-own d n s as a _ cd e″ j (regD (atH d (ro-lit n)) s as)) (tagD (atH d (ro-lit n)) false s as a t a′))
        (cased c)

    litOp-own : ∀ d n s as r c {oc} b (q : litOk d n as ≡ b) → litOk d n as ≡ true → regO (atH d (ro-lit n)) s as ≡ just oc
              → own (litOp d n s as (r ∷ []) c b q) ≡ false
    litOp-own d n s as r c true  q cd j = litOne-own d n s as r c (next c) q _ j
    litOp-own d n s as r c false q cd j = absurd (trans (sym q) cd)
      where
        absurd : ∀ {B : Set} → false ≡ true → B
        absurd ()

  lit-folds : ∀ d n s as r c {oc} → litOk d n as ≡ true → regO (atH d (ro-lit n)) s as ≡ just oc
            → seqI (vlit {b = int} d (+ n)) (vop s as (r ∷ []) ⨾ c) ≡ false
  lit-folds d n s as r c cd j = litOp-own d n s as r c (litOk d n as) refl cd j
