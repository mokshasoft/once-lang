-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.ImageFacts (was `EmitImage`, T4b):
-- Plan 0.159 R4 (g) D591: THE IMAGE'S FACTS, part 1 — a function's emitted
-- code has no entry instruction but its first: every instruction of its
-- parameters' copy-in and its body is not a `c-entry` (`entry-of? ≡ nothing`),
-- so the call's scan (`ft-go`) runs past every body to the entry it seeks.
-- By the emission helpers' generic `All Q` lemmas (`Forms.synQ`, `OpStep`'s
-- `toBuf-all`…), at `Q` = no entry.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Emit.ImageFacts (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
import Data.Integer
import Once.LinCore.VCode.Emit.Joint
import Data.Bool
open import Data.Unit using (tt)
import Data.Unit
import Relation.Nullary
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Label using (EntryId; LabelId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)
open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; module VFun; VBlock; module VBlock; VCode; _⨾_; jmp; brt; ret; leave; vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Check.Soundness fmt using (tgtOK; codeT)
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Emit.Assemble
import Once.LinCore.VCode.Emit.Op
import Once.LinCore.VCode.Emit.ParallelMove
import Once.LinCore.VCode.Emit.RegPass
import Data.Nat.Properties
import Data.List.Properties
import Once.Spec.Type
import Once.SigOp.Info
import Once.LinCore.Core.Syntax
import Data.List

open FlatMachine {FS} using (entry-of?)

-- an instruction no entry
NE : AbstractInstr → Set
NE x = entry-of? x ≡ nothing

ite : ∀ (b : Bool) {xs ys : AbstractTrace} → All NE xs → All NE ys → All NE (if b then xs else ys)
ite true  p q = p
ite false p q = q

----------------------------------------------------------------------
-- ★ (D627/D628/D635) A CODE'S INSTRUCTIONS: a property every instruction form has (the stub label's
-- at the code's counter), its every instruction has — the fused load's register sigop, the register
-- sigop, a jump's moves (the checked sequence or the buffer) and its jump, the branch's shapes
----------------------------------------------------------------------

module CodeQ (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
             (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; regSig; regSigL; movesL; pmSeq; pmOK; inRegsN)
  open InFun owner B fb col us
  private
    module Fu = Once.LinCore.VCode.Emit.Joint.Fusion fmt {FS} ldConst k ro owner B fb col us
  open Once.LinCore.VCode.Compile.Alloc fmt using (memN)
  module F = Once.LinCore.VCode.Emit.Assemble.Forms fmt {FS} ldConst k ro B owner fb col us
  private
    module O = Once.LinCore.VCode.Emit.Op.OpStep fmt {FS} ldConst k ro B owner fb col us
    module PM = Once.LinCore.VCode.Emit.ParallelMove.PMove fmt {FS} ldConst k ro B
  module RS = Once.LinCore.VCode.Emit.RegPass.RegForms fmt {FS} ldConst k ro B owner fb col us

  -- ★ a code at an instruction: the instruction's code, then the rest's; or (D635/D637) a load fused into
  -- the register sigop after it
  -- (plan 0.159) the emission's fusions: a definition folded into the register SigOp after it (`v-reg`: a load
  -- in memory, a literal as the immediate), a tag's branch one jump (`v-jmp`), a compare and its branch one
  -- compare-and-branch (`v-brk`)
  -- the fused segments' tails: a code ending in the branch `brt _ l₀ a₀ l₁ a₁`, and one of that branch's
  -- arms (a tag's jump). The consumers read their facts off the branch: its targets checked (`codeT`), the
  -- code not branch-free (`NB`)
  data EndsBr : VCode ℕ → ℕ → List ℕ → ℕ → List ℕ → Set where
    eb-brt : ∀ t l₀ a₀ l₁ a₁ → EndsBr (brt t l₀ a₀ l₁ a₁) l₀ a₀ l₁ a₁
    eb-seq : ∀ i {c l₀ a₀ l₁ a₁} → EndsBr c l₀ a₀ l₁ a₁ → EndsBr (i ⨾ c) l₀ a₀ l₁ a₁

  data ArmOf (c : VCode ℕ) : ℕ → List ℕ → Set where
    arm : ∀ t {l₀ a₀ l₁ a₁} → EndsBr c l₀ a₀ l₁ a₁ → ArmOf c (pickL t l₀ l₁) (pickL t a₀ a₁)

  -- a branch on a condition (a tag's, `br`, or a comparison's, `brc`)
  brI : Cond → Bool → LabelId → AbstractInstr
  brI cd z ℓ = instr-ctrl (c-branch-reg cd z ℓ)

  -- the branch's targets checked where the code's are
  ends-T : ∀ bs {c l₀ a₀ l₁ a₁} → EndsBr c l₀ a₀ l₁ a₁ → codeT bs c ≡ true → (tgtOK bs l₀ a₀ ∧ tgtOK bs l₁ a₁) ≡ true
  ends-T bs (eb-brt t l₀ a₀ l₁ a₁) q = q
  ends-T bs (eb-seq i eb)          q = ends-T bs eb q

  ∧-pick : ∀ t a b → (a ∧ b) ≡ true → pickL t a b ≡ true
  ∧-pick zero    true  b q = refl
  ∧-pick (suc t) true  b q = q
  ∧-pick t       false b ()

  arm-T : ∀ bs {c l a} → ArmOf c l a → codeT bs c ≡ true → tgtOK bs l a ≡ true
  arm-T bs (arm zero    {l₀} {a₀} {l₁} {a₁} eb) q = ∧-pick zero (tgtOK bs l₀ a₀) (tgtOK bs l₁ a₁) (ends-T bs eb q)
  arm-T bs (arm (suc t) {l₀} {a₀} {l₁} {a₁} eb) q = ∧-pick (suc t) (tgtOK bs l₀ a₀) (tgtOK bs l₁ a₁) (ends-T bs eb q)

  data CodeV (ps : ℕ → List ℕ) (nx m : ℕ) : VCode ℕ → Set where
    v-seq : ∀ i c → codeC ps nx m (i ⨾ c) ≡ consT (insC i) (codeC ps nx m c) → CodeV ps nx m (i ⨾ c)
    v-reg : ∀ i s as r c mf cc ars → opRegs mf (spillFor s (litsM mf as)) as ≡ just (cc , ars)
          → codeC ps nx m (i ⨾ (vop s as (r ∷ []) ⨾ c)) ≡ consT (vopReg s as (r ∷ []) (just (cc , ars))) (codeC ps nx m c)
          → CodeV ps nx m (i ⨾ (vop s as (r ∷ []) ⨾ c))
    v-jmp : ∀ i c b l a → ArmOf c l a → codeC ps nx m (i ⨾ c) ≡ ((if b then [] else insC i) ++ jumpTo ps nx l a , m) → CodeV ps nx m (i ⨾ c)
    v-brk : ∀ i c mf as pre o r x l₀ a₀ l₁ a₁ → opRegs mf spillRegs as ≡ just (pre , ro-reg r ∷ x ∷ []) → EndsBr c l₀ a₀ l₁ a₁
          → codeC ps nx m (i ⨾ c) ≡ brtK nx m pre (brc o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)
          → CodeV ps nx m (i ⨾ c)

  private
    fuseV : ∀ ps nx m h p j s as rs c mo → opRegs (atH h (ro-at (gp p) j)) (spillFor s (litsM (atH h (ro-at (gp p) j)) as)) as ≡ mo
          → codeC ps nx m (vld h p j ⨾ (vop s as rs ⨾ c)) ≡ fuseC ps nx m (vld h p j) s as rs c (vop s as rs ⨾ c) mo
          → CodeV ps nx m (vld h p j ⨾ (vop s as rs ⨾ c))
    fuseV ps nx m h p j s as []             c mo                eo e = v-seq _ _ e
    fuseV ps nx m h p j s as (r ∷ [])       c nothing           eo e = v-seq _ _ e
    fuseV ps nx m h p j s as (r ∷ [])       c (just (cc , ars)) eo e = v-reg (vld h p j) s as r c _ cc ars eo e
    fuseV ps nx m h p j s as (r ∷ r′ ∷ rs)  c mo                eo e = v-seq _ _ e

    vldV : ∀ ps nx m h p j c → CodeV ps nx m (vld h p j ⨾ c)
    vldV ps nx m h p j (vop s as rs ⨾ c) = go (fuse? h p s as) refl
      where
        I = vld h p j
        c₀ = vop s as rs ⨾ c
        ite′ : Bool → AbstractTrace × ℕ
        ite′ b = if b then fuseC ps nx m I s as rs c c₀ (opRegs (atH h (ro-at (gp p) j)) (spillFor s (litsM (atH h (ro-at (gp p) j)) as)) as) else consT (insC I) (codeC ps nx m c₀)
        go : ∀ b → fuse? h p s as ≡ b → CodeV ps nx m (I ⨾ c₀)
        go true  e = fuseV ps nx m h p j s as rs c _ refl (cong ite′ e)
        go false e = v-seq I c₀ (cong ite′ e)
    vldV ps nx m h p j (vmov d s ⨾ c)         = v-seq _ _ refl
    vldV ps nx m h p j (vld d p′ j′ ⨾ c)      = v-seq _ _ refl
    vldV ps nx m h p j (vst p′ j′ s ⨾ c)      = v-seq _ _ refl
    vldV ps nx m h p j (vaddr d p′ j′ ⨾ c)    = v-seq _ _ refl
    vldV ps nx m h p j (valloc d j′ ⨾ c)      = v-seq _ _ refl
    vldV ps nx m h p j (vfree p′ j′ ⨾ c)      = v-seq _ _ refl
    vldV ps nx m h p j (vfreec f l j′ ⨾ c)    = v-seq _ _ refl
    vldV ps nx m h p j (vlit d v ⨾ c)         = v-seq _ _ refl
    vldV ps nx m h p j (vtag d t ⨾ c)         = v-seq _ _ refl
    vldV ps nx m h p j (vcode d ℓ ⨾ c)        = v-seq _ _ refl
    vldV ps nx m h p j (vnz d s ⨾ c)          = v-seq _ _ refl
    vldV ps nx m h p j (vz d s ⨾ c)           = v-seq _ _ refl
    vldV ps nx m h p j (vcall g as rs ⨾ c)    = v-seq _ _ refl
    vldV ps nx m h p j (vcallc x w as rs ⨾ c) = v-seq _ _ refl
    vldV ps nx m h p j (jmp l as)             = v-seq _ _ refl
    vldV ps nx m h p j (brt t l₀ a₀ l₁ a₁)    = v-seq _ _ refl
    vldV ps nx m h p j (ret xs)               = v-seq _ _ refl
    vldV ps nx m h p j leave                  = v-seq _ _ refl

    -- a compare's decision (`cmpC`): the compare-and-branch, or the instruction's own code
    cmpCV : ∀ ps nx m i c O M l₀ a₀ l₁ a₁ mf as → M ≡ opRegs mf spillRegs as → EndsBr c l₀ a₀ l₁ a₁
          → codeC ps nx m (i ⨾ c) ≡ orC (cmpC ps nx m O M l₀ a₀ l₁ a₁) (consT (insC i) (codeC ps nx m c)) → CodeV ps nx m (i ⨾ c)
    cmpCV ps nx m i c nothing  M l₀ a₀ l₁ a₁ mf as mq eb e = v-seq i c e
    cmpCV ps nx m i c (just o) nothing l₀ a₀ l₁ a₁ mf as mq eb e = v-seq i c e
    cmpCV ps nx m i c (just o) (just (pre , [])) l₀ a₀ l₁ a₁ mf as mq eb e = v-seq i c e
    cmpCV ps nx m i c (just o) (just (pre , ro-reg r ∷ [])) l₀ a₀ l₁ a₁ mf as mq eb e = v-seq i c e
    cmpCV ps nx m i c (just o) (just (pre , ro-reg r ∷ x ∷ [])) l₀ a₀ l₁ a₁ mf as mq eb e = v-brk i c mf as pre o r x l₀ a₀ l₁ a₁ (sym mq) eb e
    cmpCV ps nx m i c (just o) (just (pre , ro-reg r ∷ x ∷ y ∷ xs)) l₀ a₀ l₁ a₁ mf as mq eb e = v-seq i c e
    cmpCV ps nx m i c (just o) (just (pre , ro-at r j ∷ xs)) l₀ a₀ l₁ a₁ mf as mq eb e = v-seq i c e
    cmpCV ps nx m i c (just o) (just (pre , ro-lit n ∷ xs)) l₀ a₀ l₁ a₁ mf as mq eb e = v-seq i c e

    -- a tag and the branch on it
    tagB : ∀ ps nx m d t t′ l₀ a₀ l₁ a₁ b → (d ≡ᵇ t′) ≡ b → CodeV ps nx m (vtag d t ⨾ brt t′ l₀ a₀ l₁ a₁)
    tagB ps nx m d t t′ l₀ a₀ l₁ a₁ true  e =
      v-jmp (vtag d t) (brt t′ l₀ a₀ l₁ a₁) (once d) (pickL t l₀ l₁) (pickL t a₀ a₁) (arm t (eb-brt t′ l₀ a₀ l₁ a₁))
            (cong (λ b → if b then litC ps nx m d t (pickL t l₀ l₁) (pickL t a₀ a₁) else consT (insC (vtag d t)) (codeC ps nx m (brt t′ l₀ a₀ l₁ a₁))) e)
    tagB ps nx m d t t′ l₀ a₀ l₁ a₁ false e =
      v-seq (vtag d t) (brt t′ l₀ a₀ l₁ a₁)
            (cong (λ b → if b then litC ps nx m d t (pickL t l₀ l₁) (pickL t a₀ a₁) else consT (insC (vtag d t)) (codeC ps nx m (brt t′ l₀ a₀ l₁ a₁))) e)

    vtagV : ∀ ps nx m d t c → CodeV ps nx m (vtag d t ⨾ c)
    vtagV ps nx m d t (brt t′ l₀ a₀ l₁ a₁) = tagB ps nx m d t t′ l₀ a₀ l₁ a₁ (d ≡ᵇ t′) refl
    vtagV ps nx m d t (i ⨾ c)              = v-seq _ _ refl
    vtagV ps nx m d t (jmp l as)           = v-seq _ _ refl
    vtagV ps nx m d t (ret xs)             = v-seq _ _ refl
    vtagV ps nx m d t leave                = v-seq _ _ refl

    -- a SigOp of one answer, then the flag and the branch on it
    vopV : ∀ ps nx m s as rs c → CodeV ps nx m (vop s as rs ⨾ c)
    vopV ps nx m s as [] c = v-seq _ _ refl
    vopV ps nx m s as (a ∷ b ∷ rs) c = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) =
      cmpCV ps nx m (vop s as (a ∷ [])) (vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁)
        (if (a ≡ᵇ a′) ∧ (t ≡ᵇ t′) ∧ once a ∧ once t then cmpOfE (Once.SigOp.Info.SigOpInfo.sem (Once.LinCore.Core.Syntax.Sig.info s)) else nothing)
        _ l₀ a₀ l₁ a₁ noMem as refl (eb-seq _ (eb-brt _ _ _ _ _)) refl
    vopV ps nx m s as (a ∷ []) (vnz t a′ ⨾ i″ ⨾ c″) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vnz t a′ ⨾ jmp l′ as′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vnz t a′ ⨾ ret xs′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vnz t a′ ⨾ leave) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vmov d′ s′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vld d′ p′ j′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vst p′ j′ s′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vaddr d′ p′ j′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (valloc d′ j′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vfree p′ j′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vfreec f′ l′ j′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vlit d′ v′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vtag d′ t′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vcode d′ ℓ′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vop s′ as′ rs′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vz d′ s′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vcall g′ as′ rs′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (vcallc x′ w′ as′ rs′ ⨾ c′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (jmp l′ as′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (brt t″ l₀′ a₀′ l₁′ a₁′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (ret xs′) = v-seq _ _ refl
    vopV ps nx m s as (a ∷ []) (leave) = v-seq _ _ refl

    ifJ : ∀ b {X : Set} {x : Maybe X} {y : X} → (if b then x else nothing) ≡ just y → x ≡ just y
    ifJ true  e = e
    ifJ false ()

    -- a literal folded into the register SigOp after it: the SigOp's (`regM`), or the literal's own code
    regB : ∀ ps nx m d n s as rs c M → M ≡ (if regSigL s (litsM (atH d (ro-lit n)) as) then opRegs (atH d (ro-lit n)) (spillFor s (litsM (atH d (ro-lit n)) as)) as else nothing)
         → codeC ps nx m (vlit {b = int} d (Data.Integer.+ n) ⨾ vop s as rs ⨾ c)
           ≡ orC (regM ps nx m s as rs c M) (consT (insC (vlit {b = int} d (Data.Integer.+ n))) (codeC ps nx m (vop s as rs ⨾ c)))
         → CodeV ps nx m (vlit {b = int} d (Data.Integer.+ n) ⨾ vop s as rs ⨾ c)
    regB ps nx m d n s as []            c M                mq e = v-seq _ _ e
    regB ps nx m d n s as (r ∷ r′ ∷ rs) c M                mq e = v-seq _ _ e
    regB ps nx m d n s as (r ∷ [])      c nothing          mq e = v-seq _ _ e
    regB ps nx m d n s as (r ∷ [])      c (just (cc , ars)) mq e = v-reg (vlit {b = int} d (Data.Integer.+ n)) s as r c (atH d (ro-lit n)) cc ars (ifJ _ (sym mq)) e

    litLV : ∀ ps nx m d n s as rs c → Fu.LitV (atH d (ro-lit n)) s as rs c
          → codeC ps nx m (vlit {b = int} d (Data.Integer.+ n) ⨾ vop s as rs ⨾ c)
            ≡ orC (litM ps nx m (atH d (ro-lit n)) s as rs c) (consT (insC (vlit {b = int} d (Data.Integer.+ n))) (codeC ps nx m (vop s as rs ⨾ c)))
          → CodeV ps nx m (vlit {b = int} d (Data.Integer.+ n) ⨾ vop s as rs ⨾ c)
    litLV ps nx m d n s as .(a ∷ []) .(vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁) (Fu.lv-cmp a t a′ t′ l₀ a₀ l₁ a₁) e =
      cmpCV ps nx m (vlit {b = int} d (Data.Integer.+ n)) (vop s as (a ∷ []) ⨾ vnz t a′ ⨾ brt t′ l₀ a₀ l₁ a₁)
        (if (a ≡ᵇ a′) ∧ (t ≡ᵇ t′) ∧ once a ∧ once t then cmpOfE (Once.SigOp.Info.SigOpInfo.sem (Once.LinCore.Core.Syntax.Sig.info s)) else nothing)
        _ l₀ a₀ l₁ a₁ (atH d (ro-lit n)) as refl (eb-seq _ (eb-seq _ (eb-brt _ _ _ _ _))) e
    litLV ps nx m d n s as rs c (Fu.lv-reg lq kq) e =
      regB ps nx m d n s as rs c _ refl (trans e (cong (λ z → orC z (consT (insC (vlit {b = int} d (Data.Integer.+ n))) (codeC ps nx m (vop s as rs ⨾ c)))) (lq ps nx m)))

    litB : ∀ ps nx m d n s as rs c b → (once d ∧ memN d as ∧ (n Data.Nat.<ᵇ 2147483648)) ≡ b → CodeV ps nx m (vlit {b = int} d (Data.Integer.+ n) ⨾ vop s as rs ⨾ c)
    litB ps nx m d n s as rs c true  e =
      litLV ps nx m d n s as rs c (Fu.litV (atH d (ro-lit n)) s as rs c)
        (cong (λ b → orC (if b then litM ps nx m (atH d (ro-lit n)) s as rs c else nothing) (consT (insC (vlit {b = int} d (Data.Integer.+ n))) (codeC ps nx m (vop s as rs ⨾ c)))) e)
    litB ps nx m d n s as rs c false e =
      v-seq _ _ (cong (λ b → orC (if b then litM ps nx m (atH d (ro-lit n)) s as rs c else nothing) (consT (insC (vlit {b = int} d (Data.Integer.+ n))) (codeC ps nx m (vop s as rs ⨾ c)))) e)

    vlitV : ∀ ps nx m {b} d (v : Lit b) c → CodeV ps nx m (vlit d v ⨾ c)
    vlitV ps nx m {float} d v c = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.-[1+ n ]) c = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vop s as rs ⨾ c) = litB ps nx m d n s as rs c _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vmov d′ s′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vld d′ p′ j′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vst p′ j′ s′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vaddr d′ p′ j′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (valloc d′ j′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vfree p′ j′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vfreec f′ l′ j′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vlit d′ v′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vtag d′ t′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vcode d′ ℓ′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vnz d′ s′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vz d′ s′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vcall g′ as′ rs′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (vcallc x′ w′ as′ rs′ ⨾ c′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (jmp l′ as′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (brt t″ l₀′ a₀′ l₁′ a₁′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (ret xs′) = v-seq _ _ refl
    vlitV ps nx m {int} d (Data.Integer.+ n) (leave) = v-seq _ _ refl

  codeV : ∀ ps nx m i c → CodeV ps nx m (i ⨾ c)
  codeV ps nx m (vld h p j)        c = vldV ps nx m h p j c
  codeV ps nx m (vmov d s)         c = v-seq _ _ refl
  codeV ps nx m (vst p j s)        c = v-seq _ _ refl
  codeV ps nx m (vaddr d p j)      c = v-seq _ _ refl
  codeV ps nx m (valloc d j)       c = v-seq _ _ refl
  codeV ps nx m (vfree p j)        c = v-seq _ _ refl
  codeV ps nx m (vfreec f l j)     c = v-seq _ _ refl
  codeV ps nx m (vlit d v)         c = vlitV ps nx m d v c
  codeV ps nx m (vtag d t)         c = vtagV ps nx m d t c
  codeV ps nx m (vcode d ℓ)        c = v-seq _ _ refl
  codeV ps nx m (vop s as rs)      c = vopV ps nx m s as rs c
  codeV ps nx m (vnz d s)          c = v-seq _ _ refl
  codeV ps nx m (vz d s)           c = v-seq _ _ refl
  codeV ps nx m (vcall g as rs)    c = v-seq _ _ refl
  codeV ps nx m (vcallc x w as rs) c = v-seq _ _ refl

  -- ★ the counter only grows
  brtKM : ∀ nx m pre bj l₀ l₁ J₀ J₁ → m ≤ proj₂ (brtK nx m pre bj l₀ l₁ J₀ J₁)
  brtKM nx m pre bj l₀ l₁ []       []       = Data.Nat.Properties.≤-refl
  brtKM nx m pre bj l₀ l₁ []       (j ∷ js) = Data.Nat.Properties.≤-refl
  brtKM nx m pre bj l₀ l₁ (i ∷ is) []       = Data.Nat.Properties.≤-refl
  brtKM nx m pre bj l₀ l₁ (i ∷ is) (j ∷ js) = Data.Nat.Properties.n≤1+n m

  brtM : ∀ nx m t l₀ l₁ J₀ J₁ → m ≤ proj₂ (brtC nx m t l₀ l₁ J₀ J₁)
  brtM nx m t = brtKM nx m (testC t) (br t)

  codeM : ∀ ps nx m c → m ≤ proj₂ (codeC ps nx m c)
  viewM : ∀ ps nx m c → CodeV ps nx m c → m ≤ proj₂ (codeC ps nx m c)
  codeM ps nx m (i ⨾ c)             = viewM ps nx m (i ⨾ c) (codeV ps nx m i c)
  codeM ps nx m (jmp l as)          = Data.Nat.Properties.≤-refl
  codeM ps nx m (brt t l₀ a₀ l₁ a₁) = brtM nx m t l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁)
  codeM ps nx m (ret xs)            = Data.Nat.Properties.≤-refl
  codeM ps nx m leave               = Data.Nat.Properties.≤-refl
  viewM ps nx m .(i ⨾ c) (v-seq i c e) = subst (λ r → m ≤ proj₂ r) (sym e) (codeM ps nx m c)
  viewM ps nx m .(i ⨾ (vop s as (r ∷ []) ⨾ c)) (v-reg i s as r c mf cc ars eo e) =
    subst (λ r′ → m ≤ proj₂ r′) (sym e) (codeM ps nx m c)
  viewM ps nx m .(i ⨾ c) (v-jmp i c b l a ar e) = subst (λ r′ → m ≤ proj₂ r′) (sym e) Data.Nat.Properties.≤-refl
  viewM ps nx m .(i ⨾ c) (v-brk i c mf as pre o r x l₀ a₀ l₁ a₁ eo eb e) =
    subst (λ r′ → m ≤ proj₂ r′) (sym e) (brtKM nx m pre (brc o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁))

  -- ★ the instruction forms
  record QI (Q : AbstractInstr → Set) : Set₁ where
    field
      q-ld    : ∀ src r → Q (instr-load src r)
      q-st    : ∀ r p → Q (instr-store r p)
      q-alloc : ∀ r j → Q (instr-alloc-heap r j)
      q-free  : ∀ j → Q (instr-free-heap j)
      q-chain : ∀ j → Q (instr-free-chain j)
      q-op    : ∀ op → Q (instr-reg-op op)
      q-sig   : ∀ {A₀ B₀ : Once.Spec.Type.Ty 0} (si : Once.SigOp.Info.SigOpInfo A₀ B₀) → Q (instr-sigop si)
      q-lit   : ∀ {b} (v : Lit b) → Q (ldConst v)
      q-call  : ∀ f → Q (instr-ctrl (c-call-fn f))
      q-cc    : Q instr-call-closure
      q-sv    : Q instr-save-closure-reg
      q-jmp   : ∀ ℓ → Q (instr-ctrl (c-jmp ℓ))
      q-br    : ∀ r z ℓ → Q (instr-ctrl (c-branch-reg r z ℓ))
      q-ret   : Q (instr-ctrl (c-ret fb))
      q-lv    : Q (instr-ctrl c-leave)

  module _ {Q : AbstractInstr → Set} (I : QI Q) where
    open QI I

    LQ : O.LSQ Q
    LQ = record { q-ld = q-ld ; q-st = q-st ; q-sig = q-sig }

    iteQ : ∀ b {xs ys : AbstractTrace} → All Q xs → All Q ys → All Q (if b then xs else ys)
    iteQ true  p q = p
    iteQ false p q = q

    synQ : ∀ {i} → F.SynI i → All Q (insC i)
    synQ = F.synQ {Q} q-ld (λ _ _ → q-st _ _) q-alloc q-free q-op q-lit

    getQ : ∀ r n → Q (get r n)
    getQ = F.get-Q {Q} q-ld (λ _ _ → q-st _ _) q-alloc q-free q-op q-lit

    vopBufQ : ∀ s as rs → All Q (vopBuf s as rs)
    vopBufQ s as rs =
      let kA = Once.LinCore.VCode.Compile.Emit.Emit.kind fmt ldConst k ro (Once.SigOp.Info.SigOpInfo.baseA (Once.LinCore.Core.Syntax.Sig.info s))
          kB = Once.LinCore.VCode.Compile.Emit.Emit.kind fmt ldConst k ro (Once.SigOp.Info.SigOpInfo.conB (Once.LinCore.Core.Syntax.Sig.info s))
          a  = Data.List.length as
      in ++⁺ (O.toBuf-all LQ 0 as) (++⁺ (O.argC-all LQ kA as) (++⁺ (O.ansC-all LQ kB a) (q-sig _ ∷ O.outC-all LQ kB a rs)))

    -- the operands' loads (D628, D635/D637)
    consRQ : ∀ r t mx {c ars} → All Q t → (∀ {c′ ars′} → mx ≡ just (c′ , ars′) → All Q c′) → consR r t mx ≡ just (c , ars) → All Q c
    consRQ r t (just (c′ , rs′)) qt kq refl = ++⁺ qt (kq refl)
    consRQ r t nothing           qt kq ()

    opRegsQ : ∀ mf free as {c ars} → opRegs mf free as ≡ just (c , ars) → All Q c
    opAtQ   : ∀ mf mo a free as {c ars} → opAt mf mo a free as ≡ just (c , ars) → All Q c
    opKnQ   : ∀ mf b o free as {c ars} → opKn mf b o free as ≡ just (c , ars) → All Q c
    opLdQ   : ∀ mf src free as {c ars} → opLd mf src free as ≡ just (c , ars) → All Q c
    opRegsQ mf free []       refl = []
    opRegsQ mf free (a ∷ as) e    = opAtQ mf (mf a) a free as e
    opAtQ mf (just o)        a free as e = opKnQ mf (okO o) o free as e
    opAtQ mf nothing         a free as e = go (inReg a) e
      where
        go : ∀ b {c ars} → (if b then consR (ro-reg (gp a)) [] (opRegs mf free as) else opLd mf (s-word (p-slot (sl a))) free as) ≡ just (c , ars)
           → All Q c
        go true  e′ = consRQ (ro-reg (gp a)) [] (opRegs mf free as) [] (opRegsQ mf free as) e′
        go false e′ = opLdQ mf (s-word (p-slot (sl a))) free as e′
    opKnQ mf true  o free as e = consRQ o [] (opRegs mf free as) [] (opRegsQ mf free as) e
    opKnQ mf false o free as e = opLdQ mf (srcO o) free as e
    opLdQ mf src []       as ()
    opLdQ mf src (f ∷ fs) as e = consRQ (ro-reg f) (instr-load src f ∷ []) (opRegs mf fs as) (q-ld _ _ ∷ []) (opRegsQ mf fs as) e

    vopRegQ : ∀ s as rs mx → (∀ {c ars} → mx ≡ just (c , ars) → All Q c) → All Q (vopReg s as rs mx)
    vopRegQ s as []            mx                kq = vopBufQ s as []
    vopRegQ s as (r ∷ [])      nothing           kq = vopBufQ s as (r ∷ [])
    vopRegQ s as (r ∷ [])      (just (c , ars))  kq = ++⁺ (kq refl) (iteQ (inReg r) (q-op _ ∷ []) (q-op _ ∷ q-st _ _ ∷ []))
    vopRegQ s as (r ∷ r′ ∷ rs) mx                kq = vopBufQ s as (r ∷ r′ ∷ rs)

    -- ★ an instruction's code
    -- (D778) a call's words: in the registers when they fit, else through the buffer
    areaQ : ∀ r → All Q (areaIf r)
    areaQ true  = []
    areaQ false = q-ld _ _ ∷ q-ld _ _ ∷ []

    passQ : ∀ as rs → All Q (callPass as rs)
    passQ as rs = iteQ (inRegsN (Data.List.length as)) (++⁺ (RS.toRegs-all LQ as) (areaQ (inRegsN (Data.List.length rs)))) (++⁺ (O.toBuf-all LQ 0 as) (q-ld _ _ ∷ q-ld _ _ ∷ []))

    backQ : ∀ rs → All Q (callBack rs)
    backQ rs = iteQ (inRegsN (Data.List.length rs)) (RS.fromRegs-all LQ rs) (O.fromBuf-all LQ 0 rs)

    insQ : ∀ i → All Q (insC i)
    insQ (vmov d s)         = synQ (F.s-mov d s)
    insQ (vld d p j)        = synQ (F.s-ld d p j)
    insQ (vaddr d p j)      = synQ (F.s-addr d p j)
    insQ (valloc d j)       = synQ (F.s-alloc d j)
    insQ (vfree p j)        = synQ (F.s-free p j)
    insQ (vlit d v)         = synQ (F.s-lit d v)
    insQ (vtag d t)         = synQ (F.s-tag d t)
    insQ (vcode d ℓ)        = synQ (F.s-code d ℓ)
    insQ (vnz d s)          = synQ (F.s-nz d s)
    insQ (vz d s)           = synQ (F.s-z d s)
    insQ (vst p j s)        = ++⁺ (F.base-Q {Q} q-ld (λ _ _ → q-st _ _) q-alloc q-free q-op q-lit p)
                                  (iteQ (inReg s) (q-st _ _ ∷ []) (q-ld _ _ ∷ q-st _ _ ∷ []))
    insQ (vfreec f l j)     = getQ Output f ∷ getQ Input1 l ∷ q-chain j ∷ []
    insQ (vop s as rs)      = iteQ (regSig s) (vopRegQ s as rs _ (opRegsQ noMem (spillFor s (litsM noMem as)) as)) (vopBufQ s as rs)
    insQ (vcall f as rs)    = ++⁺ (passQ as rs) (q-call f ∷ backQ rs)
    insQ (vcallc c w as rs) = getQ Input1 c ∷ q-ld _ _ ∷ q-ld _ _ ∷ q-sv ∷ ++⁺ (passQ as rs) (q-cc ∷ backQ rs)

    -- ★ a jump: its moves (the checked sequence, or the buffer), its jump or none
    movesQ : ∀ ps l as → All Q (movesTo ps l as)
    movesQ ps l as = go (pmOK (pairsA as (ps l)) (pmSeq (pairsL as (ps l))))
      where
        go : ∀ b → All Q (if b then movesL (pmSeq (pairsL as (ps l))) else bufMoves as (ps l))
        go true  = PM.movesL-all q-ld q-st (pmSeq (pairsL as (ps l)))
        go false = ++⁺ (O.toBuf-all LQ 0 (proj₁ (differ as (ps l)))) (O.fromBuf-all LQ 0 (proj₂ (differ as (ps l))))

    gotoQ : ∀ nx l → All Q (goto nx l)
    gotoQ nx l = iteQ (l ≡ᵇ nx) [] (q-jmp _ ∷ [])

    jumpQ : ∀ ps nx l as → All Q (jumpTo ps nx l as)
    jumpQ ps nx l as = ++⁺ (movesQ ps l as) (gotoQ nx l)

    testQ : ∀ t → All Q (testC t)
    testQ t = iteQ (inReg t) [] (q-ld _ _ ∷ [])

    -- the stub's label: only where both sides have moves
    Stub : ℕ → AbstractTrace → AbstractTrace → Set
    Stub m (_ ∷ _) (_ ∷ _) = Q (instr-ctrl (c-label (lab m)))
    Stub m []      _       = Data.Unit.⊤
    Stub m (_ ∷ _) []      = Data.Unit.⊤

    stubOf : ∀ m J₀ J₁ → Q (instr-ctrl (c-label (lab m))) → Stub m J₀ J₁
    stubOf m []       _        q = tt
    stubOf m (_ ∷ _)  []       q = tt
    stubOf m (_ ∷ _)  (_ ∷ _)  q = q

    brtKQ : ∀ nx m pre bj l₀ l₁ J₀ J₁ → All Q pre → (∀ z ℓ → Q (bj z ℓ)) → All Q J₀ → All Q J₁ → Stub m J₀ J₁
          → All Q (proj₁ (brtK nx m pre bj l₀ l₁ J₀ J₁))
    brtKQ nx m pre bj l₀ l₁ []       []       qp qb Q₀ Q₁ s = ++⁺ qp (iteQ (l₀ ≡ᵇ nx) (qb _ _ ∷ []) (qb _ _ ∷ gotoQ nx l₁))
    brtKQ nx m pre bj l₀ l₁ []       (j ∷ js) qp qb Q₀ Q₁ s = ++⁺ qp (qb _ _ ∷ ++⁺ Q₁ (gotoQ nx l₁))
    brtKQ nx m pre bj l₀ l₁ (i ∷ is) []       qp qb Q₀ Q₁ s = ++⁺ qp (qb _ _ ∷ ++⁺ Q₀ (gotoQ nx l₀))
    brtKQ nx m pre bj l₀ l₁ (i ∷ is) (j ∷ js) qp qb Q₀ Q₁ s = ++⁺ qp (qb _ _ ∷ ++⁺ Q₁ (q-jmp _ ∷ s ∷ ++⁺ Q₀ (gotoQ nx l₀)))

    brtQ : ∀ nx m t l₀ l₁ J₀ J₁ → All Q J₀ → All Q J₁ → Stub m J₀ J₁ → All Q (proj₁ (brtC nx m t l₀ l₁ J₀ J₁))
    brtQ nx m t l₀ l₁ J₀ J₁ = brtKQ nx m (testC t) (br t) l₀ l₁ J₀ J₁ (testQ t) (λ z ℓ → q-br _ z ℓ)

    retOutQ : ∀ j xs → All Q (retOut j xs)
    retOutQ j []       = []
    retOutQ j (n ∷ ns) = ++⁺ (iteQ (inReg n) (q-st _ _ ∷ []) (q-ld _ _ ∷ q-st _ _ ∷ [])) (retOutQ (suc j) ns)

    -- ★★ a code from counter `m` (its one stub `lab m`)
    codeQ : ∀ ps nx m c → Q (instr-ctrl (c-label (lab m))) → All Q (proj₁ (codeC ps nx m c))
    viewQ : ∀ ps nx m c → Q (instr-ctrl (c-label (lab m))) → CodeV ps nx m c → All Q (proj₁ (codeC ps nx m c))
    codeQ ps nx m (i ⨾ c)             qs = viewQ ps nx m (i ⨾ c) qs (codeV ps nx m i c)
    codeQ ps nx m (jmp l as)          qs = jumpQ ps nx l as
    codeQ ps nx m (brt t l₀ a₀ l₁ a₁) qs = brtQ nx m t l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (movesQ ps l₀ a₀) (movesQ ps l₁ a₁) (stubOf m (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) qs)
    codeQ ps nx m (ret xs)            qs = ++⁺ (iteQ (inRegsN (Data.List.length xs)) (RS.toRegs-all LQ xs) (q-ld _ _ ∷ retOutQ 0 xs)) (q-ret ∷ [])
    codeQ ps nx m leave               qs = q-lv ∷ []
    viewQ ps nx m .(i ⨾ c) qs (v-seq i c e) = subst (λ r → All Q (proj₁ r)) (sym e) (++⁺ (insQ i) (codeQ ps nx m c qs))
    viewQ ps nx m .(i ⨾ (vop s as (r ∷ []) ⨾ c)) qs (v-reg i s as r c mf cc ars eo e) =
      subst (λ r′ → All Q (proj₁ r′)) (sym e)
            (++⁺ (vopRegQ s as (r ∷ []) (just (cc , ars)) (λ { refl → opRegsQ _ _ as eo })) (codeQ ps nx m c qs))
    viewQ ps nx m .(i ⨾ c) qs (v-jmp i c b l a ar e) =
      subst (λ r′ → All Q (proj₁ r′)) (sym e) (++⁺ (iteQ b [] (insQ i)) (jumpQ ps nx l a))
    viewQ ps nx m .(i ⨾ c) qs (v-brk i c mf as pre o r x l₀ a₀ l₁ a₁ eo eb e) =
      subst (λ r′ → All Q (proj₁ r′)) (sym e)
            (brtKQ nx m pre (brc o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (opRegsQ mf spillRegs as eo) (λ z ℓ → q-br _ z ℓ)
                   (movesQ ps l₀ a₀) (movesQ ps l₁ a₁) (stubOf m (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) qs))

module Body (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (ldNE : ∀ {b} (v : Lit b) → NE (ldConst v))
            (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN)
  open InFun owner B fb col us
  private
    module CQ = CodeQ ldConst k ro owner B fb col us
  module F = Once.LinCore.VCode.Emit.Assemble.Forms fmt {FS} ldConst k ro B owner fb col us

  QNE : CQ.QI NE
  QNE = record { q-ld = λ _ _ → refl ; q-st = λ _ _ → refl ; q-alloc = λ _ _ → refl ; q-free = λ _ → refl ; q-chain = λ _ → refl
               ; q-op = λ _ → refl ; q-sig = λ _ → refl ; q-lit = ldNE ; q-call = λ _ → refl ; q-cc = refl ; q-sv = refl
               ; q-jmp = λ _ → refl ; q-br = λ _ _ _ → refl ; q-ret = refl ; q-lv = refl }

  -- ★ a code's
  codeNE : ∀ ps nx m c → All NE (proj₁ (codeC ps nx m c))
  codeNE ps nx m c = CQ.codeQ QNE ps nx m c refl

  -- ★ the blocks', the parameters' copy-in, a body's
  blocksNE : ∀ ps l m bs → All NE (blocksC ps l m bs)
  blocksNE ps l m []       = []
  blocksNE ps l m (b ∷ bs) = refl ∷ ++⁺ (codeNE ps (suc l) m (VBlock.body b)) (blocksNE ps (suc l) _ bs)

  paramsNE : ∀ j ns → All NE (paramsIn j ns)
  paramsNE j []       = []
  paramsNE j (n ∷ ns) = ++⁺ (F.into-Q {NE} (λ _ _ → refl) (λ _ _ → refl) (λ _ _ → refl) (λ _ → refl) (λ _ → refl) ldNE n _) (paramsNE (suc j) ns)

  -- (D778) the entry's parameters in
  entryNE : ∀ prs → All NE (if inRegsN (Data.List.length prs) then regsToNames prs else paramsIn 0 prs)
  entryNE prs = CQ.iteQ QNE (inRegsN (Data.List.length prs)) (CQ.RS.fromRegs-all (CQ.LQ QNE) prs) (paramsNE 0 prs)

  bodyNE : ∀ f → All NE (bodyC f)
  bodyNE f = ++⁺ (codeNE _ 0 _ (VFun.entry f)) (blocksNE _ 0 _ (VFun.blocks f))

----------------------------------------------------------------------
-- ★★ (D592) THE ENTRIES: the call's scan finds a function where `findFn` does, its code there
----------------------------------------------------------------------

open FlatMachine {FS} using (ft-go; ft-at; ft-match; find-entry; ft-go-++-miss)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At; At-++ˡ; At-++ʳ; At-∷)
open import Once.CCC.Label using (_≟ᴱ_; _≡ᵇᴱ_)
open import Relation.Nullary using (does)
open import Data.Maybe.Base using (Maybe; just)
open import Relation.Binary.PropositionalEquality.Core using (sym; trans; cong; cong₂; subst)
import Data.Nat.Properties
import Data.Nat

-- a trace with no entry: the scan misses
ne-go : ∀ {q} xs i → All NE xs → ft-go xs q i ≡ nothing
ne-go []       i []       = refl
ne-go {q} (x ∷ xs) i (p ∷ ps) = trans (cong (λ mo → ft-at mo xs q i) p) (ne-go xs (suc i) ps)

module Entries (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (free : EntryId → Bool) (ldNE : ∀ {b} (v : Lit b) → NE (ldConst v))
               (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; colOf; usesF; module InFun; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (funC; funsC; progC; frOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)

  saveNE : ∀ b B′ → All NE (saveIf b B′)
  saveNE true  B′ = []
  saveNE false B′ = refl ∷ refl ∷ []

  -- a function's code but its entry: no entry
  restNE : ∀ f → All NE (Data.List.drop 1 (funC f))
  restNE f = ++⁺ (saveNE (inRegsN (retsF f)) (bufOf f)) (++⁺ (B.entryNE (VFun.params f)) (B.bodyNE f))
    where module B = Body ldConst k ro ldNE (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)

  private
    len-funC : ∀ f → Data.List.length (funC f) ≡ suc (Data.List.length (Data.List.drop 1 (funC f)))
    len-funC f = refl

  -- ★ from `pc` on the functions `fs`: the scan finds `q` where `findFn` does
  entry-go : ∀ {img} q fs pc {F} → findFn fs q ≡ just F → At img pc (funsC fs)
           → Σ ℕ λ j → ft-go (funsC fs) q pc ≡ just j × At img j (funC F)
  entry-go {img} q (f ∷ fs) pc {F} e at = go (does (VFun.name f ≟ᴱ q)) refl e
    where
      rest = Data.List.drop 1 (funC f)
      go : ∀ b → does (VFun.name f ≟ᴱ q) ≡ b → (if b then just f else findFn fs q) ≡ just F
         → Σ ℕ λ j → ft-go (funsC (f ∷ fs)) q pc ≡ just j × At img j (funC F)
      go true  d refl = pc , cong (λ b → ft-match b (rest ++ funsC fs) q pc) d , At-++ˡ img pc (funC f) (funsC fs) at
      go false d e′   =
        let r = entry-go {img} q fs (Data.List.length (funC f) + pc) e′
                  (subst (λ p → At img p (funsC fs)) (Data.Nat.Properties.+-comm pc (Data.List.length (funC f)))
                         (At-++ʳ img pc (funC f) (funsC fs) at))
        in proj₁ r
           , trans (cong (λ b → ft-match b (rest ++ funsC fs) q pc) d)
               (trans (ft-go-++-miss rest (funsC fs) q (suc pc) (ne-go rest (suc pc) (restNE f)))
                 (trans (cong (ft-go (funsC fs) q) (Data.Nat.Properties.+-suc (Data.List.length rest) pc))
                        (proj₁ (proj₂ r))))
           , proj₂ (proj₂ r)

  -- ★★ the program's image: a function `findFn` finds, the call's scan finds at its code
  entryAt : ∀ mainF VP q {F} → findFn VP q ≡ just F
          → Σ ℕ λ j → find-entry (progC mainF VP) q ≡ just j × At (progC mainF VP) j (funC F)
  entryAt mainF VP q e =
    let img = progC mainF VP
        bm  = InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
        L   = Data.List.length bm
        at₀ : At img 1 (bm ++ funsC VP)
        at₀ = At-∷ img 0 _ (bm ++ funsC VP) (λ j i q′ → q′)
        at₁ = subst (λ p → At img p (funsC VP)) (Data.Nat.Properties.+-comm 1 L) (At-++ʳ img 1 bm (funsC VP) at₀)
        r   = entry-go {img} q VP (L + 1) e at₁
        mB  = Body.bodyNE ldConst k ro ldNE (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF
    in proj₁ r , trans (ft-go-++-miss bm (funsC VP) q 1 (ne-go bm 1 mB)) (proj₁ (proj₂ r)) , proj₂ (proj₂ r)

----------------------------------------------------------------------
-- ★★ (D593) THE LABELS, part 1: a code's output has no label but its branches' stubs (`lab m′`, `m′` at least
-- the counter it starts from), and its counter only grows
----------------------------------------------------------------------

open FlatMachine {FS} using (label-of?)
open import Once.CCC.Label using (LabelId; _≡ᵇᴵ_)
open import Data.Nat using (_≤_)

open import Once.LinCore.Machine.LabelCount {FS} using (NL; nl; module NL; bit; cnt; cnt-++; cnt-NL; cntI; cntI-split; cntI-≤1)

module Labels (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
              (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing)
              (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (L : LabelId) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us
  private
    module CQ = CodeQ ldConst k ro owner B fb col us
  module F = Once.LinCore.VCode.Emit.Assemble.Forms fmt {FS} ldConst k ro B owner fb col us

  private
    no : ∀ {x} → label-of? x ≡ nothing → NL L x
    no e = nl (λ m q → absurd m (trans (sym e) q))
      where
        absurd : ∀ m → nothing ≡ just m → (m ≡ᵇᴵ L) ≡ false
        absurd m ()

  QNL : CQ.QI (NL L)
  QNL = record { q-ld = λ _ _ → no refl ; q-st = λ _ _ → no refl ; q-alloc = λ _ _ → no refl ; q-free = λ _ → no refl
               ; q-chain = λ _ → no refl ; q-op = λ _ → no refl ; q-sig = λ _ → no refl ; q-lit = λ v → no (ldNL v)
               ; q-call = λ _ → no refl ; q-cc = no refl ; q-sv = no refl ; q-jmp = λ _ → no refl ; q-br = λ _ _ _ → no refl
               ; q-ret = no refl ; q-lv = no refl }

  insNL : ∀ i → All (NL L) (insC i)
  insNL = CQ.insQ QNL

  jumpNL : ∀ ps nx l as → All (NL L) (jumpTo ps nx l as)
  jumpNL = CQ.jumpQ QNL

  retNL : ∀ j xs → All (NL L) (retOut j xs)
  retNL = CQ.retOutQ QNL

  iteNL : ∀ b {xs ys : AbstractTrace} → All (NL L) xs → All (NL L) ys → All (NL L) (if b then xs else ys)
  iteNL = CQ.iteQ QNL

  -- (D778) the words moved through the registers
  toRegsNL : ∀ xs → All (NL L) (namesToRegs xs)
  toRegsNL = CQ.RS.toRegs-all (CQ.LQ QNL)

  fromRegsNL : ∀ rs → All (NL L) (regsToNames rs)
  fromRegsNL = CQ.RS.fromRegs-all (CQ.LQ QNL)

  -- ★ a code from counter `m`: no label `L`, when `L` is no stub from `m` on; its counter past `m`
  codeNL : ∀ ps nx m c → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ L) ≡ false) → All (NL L) (proj₁ (codeC ps nx m c))
  codeNL ps nx m c h = CQ.codeQ QNL ps nx m c (nl stub)
    where
      stub : ∀ m′ → just (lab m) ≡ just m′ → (m′ ≡ᵇᴵ L) ≡ false
      stub m′ refl = h m Data.Nat.Properties.≤-refl

  code-m : ∀ ps nx m c → m ≤ proj₂ (codeC ps nx m c)
  code-m = CQ.codeM

----------------------------------------------------------------------
-- ★ (D594) the labels apart: `labOf` is injective (an owner's path keeps a function's labels off a closure's)
----------------------------------------------------------------------

open import Once.CCC.Label using (mkLabelId; module LabelId; e-fn; e-thunk; ≡ᵇᴵ-true)
open Once.LinCore.VCode.Compile.Emit fmt using (labOf)
open import Relation.Binary.PropositionalEquality.Core using (_≢_)
open import Data.Empty using (⊥)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.List.Properties

private
  len-∷ʳ : ∀ (xs : List ℕ) x → [] ≢ xs ++ x ∷ []
  len-∷ʳ [] x ()
  len-∷ʳ (_ ∷ _) x ()

  idx-suc : ∀ {a b} → suc a ≡ suc b → a ≡ b
  idx-suc refl = refl

labOf-inj : ∀ o o′ l l′ → labOf o l ≡ labOf o′ l′ → o ≡ o′ × l ≡ l′
labOf-inj (e-fn f) (e-fn g) l l′ e = cong e-fn (cong LabelId.owner e) , idx-suc (cong LabelId.idx e)
labOf-inj (e-fn f) (e-thunk ℓ) l l′ e = Data.Empty.⊥-elim (len-∷ʳ (LabelId.path ℓ) (LabelId.idx ℓ) (cong LabelId.path e))
  where import Data.Empty
labOf-inj (e-thunk ℓ) (e-fn g) l l′ e = Data.Empty.⊥-elim (len-∷ʳ (LabelId.path ℓ) (LabelId.idx ℓ) (sym (cong LabelId.path e)))
  where import Data.Empty
labOf-inj (e-thunk ℓ) (e-thunk ℓ′) l l′ e =
  let pi = Data.List.Properties.∷ʳ-injective (LabelId.path ℓ) (LabelId.path ℓ′) (cong LabelId.path e)
  in cong e-thunk (lab-eq (cong LabelId.owner e) (proj₁ pi) (proj₂ pi)) , idx-suc (cong LabelId.idx e)
  where
    lab-eq : ∀ {a b} → LabelId.owner ℓ ≡ a → LabelId.path ℓ ≡ b → LabelId.idx ℓ ≡ LabelId.idx ℓ′ → ℓ ≡ mkLabelId a b (LabelId.idx ℓ′)
    lab-eq refl refl q = cong (mkLabelId (LabelId.owner ℓ) (LabelId.path ℓ)) q

-- ★ two labels of different owners or indices: the scan's test false
labOf-apart : ∀ o o′ l l′ → (o ≢ o′ ⊎ l ≢ l′) → (labOf o l ≡ᵇᴵ labOf o′ l′) ≡ false
labOf-apart o o′ l l′ d = go (labOf o l ≡ᵇᴵ labOf o′ l′) refl
  where
    go : ∀ b → (labOf o l ≡ᵇᴵ labOf o′ l′) ≡ b → (labOf o l ≡ᵇᴵ labOf o′ l′) ≡ false
    go true  e = Data.Empty.⊥-elim (bad (labOf-inj o o′ l l′ (≡ᵇᴵ-true _ _ e)) d)
      where
        import Data.Empty
        bad : o ≡ o′ × l ≡ l′ → (o ≢ o′ ⊎ l ≢ l′) → ⊥
        bad (p , q) (inj₁ n) = n p
        bad (p , q) (inj₂ n) = n q
    go false e = e

----------------------------------------------------------------------
-- ★★ (D595) THE BLOCK LABELS: the jump's scan finds block `l` of the running function, its code after it
----------------------------------------------------------------------

open FlatMachine {FS} using (fl-go; fl-at; fl-label-match; find-label; fl-go-++-miss; fetch)
open import Once.CCC.Label using (≡ᵇᴵ-refl)

-- a trace with no label `L`: the scan misses
nl-go : ∀ {L} xs i → All (NL L) xs → fl-go xs L i ≡ nothing
nl-go []       i []       = refl
nl-go {L} (x ∷ xs) i (p ∷ ps) = go (label-of? x) refl
  where
    go : ∀ mo → label-of? x ≡ mo → fl-at mo xs L i ≡ nothing
    go nothing  e = nl-go xs (suc i) ps
    go (just m) e = trans (cong (λ b → fl-label-match b xs L i) (NL.nl-f p m e)) (nl-go xs (suc i) ps)

module BlockLabels (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
                   (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing)
                   (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN)
  open InFun owner B fb col us
  private
    module LB (L : LabelId) = Labels ldConst k ro ldNL owner B fb col us L

  -- the blocks from label `l`, counter `m`: no label `L`, when no block label and no stub from `m` is `L`
  blocksNL : ∀ L ps l m bs → (∀ l′ → l ≤ l′ → (lab l′ ≡ᵇᴵ L) ≡ false) → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ L) ≡ false)
           → All (NL L) (blocksC ps l m bs)
  blocksNL L ps l m []       hl hm = []
  blocksNL L ps l m (b ∷ bs) hl hm =
    nl (λ m′ e → hd m′ e) ∷ ++⁺ (LB.codeNL L ps (suc l) m (VBlock.body b) hm)
                             (blocksNL L ps (suc l) _ bs (λ l′ q → hl l′ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n l) q))
                                (λ m′ q → hm m′ (Data.Nat.Properties.≤-trans (LB.code-m L ps (suc l) m (VBlock.body b)) q)))
    where
      hd : ∀ m′ → just (lab l) ≡ just m′ → (m′ ≡ᵇᴵ L) ≡ false
      hd m′ refl = hl l Data.Nat.Properties.≤-refl

  -- ★ block `j` from label `l`: the scan for its label `t = l + j` lands on it, its code after; the next label after that
  blocks-go : ∀ {img} ps nb l m bs j t {b} pc → Once.LinCore.VCode.Compile.Alloc.blockAt fmt bs j ≡ just b → l + j ≡ t → l + Data.List.length bs ≡ nb
            → (∀ m′ → m ≤ m′ → (lab m′ ≡ᵇᴵ lab t) ≡ false)
            → At img pc (blocksC ps l m bs)
            → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (blocksC ps l m bs) (lab t) pc ≡ just pcB
                × At img pcB (instr-ctrl (c-label (lab t)) ∷ proj₁ (codeC ps (suc t) labB (VBlock.body b)))
                × (suc t < nb → fetch img (suc pcB + Data.List.length (proj₁ (codeC ps (suc t) labB (VBlock.body b))))
                                ≡ just (instr-ctrl (c-label (lab (suc t)))))
  blocks-go {img} ps nb l m (b ∷ bs) zero t pc refl e ln hm at = subst G (sym tl) (here bs ln at)
    where
      tl : t ≡ l
      tl = trans (sym e) (Data.Nat.Properties.+-identityʳ l)
      G : ℕ → Set
      G z = Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (blocksC ps l m (b ∷ bs)) (lab z) pc ≡ just pcB
              × At img pcB (instr-ctrl (c-label (lab z)) ∷ proj₁ (codeC ps (suc z) labB (VBlock.body b)))
              × (suc z < nb → fetch img (suc pcB + Data.List.length (proj₁ (codeC ps (suc z) labB (VBlock.body b))))
                              ≡ just (instr-ctrl (c-label (lab (suc z)))))
      r = codeC ps (suc l) m (VBlock.body b)
      R = proj₁ r
      here : ∀ bs′ → l + Data.List.length (b ∷ bs′) ≡ nb → At img pc (blocksC ps l m (b ∷ bs′)) → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (blocksC ps l m (b ∷ bs′)) (lab l) pc ≡ just pcB
              × At img pcB (instr-ctrl (c-label (lab l)) ∷ proj₁ (codeC ps (suc l) labB (VBlock.body b)))
              × (suc l < nb → fetch img (suc pcB + Data.List.length (proj₁ (codeC ps (suc l) labB (VBlock.body b))))
                              ≡ just (instr-ctrl (c-label (lab (suc l)))))
      here bs′ ln′ at′ =
        pc , m
        , cong (λ x → fl-label-match x (R ++ blocksC ps (suc l) (proj₂ r) bs′) (lab l) pc) (≡ᵇᴵ-refl (lab l))
        , At-++ˡ img pc (instr-ctrl (c-label (lab l)) ∷ R) (blocksC ps (suc l) (proj₂ r) bs′) at′
        , nxt bs′ ln′ at′
        where
          nxt : ∀ bs″ → l + Data.List.length (b ∷ bs″) ≡ nb → At img pc (blocksC ps l m (b ∷ bs″))
              → suc l < nb → fetch img (suc pc + Data.List.length R) ≡ just (instr-ctrl (c-label (lab (suc l))))
          nxt [] ln″ at″ lt = Data.Empty.⊥-elim (Data.Nat.Properties.<-irrefl (trans (Data.Nat.Properties.+-comm 1 l) ln″) lt)
            where import Data.Empty
          nxt (b′ ∷ bs″) ln″ at″ lt =
            subst (λ p → fetch img p ≡ just (instr-ctrl (c-label (lab (suc l)))))
                  (trans (Data.Nat.Properties.+-identityʳ _) (Data.Nat.Properties.+-suc pc (Data.List.length R)))
                  (At-++ʳ img pc (instr-ctrl (c-label (lab l)) ∷ R) (blocksC ps (suc l) (proj₂ r) (b′ ∷ bs″)) at″ 0 _ refl)
  blocks-go {img} ps nb l m (b′ ∷ bs) (suc j) t pc e q ln hm at =
    let r   = codeC ps (suc l) m (VBlock.body b′)
        R   = proj₁ r
        lt  : l Data.Nat.< t
        lt  = subst (l Data.Nat.<_) q (Data.Nat.Properties.m<m+n l (Data.Nat.s≤s Data.Nat.z≤n))
        ne  : (lab l ≡ᵇᴵ lab t) ≡ false
        ne  = labOf-apart owner owner l t (inj₂ (Data.Nat.Properties.<⇒≢ lt))
        miss = nl-go R (suc pc) (LB.codeNL (lab t) ps (suc l) m (VBlock.body b′) hm)
        q′  : suc l + j ≡ t
        q′  = trans (sym (Data.Nat.Properties.+-suc l j)) q
        ln′ : suc l + Data.List.length bs ≡ nb
        ln′ = trans (sym (Data.Nat.Properties.+-suc l (Data.List.length bs))) ln
        hm′ : ∀ m′ → proj₂ r ≤ m′ → (lab m′ ≡ᵇᴵ lab t) ≡ false
        hm′ m′ le = hm m′ (Data.Nat.Properties.≤-trans (LB.code-m (lab t) ps (suc l) m (VBlock.body b′)) le)
        at₁ : At img (suc pc) (R ++ blocksC ps (suc l) (proj₂ r) bs)
        at₁ = At-∷ img pc _ (R ++ blocksC ps (suc l) (proj₂ r) bs) at
        at₂ = subst (λ p → At img p (blocksC ps (suc l) (proj₂ r) bs)) (Data.Nat.Properties.+-comm (suc pc) (Data.List.length R))
                    (At-++ʳ img (suc pc) R (blocksC ps (suc l) (proj₂ r) bs) at₁)
        IH  = blocks-go {img} ps nb (suc l) (proj₂ r) bs j t (Data.List.length R + suc pc) e q′ ln′ hm′ at₂
    in proj₁ IH , proj₁ (proj₂ IH)
       , trans (cong (λ x → fl-label-match x (R ++ blocksC ps (suc l) (proj₂ r) bs) (lab t) pc) ne)
           (trans (fl-go-++-miss R (blocksC ps (suc l) (proj₂ r) bs) (lab t) (suc pc) miss) (proj₁ (proj₂ (proj₂ IH))))
       , proj₂ (proj₂ (proj₂ IH))

  -- the parameters' copy-in: no label
  paramsNL : ∀ L j ns → All (NL L) (paramsIn j ns)
  paramsNL L j []       = []
  paramsNL L j (n ∷ ns) =
    ++⁺ (Labels.F.into-Q ldConst k ro ldNL owner B fb col us L {NL L} (λ _ _ → nl (λ m ())) (λ _ _ → nl (λ m ())) (λ _ _ → nl (λ m ()))
           (λ _ → nl (λ m ())) (λ _ → nl (λ m ())) (λ v → nl (λ m q → absurd (trans (sym (ldNL v)) q))) n _)
        (paramsNL L (suc j) ns)
    where
      absurd : ∀ {m} → nothing ≡ just m → (m ≡ᵇᴵ L) ≡ false
      absurd ()

  -- (D778) the entry's parameters in: from the registers, or the copy-in
  entryNL : ∀ L prs → All (NL L) (if inRegsN (Data.List.length prs) then regsToNames prs else paramsIn 0 prs)
  entryNL L prs = LB.iteNL L (inRegsN (Data.List.length prs)) (LB.fromRegsNL L prs) (paramsNL L 0 prs)

-- a block found: its index below the blocks' count
blockAt-< : ∀ bs t {b} → Once.LinCore.VCode.Compile.Alloc.blockAt fmt bs t ≡ just b → t Data.Nat.< Data.List.length bs
blockAt-< (b ∷ bs) zero    e = Data.Nat.s≤s Data.Nat.z≤n
blockAt-< (b ∷ bs) (suc t) e = Data.Nat.s≤s (blockAt-< bs t e)

----------------------------------------------------------------------
-- ★★ (D596) the block labels over the image: main's body and the earlier functions hold none of the running
-- function's labels (other owners); in its own code the entry's stubs are past its blocks
----------------------------------------------------------------------

open import Once.CCC.Label using (≡ᵇᴱ-true; ≡ᵇᴱ-refl)

module FunLabels (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (free : EntryId → Bool)
                 (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing) (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; colOf; usesF; module InFun; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (funC; funsC; progC; frOf)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)
  module IF (f : VFun ℕ) = InFun (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)
  module BL (f : VFun ℕ) = BlockLabels ldConst k ro ldNL (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f)
  private
    module LB (f : VFun ℕ) (L : LabelId) = Labels ldConst k ro ldNL (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) L

  psOf : VFun ℕ → ℕ → List ℕ
  psOf f = IF.paramsAt f (VFun.blocks f)

  -- ★ block `t` of `F` (its owner `o`): its label then its code at `pcB` (laid out before block `t+1`), block
  -- `t+1`'s label after it when there is one
  LabTail : AbstractTrace → VFun ℕ → EntryId → ℕ → VBlock ℕ → ℕ → ℕ → Set
  LabTail img F o t b pcB labB =
    At img pcB (instr-ctrl (c-label (labOf o t)) ∷ proj₁ (IF.codeC F (psOf F) (suc t) labB (VBlock.body b)))
    × (suc t Data.Nat.< Data.List.length (VFun.blocks F)
       → fetch img (suc pcB + Data.List.length (proj₁ (IF.codeC F (psOf F) (suc t) labB (VBlock.body b))))
         ≡ just (instr-ctrl (c-label (labOf o (suc t)))))

  -- ★ a function of another owner: none of `o`'s labels
  bodyNL-other : ∀ g o t → VFun.name g ≢ o → All (NL (labOf o t)) (IF.bodyC g g)
  bodyNL-other g o t ne =
    ++⁺ (LB.codeNL g (labOf o t) (psOf g) 0 (Data.List.length (VFun.blocks g)) (VFun.entry g) (λ m′ _ → ap m′))
        (BL.blocksNL g (labOf o t) (psOf g) 0 _ (VFun.blocks g) (λ l′ _ → ap l′) (λ m′ _ → ap m′))
    where
      ap : ∀ x → (labOf (VFun.name g) x ≡ᵇᴵ labOf o t) ≡ false
      ap x = labOf-apart (VFun.name g) o x t (inj₁ ne)

  saveNL : ∀ L b B′ → All (NL L) (saveIf b B′)
  saveNL L true  B′ = []
  saveNL L false B′ = nl (λ m ()) ∷ nl (λ m ()) ∷ []

  funNL-other : ∀ g o t → VFun.name g ≢ o → All (NL (labOf o t)) (funC g)
  funNL-other g o t ne =
    nl (λ m ()) ∷ ++⁺ (saveNL (labOf o t) (inRegsN (retsF g)) (bufOf g))
                      (++⁺ (BL.entryNL g (labOf o t) (VFun.params g)) (bodyNL-other g o t ne))

  -- ★ the running function's own body: the scan for block `t` lands on it
  body-go : ∀ {img} f t {b} pc → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks f) t ≡ just b → At img pc (IF.bodyC f f)
          → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (IF.bodyC f f) (labOf (VFun.name f) t) pc ≡ just pcB
              × LabTail img f (VFun.name f) t b pcB labB
  body-go {img} f t {b} pc e at =
    let bs  = VFun.blocks f
        n   = Data.List.length bs
        L   = labOf (VFun.name f) t
        r   = IF.codeC f (psOf f) 0 n (VFun.entry f)
        E   = proj₁ r
        tn  = blockAt-< bs t e
        hm  : ∀ m′ → n ≤ m′ → (labOf (VFun.name f) m′ ≡ᵇᴵ L) ≡ false
        hm m′ le = labOf-apart (VFun.name f) (VFun.name f) m′ t
                     (inj₂ (λ q → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans tn le) (sym q)))
        miss = nl-go E pc (LB.codeNL f L (psOf f) 0 n (VFun.entry f) hm)
        hm′ : ∀ m′ → proj₂ r ≤ m′ → (labOf (VFun.name f) m′ ≡ᵇᴵ L) ≡ false
        hm′ m′ le = hm m′ (Data.Nat.Properties.≤-trans (LB.code-m f L (psOf f) 0 n (VFun.entry f)) le)
        at₁ = subst (λ p → At img p (IF.blocksC f (psOf f) 0 (proj₂ r) bs)) (Data.Nat.Properties.+-comm pc (Data.List.length E))
                    (At-++ʳ img pc E (IF.blocksC f (psOf f) 0 (proj₂ r) bs) at)
        G   = BL.blocks-go f {img} (psOf f) n 0 (proj₂ r) bs t t (Data.List.length E + pc) e refl refl hm′ at₁
    in proj₁ G , proj₁ (proj₂ G)
       , trans (fl-go-++-miss E (IF.blocksC f (psOf f) 0 (proj₂ r) bs) L pc miss) (proj₁ (proj₂ (proj₂ G)))
       , proj₂ (proj₂ (proj₂ G))

  -- a scan that finds in a prefix finds in the whole
  fl-go-++-hit : ∀ xs ys L i j → fl-go xs L i ≡ just j → fl-go (xs ++ ys) L i ≡ just j
  fl-go-++-hit []       ys L i j ()
  fl-go-++-hit (x ∷ xs) ys L i j e = at-hit (label-of? x) e
    where
      match-hit : ∀ b → fl-label-match b xs L i ≡ just j → fl-label-match b (xs ++ ys) L i ≡ just j
      match-hit true  e′ = e′
      match-hit false e′ = fl-go-++-hit xs ys L (suc i) j e′
      at-hit : ∀ mo → fl-at mo xs L i ≡ just j → fl-at mo (xs ++ ys) L i ≡ just j
      at-hit nothing  e′ = fl-go-++-hit xs ys L (suc i) j e′
      at-hit (just m) e′ = match-hit (m ≡ᵇᴵ L) e′

  private
    ne-of : ∀ a o → does (a ≟ᴱ o) ≡ false → a ≢ o
    ne-of a o d q = absurd (trans (sym d) (subst (λ z → (z ≡ᵇᴱ o) ≡ true) (sym q) (≡ᵇᴱ-refl o)))
      where
        absurd : false ≡ true → ⊥
        absurd ()

  -- ★ over the functions from `pc`: the scan for `o`'s block `t` lands on it in the function `findFn` finds
  label-go : ∀ {img} o fs pc {F} t {b} → findFn fs o ≡ just F → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks F) t ≡ just b
           → At img pc (funsC fs)
           → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (funsC fs) (labOf o t) pc ≡ just pcB
               × LabTail img F o t b pcB labB
  label-go {img} o (f ∷ fs) pc {F} t {b} e eb at = go (does (VFun.name f ≟ᴱ o)) refl e
    where
      L = labOf o t
      go : ∀ x → does (VFun.name f ≟ᴱ o) ≡ x → (if x then just f else findFn fs o) ≡ just F
         → Σ ℕ λ pcB → Σ ℕ λ labB → fl-go (funsC (f ∷ fs)) L pc ≡ just pcB
             × LabTail img F o t b pcB labB
      go true d refl =
        let no  : VFun.name f ≡ o
            no  = ≡ᵇᴱ-true (VFun.name f) o d
            S   = saveIf (inRegsN (retsF f)) (bufOf f)
            P₀  = if inRegsN (Data.List.length (VFun.params f))
                  then IF.regsToNames f (VFun.params f) else IF.paramsIn f 0 (VFun.params f)
            P   = S ++ P₀
            Bd  = IF.bodyC f f
            R   = funsC fs
            at₁ : At img (suc pc) (P ++ Bd)
            at₁ = subst (At img (suc pc)) (sym (Data.List.Properties.++-assoc S P₀ Bd)) (At-∷ img pc _ _ (At-++ˡ img pc (funC f) R at))
            at₂ = subst (λ p → At img p Bd) (Data.Nat.Properties.+-comm (suc pc) (Data.List.length P))
                        (At-++ʳ img (suc pc) P Bd at₁)
            G   = body-go {img} f t (Data.List.length P + suc pc) eb at₂
            asc : (S ++ (P₀ ++ Bd)) ++ R ≡ P ++ (Bd ++ R)
            asc = trans (Data.List.Properties.++-assoc S (P₀ ++ Bd) R)
                    (trans (cong (S ++_) (Data.List.Properties.++-assoc P₀ Bd R)) (sym (Data.List.Properties.++-assoc S P₀ (Bd ++ R))))
            sc  : fl-go (funsC (f ∷ fs)) (labOf (VFun.name f) t) pc ≡ just (proj₁ G)
            sc  = trans (cong (λ z → fl-go z (labOf (VFun.name f) t) (suc pc)) asc)
                    (trans (fl-go-++-miss P (Bd ++ R) (labOf (VFun.name f) t) (suc pc)
                              (nl-go P (suc pc) (++⁺ (saveNL (labOf (VFun.name f) t) (inRegsN (retsF f)) (bufOf f))
                                                     (BL.entryNL f (labOf (VFun.name f) t) (VFun.params f)))))
                           (fl-go-++-hit Bd R (labOf (VFun.name f) t) _ _ (proj₁ (proj₂ (proj₂ G)))))
        in proj₁ G , proj₁ (proj₂ G)
           , subst (λ z → fl-go (funsC (f ∷ fs)) (labOf z t) pc ≡ just (proj₁ G)) no sc
           , subst (λ z → LabTail img f z t b (proj₁ G) (proj₁ (proj₂ G))) no (proj₂ (proj₂ (proj₂ G)))
      go false d e′ =
        let ne  = ne-of (VFun.name f) o d
            miss = nl-go (funC f) pc (funNL-other f o t ne)
            r   = label-go {img} o fs (Data.List.length (funC f) + pc) t e′ eb
                    (subst (λ p → At img p (funsC fs)) (Data.Nat.Properties.+-comm pc (Data.List.length (funC f)))
                           (At-++ʳ img pc (funC f) (funsC fs) at))
        in proj₁ r , proj₁ (proj₂ r)
           , trans (fl-go-++-miss (funC f) (funsC fs) L pc miss) (proj₁ (proj₂ (proj₂ r)))
           , proj₂ (proj₂ (proj₂ r))

  -- ★★ the program's image: block `t` of a function `findFn` finds (main of another name), its label found, code after
  labelAt : ∀ mainF VP o {F} t {b} → VFun.name mainF ≢ o → findFn VP o ≡ just F
          → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks F) t ≡ just b
          → Σ ℕ λ pcB → Σ ℕ λ labB → find-label (progC mainF VP) (labOf o t) ≡ just pcB
              × LabTail (progC mainF VP) F o t b pcB labB
  labelAt mainF VP o t ne e eb =
    let img = progC mainF VP
        bm  = IF.bodyC mainF mainF
        L   = Data.List.length bm
        at₀ : At img 1 (bm ++ funsC VP)
        at₀ = At-∷ img 0 _ (bm ++ funsC VP) (λ j i q′ → q′)
        at₁ = subst (λ p → At img p (funsC VP)) (Data.Nat.Properties.+-comm 1 L) (At-++ʳ img 1 bm (funsC VP) at₀)
        r   = label-go {img} o VP (L + 1) t e eb at₁
    in proj₁ r , proj₁ (proj₂ r)
       , trans (fl-go-++-miss bm (funsC VP) (labOf o t) 1 (nl-go bm 1 (bodyNL-other mainF o t ne))) (proj₁ (proj₂ (proj₂ r)))
       , proj₂ (proj₂ (proj₂ r))

  -- ★★ main's own blocks: its body comes first, so the scan lands in it
  labelAt-main : ∀ mainF VP t {b} → Once.LinCore.VCode.Compile.Alloc.blockAt fmt (VFun.blocks mainF) t ≡ just b
               → Σ ℕ λ pcB → Σ ℕ λ labB → find-label (progC mainF VP) (labOf (VFun.name mainF) t) ≡ just pcB
                   × LabTail (progC mainF VP) mainF (VFun.name mainF) t b pcB labB
  labelAt-main mainF VP t eb =
    let img = progC mainF VP
        bm  = IF.bodyC mainF mainF
        at₀ : At img 1 (bm ++ funsC VP)
        at₀ = At-∷ img 0 _ (bm ++ funsC VP) (λ j i q′ → q′)
        G   = body-go {img} mainF t 1 eb (At-++ˡ img 1 bm (funsC VP) at₀)
    in proj₁ G , proj₁ (proj₂ G)
       , fl-go-++-hit bm (funsC VP) (labOf (VFun.name mainF) t) 1 _ (proj₁ (proj₂ (proj₂ G)))
       , proj₂ (proj₂ (proj₂ G))

----------------------------------------------------------------------
-- ★★ (D601) LABELS COUNTED: a label occurring once is where the scan lands
----------------------------------------------------------------------

module Counts (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps)
              (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing)
              (owner : EntryId) (B fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (t : ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN)
  open InFun owner B fb col us
  private
    module LB = Labels ldConst k ro ldNL owner B fb col us (lab t)
  private
    module CQ = CodeQ ldConst k ro owner B fb col us

  L = lab t

  bit≤1 : ∀ b → bit b ≤ 1
  bit≤1 true  = Data.Nat.Properties.≤-refl
  bit≤1 false = Data.Nat.z≤n

  -- a stub `lab m` counted: only when `m` is `t`
  lab-bit : ∀ m → bit (lab m ≡ᵇᴵ L) ≤ bit (m Data.Nat.≡ᵇ t)
  lab-bit m = go (m Data.Nat.≡ᵇ t) refl
    where
      go : ∀ b → (m Data.Nat.≡ᵇ t) ≡ b → bit (lab m ≡ᵇᴵ L) ≤ bit b
      go true  _ = bit≤1 (lab m ≡ᵇᴵ L)
      go false e = Data.Nat.Properties.≤-reflexive (cong bit (labOf-apart owner owner m t
                     (inj₂ (λ q → subst Data.Bool.T e (Data.Nat.Properties.≡⇒≡ᵇ m t q)))))

  private
    pre0 : ∀ b (A₁ A₂ : AbstractTrace) → cnt L A₁ ≡ 0 → cnt L A₂ ≡ 0 → cnt L (if b then A₁ else A₂) ≡ 0
    pre0 true  A₁ A₂ p q = p
    pre0 false A₁ A₂ p q = q

  -- ★ a code from counter `m`: its out-counter `m + d`, and `L` counted at most as `t` among `m … m+d-1`
  CntG : AbstractTrace × ℕ → ℕ → Set
  CntG X m = Σ ℕ λ d → proj₂ X ≡ m + d × cnt L (proj₁ X) ≤ cntI t m d

  private
    seqCnt : ∀ m T X → All (NL L) T → CntG X m → CntG (consT T X) m
    seqCnt m T X N (d , e₁ , le) =
      d , e₁ , subst (_≤ cntI t m d) (sym (trans (cnt-++ L T (proj₁ X)) (cong (_+ cnt L (proj₁ X)) (cnt-NL L T N)))) le

  -- a branch, its two sides' moves given (any test and branch: the tag's, a compare's)
  brtKCnt : ∀ nx m pre bj l₀ l₁ J₀ J₁ → All (NL L) pre → (∀ z ℓ → NL L (bj z ℓ)) → All (NL L) J₀ → All (NL L) J₁
          → CntG (brtK nx m pre bj l₀ l₁ J₀ J₁) m
  brtKCnt nx m pre bj l₀ l₁ []       []       qp qb N₀ N₁ =
    0 , sym (Data.Nat.Properties.+-identityʳ m) , Data.Nat.Properties.≤-reflexive (cnt-NL L _ (CQ.brtKQ LB.QNL nx m pre bj l₀ l₁ [] [] qp qb N₀ N₁ tt))
  brtKCnt nx m pre bj l₀ l₁ []       (j ∷ js) qp qb N₀ N₁ =
    0 , sym (Data.Nat.Properties.+-identityʳ m) , Data.Nat.Properties.≤-reflexive (cnt-NL L _ (CQ.brtKQ LB.QNL nx m pre bj l₀ l₁ [] (j ∷ js) qp qb N₀ N₁ tt))
  brtKCnt nx m pre bj l₀ l₁ (i ∷ is) []       qp qb N₀ N₁ =
    0 , sym (Data.Nat.Properties.+-identityʳ m) , Data.Nat.Properties.≤-reflexive (cnt-NL L _ (CQ.brtKQ LB.QNL nx m pre bj l₀ l₁ (i ∷ is) [] qp qb N₀ N₁ tt))
  brtKCnt nx m pre bj l₀ l₁ (i ∷ is) (j ∷ js) qp qb N₀ N₁ =
    let J₀ = i ∷ is
        J₁ = j ∷ js
        bI = bj true (lab m)
        jI = instr-ctrl (c-jmp (lab l₁))
        Sb = instr-ctrl (c-label (lab m))
        Post = J₀ ++ goto nx l₀
        Pre = pre ++ bI ∷ (J₁ ++ jI ∷ [])
        tr : proj₁ (brtK nx m pre bj l₀ l₁ J₀ J₁) ≡ Pre ++ Sb ∷ Post
        tr = sym (trans (Data.List.Properties.++-assoc pre (bI ∷ (J₁ ++ jI ∷ [])) (Sb ∷ Post))
                        (cong (λ Y → pre ++ bI ∷ Y) (Data.List.Properties.++-assoc J₁ (jI ∷ []) (Sb ∷ Post))))
        NPre : All (NL L) Pre
        NPre = ++⁺ qp (qb _ _ ∷ ++⁺ N₁ (CQ.QI.q-jmp LB.QNL _ ∷ []))
        e : cnt L (proj₁ (brtK nx m pre bj l₀ l₁ J₀ J₁)) ≡ bit (lab m ≡ᵇᴵ L) + 0
        e = trans (cong (cnt L) tr)
              (trans (cnt-++ L Pre (Sb ∷ Post))
                (cong₂ _+_ (cnt-NL L Pre NPre) (cong (bit (lab m ≡ᵇᴵ L) +_) (cnt-NL L Post (++⁺ N₀ (CQ.gotoQ LB.QNL nx l₀))))))
    in 1 , sym (Data.Nat.Properties.+-comm m 1)
       , subst (_≤ bit (m Data.Nat.≡ᵇ t) + 0) (sym e) (Data.Nat.Properties.+-monoˡ-≤ 0 (lab-bit m))

  brtCnt : ∀ nx m x l₀ l₁ J₀ J₁ → All (NL L) J₀ → All (NL L) J₁ → CntG (brtC nx m x l₀ l₁ J₀ J₁) m
  brtCnt nx m x l₀ l₁ J₀ J₁ = brtKCnt nx m (testC x) (br x) l₀ l₁ J₀ J₁ (CQ.testQ LB.QNL x) (λ z ℓ → CQ.QI.q-br LB.QNL _ z ℓ)

  codeCnt : ∀ ps nx m c → CntG (codeC ps nx m c) m
  viewCnt : ∀ ps nx m c → CQ.CodeV ps nx m c → CntG (codeC ps nx m c) m
  codeCnt ps nx m (i ⨾ c)             = viewCnt ps nx m (i ⨾ c) (CQ.codeV ps nx m i c)
  codeCnt ps nx m (jmp l as)          = 0 , sym (Data.Nat.Properties.+-identityʳ m)
                                        , Data.Nat.Properties.≤-reflexive (cnt-NL L (jumpTo ps nx l as) (LB.jumpNL ps nx l as))
  codeCnt ps nx m (brt x l₀ a₀ l₁ a₁) = brtCnt nx m x l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (CQ.movesQ LB.QNL ps l₀ a₀) (CQ.movesQ LB.QNL ps l₁ a₁)
  codeCnt ps nx m (ret xs)            = 0 , sym (Data.Nat.Properties.+-identityʳ m)
                                        , Data.Nat.Properties.≤-reflexive (cnt-NL L _
                                            (++⁺ (LB.iteNL (inRegsN (Data.List.length xs)) (LB.toRegsNL xs) (nl (λ m′ ()) ∷ LB.retNL 0 xs))
                                                 (nl (λ m′ ()) ∷ [])))
  codeCnt ps nx m leave               = 0 , sym (Data.Nat.Properties.+-identityʳ m) , Data.Nat.z≤n
  viewCnt ps nx m .(i ⨾ c) (CQ.v-seq i c e) =
    subst (λ r → CntG r m) (sym e) (seqCnt m (insC i) (codeC ps nx m c) (LB.insNL i) (codeCnt ps nx m c))
  viewCnt ps nx m .(i ⨾ (vop s as (r ∷ []) ⨾ c)) (CQ.v-reg i s as r c mf cc ars eo e) =
    subst (λ r′ → CntG r′ m) (sym e)
          (seqCnt m (vopReg s as (r ∷ []) (just (cc , ars))) (codeC ps nx m c)
                  (CQ.vopRegQ LB.QNL s as (r ∷ []) (just (cc , ars)) (λ { refl → CQ.opRegsQ LB.QNL _ _ as eo }))
                  (codeCnt ps nx m c))
  viewCnt ps nx m .(i ⨾ c) (CQ.v-jmp i c b l a ar e) =
    subst (λ r′ → CntG r′ m) (sym e)
          (0 , sym (Data.Nat.Properties.+-identityʳ m)
           , Data.Nat.Properties.≤-reflexive (cnt-NL L _ (++⁺ (LB.iteNL b [] (LB.insNL i)) (LB.jumpNL ps nx l a))))
  viewCnt ps nx m .(i ⨾ c) (CQ.v-brk i c mf as pre o r x l₀ a₀ l₁ a₁ eo eb e) =
    subst (λ r′ → CntG r′ m) (sym e)
          (brtKCnt nx m pre (brc o r x) l₀ l₁ (movesTo ps l₀ a₀) (movesTo ps l₁ a₁) (CQ.opRegsQ LB.QNL mf spillRegs as eo)
                   (λ z ℓ → CQ.QI.q-br LB.QNL _ z ℓ) (CQ.movesQ LB.QNL ps l₀ a₀) (CQ.movesQ LB.QNL ps l₁ a₁))

  private
    swap4 : ∀ a b c d → a + (b + (c + d)) ≡ (a + c) + (b + d)
    swap4 a b c d = trans (cong (a +_) (trans (sym (Data.Nat.Properties.+-assoc b c d))
                                         (trans (cong (_+ d) (Data.Nat.Properties.+-comm b c)) (Data.Nat.Properties.+-assoc c b d))))
                          (sym (Data.Nat.Properties.+-assoc a c (b + d)))

  -- ★ the blocks from label `l`, counter `m`: `L` counted at most as `t` among the labels `l …` and the stubs `m …`
  blocksCnt : ∀ ps l m bs → Σ ℕ λ d → cnt L (blocksC ps l m bs) ≤ cntI t l (Data.List.length bs) + cntI t m d
  blocksCnt ps l m []       = 0 , Data.Nat.z≤n
  blocksCnt ps l m (b ∷ bs) =
    let r   = codeC ps (suc l) m (VBlock.body b)
        C   = codeCnt ps (suc l) m (VBlock.body b)
        d₀  = proj₁ C
        IH  = blocksCnt ps (suc l) (proj₂ r) bs
        d₁  = proj₁ IH
        n   = Data.List.length bs
        ih′ : cnt L (blocksC ps (suc l) (proj₂ r) bs) ≤ cntI t (suc l) n + cntI t (m + d₀) d₁
        ih′ = subst (λ x → cnt L (blocksC ps (suc l) (proj₂ r) bs) ≤ cntI t (suc l) n + cntI t x d₁) (proj₁ (proj₂ C)) (proj₂ IH)
        le  : cnt L (blocksC ps l m (b ∷ bs)) ≤ bit (l Data.Nat.≡ᵇ t) + (cntI t m d₀ + (cntI t (suc l) n + cntI t (m + d₀) d₁))
        le  = subst (_≤ bit (l Data.Nat.≡ᵇ t) + (cntI t m d₀ + (cntI t (suc l) n + cntI t (m + d₀) d₁))) (sym (cong (bit (lab l ≡ᵇᴵ L) +_) (cnt-++ L (proj₁ r) (blocksC ps (suc l) (proj₂ r) bs))))
                (Data.Nat.Properties.+-mono-≤ (lab-bit l) (Data.Nat.Properties.+-mono-≤ (proj₂ (proj₂ C)) ih′))
    in d₀ + d₁
       , subst (cnt L (blocksC ps l m (b ∷ bs)) ≤_)
           (trans (swap4 (bit (l Data.Nat.≡ᵇ t)) (cntI t m d₀) (cntI t (suc l) n) (cntI t (m + d₀) d₁))
                  (cong (cntI t l (suc n) +_) (sym (cntI-split t m d₀ d₁))))
           le

  -- ★ a function's body (its owner's): `L` once at most
  bodyCnt : ∀ f → cnt L (bodyC f) ≤ 1
  bodyCnt f =
    let bs  = VFun.blocks f
        n   = Data.List.length bs
        ps  = paramsAt bs
        e   = codeC ps 0 n (VFun.entry f)
        E   = codeCnt ps 0 n (VFun.entry f)
        dE  = proj₁ E
        Bk  = blocksCnt ps 0 (proj₂ e) bs
        d₁  = proj₁ Bk
        bk′ : cnt L (blocksC ps 0 (proj₂ e) bs) ≤ cntI t 0 n + cntI t (n + dE) d₁
        bk′ = subst (λ x → cnt L (blocksC ps 0 (proj₂ e) bs) ≤ cntI t 0 n + cntI t x d₁) (proj₁ (proj₂ E)) (proj₂ Bk)
        le  : cnt L (bodyC f) ≤ cntI t 0 (n + (dE + d₁))
        le  = subst (_≤ cntI t 0 (n + (dE + d₁))) (sym (cnt-++ L (proj₁ e) (blocksC ps 0 (proj₂ e) bs)))
                (subst (cnt L (proj₁ e) + cnt L (blocksC ps 0 (proj₂ e) bs) ≤_)
                  (trans (cong₂ _+_ refl (sym (cntI-split t n dE d₁)))
                         (sym (cntI-split t 0 n (dE + d₁))))
                  (subst (cnt L (proj₁ e) + cnt L (blocksC ps 0 (proj₂ e) bs) ≤_)
                     (trans (Data.Nat.Properties.+-comm (cntI t n dE + cntI t (n + dE) d₁) (cntI t 0 n)) refl)
                     (subst (cnt L (proj₁ e) + cnt L (blocksC ps 0 (proj₂ e) bs) ≤_)
                        (trans (sym (Data.Nat.Properties.+-assoc (cntI t n dE) (cntI t 0 n) (cntI t (n + dE) d₁)))
                          (trans (cong (_+ cntI t (n + dE) d₁) (Data.Nat.Properties.+-comm (cntI t n dE) (cntI t 0 n)))
                            (trans (Data.Nat.Properties.+-assoc (cntI t 0 n) (cntI t n dE) (cntI t (n + dE) d₁))
                              (Data.Nat.Properties.+-comm (cntI t 0 n) (cntI t n dE + cntI t (n + dE) d₁)))))
                        (Data.Nat.Properties.+-mono-≤ (proj₂ (proj₂ E)) bk′))))
    in Data.Nat.Properties.≤-trans le (cntI-≤1 t 0 (n + (dE + d₁)))

----------------------------------------------------------------------
-- ★★ (D602) over the image: with the program's names unique, each label once at most
----------------------------------------------------------------------

-- the functions' names pairwise apart (for review: the front end's names are unique)
NamesU : List (VFun ℕ) → Set
NamesU []       = Data.Unit.⊤
NamesU (f ∷ fs) = All (λ g → VFun.name f ≢ VFun.name g) fs × NamesU fs

module ImageCnt (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (free : EntryId → Bool)
                (ldNL : ∀ {b} (v : Lit b) → label-of? (ldConst v) ≡ nothing) (fr : VFun ℕ → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (bufOf; colOf; usesF; module InFun; inRegsN; retsF; saveIf)
  open Once.LinCore.VCode.Compile.Emit.Emit.Prog fmt ldConst k ro free using (funC; funsC; progC; frOf)
  private
    module FL = FunLabels ldConst k ro free ldNL fr
    module CN (f : VFun ℕ) (t : ℕ) = Counts ldConst k ro ldNL (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) t

  -- a function: its own labels once at most, another owner's none
  funCnt-own : ∀ f t → cnt (labOf (VFun.name f) t) (funC f) ≤ 1
  funCnt-own f t =
    subst (_≤ 1) (sym (trans (cnt-++ L S (P₀ ++ FL.IF.bodyC f f))
                     (trans (cong (_+ cnt L (P₀ ++ FL.IF.bodyC f f)) (cnt-NL _ _ (FL.saveNL L (inRegsN (retsF f)) (bufOf f))))
                       (trans (cnt-++ L P₀ (FL.IF.bodyC f f))
                         (cong (_+ cnt L (FL.IF.bodyC f f)) (cnt-NL _ _ (FL.BL.entryNL f L (VFun.params f))))))))
      (CN.bodyCnt f t f)
    where
      L = labOf (VFun.name f) t
      S = saveIf (inRegsN (retsF f)) (bufOf f)
      P₀ = if inRegsN (Data.List.length (VFun.params f)) then FL.IF.regsToNames f (VFun.params f) else FL.IF.paramsIn f 0 (VFun.params f)

  funCnt-other : ∀ g o t → VFun.name g ≢ o → cnt (labOf o t) (funC g) ≡ 0
  funCnt-other g o t ne = cnt-NL _ _ (FL.funNL-other g o t ne)

  funsCnt-none : ∀ fs o t → All (λ g → VFun.name g ≢ o) fs → cnt (labOf o t) (funsC fs) ≡ 0
  funsCnt-none []       o t []       = refl
  funsCnt-none (g ∷ fs) o t (n ∷ ns) =
    trans (cnt-++ (labOf o t) (funC g) (funsC fs)) (cong₂ _+_ (funCnt-other g o t n) (funsCnt-none fs o t ns))

  private
    flip-ne : ∀ {o} (fs : List (VFun ℕ)) → All (λ g → o ≢ VFun.name g) fs → All (λ g → VFun.name g ≢ o) fs
    flip-ne []       []       = []
    flip-ne (g ∷ fs) (n ∷ ns) = (λ q → n (sym q)) ∷ flip-ne fs ns

    subst-all : ∀ {a b} (fs : List (VFun ℕ)) → a ≡ b → All (λ g → VFun.name g ≢ a) fs → All (λ g → VFun.name g ≢ b) fs
    subst-all fs refl a = a

  -- ★ the functions, names unique: each label once at most
  funsCnt : ∀ fs o t → NamesU fs → cnt (labOf o t) (funsC fs) ≤ 1
  funsCnt []       o t _          = Data.Nat.z≤n
  funsCnt (f ∷ fs) o t (ap , nu) =
    subst (_≤ 1) (sym (cnt-++ (labOf o t) (funC f) (funsC fs))) (go (VFun.name f ≟ᴱ o))
    where
      go : Relation.Nullary.Dec (VFun.name f ≡ o) → cnt (labOf o t) (funC f) + cnt (labOf o t) (funsC fs) ≤ 1
      go (Relation.Nullary.yes q) =
        subst (λ z → cnt (labOf o t) (funC f) + z ≤ 1) (sym (funsCnt-none fs o t (subst-all fs q (flip-ne fs ap))))
          (subst (_≤ 1) (sym (Data.Nat.Properties.+-identityʳ _)) (subst (λ z → cnt (labOf z t) (funC f) ≤ 1) q (funCnt-own f t)))
      go (Relation.Nullary.no n) =
        subst (λ z → z + cnt (labOf o t) (funsC fs) ≤ 1) (sym (funCnt-other f o t n)) (funsCnt fs o t nu)

  -- ★★ the program's image, names unique: each label once at most
  imageCnt : ∀ mainF VP o t → NamesU (mainF ∷ VP) → cnt (labOf o t) (progC mainF VP) ≤ 1
  imageCnt mainF VP o t (ap , nu) =
    subst (_≤ 1) (sym (cnt-++ (labOf o t) (FL.IF.bodyC mainF mainF) (funsC VP))) (go (VFun.name mainF ≟ᴱ o))
    where
      go : Relation.Nullary.Dec (VFun.name mainF ≡ o) → cnt (labOf o t) (FL.IF.bodyC mainF mainF) + cnt (labOf o t) (funsC VP) ≤ 1
      go (Relation.Nullary.yes q) =
        subst (λ z → cnt (labOf o t) (FL.IF.bodyC mainF mainF) + z ≤ 1) (sym (funsCnt-none VP o t (subst-all VP q (flip-ne VP ap))))
          (subst (_≤ 1) (sym (Data.Nat.Properties.+-identityʳ _))
            (subst (λ z → cnt (labOf z t) (FL.IF.bodyC mainF mainF) ≤ 1) q (CN.bodyCnt mainF t mainF)))
      go (Relation.Nullary.no n) =
        subst (λ z → z + cnt (labOf o t) (funsC VP) ≤ 1) (sym (cnt-NL _ _ (FL.bodyNL-other mainF o t n))) (funsCnt VP o t nu)
