-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.FrameOf — plan 0.159 route 1 (`Passes.Owed.pass-sim`'s sizing stage): ★ THE EMITTED
-- SIZING COVERS THE CODE. At `EmitAt.Prog.frOf` every function's code fits its frame as the VCode machine runs it
-- (`FrameCoversCode.F.FitF`, over the need that counts no word SigOp, D816): a BARE function (frame 0) has only word
-- SigOps (`bareAt` checks it, `Emit.wordC`), which step with no frame; any other's frame holds its largest buffer
-- (`needC c ≤ suc (bufOf f)`: an op's buffer is its argument's and answer's words, at most one more for an answer in
-- memory). So the lowering's program runs at the emitted sizing, and the sizing stage between them is gone.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≤_; _≤ᵇ_; _⊔_; z≤n; s≤s)
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.CCC.Label using (EntryId)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Machine.FrameOf
  (fmt : TargetNum) (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Lower fmt bw using (needC; needB; needOp)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.FrameSize
import Once.LinCore.VCode.Machine.FrameCoversCode
import Once.LinCore.VCode.Emit.Op

module FO {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ)
          (free : EntryId → Bool) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (sizeC; sizeBs; sizeF; bufI; bufOf; wordS; wordC; wordB; retsF; inRegsN; argsInRegs)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (bareAt; allocOf; allocB)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (frOf; bare; alignOf)
  open Once.LinCore.VCode.Machine.FrameCoversCode.F fmt bw {FS} ldConst frOf using (FitF; needS; needBS; needOpS; needS-le; needBS-le)
  open Once.LinCore.VCode.Emit.Op.Kinds fmt {FS} ldConst k ro using (shape-eq)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (pureW)

  private
    ∧-l : ∀ a {b} → (a ∧ b) ≡ true → a ≡ true
    ∧-l true  _ = refl
    ∧-l false ()

    ∧-r : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
    ∧-r true  q = q
    ∧-r false ()

  ----------------------------------------------------------------------
  -- ★ ANY FUNCTION: its code's need within one past its buffer
  ----------------------------------------------------------------------

  -- an op's buffer: its argument's and answer's words, one more for an answer in memory
  op-le : ∀ s a r → needOp s a r ≤ suc (a + r)
  op-le s a r = Data.Nat.Properties.⊔-lub (Data.Nat.Properties.⊔-lub (s≤s z≤n) (Data.Nat.Properties.n≤1+n (a + r))) (mem-le _)
    where
      mem-le : ∀ (b : Bool) → (if b then suc a else 0) ≤ suc (a + r)
      mem-le true  = s≤s (Data.Nat.Properties.m≤m+n a r)
      mem-le false = z≤n

  private
    -- a straight instruction past the op: its need is its tail's
    up : ∀ i c → needC c ≤ suc (proj₂ (sizeC c)) → needC c ≤ suc (bufI i ⊔ proj₂ (sizeC c))
    up i c le = Data.Nat.Properties.≤-trans le (s≤s (Data.Nat.Properties.m≤n⊔m (bufI i) (proj₂ (sizeC c))))

  needC-le : ∀ c → needC c ≤ suc (proj₂ (sizeC c))
  needC-le (vop s as rs ⨾ c) = Data.Nat.Properties.⊔-mono-≤ (op-le s (length as) (length rs)) (needC-le c)
  needC-le (i@(vmov _ _) ⨾ c)       = up i c (needC-le c)
  needC-le (i@(vld _ _ _) ⨾ c)      = up i c (needC-le c)
  needC-le (i@(vst _ _ _) ⨾ c)      = up i c (needC-le c)
  needC-le (i@(vaddr _ _ _) ⨾ c)    = up i c (needC-le c)
  needC-le (i@(valloc _ _) ⨾ c)     = up i c (needC-le c)
  needC-le (i@(vfree _ _) ⨾ c)      = up i c (needC-le c)
  needC-le (i@(vfreec _ _ _) ⨾ c)   = up i c (needC-le c)
  needC-le (i@(vlit _ _) ⨾ c)       = up i c (needC-le c)
  needC-le (i@(vtag _ _) ⨾ c)       = up i c (needC-le c)
  needC-le (i@(vcode _ _) ⨾ c)      = up i c (needC-le c)
  needC-le (i@(vpush _) ⨾ c)        = up i c (needC-le c)
  needC-le (i@(vpop _) ⨾ c)         = up i c (needC-le c)
  needC-le (i@(vpushz _ _) ⨾ c)     = up i c (needC-le c)
  needC-le (i@(vtake _ _) ⨾ c)      = up i c (needC-le c)
  needC-le (i@(vgive _ _) ⨾ c)      = up i c (needC-le c)
  needC-le (i@(vbump _ _) ⨾ c)      = up i c (needC-le c)
  needC-le (i@(vbumpt _ _) ⨾ c)     = up i c (needC-le c)
  needC-le (i@vfits ⨾ c)            = up i c (needC-le c)
  needC-le (i@(vroom _) ⨾ c)        = up i c (needC-le c)
  needC-le (i@(vkeep _) ⨾ c)        = up i c (needC-le c)
  needC-le (i@(vcallt _ _ _) ⨾ c)   = up i c (needC-le c)
  needC-le (i@(vnz _ _) ⨾ c)        = up i c (needC-le c)
  needC-le (i@(vz _ _) ⨾ c)         = up i c (needC-le c)
  needC-le (i@(vcall _ _ _) ⨾ c)    = up i c (needC-le c)
  needC-le (i@(vcallc _ _ _ _) ⨾ c) = up i c (needC-le c)
  needC-le (jmp l as)               = z≤n
  needC-le (brt t l₀ a₀ l₁ a₁)      = z≤n
  needC-le (ret xs)                 = z≤n
  needC-le leave                    = z≤n

  -- over the blocks: the accumulated buffer only grows, and covers each block's need
  acc-le : ∀ bs acc → proj₂ acc ≤ proj₂ (sizeBs bs acc)
  acc-le []       acc = Data.Nat.Properties.≤-refl
  acc-le (b ∷ bs) acc =
    Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VBlock.params b) ⊔ proj₂ (sizeC (VBlock.body b))) (proj₂ acc))
      (acc-le bs _)

  needB-le : ∀ bs acc → needB bs ≤ suc (proj₂ (sizeBs bs acc))
  needB-le []       acc = z≤n
  needB-le (b ∷ bs) acc =
    Data.Nat.Properties.⊔-lub
      (Data.Nat.Properties.≤-trans (needC-le (VBlock.body b))
        (s≤s (Data.Nat.Properties.≤-trans
               (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VBlock.params b)) (proj₂ (sizeC (VBlock.body b))))
                 (Data.Nat.Properties.m≤m⊔n (length (VBlock.params b) ⊔ proj₂ (sizeC (VBlock.body b))) (proj₂ acc)))
               (acc-le bs _))))
      (needB-le bs _)

  -- a function: its entry's and blocks' need within one past its buffer
  needE-le : ∀ f → needC (VFun.entry f) ≤ suc (bufOf f)
  needE-le f =
    Data.Nat.Properties.≤-trans (needC-le (VFun.entry f))
      (s≤s (Data.Nat.Properties.≤-trans
             (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n⊔m (length (VFun.params f)) (proj₂ (sizeC (VFun.entry f))))
               (acc-le (VFun.blocks f) _))
             (Data.Nat.Properties.m≤n⊔m 1 (proj₂ (sizeF f)))))

  needBl-le : ∀ f → needB (VFun.blocks f) ≤ suc (bufOf f)
  needBl-le f = Data.Nat.Properties.≤-trans (needB-le (VFun.blocks f) _) (s≤s (Data.Nat.Properties.m≤n⊔m 1 (proj₂ (sizeF f))))

  ----------------------------------------------------------------------
  -- ★ A BARE FUNCTION: only word SigOps, so its code needs no frame
  ----------------------------------------------------------------------

  private
    word-pure : ∀ s → wordS s ≡ true → pureW s ≡ true
    word-pure s q = trans (sym (shape-eq s)) q

    none : ∀ s a r → pureW s ≡ true → needOpS s a r ≡ 0
    none s a r q = cong (λ b → if b then 0 else needOp s a r) q

  wordC-0 : ∀ c → wordC c ≡ true → needS c ≡ 0
  wordC-0 (vop s as rs ⨾ c) q =
    cong₂ _⊔_ (none s (length as) (length rs) (word-pure s (∧-l (wordS s) q))) (wordC-0 c (∧-r (wordS s) q))
  wordC-0 ((vmov _ _) ⨾ c)       q = wordC-0 c q
  wordC-0 ((vld _ _ _) ⨾ c)      q = wordC-0 c q
  wordC-0 ((vst _ _ _) ⨾ c)      q = wordC-0 c q
  wordC-0 ((vaddr _ _ _) ⨾ c)    q = wordC-0 c q
  wordC-0 ((valloc _ _) ⨾ c)     q = wordC-0 c q
  wordC-0 ((vfree _ _) ⨾ c)      q = wordC-0 c q
  wordC-0 ((vfreec _ _ _) ⨾ c)   q = wordC-0 c q
  wordC-0 ((vlit _ _) ⨾ c)       q = wordC-0 c q
  wordC-0 ((vtag _ _) ⨾ c)       q = wordC-0 c q
  wordC-0 ((vcode _ _) ⨾ c)      q = wordC-0 c q
  wordC-0 ((vpush _) ⨾ c)        q = wordC-0 c q
  wordC-0 ((vpop _) ⨾ c)         q = wordC-0 c q
  wordC-0 ((vpushz _ _) ⨾ c)     q = wordC-0 c q
  wordC-0 ((vtake _ _) ⨾ c)      q = wordC-0 c q
  wordC-0 ((vgive _ _) ⨾ c)      q = wordC-0 c q
  wordC-0 ((vbump _ _) ⨾ c)      q = wordC-0 c q
  wordC-0 ((vbumpt _ _) ⨾ c)     q = wordC-0 c q
  wordC-0 (vfits ⨾ c)            q = wordC-0 c q
  wordC-0 ((vroom _) ⨾ c)        q = wordC-0 c q
  wordC-0 ((vkeep _) ⨾ c)        q = wordC-0 c q
  wordC-0 ((vcallt _ _ _) ⨾ c)   q = wordC-0 c q
  wordC-0 ((vnz _ _) ⨾ c)        q = wordC-0 c q
  wordC-0 ((vz _ _) ⨾ c)         q = wordC-0 c q
  wordC-0 ((vcall _ _ _) ⨾ c)    q = wordC-0 c q
  wordC-0 ((vcallc _ _ _ _) ⨾ c) q = wordC-0 c q
  wordC-0 (jmp l as)             q = refl
  wordC-0 (brt t l₀ a₀ l₁ a₁)    q = refl
  wordC-0 (ret xs)               q = refl
  wordC-0 leave                  q = refl

  wordB-0 : ∀ bs → wordB bs ≡ true → needBS bs ≡ 0
  wordB-0 []       q = refl
  wordB-0 (b ∷ bs) q = cong₂ _⊔_ (wordC-0 (VBlock.body b) (∧-l (wordC (VBlock.body b)) q)) (wordB-0 bs (∧-r (wordC (VBlock.body b)) q))

  -- `bareAt`'s fourth conjunct: every SigOp of the function a word SigOp
  bare-words : ∀ f → bare f ≡ true → (wordC (VFun.entry f) ∧ wordB (VFun.blocks f)) ≡ true
  bare-words f q =
    ∧-l (wordC (VFun.entry f) ∧ wordB (VFun.blocks f))
      (∧-r ((proj₂ (allocB f) ⊔ (1 ∸ k)) ≤ᵇ k)
        (∧-r (argsInRegs (length (VFun.params f)))
          (∧-r (inRegsN (retsF f)) (∧-r (free (VFun.name f)) q))))

  ----------------------------------------------------------------------
  -- ★★ THE EMITTED SIZING COVERS EVERY FUNCTION'S CODE
  ----------------------------------------------------------------------

  fit-frOf : ∀ g → FitF g
  fit-frOf g = go (bare g) refl
    where
      extra : ℕ
      extra = (proj₂ (allocOf g) ⊔ (1 ∸ k)) ∸ k
      full : ℕ
      full = Once.LinCore.VCode.Compile.FrameSize.round (alignOf g) (VFun.retw g) (suc (bufOf g) + extra)
      at : ∀ b → bare g ≡ b → frOf g ≡ (if b then 0 else full)
      at b q = cong (λ b′ → if b′ then 0 else full) q
      go : ∀ b → bare g ≡ b → FitF g
      go true  q =
        let z = at true q
            w = bare-words g q
        in subst (needS (VFun.entry g) ≤_) (sym z) (Data.Nat.Properties.≤-reflexive (wordC-0 (VFun.entry g) (∧-l (wordC (VFun.entry g)) w)))
         , subst (needBS (VFun.blocks g) ≤_) (sym z) (Data.Nat.Properties.≤-reflexive (wordB-0 (VFun.blocks g) (∧-r (wordC (VFun.entry g)) w)))
      go false q =
        let big : suc (bufOf g) ≤ frOf g
            big = subst (suc (bufOf g) ≤_) (sym (at false q))
                    (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n (suc (bufOf g)) extra)
                      (Once.LinCore.VCode.Compile.FrameSize.round-≥ (alignOf g) (VFun.retw g) (suc (bufOf g) + extra)))
        in Data.Nat.Properties.≤-trans (needS-le (VFun.entry g)) (Data.Nat.Properties.≤-trans (needE-le g) big)
         , Data.Nat.Properties.≤-trans (needBS-le (VFun.blocks g)) (Data.Nat.Properties.≤-trans (needBl-le g) big)
