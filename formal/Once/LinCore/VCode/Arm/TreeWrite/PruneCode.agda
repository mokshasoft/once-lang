-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.PruneCode — plan 0.159, the other tree walks, prune B P3: ★ THE OWNED PRUNE'S
-- BLOCKS, for a machine (`Lowering.TreeWrite.Prune.pruneFun`, as `MapCode` for the map's): the root's block, the test
-- block (label 1), the node block (2), the waits from 3 (`PruneWaits`' hole waits), the pop block, the take, the end,
-- the nil root's, the root's cut, a cut, and the in-line free's four blocks from `freeL` (`PruneFree.PF.At`'s). The labels
-- past the waits are the pop's plus a constant (`lab`), whatever the number of children.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _*_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map; length)
import Data.List.Properties
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr)

module Once.LinCore.VCode.Arm.TreeWrite.PruneCode (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Core.Syntax fmt using (LF)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; vld; vst; vmov; vtag; vaddr; vfreec; brt; vpush; vpop; jmp; ret; _⨾_; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
import Once.LinCore.VCode.Arm.TreeWrite.ChildK

module PC (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (x wC p : ℕ) (qs : List ℕ) (fs : List SV)
          (tv : SV) (inr : Bool) where
  open Lowering U ncty using (cellOff; seqI; module TreeNames; module TreeWrite; module TreeRead; noLeaf)
  open TreeNames x using (t; l; r)
  open TreeWrite x wC p qs fs using (src; childK; off; m; h; module Prune; pushAt; pushAddr; way)
  open Once.LinCore.VCode.Arm.TreeWrite.ChildK.CK fmt bw U ncty x wC p qs fs using (ckI; ck-eq)
  module PR = Prune tv inr using (cutL; freeL; nullL′; pruneFun; rcutL; tests; module D; module F)

  -- ★ the function's blocks, at the codes the cover gives
  module At (j : ℕ) (ps : List ℕ) (rs : List (VIns ℕ)) (rg : ℕ) (ts : List (VIns ℕ)) (g : ℕ) (is : List (VIns ℕ)) (u : ℕ) where
    module Du = PR.D u
    module F = PR.F using (endL; headL; nextC; nodeL; popC; popL)

    Fn : VFun ℕ
    Fn = PR.pruneFun j ps rs rg ts g (is , u)

    bl : List (VBlock ℕ)
    bl = VFun.blocks Fn

    popL endL takeL nullL rcutL cutL freeL : ℕ
    popL = Du.popL ; takeL = Du.takeL ; endL = Du.endL ; nullL = PR.nullL′ ; rcutL = PR.rcutL ; cutL = PR.cutL ; freeL = PR.freeL

    hLF pLF eLF : ℕ
    hLF = F.headL ; pLF = F.popL ; eLF = F.endL

    -- the test and the node's work
    testC rootC : VCode ℕ
    testC = seqI (PR.tests ts) (way inr g 2 cutL)
    rootC = vmov m x ⨾ vtag t nullTag ⨾ vpush t ⨾ seqI (PR.tests rs) (way inr rg 2 rcutL)

    -- the blocks before the pop, and from it
    waitBs : List (VCode ℕ)
    waitBs = Du.Apart.blocks u (childK u) (pushAddr x) 3 qs

    A Rest : List (VBlock ℕ)
    A = vblock [] rootC ∷ vblock [] testC ∷ vblock [] (seqI is Du.nextC) ∷ map (vblock []) waitBs
    Rest = vblock [] Du.popC ∷ vblock [] (vld x h 0 ⨾ jmp 1 []) ∷ vblock [] (ret (m ∷ []))
         ∷ vblock [] (ret (x ∷ [])) ∷ vblock [] (vtag m nullTag ⨾ jmp freeL []) ∷ vblock [] (vtag t nullTag ⨾ vst h 0 t ⨾ jmp freeL [])
         ∷ vblock [] (vmov r x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp F.nodeL []) ∷ vblock [] F.nextC ∷ vblock [] F.popC
         ∷ vblock [] (vfreec l r wC ⨾ jmp popL []) ∷ []

    bl-eq : bl ≡ A ++ Rest
    bl-eq = Data.List.Properties.++-assoc A _ _

    apart-len : ∀ n qs′ → length (Du.Apart.blocks u (childK u) (pushAddr x) n qs′) ≡ 2 * length qs′
    apart-len n []        = refl
    apart-len n (q ∷ qs′) = trans (cong (λ z → suc (suc z)) (apart-len (2 + n) qs′)) (sym (Data.Nat.Properties.*-suc 2 (length qs′)))

    pop-len : popL ≡ length A
    pop-len = trans (Data.Nat.Properties.+-identityʳ (3 + 2 * length qs))
                (cong (λ z → suc (suc (suc z))) (sym (trans (Data.List.Properties.length-map (vblock []) waitBs) (apart-len 3 qs))))

    -- (the labels, as the pop's plus a constant)
    e-take : takeL ≡ 1 + popL
    e-take = refl
    e-end : endL ≡ 2 + popL
    e-end = Data.Nat.Properties.+-comm (suc popL) 1
    e-null : nullL ≡ 3 + popL
    e-null = cong suc e-end
    e-rcut : rcutL ≡ 4 + popL
    e-rcut = cong suc e-null
    e-cut : cutL ≡ 5 + popL
    e-cut = cong suc e-rcut
    e-free : freeL ≡ 6 + popL
    e-free = cong suc e-cut
    e-fh : hLF ≡ 7 + popL
    e-fh = cong suc e-free
    e-fn : F.nodeL ≡ hLF
    e-fn = Data.Nat.Properties.+-identityʳ hLF
    e-fp : pLF ≡ 8 + popL
    e-fp = trans (Data.Nat.Properties.+-identityʳ _) (trans (Data.Nat.Properties.+-identityʳ _) (cong suc (trans e-fn e-fh)))
    e-fe : eLF ≡ 9 + popL
    e-fe = trans (Data.Nat.Properties.+-identityʳ _) (cong suc e-fp)

    -- ★ the blocks, for a machine
    module MB {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) where
      open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (blockAt)

      blockAt-++ : ∀ (xs ys : List (VBlock ℕ)) k → blockAt (xs ++ ys) (length xs + k) ≡ blockAt ys k
      blockAt-++ []       ys k = refl
      blockAt-++ (b ∷ xs) ys k = blockAt-++ xs ys k

      -- ★ a label past the waits: the pop's plus `k`, the `k`-th of the blocks from the pop
      lab : ∀ n k → n ≡ k + popL → blockAt bl n ≡ blockAt Rest k
      lab n k e = trans (cong (λ b → blockAt b n) bl-eq)
                    (trans (cong (blockAt (A ++ Rest)) (trans e (trans (Data.Nat.Properties.+-comm k popL) (cong (_+ k) pop-len))))
                           (blockAt-++ A Rest k))

      b0 : blockAt bl 0 ≡ just (vblock [] rootC)
      b0 = refl
      b1 : blockAt bl 1 ≡ just (vblock [] testC)
      b1 = refl
      b2 : blockAt bl 2 ≡ just (vblock [] (seqI is Du.nextC))
      b2 = refl
      bp : blockAt bl popL ≡ just (vblock [] (vpop h ⨾ brt h endL [] takeL []))
      bp = lab popL 0 refl
      bt : blockAt bl takeL ≡ just (vblock [] (vld x h 0 ⨾ jmp 1 []))
      bt = lab takeL 1 e-take
      be : blockAt bl endL ≡ just (vblock [] (ret (m ∷ [])))
      be = lab endL 2 e-end
      bn : blockAt bl nullL ≡ just (vblock [] (ret (x ∷ [])))
      bn = lab nullL 3 e-null
      brc : blockAt bl rcutL ≡ just (vblock [] (vtag m nullTag ⨾ jmp freeL []))
      brc = lab rcutL 4 e-rcut
      bc : blockAt bl cutL ≡ just (vblock [] (vtag t nullTag ⨾ vst h 0 t ⨾ jmp freeL []))
      bc = lab cutL 5 e-cut
      bf0 : blockAt bl freeL ≡ just (vblock [] (vmov r x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp hLF []))
      bf0 = trans (lab freeL 6 e-free) (cong (λ n → just (vblock [] (vmov r x ⨾ vtag l nullTag ⨾ vpush l ⨾ jmp n []))) e-fn)
      bf1 : blockAt bl hLF ≡ just (vblock [] F.nextC)
      bf1 = lab hLF 7 e-fh
      bf2 : blockAt bl pLF ≡ just (vblock [] (vpop x ⨾ brt x eLF [] hLF []))
      bf2 = lab pLF 8 e-fp
      bf3 : blockAt bl eLF ≡ just (vblock [] (vfreec l r wC ⨾ jmp popL []))
      bf3 = lab eLF 9 e-fe
