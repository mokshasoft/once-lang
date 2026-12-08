-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VTrPtC — plan 0.159 (D740/D741): ★ A CELL TYPE'S COPY
-- TRAMPOLINE PAST ITS CELL PART, as the relation's root
-- (`VRel.Root.r-tr`). The trampoline `VLower.tramp j (kcopy X)` at a live
-- index (`trampC`, a `tfun`): its parameter the cell `0`; its prologue
-- loads the cell's contents into `xsC` and keeps the cell (a copy's view:
-- no `vfree`); then `vcall j xsC rsC ⨾ recloseIs 0 w rsC qsC ⨾ ret [qsC₀]`,
-- which is the lowering of `call (kcopy X) ⨾ epop ⨾ reclose ⨾ end` (the
-- rest of the image's `ktrc X C` block, D741) at the names
-- `(xsC ∷ [0] ∷ []) ∥ ([] ∷ [])` (the contents over the cell, the operand
-- `mone`), from the state `st c₂C []` (`LtC`). The code equations are stated
-- once here, over the abstract names (D700): `entryC` (the entry is the
-- prologue, then the point's code) and `atC` (the point's code is it).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Properties using (++-identityʳ)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_; mapWith∈)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.Bool.ListAction using (any)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue)

module Once.LinCore.VTrPtC
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; LTy)
open import Once.LinCore.Image fmt bw using (Codeᴵ; kcopy; call; epop; reclose; _⨾_; end)
open import Once.LinCore.Keys fmt bw using (allK; univ; module ProgramW; module In; Univ)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Code fmt bw using (_∣_)
open import Once.LinCore.VCode fmt using (VFun; module VFun; VCode; VIns; vcall; ret; _⨾_)
open import Once.LinCore.VLower fmt bw using (Nm; Nms; _∥ₙ_; St; st; freshV; ldN; pre; module Lowering)
open import Once.LinCore.VLowBlocks fmt bw using (grows-refl; fin-root; Fin; pre-snd)
open import Once.LinCore.VLowAt fmt bw
import Once.LinCore.VRel
import Once.LinCore.VNames
import Once.LinCore.VTrPt

module T {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI; tfun; liveT; liveIdx; recloseIs; nth)
  open In U using (inCc; inFc)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (retK)
  open At U ncty using (VLow; vlow; codeOf; pre-fst)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (freshV-below; freshV-end; freshV-len)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (BelowN)
  open Once.LinCore.VTrPt.T fmt ans bw {FS} ds f ldConst fr wordOf using (freshV-+)

  ----------------------------------------------------------------------
  -- 1. the names: the contents', the copy's, the reclose's (`freshV` from 1, the cell `0`)
  ----------------------------------------------------------------------

  xsC : ℕ → Nm
  xsC w = proj₁ (freshV w 1)

  c₂C : ℕ → ℕ
  c₂C w = proj₂ (freshV w 1)

  rsC : ℕ → Nm
  rsC w = proj₁ (freshV w (c₂C w))

  c₃C : ℕ → ℕ
  c₃C w = proj₂ (freshV w (c₂C w))

  qsC : ℕ → Nm
  qsC w = proj₁ (freshV 5 (c₃C w))

  FC : ℕ → ℕ
  FC w = proj₂ (freshV 5 (c₃C w))

  private
    tk1 : ∀ {A : Set} (a b q : List A) → take (length a) ((a ++ b) ++ q) ≡ a
    tk1 []      b q = refl
    tk1 (x ∷ a) b q = cong (x ∷_) (tk1 a b q)

    dr1 : ∀ {A : Set} (a b q : List A) → drop (length a) ((a ++ b) ++ q) ≡ b ++ q
    dr1 []      b q = refl
    dr1 (x ∷ a) b q = dr1 a b q

    tk2 : ∀ {A : Set} (b q : List A) → take (length b) (b ++ q) ≡ b
    tk2 []      q = refl
    tk2 (x ∷ b) q = cong (x ∷_) (tk2 b q)

    dr2 : ∀ {A : Set} (b q : List A) → drop (length b) (b ++ q) ≡ q
    dr2 []      q = refl
    dr2 (x ∷ b) q = dr2 b q

    dr3 : ∀ {A : Set} (a b q : List A) → drop (length a + length b) ((a ++ b) ++ q) ≡ q
    dr3 []      b q = dr2 b q
    dr3 (x ∷ a) b q = dr3 a b q

  -- the trampoline's fresh names, split
  nsC : ∀ w → proj₁ (freshV (w + w + 5) 1) ≡ (xsC w ++ rsC w) ++ qsC w
  nsC w = trans (cong proj₁ (freshV-+ (w + w) 5 1))
                (cong (λ r → proj₁ r ++ proj₁ (freshV 5 (proj₂ r))) (freshV-+ w w 1))

  take-xs : ∀ w → take w (proj₁ (freshV (w + w + 5) 1)) ≡ xsC w
  take-xs w = trans (cong (take w) (nsC w))
                    (trans (cong (λ z → take z ((xsC w ++ rsC w) ++ qsC w)) (sym (freshV-len w 1))) (tk1 (xsC w) (rsC w) (qsC w)))

  take-rs : ∀ w → take w (drop w (proj₁ (freshV (w + w + 5) 1))) ≡ rsC w
  take-rs w = trans (cong (λ z → take w (drop w z)) (nsC w))
                (trans (cong (take w) (trans (cong (λ z → drop z ((xsC w ++ rsC w) ++ qsC w)) (sym (freshV-len w 1)))
                                             (dr1 (xsC w) (rsC w) (qsC w))))
                       (trans (cong (λ z → take z (rsC w ++ qsC w)) (sym (freshV-len w (c₂C w)))) (tk2 (rsC w) (qsC w))))

  drop-qs : ∀ w → drop (w + w) (proj₁ (freshV (w + w + 5) 1)) ≡ qsC w
  drop-qs w = trans (cong (drop (w + w)) (nsC w))
                (trans (cong (λ z → drop z ((xsC w ++ rsC w) ++ qsC w)) (sym (cong₂ _+_ (freshV-len w 1) (freshV-len w (c₂C w)))))
                       (dr3 (xsC w) (rsC w) (qsC w)))

  ----------------------------------------------------------------------
  -- 2. ★ the trampoline (`tramp`'s `trampC`), at a live index
  ----------------------------------------------------------------------

  gC : LTy → ℕ → VFun ℕ
  gC X j = tfun j 0 (λ c as ns →
             let xs = take (wsz X) ns ; rs = take (wsz X) (drop (wsz X) ns)
                 qs = drop (wsz X + wsz X) ns
             in seqI (ldN c hdr xs) (vcall (nameOf j) xs rs ⨾
                seqI (recloseIs c (wsz X) rs qs) (ret (nth qs 0 ∷ []))))
           (wsz X + wsz X + 5)

  private
    mapWith∈-∈ : ∀ {A B : Set} (xs : List A) (h : ∀ {x} → x ∈ xs → B) {x} (m : x ∈ xs) → h m ∈ mapWith∈ xs h
    mapWith∈-∈ (x ∷ xs) h (here refl) = here refl
    mapWith∈-∈ (x ∷ xs) h (there m)   = there (mapWith∈-∈ xs (λ p → h (there p)) m)

    ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
    ≡ᵇ-refl zero    = refl
    ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

    ∨-l : ∀ {a} b → a ≡ true → (a ∨ b) ≡ true
    ∨-l b refl = refl

    ∨-r : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
    ∨-r true  e = refl
    ∨-r false e = e

    any-∈ : ∀ j (xs : List ℕ) → j ∈ xs → any (j ≡ᵇ_) xs ≡ true
    any-∈ j (x ∷ xs) (here refl) = ∨-l _ (≡ᵇ-refl j)
    any-∈ j (x ∷ xs) (there m)   = ∨-r (j ≡ᵇ x) (any-∈ j xs m)

  -- a cell type's copy index is live
  live-c : ∀ {T} (m : T ∈ Univ.cts U) → liveT (idx (inCc m)) ≡ true
  live-c m = any-∈ _ liveIdx (∈-++⁺ˡ (mapWith∈-∈ (Univ.cts U) (λ m′ → idx (inCc m′)) m))

  -- ★ the copy trampoline at a cell type's live index (what `o-tfn` takes)
  trampC-eq : ∀ {X} (m : X ∈ Univ.cts U) → tramp (idx (inCc m)) (kcopy X) ≡ gC X (idx (inCc m)) ∷ []
  trampC-eq {X} m = cong (λ z → if z then gC X (idx (inCc m)) ∷ [] else []) (live-c m)

  -- the point's code: the contents' copy called, the fresh cell built (D741), its pointer returned
  codeTC : ℕ → ℕ → VCode ℕ
  codeTC w j = vcall (nameOf j) (xsC w ++ []) (rsC w) ⨾ seqI (recloseIs 0 w (rsC w) (qsC w)) (ret (nth (qsC w) 0 ∷ []))

  private
    ent : ∀ w j (ns xs rs qs : Nm) → take w ns ≡ xs → take w (drop w ns) ≡ rs → drop (w + w) ns ≡ qs
        → seqI (ldN 0 hdr (take w ns)) (vcall (nameOf j) (take w ns) (take w (drop w ns)) ⨾
            seqI (recloseIs 0 w (take w (drop w ns)) (drop (w + w) ns)) (ret (nth (drop (w + w) ns) 0 ∷ [])))
          ≡ seqI (ldN 0 hdr xs) (vcall (nameOf j) (xs ++ []) rs ⨾ seqI (recloseIs 0 w rs qs) (ret (nth qs 0 ∷ [])))
    ent w j ns _ _ _ refl refl refl =
      cong (λ z → seqI (ldN 0 hdr (take w ns)) (vcall (nameOf j) z (take w (drop w ns)) ⨾
                    seqI (recloseIs 0 w (take w (drop w ns)) (drop (w + w) ns)) (ret (nth (drop (w + w) ns) 0 ∷ []))))
           (sym (++-identityʳ (take w ns)))

  -- ★ the entry: the prologue (the cell kept), then the point's code
  entryC : ∀ X j → VFun.entry (gC X j) ≡ seqI (ldN 0 hdr (xsC (wsz X))) (codeTC (wsz X) j)
  entryC X j = ent (wsz X) j (proj₁ (freshV (wsz X + wsz X + 5) 1)) (xsC (wsz X)) (rsC (wsz X)) (qsC (wsz X))
                   (take-xs (wsz X)) (take-rs (wsz X)) (drop-qs (wsz X))

  ----------------------------------------------------------------------
  -- 3. ★ the point: `call (kcopy X) ⨾ epop ⨾ reclose ⨾ end` in the r-tr root
  ----------------------------------------------------------------------

  nmC : ∀ X C → Nms (X ∷ C ∷ [] ∣ One ∷ [])
  nmC X C = (xsC (wsz X) ∷ (0 ∷ []) ∷ []) ∥ₙ ([] ∷ [])

  private
    -- the point's lowering is its instructions, then the result's return
    insC : ℕ → ℕ → List (VIns ℕ)
    insC w j = vcall (nameOf j) (xsC w ++ []) (rsC w) ∷ recloseIs 0 w (rsC w) (qsC w)

    retC : ℕ → VCode ℕ × St
    retC w = ret (nth (qsC w) 0 ∷ []) , st (FC w) []

  module _ (X C : LTy) (p : (_ , kcopy X) ∈ allK U) where
    LtC : VLow (st (FC (wsz X)) []) (call (kcopy X) ⨾ epop ⨾ reclose {X = X} {C = C} ⨾ end)
    LtC = vlow (nmC X C) (p , tt , tt , tt) retK (λ _ _ → grows-refl) (st (c₂C (wsz X)) [])
               (subst (λ z → Fin (st (c₂C (wsz X)) []) z (st (FC (wsz X)) [])) (sym (pre-snd (insC (wsz X) (idx p)) (retC (wsz X)))) fin-root)

    atC : codeOf (st (FC (wsz X)) []) LtC ≡ codeTC (wsz X) (idx p)
    atC = pre-fst (st (FC (wsz X)) []) (insC (wsz X) (idx p)) (retC (wsz X))

  -- the names below the point's counter
  belowC : ∀ X C → BelowN (c₂C (wsz X)) (nmC X C)
  belowC X C = (freshV-below (wsz X) 1 , (zero< ∷ []) , tt) , (([] , tt))
    where
      zero< : 0 < c₂C (wsz X)
      zero< = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m 1 (wsz X))
                (Data.Nat.Properties.≤-reflexive (sym (freshV-end (wsz X) 1)))
