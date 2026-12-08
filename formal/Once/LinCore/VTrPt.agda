-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VTrPt — plan 0.159 (D740): ★ A TRAMPOLINE PAST ITS CELL
-- PART, as the relation's root (`VRel.Root.r-tr`). A one-shot body's
-- trampoline (`VLower.tramp j (kbody1 …)`, a `tfun`): its parameters the
-- cell `0` and the argument's names `as₁`; its prologue loads the cell's
-- contents into `xs₁` and frees the cell; then `vcall j (xs₁ ++ as₁) rs₁ ⨾
-- ret rs₁`, which is the lowering of `call (kbody1 …) ⨾ end` (the rest of
-- the image's `ktr1` block) at the names `[] ∥ (xs₁ ++ as₁)`, from the
-- state `st c₂ []` (`Lt1`). The code equations are stated once here, over
-- the abstract names (D700): `entry1` (the trampoline's entry is its
-- prologue, then the point's code).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_; _≡ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.Maybe
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.Bool.ListAction using (any)
open import Data.List.Membership.Propositional using (mapWith∈)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VTrPt
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (One; Defs; LTm; Tm; LTy; _⊗t_; Gd; LF∙; Nu; Coalg)
open import Once.LinCore.Image fmt bw using (Codeᴵ; Key; bsig; kbody1; kobs; kfree; call; _⨾_; end)
open import Once.LinCore.Keys fmt bw using (allK; univ; module ProgramW; module In; Univ; cty)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Code fmt bw using (_∣_)
open import Once.LinCore.VCode fmt using (VFun; vfun; module VFun; VCode; VIns; vcall; vfree; ret; leave; _⨾_)
open import Once.LinCore.VLower fmt bw using (Nm; Nms; _∥ₙ_; St; st; freshV; ldN; module Lowering)
open import Once.LinCore.VLowBlocks fmt bw using (grows-refl; fin-root)
open import Once.LinCore.VLowAt fmt bw
import Once.LinCore.VRel
import Once.LinCore.VNames

module T {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI; tfun; liveT; liveIdx)
  open In U using (inCc; inFc)
  open Once.LinCore.VRel.R fmt ans bw {FS} ds f ldConst fr wordOf using (retK; Root; r-tr; rootFun)
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (Below; below-up; freshV-ge; freshV-below; freshV-end; freshV-len)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst using (BelowN)

  ----------------------------------------------------------------------
  -- 1. fresh names split
  ----------------------------------------------------------------------

  freshV-+ : ∀ a b c → freshV (a + b) c
           ≡ (proj₁ (freshV a c) ++ proj₁ (freshV b (proj₂ (freshV a c))) , proj₂ (freshV b (proj₂ (freshV a c))))
  freshV-+ zero    b c = refl
  freshV-+ (suc a) b c = cong (λ r → c ∷ proj₁ r , proj₂ r) (freshV-+ a b (suc c))

  private
    take-++ : ∀ {X : Set} (a b : List X) → take (length a) (a ++ b) ≡ a
    take-++ []       b = refl
    take-++ (x ∷ a)  b = cong (x ∷_) (take-++ a b)

    drop-++ : ∀ {X : Set} (a b : List X) → drop (length a) (a ++ b) ≡ b
    drop-++ []       b = refl
    drop-++ (x ∷ a)  b = drop-++ a b

  take-fresh : ∀ a b c → take a (proj₁ (freshV (a + b) c)) ≡ proj₁ (freshV a c)
  take-fresh a b c =
    trans (cong (λ r → take a (proj₁ r)) (freshV-+ a b c))
          (trans (cong (λ z → take z (proj₁ (freshV a c) ++ proj₁ (freshV b (proj₂ (freshV a c))))) (sym (freshV-len a c)))
                 (take-++ (proj₁ (freshV a c)) _))

  drop-fresh : ∀ a b c → drop a (proj₁ (freshV (a + b) c)) ≡ proj₁ (freshV b (proj₂ (freshV a c)))
  drop-fresh a b c =
    trans (cong (λ r → drop a (proj₁ r)) (freshV-+ a b c))
          (trans (cong (λ z → drop z (proj₁ (freshV a c) ++ proj₁ (freshV b (proj₂ (freshV a c))))) (sym (freshV-len a c)))
                 (drop-++ (proj₁ (freshV a c)) _))

  ----------------------------------------------------------------------
  -- 2. ★ a one-shot body's trampoline: its names
  ----------------------------------------------------------------------

  -- the argument's names (the parameters past the cell `0`), the contents', the results'
  as₁ : ℕ → Nm
  as₁ wA = proj₁ (freshV wA 1)

  c₁ : ℕ → ℕ
  c₁ wA = proj₂ (freshV wA 1)

  xs₁ : ℕ → ℕ → Nm
  xs₁ wA wX = proj₁ (freshV wX (c₁ wA))

  c₂ : ℕ → ℕ → ℕ
  c₂ wA wX = proj₂ (freshV wX (c₁ wA))

  rs₁ : ℕ → ℕ → ℕ → Nm
  rs₁ wA wX wB = proj₁ (freshV wB (c₂ wA wX))

  c₃ : ℕ → ℕ → ℕ → ℕ
  c₃ wA wX wB = proj₂ (freshV wB (c₂ wA wX))

  -- the trampoline's function (`tramp`'s one)
  hdF : List (VFun ℕ) → VFun ℕ
  hdF []      = vfun (e-fn (nameOf 0)) 0 [] leave []
  hdF (g ∷ _) = g

  module _ {Δ X A B g} (dz : Defs Δ) (b : Tm Δ One (X ⊗t A) B) (γ : Gd g b) (j : ℕ) where
    κ1 : Key (bsig Data.Maybe.nothing (X ⊗t A) B)
    κ1 = kbody1 dz b γ

    g1 : VFun ℕ
    g1 = hdF (tramp j κ1)

    -- ★ the trampoline table's entry (what `o-tfn` takes)
    tramp1 : tramp j κ1 ≡ g1 ∷ []
    tramp1 = refl

    params1 : VFun.params g1 ≡ 0 ∷ as₁ (wsz A)
    params1 = refl

    blocks1 : VFun.blocks g1 ≡ []
    blocks1 = refl

    -- the point's code: the body's call, the results returned
    codeT1 : VCode ℕ
    codeT1 = vcall (nameOf j) (xs₁ (wsz A) (wsz X) ++ as₁ (wsz A)) (rs₁ (wsz A) (wsz X) (wsz B)) ⨾ ret (rs₁ (wsz A) (wsz X) (wsz B))

    private
      ent : ∀ (ns xs rs : Nm) → take (wsz X) ns ≡ xs → drop (wsz X) ns ≡ rs
          → seqI (ldN 0 hdr (take (wsz X) ns) ++ vfree 0 (hdr + wsz X) ∷ [])
                 (vcall (nameOf j) (take (wsz X) ns ++ as₁ (wsz A)) (drop (wsz X) ns) ⨾ ret (drop (wsz X) ns))
            ≡ seqI (ldN 0 hdr xs) (vfree 0 (hdr + wsz X) ⨾ vcall (nameOf j) (xs ++ as₁ (wsz A)) rs ⨾ ret rs)
      ent ns _ _ refl refl = seqI-++ (ldN 0 hdr (take (wsz X) ns)) (vfree 0 (hdr + wsz X) ∷ []) _
        where
          seqI-++ : ∀ xs ys c → seqI (xs ++ ys) c ≡ seqI xs (seqI ys c)
          seqI-++ []       ys c = refl
          seqI-++ (x ∷ xs) ys c = cong (seqI (x ∷ [])) (seqI-++ xs ys c)

    -- ★ the entry: the prologue, then the point's code
    entry1 : VFun.entry g1 ≡ seqI (ldN 0 hdr (xs₁ (wsz A) (wsz X))) (vfree 0 (hdr + wsz X) ⨾ codeT1)
    entry1 = ent (proj₁ (freshV (wsz X + wsz B) (c₁ (wsz A)))) (xs₁ (wsz A) (wsz X)) (rs₁ (wsz A) (wsz X) (wsz B))
                 (take-fresh (wsz X) (wsz B) (c₁ (wsz A))) (drop-fresh (wsz X) (wsz B) (c₁ (wsz A)))

    -- ★ the point: `call κ1 ⨾ end` in the r-tr root, at the trampoline's names
    F1 : ℕ
    F1 = c₃ (wsz A) (wsz X) (wsz B)

    nm1 : Nms ([] ∣ (X ⊗t A) ∷ [])
    nm1 = [] ∥ₙ ((xs₁ (wsz A) (wsz X) ++ as₁ (wsz A)) ∷ [])

    module _ (p : (_ , κ1) ∈ allK U) where
      Lt1 : VLow (st F1 []) (call κ1 ⨾ end)
      Lt1 = vlow nm1 (p , tt) retK (λ _ _ → grows-refl) (st (c₂ (wsz A) (wsz X)) []) fin-root

      at1 : codeOf (st F1 []) Lt1 ≡ vcall (nameOf (idx p)) (xs₁ (wsz A) (wsz X) ++ as₁ (wsz A)) (rs₁ (wsz A) (wsz X) (wsz B))
                                      ⨾ ret (rs₁ (wsz A) (wsz X) (wsz B))
      at1 = refl

      nm-at1 : VLow.nm Lt1 ≡ nm1
      nm-at1 = refl

      -- the names below the point's counter
      below1 : BelowN (c₂ (wsz A) (wsz X)) nm1
      below1 = tt , (Data.List.Relation.Unary.All.Properties.++⁺ (freshV-below (wsz X) (c₁ (wsz A)))
                       (below-up (as₁ (wsz A)) (freshV-below (wsz A) 1) c₁≤c₂) , tt)
        where
          c₁≤c₂ : c₁ (wsz A) ≤ c₂ (wsz A) (wsz X)
          c₁≤c₂ = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m (c₁ (wsz A)) (wsz X))
                    (Data.Nat.Properties.≤-reflexive (sym (freshV-end (wsz X) (c₁ (wsz A)))))

  ----------------------------------------------------------------------
  -- 3. ★ a ν's observation trampoline (`tramp j (kobs …)`): the cell `0`, the coalgebra and seed
  -- into `ps`, the cell freed, the observation's call on them
  ----------------------------------------------------------------------

  module _ {Δ} (dz : Defs Δ) F (S : LTy) (j : ℕ) where
    κO : Key (bsig Data.Maybe.nothing (Coalg F S ⊗t S) (LF∙ F (Nu F)))
    κO = kobs dz F S

    wP wR : ℕ
    wP = wsz (Coalg F S ⊗t S)
    wR = wsz (LF∙ F (Nu F))

    psO : Nm
    psO = proj₁ (freshV wP 1)

    cO : ℕ
    cO = proj₂ (freshV wP 1)

    rsO : Nm
    rsO = proj₁ (freshV wR cO)

    gO : VFun ℕ
    gO = hdF (tramp j κO)

    trampO : tramp j κO ≡ gO ∷ []
    trampO = refl

    codeTO : VCode ℕ
    codeTO = vcall (nameOf j) psO rsO ⨾ ret rsO

    private
      entO : ∀ (ns ps rs : Nm) → take wP ns ≡ ps → drop wP ns ≡ rs
           → seqI (ldN 0 hdr (take wP ns) ++ vfree 0 (hdr + wP) ∷ []) (vcall (nameOf j) (take wP ns) (drop wP ns) ⨾ ret (drop wP ns))
             ≡ seqI (ldN 0 hdr ps) (vfree 0 (hdr + wP) ⨾ vcall (nameOf j) ps rs ⨾ ret rs)
      entO ns _ _ refl refl = seqI-++ (ldN 0 hdr (take wP ns)) (vfree 0 (hdr + wP) ∷ []) _
        where
          seqI-++ : ∀ xs ys c → seqI (xs ++ ys) c ≡ seqI xs (seqI ys c)
          seqI-++ []       ys c = refl
          seqI-++ (x ∷ xs) ys c = cong (seqI (x ∷ [])) (seqI-++ xs ys c)

    entryO : VFun.entry gO ≡ seqI (ldN 0 hdr psO) (vfree 0 (hdr + wP) ⨾ codeTO)
    entryO = entO (proj₁ (freshV (wP + wR) 1)) psO rsO (take-fresh wP wR 1) (drop-fresh wP wR 1)

    FO : ℕ
    FO = proj₂ (freshV wR cO)

    nmO : Nms ([] ∣ (Coalg F S ⊗t S) ∷ [])
    nmO = [] ∥ₙ (psO ∷ [])

    module _ (p : (_ , κO) ∈ allK U) where
      LtO : VLow (st FO []) (call κO ⨾ end)
      LtO = vlow nmO (p , tt) retK (λ _ _ → grows-refl) (st cO []) fin-root

      belowO : BelowN cO nmO
      belowO = tt , (freshV-below wP 1 , tt)

  ----------------------------------------------------------------------
  -- 4. ★ a cell type's free trampoline (`tramp j (kfree X)`, at a live index): the contents into
  -- `xsF`, the cell freed, the contents' free called on them
  ----------------------------------------------------------------------

  private
    mapWith∈-∈ : ∀ {A B : Set} (xs : List A) (f : ∀ {x} → x Data.List.Membership.Propositional.∈ xs → B) {x}
                 (m : x Data.List.Membership.Propositional.∈ xs) → f m Data.List.Membership.Propositional.∈ mapWith∈ xs f
    mapWith∈-∈ (x ∷ xs) f (here refl) = here refl
    mapWith∈-∈ (x ∷ xs) f (there m)   = there (mapWith∈-∈ xs (λ p → f (there p)) m)

    ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
    ≡ᵇ-refl zero    = refl
    ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

    ∨-l : ∀ {a} b → a ≡ true → (a ∨ b) ≡ true
    ∨-l b refl = refl

    ∨-r : ∀ a {b} → b ≡ true → (a ∨ b) ≡ true
    ∨-r true  e = refl
    ∨-r false e = e

    any-∈ : ∀ j (xs : List ℕ) → j Data.List.Membership.Propositional.∈ xs → any (j ≡ᵇ_) xs ≡ true
    any-∈ j (x ∷ xs) (here refl) = ∨-l _ (≡ᵇ-refl j)
    any-∈ j (x ∷ xs) (there m)   = ∨-r (j ≡ᵇ x) (any-∈ j xs m)

  -- a cell type's free index is live
  live-f : ∀ {T} (m : T ∈ Univ.cts U) → liveT (idx (inFc m)) ≡ true
  live-f m = any-∈ _ liveIdx (∈-++⁺ʳ (mapWith∈ (Univ.cts U) (λ m′ → idx (inCc m′))) (mapWith∈-∈ (Univ.cts U) (λ m′ → idx (inFc m′)) m))

  module _ (X : LTy) (j : ℕ) where
    xsF : Nm
    xsF = proj₁ (freshV (wsz X) 1)

    FF : ℕ
    FF = proj₂ (freshV (wsz X) 1)

    -- the trampoline (`tramp`'s `trampF`)
    gF : VFun ℕ
    gF = tfun j 0 (λ c as xs → seqI (ldN c hdr xs ++ vfree c (hdr + wsz X) ∷ []) (vcall (nameOf j) xs [] ⨾ ret [])) (wsz X)

    codeTF : VCode ℕ
    codeTF = vcall (nameOf j) xsF [] ⨾ ret []

    entryF : VFun.entry gF ≡ seqI (ldN 0 hdr xsF) (vfree 0 (hdr + wsz X) ⨾ codeTF)
    entryF = seqI-++ (ldN 0 hdr xsF) (vfree 0 (hdr + wsz X) ∷ []) codeTF
      where
        seqI-++ : ∀ xs ys c → seqI (xs ++ ys) c ≡ seqI xs (seqI ys c)
        seqI-++ []       ys c = refl
        seqI-++ (x ∷ xs) ys c = cong (seqI (x ∷ [])) (seqI-++ xs ys c)

    nmF : Nms ([] ∣ X ∷ [])
    nmF = [] ∥ₙ (xsF ∷ [])

    module _ (p : (_ , kfree X) ∈ allK U) where
      LtF : VLow (st FF []) (call (kfree X) ⨾ end)
      LtF = vlow nmF (p , tt) retK (λ _ _ → grows-refl) (st FF []) fin-root

      belowF : BelowN FF nmF
      belowF = tt , (freshV-below (wsz X) 1 , tt)

  -- ★ the free trampoline at a cell type's live index (what `o-tfn` takes)
  trampF-eq : ∀ {X} (m : X ∈ Univ.cts U) → tramp (idx (inFc m)) (kfree X) ≡ gF X (idx (inFc m)) ∷ []
  trampF-eq {X} m = cong (λ z → if z then gF X (idx (inFc m)) ∷ [] else []) (live-f m)
