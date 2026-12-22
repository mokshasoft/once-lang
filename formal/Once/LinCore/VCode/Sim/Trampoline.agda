-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Trampoline (was `VTrPt`, `VTrPtW`, `VTrPtC`; merged by
-- T4b: one concern, split only for ownership) — plan 0.159 (D740/D741): ★ A
-- TRAMPOLINE PAST ITS CELL PART, as the relation's root
-- (`VCode.Sim.Relation.Root.r-tr`). The code equations are stated once here,
-- over the abstract names (D700).
--
-- * `OneShot`: a one-shot body's trampoline (`VCode.Compile.Lower.tramp j
--   (kbody1 …)`, a `tfun`): its parameters the cell `0` and the argument's
--   names `as₁`; its prologue loads the cell's contents into `xs₁` and frees
--   the cell; then `vcall j (xs₁ ++ as₁) rs₁ ⨾ ret rs₁`, which is the
--   lowering of `call (kbody1 …) ⨾ end` (the rest of the image's `ktr1`
--   block) at the names `[] ∥ (xs₁ ++ as₁)`, from the state `st c₂ []`
--   (`Lt1`); `entry1` (the trampoline's entry is its prologue, then the
--   point's code). Also a ν's observation and a cell's free trampolines.
-- * `ManyUse`: a many-use body's trampoline (`tramp j (kbodyω …)`): the same
--   names, its prologue keeps the cell (a lent call: no `vfree`); then
--   `vcall j (xs₁ ++ as₁) rs₁ ⨾ ret rs₁`, the lowering of `call (kbodyω …) ⨾
--   epop ⨾ end` (the rest of the `ktrω` block) at `(xs₁ ∷ [0] ∷ []) ∥ (as₁ ∷
--   [])` (the view: the contents over the cell), from `st c₂ []` (`Ltω`).
-- * `Copy`: a cell type's copy trampoline (`tramp j (kcopy X)` at a live
--   index, `trampC`): its parameter the cell `0`; its prologue loads the
--   cell's contents into `xsC` and keeps the cell; then `copyTail`, the
--   lowering of `call (kcopy X) ⨾ epop ⨾ reclose ⨾ end` (the rest of the
--   `ktrc X C` block, D741) at `(xsC ∷ [0] ∷ []) ∥ ([] ∷ [])`, from `st c₂C []`
--   (`LtC`, its final state `stC`: a null-nil list's copy is tested at the call,
--   its blocks the trampoline's); `entryC`, `atC`, `retTC`. A cell's free
--   likewise (`freeTail`, `LtF`, `stF`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.List.Membership.Propositional using (_∈_; mapWith∈)
open import Data.Product.Base using (_,_; proj₁; proj₂; _×_)
open import Data.Unit.Base using (tt)
import Data.Maybe
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.Bool.ListAction using (any)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ʳ; ∈-++⁺ˡ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr; StoredValue)
open import Once.CCC.Label using (e-fn)
open import Data.List.Base using (List; []; _∷_; _++_; take; drop; length)
open import Data.List.Properties using (++-identityʳ)

module Once.LinCore.VCode.Sim.Trampoline
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LTy; _⊗t_; Gd; LF∙; Nu; Coalg; Fn; many)
open import Once.LinCore.Image.Machine fmt bw using (Key; bsig; kbody1; kobs; kfree; call; _⨾_; end; kbodyω; epop; kcopy; reclose)
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW; module In; Univ)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.Core.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Once.LinCore.VCode.Syntax fmt using (VFun; vfun; module VFun; VCode; vcall; vfree; ret; leave; _⨾_; VIns)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; Nms; _∥ₙ_; st; freshV; ldN; module Lowering; St; FlatK; ffree; fcopy; flatK?)
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (grows-refl; fin-root; Fin)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Check.Soundness fmt using (retF)
import Once.LinCore.VCode.Shape.CellTrampolines
import Once.LinCore.VCode.Shape.Lowering
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names

module OneShot {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI; tfun; liveT; liveIdx; trampFm; freeTail)
  open In U using (inCc; inFc)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (retK; Root; r-tr; rootFun)
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; below-up; freshV-ge; freshV-below; freshV-end; freshV-len)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (BelowN)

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
  hdF []      = vfun (e-fn (nameOf 0)) 0 [] leave [] 1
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

  private
    seqI-++ : ∀ xs ys c → seqI (xs ++ ys) c ≡ seqI xs (seqI ys c)
    seqI-++ []       ys c = refl
    seqI-++ (x ∷ xs) ys c = cong (seqI (x ∷ [])) (seqI-++ xs ys c)

  module _ (X : LTy) (j : ℕ) where
    xsF : Nm
    xsF = proj₁ (freshV (wsz X) 1)

    FF : ℕ
    FF = proj₂ (freshV (wsz X) 1)

    -- the trampoline (`tramp`'s `trampFm`), by whether the contents are flat (G1: `m`, `flatK?`'s)
    gF : Maybe (FlatK (kfree X)) → VFun ℕ
    gF m = trampFm j X m

    -- the point's lowering: its code (the contents' free called, tested first for a null-nil list, or (flat)
    -- nothing), the state it ends in (the test's blocks, the trampoline's)
    codeTF : Maybe (FlatK (kfree X)) → VCode ℕ
    codeTF m = proj₁ (freeTail j X m)

    stF : Maybe (FlatK (kfree X)) → St
    stF m = proj₂ (freeTail j X m)

    entryF : ∀ m → VFun.entry (gF m) ≡ seqI (ldN 0 hdr xsF) (vfree 0 (hdr + wsz X) ⨾ codeTF m)
    entryF m = seqI-++ (ldN 0 hdr xsF) (vfree 0 (hdr + wsz X) ∷ []) (codeTF m)

    nmF : Nms ([] ∣ X ∷ [])
    nmF = [] ∥ₙ (xsF ∷ [])

    module _ (p : (_ , kfree X) ∈ allK U) where

      belowF : BelowN FF nmF
      belowF = tt , (freshV-below (wsz X) 1 , tt)

  -- ★ the point: `call (kfree X) ⨾ end` in the r-tr root, at the trampoline's names
  LtF : ∀ X (p : (_ , kfree X) ∈ allK U) → VLow (stF X (idx p) (flatK? (kfree X))) (call (kfree X) ⨾ end)
  LtF X p = vlow (nmF X (idx p)) (p , tt) retK (λ _ _ → grows-refl) (st (FF X (idx p)) []) fin-root

  -- its returns: no word (`Shape.CellTrampolines`, which reads the program in the call's check alone)
  retTF : ∀ X (p : (_ , kfree X) ∈ allK U) m → retF (just 0) (gF X (idx p) m) ≡ true
  retTF X p m = Once.LinCore.VCode.Shape.CellTrampolines.CT.free-ret fmt ans bw {FS} U ncty ldConst [] (idx p) X m (λ ch → Once.LinCore.VCode.Shape.Lowering.CH.CallHR.blk ch p)

  -- ★ the free trampoline at a cell type's live index (what `o-tfn` takes)
  trampF-eq : ∀ {X} (m : X ∈ Univ.cts U) → tramp (idx (inFc m)) (kfree X) ≡ gF X (idx (inFc m)) (flatK? (kfree X)) ∷ []
  trampF-eq {X} m = cong (λ z → if z then gF X (idx (inFc m)) (flatK? (kfree X)) ∷ [] else []) (live-f m)

module ManyUse {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (retK)
  open At U ncty using (VLow; vlow; module VLow; codeOf)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (below-up; freshV-below; freshV-end)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (BelowN)
  open OneShot {FS} ds f ldConst fr wordOf using (as₁; c₁; xs₁; c₂; rs₁; c₃; hdF; take-fresh; drop-fresh)

  private
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m c w) (Data.Nat.Properties.≤-reflexive (sym (freshV-end w c)))

  module _ {Δ g X A B} (dz : Defs Δ) (b : Tm Δ X A B) (γ : Gd g b) (j : ℕ) where
    κω : Key (bsig (Data.Maybe.just X) A B)
    κω = kbodyω dz b γ

    gω : VFun ℕ
    gω = hdF (tramp j κω)

    -- ★ the trampoline table's entry (what `o-tfn` takes)
    trampω : tramp j κω ≡ gω ∷ []
    trampω = refl

    paramsω : VFun.params gω ≡ 0 ∷ as₁ (wsz A)
    paramsω = refl

    blocksω : VFun.blocks gω ≡ []
    blocksω = refl

    -- the point's code: the body's call on the contents and the argument, the results returned
    codeTω : VCode ℕ
    codeTω = vcall (nameOf j) (xs₁ (wsz A) (wsz X) ++ as₁ (wsz A)) (rs₁ (wsz A) (wsz X) (wsz B)) ⨾ ret (rs₁ (wsz A) (wsz X) (wsz B))

    private
      ent : ∀ (ns xs rs : Nm) → take (wsz X) ns ≡ xs → drop (wsz X) ns ≡ rs
          → seqI (ldN 0 hdr (take (wsz X) ns)) (vcall (nameOf j) (take (wsz X) ns ++ as₁ (wsz A)) (drop (wsz X) ns) ⨾ ret (drop (wsz X) ns))
            ≡ seqI (ldN 0 hdr xs) (vcall (nameOf j) (xs ++ as₁ (wsz A)) rs ⨾ ret rs)
      ent ns _ _ refl refl = refl

    -- ★ the entry: the prologue (the cell kept), then the point's code
    entryω : VFun.entry gω ≡ seqI (ldN 0 hdr (xs₁ (wsz A) (wsz X))) codeTω
    entryω = ent (proj₁ (freshV (wsz X + wsz B) (c₁ (wsz A)))) (xs₁ (wsz A) (wsz X)) (rs₁ (wsz A) (wsz X) (wsz B))
                 (take-fresh (wsz X) (wsz B) (c₁ (wsz A))) (drop-fresh (wsz X) (wsz B) (c₁ (wsz A)))

    -- ★ the point: `call κω ⨾ epop ⨾ end` in the r-tr root, at the trampoline's names
    Fω : ℕ
    Fω = c₃ (wsz A) (wsz X) (wsz B)

    nmω : Nms (X ∷ Fn many g A B ∷ [] ∣ A ∷ [])
    nmω = (xs₁ (wsz A) (wsz X) ∷ (0 ∷ []) ∷ []) ∥ₙ (as₁ (wsz A) ∷ [])

    module _ (p : (_ , κω) ∈ allK U) where
      Ltω : VLow (st Fω []) (call κω ⨾ epop ⨾ end)
      Ltω = vlow nmω (p , tt , tt) retK (λ _ _ → grows-refl) (st (c₂ (wsz A) (wsz X)) []) fin-root

      atω : codeOf (st Fω []) Ltω ≡ vcall (nameOf (idx p)) (xs₁ (wsz A) (wsz X) ++ as₁ (wsz A)) (rs₁ (wsz A) (wsz X) (wsz B))
                                      ⨾ ret (rs₁ (wsz A) (wsz X) (wsz B))
      atω = refl

      -- the names below the point's counter
      belowω : BelowN (c₂ (wsz A) (wsz X)) nmω
      belowω = (freshV-below (wsz X) (c₁ (wsz A)) , (zero< ∷ []) , tt)
             , (below-up (as₁ (wsz A)) (freshV-below (wsz A) 1) c₁≤c₂ , tt)
        where
          c₁≤c₂ : c₁ (wsz A) ≤ c₂ (wsz A) (wsz X)
          c₁≤c₂ = up-fresh (wsz X) (c₁ (wsz A))
          zero< : 0 < c₂ (wsz A) (wsz X)
          zero< = Data.Nat.Properties.≤-trans (up-fresh (wsz A) 1) c₁≤c₂

module Copy {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI; tfun; liveT; liveIdx; trampCm; copyTail; callJ; lowC)
  open In U using (inCc; inFc)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (retK)
  open At U ncty using (VLow; vlow; codeOf)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (freshV-below; freshV-end; freshV-len)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (BelowN)
  open OneShot {FS} ds f ldConst fr wordOf using (freshV-+; take-fresh; drop-fresh)

  ----------------------------------------------------------------------
  -- 1. the names: the contents' (`freshV` from 1, the cell `0`)
  ----------------------------------------------------------------------

  xsC : ℕ → Nm
  xsC w = proj₁ (freshV w 1)

  c₂C : ℕ → ℕ
  c₂C w = proj₂ (freshV w 1)

  ----------------------------------------------------------------------
  -- 2. ★ the trampoline (`tramp`'s `trampC`), at a live index
  ----------------------------------------------------------------------

  gC : ∀ X → ℕ → Maybe (FlatK (kcopy X)) → VFun ℕ
  gC X j m = trampCm j X m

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
  trampC-eq : ∀ {X} (m : X ∈ Univ.cts U) → tramp (idx (inCc m)) (kcopy X) ≡ gC X (idx (inCc m)) (flatK? (kcopy X)) ∷ []
  trampC-eq {X} m = cong (λ z → if z then gC X (idx (inCc m)) (flatK? (kcopy X)) ∷ [] else []) (live-c m)

  -- the point's lowering: its code (the contents' copy called, tested first for a null-nil list, the fresh cell
  -- built (D741), its pointer returned; (G1) flat contents: no call), the state it ends in
  codeTC : ∀ X → ℕ → Maybe (FlatK (kcopy X)) → VCode ℕ
  codeTC X j m = proj₁ (copyTail j X m)

  stC : ∀ X → ℕ → Maybe (FlatK (kcopy X)) → St
  stC X j m = proj₂ (copyTail j X m)

  -- ★ the entry: the prologue (the cell kept), then the point's code
  entryC : ∀ X j m → VFun.entry (gC X j m) ≡ seqI (ldN 0 hdr (xsC (wsz X))) (codeTC X j m)
  entryC X j m = refl

  ----------------------------------------------------------------------
  -- 3. ★ the point: `call (kcopy X) ⨾ epop ⨾ reclose ⨾ end` in the r-tr root
  ----------------------------------------------------------------------

  nmC : ∀ X C → Nms (X ∷ C ∷ [] ∣ One ∷ [])
  nmC X C = (xsC (wsz X) ∷ (0 ∷ []) ∷ []) ∥ₙ ([] ∷ [])

  -- the point's lowering at any cell type `C` is the trampoline's (it reads no cell type)
  tailC : ∀ X C j m → callJ (nmC X C) (kcopy X) j
                        (λ nm′ σ′ → lowC nm′ (epop ⨾ reclose {X = X} {C = C} ⨾ end) (tt , tt , tt) retK σ′) (st (c₂C (wsz X)) []) m
                    ≡ copyTail j X m
  tailC X C j nothing          = refl
  tailC X C j (just (fcopy w)) = refl

  module _ (X C : LTy) (p : (_ , kcopy X) ∈ allK U) where
    LtC : VLow (stC X (idx p) (flatK? (kcopy X))) (call (kcopy X) ⨾ epop ⨾ reclose {X = X} {C = C} ⨾ end)
    LtC = vlow (nmC X C) (p , tt , tt , tt) retK (λ _ _ → grows-refl) (st (c₂C (wsz X)) [])
            (subst (λ q → Fin (st (c₂C (wsz X)) []) (proj₂ q) (stC X (idx p) (flatK? (kcopy X)))) (sym (tailC X C (idx p) (flatK? (kcopy X)))) fin-root)

    atC : codeOf (stC X (idx p) (flatK? (kcopy X))) LtC ≡ codeTC X (idx p) (flatK? (kcopy X))
    atC = cong proj₁ (tailC X C (idx p) (flatK? (kcopy X)))

  -- its returns: the fresh cell's pointer
  retTC : ∀ X (p : (_ , kcopy X) ∈ allK U) m → retF (just 1) (gC X (idx p) m) ≡ true
  retTC X p m = Once.LinCore.VCode.Shape.CellTrampolines.CT.copy-ret fmt ans bw {FS} U ncty ldConst [] (idx p) X m (λ ch → Once.LinCore.VCode.Shape.Lowering.CH.CallHR.blk ch p)

  -- the names below the point's counter
  belowC : ∀ X C → BelowN (c₂C (wsz X)) (nmC X C)
  belowC X C = (freshV-below (wsz X) 1 , (zero< ∷ []) , tt) , (([] , tt))
    where
      zero< : 0 < c₂C (wsz X)
      zero< = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m 1 (wsz X))
                (Data.Nat.Properties.≤-reflexive (sym (freshV-end (wsz X) 1)))
