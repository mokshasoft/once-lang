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
--   cell's contents into `xsC` and keeps the cell; then `vcall j xsC rsC ⨾
--   recloseIs 0 w rsC qsC ⨾ ret [qsC₀]`, the lowering of `call (kcopy X) ⨾
--   epop ⨾ reclose ⨾ end` (the rest of the `ktrc X C` block, D741) at
--   `(xsC ∷ [0] ∷ []) ∥ ([] ∷ [])`, from `st c₂C []` (`LtC`); `entryC` and
--   `atC`.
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
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (grows-refl; fin-root; Fin; pre-snd)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names

module OneShot {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
         (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (tramp; seqI; tfun; liveT; liveIdx; trampFm; callN; freeTail)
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

    -- the point's code: the contents' free called, or (flat) nothing
    codeTF : Maybe (FlatK (kfree X)) → VCode ℕ
    codeTF m = freeTail j xsF m

    entryF : ∀ m → VFun.entry (gF m) ≡ seqI (ldN 0 hdr xsF) (vfree 0 (hdr + wsz X) ⨾ codeTF m)
    entryF m = seqI-++ (ldN 0 hdr xsF) (vfree 0 (hdr + wsz X) ∷ []) (codeTF m)

    nmF : Nms ([] ∣ X ∷ [])
    nmF = [] ∥ₙ (xsF ∷ [])

    -- the point's lowering, by `m`: its code `codeTF`, its state the trampoline's
    finF : ∀ m → Fin (st FF []) (proj₂ (callN nmF (kfree X) j (λ nm′ σ′ → retK nm′ σ′) (st FF []) m)) (st FF [])
    finF nothing           = fin-root
    finF (just (ffree w))  = fin-root

    atF : ∀ m → proj₁ (callN nmF (kfree X) j (λ nm′ σ′ → retK nm′ σ′) (st FF []) m) ≡ codeTF m
    atF nothing           = refl
    atF (just (ffree w))  = refl

    module _ (p : (_ , kfree X) ∈ allK U) where

      belowF : BelowN FF nmF
      belowF = tt , (freshV-below (wsz X) 1 , tt)

  -- ★ the point: `call (kfree X) ⨾ end` in the r-tr root, at the trampoline's names
  LtF : ∀ X (p : (_ , kfree X) ∈ allK U) → VLow (st (FF X (idx p)) []) (call (kfree X) ⨾ end)
  LtF X p = vlow (nmF X (idx p)) (p , tt) retK (λ _ _ → grows-refl) (st (FF X (idx p)) []) (finF X (idx p) (flatK? (kfree X)))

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
  open Lowering U ncty using (tramp; seqI; tfun; liveT; liveIdx; recloseIs; nth; trampCm; callJ; lowC)
  open In U using (inCc; inFc)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf using (retK)
  open At U ncty using (VLow; vlow; codeOf; pre-fst)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (freshV-below; freshV-end; freshV-len)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (BelowN)
  open OneShot {FS} ds f ldConst fr wordOf using (freshV-+; take-fresh; drop-fresh)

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

  -- (G1) a flat contents' copy: no copy call, the reclose's names straight after the contents'
  qsCf : ℕ → Nm
  qsCf w = proj₁ (freshV 5 (c₂C w))

  FCf : ℕ → ℕ
  FCf w = proj₂ (freshV 5 (c₂C w))

  -- the trampoline's last name, by `m` (`flatK?`'s)
  FCm : ∀ X → Maybe (FlatK (kcopy X)) → ℕ
  FCm X nothing  = FC (wsz X)
  FCm X (just _) = FCf (wsz X)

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

  -- the point's code: the contents' copy called, the fresh cell built (D741), its pointer returned;
  -- (G1) flat contents: the fresh cell of the contents' words, no call
  codeTC : ∀ X → ℕ → Maybe (FlatK (kcopy X)) → VCode ℕ
  codeTC X j nothing  = vcall (nameOf j) (xsC w ++ []) (rsC w) ⨾ seqI (recloseIs 0 w (rsC w) (qsC w)) (ret (nth (qsC w) 0 ∷ []))
    where w = wsz X
  codeTC X j (just _) = seqI (recloseIs 0 w (xsC w) (qsCf w)) (ret (nth (qsCf w) 0 ∷ []))
    where w = wsz X

  private
    ent : ∀ w j (ns xs rs qs : Nm) → take w ns ≡ xs → take w (drop w ns) ≡ rs → drop (w + w) ns ≡ qs
        → seqI (ldN 0 hdr (take w ns)) (vcall (nameOf j) (take w ns) (take w (drop w ns)) ⨾
            seqI (recloseIs 0 w (take w (drop w ns)) (drop (w + w) ns)) (ret (nth (drop (w + w) ns) 0 ∷ [])))
          ≡ seqI (ldN 0 hdr xs) (vcall (nameOf j) (xs ++ []) rs ⨾ seqI (recloseIs 0 w rs qs) (ret (nth qs 0 ∷ [])))
    ent w j ns _ _ _ refl refl refl =
      cong (λ z → seqI (ldN 0 hdr (take w ns)) (vcall (nameOf j) z (take w (drop w ns)) ⨾
                    seqI (recloseIs 0 w (take w (drop w ns)) (drop (w + w) ns)) (ret (nth (drop (w + w) ns) 0 ∷ []))))
           (sym (++-identityʳ (take w ns)))

    entf : ∀ w (ns xs qs : Nm) → take w ns ≡ xs → drop w ns ≡ qs
         → seqI (ldN 0 hdr (take w ns)) (seqI (recloseIs 0 w (take w ns) (drop w ns)) (ret (nth (drop w ns) 0 ∷ [])))
           ≡ seqI (ldN 0 hdr xs) (seqI (recloseIs 0 w xs qs) (ret (nth qs 0 ∷ [])))
    entf w ns _ _ refl refl = refl

  -- ★ the entry: the prologue (the cell kept), then the point's code
  entryC : ∀ X j m → VFun.entry (gC X j m) ≡ seqI (ldN 0 hdr (xsC (wsz X))) (codeTC X j m)
  entryC X j nothing  = ent (wsz X) j (proj₁ (freshV (wsz X + wsz X + 5) 1)) (xsC (wsz X)) (rsC (wsz X)) (qsC (wsz X))
                            (take-xs (wsz X)) (take-rs (wsz X)) (drop-qs (wsz X))
  entryC X j (just _) = entf (wsz X) (proj₁ (freshV (wsz X + 5) 1)) (xsC (wsz X)) (qsCf (wsz X))
                            (take-fresh (wsz X) 5 1) (drop-fresh (wsz X) 5 1)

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

    retCf : ℕ → VCode ℕ × St
    retCf w = ret (nth (qsCf w) 0 ∷ []) , st (FCf w) []

  module _ (X C : LTy) (j : ℕ) where
    private
      K : Nms (X ∷ C ∷ [] ∣ X ∷ []) → St → VCode ℕ × St
      K nm′ σ′ = lowC nm′ (epop ⨾ reclose {X = X} {C = C} ⨾ end) (tt , tt , tt) retK σ′

    -- the point's lowering, by `m`: its state at the end, its code
    finC : ∀ m → Fin (st (c₂C (wsz X)) []) (proj₂ (callJ (nmC X C) (kcopy X) j K (st (c₂C (wsz X)) []) m)) (st (FCm X m) [])
    finC nothing          = subst (λ z → Fin (st (c₂C (wsz X)) []) z (st (FC (wsz X)) [])) (sym (pre-snd (insC (wsz X) j) (retC (wsz X)))) fin-root
    finC (just (fcopy w)) = subst (λ z → Fin (st (c₂C (wsz X)) []) z (st (FCf (wsz X)) []))
                              (sym (pre-snd (recloseIs 0 (wsz X) (xsC (wsz X)) (qsCf (wsz X))) (retCf (wsz X)))) fin-root

    atCm : ∀ m → proj₁ (callJ (nmC X C) (kcopy X) j K (st (c₂C (wsz X)) []) m) ≡ codeTC X j m
    atCm nothing          = pre-fst (st (FC (wsz X)) []) (insC (wsz X) j) (retC (wsz X))
    atCm (just (fcopy w)) = pre-fst (st (FCf (wsz X)) []) (recloseIs 0 (wsz X) (xsC (wsz X)) (qsCf (wsz X))) (retCf (wsz X))

  module _ (X C : LTy) (p : (_ , kcopy X) ∈ allK U) where
    LtC : VLow (st (FCm X (flatK? (kcopy X))) []) (call (kcopy X) ⨾ epop ⨾ reclose {X = X} {C = C} ⨾ end)
    LtC = vlow (nmC X C) (p , tt , tt , tt) retK (λ _ _ → grows-refl) (st (c₂C (wsz X)) []) (finC X C (idx p) (flatK? (kcopy X)))

    atC : codeOf (st (FCm X (flatK? (kcopy X))) []) LtC ≡ codeTC X (idx p) (flatK? (kcopy X))
    atC = atCm X C (idx p) (flatK? (kcopy X))

  -- the names below the point's counter
  belowC : ∀ X C → BelowN (c₂C (wsz X)) (nmC X C)
  belowC X C = (freshV-below (wsz X) 1 , (zero< ∷ []) , tt) , (([] , tt))
    where
      zero< : 0 < c₂C (wsz X)
      zero< = Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤n+m 1 (wsz X))
                (Data.Nat.Properties.≤-reflexive (sym (freshV-end (wsz X) 1)))
