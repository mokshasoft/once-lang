-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.LentPass — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §3.3): `CoreOpt.LentArm`'s
-- rewrite as a pass over a program, run AFTER `CoreOpt.Lifted` on its output. Bottom-up, as
-- `Lifted.opt`: every subterm first, then the composite of a lent fold over a lifted producer
-- (`LentV`'s one constructor) is rewritten at the definitions before it (`lentAt ds`). A closure or
-- a loop over a rewritten body has its evidence decided again, else keeps its old body
-- (`Lifted.lam′`, …). Each label's body is rewritten over the already rewritten labels before it
-- (`lentDefs`), so the gate reads the very `Defs` the image's key `kbfold ds …` carries: the
-- report and the codegen agree by construction. Its law: `CoreOpt.LentPassSound`.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.LentPass (fmt : TargetNum) where

open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Data.Bool
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (gd?; WalkV; wv-L; wv-N; wv-no; walkV; reroundL; reroundN; keepL; keepN)
open import Once.LinCore.CoreOpt.Lifted fmt using (lam′; lamω′; lamωᶜ′; iter′; body1P; bodyωP)
open import Once.LinCore.CoreOpt.LentArm fmt using (LAlg; lentAt)
open import Data.Maybe using (Maybe; just; nothing)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Ev; lv-id; betaE)
open import Once.LinCore.CoreOpt.AccLoop fmt using (accLentAt)

-- ★ a composite, viewed: the lent fold's composite (`LentArm.lentC`), or any other
data LentV {Γ : Cx} : ∀ {E A B C} → Tm Γ E B C → Tm Γ E A B → Set where
  lv-at    : ∀ {F S X R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R) (q : Tm Γ One S X)
           → LentV (drop ⊗l lid) (lend (lcata F {at = a} (borrows p) alg) ∘l (ρl⁻ ∘l blift q))
  lv-other : ∀ {E A B C} {f : Tm Γ E B C} {g : Tm Γ E A B} → LentV f g

-- The view is built one former at a time, each over a term of fully general type (a match of the
-- whole composite at once leaves Agda's coverage check stuck on the computed indices, `LF∙`).

-- `drop ⊗l lid`
data DV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  dv-at    : ∀ {E X R} → DV {E = E} (drop {A = X} ⊗l lid {A = R})
  dv-other : ∀ {E A B} {t : Tm Γ E A B} → DV t

data DropV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  drop-at    : ∀ {E X} → DropV {E = E} (drop {A = X})
  drop-other : ∀ {E A B} {t : Tm Γ E A B} → DropV t

data IdV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  id-at    : ∀ {E R} → IdV {E = E} (lid {A = R})
  id-other : ∀ {E A B} {t : Tm Γ E A B} → IdV t

dropV : ∀ {Γ E A B} (t : Tm Γ E A B) → DropV t
dropV drop = drop-at
{-# CATCHALL #-}
dropV t = drop-other

idV : ∀ {Γ E A B} (t : Tm Γ E A B) → IdV t
idV lid = id-at
{-# CATCHALL #-}
idV t = id-other

dvPair : ∀ {Γ E A₁ A₂ B₁ B₂} (f : Tm Γ E A₁ B₁) (g : Tm Γ E A₂ B₂) → DropV f → IdV g → DV (f ⊗l g)
dvPair _ _ drop-at id-at = dv-at
dvPair f g drop-at id-other = dv-other
dvPair f g drop-other v = dv-other

dv : ∀ {Γ E A B} (t : Tm Γ E A B) → DV t
dv (f ⊗l g) = dvPair f g (dropV f) (idV g)
{-# CATCHALL #-}
dv t = dv-other

-- `lend (lcata F (borrows p) alg)`
data HV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  hv-at    : ∀ {F X R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R)
           → HV (lend (lcata F {at = a} (borrows p) alg))
  hv-other : ∀ {E A B} {t : Tm Γ E A B} → HV t

data CV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  cv-at    : ∀ {F X R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R)
           → CV (lcata F {at = a} (borrows p) alg)
  cv-other : ∀ {E A B} {t : Tm Γ E A B} → CV t

cataV : ∀ {Γ E A B} (t : Tm Γ E A B) → CV t
cataV (lcata F {at = a} (borrows p) alg) = cv-at a p alg
{-# CATCHALL #-}
cataV t = cv-other

hvLend : ∀ {Γ E X A B} (b : Tm Γ (E ⊗t X) A B) → CV b → HV (lend b)
hvLend _ (cv-at a p alg) = hv-at a p alg
hvLend b cv-other        = hv-other

hv : ∀ {Γ E A B} (t : Tm Γ E A B) → HV t
hv (lend b) = hvLend b (cataV b)
{-# CATCHALL #-}
hv t = hv-other

-- `ρl⁻ ∘l blift q`
data KV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  kv-at    : ∀ {E S X} (q : Tm Γ One S X) → KV {E = E} (ρl⁻ ∘l blift q)
  kv-other : ∀ {E A B} {t : Tm Γ E A B} → KV t

data RV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  rv-at    : ∀ {E X} → RV {E = E} (ρl⁻ {A = X})
  rv-other : ∀ {E A B} {t : Tm Γ E A B} → RV t

data BV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  bv-at    : ∀ {E S X} (q : Tm Γ One S X) → BV {E = E} (blift q)
  bv-other : ∀ {E A B} {t : Tm Γ E A B} → BV t

rhoV : ∀ {Γ E A B} (t : Tm Γ E A B) → RV t
rhoV ρl⁻ = rv-at
{-# CATCHALL #-}
rhoV t = rv-other

liftV : ∀ {Γ E A B} (t : Tm Γ E A B) → BV t
liftV (blift q) = bv-at q
{-# CATCHALL #-}
liftV t = bv-other

kvComp : ∀ {Γ E A M B} (f : Tm Γ E M B) (g : Tm Γ E A M) → RV f → BV g → KV (f ∘l g)
kvComp _ _ rv-at (bv-at q) = kv-at q
kvComp f g rv-at bv-other  = kv-other
kvComp f g rv-other v      = kv-other

kv : ∀ {Γ E A B} (t : Tm Γ E A B) → KV t
kv (f ∘l g) = kvComp f g (rhoV f) (liftV g)
{-# CATCHALL #-}
kv t = kv-other

-- `lend (lcata …) ∘l (ρl⁻ ∘l blift q)`
data GV {Γ : Cx} : ∀ {E A B} → Tm Γ E A B → Set where
  gv-at    : ∀ {F S X R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R) (q : Tm Γ One S X)
           → GV (lend (lcata F {at = a} (borrows p) alg) ∘l (ρl⁻ ∘l blift q))
  gv-other : ∀ {E A B} {t : Tm Γ E A B} → GV t

gvComp : ∀ {Γ E A M B} (f : Tm Γ E M B) (g : Tm Γ E A M) → HV f → KV g → GV (f ∘l g)
gvComp _ _ (hv-at a p alg) (kv-at q) = gv-at a p alg q
gvComp f g (hv-at a p alg) kv-other  = gv-other
gvComp f g hv-other v                = gv-other

gv : ∀ {Γ E A B} (t : Tm Γ E A B) → GV t
gv (f ∘l g) = gvComp f g (hv f) (kv g)
{-# CATCHALL #-}
gv t = gv-other

lentVOf : ∀ {Γ E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) → DV f → GV g → LentV f g
lentVOf _ _ dv-at (gv-at a p alg q) = lv-at a p alg q
lentVOf f g dv-at gv-other          = lv-other
lentVOf f g dv-other v              = lv-other

lentV : ∀ {Γ E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) → LentV f g
lentV f g = lentVOf f g (dv f) (gv g)

-- ★ (plan 0.159 arm 3, foldl) any other composite: a lent list's fold applied at once, where its algebra is
-- now made (`AccLoop.lentLeaf`), becomes the fold and its call side by side (`AccLoop.callTB`)
accL : ∀ {Γ E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) → Maybe (Ev lv-id f g) → Tm Γ E A C
accL f g (just e) = betaE e
accL f g nothing  = f ∘l g

-- the composite at its view
lentComp : ∀ {Γ E A B C} (ds : Defs Γ) (f : Tm Γ E B C) (g : Tm Γ E A B) → LentV f g → Tm Γ E A C
lentComp ds _ _ (lv-at a p alg q) = lentAt ds a p alg q
lentComp ds f g lv-other          = accL f g (accLentAt lv-id f g)

-- ★ THE PASS over a term, at the definitions before it
lentTm : ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → Tm Γ E A B
-- a loop: a list walk over its rewritten parts, the walk kept (`Rewrite.reroundL`); any other loop over its
-- rewritten round
lentIt : ∀ {Γ E A B} → Defs Γ → (f : Tm Γ E A (B ⊕t A)) (β : Blk f) → WalkV β → Tm Γ E A B

lentTm ds (f ∘l g)      = lentComp ds (lentTm ds f) (lentTm ds g) (lentV (lentTm ds f) (lentTm ds g))
lentTm ds (f ⊗l g)       = lentTm ds f ⊗l lentTm ds g
lentTm ds (lcase f g)    = lcase (lentTm ds f) (lentTm ds g)
lentTm ds (lcata F {at = a} w alg) = lcata F {at = a} w (lentTm ds alg)
lentTm ds (lend b)       = lend (lentTm ds b)
lentTm ds (blift f)      = blift (lentTm ds f)
lentTm ds (bfst f)       = bfst (lentTm ds f)
lentTm ds (bsnd f)       = bsnd (lentTm ds f)
lentTm ds (bcaseE f g)   = bcaseE (lentTm ds f) (lentTm ds g)
lentTm ds (bout f)       = bout (lentTm ds f)
lentTm ds (llam b γ)     = lam′ b γ (lentTm ds b)
lentTm ds (llamω b γ)    = lamω′ b γ (lentTm ds b)
lentTm ds (llamωᶜ b₀ γ)  = lamωᶜ′ b₀ γ (lentTm ds b₀)
lentTm ds (liter f β)    = lentIt ds f β (walkV β)
{-# CATCHALL #-}
lentTm ds t              = t

lentIt ds _ _ (wv-L {nc = nc} {st = st} βn βs) = keepL βn βs (reroundL (lentTm ds nc) (lentTm ds st))
lentIt ds _ _ (wv-N {nc = nc} {st = st} βn βs) = keepN βn βs (reroundN (lentTm ds nc) (lentTm ds st))
lentIt ds f β wv-no                            = iter′ f β (lentTm ds f)

-- a body over its rewritten term
lentBody : ∀ {Γ σ} → Defs Γ → Body Γ σ → Body Γ σ
lentBody {σ = sg _ g _ _ _} ds (b1 b γ) = body1P b γ (lentTm ds b) (gd? g (lentTm ds b))
lentBody {σ = sg _ g _ _ _} ds (bω b γ) = bodyωP b γ (lentTm ds b) (gd? g (lentTm ds b))

-- ★ each label's body at the rewritten labels before it
lentDefs : ∀ {Γ} → Defs Γ → Defs Γ
lentDefs ε        = ε
lentDefs (ds ▸ b) = lentDefs ds ▸ lentBody (lentDefs ds) b
