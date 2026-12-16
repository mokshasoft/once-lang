-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Rewrite (was `CoreOpt`, T4b) — plan 0.159 T1 b (D625): core-to-core
-- rewrites on the `--vcode` path, so a fold's algebra is a plain term the
-- schema recognisers (T1 c) can read. Proved (D745): `CoreOpt.Sound`
-- relates every term to its rewrite; the apex is stated over the optimised
-- core (`VCode.Apex.OptimisedFlat`).
--
-- The rewrite: a closure whose environment is built from KNOWN closures
-- (`llamω b`, `llamωᶜ b₀`, pairs of them) has each lent call of them (`bev`,
-- reached by `bfst`/`bsnd`) replaced by the closure's body over that
-- closure's own environment. Law: `bev` on the environment `llamω b x` is `b`
-- on `x` (the closure's meaning, D424/D428); for an owned body, a lent call
-- runs it on a copy (D480: `copyIn`). Where the environment is used any other
-- way, nothing is rewritten.
--
-- (G4, plan 0.159 T4d: the compiled pass is `CoreOpt.Lifted`, which also takes known tags,
-- `CoreOpt.KnownTag`; this module's own `opt`, no longer called, was deleted 2026-12-15. Its shared
-- parts, `blk?`, `gd?`, `KEnv`, `sub`, `reroundL`, are used by the lifted pass.)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Rewrite (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing; _>>=_)
import Data.Bool
open import Once.SigOp.Info using (SigOpSem; blockV; module SigOpInfo)
open import Once.Arith.Machine.IR using (MArithIR; aadd; amul; ainput)
open import Once.Arith.Machine.Shape using (go-fst; go-snd; here-int)
open import Once.Arith.Type using (NInt)
open import Data.Product using (Σ; _,_; _×_)
open import Once.LinCore.Core.Syntax fmt

------------------------------------------------------------------------
-- 1. A finite block, decided (`Gd act t = Blk t`)
------------------------------------------------------------------------

-- (public: `CoreOpt.Recognise.MonoidInversion` inverts the recogniser through `m2`)
m2 : ∀ {X Y Z : Set} → (X → Y → Z) → Maybe X → Maybe Y → Maybe Z
m2 h (just x) (just y) = just (h x y)
m2 h (just x) nothing  = nothing
m2 h nothing  _        = nothing

m1 : ∀ {X Z : Set} → (X → Z) → Maybe X → Maybe Z
m1 h (just x) = just (h x)
m1 h nothing  = nothing

-- ★ (plan 0.159 M-Acc) whether a loop's round is a list walk: its evidence, kept in the term, read (a view at
-- general indices, so no constructor's index is compared)
data WalkV {Γ E} : ∀ {A C} {f : Tm Γ E A C} → Blk f → Set where
  wv-L  : ∀ {b A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} (βn : Blk nc) (βs : Blk st)
        → WalkV (k-roundL βn βs)
  wv-N  : ∀ {A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E (One ⊗t A) A} (βn : Blk nc) (βs : Blk st)
        → WalkV (k-roundN βn βs)
  wv-no : ∀ {A C} {f : Tm Γ E A C} {β : Blk f} → WalkV β

walkV : ∀ {Γ E A C} {f : Tm Γ E A C} (β : Blk f) → WalkV β
walkV (k-roundL βn βs) = wv-L βn βs
walkV (k-roundN βn βs) = wv-N βn βs
{-# CATCHALL #-}
walkV β                = wv-no

-- a loop over a list walk is a finite block (`Syntax.k-walkL`); no other loop is decided one
walkB : ∀ {Γ E A B} {f : Tm Γ E A (B ⊕t A)} {β : Blk f} → WalkV β → Maybe (Blk (liter f β))
walkB (wv-L βn βs) = just k-walkL
walkB (wv-N βn βs) = just k-walkN
walkB wv-no        = nothing

blk? : ∀ {Γ E A B} (t : Tm Γ E A B) → Maybe (Blk t)
blk? lid              = just k-id
blk? (f ∘l g)         = m2 k-∘ (blk? f) (blk? g)
blk? (f ⊗l g)         = m2 k-⊗ (blk? f) (blk? g)
blk? ρl               = just k-ρ
blk? ρl⁻              = just k-ρ⁻
blk? lul              = just k-lul
blk? lul⁻             = just k-lul⁻
blk? lassoc           = just k-assoc
blk? lassoc⁻          = just k-assoc⁻
blk? lswap            = just k-swap
blk? dup              = just k-dup
blk? drop             = just k-drop
blk? linl             = just k-inl
blk? linr             = just k-inr
blk? (lcase f g)      = m2 k-case (blk? f) (blk? g)
blk? lzero            = just k-zero
blk? ldist            = just k-dist
blk? lIn              = just k-in
blk? lOutμ            = just k-out
blk? (lcata F w alg)  = m1 k-cata (blk? alg)
blk? (lclo F p)       = just k-clo
blk? (lapp {g = act} p) = just k-app
blk? (lapp {g = eff} p) = nothing
blk? (lend b)         = m1 k-lend (blk? b)
blk? (blift f)        = m1 k-lift (blk? f)
blk? (bfst f)         = m1 k-fst (blk? f)
blk? (bsnd f)         = m1 k-snd (blk? f)
blk? (bcaseE f g)     = m2 k-caseE (blk? f) (blk? g)
blk? (bout f)         = m1 k-bout (blk? f)
blk? bcopy            = just k-copy
blk? (bapp {g = act} p) = just k-bapp
blk? (bapp {g = eff} p) = nothing
blk? (llam b γ)       = just k-lam
blk? (llamω b γ)      = just k-lamω
blk? (lev {g = act})  = just k-ev
blk? (lev {g = eff})  = nothing
blk? (bev {g = act})  = just k-bev
blk? (bev {g = eff})  = nothing
blk? (llamωᶜ b₀ γ)    = just k-lamωᶜ
blk? (levω {g = act}) = just k-evω
blk? (levω {g = eff}) = nothing
blk? lunf             = just k-unf
blk? lout             = just k-nout
blk? (lconst v)       = just k-const
blk? (lop s)          = just k-op
blk? (liter f β)      = walkB (walkV β)

-- ★ (plan 0.159 M-Acc, decided 2026-12-15) a list walk rebuilt over its parts: its round is fixed structure
-- (`Syntax.k-roundL`'s index, read off the evidence), so a pass rewrites the parts and the walk stays a walk;
-- `nothing` where a part is not a finite block. Shared by `CoreOpt.AccLoop` (which builds walks) and every
-- pass's loop clause (which keeps them)
evL : ∀ {Γ E b A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A}
    → Maybe (Blk nc) → Maybe (Blk st) → Maybe (Tm Γ E (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A) B)
evL (just βn) (just βs) = just (liter _ (k-roundL βn βs))
evL (just βn) nothing   = nothing
evL nothing   _         = nothing

evN : ∀ {Γ E A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E (One ⊗t A) A}
    → Maybe (Blk nc) → Maybe (Blk st) → Maybe (Tm Γ E (μt (Kone ⊕f Idf) ⊗t A) B)
evN (just βn) (just βs) = just (liter _ (k-roundN βn βs))
evN (just βn) nothing   = nothing
evN nothing   _         = nothing

reroundL : ∀ {Γ E b A B} (nc : Tm Γ E (One ⊗t A) B) (st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A)
         → Maybe (Tm Γ E (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A) B)
reroundL nc st = evL (blk? nc) (blk? st)

reroundN : ∀ {Γ E A B} (nc : Tm Γ E (One ⊗t A) B) (st : Tm Γ E (One ⊗t A) A) → Maybe (Tm Γ E (μt (Kone ⊕f Idf) ⊗t A) B)
reroundN nc st = evN (blk? nc) (blk? st)

-- a total pass's walk: over its rewritten parts, else the walk as it was
keepL : ∀ {Γ E b A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E ((Bt b ⊗t One) ⊗t A) A} (βn : Blk nc) (βs : Blk st)
      → Maybe (Tm Γ E (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A) B) → Tm Γ E (μt (Kone ⊕f (Kb b ⊗f Idf)) ⊗t A) B
keepL βn βs (just t) = t
keepL βn βs nothing  = liter _ (k-roundL βn βs)

keepN : ∀ {Γ E A B} {nc : Tm Γ E (One ⊗t A) B} {st : Tm Γ E (One ⊗t A) A} (βn : Blk nc) (βs : Blk st)
      → Maybe (Tm Γ E (μt (Kone ⊕f Idf) ⊗t A) B) → Tm Γ E (μt (Kone ⊕f Idf) ⊗t A) B
keepN βn βs (just t) = t
keepN βn βs nothing  = liter _ (k-roundN βn βs)

-- a grade's evidence for a term, decided
gd? : ∀ {Γ E A B} (g : Gr) (t : Tm Γ E A B) → Maybe (Gd g t)
gd? act t = blk? t
gd? eff t = just Data.Unit.tt
  where import Data.Unit

------------------------------------------------------------------------
-- 2. Known environments and the substitution of their closures' bodies
------------------------------------------------------------------------

-- words only: no cell anywhere in a value of the type, so a copy of it is free (moving words)
wordsOnly : LTy → Data.Bool.Bool
wordsOnly One       = Data.Bool.true
wordsOnly Zero      = Data.Bool.true
wordsOnly (A ⊗t B)  = wordsOnly A Data.Bool.∧ wordsOnly B
wordsOnly (A ⊕t B)  = wordsOnly A Data.Bool.∧ wordsOnly B
wordsOnly (Ct l X)  = wordsOnly X
wordsOnly (Bt b)    = Data.Bool.true
wordsOnly (Fn k g A B) = Data.Bool.false
wordsOnly (Nu F)    = Data.Bool.false
wordsOnly (μt F)    = Data.Bool.false

-- `KEnv Y X`: a lent environment of type `Y` whose closures are known; `X` what it becomes
data KEnv {Γ : Cx} : LTy → LTy → Set where
  kid : ∀ {Y} → KEnv Y Y
  kω  : ∀ {g X A B} → Tm Γ X A B → KEnv (Fn many g A B) X
  kωᶜ : ∀ {g X A B} → LTm Γ (X ⊗t A) B → KEnv (Fn many g A B) X
  k⊗  : ∀ {Y₁ Y₂ X₁ X₂} → KEnv {Γ} Y₁ X₁ → KEnv {Γ} Y₂ X₂ → KEnv (Y₁ ⊗t Y₂) (X₁ ⊗t X₂)
  -- (plan 0.159 M-Acc prototype, `CoreOpt.AccLoop`) a part the term must not read: gone
  kno : ∀ {Y} → KEnv Y One

-- every lent call of a known closure replaced by its body; `nothing` where the environment is used
-- otherwise (copied whole, cased on, applied as a label)
mutual
  sub : ∀ {Γ Y X A B} → KEnv {Γ} Y X → Tm Γ Y A B → Maybe (Tm Γ X A B)
  sub k t = go t k

  -- split on the term first (exact splitting), the environment in the helpers below
  go : ∀ {Γ Y X A B} → Tm Γ Y A B → KEnv {Γ} Y X → Maybe (Tm Γ X A B)
  go bev k          = subBev k
  go (bfst f) k     = subFst k f
  go (bsnd f) k     = subSnd k f
  go lid k          = just lid
  go (f ∘l g) k     = m2 _∘l_ (go f k) (go g k)
  go (f ⊗l g) k     = m2 _⊗l_ (go f k) (go g k)
  go ρl k           = just ρl
  go ρl⁻ k          = just ρl⁻
  go lul k          = just lul
  go lul⁻ k         = just lul⁻
  go lassoc k       = just lassoc
  go lassoc⁻ k      = just lassoc⁻
  go lswap k        = just lswap
  go dup k          = just dup
  go drop k         = just drop
  go linl k         = just linl
  go linr k         = just linr
  go (lcase f g) k  = m2 lcase (go f k) (go g k)
  go lzero k        = just lzero
  go ldist k        = just ldist
  go lIn k          = just lIn
  go lOutμ k        = just lOutμ
  go (lcata F {at = a} owns alg) k = m1 (lcata F {at = a} owns) (go alg k)
  go (lcata F {at = a} (borrows p) alg) k = onlyId k (lcata F {at = a} (borrows p) alg)
  go (lclo F p) k   = just (lclo F p)
  go (lapp p) k     = just (lapp p)
  go (lend b) k     = m1 lend (go b (k⊗ k kid))
  go (blift f) k    = just (blift f)
  go (bcaseE f g) k = onlyId k (bcaseE f g)
  go (bout f) k     = onlyId k (bout f)
  go bcopy k        = onlyId k bcopy
  go (bapp p) k     = onlyId k (bapp p)
  go (llam b γ) k   = just (llam b γ)
  go (llamω b γ) k  = just (llamω b γ)
  go lev k          = just lev
  go (llamωᶜ b₀ γ) k = just (llamωᶜ b₀ γ)
  go levω k         = just levω
  go lunf k         = just lunf
  go lout k         = just lout
  go (lconst v) k   = just (lconst v)
  go (lop s) k      = just (lop s)
  go (liter f β) k  = goIt f β (walkV β) k

  -- a list walk over its substituted parts (the walk kept); any other loop over its substituted round
  goIt : ∀ {Γ Y X A B} (f : Tm Γ Y A (B ⊕t A)) (β : Blk f) → WalkV β → KEnv {Γ} Y X → Maybe (Tm Γ X A B)
  goIt _ _ (wv-L {nc = nc} {st = st} βn βs) k = go nc k >>= λ nc′ → go st k >>= λ st′ → reroundL nc′ st′
  goIt _ _ (wv-N {nc = nc} {st = st} βn βs) k = go nc k >>= λ nc′ → go st k >>= λ st′ → reroundN nc′ st′
  goIt f β wv-no k = go f k >>= λ f′ → m1 (liter f′) (blk? f′)

  subBev : ∀ {Γ g A B X} → KEnv {Γ} (Fn many g A B) X → Maybe (Tm Γ X A B)
  subBev kid      = just bev
  subBev (kω b)   = just b
  subBev (kωᶜ b₀) = just (blift b₀ ∘l (bcopy ⊗l lid) ∘l lul⁻)
  subBev kno      = nothing

  subFst : ∀ {Γ E₁ E₂ A B X} → KEnv {Γ} (E₁ ⊗t E₂) X → Tm Γ E₁ A B → Maybe (Tm Γ X A B)
  subFst kid f          = just (bfst f)
  subFst (k⊗ k₁ k₂) f   = m1 bfst (go f k₁)
  subFst kno f          = nothing

  subSnd : ∀ {Γ E₁ E₂ A B X} → KEnv {Γ} (E₁ ⊗t E₂) X → Tm Γ E₂ A B → Maybe (Tm Γ X A B)
  subSnd kid f          = just (bsnd f)
  subSnd (k⊗ k₁ k₂) f   = m1 bsnd (go f k₂)
  subSnd kno f          = nothing

  -- a use of the environment the substitution does not see through: only unchanged
  onlyId : ∀ {Γ Y X A B} → KEnv {Γ} Y X → Tm Γ Y A B → Maybe (Tm Γ X A B)
  onlyId kid t = just t
  {-# CATCHALL #-}
  onlyId k   t = nothing

------------------------------------------------------------------------
-- 3. The one op the monoid recogniser's table has (`CoreOpt.Recognise.Table`)
------------------------------------------------------------------------

-- the integer add block, either operand order (`as-block` of `arith.add.int`)
isAddSem : ∀ {A B} → SigOpSem A B → Data.Bool.Bool
isAddSem (blockV {n = NInt} (aadd (ainput (go-fst here-int)) (ainput (go-snd here-int))) _ _) = Data.Bool.true
isAddSem (blockV {n = NInt} (aadd (ainput (go-snd here-int)) (ainput (go-fst here-int))) _ _) = Data.Bool.true
{-# CATCHALL #-}
isAddSem _ = Data.Bool.false

-- the integer add sigop
isAdd : Sig → Data.Bool.Bool
isAdd s = isAddSem (SigOpInfo.sem (Sig.info s))

-- (plan 0.159 C9) the integer multiply sigop, either operand order
isMulSem : ∀ {A B} → SigOpSem A B → Data.Bool.Bool
isMulSem (blockV {n = NInt} (amul (ainput (go-fst here-int)) (ainput (go-snd here-int))) _ _) = Data.Bool.true
isMulSem (blockV {n = NInt} (amul (ainput (go-snd here-int)) (ainput (go-fst here-int))) _ _) = Data.Bool.true
{-# CATCHALL #-}
isMulSem _ = Data.Bool.false

isMul : Sig → Data.Bool.Bool
isMul s = isMulSem (SigOpInfo.sem (Sig.info s))
