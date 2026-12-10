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
-- `CoreOpt.KnownTag`; this module's `opt` is no longer called by the driver. Its shared parts,
-- `blk?`, `gd?`, `KEnv`, `sub`, are used by the lifted pass.)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Rewrite (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing; _>>=_)
import Data.Bool
open import Data.Nat using (ℕ)
open import Data.Integer using (ℤ)
import Data.Integer
open import Once.SigOp.Info using (SigOpSem; blockV; primV; module SigOpInfo)
open import Once.Arith.Machine.IR using (MArithIR; aadd; ainput)
open import Once.Arith.Machine.Shape using (go-fst; go-snd; here-int)
open import Once.Arith.Type using (NInt)
open import Once.LinCore.Core.FlatTypes using (int)
open import Data.Product using (Σ; _,_; _×_)
open import Once.LinCore.Core.Syntax fmt

------------------------------------------------------------------------
-- 1. A finite block, decided (`Gd act t = Blk t`)
------------------------------------------------------------------------

-- (public: `CoreOpt.SymbolicRun` inverts the symbolic run through them)
m2 : ∀ {X Y Z : Set} → (X → Y → Z) → Maybe X → Maybe Y → Maybe Z
m2 h (just x) (just y) = just (h x y)
m2 h (just x) nothing  = nothing
m2 h nothing  _        = nothing

m1 : ∀ {X Z : Set} → (X → Z) → Maybe X → Maybe Z
m1 h (just x) = just (h x)
m1 h nothing  = nothing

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
blk? (liter f β)      = nothing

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
  go (liter f β) k  = go f k >>= λ f′ → m1 (liter f′) (blk? f′)

  subBev : ∀ {Γ g A B X} → KEnv {Γ} (Fn many g A B) X → Maybe (Tm Γ X A B)
  subBev kid      = just bev
  subBev (kω b)   = just b
  subBev (kωᶜ b₀) = just (blift b₀ ∘l (bcopy ⊗l lid) ∘l lul⁻)

  subFst : ∀ {Γ E₁ E₂ A B X} → KEnv {Γ} (E₁ ⊗t E₂) X → Tm Γ E₁ A B → Maybe (Tm Γ X A B)
  subFst kid f          = just (bfst f)
  subFst (k⊗ k₁ k₂) f   = m1 bfst (go f k₁)

  subSnd : ∀ {Γ E₁ E₂ A B X} → KEnv {Γ} (E₁ ⊗t E₂) X → Tm Γ E₂ A B → Maybe (Tm Γ X A B)
  subSnd kid f          = just (bsnd f)
  subSnd (k⊗ k₁ k₂) f   = m1 bsnd (go f k₂)

  -- a use of the environment the substitution does not see through: only unchanged
  onlyId : ∀ {Γ Y X A B} → KEnv {Γ} Y X → Tm Γ Y A B → Maybe (Tm Γ X A B)
  onlyId kid t = just t
  {-# CATCHALL #-}
  onlyId k   t = nothing

-- a producer of a known environment: `known? q` is `(X , k , p)` with `q`'s value the closures of `k`
-- over `p`'s value
known? : ∀ {Γ E S Y} → Tm Γ E S Y → Maybe (Σ LTy (λ X → Σ (KEnv {Γ} Y X) (λ _ → Tm Γ E S X)))
known? (llamω b γ)   = just (_ , kω b , lid)
-- an owned body is run on a COPY of its environment by a lent call (D480): only where that copy is
-- free (words only); otherwise the bridge's read of the shared closure (D495/D497) stays
known? {Y = Fn _ _ _ _} (llamωᶜ {X = X} b₀ γ) = wordsKnown (wordsOnly X)
  where
    wordsKnown : Data.Bool.Bool → Maybe _
    wordsKnown Data.Bool.true  = just (_ , kωᶜ b₀ , lid)
    wordsKnown Data.Bool.false = nothing
known? (f ⊗l g)      = known⊗ (known? f) (known? g)
  where
    known⊗ : ∀ {Γ E S₁ S₂ Y₁ Y₂}
           → Maybe (Σ LTy (λ X → Σ (KEnv {Γ} Y₁ X) (λ _ → Tm Γ E S₁ X)))
           → Maybe (Σ LTy (λ X → Σ (KEnv {Γ} Y₂ X) (λ _ → Tm Γ E S₂ X)))
           → Maybe (Σ LTy (λ X → Σ (KEnv {Γ} (Y₁ ⊗t Y₂) X) (λ _ → Tm Γ E (S₁ ⊗t S₂) X)))
    known⊗ (just (_ , k₁ , p₁)) (just (_ , k₂ , p₂)) = just (_ , k⊗ k₁ k₂ , p₁ ⊗l p₂)
    known⊗ (just _) nothing = nothing
    known⊗ nothing  _       = nothing
known? (f ∘l g)      = knownAfter (known? f) g
  where
    knownAfter : ∀ {Γ E S T Y}
               → Maybe (Σ LTy (λ X → Σ (KEnv {Γ} Y X) (λ _ → Tm Γ E T X))) → Tm Γ E S T
               → Maybe (Σ LTy (λ X → Σ (KEnv {Γ} Y X) (λ _ → Tm Γ E S X)))
    knownAfter (just (_ , k , p)) g = just (_ , k , p ∘l g)
    knownAfter nothing            g = nothing
{-# CATCHALL #-}
known? _ = nothing

------------------------------------------------------------------------
-- 4. Reading an algebra by its meaning: a symbolic run
------------------------------------------------------------------------

-- a symbolic value: the structure a term builds from named inputs (`sv-var`)
data SV : Set where
  sv-unit : SV
  sv-pair : SV → SV → SV
  sv-inl sv-inr : SV → SV
  sv-var  : ℕ → SV
  sv-int  : ℤ → SV
  sv-op   : Sig → SV → SV

-- a lent environment's symbolic value from its type: its structure, opaque below it
envOf : LTy → SV
envOf One      = sv-unit
envOf (A ⊗t B) = sv-pair (envOf A) (envOf B)
{-# CATCHALL #-}
envOf _        = sv-var 1000

-- D658, D676: a SigOp the symbolic run follows is the COMPILER'S OWN value function (an arith block, a
-- primitive: `SigOp.Info.Internal`): no event, no halt, whatever the world. A result it drops drops nothing
-- the machine would observe. (A `Pure`-shaped FFI contract is the world's: unlinked, it halts.)
internalSem : ∀ {A B} → SigOpSem A B → Data.Bool.Bool
internalSem (blockV _ _ _) = Data.Bool.true
internalSem (primV _)      = Data.Bool.true
{-# CATCHALL #-}
internalSem _              = Data.Bool.false

pureSig : Sig → Data.Bool.Bool
pureSig s = internalSem (SigOpInfo.sem (Sig.info s))

-- the symbolic run of a finite term (`nothing`: a generator it does not follow, or a tag it cannot see)
sev : ∀ {Γ E A B} → Tm Γ E A B → SV → SV → Maybe SV
sev lid e x            = just x
sev (f ∘l g) e x       = sev g e x >>= sev f e
sev (f ⊗l g) e (sv-pair a b) = m2 sv-pair (sev f e a) (sev g e b)
sev ρl e (sv-pair a _) = just a
sev ρl⁻ e x            = just (sv-pair x sv-unit)
sev lul e (sv-pair _ b) = just b
sev lul⁻ e x           = just (sv-pair sv-unit x)
sev lassoc e (sv-pair (sv-pair a b) c)  = just (sv-pair a (sv-pair b c))
sev lassoc⁻ e (sv-pair a (sv-pair b c)) = just (sv-pair (sv-pair a b) c)
sev lswap e (sv-pair a b) = just (sv-pair b a)
sev dup e x            = just (sv-pair x x)
sev drop e x           = just sv-unit
sev linl e x           = just (sv-inl x)
sev linr e x           = just (sv-inr x)
sev (lcase f g) e (sv-inl a) = sev f e a
sev (lcase f g) e (sv-inr b) = sev g e b
sev ldist e (sv-pair x (sv-inl a)) = just (sv-inl (sv-pair x a))
sev ldist e (sv-pair x (sv-inr b)) = just (sv-inr (sv-pair x b))
sev (lend b) e (sv-pair x a) = m1 (sv-pair x) (sev b (sv-pair e x) a)
sev (blift f) e x      = sev f sv-unit x
sev (bfst f) (sv-pair e₁ _) x = sev f e₁ x
sev (bsnd f) (sv-pair _ e₂) x = sev f e₂ x
sev (bcaseE f g) (sv-inl e₁) x = sev f e₁ x
sev (bcaseE f g) (sv-inr e₂) x = sev g e₂ x
sev bcopy e x          = just e
sev (lconst {b = int} v) e x = just (sv-int v)
sev (lop s) e x        = Data.Bool.if pureSig s then just (sv-op s x) else nothing
{-# CATCHALL #-}
sev _ e x              = nothing

------------------------------------------------------------------------
-- 5. T1 c, the first schema's recogniser: an associative reduction. The
-- schema itself is the fold BLOCK's code (`VCode.Compile.Lower.sumFoldFun`), not a core
-- rewrite: the core's loop `liter` is graded `eff` (a `Blk` has no loop), so a
-- total fold inside `act` code cannot become one (D625).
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

-- (public: `CoreOpt.SymbolicRun` inverts the recogniser through them)
isIntList : LF → Data.Bool.Bool
isIntList (Kone ⊕f (Kb int ⊗f Idf)) = Data.Bool.true
{-# CATCHALL #-}
isIntList _ = Data.Bool.false

isInt : LTy → Data.Bool.Bool
isInt (Bt int) = Data.Bool.true
{-# CATCHALL #-}
isInt _ = Data.Bool.false

-- the nil layer's result: a constant
constOf : Maybe SV → Maybe ℤ
constOf (just (sv-int z)) = just z
{-# CATCHALL #-}
constOf _ = nothing

-- the cons layer's result: an add of the head (`v0`) and the folded tail (`v1`); `true` when the
-- head is the add's first operand
addIf : Sig → Data.Bool.Bool → Data.Bool.Bool → Maybe (Sig × Data.Bool.Bool)
addIf s b Data.Bool.true  = just (s , b)
addIf s b Data.Bool.false = nothing

addOf : Maybe SV → Maybe (Sig × Data.Bool.Bool)
addOf (just (sv-op s (sv-pair (sv-var 0) (sv-var 1)))) = addIf s Data.Bool.true (isAdd s)
addOf (just (sv-op s (sv-pair (sv-var 1) (sv-var 0)))) = addIf s Data.Bool.false (isAdd s)
{-# CATCHALL #-}
addOf _ = nothing

whenB : ∀ {X : Set} → Data.Bool.Bool → Maybe X → Maybe X
whenB Data.Bool.true  m = m
whenB Data.Bool.false m = nothing

-- ★ an `Int` list's fold into `Int` whose algebra is a constant `c` on nil and `+` on cons: `c`,
-- the add, its operand order. Its law (T2): `foldr (+) c xs = foldl (+) 0 xs + c`, by `+`
-- associative and commutative with unit 0, so the block is a forward loop (`VCode.Compile.Lower.sumFoldFun`)
sumFold? : ∀ {Γ E A} (F : LF) → Tm Γ E (LF∙ F A) A → Maybe (ℤ × Sig × Data.Bool.Bool)
sumFold? {E = E} {A = A} F alg =
  whenB (isIntList F Data.Bool.∧ isInt A)
        (m2 _,_ (constOf (sev alg (envOf E) (sv-inl sv-unit)))
                (addOf (sev alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))))))

------------------------------------------------------------------------
-- 3. The pass
------------------------------------------------------------------------

-- a many-use closure over a known environment: its body's lent calls substituted (the closure's
-- grade evidence decided again; where any step fails, the closure as it was)
private
  relamω : ∀ {Γ E S g Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y)
         → Maybe (Σ LTy (λ X → Σ (KEnv {Γ} Y X) (λ _ → Tm Γ E S X))) → Tm Γ E S (Fn many g A B)
  relamω {g = g} t γ q (just (X , k , p)) = pick (sub k t)
    where
      pickG : (t′ : Tm _ X _ _) → Maybe (Gd g t′) → Tm _ _ _ (Fn many g _ _)
      pickG t′ (just γ′) = llamω t′ γ′ ∘l p
      pickG t′ nothing   = llamω t γ ∘l q
      pick : Maybe (Tm _ X _ _) → Tm _ _ _ (Fn many g _ _)
      pick (just t′) = pickG t′ (gd? g t′)
      pick nothing   = llamω t γ ∘l q
  relamω t γ q nothing = llamω t γ ∘l q

  -- a closure rebuilt over its optimised body (its evidence decided again, else the old one)
  lamω′ : ∀ {Γ E g X A B} (old : Tm Γ X A B) → Gd g old → Tm Γ X A B → Tm Γ E X (Fn many g A B)
  lamω′ {g = g} old γ new = pickN (gd? g new)
    where
      pickN : Maybe (Gd g new) → Tm _ _ _ _
      pickN (just γ′) = llamω new γ′
      pickN nothing   = llamω old γ

  lamωᶜ′ : ∀ {Γ E g X A B} (old : LTm Γ (X ⊗t A) B) → Gd g old → LTm Γ (X ⊗t A) B → Tm Γ E X (Fn many g A B)
  lamωᶜ′ {g = g} old γ new = pickN (gd? g new)
    where
      pickN : Maybe (Gd g new) → Tm _ _ _ _
      pickN (just γ′) = llamωᶜ new γ′
      pickN nothing   = llamωᶜ old γ

  lam′ : ∀ {Γ E g X A B} (old : LTm Γ (X ⊗t A) B) → Gd g old → LTm Γ (X ⊗t A) B → Tm Γ E X (Fn once g A B)
  lam′ {g = g} old γ new = pickN (gd? g new)
    where
      pickN : Maybe (Gd g new) → Tm _ _ _ _
      pickN (just γ′) = llam new γ′
      pickN nothing   = llam old γ

  iter′ : ∀ {Γ E A B} (old : Tm Γ E A (B ⊕t A)) → Blk old → Tm Γ E A (B ⊕t A) → Tm Γ E A B
  iter′ old β new = pickN (blk? new)
    where
      pickN : Maybe (Blk new) → Tm _ _ _ _
      pickN (just β′) = liter new β′
      pickN nothing   = liter old β

-- bottom-up: every subterm first, then the closure rule where a closure meets its environment
opt : ∀ {Γ E A B} → Tm Γ E A B → Tm Γ E A B
optComp : ∀ {Γ E A B C} → Tm Γ E B C → Tm Γ E A B → Tm Γ E A C
optComp (llamω t γ) q = relamω t γ q (known? q)
{-# CATCHALL #-}
optComp f q = f ∘l q

opt (f ∘l g)       = optComp (opt f) (opt g)
opt (f ⊗l g)       = opt f ⊗l opt g
opt (lcase f g)    = lcase (opt f) (opt g)
opt (lcata F {at = a} w alg) = lcata F {at = a} w (opt alg)
opt (lend b)       = lend (opt b)
opt (blift f)      = blift (opt f)
opt (bfst f)       = bfst (opt f)
opt (bsnd f)       = bsnd (opt f)
opt (bcaseE f g)   = bcaseE (opt f) (opt g)
opt (bout f)       = bout (opt f)
opt (llam b γ)     = lam′ b γ (opt b)
opt (llamω b γ)    = lamω′ b γ (opt b)
opt (llamωᶜ b₀ γ)  = lamωᶜ′ b₀ γ (opt b₀)
opt (liter f β)    = iter′ f β (opt f)
{-# CATCHALL #-}
opt t              = t

optBody : ∀ {Γ σ} → Body Γ σ → Body Γ σ
optBody {σ = sg _ g _ _ _} (b1 b γ) = pickB (gd? g (opt b))
  where
    pickB : Maybe (Gd g (opt b)) → Body _ _
    pickB (just γ′) = b1 (opt b) γ′
    pickB nothing   = b1 b γ
optBody {σ = sg _ g _ _ _} (bω b γ) = pickB (gd? g (opt b))
  where
    pickB : Maybe (Gd g (opt b)) → Body _ _
    pickB (just γ′) = bω (opt b) γ′
    pickB nothing   = bω b γ

optDefs : ∀ {Γ} → Defs Γ → Defs Γ
optDefs ε        = ε
optDefs (ds ▸ b) = optDefs ds ▸ optBody b

