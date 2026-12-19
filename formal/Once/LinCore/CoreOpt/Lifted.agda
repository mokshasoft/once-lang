-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Lifted (was `CoreOptL`, T4b) — plan 0.159, D745: `CoreOpt.Rewrite`'s pass (D625) with its
-- helpers LIFTED to the top level, each taking the `Maybe` it decides on as
-- an argument (no `where`, nothing private), so a proof can follow every
-- choice (`CoreOpt.Sound`, `CoreOpt.OpsKept`). Clause for clause `CoreOpt.Rewrite.known?`,
-- `optComp`, `opt`, `optBody`, `optDefs`; the parts that were already public
-- (`blk?`, `gd?`, `KEnv`, `sub`) are `CoreOpt.Rewrite`'s own.
--
-- The same pass, spelled so that it can be reasoned about: `CoreOpt.Rewrite`'s
-- `relamω`, `lamω′`, `lamωᶜ′`, `lam′`, `iter′`, `optBody.pickB` and
-- `known?`'s `wordsKnown`/`known⊗`/`knownAfter` are private or `where`-local,
-- so a goal stuck on them cannot be generalised without `with`.
--
-- ★ G4 (plan 0.159 T4d): this pass is no longer only `CoreOpt.Rewrite`'s. A composite whose
-- head is not a many-use closure takes the known-tag rules (`CoreOpt.KnownTag.ktC`: a case
-- after a producer of a known tag takes its arm), and a known closure's substituted body is
-- rewritten by them throughout (`kt`) before its grade is decided again. (`CoreOpt.Rewrite`'s
-- own `opt` was deleted; the driver's `--dump-core` prints this pass.)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.Lifted (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing)
import Data.Bool
open import Data.Product using (Σ; _,_)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (blk?; gd?; wordsOnly; KEnv; kωᶜ; kω; k⊗; sub; WalkV; wv-L; wv-N; wv-no; walkV; reroundL; reroundN; keepL; keepN)
open import Once.LinCore.CoreOpt.KnownTag fmt using (CompV; cv-lamω; compV; ktC; kt)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Ev; lv-id; betaE; at-tail; at-fuse; fd?; here)
open import Once.LinCore.CoreOpt.AccLoop fmt using (accAt)
open import Once.LinCore.CoreOpt.ExpMap fmt using (mp?; expMap)

------------------------------------------------------------------------
-- A producer of a known environment (`CoreOpt.Rewrite.known?`)
------------------------------------------------------------------------

-- `(X , k , p)`: the producer's value is the closures of `k` over `p`'s value
Known : ∀ (Γ : Cx) (E S Y : LTy) → Set
Known Γ E S Y = Σ LTy (λ X → Σ (KEnv {Γ} Y X) (λ _ → Tm Γ E S X))

wordsKnown : ∀ {Γ E g X A B} (b₀ : LTm Γ (X ⊗t A) B) → Data.Bool.Bool → Maybe (Known Γ E X (Fn many g A B))
wordsKnown b₀ Data.Bool.true  = just (_ , kωᶜ b₀ , lid)
wordsKnown b₀ Data.Bool.false = nothing

known⊗ : ∀ {Γ E S₁ S₂ Y₁ Y₂} → Maybe (Known Γ E S₁ Y₁) → Maybe (Known Γ E S₂ Y₂)
       → Maybe (Known Γ E (S₁ ⊗t S₂) (Y₁ ⊗t Y₂))
known⊗ (just (_ , k₁ , p₁)) (just (_ , k₂ , p₂)) = just (_ , k⊗ k₁ k₂ , p₁ ⊗l p₂)
known⊗ (just _) nothing = nothing
known⊗ nothing  _       = nothing

knownAfter : ∀ {Γ E S T Y} → Maybe (Known Γ E T Y) → Tm Γ E S T → Maybe (Known Γ E S Y)
knownAfter (just (_ , k , p)) g = just (_ , k , p ∘l g)
knownAfter nothing            g = nothing

known? : ∀ {Γ E S Y} → Tm Γ E S Y → Maybe (Known Γ E S Y)
known? (llamω b γ)   = just (_ , kω b , lid)
known? {Y = Fn _ _ _ _} (llamωᶜ {X = X} b₀ γ) = wordsKnown b₀ (wordsOnly X)
known? (f ⊗l g)      = known⊗ (known? f) (known? g)
known? (f ∘l g)      = knownAfter (known? f) g
{-# CATCHALL #-}
known? _ = nothing

------------------------------------------------------------------------
-- The pass (`CoreOpt.Rewrite` §3)
------------------------------------------------------------------------

-- the substituted body's evidence decided: the new closure, else the old one
relamG : ∀ {Γ E S g X Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S X)
       (t′ : Tm Γ X A B) → Maybe (Gd g t′) → Tm Γ E S (Fn many g A B)
relamG t γ q p t′ (just γ′) = llamω t′ γ′ ∘l p
relamG t γ q p t′ nothing   = llamω t γ ∘l q

-- the substitution's outcome
relamS : ∀ {Γ E S g X Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S X)
       → Maybe (Tm Γ X A B) → Tm Γ E S (Fn many g A B)
-- (G4: the substituted body's known tags taken, `CoreOpt.KnownTag.kt`: a lent call replaced by its
-- body is where a case first meets the producer of its tag)
relamS {g = g} t γ q p (just t′) = relamG t γ q p (kt t′) (gd? g (kt t′))
relamS t γ q p nothing = llamω t γ ∘l q

-- a many-use closure over a known environment (`CoreOpt.Rewrite.relamω`); ★ (the `ana` lever) else, a
-- converting closure over a closure built just now, the two fused (`CoreOpt.ExpMap`)
relamω : ∀ {Γ E S g Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y)
       → Maybe (Known Γ E S Y) → Tm Γ E S (Fn many g A B)
relamω t γ q (just (X , k , p)) = relamS t γ q p (sub k t)
relamω t γ q nothing = expMap t γ q (mp? (ownOf t)) (fd? at-fuse q here)

-- a closure rebuilt over its optimised body (`CoreOpt.Rewrite.lamω′`, …)
lamωP : ∀ {Γ E g X A B} (old : Tm Γ X A B) → Gd g old → (new : Tm Γ X A B) → Maybe (Gd g new)
      → Tm Γ E X (Fn many g A B)
lamωP old γ new (just γ′) = llamω new γ′
lamωP old γ new nothing   = llamω old γ

lamω′ : ∀ {Γ E g X A B} (old : Tm Γ X A B) → Gd g old → Tm Γ X A B → Tm Γ E X (Fn many g A B)
lamω′ {g = g} old γ new = lamωP old γ new (gd? g new)

lamωᶜP : ∀ {Γ E g X A B} (old : LTm Γ (X ⊗t A) B) → Gd g old → (new : LTm Γ (X ⊗t A) B) → Maybe (Gd g new)
       → Tm Γ E X (Fn many g A B)
lamωᶜP old γ new (just γ′) = llamωᶜ new γ′
lamωᶜP old γ new nothing   = llamωᶜ old γ

lamωᶜ′ : ∀ {Γ E g X A B} (old : LTm Γ (X ⊗t A) B) → Gd g old → LTm Γ (X ⊗t A) B → Tm Γ E X (Fn many g A B)
lamωᶜ′ {g = g} old γ new = lamωᶜP old γ new (gd? g new)

lamP : ∀ {Γ E g X A B} (old : LTm Γ (X ⊗t A) B) → Gd g old → (new : LTm Γ (X ⊗t A) B) → Maybe (Gd g new)
     → Tm Γ E X (Fn once g A B)
lamP old γ new (just γ′) = llam new γ′
lamP old γ new nothing   = llam old γ

lam′ : ∀ {Γ E g X A B} (old : LTm Γ (X ⊗t A) B) → Gd g old → LTm Γ (X ⊗t A) B → Tm Γ E X (Fn once g A B)
lam′ {g = g} old γ new = lamP old γ new (gd? g new)

iterP : ∀ {Γ E A B} (old : Tm Γ E A (B ⊕t A)) → Blk old → (new : Tm Γ E A (B ⊕t A)) → Maybe (Blk new) → Tm Γ E A B
iterP old β new (just β′) = liter new β′
iterP old β new nothing   = liter old β

iter′ : ∀ {Γ E A B} (old : Tm Γ E A (B ⊕t A)) → Blk old → Tm Γ E A (B ⊕t A) → Tm Γ E A B
iter′ old β new = iterP old β new (blk? new)

-- bottom-up: every subterm first, then the closure rule where a closure meets its environment
opt : ∀ {Γ E A B} → Tm Γ E A B → Tm Γ E A B
optComp : ∀ {Γ E A B C} → Tm Γ E B C → Tm Γ E A B → Tm Γ E A C
-- the head, by its view (`CoreOpt.KnownTag.compV`): the closure rule, else (G4) the known-tag
-- rules (`ktC`: a case after a producer of a known tag takes its arm)
optV : ∀ {Γ E A B C} (f : Tm Γ E B C) → Tm Γ E A B → CompV f → Tm Γ E A C
optV _ q (cv-lamω t γ) = relamω t γ q (known? q)
{-# CATCHALL #-}
optV f q v             = ktC f q v

optComp f q = optV f q (compV f)

-- a loop: a list walk over its rewritten parts, the walk kept (`Rewrite.reroundL`: the round's skeleton is
-- fixed structure; the rewrites belong inside its parts); any other loop over its rewritten round
optIt : ∀ {Γ E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) → WalkV β → Tm Γ E A B
optIt _ _ (wv-L {nc = nc} {st = st} βn βs) = keepL βn βs (reroundL (opt nc) (opt st))
optIt _ _ (wv-N {nc = nc} {st = st} βn βs) = keepN βn βs (reroundN (opt nc) (opt st))
optIt f β wv-no                            = iter′ f β (opt f)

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
opt (liter f β)    = optIt f β (walkV β)
{-# CATCHALL #-}
opt t              = t

-- ★ (G5, D799) A DEFINITION'S TAIL. What follows a definition body's last step is its return, so there
-- the β rule takes a closure whose body branches too (`KnownClosure.kcAt true`): the copies of a return
-- into a case's arms cost nothing. The tail is the body's left spine of composites, and both arms of a case
-- on it.
data RootV {Γ : Cx} {E : LTy} : ∀ {A B} → Tm Γ E A B → Set where
  rv-∘    : ∀ {A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) → RootV (f ∘l g)
  rv-case : ∀ {A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) → RootV (lcase f g)
  rv-other : ∀ {A B} {t : Tm Γ E A B} → RootV t

rootV : ∀ {Γ E A B} (t : Tm Γ E A B) → RootV t
rootV (f ∘l g)    = rv-∘ f g
rootV (lcase f g) = rv-case f g
{-# CATCHALL #-}
rootV t           = rv-other

root : ∀ {Γ E A B} → Tm Γ E A B → Tm Γ E A B
rootBy : ∀ {Γ E A B} (t : Tm Γ E A B) → RootV t → Tm Γ E A B
rootC : ∀ {Γ E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) → Maybe (Ev lv-id f g) → Tm Γ E A C
rootC f g (just e) = betaE e
rootC f g nothing  = root f ∘l g

rootBy _ (rv-∘ f g)    = rootC f g (accAt at-tail lv-id f g)
rootBy _ (rv-case f g) = lcase (root f) (root g)
rootBy t rv-other      = t

root t = rootBy t (rootV t)

-- a body's optimised term: the pass, then its tail
optR : ∀ {Γ E A B} → Tm Γ E A B → Tm Γ E A B
optR b = root (opt b)

-- a body over its optimised term (its evidence decided again, else the old body)
body1P : ∀ {Γ g X A B} (b : LTm Γ (X ⊗t A) B) → Gd g b → (n : LTm Γ (X ⊗t A) B) → Maybe (Gd g n)
       → Body Γ (sg once g X A B)
body1P b γ n (just γ′) = b1 n γ′
body1P b γ n nothing   = b1 b γ

bodyωP : ∀ {Γ g X A B} (b : Tm Γ X A B) → Gd g b → (n : Tm Γ X A B) → Maybe (Gd g n)
       → Body Γ (sg many g X A B)
bodyωP b γ n (just γ′) = bω n γ′
bodyωP b γ n nothing   = bω b γ

optBody : ∀ {Γ σ} → Body Γ σ → Body Γ σ
optBody {σ = sg _ g _ _ _} (b1 b γ) = body1P b γ (optR b) (gd? g (optR b))
optBody {σ = sg _ g _ _ _} (bω b γ) = bodyωP b γ (optR b) (gd? g (optR b))

optDefs : ∀ {Γ} → Defs Γ → Defs Γ
optDefs ε        = ε
optDefs (ds ▸ b) = optDefs ds ▸ optBody b
