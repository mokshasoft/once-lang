-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.OpsKept (was `CoreOptOps`, T4b) — plan 0.159, D745 item 1: THE OPTIMISED PROGRAM
-- CALLS NO OP THE ORIGINAL DOES NOT. Its universe's ops (`Image.Universe.ps` of its
-- collection) are among the original's, so every fact about the original's
-- ops (`FlatTop.ExprApexL.decl`: each declared) holds of the optimised one.
--
-- Why: the pass only moves terms. A known closure's body substituted for a
-- lent call (`sub`) came from the producer (`known?`), whose ops the original
-- composite already counts; the producer's residue (`p`) is part of it too.
--
-- Stated in the "⊆ Z" form (monotone, no list algebra): each lemma takes the
-- original's ops inside some `Z` to the optimised one's inside `Z`.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.CoreOpt.OpsKept (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.List.Base using (List; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Bool
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (m1; blk?; gd?; wordsOnly; KEnv; kid; kω; kωᶜ; k⊗; kno; sub; go; subBev; subFst; subSnd; onlyId)
open import Once.LinCore.CoreOpt.Lifted fmt
open import Once.LinCore.CoreOpt.KnownTag fmt using (Arm; al; ar; Sd; sk; ss; Pd; pd; afterA; afterSd; afterP; liftA; liftS; combA; combS; distA; fromP; DistV; dv; nv; distV; sd?; pd?; sdComp; pick; foldTm; caseK; CaseV; cv; ncv; caseV; liftCaseK; liftK; CompV; cv-lamω; cv-case; cv-lift; cv-other; compV; ktT; ktE; ktC; ktIter; kt)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Kc; kc-c; kc-l; bodyTm; En; en-id; en-tm; enTm; enAfter; enB; Pos; Pl; pl-id; pl-∘; pl-⊗l; pl-⊗r; pl-a₁; pl-a₂; pl-a₃; pl-a⁻₁; pl-a⁻₂; pl-a⁻₃; pl-sl; pl-sr; pl-ρ; pl-ρ⁻; pl-λ; pl-λ⁻; pl-b; plTm; Fd; fd-k; fd-f; fd-g; fd-l; fd-r; fd-b; fdX; fdRest; fdBody; Lv; lv-id; lv-one; atLv; Ev; ev-0; ev-∘; ev-b; betaE; evAt; at-call; at-tail; at-fuse; here; fd?; kcOne; fdOne)
open import Once.LinCore.CoreOpt.KnownSelect fmt using (SelV; sv; nsv; selV; selS; selR; pickT; selC; injOf)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (flatL)
open import Once.LinCore.Core.BoolSwap fmt using (isBool)
open import Relation.Binary.PropositionalEquality using (refl)
open import Data.Bool.Base using (true; false)
open import Once.LinCore.CoreOpt.ExpMap fmt using (Mp; mp-ev; mp-lift; mp-pre; MpV; mpv; mp?; mpSub; expG; expMap)
import Data.Bool
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM; okTriv; m1-ok; m2-ok; bind-ok)
open import Once.LinCore.Image.Universe fmt bw using (ps; tmGot; defsGot; module Program; module Univ)

------------------------------------------------------------------------
-- Lists inside `Z`
------------------------------------------------------------------------

l⊆ : ∀ {xs ys Z : List Sig} → (xs ++ ys) ⊆ Z → xs ⊆ Z
l⊆ h m = h (∈-++⁺ˡ m)

r⊆ : ∀ {xs ys Z : List Sig} → (xs ++ ys) ⊆ Z → ys ⊆ Z
r⊆ {xs} h m = h (∈-++⁺ʳ xs m)

private
  ⊆-cases : ∀ {xs ys Z : List Sig} {s} → xs ⊆ Z → ys ⊆ Z → (s ∈ xs Data.Sum.⊎ s ∈ ys) → s ∈ Z
  ⊆-cases a b (inj₁ m) = a m
  ⊆-cases a b (inj₂ m) = b m

⊆++ : ∀ {xs ys Z : List Sig} → xs ⊆ Z → ys ⊆ Z → (xs ++ ys) ⊆ Z
⊆++ {xs} a b m = ⊆-cases a b (∈-++⁻ xs m)

⊆[] : ∀ {Z : List Sig} → [] ⊆ Z
⊆[] ()

------------------------------------------------------------------------
-- A term's ops; they do not depend on the table (only keys do)
------------------------------------------------------------------------

P : ∀ {Γ E A B} → Defs Γ → Tm Γ E A B → List Sig
P ds t = ps (tmGot ds t)

ps-ds : ∀ {Γ E A B} (ds ds′ : Defs Γ) (t : Tm Γ E A B) {Z} → P ds t ⊆ Z → P ds′ t ⊆ Z
ps-ds ds ds′ (f ∘l g) h     = ⊆++ (ps-ds ds ds′ f (l⊆ h)) (ps-ds ds ds′ g (r⊆ h))
ps-ds ds ds′ (f ⊗l g) h     = ⊆++ (ps-ds ds ds′ f (l⊆ h)) (ps-ds ds ds′ g (r⊆ h))
ps-ds ds ds′ (lcase f g) h  = ⊆++ (ps-ds ds ds′ f (l⊆ h)) (ps-ds ds ds′ g (r⊆ h))
ps-ds ds ds′ (bcaseE f g) h = ⊆++ (ps-ds ds ds′ f (l⊆ h)) (ps-ds ds ds′ g (r⊆ h))
ps-ds ds ds′ (lcata F owns alg) h        = ps-ds ds ds′ alg h
ps-ds ds ds′ (lcata F (borrows p) alg) h = ps-ds ds ds′ alg h
ps-ds ds ds′ (liter f φ) h  = ps-ds ds ds′ f h
ps-ds ds ds′ (lend b) h     = ps-ds ds ds′ b h
ps-ds ds ds′ (blift f) h    = ps-ds ds ds′ f h
ps-ds ds ds′ (bfst f) h     = ps-ds ds ds′ f h
ps-ds ds ds′ (bsnd f) h     = ps-ds ds ds′ f h
ps-ds ds ds′ (bout f) h     = ps-ds ds ds′ f h
ps-ds ds ds′ (llam b γ) h   = ps-ds ds ds′ b h
ps-ds ds ds′ (llamω b γ) h  = ⊆++ (ps-ds ds ds′ b (l⊆ h)) ⊆[]
ps-ds ds ds′ (llamωᶜ b γ) h = ⊆++ (ps-ds ds ds′ b (l⊆ h)) ⊆[]
ps-ds ds ds′ lid h          = h
ps-ds ds ds′ ρl h           = h
ps-ds ds ds′ ρl⁻ h          = h
ps-ds ds ds′ lul h          = h
ps-ds ds ds′ lul⁻ h         = h
ps-ds ds ds′ lassoc h       = h
ps-ds ds ds′ lassoc⁻ h      = h
ps-ds ds ds′ lswap h        = h
ps-ds ds ds′ dup h          = h
ps-ds ds ds′ drop h         = h
ps-ds ds ds′ linl h         = h
ps-ds ds ds′ linr h         = h
ps-ds ds ds′ lzero h        = h
ps-ds ds ds′ ldist h        = h
ps-ds ds ds′ lIn h          = h
ps-ds ds ds′ lOutμ h        = h
ps-ds ds ds′ (lclo F p) h   = h
ps-ds ds ds′ (lapp p) h     = h
ps-ds ds ds′ bcopy h        = h
ps-ds ds ds′ (bapp p) h     = h
ps-ds ds ds′ lev h          = h
ps-ds ds ds′ bev h          = h
ps-ds ds ds′ levω h         = h
ps-ds ds ds′ lunf h         = h
ps-ds ds ds′ lout h         = h
ps-ds ds ds′ (lconst v) h   = h
ps-ds ds ds′ (lop s) h      = h

------------------------------------------------------------------------
-- The substitution: the result's ops among the term's and the known bodies'
------------------------------------------------------------------------

-- the known bodies' ops
KP : ∀ {Γ Y X} → Defs Γ → KEnv {Γ} Y X → List Sig
KP ds kid         = []
KP ds (kω b)      = P ds b
KP ds (kωᶜ b₀)    = P ds b₀
KP ds (k⊗ k₁ k₂)  = KP ds k₁ ++ KP ds k₂
KP ds kno         = []

module _ {Γ} (ds : Defs Γ) {Z : List Sig} where
  onlyId-ok : ∀ {Y X A B} (k : KEnv {Γ} Y X) (t : Tm Γ Y A B) → P ds t ⊆ Z → OkM (λ t′ → P ds t′ ⊆ Z) (onlyId k t)
  onlyId-ok kid        t h = h
  onlyId-ok (kω b)     t h = tt
  onlyId-ok (kωᶜ b₀)   t h = tt
  onlyId-ok (k⊗ k₁ k₂) t h = tt
  onlyId-ok kno        t h = tt

  subBev-ok : ∀ {g A B X} (k : KEnv {Γ} (Fn many g A B) X) → KP ds k ⊆ Z → OkM (λ t′ → P ds t′ ⊆ Z) (subBev k)
  subBev-ok kid      hk = ⊆[]
  subBev-ok (kω b)   hk = hk
  subBev-ok (kωᶜ b₀) hk = ⊆++ hk ⊆[]
  subBev-ok kno      hk = tt

  mutual
    go-ok : ∀ {Y X A B} (t : Tm Γ Y A B) (k : KEnv {Γ} Y X) → P ds t ⊆ Z → KP ds k ⊆ Z
          → OkM (λ t′ → P ds t′ ⊆ Z) (go t k)
    go-ok bev k h hk          = subBev-ok k hk
    go-ok (bfst f) k h hk     = subFst-ok k f h hk
    go-ok (bsnd f) k h hk     = subSnd-ok k f h hk
    go-ok lid k h hk          = h
    go-ok (f ∘l g) k h hk     = m2-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k) (go g k) (go-ok f k (l⊆ h) hk) (go-ok g k (r⊆ h) hk) (λ a b qa qb → ⊆++ qa qb)
    go-ok (f ⊗l g) k h hk     = m2-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k) (go g k) (go-ok f k (l⊆ h) hk) (go-ok g k (r⊆ h) hk) (λ a b qa qb → ⊆++ qa qb)
    go-ok ρl k h hk           = h
    go-ok ρl⁻ k h hk          = h
    go-ok lul k h hk          = h
    go-ok lul⁻ k h hk         = h
    go-ok lassoc k h hk       = h
    go-ok lassoc⁻ k h hk      = h
    go-ok lswap k h hk        = h
    go-ok dup k h hk          = h
    go-ok drop k h hk         = h
    go-ok linl k h hk         = h
    go-ok linr k h hk         = h
    go-ok (lcase f g) k h hk  = m2-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k) (go g k) (go-ok f k (l⊆ h) hk) (go-ok g k (r⊆ h) hk) (λ a b qa qb → ⊆++ qa qb)
    go-ok lzero k h hk        = h
    go-ok ldist k h hk        = h
    go-ok lIn k h hk          = h
    go-ok lOutμ k h hk        = h
    go-ok (lcata F owns alg) k h hk        = m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (go alg k) (go-ok alg k h hk) (λ a q → q)
    go-ok (lcata F {at = a} (borrows p) alg) k h hk = onlyId-ok k (lcata F {at = a} (borrows p) alg) h
    go-ok (lclo F p) k h hk   = h
    go-ok (lapp p) k h hk     = h
    go-ok (lend b) k h hk     = m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (go b (k⊗ k kid)) (go-ok b (k⊗ k kid) h (⊆++ hk ⊆[])) (λ a q → q)
    go-ok (blift f) k h hk    = h
    go-ok (bcaseE f g) k h hk = onlyId-ok k (bcaseE f g) h
    go-ok (bout f) k h hk     = onlyId-ok k (bout f) h
    go-ok bcopy k h hk        = onlyId-ok k bcopy h
    go-ok (bapp p) k h hk     = onlyId-ok k (bapp p) h
    go-ok (llam b γ) k h hk   = h
    go-ok (llamω b γ) k h hk  = h
    go-ok lev k h hk          = h
    go-ok (llamωᶜ b₀ γ) k h hk = h
    go-ok levω k h hk         = h
    go-ok lunf k h hk         = h
    go-ok lout k h hk         = h
    go-ok (lconst v) k h hk   = h
    go-ok (lop s) k h hk      = h
    go-ok (liter f β) k h hk  =
      bind-ok {Q₁ = λ t′ → P ds t′ ⊆ Z} {Q = λ t′ → P ds t′ ⊆ Z} (go f k) (λ f′ → m1 (liter f′) (blk? f′)) (go-ok f k h hk) (λ f′ q → m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (blk? f′) (okTriv (blk? f′)) (λ β′ _ → q))

    subFst-ok : ∀ {E₁ E₂ A B X} (k : KEnv {Γ} (E₁ ⊗t E₂) X) (f : Tm Γ E₁ A B) → P ds f ⊆ Z → KP ds k ⊆ Z
              → OkM (λ t′ → P ds t′ ⊆ Z) (subFst k f)
    subFst-ok kid f h hk        = h
    subFst-ok (k⊗ k₁ k₂) f h hk = m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k₁) (go-ok f k₁ h (l⊆ hk)) (λ a q → q)
    subFst-ok kno f h hk        = tt

    subSnd-ok : ∀ {E₁ E₂ A B X} (k : KEnv {Γ} (E₁ ⊗t E₂) X) (f : Tm Γ E₂ A B) → P ds f ⊆ Z → KP ds k ⊆ Z
              → OkM (λ t′ → P ds t′ ⊆ Z) (subSnd k f)
    subSnd-ok kid f h hk        = h
    subSnd-ok (k⊗ k₁ k₂) f h hk = m1-ok {Q = λ t′ → P ds t′ ⊆ Z} (go f k₂) (go-ok f k₂ h (r⊆ {xs = KP ds k₁} hk)) (λ a q → q)
    subSnd-ok kno f h hk        = tt

------------------------------------------------------------------------
-- A known producer: its bodies' and its residue's ops are its own
------------------------------------------------------------------------

KnownOps : ∀ {Γ E S Y} → Defs Γ → Tm Γ E S Y → Maybe (Known Γ E S Y) → Set
KnownOps ds q (just (X , k , p)) = (KP ds k ⊆ P ds q) × (P ds p ⊆ P ds q)
KnownOps ds q nothing            = ⊤

module _ {Γ} (ds : Defs Γ) where
  private
    wordsKnown-ok : ∀ {E g X A B} (b₀ : LTm Γ (X ⊗t A) B) (γ : Gd g b₀) (w : Data.Bool.Bool)
                  → KnownOps ds (llamωᶜ {E = E} b₀ γ) (wordsKnown b₀ w)
    wordsKnown-ok b₀ γ Data.Bool.true  = (λ m → ∈-++⁺ˡ m) , ⊆[]
    wordsKnown-ok b₀ γ Data.Bool.false = tt

    known⊗-ok : ∀ {E S₁ S₂ Y₁ Y₂} (f : Tm Γ E S₁ Y₁) (g : Tm Γ E S₂ Y₂) m n
              → KnownOps ds f m → KnownOps ds g n → KnownOps ds (f ⊗l g) (known⊗ m n)
    known⊗-ok f g (just (_ , k₁ , p₁)) (just (_ , k₂ , p₂)) (a₁ , b₁) (a₂ , b₂) =
      ⊆++ (λ m → ∈-++⁺ˡ (a₁ m)) (λ m → ∈-++⁺ʳ (P ds f) (a₂ m)) , ⊆++ (λ m → ∈-++⁺ˡ (b₁ m)) (λ m → ∈-++⁺ʳ (P ds f) (b₂ m))
    known⊗-ok f g (just _) nothing _ _ = tt
    known⊗-ok f g nothing  n       _ _ = tt

    knownAfter-ok : ∀ {E S T Y} (f : Tm Γ E T Y) (g : Tm Γ E S T) m → KnownOps ds f m → KnownOps ds (f ∘l g) (knownAfter m g)
    knownAfter-ok f g (just (_ , k , p)) (a , b) = (λ m → ∈-++⁺ˡ (a m)) , ⊆++ (λ m → ∈-++⁺ˡ (b m)) (λ m → ∈-++⁺ʳ (P ds f) m)
    knownAfter-ok f g nothing            _       = tt

  known-ok : ∀ {E S Y} (q : Tm Γ E S Y) → KnownOps ds q (known? q)
  known-ok (llamω b γ)    = (λ m → ∈-++⁺ˡ m) , ⊆[]
  known-ok (llamωᶜ {X = X} b₀ γ) = wordsKnown-ok b₀ γ (wordsOnly X)
  known-ok (f ⊗l g)       = known⊗-ok f g (known? f) (known? g) (known-ok f) (known-ok g)
  known-ok (f ∘l g)       = knownAfter-ok f g (known? f) (known-ok f)
  known-ok lid            = tt
  known-ok ρl             = tt
  known-ok ρl⁻            = tt
  known-ok lul            = tt
  known-ok lul⁻           = tt
  known-ok lassoc         = tt
  known-ok lassoc⁻        = tt
  known-ok lswap          = tt
  known-ok dup            = tt
  known-ok drop           = tt
  known-ok linl           = tt
  known-ok linr           = tt
  known-ok (lcase f g)    = tt
  known-ok lzero          = tt
  known-ok ldist          = tt
  known-ok lIn            = tt
  known-ok lOutμ          = tt
  known-ok (lcata F w alg) = tt
  known-ok (lclo F p)     = tt
  known-ok (lapp p)       = tt
  known-ok (lend b)       = tt
  known-ok (blift f)      = tt
  known-ok (bfst f)       = tt
  known-ok (bsnd f)       = tt
  known-ok (bcaseE f g)   = tt
  known-ok (bout f)       = tt
  known-ok bcopy          = tt
  known-ok (bapp p)       = tt
  known-ok (llam b γ)     = tt
  known-ok lev            = tt
  known-ok bev            = tt
  known-ok levω           = tt
  known-ok lunf           = tt
  known-ok lout           = tt
  known-ok (lconst v)     = tt
  known-ok (lop s)        = tt
  known-ok (liter f β)    = tt

------------------------------------------------------------------------
-- ★ G4 (`CoreOpt.KnownTag`): the known-tag rules' parts are the term's parts
------------------------------------------------------------------------

module _ {Γ} (ds : Defs Γ) {Z : List Sig} where
  ArmOk : ∀ {E S A B} → Arm {Γ} {E} S A B → Set
  ArmOk (al k) = P ds k ⊆ Z
  ArmOk (ar k) = P ds k ⊆ Z

  SdOk : ∀ {E S Y} → Sd {Γ} {E} S Y → Set
  SdOk (sk a)       = ArmOk a
  SdOk (ss a₁ a₂ r) = ArmOk a₁ × ArmOk a₂ × P ds r ⊆ Z

  PdOk : ∀ {E S Y} → Pd {Γ} {E} S Y → Set
  PdOk (pd a) = ArmOk a

  private
    afterA-ok : ∀ {E S T A B} (a : Arm {Γ} {E} T A B) (g : Tm Γ E S T) → ArmOk a → P ds g ⊆ Z → ArmOk (afterA a g)
    afterA-ok (al k) g ha hg = ⊆++ ha hg
    afterA-ok (ar k) g ha hg = ⊆++ ha hg

    afterSd-ok : ∀ {E S T Y} (s : Sd {Γ} {E} T Y) (g : Tm Γ E S T) → SdOk s → P ds g ⊆ Z → SdOk (afterSd s g)
    afterSd-ok (sk a) g hs hg                   = afterA-ok a g hs hg
    afterSd-ok (ss a₁ a₂ r) g (h₁ , h₂ , hr) hg = h₁ , h₂ , ⊆++ hr hg

    afterP-ok : ∀ {E S T Y} m (g : Tm Γ E S T) → OkM (PdOk {E} {T} {Y}) m → P ds g ⊆ Z → OkM PdOk (afterP m g)
    afterP-ok (just (pd a)) g hm hg = afterA-ok a g hm hg
    afterP-ok nothing g hm hg       = tt

    liftA-ok : ∀ {E S A B} (a : Arm {Γ} {One} S A B) → ArmOk a → ArmOk (liftA {E = E} a)
    liftA-ok (al k) h = h
    liftA-ok (ar k) h = h

    liftS-ok : ∀ {E S Y} m → OkM (SdOk {One} {S} {Y}) m → OkM SdOk (liftS {E = E} m)
    liftS-ok (just (sk a)) h                  = liftA-ok a h
    liftS-ok (just (ss a₁ a₂ r)) (h₁ , h₂ , hr) = liftA-ok a₁ h₁ , liftA-ok a₂ h₂ , hr
    liftS-ok nothing h                        = tt

    combA-ok : ∀ {E S₁ S₂ A B} (a₁ : Arm {Γ} {E} S₁ A B) (a₂ : Arm {Γ} {E} S₂ A B) → ArmOk a₁ → ArmOk a₂ → SdOk (combA a₁ a₂)
    combA-ok (al k₁) (al k₂) h₁ h₂ = ⊆++ h₁ h₂
    combA-ok (ar k₁) (ar k₂) h₁ h₂ = ⊆++ h₁ h₂
    combA-ok (al k₁) (ar k₂) h₁ h₂ = h₁ , h₂ , ⊆[]
    combA-ok (ar k₁) (al k₂) h₁ h₂ = h₁ , h₂ , ⊆[]

    combS-ok : ∀ {E S₁ S₂ Y} m n → OkM (SdOk {E} {S₁} {Y}) m → OkM (SdOk {E} {S₂} {Y}) n → OkM SdOk (combS m n)
    combS-ok (just (sk a₁)) (just (sk a₂)) h₁ h₂    = combA-ok a₁ a₂ h₁ h₂
    combS-ok (just (sk a₁)) (just (ss _ _ _)) h₁ h₂ = tt
    combS-ok (just (sk a₁)) nothing h₁ h₂           = tt
    combS-ok (just (ss _ _ _)) n h₁ h₂              = tt
    combS-ok nothing n h₁ h₂                        = tt

    distA-ok : ∀ {E S₁ S₂ X Y} (h : Tm Γ E S₁ X) m → P ds h ⊆ Z → OkM (SdOk {E} {S₂} {Y}) m → OkM PdOk (distA h m)
    distA-ok h (just (sk (al k))) hh hm = ⊆++ hh hm
    distA-ok h (just (sk (ar k))) hh hm = ⊆++ hh hm
    distA-ok h (just (ss _ _ _)) hh hm  = tt
    distA-ok h nothing hh hm            = tt

    fromP-ok : ∀ {E S X A B} m → OkM (PdOk {E} {S} {X ⊗t (A ⊕t B)}) m → OkM SdOk (fromP m)
    fromP-ok (just (pd a)) h = h
    fromP-ok nothing h       = tt

  mutual
    sd-ok : ∀ {E S Y} (q : Tm Γ E S Y) → P ds q ⊆ Z → OkM SdOk (sd? q)
    sd-ok linl          = λ h → ⊆[]
    sd-ok linr          = λ h → ⊆[]
    sd-ok (f ∘l g)      = λ h → sdComp-ok f g (sd? f) (distV f) (sd-ok f (l⊆ h)) (r⊆ {xs = P ds f} h)
    sd-ok (lcase f g)   = λ h → combS-ok (sd? f) (sd? g) (sd-ok f (l⊆ h)) (sd-ok g (r⊆ {xs = P ds f} h))
    sd-ok (blift f)     = λ h → liftS-ok (sd? f) (sd-ok f h)
    sd-ok lid = λ h → tt
    sd-ok (f ⊗l g) = λ h → tt
    sd-ok ρl = λ h → tt
    sd-ok ρl⁻ = λ h → tt
    sd-ok lul = λ h → tt
    sd-ok lul⁻ = λ h → tt
    sd-ok lassoc = λ h → tt
    sd-ok lassoc⁻ = λ h → tt
    sd-ok lswap = λ h → tt
    sd-ok dup = λ h → tt
    sd-ok drop = λ h → tt
    sd-ok lzero = λ h → tt
    sd-ok ldist = λ h → tt
    sd-ok lIn = λ h → tt
    sd-ok lOutμ = λ h → tt
    sd-ok (lcata F w alg) = λ h → tt
    sd-ok (lclo F p) = λ h → tt
    sd-ok (lapp p) = λ h → tt
    sd-ok (lend b) = λ h → tt
    sd-ok (bfst f) = λ h → tt
    sd-ok (bsnd f) = λ h → tt
    sd-ok (bcaseE f g) = λ h → tt
    sd-ok (bout f) = λ h → tt
    sd-ok bcopy = λ h → tt
    sd-ok (bapp p) = λ h → tt
    sd-ok (llam b γ) = λ h → tt
    sd-ok (llamω b γ) = λ h → tt
    sd-ok lev = λ h → tt
    sd-ok bev = λ h → tt
    sd-ok (llamωᶜ b γ) = λ h → tt
    sd-ok levω = λ h → tt
    sd-ok lunf = λ h → tt
    sd-ok lout = λ h → tt
    sd-ok (lconst v) = λ h → tt
    sd-ok (lop s) = λ h → tt
    sd-ok (liter f β) = λ h → tt

    pd-ok : ∀ {E S Y} (q : Tm Γ E S Y) → P ds q ⊆ Z → OkM PdOk (pd? q)
    pd-ok (f ⊗l g)      = λ h → distA-ok f (sd? g) (l⊆ h) (sd-ok g (r⊆ {xs = P ds f} h))
    pd-ok (f ∘l g)      = λ h → afterP-ok (pd? f) g (pd-ok f (l⊆ h)) (r⊆ {xs = P ds f} h)
    pd-ok lid = λ h → tt
    pd-ok ρl = λ h → tt
    pd-ok ρl⁻ = λ h → tt
    pd-ok lul = λ h → tt
    pd-ok lul⁻ = λ h → tt
    pd-ok lassoc = λ h → tt
    pd-ok lassoc⁻ = λ h → tt
    pd-ok lswap = λ h → tt
    pd-ok dup = λ h → tt
    pd-ok drop = λ h → tt
    pd-ok linl = λ h → tt
    pd-ok linr = λ h → tt
    pd-ok (lcase f g) = λ h → tt
    pd-ok lzero = λ h → tt
    pd-ok ldist = λ h → tt
    pd-ok lIn = λ h → tt
    pd-ok lOutμ = λ h → tt
    pd-ok (lcata F w alg) = λ h → tt
    pd-ok (lclo F p) = λ h → tt
    pd-ok (lapp p) = λ h → tt
    pd-ok (lend b) = λ h → tt
    pd-ok (blift f) = λ h → tt
    pd-ok (bfst f) = λ h → tt
    pd-ok (bsnd f) = λ h → tt
    pd-ok (bcaseE f g) = λ h → tt
    pd-ok (bout f) = λ h → tt
    pd-ok bcopy = λ h → tt
    pd-ok (bapp p) = λ h → tt
    pd-ok (llam b γ) = λ h → tt
    pd-ok (llamω b γ) = λ h → tt
    pd-ok lev = λ h → tt
    pd-ok bev = λ h → tt
    pd-ok (llamωᶜ b γ) = λ h → tt
    pd-ok levω = λ h → tt
    pd-ok lunf = λ h → tt
    pd-ok lout = λ h → tt
    pd-ok (lconst v) = λ h → tt
    pd-ok (lop s) = λ h → tt
    pd-ok (liter f β) = λ h → tt

    sdComp-ok : ∀ {E S T Y} (f : Tm Γ E T Y) (g : Tm Γ E S T) m (v : DistV f) → OkM SdOk m → P ds g ⊆ Z
              → OkM SdOk (sdComp f g m v)
    sdComp-ok f g (just s) v hm hg = afterSd-ok s g hm hg
    sdComp-ok _ g nothing dv hm hg = fromP-ok (pd? g) (pd-ok g hg)
    sdComp-ok f g nothing nv hm hg = tt

  private
    pick-ok : ∀ {E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (a : Arm {Γ} {E} S A B) → P ds f ⊆ Z → P ds g ⊆ Z → ArmOk a
            → P ds (pick f g a) ⊆ Z
    pick-ok f g (al k) hf hg ha = ⊆++ hf ha
    pick-ok f g (ar k) hf hg ha = ⊆++ hg ha

    fold-ok : ∀ {E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (s : Sd {Γ} {E} S (A ⊕t B)) → P ds f ⊆ Z → P ds g ⊆ Z → SdOk s
            → P ds (foldTm f g s) ⊆ Z
    fold-ok f g (sk a) hf hg hs = pick-ok f g a hf hg hs
    fold-ok f g (ss a₁ a₂ r) hf hg (h₁ , h₂ , hr) = ⊆++ (⊆++ (pick-ok f g a₁ hf hg h₁) (pick-ok f g a₂ hf hg h₂)) hr

    -- (plan 0.159 bool L1, `KnownSelect`) a select is its test, structure around it: the test's ops
    selS-ok : ∀ {E S X} a b (r : Tm Γ E S (X ⊗t (One ⊕t One))) → P ds r ⊆ Z → OkM (λ t → P ds t ⊆ Z) (selS a b r)
    selS-ok (just false) (just true)  r h = h
    selS-ok (just true)  (just false) r h = h
    selS-ok (just false) (just false) r h = h
    selS-ok (just true)  (just true)  r h = h
    selS-ok (just false) nothing      r h = tt
    selS-ok (just true)  nothing      r h = tt
    selS-ok nothing      _            r h = tt

    selR-ok : ∀ {E S X C} b (f g : Tm Γ E (X ⊗t One) C) (r : Tm Γ E S (X ⊗t (One ⊕t One))) m → P ds r ⊆ Z
            → OkM (λ t → P ds t ⊆ Z) (selR b f g r m)
    selR-ok true  f g r (just refl) h = selS-ok (injOf f) (injOf g) r h
    selR-ok true  f g r nothing     h = tt
    selR-ok false f g r m           h = tt

    pickT-ok : ∀ {E S C} (m : Maybe (Tm Γ E S C)) (u : Tm Γ E S C) → OkM (λ t → P ds t ⊆ Z) m → P ds u ⊆ Z → P ds (pickT m u) ⊆ Z
    pickT-ok (just t) u hm hu = hm
    pickT-ok nothing  u hm hu = hu

    selC-ok : ∀ {E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (q : Tm Γ E S (A ⊕t B)) (v : SelV q)
            → P ds f ⊆ Z → P ds g ⊆ Z → P ds q ⊆ Z → P ds (selC f g q v) ⊆ Z
    selC-ok {C = C} f g _ (sv {X} r) hf hg hq =
      pickT-ok (selR (flatL X) f g r (isBool C)) (lcase f g ∘l (ldist ∘l r)) (selR-ok (flatL X) f g r (isBool C) hq) (⊆++ (⊆++ hf hg) hq)
    selC-ok f g q nsv hf hg hq = ⊆++ (⊆++ hf hg) hq

    caseK-ok : ∀ {E S A B C} (f : Tm Γ E A C) (g : Tm Γ E B C) (q : Tm Γ E S (A ⊕t B)) m → OkM SdOk m
             → P ds f ⊆ Z → P ds g ⊆ Z → P ds q ⊆ Z → P ds (caseK f g q m) ⊆ Z
    caseK-ok f g q (just s) hm hf hg hq = fold-ok f g s hf hg hm
    caseK-ok f g q nothing hm hf hg hq  = selC-ok f g q (selV q) hf hg hq

    liftCaseK-ok : ∀ {E S A B C} (f : Tm Γ One A C) (g : Tm Γ One B C) (q : Tm Γ E S (A ⊕t B)) m → OkM SdOk m
                 → P ds f ⊆ Z → P ds g ⊆ Z → P ds q ⊆ Z → P ds (liftCaseK f g q m) ⊆ Z
    liftCaseK-ok f g q (just s) hm hf hg hq = fold-ok (blift f) (blift g) s hf hg hm
    liftCaseK-ok f g q nothing hm hf hg hq  = ⊆++ (⊆++ hf hg) hq

    liftK-ok : ∀ {E S A C} (t : Tm Γ One A C) (q : Tm Γ E S A) (v : CaseV t) → P ds t ⊆ Z → P ds q ⊆ Z → P ds (liftK t q v) ⊆ Z
    liftK-ok _ q (cv f g) ht hq = liftCaseK-ok f g q (sd? q) (sd-ok q hq) (l⊆ ht) (r⊆ {xs = P ds f} ht) hq
    liftK-ok t q ncv ht hq      = ⊆++ ht hq

  private
    -- (G5/A2, D799/D800) the β rule keeps the closure body's ops and the operand's others
    body-ok : ∀ {E X g A B} {c : Tm Γ E X (Fn many g A B)} (k : Kc c) → P ds c ⊆ Z → P ds (bodyTm k) ⊆ Z
    body-ok (kc-c b₀ γ) h = l⊆ {xs = P ds b₀} h
    body-ok (kc-l t γ) h  = ⊆++ {xs = []} ⊆[] (⊆++ {xs = [] ++ []} (⊆++ {xs = []} ⊆[] ⊆[]) (l⊆ {xs = P ds t} h))

    pl-ok : ∀ {E T U Y} {w : Tm Γ E T U} {π : Pos U Y} {π₀ : Pos T Y} (p : Pl w π π₀) X → P ds w ⊆ Z → P ds (plTm p X) ⊆ Z
    pl-ok pl-id X h               = h
    pl-ok (pl-∘ {f = f} p p′) X h = ⊆++ {xs = P ds (plTm p X)} (pl-ok p X (l⊆ {xs = P ds f} h)) (pl-ok p′ X (r⊆ {xs = P ds f} h))
    pl-ok (pl-⊗l {f = f} p g) X h = ⊆++ {xs = P ds (plTm p X)} (pl-ok p X (l⊆ {xs = P ds f} h)) (r⊆ {xs = P ds f} h)
    pl-ok (pl-⊗r f p) X h         = ⊆++ {xs = P ds f} (l⊆ {xs = P ds f} h) (pl-ok p X (r⊆ {xs = P ds f} h))
    pl-ok pl-a₁ X h               = h
    pl-ok pl-a₂ X h               = h
    pl-ok pl-a₃ X h               = h
    pl-ok pl-a⁻₁ X h              = h
    pl-ok pl-a⁻₂ X h              = h
    pl-ok pl-a⁻₃ X h              = h
    pl-ok pl-sl X h               = h
    pl-ok pl-sr X h               = h
    pl-ok pl-ρ X h                = h
    pl-ok pl-ρ⁻ X h               = h
    pl-ok pl-λ X h                = h
    pl-ok pl-λ⁻ X h               = h
    pl-ok (pl-b p) X h            = pl-ok p X h

    en-after-ok : ∀ {E S₀ S S′} (p : Tm Γ E S₀ S) (r : En {Γ} {E} S S′) → P ds p ⊆ Z → P ds (enTm r) ⊆ Z → P ds (enTm (enAfter p r)) ⊆ Z
    en-after-ok p en-id hp hr     = hp
    en-after-ok p (en-tm t) hp hr = ⊆++ {xs = P ds t} hr hp

    en-b-ok : ∀ {E S X} (r : En {Γ} {One} S X) → P ds (enTm r) ⊆ Z → P ds (enTm (enB {E = E} r)) ⊆ Z
    en-b-ok en-id h     = h
    en-b-ok (en-tm t) h = h

    rest-ok : ∀ {E S T Y} {q : Tm Γ E S T} {π : Pos T Y} (d : Fd q π) → P ds q ⊆ Z → P ds (enTm (fdRest d)) ⊆ Z
    rest-ok (fd-k k) h           = ⊆[]
    rest-ok (fd-f {f = f} d g) h = en-after-ok g (fdRest d) (r⊆ {xs = P ds f} h) (rest-ok d (l⊆ {xs = P ds f} h))
    rest-ok (fd-g {f = f} p d) h = ⊆++ {xs = P ds (plTm p (fdX d))} (pl-ok p (fdX d) (l⊆ {xs = P ds f} h)) (rest-ok d (r⊆ {xs = P ds f} h))
    rest-ok (fd-l {f = f} d g) h = ⊆++ {xs = P ds (enTm (fdRest d))} (rest-ok d (l⊆ {xs = P ds f} h)) (r⊆ {xs = P ds f} h)
    rest-ok (fd-r f d) h         = ⊆++ {xs = P ds f} (l⊆ {xs = P ds f} h) (rest-ok d (r⊆ {xs = P ds f} h))
    rest-ok (fd-b d) h           = en-b-ok (fdRest d) (rest-ok d h)

    fdBody-ok : ∀ {E S T g A B} {q : Tm Γ E S T} {π : Pos T (Fn many g A B)} (d : Fd q π) → P ds q ⊆ Z → P ds (fdBody d) ⊆ Z
    fdBody-ok (fd-k k) h           = body-ok k h
    fdBody-ok (fd-f {f = f} d g) h = fdBody-ok d (l⊆ {xs = P ds f} h)
    fdBody-ok (fd-g {f = f} p d) h = fdBody-ok d (r⊆ {xs = P ds f} h)
    fdBody-ok (fd-l {f = f} d g) h = fdBody-ok d (l⊆ {xs = P ds f} h)
    fdBody-ok (fd-r f d) h         = fdBody-ok d (r⊆ {xs = P ds f} h)
    fdBody-ok (fd-b d) h           = fdBody-ok d h

    lv-ok : ∀ {E E′ A B} (lv : Lv E′ E) (t : Tm Γ E′ A B) → P ds t ⊆ Z → P ds (atLv lv t) ⊆ Z
    lv-ok lv-id t h  = h
    lv-ok lv-one t h = h

  ev-ok : ∀ {E E′ S B C} {lv : Lv E′ E} {f : Tm Γ E′ B C} {q : Tm Γ E S B} (v : Ev lv f q) → P ds f ⊆ Z → P ds q ⊆ Z
        → P ds (betaE v) ⊆ Z
  ev-ok (ev-0 d) hf hq = ⊆++ {xs = P ds (fdBody d)} (fdBody-ok d hq) (rest-ok d hq)
  ev-ok {lv = lv} (ev-∘ {f = f} {w} v) hf hq =
    ev-ok v (l⊆ {xs = P ds f} hf) (⊆++ {xs = P ds (atLv lv w)} (lv-ok lv w (r⊆ {xs = P ds f} hf)) hq)
  ev-ok (ev-b v) hf hq = ev-ok v hf hq

  private
    ktT-ok : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f) → P ds f ⊆ Z → P ds q ⊆ Z → P ds (ktT f q v) ⊆ Z
    ktT-ok _ q (cv-case f g) hf hq = caseK-ok f g q (sd? q) (sd-ok q hq) (l⊆ hf) (r⊆ {xs = P ds f} hf) hq
    ktT-ok _ q (cv-lift t) hf hq   = liftK-ok t q (caseV t) hf hq
    ktT-ok f q (cv-lamω t γ) hf hq = ⊆++ hf hq
    ktT-ok f q cv-other hf hq      = ⊆++ hf hq

    ktE-ok : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f) m → P ds f ⊆ Z → P ds q ⊆ Z → P ds (ktE f q v m) ⊆ Z
    ktE-ok f q v (just w) hf hq = ev-ok w hf hq
    ktE-ok f q v nothing hf hq  = ktT-ok f q v hf hq

  ktC-ok : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f) → P ds f ⊆ Z → P ds q ⊆ Z → P ds (ktC f q v) ⊆ Z
  ktC-ok f q v hf hq = ktE-ok f q v (evAt at-call lv-id f q) hf hq

  private
    ktIter-ok : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (n : Tm Γ E A (B ⊕t A)) m → P ds f ⊆ Z → P ds n ⊆ Z
              → P ds (ktIter f β n m) ⊆ Z
    ktIter-ok f β n (just β′) hf hn = hn
    ktIter-ok f β n nothing hf hn   = hf

  kt-ok : ∀ {E A B} (t : Tm Γ E A B) → P ds t ⊆ Z → P ds (kt t) ⊆ Z
  kt-ok (f ∘l g) h = ktC-ok (kt f) (kt g) (compV (kt f)) (kt-ok f (l⊆ h)) (kt-ok g (r⊆ {xs = P ds f} h))
  kt-ok (f ⊗l g) h = ⊆++ (kt-ok f (l⊆ h)) (kt-ok g (r⊆ {xs = P ds f} h))
  kt-ok (lcase f g) h = ⊆++ (kt-ok f (l⊆ h)) (kt-ok g (r⊆ {xs = P ds f} h))
  kt-ok (lcata F owns alg) h = kt-ok alg h
  kt-ok (lend b) h = kt-ok b h
  kt-ok (blift f) h = kt-ok f h
  kt-ok (bfst f) h = kt-ok f h
  kt-ok (bsnd f) h = kt-ok f h
  kt-ok (bcaseE f g) h = ⊆++ (kt-ok f (l⊆ h)) (kt-ok g (r⊆ {xs = P ds f} h))
  kt-ok (bout f) h = kt-ok f h
  kt-ok (liter f β) h = ktIter-ok f β (kt f) (blk? (kt f)) h (kt-ok f h)
  kt-ok lid h = h
  kt-ok ρl h = h
  kt-ok ρl⁻ h = h
  kt-ok lul h = h
  kt-ok lul⁻ h = h
  kt-ok lassoc h = h
  kt-ok lassoc⁻ h = h
  kt-ok lswap h = h
  kt-ok dup h = h
  kt-ok drop h = h
  kt-ok linl h = h
  kt-ok linr h = h
  kt-ok lzero h = h
  kt-ok ldist h = h
  kt-ok lIn h = h
  kt-ok lOutμ h = h
  kt-ok (lclo F p) h = h
  kt-ok (lapp p) h = h
  kt-ok bcopy h = h
  kt-ok (bapp p) h = h
  kt-ok (llam b γ) h = h
  kt-ok (llamω b γ) h = h
  kt-ok lev h = h
  kt-ok bev h = h
  kt-ok (llamωᶜ b γ) h = h
  kt-ok levω h = h
  kt-ok lunf h = h
  kt-ok lout h = h
  kt-ok (lconst v) h = h
  kt-ok (lop s) h = h
  kt-ok (lcata F (borrows p) alg) h = h

  private
    -- (the `ana` lever) the fused closure's body: the found closure's body, the conversions' terms
    kcOne-ok : ∀ {E X g A B} {c : Tm Γ E X (Fn many g A B)} (k : Kc c) → P ds c ⊆ Z → P ds (kcOne k) ⊆ Z
    kcOne-ok (kc-c b₀ γ) h = l⊆ {xs = P ds b₀} h
    kcOne-ok (kc-l t γ) h  = ⊆++ {xs = []} ⊆[] (⊆++ {xs = [] ++ []} (⊆++ {xs = []} ⊆[] ⊆[]) (l⊆ {xs = P ds t} h))

    fdOne-ok : ∀ {E S T g A B} {q : Tm Γ E S T} {π : Pos T (Fn many g A B)} (d : Fd q π) → P ds q ⊆ Z → P ds (fdOne d) ⊆ Z
    fdOne-ok (fd-k k) h           = kcOne-ok k h
    fdOne-ok (fd-f {f = f} d g) h = fdOne-ok d (l⊆ {xs = P ds f} h)
    fdOne-ok (fd-g {f = f} p d) h = fdOne-ok d (r⊆ {xs = P ds f} h)
    fdOne-ok (fd-l {f = f} d g) h = fdOne-ok d (l⊆ {xs = P ds f} h)
    fdOne-ok (fd-r f d) h         = fdOne-ok d (r⊆ {xs = P ds f} h)
    fdOne-ok (fd-b d) h           = fdOne-ok d h

    mpSub-ok : ∀ {g A₀ B₀ A B Y} {t : Tm Γ (Fn many g A₀ B₀) A B} {o : Own t} (m : Mp g A₀ B₀ o) (b₀ : LTm Γ (Y ⊗t A₀) B₀)
             → P ds t ⊆ Z → P ds b₀ ⊆ Z → P ds (mpSub m b₀) ⊆ Z
    mpSub-ok mp-ev b₀ ht hb = hb
    mpSub-ok (mp-lift {h = h} m) b₀ ht hb =
      ⊆++ {xs = P ds h} (l⊆ {xs = P ds h} ht) (mpSub-ok m b₀ (r⊆ {xs = P ds h} ht) hb)
    mpSub-ok (mp-pre {t = t} m) b₀ ht hb =
      ⊆++ {xs = P ds (mpSub m b₀)} (mpSub-ok m b₀ (l⊆ {xs = P ds t} ht) hb) (⊆++ {xs = []} ⊆[] (r⊆ {xs = P ds t} ht))

    expG-ok : ∀ {E S g Y X A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S X) (b : LTm Γ (X ⊗t A) B) m
            → P ds (llamω {E = E} t γ) ⊆ Z → P ds q ⊆ Z → P ds p ⊆ Z → P ds b ⊆ Z → P ds (expG t γ q p b m) ⊆ Z
    expG-ok t γ q p b (just γ′) hf hq hp hb = ⊆++ (⊆++ hb ⊆[]) hp
    expG-ok t γ q p b nothing   hf hq hp hb = ⊆++ hf hq

  -- ★ (the `ana` lever) the fused closure keeps the converting closure's ops and the operand's
  expMap-ok : ∀ {E S g Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) {o : Own t} (mv : Maybe (MpV o)) (md : Maybe (Fd q here))
            → P ds (llamω {E = E} t γ) ⊆ Z → P ds q ⊆ Z → P ds (expMap t γ q mv md) ⊆ Z
  expMap-ok {g = g} t γ q (just (mpv m)) (just d) hf hq =
    expG-ok t γ q (enTm (fdRest d)) (kt (mpSub m (fdOne d))) (gd? g (kt (mpSub m (fdOne d)))) hf hq (rest-ok d hq)
      (kt-ok (mpSub m (fdOne d)) (mpSub-ok m (fdOne d) (l⊆ {xs = P ds t} hf) (fdOne-ok d hq)))
  expMap-ok t γ q (just (mpv m)) nothing hf hq = ⊆++ hf hq
  expMap-ok t γ q nothing        md      hf hq = ⊆++ hf hq

------------------------------------------------------------------------
-- The pass: the optimised term's ops among the original's
------------------------------------------------------------------------

module _ {Γ} (ds : Defs Γ) {Z : List Sig} where
  private
    relamG-ok : ∀ {E S g X Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S X) (t′ : Tm Γ X A B) m
              → P ds (llamω {E = E} t γ) ⊆ Z → P ds q ⊆ Z → P ds p ⊆ Z → P ds t′ ⊆ Z → P ds (relamG t γ q p t′ m) ⊆ Z
    relamG-ok t γ q p t′ (just γ′) hf hq hp ht = ⊆++ (⊆++ ht ⊆[]) hp
    relamG-ok t γ q p t′ nothing   hf hq hp ht = ⊆++ hf hq

    relamS-ok : ∀ {E S g X Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S X) m
              → P ds (llamω {E = E} t γ) ⊆ Z → P ds q ⊆ Z → P ds p ⊆ Z → OkM (λ t′ → P ds t′ ⊆ Z) m
              → P ds (relamS t γ q p m) ⊆ Z
    relamS-ok {g = g} t γ q p (just t′) hf hq hp ht = relamG-ok t γ q p (kt t′) (gd? g (kt t′)) hf hq hp (kt-ok ds t′ ht)
    relamS-ok t γ q p nothing hf hq hp ht = ⊆++ hf hq

    relamω-ok : ∀ {E S g Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) m → KnownOps ds q m
              → P ds (llamω {E = E} t γ) ⊆ Z → P ds q ⊆ Z → P ds (relamω t γ q m) ⊆ Z
    relamω-ok t γ q (just (X , k , p)) (kq , pq) hf hq =
      relamS-ok t γ q p (sub k t) hf hq (λ m → hq (pq m)) (go-ok ds t k (l⊆ hf) (λ m → hq (kq m)))
    relamω-ok t γ q nothing _ hf hq = expMap-ok ds t γ q (mp? (ownOf t)) (fd? at-fuse q here) hf hq

  -- a composite, at its optimised parts (by the head's view, `CoreOpt.KnownTag.compV`)
  optV-ok : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) (v : CompV f) → P ds f ⊆ Z → P ds q ⊆ Z → P ds (optV f q v) ⊆ Z
  optV-ok _ q (cv-lamω t γ) hf hq = relamω-ok t γ q (known? q) (known-ok ds q) hf hq
  optV-ok f q (cv-case g h) hf hq = ktC-ok ds f q (cv-case g h) hf hq
  optV-ok f q (cv-lift t) hf hq   = ktC-ok ds f q (cv-lift t) hf hq
  optV-ok f q cv-other hf hq      = ktC-ok ds f q cv-other hf hq

  comp-ok : ∀ {E A B C} (f : Tm Γ E B C) (q : Tm Γ E A B) → P ds f ⊆ Z → P ds q ⊆ Z → P ds (optComp f q) ⊆ Z
  comp-ok f q hf hq = optV-ok f q (compV f) hf hq

  -- (G5, D799) a body's tail rule keeps its ops among the body's
  root-ok : ∀ {E A B} (t : Tm Γ E A B) → P ds t ⊆ Z → P ds (root t) ⊆ Z
  rootC-ok : ∀ {E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) m → P ds f ⊆ Z → P ds g ⊆ Z → P ds (rootC f g m) ⊆ Z
  rootC-ok f g (just w) hf hg = ev-ok ds w hf hg
  rootC-ok f g nothing hf hg  = ⊆++ {xs = P ds (root f)} (root-ok f hf) hg

  rootBy-ok : ∀ {E A B} (t : Tm Γ E A B) (v : RootV t) → P ds t ⊆ Z → P ds (rootBy t v) ⊆ Z
  rootBy-ok _ (rv-∘ f g) h    = rootC-ok f g (evAt at-tail lv-id f g) (l⊆ {xs = P ds f} h) (r⊆ {xs = P ds f} h)
  rootBy-ok _ (rv-case f g) h = ⊆++ {xs = P ds (root f)} (root-ok f (l⊆ {xs = P ds f} h)) (root-ok g (r⊆ {xs = P ds f} h))
  rootBy-ok t rv-other h      = h

  root-ok t h = rootBy-ok t (rootV t) h

-- ★ the optimised term's ops (at any table) among the original's
module _ {Γ} (ds ds′ : Defs Γ) where
  private
    lamP-ok : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
            → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamP {E = E} b γ n m) ⊆ Z
    lamP-ok b γ n (just γ′) hb hn = hn
    lamP-ok b γ n nothing   hb hn = hb

    lamωP-ok : ∀ {E g X A B} (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m {Z}
             → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamωP {E = E} b γ n m) ⊆ Z
    lamωP-ok b γ n (just γ′) hb hn = ⊆++ hn ⊆[]
    lamωP-ok b γ n nothing   hb hn = ⊆++ hb ⊆[]

    lamωᶜP-ok : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
              → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamωᶜP {E = E} b γ n m) ⊆ Z
    lamωᶜP-ok b γ n (just γ′) hb hn = ⊆++ hn ⊆[]
    lamωᶜP-ok b γ n nothing   hb hn = ⊆++ hb ⊆[]

    iterP-ok : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (n : Tm Γ E A (B ⊕t A)) m {Z}
             → P ds′ f ⊆ Z → P ds′ n ⊆ Z → P ds′ (iterP f β n m) ⊆ Z
    iterP-ok f β n (just β′) hf hn = hn
    iterP-ok f β n nothing   hf hn = hf

  opt-ok : ∀ {E A B} (t : Tm Γ E A B) {Z} → P ds t ⊆ Z → P ds′ (opt t) ⊆ Z
  opt-ok (f ∘l g) h     = comp-ok ds′ (opt f) (opt g) (opt-ok f (l⊆ h)) (opt-ok g (r⊆ h))
  opt-ok (f ⊗l g) h     = ⊆++ (opt-ok f (l⊆ h)) (opt-ok g (r⊆ h))
  opt-ok (lcase f g) h  = ⊆++ (opt-ok f (l⊆ h)) (opt-ok g (r⊆ h))
  opt-ok (bcaseE f g) h = ⊆++ (opt-ok f (l⊆ h)) (opt-ok g (r⊆ h))
  opt-ok (lcata F owns alg) h        = opt-ok alg h
  opt-ok (lcata F (borrows p) alg) h = opt-ok alg h
  opt-ok (lend b) h     = opt-ok b h
  opt-ok (blift f) h    = opt-ok f h
  opt-ok (bfst f) h     = opt-ok f h
  opt-ok (bsnd f) h     = opt-ok f h
  opt-ok (bout f) h     = opt-ok f h
  opt-ok {E = E} (llam {g = g} b γ) h = lamP-ok {E = E} b γ (opt b) (gd? g (opt b)) (ps-ds ds ds′ b h) (opt-ok b h)
  opt-ok {E = E} (llamω {g = g} b γ) h = lamωP-ok {E = E} b γ (opt b) (gd? g (opt b)) (ps-ds ds ds′ b (l⊆ h)) (opt-ok b (l⊆ h))
  opt-ok {E = E} (llamωᶜ {g = g} b γ) h = lamωᶜP-ok {E = E} b γ (opt b) (gd? g (opt b)) (ps-ds ds ds′ b (l⊆ h)) (opt-ok b (l⊆ h))
  opt-ok (liter f β) h  = iterP-ok f β (opt f) (blk? (opt f)) (ps-ds ds ds′ f h) (opt-ok f h)
  opt-ok lid h          = h
  opt-ok ρl h           = h
  opt-ok ρl⁻ h          = h
  opt-ok lul h          = h
  opt-ok lul⁻ h         = h
  opt-ok lassoc h       = h
  opt-ok lassoc⁻ h      = h
  opt-ok lswap h        = h
  opt-ok dup h          = h
  opt-ok drop h         = h
  opt-ok linl h         = h
  opt-ok linr h         = h
  opt-ok lzero h        = h
  opt-ok ldist h        = h
  opt-ok lIn h          = h
  opt-ok lOutμ h        = h
  opt-ok (lclo F p) h   = h
  opt-ok (lapp p) h     = h
  opt-ok bcopy h        = h
  opt-ok (bapp p) h     = h
  opt-ok lev h          = h
  opt-ok bev h          = h
  opt-ok levω h         = h
  opt-ok lunf h         = h
  opt-ok lout h         = h
  opt-ok (lconst v) h   = h
  opt-ok (lop s) h      = h

------------------------------------------------------------------------
-- The table and the program
------------------------------------------------------------------------

private
  body1P-ok : ∀ {Γ g X A B} (D : Defs Γ) (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
            → ps (defsGot D) ⊆ Z → P D b ⊆ Z → P D n ⊆ Z → ps (defsGot (D ▸ body1P b γ n m)) ⊆ Z
  body1P-ok D b γ n (just γ′) hD hb hn = ⊆++ hD hn
  body1P-ok D b γ n nothing   hD hb hn = ⊆++ hD hb

  bodyωP-ok : ∀ {Γ g X A B} (D : Defs Γ) (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m {Z}
            → ps (defsGot D) ⊆ Z → P D b ⊆ Z → P D n ⊆ Z → ps (defsGot (D ▸ bodyωP b γ n m)) ⊆ Z
  bodyωP-ok D b γ n (just γ′) hD hb hn = ⊆++ hD hn
  bodyωP-ok D b γ n nothing   hD hb hn = ⊆++ hD hb

defs-ok : ∀ {Γ} (ds : Defs Γ) {Z} → ps (defsGot ds) ⊆ Z → ps (defsGot (optDefs ds)) ⊆ Z
defs-ok ε h = h
defs-ok (ds ▸ b1 {g = g} b γ) h =
  body1P-ok (optDefs ds) b γ (optR b) (gd? g (optR b)) (defs-ok ds (l⊆ h)) (ps-ds ds (optDefs ds) b (r⊆ {xs = ps (defsGot ds)} h))
            (root-ok (optDefs ds) (opt b) (opt-ok ds (optDefs ds) b (r⊆ {xs = ps (defsGot ds)} h)))
defs-ok (ds ▸ bω {g = g} b γ) h =
  bodyωP-ok (optDefs ds) b γ (optR b) (gd? g (optR b)) (defs-ok ds (l⊆ h)) (ps-ds ds (optDefs ds) b (r⊆ {xs = ps (defsGot ds)} h))
            (root-ok (optDefs ds) (opt b) (opt-ok ds (optDefs ds) b (r⊆ {xs = ps (defsGot ds)} h)))

-- ★ D745 item 1: the optimised program's ops are among the original's
ops-opt : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One)
        → Univ.ops (Program.U (optDefs ds) (opt f)) ⊆ Univ.ops (Program.U ds f)
ops-opt ds f = ⊆++ (defs-ok ds (l⊆ (λ m → m))) (opt-ok ds (optDefs ds) f (r⊆ {xs = ps (defsGot ds)} (λ m → m)))

-- ★ so whatever holds of every op of the original holds of every op of the optimised program
-- (`FlatTop.ExprApexL.decl`: each declared)
ops-transfer : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One) {D : Sig → Set}
             → (∀ {s} → s ∈ Univ.ops (Program.U ds f) → D s)
             → ∀ {s} → s ∈ Univ.ops (Program.U (optDefs ds) (opt f)) → D s
ops-transfer ds f d m = d (ops-opt ds f m)
