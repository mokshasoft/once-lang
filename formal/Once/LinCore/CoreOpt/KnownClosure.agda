-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.KnownClosure — plan 0.159 T4d G5 (D799): ★ AN OWNED CALL OF A CLOSURE BUILT
-- JUST NOW RUNS ITS BODY. The exponential's β law, `ev ∘ (curry b ∘ p ⊗ r) = b ∘ (p ⊗ r)`, at the
-- core's owned call of a many-use closure (`levω`, its last use: the environment moved in, D480):
--
--   levω ∘ ((c ∘ p) ⊗ r)  ↦  body c ∘ (p ⊗ r)        levω ∘ (c ⊗ r)  ↦  body c ∘ (lid ⊗ r)
--
-- with `c ∘ p` any chain `(c ∘ p₁) ∘ p₂ …` (`Cs`, the environment `p₁ ∘ p₂ …`, `bodyAt`), and the same
-- after any plumbing `s` (`(… ⊗ r) ∘ s`), where `c` is a closure built just now (`Kc`) and
-- `body c` its call as a term (`bodyTm`):
--   * `llamωᶜ b₀ γ` (its body owns the environment and the argument, D480): `blift b₀`;
--   * `llamω t γ` (its body borrows the environment): the environment lent to `t`, then dropped, as the
--     call, the closure's last use, drops it: `λu ∘ (drop ⊗ id) ∘ lend (bsnd t)`.
--
-- The first is the bridge's every definition: a label's
-- body is its lambda applied at once (`evω ∘ (lamωᶜ b ⊗ id) ∘ λu⁻`), so each call of a definition
-- built a closure cell (header, code words, a room check), entered it indirectly and freed it in its
-- thunk (bench/audit `call`: 147 instructions a round over `iter`). With the redex taken the label's
-- body is its lambda's body, and a call of it is D522's direct call (D424, D623).
--
-- Nothing is copied and nothing is added: the closure's body appears once, as it did. The law is
-- `CoreOpt.KnownClosureLaws`; the rule is applied at a composite whose head is `levω`
-- (`CoreOpt.KnownTag.ktC`, its view `cv-evω`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.KnownClosure (fmt : TargetNum) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing)
open import Once.LinCore.Core.Syntax fmt

-- ★ a closure built just now, of either kind. (At any type: `bodyTm` matches it at the call's, where its
-- index is a function type; a view at that type would have to rule out every constructor's index.)
data Kc {Γ : Cx} {E : LTy} : ∀ {X Y} → Tm Γ E X Y → Set where
  kc-c : ∀ {X g A B} (b₀ : Tm Γ One (X ⊗t A) B) (γ : Gd g b₀) → Kc (llamωᶜ {E = E} b₀ γ)
  kc-l : ∀ {X g A B} (t : Tm Γ X A B) (γ : Gd g t) → Kc (llamω {E = E} t γ)
  -- one built with no lent value, lifted (`curry`'s closure, `blift (lamωᶜ …)`)
  kc-b : ∀ {X Y} {c : Tm Γ One X Y} → Kc {Γ} {One} c → Kc (blift {E = E} c)

-- ★ a flat type: no cell, closure or arrow, so a copy of its value and its drop cost nothing
flatL : LTy → Bool
flatL One        = true
flatL Zero       = true
flatL (Bt b)     = true
flatL (A ⊗t B)   = flatL A ∧ flatL B
flatL (A ⊕t B)   = flatL A ∧ flatL B
{-# CATCHALL #-}
flatL A          = false

-- ★ a body with no branch of its own: the image compiles a case's continuation into both arms
-- (`Image.Machine.compᴵ`'s `lcase`, `bcaseE`), so a body put in place of its call copies what follows
-- the call into each of its branches. A closure's, fold's or loop's own body is compiled apart (its
-- continuation is its return), so the branches in it do not count.
branchFree : ∀ {Γ E A B} → Tm Γ E A B → Bool
branchFree (lcase f g)   = false
branchFree (bcaseE f g)  = false
branchFree (f ∘l g)      = branchFree f ∧ branchFree g
branchFree (f ⊗l g)      = branchFree f ∧ branchFree g
branchFree (lend b)      = branchFree b
branchFree (blift f)     = branchFree f
branchFree (bfst f)      = branchFree f
branchFree (bsnd f)      = branchFree f
branchFree (bout f)      = branchFree f
{-# CATCHALL #-}
branchFree t             = true

-- a body whose branches are all on its own tail (its left spine of composites, and both arms of a case on
-- it): put at a tail, each arm gets one copy of the return, and nothing else is copied
tailBranchFree : ∀ {Γ E A B} → Tm Γ E A B → Bool
tailBranchFree (f ∘l g)    = tailBranchFree f ∧ branchFree g
tailBranchFree (lcase f g) = tailBranchFree f ∧ tailBranchFree g
{-# CATCHALL #-}
tailBranchFree t           = branchFree t

-- the body's branches allowed: at a tail, on its own tail; elsewhere none
branchOk : ∀ {Γ E A B} → Bool → Tm Γ E A B → Bool
branchOk true  t = tailBranchFree t
branchOk false t = branchFree t

private
  kcC : ∀ {Γ E X g A B} → Bool → (b₀ : Tm Γ One (X ⊗t A) B) (γ : Gd g b₀) → Maybe (Kc (llamωᶜ {E = E} b₀ γ))
  kcC true  b₀ γ = just (kc-c b₀ γ)
  kcC false b₀ γ = nothing

  kcL : ∀ {Γ E X g A B} → Bool → (t : Tm Γ X A B) (γ : Gd g t) → Maybe (Kc (llamω {E = E} t γ))
  kcL true  t γ = just (kc-l t γ)
  kcL false t γ = nothing

  kcB : ∀ {Γ E X Y} {c : Tm Γ One X Y} → Maybe (Kc {Γ} {One} c) → Maybe (Kc (blift {E = E} c))
  kcB (just k) = just (kc-b k)
  kcB nothing  = nothing

-- the closures the rule takes, by cost (the laws hold for every one): never more code or work than the
-- call. (1) A body with a branch is not put in place (`branchFree`): the copies of what follows would
-- double the code at each branch (D799: `float-cmp-order` under `--inline` grew to 8400 lines at six
-- terms, against 1770, and its compile went exponential); its closure is its join point. (2) The
-- borrowing kind is taken at a flat environment only. Called (`levω`), a closure's environment moves into
-- the call, so its body's own calls and copies of it are its last uses; lent to the body instead
-- (`bodyTm`), each copy is a copy (D799: a list in the environment was copied every round,
-- `fold-long-list` quadratic). At a flat environment a copy is free.
-- (3) At a tail (`tl`: what follows the call is a return, `CoreOpt.Lifted.root`), a body whose branches are
-- on its own tail is taken too: each arm gets one copy of the return. A branch inside the body (not on its
-- tail) would copy the rest of the body and the return into its arms, where the closure kept them apart
-- (D799: `mul-wrap`/`monoid-and` under `--inline` grew up to 78% with every branch allowed at a tail).
kcAt : ∀ {Γ E X Y} → Bool → (c : Tm Γ E X Y) → Maybe (Kc c)
kcAt tl (llamωᶜ b₀ γ)        = kcC (branchOk tl b₀) b₀ γ
kcAt tl (llamω {X = X} t γ)  = kcL (flatL X ∧ branchOk tl t) t γ
kcAt tl (blift c)            = kcB (kcAt tl c)
{-# CATCHALL #-}
kcAt tl c                    = nothing

-- ★ the call of a closure built just now, on its environment and the argument
bodyTm : ∀ {Γ E X g A B} {c : Tm Γ E X (Fn many g A B)} → Kc c → Tm Γ E (X ⊗t A) B
bodyTm (kc-c b₀ γ) = blift b₀
bodyTm (kc-l t γ)  = lul ∘l ((drop ⊗l lid) ∘l lend (bsnd t))
bodyTm (kc-b k)    = blift (bodyTm k)

-- the closure side of the operand: a closure built just now, maybe after a chain of composites
-- (`(c ∘ p₁) ∘ p₂ …`, its environment built by `p₂` then `p₁`)
data Cs {Γ : Cx} {E : LTy} : ∀ {S Y} → Tm Γ E S Y → Set where
  cs-0 : ∀ {X Y} {c : Tm Γ E X Y} → Kc c → Cs c
  cs-∘ : ∀ {S S′ Y} {f : Tm Γ E S′ Y} → Cs f → (p : Tm Γ E S S′) → Cs (f ∘l p)

-- the environment's term, so far: the input itself, or a term
data En {Γ : Cx} {E : LTy} : LTy → LTy → Set where
  en-id : ∀ {X} → En X X
  en-tm : ∀ {S X} → Tm Γ E S X → En S X

enTm : ∀ {Γ E S X} → En {Γ} {E} S X → Tm Γ E S X
enTm en-id      = lid
enTm (en-tm t)  = t

-- `p` after the environment so far
enAfter : ∀ {Γ E S₀ S S′} → Tm Γ E S S′ → En {Γ} {E} S₀ S → En {Γ} {E} S₀ S′
enAfter p en-id     = en-tm p
enAfter p (en-tm t) = en-tm (p ∘l t)

-- ★ the call of the closure side, its environment built by `en` from the first input, its argument by `r`
bodyAt : ∀ {Γ E S₀ S S₂ g A B} {f : Tm Γ E S (Fn many g A B)} → Cs f → En {Γ} {E} S₀ S → Tm Γ E S₂ A → Tm Γ E (S₀ ⊗t S₂) B
bodyAt (cs-0 k) en r    = bodyTm k ∘l (enTm en ⊗l r)
bodyAt (cs-∘ c p) en r  = bodyAt c (enAfter p en) r

-- the operand of an owned call: a closure side beside an argument `r`, maybe after plumbing
data Bq {Γ : Cx} {E : LTy} : ∀ {S Y} → Tm Γ E S Y → Set where
  bq-c : ∀ {S₁ S₂ Y A′} {f : Tm Γ E S₁ Y} → Cs f → (r : Tm Γ E S₂ A′) → Bq (f ⊗l r)
  bq-s : ∀ {S S′ Y} {q : Tm Γ E S′ Y} → Bq q → (s : Tm Γ E S S′) → Bq (q ∘l s)

private
  cs0 : ∀ {Γ E X Y} {c : Tm Γ E X Y} → Maybe (Kc c) → Maybe (Cs c)
  cs0 (just k) = just (cs-0 k)
  cs0 nothing  = nothing

  csAfter : ∀ {Γ E S S′ Y} {f : Tm Γ E S′ Y} → Maybe (Cs f) → (p : Tm Γ E S S′) → Maybe (Cs (f ∘l p))
  csAfter (just c) p = just (cs-∘ c p)
  csAfter nothing  p = nothing

  withC : ∀ {Γ E S₁ S₂ Y A′} {f : Tm Γ E S₁ Y} → Maybe (Cs f) → (r : Tm Γ E S₂ A′) → Maybe (Bq (f ⊗l r))
  withC (just c) r = just (bq-c c r)
  withC nothing  r = nothing

  after : ∀ {Γ E S S′ Y} {q : Tm Γ E S′ Y} → Maybe (Bq q) → (s : Tm Γ E S S′) → Maybe (Bq (q ∘l s))
  after (just b) s = just (bq-s b s)
  after nothing  s = nothing

-- the closure side's shape, decided
csAt : ∀ {Γ E S Y} → Bool → (f : Tm Γ E S Y) → Maybe (Cs f)
csAt tl (f ∘l p) = csAfter (csAt tl f) p
{-# CATCHALL #-}
csAt tl c        = cs0 (kcAt tl c)

-- the operand's shape, decided
bqAt : ∀ {Γ E S Y} → Bool → (q : Tm Γ E S Y) → Maybe (Bq q)
bqAt tl (f ⊗l r) = withC (csAt tl f) r
bqAt tl (q ∘l s) = after (bqAt tl q) s
{-# CATCHALL #-}
bqAt tl q        = nothing

-- inside a term (not known to be a tail)
bq? : ∀ {Γ E S Y} (q : Tm Γ E S Y) → Maybe (Bq q)
bq? = bqAt false

-- ★ the call replaced by the body, on the environment and the argument
betaTm : ∀ {Γ E S g A B} {q : Tm Γ E S (Fn many g A B ⊗t A)} → Bq q → Tm Γ E S B
betaTm (bq-c c r) = bodyAt c en-id r
betaTm (bq-s b s) = betaTm b ∘l s

-- the rule at an owned call: the body where the operand is a closure built just now, else the call
evK : ∀ {Γ E S g A B} (q : Tm Γ E S (Fn many g A B ⊗t A)) → Maybe (Bq q) → Tm Γ E S B
evK q (just b) = betaTm b
evK q nothing  = levω ∘l q
