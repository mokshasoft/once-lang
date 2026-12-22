-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.KnownClosure — plan 0.159 T4d G5 (D799): ★ AN OWNED CALL OF A CLOSURE BUILT
-- JUST NOW RUNS ITS BODY. The exponential's β law, `ev ∘ (curry b ∘ p ⊗ r) = b ∘ (p ⊗ r)`, at the
-- core's owned call of a many-use closure (`levω`, its last use: the environment moved in, D480):
--
--   levω ∘ ((c ∘ p) ⊗ r)  ↦  body c ∘ (p ⊗ r)        levω ∘ (c ⊗ r)  ↦  body c ∘ (lid ⊗ r)
--
-- where `c` is a closure built just now (`Kc`) and `body c` its call as a term (`bodyTm`):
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
-- ★ A2 (D800): the closure reaches its call through the SMC's structural maps. The operand is a tree of
-- pairs and the closure one of its leaves (`Pos`); the maps (associator, braiding, unitors, ⊗ beside
-- anything, composites, lifted) move a leaf whatever its type (their naturality, `Pl`), so the closure is
-- found at the leaf the call reads (`Fd`: built there, in a composite's head, or moved there from its
-- tail), and the operand rebuilt with the closure's environment at that leaf (`fdRest`), the maps
-- retyped and nothing else changed. The call's head may itself be maps before `levω`, composites and
-- lifts (`Ev`): `blift (blift (levω ∘ assoc))`, the `curry` of a curried call. The G5 forms above are the
-- leaf at the call's own argument pair.
--
-- Nothing is copied and nothing is added: the closure's body appears once, as it did, and the maps once.
-- The law is `CoreOpt.KnownClosureLaws`; the rule is applied at every composite (`CoreOpt.KnownTag.ktC`,
-- before the known-tag rules) and at a definition's tail (`CoreOpt.Lifted.root`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.KnownClosure (fmt : TargetNum) where

open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _,_)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.BoolSwap fmt using (swapV; isSwap)

-- ★ a closure built just now, of either kind. (At any type: `bodyTm` matches it at the call's, where its
-- index is a function type; a view at that type would have to rule out every constructor's index.)
data Kc {Γ : Cx} {E : LTy} : ∀ {X Y} → Tm Γ E X Y → Set where
  kc-c : ∀ {X g A B} (b₀ : Tm Γ One (X ⊗t A) B) (γ : Gd g b₀) → Kc (llamωᶜ {E = E} b₀ γ)
  kc-l : ∀ {X g A B} (t : Tm Γ X A B) (γ : Gd g t) → Kc (llamω {E = E} t γ)
  -- (plan 0.159 M-Acc prototype, `CoreOpt.AccLoop`: a term whose value is a closure, with its call as an
  -- owned body: a fold into an exponential, its call a loop)
  kc-loop : ∀ {X g A B} (c : Tm Γ E X (Fn many g A B)) (b : LTm Γ (X ⊗t A) B) → Kc c
  -- (plan 0.159 arm 3, foldl) the same, its call's body at the term's environment: a LENT fold's (the list in the
  -- environment), so it has no body at none (`kcOne?`)
  kc-loopE : ∀ {X g A B} (c : Tm Γ E X (Fn many g A B)) (b : Tm Γ E (X ⊗t A) B) → Kc c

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
branchFree (lcase f g)   = isSwap (swapV f g)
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

-- ★ where the closure's body goes: in place of a call (what follows the call copied into its branches), at
-- a definition's tail (what follows is a return), or fused into another closure's body (`CoreOpt.ExpMap`:
-- the body appears once, as it did, and nothing follows it but that closure's own return)
data At : Set where
  at-call at-tail at-fuse at-acc : At

-- the body's branches allowed: at a tail, on its own tail; fused, all; elsewhere none
branchOk : ∀ {Γ E A B} → At → Tm Γ E A B → Bool
branchOk at-call t = branchFree t
branchOk at-tail t = tailBranchFree t
branchOk at-fuse t = true
branchOk at-acc t  = true

-- the borrowing kind's environment: flat, but for an arm of an accumulator loop (`CoreOpt.AccLoop`), whose
-- lent body is the arm's own call
flatOk : At → LTy → Bool
flatOk at-call X = flatL X
flatOk at-tail X = flatL X
flatOk at-fuse X = flatL X
flatOk at-acc X  = true

kcC : ∀ {Γ E X g A B} → Bool → (b₀ : Tm Γ One (X ⊗t A) B) (γ : Gd g b₀) → Maybe (Kc (llamωᶜ {E = E} b₀ γ))
kcC true  b₀ γ = just (kc-c b₀ γ)
kcC false b₀ γ = nothing

kcL : ∀ {Γ E X g A B} → Bool → (t : Tm Γ X A B) (γ : Gd g t) → Maybe (Kc (llamω {E = E} t γ))
kcL true  t γ = just (kc-l t γ)
kcL false t γ = nothing

-- the closures the rule takes, by cost (the laws hold for every one): never more code or work than the
-- call. (1) A body with a branch is not put in place (`branchFree`): the copies of what follows would
-- double the code at each branch (D799: `float-cmp-order` under `--inline` grew to 8400 lines at six
-- terms, against 1770, and its compile went exponential); its closure is its join point. (2) The
-- borrowing kind is taken at a flat environment only. Called (`levω`), a closure's environment moves into
-- the call, so its body's own calls and copies of it are its last uses; lent to the body instead
-- (`bodyTm`), each copy is a copy (D799: a list in the environment was copied every round,
-- `fold-long-list` quadratic). At a flat environment a copy is free.
-- (3) At a tail (`at-tail`: what follows the call is a return, `CoreOpt.Lifted.root`), a body whose branches are
-- on its own tail is taken too: each arm gets one copy of the return. A branch inside the body (not on its
-- tail) would copy the rest of the body and the return into its arms, where the closure kept them apart
-- (D799: `mul-wrap`/`monoid-and` under `--inline` grew up to 78% with every branch allowed at a tail).
-- (4) Fused into another closure (`at-fuse`), the body is not copied, so any branch is taken; the borrowing
-- kind still only at a flat environment (its lent body's copies are copies, as at (2)).
kcAt : ∀ {Γ E X Y} → At → (c : Tm Γ E X Y) → Maybe (Kc c)
kcAt tl (llamωᶜ b₀ γ)        = kcC (branchOk tl b₀) b₀ γ
kcAt tl (llamω {X = X} t γ)  = kcL (flatOk tl X ∧ branchOk tl t) t γ
{-# CATCHALL #-}
kcAt tl c                    = nothing

-- ★ the call of a closure built just now, on its environment and the argument
bodyTm : ∀ {Γ E X g A B} {c : Tm Γ E X (Fn many g A B)} → Kc c → Tm Γ E (X ⊗t A) B
bodyTm (kc-c b₀ γ) = blift b₀
bodyTm (kc-l t γ)  = lul ∘l ((drop ⊗l lid) ∘l lend (bsnd t))
bodyTm (kc-loop c b) = blift b
bodyTm (kc-loopE c b) = b

-- the environment's term, so far: the input itself, or a term
data En {Γ : Cx} {E : LTy} : LTy → LTy → Set where
  en-id : ∀ {X} → En X X
  en-tm : ∀ {S X} → Tm Γ E S X → En S X

enTm : ∀ {Γ E S X} → En {Γ} {E} S X → Tm Γ E S X
enTm en-id      = lid
enTm (en-tm t)  = t

-- `p` before the environment so far
enAfter : ∀ {Γ E S₀ S S′} → Tm Γ E S₀ S → En {Γ} {E} S S′ → En {Γ} {E} S₀ S′
enAfter p en-id     = en-tm p
enAfter p (en-tm t) = en-tm (t ∘l p)

-- lifted
enB : ∀ {Γ E S X} → En {Γ} {One} S X → En {Γ} {E} S X
enB en-id     = en-id
enB (en-tm t) = en-tm (blift t)

------------------------------------------------------------------------
-- ★ A2: where the closure is. The operand of a call is a tree of pairs; the closure is a leaf of it
-- (`Pos`), moved there by the SMC's structural maps, which move a leaf whatever its type (their
-- naturality: `Pl`). So the closure is found at its leaf (`Fd`) and the operand rebuilt with its
-- environment there instead (`put`): the structural maps at the new type, nothing else changed.
------------------------------------------------------------------------

-- a leaf of a tree of pairs: a `Y` inside `T`
data Pos : LTy → LTy → Set where
  here : ∀ {Y} → Pos Y Y
  pl   : ∀ {A B Y} → Pos A Y → Pos (A ⊗t B) Y
  pr   : ∀ {A B Y} → Pos B Y → Pos (A ⊗t B) Y

-- `T` with the leaf's type replaced by `X`
put : ∀ {T Y} → Pos T Y → LTy → LTy
put here X           = X
put (pl {B = B} π) X = put π X ⊗t B
put (pr {A = A} π) X = A ⊗t put π X

-- ★ a structural map moves a leaf, whatever its type: the leaf at `π` of `w`'s output is the one at
-- `π₀` of its input. The SMC's maps, ⊗ beside anything, composites, lifted.
data Pl {Γ : Cx} {E : LTy} : ∀ {T U Y} → Tm Γ E T U → Pos U Y → Pos T Y → Set where
  pl-id  : ∀ {T Y} {π : Pos T Y} → Pl (lid {A = T}) π π
  pl-∘   : ∀ {T U V Y} {f : Tm Γ E U V} {g : Tm Γ E T U} {π : Pos V Y} {π₁ : Pos U Y} {π₀ : Pos T Y}
         → Pl f π π₁ → Pl g π₁ π₀ → Pl (f ∘l g) π π₀
  pl-⊗l  : ∀ {A B C D Y} {f : Tm Γ E A B} {π : Pos B Y} {π₀ : Pos A Y} → Pl f π π₀ → (g : Tm Γ E C D)
         → Pl (f ⊗l g) (pl π) (pl π₀)
  pl-⊗r  : ∀ {A B C D Y} {g : Tm Γ E C D} {π : Pos D Y} {π₀ : Pos C Y} (f : Tm Γ E A B) → Pl g π π₀
         → Pl (f ⊗l g) (pr π) (pr π₀)
  pl-a₁  : ∀ {A B C Y} {π : Pos A Y} → Pl (lassoc {A = A} {B} {C}) (pl π) (pl (pl π))
  pl-a₂  : ∀ {A B C Y} {π : Pos B Y} → Pl (lassoc {A = A} {B} {C}) (pr (pl π)) (pl (pr π))
  pl-a₃  : ∀ {A B C Y} {π : Pos C Y} → Pl (lassoc {A = A} {B} {C}) (pr (pr π)) (pr π)
  pl-a⁻₁ : ∀ {A B C Y} {π : Pos A Y} → Pl (lassoc⁻ {A = A} {B} {C}) (pl (pl π)) (pl π)
  pl-a⁻₂ : ∀ {A B C Y} {π : Pos B Y} → Pl (lassoc⁻ {A = A} {B} {C}) (pl (pr π)) (pr (pl π))
  pl-a⁻₃ : ∀ {A B C Y} {π : Pos C Y} → Pl (lassoc⁻ {A = A} {B} {C}) (pr π) (pr (pr π))
  pl-sl  : ∀ {A B Y} {π : Pos B Y} → Pl (lswap {A = A} {B}) (pl π) (pr π)
  pl-sr  : ∀ {A B Y} {π : Pos A Y} → Pl (lswap {A = A} {B}) (pr π) (pl π)
  pl-ρ   : ∀ {A Y} {π : Pos A Y} → Pl (ρl {A = A}) π (pl π)
  pl-ρ⁻  : ∀ {A Y} {π : Pos A Y} → Pl (ρl⁻ {A = A}) (pl π) π
  pl-λ   : ∀ {A Y} {π : Pos A Y} → Pl (lul {A = A}) π (pr π)
  pl-λ⁻  : ∀ {A Y} {π : Pos A Y} → Pl (lul⁻ {A = A}) (pr π) π
  pl-b   : ∀ {T U Y} {f : Tm Γ One T U} {π : Pos U Y} {π₀ : Pos T Y} → Pl {Γ} {One} f π π₀ → Pl (blift {E = E} f) π π₀

-- the map at the leaf's new type
plTm : ∀ {Γ E T U Y} {w : Tm Γ E T U} {π : Pos U Y} {π₀ : Pos T Y} → Pl w π π₀ → (X : LTy) → Tm Γ E (put π₀ X) (put π X)
plTm pl-id X        = lid
plTm (pl-∘ p p′) X  = plTm p X ∘l plTm p′ X
plTm (pl-⊗l p g) X  = plTm p X ⊗l g
plTm (pl-⊗r f p) X  = f ⊗l plTm p X
plTm pl-a₁ X        = lassoc
plTm pl-a₂ X        = lassoc
plTm pl-a₃ X        = lassoc
plTm pl-a⁻₁ X       = lassoc⁻
plTm pl-a⁻₂ X       = lassoc⁻
plTm pl-a⁻₃ X       = lassoc⁻
plTm pl-sl X        = lswap
plTm pl-sr X        = lswap
plTm pl-ρ X         = ρl
plTm pl-ρ⁻ X        = ρl⁻
plTm pl-λ X         = lul
plTm pl-λ⁻ X        = lul⁻
plTm (pl-b p) X     = blift (plTm p X)

-- a leaf moved back through a structural map, decided
PlAt : ∀ {Γ E T U Y} → Tm Γ E T U → Pos U Y → Set
PlAt {T = T} {Y = Y} w π = Σ (Pos T Y) (Pl w π)

private
  plC : ∀ {Γ E T U V Y} {f : Tm Γ E U V} {π : Pos V Y} {π₁ : Pos U Y} → Pl f π π₁ → (g : Tm Γ E T U)
      → Maybe (PlAt g π₁) → Maybe (PlAt (f ∘l g) π)
  plC p g (just (π₀ , p′)) = just (π₀ , pl-∘ p p′)
  plC p g nothing          = nothing

  plL : ∀ {Γ E A B C D Y} {f : Tm Γ E A B} {π : Pos B Y} → Maybe (PlAt f π) → (g : Tm Γ E C D) → Maybe (PlAt (f ⊗l g) (pl π))
  plL (just (π₀ , p)) g = just (pl π₀ , pl-⊗l p g)
  plL nothing         g = nothing

  plR : ∀ {Γ E A B C D Y} {g : Tm Γ E C D} {π : Pos D Y} (f : Tm Γ E A B) → Maybe (PlAt g π) → Maybe (PlAt (f ⊗l g) (pr π))
  plR f (just (π₀ , p)) = just (pr π₀ , pl-⊗r f p)
  plR f nothing         = nothing

  plB : ∀ {Γ E T U Y} {f : Tm Γ One T U} {π : Pos U Y} → Maybe (PlAt {Γ} {One} f π) → Maybe (PlAt (blift {E = E} f) π)
  plB (just (π₀ , p)) = just (π₀ , pl-b p)
  plB nothing         = nothing

pl? : ∀ {Γ E T U Y} (w : Tm Γ E T U) (π : Pos U Y) → Maybe (PlAt w π)
plComp : ∀ {Γ E T U V Y} (f : Tm Γ E U V) (g : Tm Γ E T U) {π : Pos V Y} → Maybe (PlAt f π) → Maybe (PlAt (f ∘l g) π)
plComp f g (just (π₁ , p)) = plC p g (pl? g π₁)
plComp f g nothing         = nothing
pl? lid π                  = just (π , pl-id)
pl? (f ∘l g) π             = plComp f g (pl? f π)
pl? (f ⊗l g) (pl π)        = plL (pl? f π) g
pl? (f ⊗l g) (pr π)        = plR f (pl? g π)
pl? lassoc (pl π)          = just (pl (pl π) , pl-a₁)
pl? lassoc (pr (pl π))     = just (pl (pr π) , pl-a₂)
pl? lassoc (pr (pr π))     = just (pr π , pl-a₃)
pl? lassoc⁻ (pl (pl π))    = just (pl π , pl-a⁻₁)
pl? lassoc⁻ (pl (pr π))    = just (pr (pl π) , pl-a⁻₂)
pl? lassoc⁻ (pr π)         = just (pr (pr π) , pl-a⁻₃)
pl? lswap (pl π)           = just (pr π , pl-sl)
pl? lswap (pr π)           = just (pl π , pl-sr)
pl? ρl π                   = just (pl π , pl-ρ)
pl? ρl⁻ (pl π)             = just (π , pl-ρ⁻)
pl? lul π                  = just (pr π , pl-λ)
pl? lul⁻ (pr π)            = just (π , pl-λ⁻)
pl? (blift f) π            = plB (pl? f π)
{-# CATCHALL #-}
pl? w π                    = nothing

-- ★ the closure at a leaf of the operand: built just now there, maybe after composites, moved by
-- structural maps, beside anything, lifted
data Fd {Γ : Cx} {E : LTy} : ∀ {S T Y} → Tm Γ E S T → Pos T Y → Set where
  fd-k : ∀ {X Y} {c : Tm Γ E X Y} → Kc c → Fd c here
  fd-f : ∀ {S U T Y} {f : Tm Γ E U T} {π : Pos T Y} → Fd f π → (g : Tm Γ E S U) → Fd (f ∘l g) π
  fd-g : ∀ {S U T Y} {f : Tm Γ E U T} {g : Tm Γ E S U} {π : Pos T Y} {π₀ : Pos U Y} → Pl f π π₀ → Fd g π₀ → Fd (f ∘l g) π
  fd-l : ∀ {A B C D Y} {f : Tm Γ E A B} {π : Pos B Y} → Fd f π → (g : Tm Γ E C D) → Fd (f ⊗l g) (pl π)
  fd-r : ∀ {A B C D Y} {g : Tm Γ E C D} {π : Pos D Y} (f : Tm Γ E A B) → Fd g π → Fd (f ⊗l g) (pr π)
  fd-b : ∀ {S T Y} {q : Tm Γ One S T} {π : Pos T Y} → Fd {Γ} {One} q π → Fd (blift {E = E} q) π

-- the closure's environment type
fdX : ∀ {Γ E S T Y} {q : Tm Γ E S T} {π : Pos T Y} → Fd q π → LTy
fdX (fd-k {X = X} k) = X
fdX (fd-f d g)       = fdX d
fdX (fd-g p d)       = fdX d
fdX (fd-l d g)       = fdX d
fdX (fd-r f d)       = fdX d
fdX (fd-b d)         = fdX d

-- ★ what is left of the operand: the closure's environment at its leaf
fdRest : ∀ {Γ E S T Y} {q : Tm Γ E S T} {π : Pos T Y} (d : Fd q π) → En {Γ} {E} S (put π (fdX d))
fdRest (fd-k k)   = en-id
fdRest (fd-f d g) = enAfter g (fdRest d)
fdRest (fd-g p d) = en-tm (plTm p (fdX d) ∘l enTm (fdRest d))
fdRest (fd-l d g) = en-tm (enTm (fdRest d) ⊗l g)
fdRest (fd-r f d) = en-tm (f ⊗l enTm (fdRest d))
fdRest (fd-b d)   = enB (fdRest d)

-- ★ the closure's call, on its environment and the argument
fdBody : ∀ {Γ E S T g A B} {q : Tm Γ E S T} {π : Pos T (Fn many g A B)} (d : Fd q π) → Tm Γ E (fdX d ⊗t A) B
fdBody (fd-k k)   = bodyTm k
fdBody (fd-f d g) = fdBody d
fdBody (fd-g p d) = fdBody d
fdBody (fd-l d g) = fdBody d
fdBody (fd-r f d) = fdBody d
fdBody (fd-b d)   = blift (fdBody d)

-- ★ the same call as a closure's own body, at no environment (`CoreOpt.ExpMap` fuses it into another
-- closure): the owning kind's body itself; the borrowing kind's environment lent to its body, then dropped
-- (none for a call whose body reads the environment, `kc-loopE`)
kcOne? : ∀ {Γ E X g A B} {c : Tm Γ E X (Fn many g A B)} → Kc c → Maybe (LTm Γ (X ⊗t A) B)
kcOne? (kc-c b₀ γ) = just b₀
kcOne? (kc-l t γ)  = just (lul ∘l ((drop ⊗l lid) ∘l lend (bsnd t)))
kcOne? (kc-loop c b) = just b
kcOne? (kc-loopE c b) = nothing

fdOne? : ∀ {Γ E S T g A B} {q : Tm Γ E S T} {π : Pos T (Fn many g A B)} (d : Fd q π) → Maybe (LTm Γ (fdX d ⊗t A) B)
fdOne? (fd-k k)   = kcOne? k
fdOne? (fd-f d g) = fdOne? d
fdOne? (fd-g p d) = fdOne? d
fdOne? (fd-l d g) = fdOne? d
fdOne? (fd-r f d) = fdOne? d
fdOne? (fd-b d)   = fdOne? d

fdK : ∀ {Γ E X Y} {c : Tm Γ E X Y} → Maybe (Kc c) → Maybe (Fd c here)
fdK (just k) = just (fd-k k)
fdK nothing  = nothing

fdF : ∀ {Γ E S U T Y} {f : Tm Γ E U T} {π : Pos T Y} → Maybe (Fd f π) → (g : Tm Γ E S U) → Maybe (Fd (f ∘l g) π)
fdF (just d) g = just (fd-f d g)
fdF nothing  g = nothing

fdG : ∀ {Γ E S U T Y} {f : Tm Γ E U T} {g : Tm Γ E S U} {π : Pos T Y} {π₀ : Pos U Y} → Pl f π π₀ → Maybe (Fd g π₀)
    → Maybe (Fd (f ∘l g) π)
fdG p (just d) = just (fd-g p d)
fdG p nothing  = nothing

fdL : ∀ {Γ E A B C D Y} {f : Tm Γ E A B} {π : Pos B Y} → Maybe (Fd f π) → (g : Tm Γ E C D) → Maybe (Fd (f ⊗l g) (pl π))
fdL (just d) g = just (fd-l d g)
fdL nothing  g = nothing

fdR : ∀ {Γ E A B C D Y} {g : Tm Γ E C D} {π : Pos D Y} (f : Tm Γ E A B) → Maybe (Fd g π) → Maybe (Fd (f ⊗l g) (pr π))
fdR f (just d) = just (fd-r f d)
fdR f nothing  = nothing

fdB : ∀ {Γ E S T Y} {q : Tm Γ One S T} {π : Pos T Y} → Maybe (Fd {Γ} {One} q π) → Maybe (Fd (blift {E = E} q) π)
fdB (just d) = just (fd-b d)
fdB nothing  = nothing

-- the first found
orM : ∀ {A : Set} → Maybe A → Maybe A → Maybe A
orM (just a) m = just a
orM nothing  m = m

-- the closures a search takes at a leaf (`kcAt tl`, or more: `CoreOpt.AccLoop`)
Leaf : Cx → Set
Leaf Γ = ∀ {E X Y} (c : Tm Γ E X Y) → Maybe (Kc c)

-- the closure at a leaf, decided (`lf` the leaves taken): built there, else in a composite's head, else
-- moved there by its head from its tail
fdW? : ∀ {Γ E S T Y} → Leaf Γ → (q : Tm Γ E S T) (π : Pos T Y) → Maybe (Fd q π)
fdS : ∀ {Γ E S T Y} → Leaf Γ → (q : Tm Γ E S T) (π : Pos T Y) → Maybe (Fd q π)
fdM : ∀ {Γ E S U T Y} → Leaf Γ → {f : Tm Γ E U T} (g : Tm Γ E S U) {π : Pos T Y} → Maybe (PlAt f π) → Maybe (Fd (f ∘l g) π)
fdM lf g (just (π₀ , p)) = fdG p (fdW? lf g π₀)
fdM lf g nothing         = nothing
fdW? lf q here    = orM (fdK (lf q)) (fdS lf q here)
fdW? lf q (pl π)  = fdS lf q (pl π)
fdW? lf q (pr π)  = fdS lf q (pr π)
fdS lf (f ∘l g) π       = orM (fdF (fdW? lf f π) g) (fdM lf g (pl? f π))
fdS lf (f ⊗l g) (pl π)  = fdL (fdW? lf f π) g
fdS lf (f ⊗l g) (pr π)  = fdR f (fdW? lf g π)
fdS lf (blift q) π      = fdB (fdW? lf q π)
{-# CATCHALL #-}
fdS lf q π              = nothing

-- (`tl` as `kcAt`'s)
fd? : ∀ {Γ E S T Y} → At → (q : Tm Γ E S T) (π : Pos T Y) → Maybe (Fd q π)
fd? tl q π = fdW? (λ c → kcAt tl c) q π

------------------------------------------------------------------------
-- ★ The call: an owned call at a composite's head, maybe after structural maps and composites, maybe
-- lifted; its operand's closure found at the function's leaf
------------------------------------------------------------------------

-- the level a head is at: the composite's own, or lifted from none
data Lv : LTy → LTy → Set where
  lv-id  : ∀ {E} → Lv E E
  lv-one : ∀ {E} → Lv One E

atLv : ∀ {Γ E′ E A B} → Lv E′ E → Tm Γ E′ A B → Tm Γ E A B
atLv lv-id t  = t
atLv lv-one t = blift t

data Ev {Γ : Cx} {E : LTy} : ∀ {E′ S B C} → Lv E′ E → Tm Γ E′ B C → Tm Γ E S B → Set where
  ev-0 : ∀ {E′ S g A B} {lv : Lv E′ E} {q : Tm Γ E S (Fn many g A B ⊗t A)} → Fd q (pl here)
       → Ev lv (levω {g = g} {A} {B} {E′}) q
  ev-∘ : ∀ {E′ S U B C} {lv : Lv E′ E} {f : Tm Γ E′ U C} {w : Tm Γ E′ B U} {q : Tm Γ E S B}
       → Ev lv f (atLv lv w ∘l q) → Ev lv (f ∘l w) q
  ev-b : ∀ {E′ S B C} {lv : Lv E′ E} {f : Tm Γ One B C} {q : Tm Γ E S B} → Ev lv-one f q → Ev lv (blift {E = E′} f) q

-- ★ the call replaced by the closure's body, on its environment and the argument
betaE : ∀ {Γ E E′ S B C} {lv : Lv E′ E} {f : Tm Γ E′ B C} {q : Tm Γ E S B} → Ev lv f q → Tm Γ E S C
betaE (ev-0 d) = fdBody d ∘l enTm (fdRest d)
betaE (ev-∘ v) = betaE v
betaE (ev-b v) = betaE v

ev0 : ∀ {Γ E E′ S g A B} {lv : Lv E′ E} {q : Tm Γ E S (Fn many g A B ⊗t A)} → Maybe (Fd q (pl here))
    → Maybe (Ev lv (levω {g = g} {A} {B} {E′}) q)
ev0 (just d) = just (ev-0 d)
ev0 nothing  = nothing

ev∘ : ∀ {Γ E E′ S U B C} {lv : Lv E′ E} {f : Tm Γ E′ U C} {w : Tm Γ E′ B U} {q : Tm Γ E S B}
    → Maybe (Ev lv f (atLv lv w ∘l q)) → Maybe (Ev lv (f ∘l w) q)
ev∘ (just v) = just (ev-∘ v)
ev∘ nothing  = nothing

evB : ∀ {Γ E E′ S B C} {lv : Lv E′ E} {f : Tm Γ One B C} {q : Tm Γ E S B} → Maybe (Ev lv-one f q)
    → Maybe (Ev lv (blift {E = E′} f) q)
evB (just v) = just (ev-b v)
evB nothing  = nothing

-- the call's shape, decided (`lf` the leaves taken)
evW : ∀ {Γ E E′ S B C} → Leaf Γ → (lv : Lv E′ E) (f : Tm Γ E′ B C) (q : Tm Γ E S B) → Maybe (Ev lv f q)
evW lf lv levω q       = ev0 (fdW? lf q (pl here))
evW lf lv (f ∘l w) q   = ev∘ (evW lf lv f (atLv lv w ∘l q))
evW lf lv (blift f) q  = evB (evW lf lv-one f q)
{-# CATCHALL #-}
evW lf lv f q          = nothing

-- (`tl`: `at-call`, or `at-tail` at a definition's tail, `CoreOpt.Lifted.root`)
evAt : ∀ {Γ E E′ S B C} → At → (lv : Lv E′ E) (f : Tm Γ E′ B C) (q : Tm Γ E S B) → Maybe (Ev lv f q)
evAt tl lv f q = evW (λ c → kcAt tl c) lv f q
