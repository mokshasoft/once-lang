-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.ExpMap — plan 0.159 T4d, the `ana` lever (part A): ★ THE EXPONENTIAL'S ACTION
-- FUSED. A closure that only converts another one's argument and result, `(g^f)`, applied to a closure
-- built just now, is one closure: the functoriality of the exponential with the naturality of curry,
--
--   (g^f) ∘ curry b₀  =  curry (g ∘ b₀ ∘ (id ⊗ f))
--
-- In the core the converting closure is `llamω t γ` whose body `t` is a chain of lifts around one `bev`
-- (a coerced arrow, `blift g ∘ bev ∘ blift f`): its owned form (D493/D497, `ownOf`) is a chain of
-- `o-lift`/`o-pre` around `o-ev` (`Mp`, a view over the certificate, so the shape is read once). The
-- closure it converts is found at its environment (`CoreOpt.KnownClosure.Fd` at the leaf `here`, kind
-- `at-fuse`), and the pair becomes one owning closure over the converted closure's environment:
--
--   llamω t γ ∘l q  ↦  llamωᶜ (kt (mpSub m b₀)) γ′ ∘l p
--
-- where `b₀` is the found closure's call as a body (`fdOne?`, none for a lent fold), `p` what is left of `q` (`fdRest`), and
-- `mpSub` the chain with `b₀` in place of the call (`levω`), as `ownT` spells it. The new body's known
-- tags are taken (`kt`: the conversion's `case` after `b₀`'s injection), and its grade decided again;
-- undecided, the old closure is kept.
--
-- Why: the source's `case (next p) (stop p) b` coerces each arm by a second closure around the first
-- (bench/cata `build`, the `ana` step). `CoreOpt.Lifted.relamω` substitutes into such a closure only
-- over an environment of words (`wordsOnly`), and G5's β rule (`KnownClosure.kcAt`) takes the outer
-- call only at a flat environment; so each round built two closure cells, called one through the other.
-- Fused, there is one cell, then none (G5 takes the fused closure's call).
--
-- Nothing is copied: the found closure's body appears once, in the new closure, and the conversion's
-- terms once. The new closure's owned call moves its environment, as the old outer call moved the inner
-- closure; its lent call copies the environment once, as the old one did through `bev`. The law is
-- `CoreOpt.ExpMapLaws`.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.CoreOpt.ExpMap (fmt : TargetNum) where

open import Data.Maybe using (Maybe; just; nothing)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (gd?)
open import Once.LinCore.CoreOpt.KnownTag fmt using (kt)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Pos; here; Fd; fdRest; fdOne?; enTm)

-- ★ an owned form that is a chain of conversions around the call of the closure it reads
data Mp {Γ : Cx} (g : Gr) (A₀ B₀ : LTy) : ∀ {A B} {t : Tm Γ (Fn many g A₀ B₀) A B} → Own t → Set where
  mp-ev   : Mp g A₀ B₀ (o-ev {g = g} {A₀} {B₀})
  mp-lift : ∀ {A B C} {h : Tm Γ One B C} {t : Tm Γ (Fn many g A₀ B₀) A B} {o : Own t}
          → Mp g A₀ B₀ o → Mp g A₀ B₀ (o-lift {g = h} o)
  mp-pre  : ∀ {A B C} {t : Tm Γ (Fn many g A₀ B₀) B C} {f : Tm Γ One A B} {o : Own t}
          → Mp g A₀ B₀ o → Mp g A₀ B₀ (o-pre {f = f} o)

-- the chain, at whatever environment type the certificate is at (its base fixes it to a closure's)
data MpV {Γ : Cx} : ∀ {X A B} {t : Tm Γ X A B} → Own t → Set where
  mpv : ∀ {g A₀ B₀ A B} {t : Tm Γ (Fn many g A₀ B₀) A B} {o : Own t} → Mp g A₀ B₀ o → MpV o

private
  mpL : ∀ {Γ X A B C} {h : Tm Γ One B C} {t : Tm Γ X A B} {o : Own t} → Maybe (MpV o) → Maybe (MpV (o-lift {g = h} o))
  mpL (just (mpv m)) = just (mpv (mp-lift m))
  mpL nothing        = nothing

  mpP : ∀ {Γ X A B C} {t : Tm Γ X B C} {f : Tm Γ One A B} {o : Own t} → Maybe (MpV o) → Maybe (MpV (o-pre {f = f} o))
  mpP (just (mpv m)) = just (mpv (mp-pre m))
  mpP nothing        = nothing

-- the chain, decided
mp? : ∀ {Γ X A B} {t : Tm Γ X A B} (o : Own t) → Maybe (MpV o)
mp? o-ev       = just (mpv mp-ev)
mp? (o-lift o) = mpL (mp? o)
mp? (o-pre o)  = mpP (mp? o)
{-# CATCHALL #-}
mp? o          = nothing

-- ★ the chain with a body in place of the call (`ownT`'s clauses, `levω` ↦ `b₀`)
mpSub : ∀ {Γ g A₀ B₀ A B Z} {t : Tm Γ (Fn many g A₀ B₀) A B} {o : Own t} → Mp g A₀ B₀ o
      → LTm Γ (Z ⊗t A₀) B₀ → LTm Γ (Z ⊗t A) B
mpSub mp-ev b₀              = b₀
mpSub (mp-lift {h = h} m) b₀ = h ∘l mpSub m b₀
mpSub (mp-pre {f = f} m) b₀  = mpSub m b₀ ∘l (lid ⊗l f)

-- the fused body's evidence decided: the new closure, else the old one
expG : ∀ {Γ E S g Y Z A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S Z) (b : LTm Γ (Z ⊗t A) B)
     → Maybe (Gd g b) → Tm Γ E S (Fn many g A B)
expG t γ q p b (just γ′) = llamωᶜ b γ′ ∘l p
expG t γ q p b nothing   = llamω t γ ∘l q

-- (the fused body's known tags taken, `CoreOpt.KnownTag.kt`)
expB : ∀ {Γ E S g Y Z A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) (p : Tm Γ E S Z) (b : LTm Γ (Z ⊗t A) B)
     → Tm Γ E S (Fn many g A B)
expB {g = g} t γ q p b = expG t γ q p (kt b) (gd? g (kt b))

-- (the found closure's call as a body at none, if it has one: a lent fold's reads its environment, `kc-loopE`)
expO : ∀ {Γ E S g g₀ A₀ B₀ A B Z} (t : Tm Γ (Fn many g₀ A₀ B₀) A B) (γ : Gd g t) {o : Own t} (m : Mp g₀ A₀ B₀ o)
       (q : Tm Γ E S (Fn many g₀ A₀ B₀)) (p : Tm Γ E S Z) → Maybe (LTm Γ (Z ⊗t A₀) B₀) → Tm Γ E S (Fn many g A B)
expO t γ m q p (just b₀) = expB t γ q p (mpSub m b₀)
expO t γ m q p nothing   = llamω t γ ∘l q

-- ★ a converting closure over a closure built just now, fused
expMap : ∀ {Γ E S g Y A B} (t : Tm Γ Y A B) (γ : Gd g t) (q : Tm Γ E S Y) {o : Own t} → Maybe (MpV o)
       → Maybe (Fd q here) → Tm Γ E S (Fn many g A B)
expMap t γ q (just (mpv m)) (just d) = expO t γ m q (enTm (fdRest d)) (fdOne? d)
expMap t γ q (just (mpv m)) nothing  = llamω t γ ∘l q
expMap t γ q nothing        _        = llamω t γ ∘l q
