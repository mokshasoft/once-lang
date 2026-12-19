-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Total — plan 0.159 imf-cl: A TYPE AT WHICH EVERY VALUE ACTS AT ONCE AS IT SHOULD.
--
-- No pure arrow and no pure stream inside: an effectful arrow is the runner's, an acting stream is forced by
-- a suspension, data is first-order. At such a type every value is in `Bridge.Expr.Now`'s relation
-- (`Now.Total.total-now`), so a named pure function called at such an argument returns at once whatever the
-- argument — what `Translate`'s `imf-cl` claims, and only there.
------------------------------------------------------------------------

module Once.LinCore.Bridge.Expr.Total where

open import Data.Maybe.Base using (Maybe; just; nothing)
import Once.Spec.Grade as G
import Once.Spec.Type as ST
open import Once.Spec.Type using (Ty)

data Total {m} : Ty m → Set where
  t-unit  : Total ST.Unit
  t-void  : Total ST.Void
  t-int   : Total ST.Int
  t-float : Total ST.Float
  t-var   : ∀ {i} → Total (ST.var i)
  t-μ     : ∀ {F} → Total (ST.μ F)
  t-*     : ∀ {A B} → Total A → Total B → Total (A ST.* B)
  t-+     : ∀ {A B} → Total A → Total B → Total (A ST.+ B)
  t-act   : ∀ {A B q} → Total (A ST.⇒[ G.mk-kind q G.act ] B)
  t-eff   : ∀ {A B q} → Total (A ST.⇒[ G.mk-kind q G.eff ] B)
  t-ν     : ∀ {F} → Total (ST.ν F G.actᶠ)

private
  both : ∀ {m} {A B : Ty m} {C : Set} → (Total A → Total B → C) → Maybe (Total A) → Maybe (Total B) → Maybe C
  both k (just a) (just b) = just (k a b)
  both k (just a) nothing  = nothing
  both k nothing  _        = nothing

total? : ∀ {m} (A : Ty m) → Maybe (Total A)
total? ST.Unit                             = just t-unit
total? ST.Void                             = just t-void
total? ST.Int                              = just t-int
total? ST.Float                            = just t-float
total? (ST.var i)                          = just t-var
total? (ST.μ F)                            = just t-μ
total? (A ST.* B)                          = both t-* (total? A) (total? B)
total? (A ST.+ B)                          = both t-+ (total? A) (total? B)
total? (A ST.⇒[ G.mk-kind q G.pure ] B)   = nothing
total? (A ST.⇒[ G.mk-kind q G.act ] B)    = just t-act
total? (A ST.⇒[ G.mk-kind q G.eff ] B)    = just t-eff
total? (ST.ν F G.pureᶠ)                    = nothing
total? (ST.ν F G.actᶠ)                     = just t-ν
