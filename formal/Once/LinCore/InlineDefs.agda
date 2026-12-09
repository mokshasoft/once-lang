-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.InlineDefs — plan 0.159 T1 a (D623, D624), EXPERIMENTAL:
-- a monomorphic definition's reference (`closure f`) replaced by its body
-- as a closed term (`closed e_f`), before the bridge, so the core sees the
-- body (the bridge's β, D522, then runs it in place: no closure, no call).
--
-- Which definitions (D623): one referenced once in the program is always
-- inlined (smaller and faster at once); one referenced more often only when
-- `all` is set (the speed choice; otherwise it stays a direct call, the
-- size choice). Definitions are taken in source order, so a body spliced in
-- has its own references already inlined (a definition only refers to
-- earlier ones). OUTSIDE THE PROOF (`--vcode`): compiler code only.
------------------------------------------------------------------------

module Once.LinCore.InlineDefs where

open import Data.Bool using (Bool; true; false; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
open import Data.Product using (Σ; _×_; _,_)
open import Data.String using (String; _==_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Spec.Type using (Ty; Type)
open import Once.Spec.Context using (∅; [])
open import Once.Type.DecEq using (_≟T_)
open import Once.Spec.Name using (CanonicalName; bare)
import Once.Surface.Syntax as SS
open import Once.Compile.Source using (CompiledSrc; mkCompiledSrc; Src; src)
open CompiledSrc

-- the closed bodies inlined so far, by name
Bodies : Set
Bodies = List (String × Σ Type (λ T → SS.Expr {0} ∅ [] T))

------------------------------------------------------------------------
-- How often each definition is referenced (`closure f`)
------------------------------------------------------------------------

uses : String → ∀ {m n Γ Ψ} {A : Ty m} → SS.Expr {m} {n} Γ Ψ A → ℕ
uses f (SS.var i)              = 0
uses f (SS.lam q prf b)        = uses f b
uses f (SS.app g a)            = uses f g + uses f a
uses f (SS.effApp g a)         = uses f g + uses f a
uses f (SS.pair a b)           = uses f a + uses f b
uses f (SS.comp' g h)          = uses f g + uses f h
uses f (SS.copair' g h)        = uses f g + uses f h
uses f (SS.fork' g h)          = uses f g + uses f h
uses f (SS.curry' g)           = uses f g
uses f (SS.fst' p)             = uses f p
uses f (SS.snd' p)             = uses f p
uses f (SS.inl' e)             = uses f e
uses f (SS.inr' e)             = uses f e
uses f (SS.case' s l r)        = uses f s + uses f l + uses f r
uses f (SS.closed e)           = uses f e
uses f SS.unit                 = 0
uses f (SS.absurd e)           = uses f e
uses f (SS.let' e₁ e₂)         = uses f e₁ + uses f e₂
uses f (SS.int z)              = 0
uses f (SS.float d)            = 0
uses f (SS.num h o e)          = uses f e
uses f (SS.coerce p e)         = uses f e
uses f (SS.sigOp s c)          = 0
uses f (SS.closure s)          = if s == f then 1 else 0
uses f (SS.poly x T)           = 0
uses f (SS.lift-morphism m)    = 0
uses f (SS.morph-app m a)      = uses f a
uses f (SS.cata w alg)         = uses f alg
uses f (SS.ana w coalg)        = uses f coalg
uses f (SS.loop round)         = uses f round

srcUses : String → CompiledSrc → ℕ
srcUses f c = uses f (Src.expr (csSrc c))

usesIn : String → List CompiledSrc → ℕ
usesIn f []       = 0
usesIn f (c ∷ cs) = srcUses f c + usesIn f cs

------------------------------------------------------------------------
-- Replacing references by bodies
------------------------------------------------------------------------

private
  atType : ∀ {T A : Type} → Dec (T ≡ A) → SS.Expr {0} ∅ [] T → Maybe (SS.Expr {0} ∅ [] A)
  atType (yes refl) e = just e
  atType (no _)     e = nothing

  -- a body at the reference's type (only at the top level's types, `m = 0`)
  pick : ∀ {m} (A : Ty m) → Maybe (Σ Type (λ T → SS.Expr {0} ∅ [] T)) → Maybe (SS.Expr {m} ∅ [] A)
  pick {zero}  A (just (T , e)) = atType (T ≟T A) e
  pick {zero}  A nothing        = nothing
  pick {suc _} A _              = nothing

  find : String → Bodies → Maybe (Σ Type (λ T → SS.Expr {0} ∅ [] T))
  find f []                = nothing
  find f ((g , b) ∷ bs)    = if f == g then just b else find f bs

  orClosure : ∀ {m n} {Γ : Once.Spec.Context.Ctx m n} {A : Ty m} → String → Maybe (SS.Expr {m} ∅ [] A) → SS.Expr {m} Γ Once.Spec.Context.zeroUsage A
  orClosure f (just e) = SS.closed e
  orClosure f nothing  = SS.closure f

inl : Bodies → ∀ {m n Γ Ψ} {A : Ty m} → SS.Expr {m} {n} Γ Ψ A → SS.Expr {m} {n} Γ Ψ A
inl bs (SS.var i)              = SS.var i
inl bs (SS.lam q prf b)        = SS.lam q prf (inl bs b)
inl bs (SS.app g a)            = SS.app (inl bs g) (inl bs a)
inl bs (SS.effApp {g = k} g a) = SS.effApp {g = k} (inl bs g) (inl bs a)
inl bs (SS.pair a b)           = SS.pair (inl bs a) (inl bs b)
inl bs (SS.comp' g h)          = SS.comp' (inl bs g) (inl bs h)
inl bs (SS.copair' g h)        = SS.copair' (inl bs g) (inl bs h)
inl bs (SS.fork' g h)          = SS.fork' (inl bs g) (inl bs h)
inl bs (SS.curry' g)           = SS.curry' (inl bs g)
inl bs (SS.fst' p)             = SS.fst' (inl bs p)
inl bs (SS.snd' p)             = SS.snd' (inl bs p)
inl bs (SS.inl' e)             = SS.inl' (inl bs e)
inl bs (SS.inr' e)             = SS.inr' (inl bs e)
inl bs (SS.case' s l r)        = SS.case' (inl bs s) (inl bs l) (inl bs r)
inl bs (SS.closed e)           = SS.closed (inl bs e)
inl bs SS.unit                 = SS.unit
inl bs (SS.absurd e)           = SS.absurd (inl bs e)
inl bs (SS.let' e₁ e₂)         = SS.let' (inl bs e₁) (inl bs e₂)
inl bs (SS.int z)              = SS.int z
inl bs (SS.float d)            = SS.float d
inl bs (SS.num h o e)          = SS.num h o (inl bs e)
inl bs (SS.coerce p e)         = SS.coerce p (inl bs e)
inl bs (SS.sigOp s c)          = SS.sigOp s c
inl bs (SS.closure {A = A} f)  = orClosure f (pick A (find f bs))
inl bs (SS.poly x T)           = SS.poly x T
inl bs (SS.lift-morphism m)    = SS.lift-morphism m
inl bs (SS.morph-app m a)      = SS.morph-app m (inl bs a)
inl bs (SS.cata w alg)         = SS.cata w (inl bs alg)
inl bs (SS.ana w coalg)        = SS.ana w (inl bs coalg)
inl bs (SS.loop round)         = SS.loop (inl bs round)

------------------------------------------------------------------------
-- The pass over a module's definitions (source order)
------------------------------------------------------------------------

private
  -- a definition's body as a closed term (definitions are typed at the empty context)
  closedOf : ∀ {ty} → Src ty → Maybe (SS.Expr {0} ∅ [] ty)
  closedOf (src {zero} {∅} {[]} δ am opt e) = just e
  {-# CATCHALL #-}
  closedOf _ = nothing

  inlSrc : ∀ {ty} → Bodies → Src ty → Src ty
  inlSrc bs (src δ am opt e) = src δ am opt (inl bs e)

  -- a module's own definition has a bare name (`bare f`); a qualified one is never `closure f`'s
  bareOf : List String → String
  bareOf (s ∷ []) = s
  {-# CATCHALL #-}
  bareOf _        = ""

  nameOf : CompiledSrc → String
  nameOf c = bareOf (Once.Spec.Name.CanonicalName.parts (csName c))

  addBody : Bool → String → Σ Type (λ T → Maybe (SS.Expr {0} ∅ [] T)) → Bodies → Bodies
  addBody true  f (T , just e)  bs = (f , (T , e)) ∷ bs
  addBody true  f (T , nothing) bs = bs
  addBody false f _             bs = bs

  go : Bool → List CompiledSrc → Bodies → List CompiledSrc → List CompiledSrc
  go all whole bs []       = []
  go all whole bs (c ∷ cs) =
    let c′ = mkCompiledSrc (csName c) (csType c) (inlSrc bs (csSrc c))
        n  = usesIn (nameOf c) whole
        take = (n ≡ᵇ 1) ∨ all
    in c′ ∷ go all whole (addBody take (nameOf c) (csType c , closedOf (csSrc c′)) bs) cs

-- ★ the pass: `all` the speed choice (every definition inlined), otherwise single uses only
inlineDefs : Bool → List CompiledSrc → List CompiledSrc
inlineDefs all cs = go all cs [] cs
