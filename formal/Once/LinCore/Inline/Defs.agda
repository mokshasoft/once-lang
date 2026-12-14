-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Inline.Defs (was `InlineDefs`, T4b) — plan 0.159 T1 a (D623, D624; sound for every decider, D753: `Inline.Meaning`):
-- a monomorphic definition's reference (`closure f`) replaced by its body
-- as a closed term (`closed e_f`), before the bridge, so the core sees the
-- body (the bridge's β, D522, then runs it in place: no closure, no call).
--
-- Which definitions (D623): one referenced once in the program is always
-- inlined (smaller and faster at once); one referenced more often only when
-- `all` is set (the speed choice; otherwise it stays a direct call, the
-- size choice). Definitions are taken in source order, so a body spliced in
-- has its own references already inlined (a definition only refers to
-- earlier ones).
--
-- D753 (the user, 2026-12-09): INSIDE THE PROOF, over any choice. The pass
-- is `pass d`, a fold of the one step (`closure f` ↦ `closed e_f`) over a
-- DECIDER `d` choosing which definitions to inline; `inlineDefs all` is the
-- pass at the compiler's decider (`choose all`), by definition. The proofs
-- (`LinCore.Inline.*`) are stated for every decider, so the size and speed
-- settings, the single-use rule and any later heuristic are all covered.
------------------------------------------------------------------------

module Once.LinCore.Inline.Defs where

open import Data.Bool using (Bool; true; false; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; zero; suc; _+_; _≡ᵇ_)
import Data.Nat
open import Data.Product using (Σ; _×_; _,_)
open import Data.String using (String; _==_)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Spec.Type using (Ty; Type)
open import Once.Spec.Context using (∅; [])
open import Once.Type.DecEq using (_≟T_)
open import Once.Spec.Name using (CanonicalName; bare)
import Once.Surface.Syntax as SS
open import Once.SourcePath using (SrcPath; at; step; _▸_; f-lam; f-app; f-effApp; f-pair; f-fst; f-snd; f-inl; f-inr; f-case; f-absurd; f-let; f-num; f-liftMorphism; f-morphApp; f-comp; f-copair; f-fork; f-curry; f-cata; f-ana; f-loop)
import Data.String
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

-- PROTOTYPE (0.159, bool L2): a body's size, a call or an operation counted past any small bound
-- (a body no bigger than a call: literals, injections, the structural maps)
big : ℕ
big = 100

weight : ∀ {m n Γ Ψ} {A : Ty m} → SS.Expr {m} {n} Γ Ψ A → ℕ
weight (SS.var i)              = 1
weight (SS.lam q prf b)        = weight b
weight (SS.app g a)            = big
weight (SS.effApp g a)         = big
weight (SS.pair a b)           = suc (weight a + weight b)
weight (SS.comp' g h)          = weight g + weight h
weight (SS.copair' g h)        = suc (weight g + weight h)
weight (SS.fork' g h)          = suc (weight g + weight h)
weight (SS.curry' g)           = weight g
weight (SS.fst' p)             = suc (weight p)
weight (SS.snd' p)             = suc (weight p)
weight (SS.inl' e)             = suc (weight e)
weight (SS.inr' e)             = suc (weight e)
weight (SS.case' s l r)        = big
weight (SS.closed e)           = weight e
weight SS.unit                 = 1
weight (SS.absurd e)           = suc (weight e)
weight (SS.let' e₁ e₂)         = weight e₁ + weight e₂
weight (SS.int z)              = 1
weight (SS.float d)            = 1
weight (SS.num h o e)          = big
weight (SS.coerce p e)         = weight e
weight (SS.sigOp s c)          = big
weight (SS.closure s)          = big
weight (SS.poly x T)           = big
weight (SS.lift-morphism m)    = 1
weight (SS.morph-app m a)      = suc (weight a)
weight (SS.cata w alg)         = big
weight (SS.ana w coalg)        = big
weight (SS.loop round)         = big

small : CompiledSrc → Bool
small c = weight (Src.expr (csSrc c)) Data.Nat.≤ᵇ 4

srcUses : String → CompiledSrc → ℕ
srcUses f c = uses f (Src.expr (csSrc c))

usesIn : String → List CompiledSrc → ℕ
usesIn f []       = 0
usesIn f (c ∷ cs) = srcUses f c + usesIn f cs

------------------------------------------------------------------------
-- Replacing references by bodies
------------------------------------------------------------------------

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

-- (plan 0.159 T3b, D768: the walk carries the node's source path `p` (`Once.SourcePath`): each child
-- one step further, `coerce`/`closed` none; a `cata` takes `p` as its `at`. A spliced body is not
-- walked again: it keeps the path of the definition it came from.)
inl : Bodies → SrcPath → ∀ {m n Γ Ψ} {A : Ty m} → SS.Expr {m} {n} Γ Ψ A → SS.Expr {m} {n} Γ Ψ A
inl bs p (SS.var i)              = SS.var i
inl bs p (SS.lam q prf b)        = SS.lam q prf (inl bs (p ▸ step f-lam 0) b)
inl bs p (SS.app g a)            = SS.app (inl bs (p ▸ step f-app 0) g) (inl bs (p ▸ step f-app 1) a)
inl bs p (SS.effApp {g = k} g a) = SS.effApp {g = k} (inl bs (p ▸ step f-effApp 0) g) (inl bs (p ▸ step f-effApp 1) a)
inl bs p (SS.pair a b)           = SS.pair (inl bs (p ▸ step f-pair 0) a) (inl bs (p ▸ step f-pair 1) b)
inl bs p (SS.comp' g h)          = SS.comp' (inl bs (p ▸ step f-comp 0) g) (inl bs (p ▸ step f-comp 1) h)
inl bs p (SS.copair' g h)        = SS.copair' (inl bs (p ▸ step f-copair 0) g) (inl bs (p ▸ step f-copair 1) h)
inl bs p (SS.fork' g h)          = SS.fork' (inl bs (p ▸ step f-fork 0) g) (inl bs (p ▸ step f-fork 1) h)
inl bs p (SS.curry' g)           = SS.curry' (inl bs (p ▸ step f-curry 0) g)
inl bs p (SS.fst' q)             = SS.fst' (inl bs (p ▸ step f-fst 0) q)
inl bs p (SS.snd' q)             = SS.snd' (inl bs (p ▸ step f-snd 0) q)
inl bs p (SS.inl' e)             = SS.inl' (inl bs (p ▸ step f-inl 0) e)
inl bs p (SS.inr' e)             = SS.inr' (inl bs (p ▸ step f-inr 0) e)
inl bs p (SS.case' s l r)        = SS.case' (inl bs (p ▸ step f-case 0) s) (inl bs (p ▸ step f-case 1) l) (inl bs (p ▸ step f-case 2) r)
inl bs p (SS.closed e)           = SS.closed (inl bs p e)
inl bs p SS.unit                 = SS.unit
inl bs p (SS.absurd e)           = SS.absurd (inl bs (p ▸ step f-absurd 0) e)
inl bs p (SS.let' e₁ e₂)         = SS.let' (inl bs (p ▸ step f-let 0) e₁) (inl bs (p ▸ step f-let 1) e₂)
inl bs p (SS.int z)              = SS.int z
inl bs p (SS.float d)            = SS.float d
inl bs p (SS.num h o e)          = SS.num h o (inl bs (p ▸ step f-num 0) e)
inl bs p (SS.coerce c e)         = SS.coerce c (inl bs p e)
inl bs p (SS.sigOp s c)          = SS.sigOp s c
inl bs p (SS.closure {A = A} f)  = orClosure f (pick A (find f bs))
inl bs p (SS.poly x T)           = SS.poly x T
inl bs p (SS.lift-morphism m)    = SS.lift-morphism m
inl bs p (SS.morph-app m a)      = SS.morph-app m (inl bs (p ▸ step f-morphApp 0) a)
inl bs p (SS.cata w alg)         = SS.cata {at = p} w (inl bs (p ▸ step f-cata 0) alg)
inl bs p (SS.ana w coalg)        = SS.ana w (inl bs (p ▸ step f-ana 0) coalg)
inl bs p (SS.loop round)         = SS.loop (inl bs (p ▸ step f-loop 0) round)

------------------------------------------------------------------------
-- The pass over a module's definitions (source order)
------------------------------------------------------------------------

-- a definition's body as a closed term (definitions are typed at the empty context)
closedOf : ∀ {ty} → Src ty → Maybe (SS.Expr {0} ∅ [] ty)
closedOf (src {zero} {∅} {[]} δ am opt e) = just e
{-# CATCHALL #-}
closedOf _ = nothing

inlSrc : ∀ {ty} → Bodies → SrcPath → Src ty → Src ty
inlSrc bs p (src δ am opt e) = src δ am opt (inl bs p e)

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

-- a definition's root path: its name, qualified parts dot-joined (plan 0.159 T3b)
rootOf : CompiledSrc → SrcPath
rootOf c = at (Data.String.intersperse "." (Once.Spec.Name.CanonicalName.parts (csName c))) []

-- one definition, its references replaced by the bodies chosen so far
inlCs : Bodies → CompiledSrc → CompiledSrc
inlCs bs c = mkCompiledSrc (csName c) (csType c) (inlSrc bs (rootOf c) (csSrc c))

-- ★ which definitions are inlined: ANY choice (D753); one not chosen stays a call
Decider : Set
Decider = CompiledSrc → Bool

-- ★ the pass, at a decider: the definitions in source order, each inlined body kept for the later ones
pass : Decider → Bodies → List CompiledSrc → List CompiledSrc
pass d bs []       = []
pass d bs (c ∷ cs) = inlCs bs c ∷ pass d (addBody (d c) (nameOf c) (csType c , closedOf (csSrc (inlCs bs c))) bs) cs

-- the compiler's decider: single uses always, every definition when `all` (D623's speed choice)
choose : Bool → List CompiledSrc → Decider
choose all whole c = (usesIn (nameOf c) whole ≡ᵇ 1) ∨ small c ∨ all

-- ★ the pass: `all` the speed choice (every definition inlined), otherwise single uses only
inlineDefs : Bool → List CompiledSrc → List CompiledSrc
inlineDefs all cs = pass (choose all cs) [] cs
