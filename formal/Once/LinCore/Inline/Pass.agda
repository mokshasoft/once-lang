-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Inline.Pass — plan 0.159, D753: what the inlining pass
-- (`Inline.Defs.pass`) keeps, for EVERY decider.
--
--   * the definitions' names and types, one for one (`Same`; in the
--     table's order, `Inline.Bridged.same-pass`), so the sources' table
--     keeps its keys and grades;
--   * each definition unoptimized (`opt-inl`);
--   * any property of an expression's references (`Refs`), given it of the
--     bodies spliced in (`refs-inl`): a reference either stays or becomes a
--     body that has the property.
--
-- Syntactic only, over the front end's `Refs`; the bridge's facts
-- (`Bridge.Program.Linked.Walk.Bodies`) follow in `Inline.Bridged`.
------------------------------------------------------------------------

module Once.LinCore.Inline.Pass where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Nat using (zero; suc)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String using (String; _==_)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Binary.Pointwise using (Pointwise; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe.Relation.Unary.All as MAll
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Once.Spec.Type using (Ty; Type)
open import Once.Spec.Context using (∅; [])
open import Once.Spec.Name using (CanonicalName)
open import Once.Type.DecEq using (_≟T_)
import Once.Surface.Syntax as SS
open import Once.Denotation.SurfaceRefs using (Refs)
open import Once.Compile.Source using (CompiledSrc; mkCompiledSrc; module CompiledSrc; Src; src; module Src)
open CompiledSrc using (csName; csType; csSrc)
open import Once.LinCore.Inline.Defs
  using (Bodies; inl; atType; pick; find; orClosure; closedOf; inlSrc; nameOf; addBody; inlCs; Decider; pass)
open import Once.SourcePath using (SrcPath)

------------------------------------------------------------------------
-- 1. REFERENCES: a property of them, kept by the step and its fold.
------------------------------------------------------------------------

module RefsKept (Ps : CanonicalName → Type → Set) (Pc Pp : ∀ {m} → String → Ty m → Set) where

  -- the property at an expression's references
  R : ∀ {m n} {Γ : Once.Spec.Context.Ctx m n} {Ψ : Once.Spec.Context.Usage n} {A : Ty m} → SS.Expr Γ Ψ A → Set
  R e = Refs Ps Pc Pp e

  -- …at every body the pass has kept
  BodiesR : Bodies → Set
  BodiesR = All (λ b → R (proj₂ (proj₂ b)))

  find-R : ∀ f (bs : Bodies) → BodiesR bs → MAll.All (λ b → R (proj₂ b)) (find f bs)
  find-at : ∀ f g (b : Σ Type (λ T → SS.Expr {0} ∅ [] T)) (bs : Bodies) (x : Bool) → R (proj₂ b) → BodiesR bs
          → MAll.All (λ b → R (proj₂ b)) (if x then just b else find f bs)
  find-R f []             []        = MAll.nothing
  find-R f ((g , b) ∷ bs) (r ∷ rs) = find-at f g b bs (f == g) r rs
  find-at f g b bs true  r rs = MAll.just r
  find-at f g b bs false r rs = find-R f bs rs

  at-R : ∀ {T A : Type} (d : Dec (T ≡ A)) (e : SS.Expr {0} ∅ [] T) → R e → MAll.All R (atType d e)
  at-R (yes refl) e r = MAll.just r
  at-R (no _)     e r = MAll.nothing

  pick-R : ∀ {m} (A : Ty m) (mb : Maybe (Σ Type (λ T → SS.Expr {0} ∅ [] T))) → MAll.All (λ b → R (proj₂ b)) mb
         → MAll.All R (pick A mb)
  pick-R {zero}  A (just (T , e)) (MAll.just r) = at-R (T ≟T A) e r
  pick-R {zero}  A nothing        _             = MAll.nothing
  pick-R {suc _} A _              _             = MAll.nothing

  or-R : ∀ {m n} {Γ : Once.Spec.Context.Ctx m n} {A : Ty m} (f : String) (mb : Maybe (SS.Expr {m} ∅ [] A))
       → MAll.All R mb → Pc f A → R (orClosure {Γ = Γ} f mb)
  or-R f (just e) (MAll.just r) pc = r
  or-R f nothing  _             pc = pc

  -- ★ THE STEP, at the references: a reference stays, or becomes a body that has the property
  refs-inl : ∀ (bs : Bodies) → BodiesR bs → ∀ {p : SrcPath} {m n Γ Ψ} {A : Ty m} (e : SS.Expr {m} {n} Γ Ψ A) → R e → R (inl bs p e)
  refs-inl bs h (SS.var i)              r       = r
  refs-inl bs h (SS.lam q prf b)        r       = refs-inl bs h b r
  refs-inl bs h (SS.app g a)            (x , y) = refs-inl bs h g x , refs-inl bs h a y
  refs-inl bs h (SS.effApp g a)         (x , y) = refs-inl bs h g x , refs-inl bs h a y
  refs-inl bs h (SS.pair a b)           (x , y) = refs-inl bs h a x , refs-inl bs h b y
  refs-inl bs h (SS.comp' g k)          (x , y) = refs-inl bs h g x , refs-inl bs h k y
  refs-inl bs h (SS.copair' g k)        (x , y) = refs-inl bs h g x , refs-inl bs h k y
  refs-inl bs h (SS.fork' g k)          (x , y) = refs-inl bs h g x , refs-inl bs h k y
  refs-inl bs h (SS.curry' g)           r       = refs-inl bs h g r
  refs-inl bs h (SS.fst' p)             r       = refs-inl bs h p r
  refs-inl bs h (SS.snd' p)             r       = refs-inl bs h p r
  refs-inl bs h (SS.inl' e)             r       = refs-inl bs h e r
  refs-inl bs h (SS.inr' e)             r       = refs-inl bs h e r
  refs-inl bs h (SS.case' s l k)        (x , y , z) = refs-inl bs h s x , refs-inl bs h l y , refs-inl bs h k z
  refs-inl bs h (SS.closed e)           r       = refs-inl bs h e r
  refs-inl bs h SS.unit                 r       = r
  refs-inl bs h (SS.absurd e)           r       = refs-inl bs h e r
  refs-inl bs h (SS.let' e₁ e₂)         (x , y) = refs-inl bs h e₁ x , refs-inl bs h e₂ y
  refs-inl bs h (SS.int z)              r       = r
  refs-inl bs h (SS.float d)            r       = r
  refs-inl bs h (SS.num k o e)          r       = refs-inl bs h e r
  refs-inl bs h (SS.coerce p e)         r       = refs-inl bs h e r
  refs-inl bs h (SS.sigOp s c)          r       = r
  refs-inl bs h (SS.closure {A = A} f)  r       = or-R f (pick A (find f bs)) (pick-R A (find f bs) (find-R f bs h)) r
  refs-inl bs h (SS.poly x T)           r       = r
  refs-inl bs h (SS.lift-morphism m)    r       = r
  refs-inl bs h (SS.morph-app m a)      (x , y) = x , refs-inl bs h a y
  refs-inl bs h (SS.cata w alg)         r       = refs-inl bs h alg r
  refs-inl bs h (SS.ana w coalg)        r       = refs-inl bs h coalg r
  refs-inl bs h (SS.loop round)         r       = refs-inl bs h round r

  -- …at a source
  refs-inlSrc : ∀ (bs : Bodies) → BodiesR bs → ∀ {ty} {p : SrcPath} (s : Src ty) → R (Src.expr s) → R (Src.expr (inlSrc bs p s))
  refs-inlSrc bs h (src δ am opt e) r = refs-inl bs h e r

  -- a source's body, closed, has its source's property
  closed-R : ∀ {ty} (s : Src ty) → R (Src.expr s) → MAll.All R (closedOf s)
  closed-R (src {zero}  {∅} {[]} δ am opt e) r = MAll.just r
  closed-R (src {suc n} δ am opt e)           r = MAll.nothing

  -- …and so the bodies kept, with one more definition
  add-R : ∀ (b : Bool) (f : String) (T : Type) (me : Maybe (SS.Expr {0} ∅ [] T)) (bs : Bodies)
        → MAll.All R me → BodiesR bs → BodiesR (addBody b f (T , me) bs)
  add-R true  f T (just e) bs (MAll.just r) h = r ∷ h
  add-R true  f T nothing  bs _             h = h
  add-R false f T me       bs _             h = h

------------------------------------------------------------------------
-- 2. THE TABLE'S KEYS: names and types, one for one.
------------------------------------------------------------------------

-- two definition lists with the same names and types, in order
Same : List CompiledSrc → List CompiledSrc → Set
Same = Pointwise (λ c c′ → (csName c ≡ csName c′) × (csType c ≡ csType c′))

-- each definition unoptimized, as before
opt-inl : ∀ {ty} (bs : Bodies) {p : SrcPath} (s : Src ty) → Src.opt (inlSrc bs p s) ≡ Src.opt s
opt-inl bs (src δ am opt e) = refl
