-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Inline.Bridged — plan 0.159, D753: THE BRIDGE'S FACTS AT
-- THE INLINED SOURCES, for every decider.
--
-- `--vcode` hands the bridge `Inline.Defs.inlineDefs all srcs`, the pass at
-- the compiler's decider (`Emit.srcsAtᵛ`). The pass keeps every name, type
-- and order (`Inline.Pass.Same`), each body unoptimized, and each reference
-- either as it was or as a body defined before it (`RefsKept.refs-inl`). So
-- the walk's facts (`Bridge.Program.Linked.Walk.Bodies`: references resolved at their
-- type in the definitions before, `TypeIn`, D753 amended; FFI declared) hold of the inlined list,
-- and the bridge's (`Bridge.Program.Build.Bridged`: `GradedBodies`, `SrcsDecl`,
-- `MainGraded`) follow from them as from the original's
-- (`Bridge.Program.Linked.Prog.bodies-graded`, `graded`).
--
-- The table it is stated over is the inlined sources' own (`tbl-eq = refl`);
-- relating that table's meaning to master's is the pass's meaning obligation.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.Inline.Bridged (fmt : TargetNum) where

open import Data.Bool using (false)
open import Data.Nat using (zero; suc)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.Unit using (tt)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Binary.Pointwise using ([]; _∷_)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; cong; trans; subst₂; sym)
open import Once.Spec.Type using (Type)
open import Once.Spec.Name using (CanonicalName; bare)
open import Once.Contract using (ISig)
open import Once.Module using (moduleSig)
open import Once.Compile.Source using (CompiledSrc; module CompiledSrc; module Src)
open CompiledSrc using (csName; csType; csSrc)
open import Once.Adequacy.ElaborateLinked using (DeclIn; Refs-map)
import Once.Surface.Syntax
import Once.LinCore.Inline.Defs
open import Once.LinCore.Inline.Defs using (Decider; pass; inlCs; nameOf; closedOf; addBody; rootOf)
open import Once.LinCore.Inline.Pass using (Same; module RefsKept; opt-inl)
import Once.LinCore.Bridge.Program.Build
module ET = Once.LinCore.Bridge.Program.Build fmt using (Bridged; dcGr; exprTable; srcOrder; tblOf; module ETProg)
open import Once.LinCore.Bridge.Program.Build fmt using (TypeIn; NamesOK)
open import Once.LinCore.Bridge.Program.Linked fmt using (type-there; module Walk; module Prog; graded; main-graded; found; main-found; ExprProgram)

------------------------------------------------------------------------
-- 1. THE KEYS, in the table's order.
------------------------------------------------------------------------

-- ★ the pass keeps the names and types, for every decider
same-pass : ∀ (d : Decider) (bs : Once.LinCore.Inline.Defs.Bodies) (cs : List CompiledSrc) {acc accᵢ} → Same acc accᵢ
          → Same (ET.srcOrder cs acc) (ET.srcOrder (pass d bs cs) accᵢ)
same-pass d bs []       s = s
same-pass d bs (c ∷ cs) s = same-pass d _ cs ((refl , refl) ∷ s)

-- a property of a definition's name and type is kept along `Same`
any-same : ∀ (P : CanonicalName → Type → Set) {xs ys} → Same xs ys
         → Any (λ c → P (csName c) (csType c)) xs → Any (λ c → P (csName c) (csType c)) ys
any-same P ((n , t) ∷ s) (here p)  = here (subst₂ P n t p)
any-same P (_ ∷ s)       (there a) = there (any-same P s a)

-- a reference at its definition's type stays one
type-same : ∀ {xs ys} → Same xs ys → ∀ {m} {x} {A : Once.Spec.Type.Ty m} → TypeIn xs x A → TypeIn ys x A
type-same s {zero}  {x} {A} t = any-same (λ n T → (n ≡ bare x) × (T ≡ A)) s t
type-same s {suc m} ()

private
  apart-same : ∀ {n n′ : CanonicalName} {xs ys} → n ≡ n′ → Same xs ys
             → All.All (λ c′ → n ≢ csName c′) xs → All.All (λ c′ → n′ ≢ csName c′) ys
  apart-same e []             All.[]         = All.[]
  apart-same e ((m , _) ∷ s) (ne All.∷ nes) = (λ q → ne (trans e (trans q (sym m)))) All.∷ apart-same e s nes

-- …and distinct names stay distinct
names-same : ∀ {xs ys} → Same xs ys → NamesOK xs → NamesOK ys
names-same []             []         = []
names-same ((n , _) ∷ s) (a ∷ nd) = apart-same n s a ∷ names-same s nd

------------------------------------------------------------------------
-- 2. THE WALK'S FACTS: each definition unoptimized, its references resolved
-- at their grade in the definitions before it, its FFI declared.
------------------------------------------------------------------------

module Walked (σ : ISig) (d : Decider) where
  open Walk σ using (Bodies)

  -- the references' property over the definitions `pre` (the table before one)
  module K (pre : List CompiledSrc) = RefsKept (DeclIn σ) (λ {m} → TypeIn pre {m}) (λ {m} → TypeIn pre {m}) using (BodiesR; R; add-R; closed-R; refs-inlSrc)

  -- one more definition before
  weaken : ∀ {c pre m n Γ Ψ} {A : Once.Spec.Type.Ty m} (e : Once.Surface.Syntax.Expr {m} {n} Γ Ψ A) → K.R pre e → K.R (c ∷ pre) e
  weaken {c} {pre} e r =
    Refs-map {Ps = DeclIn σ} {Ps′ = DeclIn σ} {Pc = TypeIn pre} {Pp = TypeIn pre} {Pc′ = TypeIn (c ∷ pre)} {Pp′ = TypeIn (c ∷ pre)}
             (λ x → x) (λ {A} {x} t → type-there {c} {pre} {x = x} {A = A} t) (λ {A} {x} t → type-there {c} {pre} {x = x} {A = A} t) e r

  weaken-all : ∀ {c pre} (bs : Once.LinCore.Inline.Defs.Bodies) → K.BodiesR pre bs → K.BodiesR (c ∷ pre) bs
  weaken-all bs h = All.map (λ {b} r → weaken (proj₂ (proj₂ b)) r) h

  -- the definitions before a point of the table's order
  bodies-suffix : ∀ (cs : List CompiledSrc) acc → Bodies (ET.srcOrder cs acc) → Bodies acc
  bodies-suffix []       acc b = b
  bodies-suffix (c ∷ cs) acc b = proj₁ (bodies-suffix cs (c ∷ acc) b)

  -- ★ the pass keeps them: at each definition, its references were resolved in the
  -- definitions before it, and so are those of the bodies spliced in
  bodies-pass : ∀ (bs : Once.LinCore.Inline.Defs.Bodies) (cs : List CompiledSrc) {acc accᵢ} → Same acc accᵢ
              → Bodies (ET.srcOrder cs acc) → Bodies accᵢ → K.BodiesR accᵢ bs
              → Bodies (ET.srcOrder (pass d bs cs) accᵢ)
  bodies-pass bs []       s b bᵢ h = bᵢ
  bodies-pass bs (c ∷ cs) {acc} {accᵢ} s b bᵢ h =
    bodies-pass (addBody (d c) (nameOf c) (csType c , closedOf (csSrc c′)) bs) cs ((refl , refl) ∷ s) b (bᵢ , o′ , r′ , proj₂ (proj₂ (proj₂ bc)))
                (K.add-R (c′ ∷ accᵢ) (d c) (nameOf c) (csType c) (closedOf (csSrc c′)) bs
                         (K.closed-R (c′ ∷ accᵢ) (csSrc c′) (weaken (Src.expr (csSrc c′)) r′))
                         (weaken-all bs h))
    where
      c′ = inlCs bs c
      bc = bodies-suffix cs (c ∷ acc) b
      o′ : Src.opt (csSrc c′) ≡ false
      o′ = trans (opt-inl bs {rootOf c} (csSrc c)) (proj₁ (proj₂ bc))
      r′ : K.R accᵢ (Src.expr (csSrc c′))
      r′ = K.refs-inlSrc accᵢ bs h (csSrc c)
             (Refs-map {Ps = DeclIn σ} {Ps′ = DeclIn σ} {Pc = TypeIn acc} {Pp = TypeIn acc} {Pc′ = TypeIn accᵢ} {Pp′ = TypeIn accᵢ}
                       (λ x → x) (λ {A} {x} t → type-same s {x = x} {A = A} t) (λ {A} {x} t → type-same s {x = x} {A = A} t) (Src.expr (csSrc c)) (proj₁ (proj₂ (proj₂ bc))))

------------------------------------------------------------------------
-- 3. ★★ THE BRIDGE'S FACTS at the inlined sources, from a compiled program's.
------------------------------------------------------------------------

module At {m ir} (EP : ExprProgram m ir) (d : Decider) where
  open ExprProgram EP

  -- the sources the bridge receives, in the table's order
  tlᵢ : List CompiledSrc
  tlᵢ = ET.srcOrder (pass d [] srcs) []

  same : Same (ET.srcOrder srcs []) tlᵢ
  same = same-pass d [] srcs []

  namesᵢ : NamesOK tlᵢ
  namesᵢ = names-same same names

  bodᵢ : Walk.Bodies (moduleSig m) tlᵢ
  bodᵢ = Walked.bodies-pass (moduleSig m) d [] srcs [] bod tt All.[]

  -- ★ `Bridged` at the inlined sources, over their own table
  bridged : ET.Bridged (moduleSig m) (ET.tblOf tlᵢ) ir
  bridged = record
    { tl     = tlᵢ
    ; gb     = proj₁ bg
    ; sd     = proj₂ bg
    ; nd     = namesᵢ
    ; tb     = Prog.typed-bodies (moduleSig m) tlᵢ bodᵢ
    ; mty    = mty
    ; mpm    = mpm
    ; mg     = main-graded (ET.ETProg.rs (ET.exprTable tlᵢ)) mpm
                 (graded tlᵢ namesᵢ (Data.List.Relation.Unary.Any.map (λ p → proj₁ p , cong ET.dcGr (proj₂ p)) mminᵢ))
    ; mf     = main-found (ET.ETProg.rs (ET.exprTable tlᵢ)) mpm (found tlᵢ namesᵢ mminᵢ)
    ; tbl-eq = refl
    ; mir    = mir
    }
    where mminᵢ = any-same (λ n T → (n ≡ bare "main") × (T ≡ mty)) same mmin
          bg = Prog.bodies-graded (moduleSig m) tlᵢ namesᵢ bodᵢ
