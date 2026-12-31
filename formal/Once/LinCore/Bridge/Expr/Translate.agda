-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Translate (was `FromExpr`, T4b) — plan 0.146 B1.7 (D460, D461): THE BRIDGE. The
-- elaborator's graded expression straight into the linear core.
--
-- OCP-0009's "architecture bug" was `elaborate : Expr Γ Ψ A → IR`: the usage
-- `Ψ` indexes the source and appears nowhere in the target. Here it indexes
-- the target's context object: `Co Γ Ψ` holds the variables `Ψ` uses, as
-- `elaborate`'s `⟦ Γ ↾ Ψ ⟧ᶜ` does, and
--
--   * CONTEXT ADDITION IS THE TENSOR'S SPLIT (`split`), not a pairing: a slot
--     goes to the side that uses it, and a `dup` appears only where both sides
--     do. `One +q One = Many`, so a variable used once is never copied.
--   * A restriction (`weak`) drops the slots a use leaves out (the core's
--     `drop` frees what it drops).
--
-- Every translation is a FINITE BLOCK (`Lq-blk`): `Expr`'s `app` applies
-- only pure arrows, and `effApp`, `loop`, `ana`, `lam` and the combinators
-- build closures, so nothing is checked and nothing fails (D461). The types
-- are the IR's, through FromIR's `⟪_⟫` (D461: the bridge is proved against
-- `elaborateFull`'s IR meaning, so it shares the IR's value relation): every
-- arrow is a many-use closure over its owned body (`llamωᶜ`, D480), applied owned by `levω`.
--
-- Clause for clause `Surface.Elaborate.elaborate`, where the IR splits its
-- context with `⟨ restrictEnv , restrictEnv ⟩` this splits it linearly.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.Bridge.Expr.Translate (fmt : TargetNum) where

open import Once.LinCore.Bridge.Expr.Total using (Total; total?)

open import Data.Nat using (ℕ)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Product using (Σ; _,_)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst; subst₂; cong)
open import Relation.Nullary using (yes; no)

import Once.Spec.Grade as G
import Once.Type.Grade
open import Once.Spec.Type using (Ty; Unit; _⇒[_]_; μ; ν)
import Once.Spec.Type as ST
open import Once.Spec.Name using (CanonicalName; bare)
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; []; _∷_; _+ᵘ_; _*ᵘ_; _⊑ᵘ_; _⊑∷_; zeroUsage; singleUse)
open import Once.Context
  using (⟦_⟧ᶜ; _↾_; _⊔ᵘ_; ⊑ᵘ-trans; ⊑ᵘ-refl; ⊑ᵘ-*One; ⊑ᵘ-*Many; ⊑ᵘ-⊔ˡ; ⊑ᵘ-⊔ʳ; ⊑ᵘ-+ˡ; ⊑ᵘ-+ʳ;
         z≤z; z≤o; z≤m; o≤o; o≤m; m≤m)
open import Once.IRTy using (IRTy; ⌊_⌋; ⌊⟧T-commute; ⌊wk₀⌋)
import Once.IRTy as I
open import Once.IRTy.WF using (wf-⌊⌋)
open import Once.Spec.Sub using (_<:_; sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
open import Once.Surface.CoerceIR using (VoidFree; voidFree?; erase-eq)
open import Once.Surface.Properties using (erase-arg-usage)
open import Once.Surface.Map
  using (Map; mp-id; mp-fst; mp-snd; mp-terminal; mp-inl; mp-inr; mp-initial; mp-apply; mp-In; mp-Out; mp-toFloat)
open import Once.Surface.Syntax
open import Once.SourcePath using (SrcPath)
open import Once.Type.Concrete using (IsConcrete; con-base; con-fun)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.SigOp.Builders using (numInfo; i2f-info; value-info; arrow-info)
open import Once.Arith.SigOp.AsBlock using (as-block)
open import Once.Spec.Theory using (Has; Sym)
import Once.Spec.Theory as Th
import Data.Fin

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (⟦_⟧F; int; float)
open import Once.IR.Semantics.Trace using (T)
open import Once.LinCore.Bridge.IR.Translate fmt using (⟪_⟫; lf; grade; ⟪⟫-TI; ⟪⌊⌋⟫-flat; unlinked-i)
open import Once.LinCore.Bridge.IR.PassSyntax fmt using (dropl; k-dropl)
open import Once.LinCore.Core.LentFold.Layer fmt using (NoMu; noMu?; shapeL)
open import Once.Type.DecEq using (_≟T_)
open import Once.LinCore.Bridge.Expr.Routing fmt
  using (Rw; Mv; rid; _∘r_; _⊗r_; rρ; rρ⁻; rul; rul⁻; rassoc; rassoc⁻; rswap; rdup; rdrop; ⟦_⟧ʳ; k-rt; cpC)
open import Once.LinCore.Bridge.Expr.PathUse
  using (LU; whole; onlyL; onlyR; bothLR; rt; _∪_; _⊑ₗ_; ⊑w; ⊑L; ⊑LB; ⊑R; ⊑RB; ⊑B;
         PUse; []; _∷_; zeroP; pathAt; _∪ₘ_; _+ᵖ_; _⊑ₘ_; ⊑none; ⊑just; _⊑ᵖ_; ⊑ᵖ-refl; ⊑ᵖ-+ˡ; ⊑ᵖ-+ʳ; ⊑ᵖ-trans;
         ⊑ᵖ-hdw; ⊑ᵖ-zero; _↾⁺_; hdP; tlP; PC; here; inL; inR; snocL; snocR; plug; Agree; AgreeQ;
         ag-zero; ag-one; ag-many)
import Once.LinCore.Bridge.Expr.PathUse as PU

------------------------------------------------------------------------
-- 1. THE OBJECTS: a type, and the context object of a usage.
------------------------------------------------------------------------

ty : ∀ {m} → Ty m → LTy
ty A = ⟪ ⌊ A ⌋ ⟫

-- ★ D518: the PARTS a path usage reaches, each variable restricted to them
-- (`elaborate`'s environment `⟦ Γ ↾ Ψ ⟧ᶜ` at the all-whole usage)
Co⁺ : ∀ {m n} (Γ : Ctx m n) → PUse Γ → LTy
Co⁺ Γ P = ⟪ ⌊ ⟦ Γ ↾⁺ P ⟧ᶜ ⌋ ⟫

------------------------------------------------------------------------
-- 2. ★ D518, D521: THE CONTEXT BY PATHS, AS ROUTING WORDS. A slot holds the
-- parts of its variable the path usage reaches (`rt`); restriction drops parts,
-- the split routes them, and a `dup` copies only a part both sides reach. Each
-- is a word (`Bridge.Expr.Routing.Rw`): its term, block shape, value and copies are the
-- word's (`⟦_⟧ʳ`, `k-rt`, `⟦_⟧ᵛ`, `cpC`), so they are written once.
------------------------------------------------------------------------

-- the two projections
pfstR : ∀ {d} {X Y} → Rw d (X ⊗t Y) X
pfstR = rρ ∘r (rid ⊗r rdrop)

psndR : ∀ {d} {X Y} → Rw d (X ⊗t Y) Y
psndR = rul ∘r (rdrop ⊗r rid)

-- carrying a slot into the left half (into the right half is `rassoc`)
carryR : ∀ {d} {X Y Z} → Rw d ((X ⊗t Y) ⊗t Z) ((X ⊗t Z) ⊗t Y)
carryR = rassoc⁻ ∘r (rid ⊗r rswap) ∘r rassoc

-- the middle-four interchange
mixR : ∀ {d} {X Y Z W} → Rw d ((X ⊗t Y) ⊗t (Z ⊗t W)) ((X ⊗t Z) ⊗t (Y ⊗t W))
mixR = rassoc⁻ ∘r (rid ⊗r (rassoc ∘r (rswap ⊗r rid) ∘r rassoc⁻)) ∘r rassoc

-- a value cut to the parts a use reaches (the rest dropped)
cutR : ∀ {d} {m} {A : Ty m} (u : LU A) → Rw d (ty A) (ty (rt u))
cutR whole        = rid
cutR (onlyL u)    = cutR u ∘r pfstR
cutR (onlyR v)    = cutR v ∘r psndR
cutR (bothLR u v) = cutR u ⊗r cutR v

-- a restriction of a slot: the parts the smaller use leaves out dropped
wkR : ∀ {d} {m} {A : Ty m} {u v : LU A} → u ⊑ₗ v → Rw d (ty (rt v)) (ty (rt u))
wkR (⊑w {u = u}) = cutR u
wkR (⊑L s)       = wkR s
wkR (⊑LB s)      = wkR s ∘r pfstR
wkR (⊑R s)       = wkR s
wkR (⊑RB s)      = wkR s ∘r psndR
wkR (⊑B s t)     = wkR s ⊗r wkR t

-- ★ restriction of the context
weakR : ∀ {d} {m n} {Γ : Ctx m n} {P Q : PUse Γ} → P ⊑ᵖ Q → Rw d (Co⁺ Γ Q) (Co⁺ Γ P)
weakR {Γ = SC.∅}       []                        = rid
weakR {Γ = Γ SC.▸ A} (⊑none {y = nothing} ∷ s) = weakR {Γ = Γ} s
weakR {Γ = Γ SC.▸ A} (⊑none {y = just v} ∷ s)  = rρ ∘r (weakR {Γ = Γ} s ⊗r rdrop)
weakR {Γ = Γ SC.▸ A} (⊑just r ∷ s)            = weakR {Γ = Γ} s ⊗r wkR r

-- a use's parts copied out beside the whole value (the parts a whole use shares)
spWR : ∀ {m} {A : Ty m} (u : LU A) → Rw true (ty A) (ty (rt u) ⊗t ty A)
spWR whole        = rdup tt
spWR (onlyL u)    = rassoc ∘r (spWR u ⊗r rid)
spWR (onlyR v)    = rassoc ∘r (rswap ⊗r rid) ∘r rassoc⁻ ∘r (rid ⊗r spWR v)
spWR (bothLR u v) = mixR ∘r (spWR u ⊗r spWR v)

-- ★ a slot routed to two uses: disjoint parts moved apart, only a shared part copied
spSR : ∀ {m} {A : Ty m} (u v : LU A) → Rw true (ty (rt (u ∪ v))) (ty (rt u) ⊗t ty (rt v))
spSR {A = A} whole v           = rswap ∘r spWR {A = A} v
spSR {A = A} (onlyL u) whole   = spWR {A = A} (onlyL u)
spSR (onlyL u)    (onlyL u′)    = spSR u u′
spSR (onlyL u)    (onlyR v)     = rid
spSR (onlyL u)    (bothLR u′ v) = rassoc ∘r (spSR u u′ ⊗r rid)
spSR {A = A} (onlyR v) whole   = spWR {A = A} (onlyR v)
spSR (onlyR v)    (onlyL u)     = rswap
spSR (onlyR v)    (onlyR v′)    = spSR v v′
spSR (onlyR v)    (bothLR u v′) = rassoc ∘r (rswap ⊗r rid) ∘r rassoc⁻ ∘r (rid ⊗r spSR v v′)
spSR {A = A} (bothLR u v) whole = spWR {A = A} (bothLR u v)
spSR (bothLR u v) (onlyL u′)    = carryR ∘r (spSR u u′ ⊗r rid)
spSR (bothLR u v) (onlyR v′)    = rassoc⁻ ∘r (rid ⊗r spSR v v′)
spSR (bothLR u v) (bothLR u′ v′) = mixR ∘r (spSR u u′ ⊗r spSR v v′)

-- ★ THE SPLIT BY PATHS: `_+ᵖ_` as a routing table, slot by slot
splitR : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) → Rw true (Co⁺ Γ (P +ᵖ Q)) (Co⁺ Γ P ⊗t Co⁺ Γ Q)
splitR SC.∅          []            []            = rρ⁻
splitR (Γ SC.▸ A) (nothing ∷ P) (nothing ∷ Q) = splitR Γ P Q
splitR (Γ SC.▸ A) (nothing ∷ P) (just v ∷ Q)  = rassoc ∘r (splitR Γ P Q ⊗r rid)
splitR (Γ SC.▸ A) (just u ∷ P)  (nothing ∷ Q) = carryR ∘r (splitR Γ P Q ⊗r rid)
splitR (Γ SC.▸ A) (just u ∷ P)  (just v ∷ Q)  = mixR ∘r (splitR Γ P Q ⊗r spSR u v)

-- a variable at a use of it: its slot, the rest absent
vatR : ∀ {d} {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n) (u : LU (SC.lookup Γ i)) → Rw d (Co⁺ Γ (pathAt i u)) (ty (rt u))
vatR {Γ = Γ SC.▸ A} Data.Fin.zero    u = psndR
vatR {Γ = Γ SC.▸ A} (Data.Fin.suc i) u = vatR {Γ = Γ} i u

-- a path's end, moved out of its slot (the slot IS the end: no projection runs)
navR : ∀ {d} {m} {A B : Ty m} (pc : PC A B) → Rw d (ty (rt (plug pc))) (ty B)
navR here     = rid
navR (inL pc) = navR pc
navR (inR pc) = navR pc

-- ★ a binder's slot, by the body's use of it: the parts it reaches kept, the rest dropped
bindR : ∀ {d} {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) → Rw d (Co⁺ Γ (tlP P) ⊗t ty A) (Co⁺ (Γ SC.▸ A) P)
bindR (nothing ∷ P) = pfstR
bindR (just u ∷ P)  = rid ⊗r cutR u

-- ★ a definition's environment cut to the parts its body reaches (the rest dropped)
eraseR : ∀ {d} {m n} (Γ : Ctx m n) (P : PUse Γ) → Rw d ⟪ ⌊ ⟦ Γ ⟧ᶜ ⌋ ⟫ (Co⁺ Γ P)
eraseR SC.∅          []            = rid
eraseR (Γ SC.▸ A) (nothing ∷ P) = eraseR Γ P ∘r pfstR
eraseR (Γ SC.▸ A) (just u ∷ P)  = eraseR Γ P ⊗r cutR u

-- the words as terms (any lent environment), and their block shapes
module _ {L : Cx} {E : LTy} where

  pfstT : ∀ {X Y} → Tm L E (X ⊗t Y) X
  pfstT = ⟦ pfstR {d = false} ⟧ʳ

  psndT : ∀ {X Y} → Tm L E (X ⊗t Y) Y
  psndT = ⟦ psndR {d = false} ⟧ʳ

  carryL : ∀ {X Y Z} → Tm L E ((X ⊗t Y) ⊗t Z) ((X ⊗t Z) ⊗t Y)
  carryL = ⟦ carryR {d = false} ⟧ʳ

  mixL : ∀ {X Y Z W} → Tm L E ((X ⊗t Y) ⊗t (Z ⊗t W)) ((X ⊗t Z) ⊗t (Y ⊗t W))
  mixL = ⟦ mixR {d = false} ⟧ʳ

  cutS : ∀ {m} {A : Ty m} (u : LU A) → Tm L E (ty A) (ty (rt u))
  cutS u = ⟦ cutR {d = false} u ⟧ʳ

  wkS : ∀ {m} {A : Ty m} {u v : LU A} → u ⊑ₗ v → Tm L E (ty (rt v)) (ty (rt u))
  wkS s = ⟦ wkR {d = false} s ⟧ʳ

  weak⁺ : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} → P ⊑ᵖ Q → Tm L E (Co⁺ Γ Q) (Co⁺ Γ P)
  weak⁺ {Γ = Γ} s = ⟦ weakR {d = false} {Γ = Γ} s ⟧ʳ

  spW : ∀ {m} {A : Ty m} (u : LU A) → Tm L E (ty A) (ty (rt u) ⊗t ty A)
  spW u = ⟦ spWR u ⟧ʳ

  spS : ∀ {m} {A : Ty m} (u v : LU A) → Tm L E (ty (rt (u ∪ v))) (ty (rt u) ⊗t ty (rt v))
  spS u v = ⟦ spSR u v ⟧ʳ

  split⁺ : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) → Tm L E (Co⁺ Γ (P +ᵖ Q)) (Co⁺ Γ P ⊗t Co⁺ Γ Q)
  split⁺ Γ P Q = ⟦ splitR Γ P Q ⟧ʳ

  vatP : ∀ {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n) (u : LU (SC.lookup Γ i)) → Tm L E (Co⁺ Γ (pathAt i u)) (ty (rt u))
  vatP {Γ = Γ} i u = ⟦ vatR {d = false} {Γ = Γ} i u ⟧ʳ

  navO : ∀ {m} {A B : Ty m} (pc : PC A B) → Tm L E (ty (rt (plug pc))) (ty B)
  navO pc = ⟦ navR {d = false} pc ⟧ʳ

  bindP : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) → Tm L E (Co⁺ Γ (tlP P) ⊗t ty A) (Co⁺ (Γ SC.▸ A) P)
  bindP {Γ = Γ} P = ⟦ bindR {d = false} {Γ = Γ} P ⟧ʳ

  eraseL⁺ : ∀ {m n} (Γ : Ctx m n) (P : PUse Γ) → Tm L E ⟪ ⌊ ⟦ Γ ⟧ᶜ ⌋ ⟫ (Co⁺ Γ P)
  eraseL⁺ Γ P = ⟦ eraseR {d = false} Γ P ⟧ʳ

  k-pfstT : ∀ {X Y} → Blk (pfstT {X} {Y})
  k-pfstT = k-rt (pfstR {d = false})

  k-psndT : ∀ {X Y} → Blk (psndT {X} {Y})
  k-psndT = k-rt (psndR {d = false})

  k-carryL : ∀ {X Y Z} → Blk (carryL {X} {Y} {Z})
  k-carryL = k-rt (carryR {d = false})

  k-mixL : ∀ {X Y Z W} → Blk (mixL {X} {Y} {Z} {W})
  k-mixL = k-rt (mixR {d = false})

  k-cutS : ∀ {m} {A : Ty m} (u : LU A) → Blk (cutS u)
  k-cutS u = k-rt (cutR {d = false} u)

  k-wkS : ∀ {m} {A : Ty m} {u v : LU A} (s : u ⊑ₗ v) → Blk (wkS s)
  k-wkS s = k-rt (wkR {d = false} s)

  k-weak⁺ : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} (s : P ⊑ᵖ Q) → Blk (weak⁺ {Γ = Γ} s)
  k-weak⁺ {Γ = Γ} s = k-rt (weakR {d = false} {Γ = Γ} s)

  k-spW : ∀ {m} {A : Ty m} (u : LU A) → Blk (spW u)
  k-spW u = k-rt (spWR u)

  k-spS : ∀ {m} {A : Ty m} (u v : LU A) → Blk (spS u v)
  k-spS u v = k-rt (spSR u v)

  k-split⁺ : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) → Blk (split⁺ Γ P Q)
  k-split⁺ Γ P Q = k-rt (splitR Γ P Q)

  k-vatP : ∀ {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n) (u : LU (SC.lookup Γ i)) → Blk (vatP {Γ = Γ} i u)
  k-vatP {Γ = Γ} i u = k-rt (vatR {d = false} {Γ = Γ} i u)

  k-navO : ∀ {m} {A B : Ty m} (pc : PC A B) → Blk (navO pc)
  k-navO pc = k-rt (navR {d = false} pc)

  k-bindP : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) → Blk (bindP {Γ = Γ} P)
  k-bindP {Γ = Γ} P = k-rt (bindR {d = false} {Γ = Γ} P)

  k-eraseL⁺ : ∀ {m n} (Γ : Ctx m n) (P : PUse Γ) → Blk (eraseL⁺ Γ P)
  k-eraseL⁺ Γ P = k-rt (eraseR {d = false} Γ P)

------------------------------------------------------------------------
-- 3. CLOSURES: applied owned, and the grade of a body.
------------------------------------------------------------------------

module _ {L : Cx} {E : LTy} where

  -- a many-use closure applied OWNED: lent to its body, then dropped (the IR's
  -- `apply`; `Bridge.IR.PassMeaning.tr apply`)
  apω : ∀ {g A B} → Tm L E (Fn many g A B ⊗t A) B
  apω = levω

  k-apω : ∀ {A B} → Blk (apω {g = act} {A} {B})
  k-apω = k-evω

  -- distributivity: the core's primitive (D492; it was a one-shot closure per
  -- case, master's `distribute`: a cell, a call and a free at every branch)
  dist : ∀ {X A B} → Tm L E (X ⊗t (A ⊕t B)) ((X ⊗t A) ⊕t (X ⊗t B))
  dist = ldist

-- a body's grade, when it is a block (D431: `pure` and `act` are blocks)
gdOf : ∀ {L X A B} (π : G.Purity) {b : LTm L (X ⊗t A) B} → Blk b → Gd (grade π) b
gdOf (G.fin _) β = β
gdOf G.eff     β = tt

-- a closure of the arrow's grade over a body
clo : ∀ {L E X A B} (π : G.Purity) (b : LTm L (X ⊗t A) B) → Blk b → Tm L E X (Fn many (grade π) A B)
clo π b β = llamωᶜ b (gdOf π β)

------------------------------------------------------------------------
-- 4. THE LEAVES: casts, SigOps, structure maps, calls, conversions.
------------------------------------------------------------------------

module _ {L : Cx} {E : LTy} where

  -- a term at equal types
  cast : ∀ {A A′ B B′} → A ≡ A′ → B ≡ B′ → Tm L E A B → Tm L E A′ B′
  cast p q t = subst₂ (Tm L E) p q t

  k-cast : ∀ {A A′ B B′} (p : A ≡ A′) (q : B ≡ B′) {t : Tm L E A B} → Blk t → Blk (cast p q t)
  k-cast refl refl β = β

  -- ★ a SigOp, at the IR's types of its base values; an arithmetic primitive
  -- as its block (D464: the arch layer runs blocks)
  opL : ∀ {A B} (si : SigOpInfo A B) → Tm L E (ty A) (ty B)
  opL si = cast (sym (⟪⌊⌋⟫-flat (SigOpInfo.baseA si))) (sym (⟪⌊⌋⟫-flat (SigOpInfo.conB si))) (lop (sig (as-block si)))

  k-opL : ∀ {A B} (si : SigOpInfo A B) → Blk (opL si)
  k-opL si = k-cast (sym (⟪⌊⌋⟫-flat (SigOpInfo.baseA si))) (sym (⟪⌊⌋⟫-flat (SigOpInfo.conB si))) k-op

-- a numeric operation (`elaborate`'s `numIR`, case for case)
numL : ∀ {L E m A U k} → Has A U → Sym U k → Tm L E (ty (Th.symDom {m} A k)) (ty (Th.symCod {m} A k))
numL {A = Th.int}   {k = Th.unary} h o = opL (numInfo h o)
numL {A = Th.int}   {k = Th.binary} h o = opL (numInfo h o)
numL {A = Th.int}   {k = Th.compare} h o = opL (numInfo h o)
numL {A = Th.float} {k = Th.unary} h o = opL (numInfo h o)
numL {A = Th.float} {k = Th.binary} h o = opL (numInfo h o)
numL {A = Th.float} {k = Th.compare} h o = opL (numInfo h o)

k-numL : ∀ {L E m A U k} (h : Has A U) (o : Sym U k) → Blk (numL {L} {E} {m} h o)
k-numL {A = Th.int}   {k = Th.unary} h o = k-opL (numInfo h o)
k-numL {A = Th.int}   {k = Th.binary} h o = k-opL (numInfo h o)
k-numL {A = Th.int}   {k = Th.compare} h o = k-opL (numInfo h o)
k-numL {A = Th.float} {k = Th.unary} h o = k-opL (numInfo h o)
k-numL {A = Th.float} {k = Th.binary} h o = k-opL (numInfo h o)
k-numL {A = Th.float} {k = Th.compare} h o = k-opL (numInfo h o)

-- a body's grade, when its blockness needs the grade to be finite (a body
-- that applies a closure of the same arrow's grade)
gdB : ∀ {L X A B} (π : G.Purity) {b : LTm L (X ⊗t A) B} → (∀ {φ} → π ≡ G.fin φ → Blk b) → Gd (grade π) b
gdB (G.fin φ) h = h refl
gdB G.eff     h = tt

-- the same, for a body that READS its environment (`llamω`, plan 0.157 S2)
gdL : ∀ {L X A B} (π : G.Purity) {b : Tm L X A B} → (∀ {φ} → π ≡ G.fin φ → Blk b) → Gd (grade π) b
gdL (G.fin φ) h = h refl
gdL G.eff     h = tt

-- a functor's layer, at the IR's types and at the core's code
layerEq : ∀ {m} {Δ : ST.KCtx m} (F : ST.Fun m) → ST.WFFun Δ F → ∀ (A : Ty m)
        → ty (ST.⟦ F ⟧F A) ≡ LF∙ (lf (I.eraseF F)) (ty A)
layerEq F w A = Relation.Binary.PropositionalEquality.trans (cong ⟪_⟫ (⌊⟧T-commute F A)) (⟪⟫-TI (wf-⌊⌋ w) ⌊ A ⌋)

module _ {L : Cx} where

  -- ★ D461: a structure map, by its table entry (`TypeCheck.Table.mapIR`, entry
  -- for entry)
  mapT : ∀ {m} {A B : Ty m} → Map A B → LTm L (ty A) (ty B)
  mapT mp-id                         = lid
  mapT mp-fst                        = ρl ∘l (lid ⊗l drop)
  mapT mp-snd                        = dropl
  mapT mp-terminal                   = drop
  mapT mp-inl                        = linl
  mapT mp-inr                        = linr
  mapT mp-initial                    = lzero
  mapT (mp-apply A B (G.fin G.pureᶠ)) = apω
  mapT (mp-apply A B (G.fin G.actᶠ))  = clo G.act (apω ∘l ρl) (k-∘ k-apω k-ρ)
  mapT (mp-apply A B G.eff)          = llamωᶜ (apω ∘l ρl) tt
  mapT (mp-In F w)                   = cast (sym (layerEq F w (μ F))) refl lIn
  mapT (mp-Out F G.pureᶠ w)          = cast refl (sym (layerEq F w (ν F G.pureᶠ))) lout
  mapT (mp-Out F G.actᶠ w)           =
    clo G.act (cast refl (sym (layerEq F w (ν F G.actᶠ))) lout ∘l ρl)
              (k-∘ (k-cast refl (sym (layerEq F w (ν F G.actᶠ))) k-nout) k-ρ)
  mapT mp-toFloat                    = opL i2f-info

  k-mapT : ∀ {m} {A B : Ty m} (mp : Map A B) → Blk (mapT {m} mp)
  k-mapT mp-id                         = k-id
  k-mapT mp-fst                        = k-∘ k-ρ (k-⊗ k-id k-drop)
  k-mapT mp-snd                        = k-dropl
  k-mapT mp-terminal                   = k-drop
  k-mapT mp-inl                        = k-inl
  k-mapT mp-inr                        = k-inr
  k-mapT mp-initial                    = k-zero
  k-mapT (mp-apply A B (G.fin G.pureᶠ)) = k-apω
  k-mapT (mp-apply A B (G.fin G.actᶠ))  = k-lamωᶜ
  k-mapT (mp-apply A B G.eff)          = k-lamωᶜ
  k-mapT (mp-In F w)                   = k-cast (sym (layerEq F w (μ F))) refl k-in
  k-mapT (mp-Out F G.pureᶠ w)          = k-cast refl (sym (layerEq F w (ν F G.pureᶠ))) k-nout
  k-mapT (mp-Out F G.actᶠ w)           = k-lamωᶜ
  k-mapT mp-toFloat                    = k-opL i2f-info

  -- ★ a SigOp named in the source (`elaborate`'s `sigOpIR`, case for case): an
  -- arrow is a closure whose body runs the op, a base value the op on `tt`
  sigL : (A : ST.Type) → CanonicalName → IsConcrete A → LTm L One (ty A)
  sigL (Dom ⇒[ G.mk-kind G.Zero (G.fin G.pureᶠ) ] Cod) name (con-fun bDom cCod) =
    clo G.pure (opL (value-info name ST.b-Unit cCod) ∘l dropl) (k-∘ (k-opL (value-info name ST.b-Unit cCod)) k-dropl)
  sigL (Dom ⇒[ G.mk-kind G.Zero G.eff ] Cod) name (con-fun bDom cCod) =
    clo G.eff (opL (arrow-info (G.mk-kind G.Zero G.eff) name ST.b-Unit cCod) ∘l dropl) (k-∘ (k-opL (arrow-info (G.mk-kind G.Zero G.eff) name ST.b-Unit cCod)) k-dropl)
  sigL (Dom ⇒[ G.mk-kind G.Zero (G.fin G.actᶠ) ] Cod) name (con-fun bDom cCod) =
    clo G.act (opL (arrow-info (G.mk-kind G.Zero G.act) name ST.b-Unit cCod) ∘l dropl) (k-∘ (k-opL (arrow-info (G.mk-kind G.Zero G.act) name ST.b-Unit cCod)) k-dropl)
  sigL (Dom ⇒[ G.mk-kind G.One π ] Cod) name (con-fun bDom cCod) =
    clo π (opL (arrow-info (G.mk-kind G.One π) name bDom cCod) ∘l dropl) (k-∘ (k-opL (arrow-info (G.mk-kind G.One π) name bDom cCod)) k-dropl)
  sigL (Dom ⇒[ G.mk-kind G.Many π ] Cod) name (con-fun bDom cCod) =
    clo π (opL (arrow-info (G.mk-kind G.Many π) name bDom cCod) ∘l dropl) (k-∘ (k-opL (arrow-info (G.mk-kind G.Many π) name bDom cCod)) k-dropl)
  {-# CATCHALL #-}
  sigL _ name (con-base ib) = opL (value-info name ST.b-Unit ib) ∘l drop

  k-sigL : (A : ST.Type) (name : CanonicalName) (c : IsConcrete A) → Blk (sigL A name c)
  k-sigL (Dom ⇒[ G.mk-kind G.Zero (G.fin G.pureᶠ) ] Cod) name (con-fun bDom cCod) = k-lamωᶜ
  k-sigL (Dom ⇒[ G.mk-kind G.Zero G.eff ] Cod) name (con-fun bDom cCod) = k-lamωᶜ
  k-sigL (Dom ⇒[ G.mk-kind G.Zero (G.fin G.actᶠ) ] Cod) name (con-fun bDom cCod) = k-lamωᶜ
  k-sigL (Dom ⇒[ G.mk-kind G.One π ] Cod) name (con-fun bDom cCod) = k-lamωᶜ
  k-sigL (Dom ⇒[ G.mk-kind G.Many π ] Cod) name (con-fun bDom cCod) = k-lamωᶜ
  -- (a base witness fixes the type's head, so `sigL`'s last clause fires)
  k-sigL _ name (con-base (ST.b-var {i = ()} _))
  k-sigL _ name (con-base ib@ST.b-Unit) = k-∘ (k-opL (value-info name ST.b-Unit ib)) k-drop
  k-sigL _ name (con-base ib@ST.b-Void) = k-∘ (k-opL (value-info name ST.b-Unit ib)) k-drop
  k-sigL _ name (con-base ib@ST.b-Int) = k-∘ (k-opL (value-info name ST.b-Unit ib)) k-drop
  k-sigL _ name (con-base ib@ST.b-Float) = k-∘ (k-opL (value-info name ST.b-Unit ib)) k-drop
  k-sigL _ name (con-base ib@(ST.b-* a b)) = k-∘ (k-opL (value-info name ST.b-Unit ib)) k-drop
  k-sigL _ name (con-base ib@(ST.b-+ a b)) = k-∘ (k-opL (value-info name ST.b-Unit ib)) k-drop

  -- ★ a conversion along a subtyping derivation (`CoerceIR.coeIR`): an arrow
  -- is re-wrapped, at the target's grade
  wrap : ∀ {π π′ X X′ Y Y′} → π G.⊑π π′ → (f : LTm L X′ X) → Blk f → (g : LTm L Y Y′) → Blk g
       → LTm L (Fn many (grade π) X Y) (Fn many (grade π′) X′ Y′)
  -- (D497: the closure it holds is READ — applied lent, `bev` — so a lent call
  -- copies nothing; its owned entry applies it owned, `Own.o-lift`/`o-pre`)
  wrap r f φ g γ = llamω (blift g ∘l bev ∘l blift f) (gd r)
    where
      gd : ∀ {π π′} (r : π G.⊑π π′) → Gd (grade π′) (blift g ∘l bev {g = grade π} ∘l blift f)
      gd G.⊑-pure = k-∘ (k-lift γ) (k-∘ k-bev (k-lift φ))
      gd G.⊑-pa   = k-∘ (k-lift γ) (k-∘ k-bev (k-lift φ))
      gd G.⊑-act  = k-∘ (k-lift γ) (k-∘ k-bev (k-lift φ))
      gd G.⊑-pe   = tt
      gd G.⊑-ae   = tt
      gd G.⊑-eff  = tt

  wrap₀ : ∀ {π π′ Y Y′} → π G.⊑π π′ → (g : LTm L Y Y′) → Blk g
        → LTm L (Fn many (grade π) One Y) (Fn many (grade π′) One Y′)
  wrap₀ r g γ = llamω (blift g ∘l bev) (gd r)
    where
      gd : ∀ {π π′} (r : π G.⊑π π′) → Gd (grade π′) (blift g ∘l bev {g = grade π})
      gd G.⊑-pure = k-∘ (k-lift γ) k-bev
      gd G.⊑-pa   = k-∘ (k-lift γ) k-bev
      gd G.⊑-act  = k-∘ (k-lift γ) k-bev
      gd G.⊑-pe   = tt
      gd G.⊑-ae   = tt
      gd G.⊑-eff  = tt

  coeL : ∀ {m} {A B : Ty m} → A <: B → LTm L (ty A) (ty B)
  k-coeL : ∀ {m} {A B : Ty m} (p : A <: B) → Blk (coeL p)

  coeL sub-void   = lzero
  coeL sub-unit   = lid
  coeL sub-int    = lid
  coeL sub-float  = lid
  coeL (sub-arr {q = G.Zero} a b r) = wrap₀ r (coeL b) (k-coeL b)
  coeL (sub-arr {q = G.One}  a b r) = wrap r (coeL a) (k-coeL a) (coeL b) (k-coeL b)
  coeL (sub-arr {q = G.Many} a b r) = wrap r (coeL a) (k-coeL a) (coeL b) (k-coeL b)
  coeL (sub-* a b) = coeL a ⊗l coeL b
  coeL (sub-+ a b) = lcase (linl ∘l coeL a) (linr ∘l coeL b)
  coeL sub-μ      = lid
  coeL (sub-ν _)  = lid
  coeL sub-var    = lid

  k-coeL sub-void   = k-zero
  k-coeL sub-unit   = k-id
  k-coeL sub-int    = k-id
  k-coeL sub-float  = k-id
  k-coeL (sub-arr {q = G.Zero} a b r) = k-lamω
  k-coeL (sub-arr {q = G.One}  a b r) = k-lamω
  k-coeL (sub-arr {q = G.Many} a b r) = k-lamω
  k-coeL (sub-* a b) = k-⊗ (k-coeL a) (k-coeL b)
  k-coeL (sub-+ a b) = k-case (k-∘ k-inl (k-coeL a)) (k-∘ k-inr (k-coeL b))
  k-coeL sub-μ      = k-id
  k-coeL (sub-ν _)  = k-id
  k-coeL sub-var    = k-id

  -- `runCoe`: a conversion that changes no representation is none
  coeR : ∀ {m Z} {A B : Ty m} (p : A <: B) → Relation.Nullary.Dec (VoidFree p) → LTm L Z (ty A) → LTm L Z (ty B)
  coeR p (yes vf) t = cast refl (cong ⟪_⟫ (erase-eq p vf)) t
  coeR p (no _)   t = coeL p ∘l t

  k-coeR : ∀ {m Z} {A B : Ty m} (p : A <: B) (d : Relation.Nullary.Dec (VoidFree p)) {t : LTm L Z (ty A)} → Blk t → Blk (coeR p d t)
  k-coeR p (yes vf) β = k-cast refl (cong ⟪_⟫ (erase-eq p vf)) β
  k-coeR p (no _)   β = k-∘ (k-coeL p) β

------------------------------------------------------------------------
-- 5. THE CALLS: a definition of the program, by its name, its call's types
-- and its grade; an unlinked one halts (`Bridge.IR.Translate.unlinked`).
------------------------------------------------------------------------

Rs : Cx → Set
Rs L = CanonicalName → (A B : IRTy) (g : Gr) → Maybe (Σ ℕ λ l → L ∋[ l ] sg once g One ⟪ A ⟫ ⟪ B ⟫)

module _ {L : Cx} where

  callM : ∀ {g A B} → Maybe (Σ ℕ λ l → L ∋[ l ] sg once g One A B) → LTm L A B
  callM (just (l , p)) = lapp p ∘l (lclo Idf p ⊗l lid) ∘l lul⁻
  callM nothing        = lzero ∘l (lop (sig unlinked-i) ∘l drop)

  k-callM : ∀ {A B} (r : Maybe (Σ ℕ λ l → L ∋[ l ] sg once act One A B)) → Blk (callM r)
  -- ★ D522: a direct call moved along the equation a reference's coercion casts by
  fnCast : ∀ {g g′ X X′ Y Y′} → Fn many g X Y ≡ Fn many g′ X′ Y′ → LTm L X Y → LTm L X′ Y′
  fnCast refl t = t
  -- (the call is a block: the coerced arrow is at `act`, so the definition's is too)
  k-fnCallM : ∀ {X X′ Y Y′} (π′ : G.Purity) (e : Fn many (grade π′) X Y ≡ Fn many act X′ Y′)
              (r : Maybe (Σ ℕ λ l → L ∋[ l ] sg once (grade π′) One X Y)) → Blk (fnCast e (callM r))
  k-fnCallM (G.fin _) refl r = k-callM r
  k-fnCallM G.eff     ()   r
  k-callM (just (l , p)) = k-∘ k-app (k-∘ (k-⊗ k-clo k-id) k-lul⁻)
  k-callM nothing        = k-∘ k-zero (k-∘ k-op k-drop)

  -- a reference to a definition (`IR.Ref.refIR`, case for case): an arrow is a
  -- closure whose body calls it, any other type its value, called on `tt`
  refL : Rs L → ∀ {m} (T : Ty m) → CanonicalName → LTm L One (ty T)
  refL rs (A ⇒[ G.mk-kind G.Zero π ] B) f = llamωᶜ (callM (rs f I.Unit ⌊ B ⌋ (grade π)) ∘l dropl)
                                                  (gdB π (λ { refl → k-∘ (k-callM (rs f I.Unit ⌊ B ⌋ act)) k-dropl }))
  refL rs (A ⇒[ G.mk-kind G.One π ] B) f  = llamωᶜ (callM (rs f ⌊ A ⌋ ⌊ B ⌋ (grade π)) ∘l dropl)
                                                  (gdB π (λ { refl → k-∘ (k-callM (rs f ⌊ A ⌋ ⌊ B ⌋ act)) k-dropl }))
  refL rs (A ⇒[ G.mk-kind G.Many π ] B) f = llamωᶜ (callM (rs f ⌊ A ⌋ ⌊ B ⌋ (grade π)) ∘l dropl)
                                                  (gdB π (λ { refl → k-∘ (k-callM (rs f ⌊ A ⌋ ⌊ B ⌋ act)) k-dropl }))
  {-# CATCHALL #-}
  refL rs T f = callM (rs f I.Unit ⌊ T ⌋ act) ∘l drop

  k-refL : (rs : Rs L) → ∀ {m} (T : Ty m) (f : CanonicalName) → Blk (refL rs T f)
  k-refL rs (A ⇒[ G.mk-kind G.Zero π ] B) f = k-lamωᶜ
  k-refL rs (A ⇒[ G.mk-kind G.One π ] B) f  = k-lamωᶜ
  k-refL rs (A ⇒[ G.mk-kind G.Many π ] B) f = k-lamωᶜ
  k-refL rs T@ST.Unit      f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop
  k-refL rs T@ST.Void      f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop
  k-refL rs T@(_ ST.* _)   f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop
  k-refL rs T@(_ ST.+ _)   f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop
  k-refL rs T@(ST.μ _)     f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop
  k-refL rs T@(ST.ν _ _)   f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop
  k-refL rs T@ST.Int       f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop
  k-refL rs T@ST.Float     f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop
  k-refL rs T@(ST.var _)   f = k-∘ (k-callM (rs f I.Unit ⌊ T ⌋ act)) k-drop

------------------------------------------------------------------------
-- 5b. ★ D477: A READ OF THE CONTEXT, IN PLACE. An expression that only looks
-- at the context — a variable through projections, literals, numeric
-- operations, pairs of reads — is run over the context LENT (`lend`), and
-- copies out only what it reads (`bcopy` at a path's end): a case's scrutinee
-- `fst p == 0` copies an Int, not `p`. The context is not split for it.
------------------------------------------------------------------------

-- a variable through projections
data Pth {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set where
  p-var : ∀ (i : Data.Fin.Fin n) → Pth (var {Γ = Γ} i)
  p-fst : ∀ {Ψ A B} {p : Expr Γ Ψ (A ST.* B)} → Pth p → Pth (fst' p)
  p-snd : ∀ {Ψ A B} {p : Expr Γ Ψ (A ST.* B)} → Pth p → Pth (snd' p)
  -- (the typechecker's `fst p`, `snd p`: a morphism applied, `morph-app`)
  p-mfst : ∀ {Ψ A B} {p : Expr Γ Ψ (A ST.* B)} → Pth p → Pth (morph-app mp-fst p)
  p-msnd : ∀ {Ψ A B} {p : Expr Γ Ψ (A ST.* B)} → Pth p → Pth (morph-app mp-snd p)

-- ★ D522 (c): a fold with a closed algebra over a layer with no `Kμ` (whose
-- algebra serves the lent fold unchanged, `Core.LentFold.Layer`); indexed at any usage so
-- that matching a `cata` (at `Many *ᵘ Ψ`) is not stuck
data FC {m} : ∀ {Ψ : Usage 0} {T : Ty m} → Expr SC.∅ Ψ T → Set where
  fc : ∀ {F : ST.Fun m} {Δₖ : ST.KCtx m} {A : Ty m} {at : SrcPath} (wf : ST.WFFun Δₖ F)
         (alg : Expr SC.∅ [] (ST.⟦ F ⟧F A ⇒[ G.mk-kind G.Many G.pure ] A))
     → NoMu (lf (I.eraseF F)) → FC (cata {at = at} wf alg)

fc? : ∀ {m} {Ψ : Usage 0} {T : Ty m} (e : Expr SC.∅ Ψ T) → Maybe (FC e)
fc? (cata {Ψ = []} {F = F} {π = G.fin G.pureᶠ} wf alg) = Data.Maybe.map (fc wf alg) (noMu? (lf (I.eraseF F)))
{-# CATCHALL #-}
fc? _ = nothing

-- a linked definition that is such a fold, or that fold under the coercion the
-- checker inserts at a reference's use (`sub-arr (<:-refl A) (<:-refl B) g`: a
-- void-free coercion from the fold's type to itself)
data FDC {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {T : Ty m} → Expr Γ Ψ T → Set where
  fdc     : ∀ {T} {e : Expr SC.∅ [] T} → FC e → FDC (closed {Γ = Γ} e)
  fdc-coe : ∀ {A B} {e : Expr SC.∅ [] (A ⇒[ G.mk-kind G.Many G.pure ] B)}
              (c : (A ⇒[ G.mk-kind G.Many G.pure ] B) <: (A ⇒[ G.mk-kind G.Many G.pure ] B)) (vf : VoidFree c)
          → voidFree? c ≡ yes vf → FC e → FDC (coerce c (closed {Γ = Γ} e))

-- (a coercion: void-free, from a pure many-use arrow to itself)
coeVF : ∀ {m n} {Γ : Ctx m n} {A B : Ty m} {e : Expr SC.∅ [] (A ⇒[ G.mk-kind G.Many G.pure ] B)}
          (c : (A ⇒[ G.mk-kind G.Many G.pure ] B) <: (A ⇒[ G.mk-kind G.Many G.pure ] B))
          (d : Relation.Nullary.Dec (VoidFree c)) → voidFree? c ≡ d → Maybe (FDC (coerce c (closed {Γ = Γ} e)))
coeVF {e = e} c (yes vf) h = Data.Maybe.map (fdc-coe c vf h) (fc? e)
coeVF c (no _) h = nothing

coeArr : ∀ {m n} {Γ : Ctx m n} {X : Ty m} (c : X <: X) (e : Expr SC.∅ [] X) → Maybe (FDC (coerce c (closed {Γ = Γ} e)))
coeArr {X = A ⇒[ G.mk-kind G.Many (G.fin G.pureᶠ) ] B} c e = coeVF c (voidFree? c) refl
{-# CATCHALL #-}
coeArr c e = nothing

coeEq : ∀ {m n} {Γ : Ctx m n} {X Y : Ty m} → Relation.Nullary.Dec (X ≡ Y) → (c : X <: Y) (e : Expr SC.∅ [] X)
      → Maybe (FDC (coerce c (closed {Γ = Γ} e)))
coeEq (yes refl) c e = coeArr c e
coeEq (no _)     c e = nothing

fdc? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} (f : Expr Γ Ψ T) → Maybe (FDC f)
fdc? (closed e) = Data.Maybe.map fdc (fc? e)
fdc? (coerce {A = X} {B = Y} c (closed e)) = coeEq (X ≟T Y) c e
{-# CATCHALL #-}
fdc? _ = nothing

-- ★ D522 (c): the fold's argument: a path, or a path under the check-mode
-- coercion to its own type (void-free: the identity)
data FA {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set where
  fa-path : ∀ {Ψ A} {x : Expr Γ Ψ A} → Pth x → FA x
  fa-coe  : ∀ {Ψ A} {x : Expr Γ Ψ A} (c : A <: A) (vf : VoidFree c) → voidFree? c ≡ yes vf → Pth x → FA (coerce c x)

-- ★ D522: a definition named in function position: called directly, no closure built
data CL {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set where
  cl-def  : ∀ {A} name → CL (closure {Γ = Γ} {A = A} name)
  cl-poly : ∀ name T → CL (poly {Γ = Γ} name T)
  -- (a reference at its use: coerced along the subtyping the checker inserts, which erases
  -- to the identity where no `Void` is converted, `VoidFree`)
  cl-coe  : ∀ name {A′ B′ π′ U} (p : (A′ ⇒[ G.mk-kind G.Many π′ ] B′) <: U) (vf : VoidFree p) → voidFree? p ≡ yes vf
          → CL (coerce p (poly {Γ = Γ} name (A′ ⇒[ G.mk-kind G.Many π′ ] B′)))
  cl-coeC : ∀ name {A′ B′ π′ U} (p : (A′ ⇒[ G.mk-kind G.Many π′ ] B′) <: U) (vf : VoidFree p) → voidFree? p ≡ yes vf
          → CL (coerce p (closure {Γ = Γ} {A = A′ ⇒[ G.mk-kind G.Many π′ ] B′} name))

-- plan 0.159 imf-cl: the referenced definition's own argument type is `Total` (every value acts at once
-- there), so its call returns at once whatever the argument; at a coercion, the definition's type's domain
ClT : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} → CL f → Set
ClT {A = A} (cl-def name)                  = Total A
ClT {A = A} (cl-poly name T)               = Total A
ClT (cl-coe name {A′} p vf h)              = Total A′
ClT (cl-coeC name {A′} p vf h)             = Total A′

clT? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (c : CL f) → Maybe (ClT c)
clT? {A = A} (cl-def name)                 = total? A
clT? {A = A} (cl-poly name T)              = total? A
clT? (cl-coe name {A′} p vf h)             = total? A′
clT? (cl-coeC name {A′} p vf h)            = total? A′

-- ★ plan 0.159 C10: a term that uses nothing of the context (an accumulator's start: a constant, a definition on one)
data CN {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set where
  cn-unit   : CN (unit {Γ = Γ})
  cn-closed : ∀ {A} (e : Expr SC.∅ [] A) → CN (closed {Γ = Γ} e)
  cn-coe    : ∀ {Ψ A B} (c : A <: B) {e : Expr Γ Ψ A} → CN e → CN (coerce c e)
  cn-app    : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {x : Expr Γ Ψ₂ A}
            → CN f → CN x → CN (app {q = G.Many} f x)

-- ★ plan 0.159 C10: a closed fold applied to a path: its answer a function, called at once (`rd-foldA`)
data FDA {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set where
  fda : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {x : Expr Γ Ψ₂ A}
      → FDC f → FA x → FDA (app {q = G.Many} f x)

-- what reads in place
data Rd {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set where
  rd-path  : ∀ {Ψ A} {e : Expr Γ Ψ A} → Pth e → Rd e
  rd-int   : ∀ z → Rd (int {Γ = Γ} z)
  rd-float : ∀ d → Rd (float {Γ = Γ} d)
  rd-num   : ∀ {Ψ A U k} (h : Has A U) (o : Sym U k) {e : Expr Γ Ψ (Th.symDom A k)} → Rd e → Rd (num h o e)
  rd-pair  : ∀ {Ψ₁ Ψ₂ A B} {a : Expr Γ Ψ₁ A} {b : Expr Γ Ψ₂ B} → Rd a → Rd b → Rd (pair a b)
  -- (a check-mode conversion: the typechecker's `fst p` at its expected type)
  rd-coe   : ∀ {Ψ A B} (c : A <: B) {e : Expr Γ Ψ A} → Rd e → Rd (coerce c e)
  -- ★ D495: a pure many-use closure at a path's end, applied to a read: a lent
  -- call, the closure neither copied nor consumed
  rd-app   : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {x : Expr Γ Ψ₂ A}
           → Pth f → Rd x → Rd (app {q = G.Many} f x)
  -- ★ D522 (c): such a fold applied to a path: the lent fold over the path's
  -- end, nothing copied out
  rd-fold  : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {x : Expr Γ Ψ₂ A}
           → FDC f → FA x → Rd (app {q = G.Many} f x)
  -- (prototype, plan 0.159 M-Bridge (a)) a named definition applied to a read: rd-app with the
  -- definition's label in place of the path's closure (its share is empty: nothing lent to it)
  rd-call  : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {x : Expr Γ Ψ₂ A}
           → CL f → Rd x → Rd (app {q = G.Many} f x)
  -- ★ (plan 0.159 C10) such a fold into a function, called with its accumulator: the accumulator a read, or a term
  -- that uses nothing of the context
  rd-foldA : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {y : Expr Γ Ψ₂ A}
           → FDA f → Rd y → Rd (app {q = G.Many} f y)
  rd-foldN : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {y : Expr Γ Ψ₂ A}
           → FDA f → CN y → Rd (app {q = G.Many} f y)
  -- (a function that uses nothing of the context, called with such a fold's answer)
  rd-closed : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {y : Expr Γ Ψ₂ A}
           → CN f → Rd y → Rd (app {q = G.Many} f y)

-- a morphism application's argument share (`Lq`'s `morph-app` clause restricts by it)
mq : ∀ {n} (Ψ : Usage n) → Ψ ⊑ᵘ (zeroUsage +ᵘ (G.Many *ᵘ Ψ))
mq Ψ = ⊑ᵘ-trans (⊑ᵘ-*Many Ψ) (⊑ᵘ-+ʳ zeroUsage (G.Many *ᵘ Ψ))

-- ★ D522: a lambda applied at once (an inlined call): run as its body on the captures and the
-- argument, no closure built (β)
data BL {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set where
  bl-lam : ∀ {Ψ q' A B} (p : (q' Once.Type.Grade.≤qᵇ G.Many) ≡ true) (e : Expr (Γ SC.▸ A) (q' ∷ Ψ) B)
         → BL (lam {Γ = Γ} {q' = q'} {π = G.pure} G.Many p e)

bl? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} (e : Expr Γ Ψ T) → Maybe (BL e)
bl? (lam {π = G.fin G.pureᶠ} G.Many p e) = just (bl-lam p e)
{-# CATCHALL #-}
bl? _                = nothing


-- (a coerced reference: the expression, then its type, in turn)
coeCL : ∀ {m n} {Γ : Ctx m n} {A′ B′ : Ty m} {π′ U} name (p : (A′ ⇒[ G.mk-kind G.Many π′ ] B′) <: U)
      (d : Relation.Nullary.Dec (VoidFree p)) → voidFree? p ≡ d → Maybe (CL (coerce p (poly {Γ = Γ} name (A′ ⇒[ G.mk-kind G.Many π′ ] B′))))
coeCL name p (yes vf) e = just (cl-coe name p vf e)
coeCL name p (no _)   e = nothing

clPoly : ∀ {m n} {Γ : Ctx m n} {U : Ty m} name (T : Ty m) (p : T <: U) → Maybe (CL (coerce p (poly {Γ = Γ} name T)))
clPoly name (A′ ⇒[ G.mk-kind G.Many π′ ] B′) p = coeCL name p (voidFree? p) refl
{-# CATCHALL #-}
clPoly name T p = nothing

coeCLC : ∀ {m n} {Γ : Ctx m n} {A′ B′ : Ty m} {π′ U} name (p : (A′ ⇒[ G.mk-kind G.Many π′ ] B′) <: U)
       (d : Relation.Nullary.Dec (VoidFree p)) → voidFree? p ≡ d → Maybe (CL (coerce p (closure {Γ = Γ} {A = A′ ⇒[ G.mk-kind G.Many π′ ] B′} name)))
coeCLC name p (yes vf) e = just (cl-coeC name p vf e)
coeCLC name p (no _)   e = nothing

clClo : ∀ {m n} {Γ : Ctx m n} {U : Ty m} name (T : Ty m) (p : T <: U) → Maybe (CL (coerce p (closure {Γ = Γ} {A = T} name)))
clClo name (A′ ⇒[ G.mk-kind G.Many π′ ] B′) p = coeCLC name p (voidFree? p) refl
{-# CATCHALL #-}
clClo name T p = nothing

clCoe : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T U : Ty m} (p : T <: U) (e : Expr Γ Ψ T) → Maybe (CL (coerce p e))
clCoe p (poly name T) = clPoly name T p
clCoe {T = T} p (closure name) = clClo name T p
{-# CATCHALL #-}
clCoe p e = nothing

cl? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Maybe (CL e)
cl? (closure name) = just (cl-def name)
cl? (poly name T)  = just (cl-poly name T)
cl? (coerce p e)   = clCoe p e
{-# CATCHALL #-}
cl? _              = nothing

-- ★ D522: a LINKED definition applied: `Link` splices a definition's body in as a closed term
-- (`closed e`), so an inlined call is `app (closed (lam …)) x` — β on the closed lambda
data CD {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {T : Ty m} → Expr Γ Ψ T → Set where
  cd-β : ∀ {A B} {e : Expr SC.∅ [] (A ⇒[ G.mk-kind G.Many G.pure ] B)} → BL e → CD (closed {Γ = Γ} e)

cdBL : ∀ {m n} {Γ : Ctx m n} {A B : Ty m} (e : Expr SC.∅ [] (A ⇒[ G.mk-kind G.Many G.pure ] B)) → Maybe (CD (closed {Γ = Γ} e))
cdBL e = Data.Maybe.map cd-β (bl? e)

cdT : ∀ {m n} {Γ : Ctx m n} {T : Ty m} (e : Expr SC.∅ [] T) → Maybe (CD (closed {Γ = Γ} e))
cdT {T = A ⇒[ G.mk-kind G.Many (G.fin G.pureᶠ) ] B} e = cdBL e
{-# CATCHALL #-}
cdT e = nothing

cd? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} (f : Expr Γ Ψ T) → Maybe (CD f)
cd? (closed e) = cdT e
{-# CATCHALL #-}
cd? _          = nothing

-- which expressions read in place (decided: the rest is split as before)
pth? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Maybe (Pth e)
pth? (var i)  = just (p-var i)
pth? (fst' p) = Data.Maybe.map p-fst (pth? p)
pth? (snd' p) = Data.Maybe.map p-snd (pth? p)
pth? (morph-app mp-fst p) = Data.Maybe.map p-mfst (pth? p)
pth? (morph-app mp-snd p) = Data.Maybe.map p-msnd (pth? p)
{-# CATCHALL #-}
pth? _        = nothing

-- ★ D522 (c): the fold's argument
faVF : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (c : A <: A) (d : Relation.Nullary.Dec (VoidFree c)) → voidFree? c ≡ d
     → (x : Expr Γ Ψ A) → Maybe (FA (coerce c x))
faVF c (yes vf) h x = Data.Maybe.map (fa-coe c vf h) (pth? x)
faVF c (no _)   h x = nothing

faEq : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {X Y : Ty m} → Relation.Nullary.Dec (X ≡ Y) → (c : X <: Y) (x : Expr Γ Ψ X)
     → Maybe (FA (coerce c x))
faEq (yes refl) c x = faVF c (voidFree? c) refl x
faEq (no _)     c x = nothing

fa? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (x : Expr Γ Ψ A) → Maybe (FA x)
fa? (coerce {A = X} {B = Y} c x) = faEq (X ≟T Y) c x
{-# CATCHALL #-}
fa? x = Data.Maybe.map fa-path (pth? x)

cn? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Maybe (CN e)
cn? unit         = just cn-unit
cn? (closed e)   = just (cn-closed e)
cn? (coerce c e) = Data.Maybe.map (cn-coe c) (cn? e)
cn? (app {q = G.Many} f x) = cnApp (cn? f) (cn? x)
  where
    cnApp : Maybe (CN f) → Maybe (CN x) → Maybe (CN (app f x))
    cnApp (just c) (just d) = just (cn-app c d)
    {-# CATCHALL #-}
    cnApp _ _ = nothing
{-# CATCHALL #-}
cn? e            = nothing

fda? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Maybe (FDA e)
fda? (app {q = G.Many} f x) = fdaOf (fdc? f) (fa? x)
  where
    fdaOf : Maybe (FDC f) → Maybe (FA x) → Maybe (FDA (app f x))
    fdaOf (just c) (just a) = just (fda c a)
    {-# CATCHALL #-}
    fdaOf _ _ = nothing
{-# CATCHALL #-}
fda? e                      = nothing

-- a read that is a lent fold's answer, called with its accumulator (or a closed function of one)
foldsA : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Rd e → Bool
foldsA (rd-foldA c d)  = true
-- (plan 0.159 arm 6: a lent fold's answer is fresh as an accumulator fold's is: `foldlL (mapL xs)` a read)
foldsA (rd-fold c p)   = true
foldsA (rd-foldN c d)  = true
foldsA (rd-closed c d) = true
foldsA (rd-coe c d)    = foldsA d
{-# CATCHALL #-}
foldsA d               = false

rd? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Maybe (Rd e)
rd? (int z)     = just (rd-int z)
rd? (float d)   = just (rd-float d)
rd? (num h o e) = Data.Maybe.map (rd-num h o) (rd? e)
rd? (coerce c e) = Data.Maybe.map (rd-coe c) (rd? e)
rd? (pair a b)  = rdPair (rd? a) (rd? b)
  where
    rdPair : Maybe (Rd a) → Maybe (Rd b) → Maybe (Rd (pair a b))
    rdPair (just x) (just y) = just (rd-pair x y)
    {-# CATCHALL #-}
    rdPair _ _ = nothing
rd? (app {q = G.Many} f x) = rdF (fda? f) (rd? x)
  where
    rdC : Maybe (CL f) → Maybe (Rd x) → Maybe (Rd (app f x))
    rdC (just c) (just y) = just (rd-call c y)
    {-# CATCHALL #-}
    rdC _ _ = nothing
    rdA : Maybe (Pth f) → Maybe (Rd x) → Maybe (Rd (app f x))
    rdA (just p) (just y) = just (rd-app p y)
    rdA (just p) nothing  = nothing
    rdA nothing  my       = rdC (cl? f) my
    rdApp : Maybe (FDC f) → Maybe (FA x) → Maybe (Pth f) → Maybe (Rd x) → Maybe (Rd (app f x))
    rdApp (just c) (just px) mp my = just (rd-fold c px)
    rdApp (just c) nothing   mp my = rdA mp my
    rdApp nothing  mx        mp my = rdA mp my
    rdCl : Maybe (CN f) → Rd x → Maybe (Rd (app f x))
    rdCl (just c) y = just (rd-closed c y)
    rdCl nothing  y = rdApp (fdc? f) (fa? x) (pth? f) (just y)
    rdF : Maybe (FDA f) → Maybe (Rd x) → Maybe (Rd (app f x))
    rdF (just c) (just y) = just (rd-foldA c y)
    rdF (just c) nothing  = Data.Maybe.map (rd-foldN c) (cn? x)
    rdF nothing  (just y) = if foldsA y then rdCl (cn? f) y else rdApp (fdc? f) (fa? x) (pth? f) (just y)
    rdF nothing  nothing  = rdApp (fdc? f) (fa? x) (pth? f) nothing
{-# CATCHALL #-}
rd? e           = Data.Maybe.map rd-path (pth? e)

-- ★ plan 0.157 S2: a read copies out what it reads (`bcopy`), so it is a
-- read IN PLACE only where that is words: at a type whose values own no cells.
-- A value with cells is moved (split off) instead — a deep copy never pays for
-- a read, and a value used once is not copied at all.
flat? : ∀ {m} → Ty m → Bool
flat? ST.Unit      = true
flat? ST.Void      = true
flat? ST.Int       = true
flat? ST.Float     = true
flat? (A ST.* B)   = flat? A ∧ flat? B
flat? (A ST.+ B)   = flat? A ∧ flat? B
{-# CATCHALL #-}
flat? _            = false

-- (D495: tested at what is copied out, each path's end; a call's closure is not copied)
flatRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Rd e → Bool
flatRd {A = A} (rd-path d) = flat? A
flatRd (rd-int z)      = true
flatRd (rd-float d)    = true
flatRd (rd-num h o d)  = flatRd d
flatRd (rd-pair da db) = flatRd da ∧ flatRd db
flatRd (rd-coe c d)    = flatRd d
flatRd (rd-app p d)    = flatRd d
flatRd (rd-call c d)   = flatRd d
flatRd (rd-fold c p)   = true
flatRd (rd-foldA c d)  = flatRd d
flatRd (rd-foldN c d)  = true
flatRd (rd-closed c d) = flatRd d

-- a read that calls a closure
appRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Rd e → Bool
appRd (rd-path d)     = false
appRd (rd-int z)      = false
appRd (rd-float d)    = false
appRd (rd-num h o d)  = appRd d
appRd (rd-pair da db) = appRd da ∨ appRd db
appRd (rd-coe c d)    = appRd d
appRd (rd-app p d)    = true
-- (a definition's label is no closure: no environment for a lent call to copy, D495's gate does not apply)
appRd (rd-call c d)   = appRd d
-- (D522: the fold lends its algebra as the owned fold does: no cost to gate)
appRd (rd-fold c p)   = false
appRd (rd-foldA c d)  = appRd d
appRd (rd-foldN c d)  = false
appRd (rd-closed c d) = appRd d

keepRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Bool → Maybe (Rd e) → Maybe (Rd e)
keepRd calls (just d) = if flatRd d ∧ (not (appRd d) ∨ calls) then just d else nothing
keepRd calls nothing  = nothing

-- (the reads of D477: no call)
rdw? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Maybe (Rd e)
rdw? e = keepRd false (rd? e)

-- ★ D495, D518, D521: two uses share cells only where the split copies a part
-- that owns cells (disjoint parts are moved apart, not copied): read off the
-- split's own word, so the routing decision exists once.
ovl? : ∀ {m} {A : Ty m} → LU A → LU A → Bool
ovl? u v = cpC (spSR u v)

sharedP? : ∀ {m n} {Γ : Ctx m n} → PUse Γ → PUse Γ → Bool
sharedP? []             []             = false
sharedP? (just u ∷ P)   (just v ∷ Q)   = ovl? u v ∨ sharedP? P Q
sharedP? (nothing ∷ P)  (y ∷ Q)        = sharedP? P Q
sharedP? (just u ∷ P)   (nothing ∷ Q)  = sharedP? P Q

-- ★ (plan 0.159, the hand-gap sweep S5) A READ THAT WALKS A STRUCTURE (a fold) is taken in place only beside a use that
-- shares cells with it (`P`, `Q` the two sides' uses). Where nothing is shared the split moves the structure to the
-- walk, which frees it as it goes; lent, it was walked and then freed in a second pass (`sumL (flattenT t nil) % 256`:
-- the literal 256 made the tree a borrow). A read of words stays in place on either side.
walksRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Rd e → Bool
walksRd (rd-path d)     = false
walksRd (rd-int z)      = false
walksRd (rd-float d)    = false
walksRd (rd-num h o d)  = walksRd d
walksRd (rd-pair da db) = walksRd da ∨ walksRd db
walksRd (rd-coe c d)    = walksRd d
walksRd (rd-app p d)    = walksRd d
walksRd (rd-call c d)   = walksRd d
walksRd (rd-fold c p)   = true
walksRd (rd-foldA c d)  = true
walksRd (rd-foldN c d)  = true
walksRd (rd-closed c d) = walksRd d

whereShared : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Bool → Maybe (Rd e) → Maybe (Rd e)
whereShared true  md       = md
whereShared false (just d) = if walksRd d then nothing else just d
whereShared false nothing  = nothing

rdo? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (P Q : PUse Γ) (e : Expr Γ Ψ A) → Maybe (Rd e)
rdo? P Q e = whereShared (sharedP? P Q) (rdw? e)

-- the parts a use reaches own cells
capCellsP? : ∀ {m n} {Γ : Ctx m n} → PUse Γ → Bool
capCellsP? []           = false
capCellsP? (nothing ∷ P) = capCellsP? P
capCellsP? (just u ∷ P)  = not (flat? (rt u)) ∨ capCellsP? P

-- a read that may call: only where it saves the copy of a part with cells both sides reach
-- (a lent call of a closure that owns its environment copies that environment)
rdx? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (P Q : PUse Γ) (e : Expr Γ Ψ A) → Maybe (Rd e)
rdx? P Q e = if sharedP? P Q then keepRd true (rd? e) else nothing

-- a lambda's body as a read of its captures and argument: only where the parts of the
-- captures it reaches (`P`) own cells
rdl? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {q′} (P : PUse Γ) (e : Expr (Γ SC.▸ A) (q′ ∷ Ψ) B) → Maybe (Rd e)
rdl? P e = if capCellsP? P then keepRd true (rd? e) else nothing

------------------------------------------------------------------------
-- 5b′. ★ D518: WHICH PARTS AN EXPRESSION REACHES (`pu`), clause for clause `Lq`.
-- A path (`fst (snd x)`) reaches one part of its variable; a lent read of it
-- walks the slot as far as the slot still holds both components.
------------------------------------------------------------------------

-- a path's variable, and its route from the variable's type, root first
pvar : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Pth e → Data.Fin.Fin n
pvar (p-var i)  = i
pvar (p-fst d)  = pvar d
pvar (p-snd d)  = pvar d
pvar (p-mfst d) = pvar d
pvar (p-msnd d) = pvar d

pcOf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e) → PC (SC.lookup Γ (pvar d)) A
pcOf (p-var i)  = here
pcOf (p-fst d)  = snocL (pcOf d)
pcOf (p-snd d)  = snocR (pcOf d)
pcOf (p-mfst d) = snocL (pcOf d)
pcOf (p-msnd d) = snocR (pcOf d)

-- the path's use of the context
pathPU : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Pth e → PUse Γ
pathPU d = pathAt (pvar d) (plug (pcOf d))

-- a path's use where the expression is a path, else the given one
orPath : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Maybe (Pth e) → PUse Γ → PUse Γ
orPath (just d) P = pathPU d
orPath nothing  P = P

-- a structure map that is a projection of a path is a path
mpath? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (mp : Map A B) {x : Expr Γ Ψ A}
       → Maybe (Pth x) → Maybe (Pth (morph-app mp x))
mpath? mp-fst (just d) = just (p-mfst d)
mpath? mp-snd (just d) = just (p-msnd d)
{-# CATCHALL #-}
mpath? mp     _        = nothing

-- ★ the parts each variable an expression reaches
pu : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → PUse Γ
pu (var i)                    = pathAt i whole
pu (lam q p e)                = tlP (pu e)
pu (app {q = G.Zero} f x)     = pu f
pu (app {q = G.One} f x)      = pu f +ᵖ pu x
pu (app {q = G.Many} f x)     = pu f +ᵖ pu x
pu (effApp {q = G.Zero} f x)  = pu f
pu (effApp {q = G.One} f x)   = pu f +ᵖ pu x
pu (effApp {q = G.Many} f x)  = pu f +ᵖ pu x
pu (pair a b)                 = pu a +ᵖ pu b
pu (fst' p)                   = orPath (pth? (fst' p)) (pu p)
pu (snd' p)                   = orPath (pth? (snd' p)) (pu p)
pu (inl' a)                   = pu a
pu (inr' b)                   = pu b
pu (case' s l r)              = pu s +ᵖ (tlP (pu l) +ᵖ tlP (pu r))
pu unit                       = zeroP
pu (absurd v)                 = pu v
pu (let' {q = G.Zero} e1 e2)  = tlP (pu e2)
pu (let' {q = G.One} e1 e2)   = tlP (pu e2) +ᵖ pu e1
pu (let' {q = G.Many} e1 e2)  = tlP (pu e2) +ᵖ pu e1
pu (int z)                    = zeroP
pu (float d)                  = zeroP
pu (num h o e)                = pu e
pu (coerce c f)               = pu f
pu (sigOp name c)             = zeroP
pu (closure name)             = zeroP
pu (poly name T)              = zeroP
pu (closed e)                 = zeroP
pu (lift-morphism mp)         = zeroP
pu (morph-app mp x)           = orPath (mpath? mp (pth? x)) (pu x)
pu (comp' f g)                = pu f +ᵖ pu g
pu (copair' f g)              = pu f +ᵖ pu g
pu (fork' f g)                = pu f +ᵖ pu g
pu (curry' f)                 = pu f
pu (cata w alg)               = pu alg
pu (ana w coalg)              = pu coalg
pu (loop round)               = pu round

-- a path is found
pth?-just : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e) → pth? e ≡ just d
pth?-just (p-var i)  = refl
pth?-just (p-fst d)  = cong (Data.Maybe.map p-fst) (pth?-just d)
pth?-just (p-snd d)  = cong (Data.Maybe.map p-snd) (pth?-just d)
pth?-just (p-mfst d) = cong (Data.Maybe.map p-mfst) (pth?-just d)
pth?-just (p-msnd d) = cong (Data.Maybe.map p-msnd) (pth?-just d)

-- ★ a path reaches its path's part
pu-path : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e) → pu e ≡ pathPU d
pu-path (p-var i)            = refl
pu-path (p-fst {p = p} d) = cong (λ md → orPath md (pu p)) (pth?-just (p-fst d))
pu-path (p-snd {p = p} d) = cong (λ md → orPath md (pu p)) (pth?-just (p-snd d))
pu-path (p-mfst {p = x} d) = cong (λ md → orPath (mpath? mp-fst md) (pu x)) (pth?-just d)
pu-path (p-msnd {p = x} d) = cong (λ md → orPath (mpath? mp-snd md) (pu x)) (pth?-just d)

-- ★ a path usage AGREES with the expression's usage: the same variables present
agree-path : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e) → Agree (pathPU d) Ψ
agree-path {Γ = Γ} (p-var i) = PU.agree-pathAt {Γ = Γ} i whole
agree-path {Γ = Γ} (p-fst d) = PU.agree-pathAt′ {Γ = Γ} (pvar d) (plug (pcOf d)) (plug (snocL (pcOf d))) (agree-path d)
agree-path {Γ = Γ} (p-snd d) = PU.agree-pathAt′ {Γ = Γ} (pvar d) (plug (pcOf d)) (plug (snocR (pcOf d))) (agree-path d)
agree-path {Γ = Γ} (p-mfst d) =
  subst (λ P → Agree P _) (PU.zero-+ᵖ (pathPU (p-mfst d)))
        (PU.agree-+ PU.agree-zero (PU.agree-*Many (PU.agree-pathAt′ {Γ = Γ} (pvar d) (plug (pcOf d)) (plug (snocL (pcOf d))) (agree-path d))))
agree-path {Γ = Γ} (p-msnd d) =
  subst (λ P → Agree P _) (PU.zero-+ᵖ (pathPU (p-msnd d)))
        (PU.agree-+ PU.agree-zero (PU.agree-*Many (PU.agree-pathAt′ {Γ = Γ} (pvar d) (plug (pcOf d)) (plug (snocR (pcOf d))) (agree-path d))))

agree-or : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (md : Maybe (Pth e)) {P : PUse Γ}
         → Agree P Ψ → Agree (orPath md P) Ψ
agree-or (just d) a = agree-path d
agree-or nothing  a = a

agree : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Agree (pu e) Ψ
agree {Γ = Γ} (var i)        = PU.agree-pathAt {Γ = Γ} i whole
agree (lam q p e)            = PU.agree-tl (agree e)
agree (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = G.Zero} f x) = subst (Agree (pu f)) (sym (erase-arg-usage Ψ₁ Ψ₂)) (agree f)
agree (app {q = G.One} f x)  = PU.agree-+ (agree f) (PU.agree-*One (agree x))
agree (app {q = G.Many} f x) = PU.agree-+ (agree f) (PU.agree-*Many (agree x))
agree (effApp {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = G.Zero} f x) = subst (Agree (pu f)) (sym (erase-arg-usage Ψ₁ Ψ₂)) (agree f)
agree (effApp {q = G.One} f x)  = PU.agree-+ (agree f) (PU.agree-*One (agree x))
agree (effApp {q = G.Many} f x) = PU.agree-+ (agree f) (PU.agree-*Many (agree x))
agree (pair a b)             = PU.agree-+ (agree a) (agree b)
agree (fst' p)               = agree-or (pth? (fst' p)) (agree p)
agree (snd' p)               = agree-or (pth? (snd' p)) (agree p)
agree (inl' a)               = agree a
agree (inr' b)               = agree b
agree (case' s l r)          = PU.agree-+ (agree s) (PU.agree-⊔ (PU.agree-tl (agree l)) (PU.agree-tl (agree r)))
agree unit                   = PU.agree-zero
agree (absurd v)             = agree v
agree (let' {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {q = G.Zero} e1 e2) = subst (Agree (tlP (pu e2))) (sym (erase-arg-usage Ψ₂ Ψ₁)) (PU.agree-tl (agree e2))
agree (let' {q = G.One} e1 e2)  = PU.agree-+ (PU.agree-tl (agree e2)) (PU.agree-*One (agree e1))
agree (let' {q = G.Many} e1 e2) = PU.agree-+ (PU.agree-tl (agree e2)) (PU.agree-*Many (agree e1))
agree (int z)                = PU.agree-zero
agree (float d)              = PU.agree-zero
agree (num h o e)            = agree e
agree (coerce c f)           = agree f
agree (sigOp name c)         = PU.agree-zero
agree (closure name)         = PU.agree-zero
agree (poly name T)          = PU.agree-zero
agree (closed e)             = PU.agree-zero
agree (lift-morphism mp)     = PU.agree-zero
agree (morph-app mp x)       =
  agree-or (mpath? mp (pth? x)) (subst (λ P → Agree P _) (PU.zero-+ᵖ (pu x)) (PU.agree-+ PU.agree-zero (PU.agree-*Many (agree x))))
agree (comp' f g)            = PU.agree-+ (agree f) (PU.agree-*Many (agree g))
agree (copair' f g)          = PU.agree-+ (agree f) (agree g)
agree (fork' f g)            = PU.agree-+ (agree f) (agree g)
agree (curry' f)             = agree f
agree (cata w alg)           = PU.agree-*Many (agree alg)
agree (ana w coalg)          = PU.agree-*Many (agree coalg)
agree (loop round)           = PU.agree-*Many (agree round)

------------------------------------------------------------------------
-- 5c. ★ D481 (B1): WHAT EVALUATES AT ONCE. The IR builds both arms of a case
-- combinator before the case (`copairIR ∘ ⟨ f , g ⟩`). An arm whose evaluation
-- returns at once and emits nothing — a closure built, a variable read, a
-- literal function applied whose body is such — may instead be built inside
-- the branch that uses it: the same meaning, and the context the arms share
-- is DISTRIBUTED to the two branches, not split (no `dup`).
------------------------------------------------------------------------

mutual
  -- an expression that evaluates at once, emitting nothing
  data Im {m} : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set where
    im-var    : ∀ {n} {Γ : Ctx m n} (i : Data.Fin.Fin n) → Im (var {Γ = Γ} i)
    im-lam    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {q′ π A B q} {p} {e : Expr (Γ SC.▸ A) (q′ ∷ Ψ) B}
              → Im (lam {Ψ = Ψ} {q' = q′} {π = π} q p e)
    im-closed : ∀ {n} {Γ : Ctx m n} {A} {e : Expr SC.∅ [] A} → Im e → Im (closed {Γ = Γ} e)
    im-coe    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A B} (c : A <: B) {e : Expr Γ Ψ A} → Im e → Im (coerce c e)
    im-app1   : ∀ {n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.One G.pure ] B)} {x : Expr Γ Ψ₂ A}
              → ImF f → Im x → Im (app f x)
    im-appω   : ∀ {n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {x : Expr Γ Ψ₂ A}
              → ImF f → Im x → Im (app f x)
    -- ★ D522 (A1): literals, arithmetic (a pure primitive: D055), pairs, projections, injections
    im-int    : ∀ {n} {Γ : Ctx m n} z → Im (int {Γ = Γ} z)
    im-float  : ∀ {n} {Γ : Ctx m n} d → Im (float {Γ = Γ} d)
    im-unit   : ∀ {n} {Γ : Ctx m n} → Im (unit {Γ = Γ})
    im-num    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A U k} (h : Has A U) (o : Sym U k) {e : Expr Γ Ψ (Th.symDom A k)}
              → Im e → Im (num h o e)
    im-pair   : ∀ {n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B} {a : Expr Γ Ψ₁ A} {b : Expr Γ Ψ₂ B} → Im a → Im b → Im (pair a b)
    im-fst    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A B} {p : Expr Γ Ψ (A ST.* B)} → Im p → Im (fst' p)
    im-snd    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A B} {p : Expr Γ Ψ (A ST.* B)} → Im p → Im (snd' p)
    im-mfst   : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A B} {p : Expr Γ Ψ (A ST.* B)} → Im p → Im (morph-app mp-fst p)
    im-msnd   : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A B} {p : Expr Γ Ψ (A ST.* B)} → Im p → Im (morph-app mp-snd p)
    im-inl    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A B} {a : Expr Γ Ψ A} → Im a → Im (inl' {B = B} a)
    im-inr    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A B} {b : Expr Γ Ψ B} → Im b → Im (inr' {A = A} b)

  -- a function that evaluates at once to a closure whose application returns at once
  data ImF {m} : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} → Expr Γ Ψ T → Set where
    imf-lam    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {q′ π A B q} {p} {e : Expr (Γ SC.▸ A) (q′ ∷ Ψ) B}
               → Im e → ImF (lam {Ψ = Ψ} {q' = q′} {π = π} q p e)
    imf-closed : ∀ {n} {Γ : Ctx m n} {T} {e : Expr SC.∅ [] T} → ImF e → ImF (closed {Γ = Γ} e)
    -- ★ D522 (A1): a void-free conversion (the identity, moved), and a case combinator
    imf-coe    : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {X Y} (c : X <: Y) (vf : VoidFree c) → voidFree? c ≡ yes vf
               → {f : Expr Γ Ψ X} → ImF f → ImF (coerce c f)
    imf-copair : ∀ {n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B C π} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many π ] C)}
                   {g : Expr Γ Ψ₂ (B ⇒[ G.mk-kind G.Many π ] C)} → ImF f → ImF g → ImF (copair' f g)
    -- (prototype, M-Bridge (a)) a named definition at a pure arrow: its purity is its type's, so its
    -- call commutes with any computation (D250) as a lambda's does; no closure built (D522)
    -- a named definition at a pure arrow whose argument type is `Total` (`ClT`)
    imf-cl     : ∀ {n} {Γ : Ctx m n} {Ψ : Usage n} {A B} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (c : CL f) → ClT c → ImF f

both : ∀ {X Y Z : Set} → (X → Y → Z) → Maybe X → Maybe Y → Maybe Z
both h (just x) (just y) = just (h x y)
{-# CATCHALL #-}
both h _ _ = nothing

mutual
  im? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Maybe (Im e)
  im? (var i)                 = just (im-var i)
  im? (lam q p e)             = just im-lam
  im? (closed e)              = Data.Maybe.map im-closed (im? e)
  im? (coerce c e)            = Data.Maybe.map (im-coe c) (im? e)
  im? (app {q = G.One} f x)   = both im-app1 (imf? f) (im? x)
  im? (app {q = G.Many} f x)  = both im-appω (imf? f) (im? x)
  im? (int z)                 = just (im-int z)
  im? (float d)               = just (im-float d)
  im? unit                    = just im-unit
  im? (num h o e)             = Data.Maybe.map (im-num h o) (im? e)
  im? (pair a b)              = both im-pair (im? a) (im? b)
  im? (fst' p)                = Data.Maybe.map im-fst (im? p)
  im? (snd' p)                = Data.Maybe.map im-snd (im? p)
  im? (morph-app mp-fst p)    = Data.Maybe.map im-mfst (im? p)
  im? (morph-app mp-snd p)    = Data.Maybe.map im-msnd (im? p)
  im? (inl' a)                = Data.Maybe.map im-inl (im? a)
  im? (inr' b)                = Data.Maybe.map im-inr (im? b)
  {-# CATCHALL #-}
  im? _                       = nothing

  imf? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} (f : Expr Γ Ψ T) → Maybe (ImF f)
  imf? (lam q p e) = Data.Maybe.map imf-lam (im? e)
  imf? (closed e)  = Data.Maybe.map imf-closed (imf? e)
  imf? (coerce c f) = imfCoe c (voidFree? c) refl f
  imf? (copair' f g) = both imf-copair (imf? f) (imf? g)
  {-# CATCHALL #-}
  imf? f           = imfCl f

  imfCl : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} (f : Expr Γ Ψ T) → Maybe (ImF f)
  imfCl {T = A ⇒[ G.mk-kind G.Many (G.fin G.pureᶠ) ] B} f = imfClT (cl? f)
  {-# CATCHALL #-}
  imfCl f = nothing

  imfClT : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} → Maybe (CL f) → Maybe (ImF f)
  imfClT (just c) = Data.Maybe.map (imf-cl c) (clT? c)
  imfClT nothing  = nothing

  imfCoe : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {X Y : Ty m} (c : X <: Y) (d : Relation.Nullary.Dec (VoidFree c)) → voidFree? c ≡ d
         → (f : Expr Γ Ψ X) → Maybe (ImF (coerce c f))
  imfCoe c (yes vf) h f = Data.Maybe.map (imf-coe c vf h) (imf? f)
  imfCoe c (no _)   h f = nothing

-- a case combinator whose arms evaluate at once
data CP {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {T : Ty m} → Expr Γ Ψ T → Set where
  cp : ∀ {Ψ₁ Ψ₂ : Usage n} {A B C π} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many π ] C)} {g : Expr Γ Ψ₂ (B ⇒[ G.mk-kind G.Many π ] C)}
     → Im f → Im g → CP (copair' f g)

-- ★ D522 (A1): a read that returns at once (no closure from the context called: a
-- grade-blind value does not carry its purity), so it commutes with any computation
-- (D250, the Freyd reading): a pair may read its SECOND component before the first
AlgIm : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} → FDC f → Set
AlgIm (fdc (fc wf alg n))            = ImF alg
AlgIm (fdc-coe _ _ _ (fc wf alg n)) = ImF alg

algIm? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (c : FDC f) → Maybe (AlgIm c)
algIm? (fdc (fc wf alg n))            = imf? alg
algIm? (fdc-coe _ _ _ (fc wf alg n)) = imf? alg

data PRd {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Rd e → Set where
  pr-path  : ∀ {Ψ A} {e : Expr Γ Ψ A} {d : Pth e} → PRd (rd-path d)
  pr-int   : ∀ {z} → PRd (rd-int {Γ = Γ} z)
  pr-float : ∀ {d} → PRd (rd-float {Γ = Γ} d)
  pr-num   : ∀ {Ψ A U k} {h : Has A U} {o : Sym U k} {e : Expr Γ Ψ (Th.symDom A k)} {d : Rd e} → PRd d → PRd (rd-num h o d)
  pr-pair  : ∀ {Ψ₁ Ψ₂ A B} {a : Expr Γ Ψ₁ A} {b : Expr Γ Ψ₂ B} {da : Rd a} {db : Rd b} → PRd da → PRd db → PRd (rd-pair da db)
  pr-coe   : ∀ {Ψ A B} {c : A <: B} {e : Expr Γ Ψ A} {d : Rd e} → PRd d → PRd (rd-coe c d)
  pr-fold  : ∀ {Ψ₁ Ψ₂ A B} {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {x : Expr Γ Ψ₂ A} {c : FDC f} {a : FA x}
           → AlgIm c → PRd (rd-fold c a)

prd? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Rd e) → Maybe (PRd d)
prd? (rd-path d)     = just pr-path
prd? (rd-int z)      = just pr-int
prd? (rd-float d)    = just pr-float
prd? (rd-num h o d)  = Data.Maybe.map pr-num (prd? d)
prd? (rd-pair da db) = both pr-pair (prd? da) (prd? db)
prd? (rd-coe c d)    = Data.Maybe.map pr-coe (prd? d)
prd? (rd-app p d)    = nothing
prd? (rd-call c d)   = nothing
prd? (rd-fold c a)   = Data.Maybe.map pr-fold (algIm? c)
prd? (rd-foldA c d)  = nothing
prd? (rd-foldN c d)  = nothing
prd? (rd-closed c d) = nothing

-- which component of a pair is read in place: the first (D477), else the second when its read is pure
data PairRd {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (a : Expr Γ Ψ₁ A) (b : Expr Γ Ψ₂ B) : Set where
  pr-fst : Rd a → PairRd a b
  pr-snd : (d : Rd b) → PRd d → PairRd a b

prSnd : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} {a : Expr Γ Ψ₁ A} {b : Expr Γ Ψ₂ B} → Maybe (Rd b) → Maybe (PairRd a b)
prSnd (just d) = Data.Maybe.map (pr-snd d) (prd? d)
prSnd nothing  = nothing

-- ★ (plan 0.159 arm 6) a read that BUILDS: a lent fold whose answer owns cells, somewhere in it (each such read allocates
-- the answer afresh, where the other order would consume the structure in place)
buildsRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Rd e → Bool
buildsRd (rd-path d)           = false
buildsRd (rd-int z)            = false
buildsRd (rd-float d)          = false
buildsRd (rd-num h o d)        = buildsRd d
buildsRd (rd-pair da db)       = buildsRd da ∨ buildsRd db
buildsRd (rd-coe c d)          = buildsRd d
buildsRd (rd-app p d)          = buildsRd d
buildsRd (rd-call c d)         = buildsRd d
buildsRd {A = B} (rd-fold c p) = not (flat? B)
buildsRd (rd-foldA c d)        = buildsRd d
buildsRd (rd-foldN c d)        = false
buildsRd (rd-closed c d)       = buildsRd d

prFst : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} {a : Expr Γ Ψ₁ A} {b : Expr Γ Ψ₂ B} → Maybe (Rd b) → Maybe (Rd a) → Maybe (PairRd a b)
-- (a first component's read that builds is taken only where the second's is none: `chkL (mapL xs) + sumL xs` reads
-- the sum first, the map then in place)
prFst {a = a} {b} mb (just d) = if buildsRd d then orFst (prSnd mb) else just (pr-fst d)
  where
    orFst : Maybe (PairRd a b) → Maybe (PairRd a b)
    orFst (just q) = just q
    orFst nothing  = just (pr-fst d)
prFst mb nothing  = prSnd mb

pairRd? : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (a : Expr Γ Ψ₁ A) (b : Expr Γ Ψ₂ B) → Maybe (PairRd a b)
pairRd? a b = prFst (rdo? (pu a) (pu b) b) (rdo? (pu a) (pu b) a)

cp? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} (e : Expr Γ Ψ T) → Maybe (CP e)
cp? (copair' f g) = both cp (im? f) (im? g)
{-# CATCHALL #-}
cp? _ = nothing

------------------------------------------------------------------------
-- 5d. ★ D494: A FORK'S ARMS, BY WHAT THEY TAKE OF THE ARGUMENT. A fork
-- `pair f g` applied to `x` ran `f x` and `g x` on two copies of `x` (`dup`).
-- An arm that is a projection, or a closure after one (`h . fst`), takes only
-- that part: arms on the two halves of a pair split it (no copy), an arm that
-- reads a half without cells copies that half's words (a read, D477), and
-- only two arms that need the same cells still copy them. A projection runs
-- nothing, so taking it first keeps the arms' order.
------------------------------------------------------------------------

-- a projection: a map that only takes a part
data IsPj {m} : ∀ {A B : Ty m} → Map A B → Set where
  pj-id  : ∀ {A} → IsPj (mp-id {A = A})
  pj-fst : ∀ {A B} → IsPj (mp-fst {A = A} {B = B})
  pj-snd : ∀ {A B} → IsPj (mp-snd {A = A} {B = B})

pj? : ∀ {m} {A B : Ty m} (mp : Map A B) → Maybe (IsPj mp)
pj? mp-id  = just pj-id
pj? mp-fst = just pj-fst
pj? mp-snd = just pj-snd
{-# CATCHALL #-}
pj? _      = nothing

-- a projection as a closure (`lift-morphism`)
data PjL {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {T : Ty m} → Expr Γ Ψ T → Set where
  pjl : ∀ {A B π} {mp : Map A B} → IsPj mp → PjL (lift-morphism {Γ = Γ} {π = π} mp)

pjl? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} (e : Expr Γ Ψ T) → Maybe (PjL e)
pjl? (lift-morphism mp) = Data.Maybe.map pjl (pj? mp)
{-# CATCHALL #-}
pjl? _ = nothing

-- an arm: a projection, or a closure after one
data Arm {m n} {Γ : Ctx m n} : ∀ {Ψ : Usage n} {T : Ty m} → Expr Γ Ψ T → Set where
  arm-map  : ∀ {Ψ T} {f : Expr Γ Ψ T} → PjL f → Arm f
  arm-comp : ∀ {Ψ₁ Ψ₂ A B C π} (h : Expr Γ Ψ₁ (B ⇒[ G.mk-kind G.Many π ] C)) {g : Expr Γ Ψ₂ (A ⇒[ G.mk-kind G.Many π ] B)}
           → PjL g → Arm (comp' h g)

arm? : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} (f : Expr Γ Ψ T) → Maybe (Arm f)
arm? (lift-morphism mp) = Data.Maybe.map arm-map (pjl? (lift-morphism mp))
arm? (comp' h g)        = Data.Maybe.map (arm-comp h) (pjl? g)
{-# CATCHALL #-}
arm? _ = nothing

module _ {L : Cx} where

  -- ★ D518: a path's end read inside a slot that holds (at least) the parts the
  -- path reaches: a projection runs only where the slot still holds both components
  navC : ∀ {m} {A B : Ty m} {X C : LTy} (pc : PC A B) {u : LU A} → plug pc ⊑ₗ u
       → Tm L (ty B) X C → Tm L (ty (rt u)) X C
  navC here     ⊑w      t = t
  navC (inL pc) ⊑w      t = bfst (navC pc ⊑w t)
  navC (inL pc) (⊑L s)  t = navC pc s t
  navC (inL pc) (⊑LB s) t = bfst (navC pc s t)
  navC (inR pc) ⊑w      t = bsnd (navC pc ⊑w t)
  navC (inR pc) (⊑R s)  t = navC pc s t
  navC (inR pc) (⊑RB s) t = bsnd (navC pc s t)

  k-navC : ∀ {m} {A B : Ty m} {X C : LTy} (pc : PC A B) {u : LU A} (s : plug pc ⊑ₗ u)
         {t : Tm L (ty B) X C} → Blk t → Blk (navC pc s t)
  k-navC here     ⊑w      β = β
  k-navC (inL pc) ⊑w      β = k-fst (k-navC pc ⊑w β)
  k-navC (inL pc) (⊑L s)  β = k-navC pc s β
  k-navC (inL pc) (⊑LB s) β = k-fst (k-navC pc s β)
  k-navC (inR pc) ⊑w      β = k-snd (k-navC pc ⊑w β)
  k-navC (inR pc) (⊑R s)  β = k-navC pc s β
  k-navC (inR pc) (⊑RB s) β = k-snd (k-navC pc s β)

  -- the variable's slot, inside a lent context, walked along the path: `t` reads its end
  lvNav : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {B : Ty m} {X C : LTy} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
        → pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ → Tm L (ty B) X C → Tm L (Co⁺ Γ Φ) X C
  lvNav {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            t = bsnd (navC pc r t)
  lvNav {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) t = lvNav {Γ = Γ} i pc s t
  lvNav {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  t = bfst (lvNav {Γ = Γ} i pc s t)

  k-lvNav : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {B : Ty m} {X C : LTy} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
          (s : pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ) {t : Tm L (ty B) X C} → Blk t → Blk (lvNav {Γ = Γ} i pc s t)
  k-lvNav {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            β = k-snd (k-navC pc r β)
  k-lvNav {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) β = k-lvNav {Γ = Γ} i pc s β
  k-lvNav {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  β = k-fst (k-lvNav {Γ = Γ} i pc s β)

  -- a path's end, inside a lent context: `t` reads it
  Rp : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {X C : LTy} {e : Expr Γ Ψ A} (d : Pth e)
     → pathPU d ⊑ᵖ Φ → Tm L (ty A) X C → Tm L (Co⁺ Γ Φ) X C
  Rp {Γ = Γ} d s t = lvNav {Γ = Γ} (pvar d) (pcOf d) s t

  k-Rp : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {X C : LTy} {e : Expr Γ Ψ A} (d : Pth e)
       (s : pathPU d ⊑ᵖ Φ) {t : Tm L (ty A) X C} → Blk t → Blk (Rp {Γ = Γ} d s t)
  k-Rp {Γ = Γ} d s β = k-lvNav {Γ = Γ} (pvar d) (pcOf d) s β

  -- a read converted, as `coeR` converts a term
  coeRd : ∀ {m X} {A B : Ty m} (c : A <: B) → Relation.Nullary.Dec (VoidFree c) → Tm L X One (ty A) → Tm L X One (ty B)
  coeRd c (yes vf) t = cast refl (cong ⟪_⟫ (erase-eq c vf)) t
  coeRd c (no _)   t = blift (coeL c) ∘l t

  k-coeRd : ∀ {m X} {A B : Ty m} (c : A <: B) (d : Relation.Nullary.Dec (VoidFree c)) {t : Tm L X One (ty A)} → Blk t → Blk (coeRd c d t)
  k-coeRd c (yes vf) β = k-cast refl (cong ⟪_⟫ (erase-eq c vf)) β
  k-coeRd c (no _)   β = k-∘ (k-lift (k-coeL c)) β

  -- a path read's use, moved along its equation
  pthS : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e)
       → pu e ⊑ᵖ Φ → pathPU d ⊑ᵖ Φ
  pthS {Φ = Φ} d q = subst (λ P → P ⊑ᵖ Φ) (pu-path d) q

  -- ★ D494: a projection, under any lent environment
  pjT : ∀ {m E} {A B : Ty m} {mp : Map A B} → IsPj mp → Tm L E (ty A) (ty B)
  pjT pj-id  = lid
  pjT pj-fst = ρl ∘l (lid ⊗l drop)
  pjT pj-snd = lul ∘l (drop ⊗l lid)

  k-pjT : ∀ {m E} {A B : Ty m} {mp : Map A B} (p : IsPj mp) → Blk (pjT {E = E} p)
  k-pjT pj-id  = k-id
  k-pjT pj-fst = k-∘ k-ρ (k-⊗ k-id k-drop)
  k-pjT pj-snd = k-∘ k-lul (k-⊗ k-drop k-id)

  -- a half of a pair, read in place beside it: only that half is copied out
  -- (its words where it has no cells)
  rdFst : ∀ {E X Y} → Tm L E (X ⊗t Y) ((X ⊗t Y) ⊗t X)
  rdFst = lend (bsnd (bfst bcopy)) ∘l ρl⁻

  rdSnd : ∀ {E X Y} → Tm L E (X ⊗t Y) ((X ⊗t Y) ⊗t Y)
  rdSnd = lend (bsnd (bsnd bcopy)) ∘l ρl⁻

  k-rdFst : ∀ {E X Y} → Blk (rdFst {E} {X} {Y})
  k-rdFst = k-∘ (k-lend (k-snd (k-fst k-copy))) k-ρ⁻

  k-rdSnd : ∀ {E X Y} → Blk (rdSnd {E} {X} {Y})
  k-rdSnd = k-∘ (k-lend (k-snd (k-snd k-copy))) k-ρ⁻

  -- ★ the argument routed to two arms by their projections: the halves of a
  -- pair split, a half both need read beside the whole, a copy only where both
  -- take the same part
  splitP : ∀ {m E} {A Af Ag : Ty m} {pf : Map A Af} {pg : Map A Ag} → IsPj pf → IsPj pg
         → Tm L E (ty A) (ty Af ⊗t ty Ag)
  splitP pj-id  pj-id  = dup
  splitP pj-id  pj-fst = rdFst
  splitP pj-id  pj-snd = rdSnd
  splitP pj-fst pj-id  = lswap ∘l rdFst
  splitP (pj-fst {A = X} {B = Y}) pj-fst = dup ∘l pjT (pj-fst {A = X} {B = Y})
  splitP pj-fst pj-snd = lid
  splitP pj-snd pj-id  = lswap ∘l rdSnd
  splitP pj-snd pj-fst = lswap
  splitP (pj-snd {A = X} {B = Y}) pj-snd = dup ∘l pjT (pj-snd {A = X} {B = Y})

  k-splitP : ∀ {m E} {A Af Ag : Ty m} {pf : Map A Af} {pg : Map A Ag} (p : IsPj pf) (q : IsPj pg)
           → Blk (splitP {E = E} p q)
  k-splitP pj-id  pj-id  = k-dup
  k-splitP pj-id  pj-fst = k-rdFst
  k-splitP pj-id  pj-snd = k-rdSnd
  k-splitP pj-fst pj-id  = k-∘ k-swap k-rdFst
  k-splitP (pj-fst {A = X} {B = Y}) pj-fst = k-∘ k-dup (k-pjT (pj-fst {A = X} {B = Y}))
  k-splitP pj-fst pj-snd = k-id
  k-splitP pj-snd pj-id  = k-∘ k-swap k-rdSnd
  k-splitP pj-snd pj-fst = k-swap
  k-splitP (pj-snd {A = X} {B = Y}) pj-snd = k-∘ k-dup (k-pjT (pj-snd {A = X} {B = Y}))

------------------------------------------------------------------------
-- 6. ★★ THE BRIDGE: `Lq⟦_⟧`, clause for clause `elaborate`, a block.
------------------------------------------------------------------------

module _ {L : Cx} (rs : Rs L) where

  -- ★ D499: a closure whose body READS its captures (lent) beside its argument, then frees the
  -- argument: a lent call of it copies nothing
  readB : ∀ {X A B} (r : Tm L (X ⊗t A) One B) → Tm L X A B
  readB r = (lul ∘l (drop ⊗l lid)) ∘l lend r ∘l ρl⁻

  readClo : ∀ {X A B} (π : G.Purity) (r : Tm L (X ⊗t A) One B) → Blk r → LTm L X (Fn many (grade π) A B)
  readClo π r ρ = llamω (readB r) (gdL π (λ { refl → k-∘ (k-∘ k-lul (k-⊗ k-drop k-id)) (k-∘ (k-lend ρ) k-ρ⁻) }))

  -- ★ D522: the body a lambda's closure holds, run with no closure (β): the owned body, or the
  -- read body with the captures lent to it and freed after (`levω`'s convention for `readClo`)
  orBody : ∀ {R : Set} {X A B} (b : LTm L (X ⊗t A) B) → Maybe R → (R → Tm L (X ⊗t A) One B) → LTm L (X ⊗t A) B
  orBody b nothing  rt = b
  orBody b (just d) rt = lul ∘l (drop ⊗l lid) ∘l lend (bsnd (readB (rt d)))

  k-orBody : ∀ {R : Set} {X A B} {b : LTm L (X ⊗t A) B} → Blk b → (md : Maybe R) {rt : R → Tm L (X ⊗t A) One B}
           → (∀ d → Blk (rt d)) → Blk (orBody b md rt)
  k-orBody β nothing  kt = β
  k-orBody β (just d) kt = k-∘ k-lul (k-∘ (k-⊗ k-drop k-id) (k-lend (k-snd (k-∘ (k-∘ k-lul (k-⊗ k-drop k-id)) (k-∘ (k-lend (kt d)) k-ρ⁻)))))

  -- a lambda: read where its body is a read (`rdl?`), else its body owns the captures (`clo`)
  lamOr : ∀ {R : Set} {X A B} (π : G.Purity) (b : LTm L (X ⊗t A) B) → Blk b → Maybe R
        → (rt : R → Tm L (X ⊗t A) One B) → (∀ d → Blk (rt d)) → LTm L X (Fn many (grade π) A B)
  lamOr π b β nothing  rt kt = clo π b β
  lamOr π b β (just d) rt kt = readClo π (rt d) (kt d)

  k-lamOr : ∀ {R : Set} {X A B} (π : G.Purity) (b : LTm L (X ⊗t A) B) (β : Blk b) (md : Maybe R)
            (rt : R → Tm L (X ⊗t A) One B) (kt : ∀ d → Blk (rt d)) → Blk (lamOr π b β md rt kt)
  k-lamOr π b β nothing  rt kt = k-lamωᶜ
  k-lamOr π b β (just d) rt kt = k-lamω

  -- ★ D518: an erased binder has no slot (`agree`)
  bind0 : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) → hdP P ≡ nothing → LTm L (Co⁺ Γ (tlP P)) (Co⁺ (Γ SC.▸ A) P)
  bind0 (nothing ∷ P) refl = lid

  k-bind0 : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) (e : hdP P ≡ nothing) → Blk (bind0 {Γ = Γ} P e)
  k-bind0 (nothing ∷ P) refl = k-id

  -- a closed term, at the empty context's object
  atEmpty : ∀ {m B} (P : PUse {m} SC.∅) → LTm L (Co⁺ SC.∅ P) B → LTm L One B
  atEmpty [] t = t

  k-atEmpty : ∀ {m B} (P : PUse {m} SC.∅) {t : LTm L (Co⁺ SC.∅ P) B} → Blk t → Blk (atEmpty P t)
  k-atEmpty [] β = β

  -- ★ D522: the same beside an argument (a closed lambda's body: no captures)
  atEmpty⊗ : ∀ {m A B} (P : PUse {m} SC.∅) → LTm L (Co⁺ SC.∅ P ⊗t A) B → LTm L (One ⊗t A) B
  atEmpty⊗ [] t = t

  k-atEmpty⊗ : ∀ {m A B} (P : PUse {m} SC.∅) {t : LTm L (Co⁺ SC.∅ P ⊗t A) B} → Blk t → Blk (atEmpty⊗ P t)
  k-atEmpty⊗ [] β = β

  -- ★ D494: a fork's arm as the fork runs it: the projection it takes of the
  -- argument, what the fork's closure keeps for it, and its run on that part
  record ArmD {m n} (Γ : Ctx m n) (P : PUse Γ) (A B : Ty m) (π : G.Purity) : Set where
    constructor armD
    field
      Ap    : Ty m
      pm    : Map A Ap
      pj    : IsPj pm
      Ek    : LTy
      env   : LTm L (Co⁺ Γ P) Ek
      k-env : Blk env
      ap    : Tm L Ek (ty Ap) (ty B)
      k-ap  : ∀ {φ} → π ≡ G.fin φ → Blk ap

  -- the fork's body: the argument routed by the arms' projections, each arm run on its part
  forkB : ∀ {m n} {Γ : Ctx m n} {P₁ P₂ : PUse Γ} {A B C : Ty m} {π} (af : ArmD Γ P₁ A B π) (ag : ArmD Γ P₂ A C π)
        → Tm L (ArmD.Ek af ⊗t ArmD.Ek ag) (ty A) (ty B ⊗t ty C)
  forkB af ag = (bfst (ArmD.ap af) ⊗l bsnd (ArmD.ap ag)) ∘l splitP (ArmD.pj af) (ArmD.pj ag)

  k-forkB : ∀ {m n} {Γ : Ctx m n} {P₁ P₂ : PUse Γ} {A B C : Ty m} {π} (af : ArmD Γ P₁ A B π) (ag : ArmD Γ P₂ A C π)
          → ∀ {φ} → π ≡ G.fin φ → Blk (forkB af ag)
  k-forkB af ag e = k-∘ (k-⊗ (k-fst (ArmD.k-ap af e)) (k-snd (ArmD.k-ap ag e))) (k-splitP (ArmD.pj af) (ArmD.pj ag))

  -- the fork: a closure that reads what it keeps (`llamω`), over what each arm keeps
  forkL : ∀ {m n} {Γ : Ctx m n} {P₁ P₂ : PUse Γ} {A B C : Ty m} (π : G.Purity) (af : ArmD Γ P₁ A B π) (ag : ArmD Γ P₂ A C π)
        → LTm L (Co⁺ Γ P₁ ⊗t Co⁺ Γ P₂) (Fn many (grade π) (ty A) (ty B ⊗t ty C))
  forkL π af ag = llamω (forkB af ag) (gdL π (k-forkB af ag)) ∘l (ArmD.env af ⊗l ArmD.env ag)

  k-forkL : ∀ {m n} {Γ : Ctx m n} {P₁ P₂ : PUse Γ} {A B C : Ty m} (π : G.Purity) (af : ArmD Γ P₁ A B π) (ag : ArmD Γ P₂ A C π)
          → Blk (forkL π af ag)
  k-forkL π af ag = k-∘ k-lamω (k-⊗ (ArmD.k-env af) (ArmD.k-env ag))

  -- ★ D518: a path, moved out of the context (its slot is its end)
  pathRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e) → LTm L (Co⁺ Γ (pathPU d)) (ty A)
  pathRd {Γ = Γ} d = navO (pcOf d) ∘l vatP {Γ = Γ} (pvar d) (plug (pcOf d))

  k-pathRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e) → Blk (pathRd {Γ = Γ} d)
  k-pathRd {Γ = Γ} d = k-∘ (k-navO (pcOf d)) (k-vatP {Γ = Γ} (pvar d) (plug (pcOf d)))

  Lq : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → (e : Expr Γ Ψ A) → LTm L (Co⁺ Γ (pu e)) (ty A)
  Lq-blk : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A) → Blk (Lq e)

  -- ★ D522 (c): the fold read in place, over the lent node: its algebra's
  -- closure built and lent beside it (`μ ⊗ E`), the owned fold's algebra cast
  -- to the shape (`shapeL`), the closure freed after
  foldRd : ∀ {m} {Ψ : Usage 0} {A B : Ty m} {e : Expr SC.∅ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} → FC e → Tm L (ty A) One (ty B)
  foldRd (fc {F = F} {A = A} {at = a} wf alg n) =
    lul ∘l (drop ⊗l lid)
    ∘l lend (lcata (lf (I.eraseF F)) {at = a} (borrows refl)
               (bsnd (cast (sym (shapeL n (ty A))) refl (cast (layerEq F wf A) refl (bev {g = act} {ty (ST.⟦ F ⟧F A)} {ty A})))))
    ∘l ρl⁻ ∘l blift (atEmpty (pu alg) (Lq alg))

  k-foldRd : ∀ {m} {Ψ : Usage 0} {A B : Ty m} {e : Expr SC.∅ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (c : FC e) → Blk (foldRd c)
  k-foldRd (fc {F = F} {A = A} wf alg n) =
    k-∘ k-lul (k-∘ (k-⊗ k-drop k-id)
      (k-∘ (k-lend (k-cata (k-snd (k-cast (sym (shapeL n (ty A))) refl (k-cast (layerEq F wf A) refl k-bev)))))
           (k-∘ k-ρ⁻ (k-lift (k-atEmpty (pu alg) (Lq-blk alg))))))

  -- (prototype, M-Bridge (a)) a named definition's call, as `appC` makes it, on its argument
  callL : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} → CL f → LTm L (ty A) (ty B)
  callL {A = A} {B} (cl-def name) = callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure))
  callL {A = A} {B} (cl-poly name _) = callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure))
  callL (cl-coe name {A′} {B′} {π′} p vf _) = fnCast (cong ⟪_⟫ (erase-eq p vf)) (callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)))
  callL (cl-coeC name {A′} {B′} {π′} p vf _) = fnCast (cong ⟪_⟫ (erase-eq p vf)) (callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)))

  k-callL : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (c : CL f) → Blk (callL c)
  k-callL {A = A} {B} (cl-def name) = k-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure))
  k-callL {A = A} {B} (cl-poly name _) = k-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure))
  k-callL (cl-coe name {A′} {B′} {π′} p vf _) = k-fnCallM π′ (cong ⟪_⟫ (erase-eq p vf)) (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′))
  k-callL (cl-coeC name {A′} {B′} {π′} p vf _) = k-fnCallM π′ (cong ⟪_⟫ (erase-eq p vf)) (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′))

  -- either form of the linked fold
  foldOf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} → FDC f → Tm L (ty A) One (ty B)
  foldOf (fdc c)            = foldRd c
  foldOf (fdc-coe k vf h c) = foldRd c

  k-foldOf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (c : FDC f) → Blk (foldOf c)
  k-foldOf (fdc c)            = k-foldRd c
  k-foldOf (fdc-coe k vf h c) = k-foldRd c

  -- ★ plan 0.159 C10: the fold of a lent value, its answer called with the accumulator that is given
  foldAt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A C D : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] (C ⇒[ G.mk-kind G.Many G.pure ] D))} → FDC f → Tm L (ty A) (ty C) (ty D)
  foldAt c = apω ∘l (foldOf c ⊗l lid) ∘l lul⁻

  k-foldAt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A C D : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] (C ⇒[ G.mk-kind G.Many G.pure ] D))} (c : FDC f) → Blk (foldAt c)
  k-foldAt c = k-∘ k-apω (k-∘ (k-⊗ (k-foldOf c) k-id) k-lul⁻)

  faRt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {C D : Ty m} {f : Expr Γ Ψ (C ⇒[ G.mk-kind G.Many G.pure ] D)} → FDA f → pu f ⊑ᵖ Φ → Tm L (Co⁺ Γ Φ) (ty C) (ty D)
  faRt {Γ = Γ} (fda {f = g} {x = x} c (fa-path px)) q = Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q)) (foldAt c)
  faRt {Γ = Γ} (fda {f = g} {x = x} c (fa-coe k vf h px)) q = Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q)) (foldAt c)

  k-faRt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {C D : Ty m} {f : Expr Γ Ψ (C ⇒[ G.mk-kind G.Many G.pure ] D)} (d : FDA f) (q : pu f ⊑ᵖ Φ) → Blk (faRt {Γ = Γ} d q)
  k-faRt {Γ = Γ} (fda {f = g} {x = x} c (fa-path px)) q = k-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q)) (k-foldAt c)
  k-faRt {Γ = Γ} (fda {f = g} {x = x} c (fa-coe k vf h px)) q = k-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q)) (k-foldAt c)

  -- a term that uses nothing of the context
  Lcn : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → CN e → LTm L One (ty A)
  Lcn cn-unit               = lid
  Lcn {m = m} (cn-closed e) = atEmpty {m = m} (pu e) (Lq e)
  Lcn (cn-coe p d)          = coeL p ∘l Lcn d
  Lcn (cn-app c d)          = apω ∘l (Lcn c ⊗l Lcn d) ∘l lul⁻

  k-Lcn : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : CN e) → Blk (Lcn d)
  k-Lcn cn-unit               = k-id
  k-Lcn {m = m} (cn-closed e) = k-atEmpty {m = m} (pu e) (Lq-blk e)
  k-Lcn (cn-coe p d)          = k-∘ (k-coeL p) (k-Lcn d)
  k-Lcn (cn-app c d)          = k-∘ k-apω (k-∘ (k-⊗ (k-Lcn c) (k-Lcn d)) k-lul⁻)

  -- ★ the read, over the lent context (any context holding the parts it reaches)
  Rt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {e : Expr Γ Ψ A} → Rd e → pu e ⊑ᵖ Φ
     → Tm L (Co⁺ Γ Φ) One (ty A)
  Rt {Γ = Γ} (rd-path d) q = Rp {Γ = Γ} d (pthS {L = L} d q) bcopy
  Rt (rd-int z) q = blift (lconst {b = int} z)
  Rt (rd-float d) q = blift (lconst {b = float} d)
  Rt (rd-num h o d) q = blift (numL h o) ∘l Rt d q
  Rt (rd-coe c d) q = coeRd c (voidFree? c) (Rt d q)
  Rt (rd-pair {a = a} {b = b} da db) q =
    (Rt da (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu a) (pu b)) q) ⊗l Rt db (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu a) (pu b)) q)) ∘l lul⁻
  Rt {Γ = Γ} (rd-app {f = f} {x = x} p d) q =
    Rp {Γ = Γ} p (pthS {L = L} p (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu x)) q)) bev ∘l Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)
  Rt {Γ = Γ} (rd-call {f = f} {x = x} c d) q = blift (callL c) ∘l Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)
  Rt {Γ = Γ} (rd-fold {f = f} {x = x} c (fa-path px)) q = Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) (foldOf c)
  Rt {Γ = Γ} (rd-fold {f = f} {x = x} c (fa-coe k vf h px)) q = Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) (foldOf c)
  Rt {Γ = Γ} (rd-foldA {f = f} {y = y} c d) q = faRt {Γ = Γ} c (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu y)) q) ∘l Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu y)) q)
  Rt {Γ = Γ} (rd-foldN {f = f} {y = y} c d) q = faRt {Γ = Γ} c (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu y)) q) ∘l blift (Lcn d)
  Rt (rd-closed {f = f} {y = y} c d) q = blift (apω ∘l (Lcn c ⊗l lid) ∘l lul⁻) ∘l Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu y)) q)

  k-Rt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {e : Expr Γ Ψ A} (d : Rd e) (q : pu e ⊑ᵖ Φ)
       → Blk (Rt {Γ = Γ} d q)
  k-Rt {Γ = Γ} (rd-path d) q = k-Rp {Γ = Γ} d (pthS {L = L} d q) k-copy
  k-Rt (rd-int z) q = k-lift k-const
  k-Rt (rd-float d) q = k-lift k-const
  k-Rt (rd-num h o d) q = k-∘ (k-lift (k-numL h o)) (k-Rt d q)
  k-Rt (rd-coe c d) q = k-coeRd c (voidFree? c) (k-Rt d q)
  k-Rt (rd-pair {a = a} {b = b} da db) q =
    k-∘ (k-⊗ (k-Rt da (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu a) (pu b)) q)) (k-Rt db (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu a) (pu b)) q))) k-lul⁻
  k-Rt {Γ = Γ} (rd-app {f = f} {x = x} p d) q =
    k-∘ (k-Rp {Γ = Γ} p (pthS {L = L} p (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu x)) q)) k-bev) (k-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q))
  k-Rt {Γ = Γ} (rd-call {f = f} {x = x} c d) q = k-∘ (k-lift (k-callL c)) (k-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q))
  k-Rt {Γ = Γ} (rd-fold {f = f} {x = x} c (fa-path px)) q = k-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) (k-foldOf c)
  k-Rt {Γ = Γ} (rd-fold {f = f} {x = x} c (fa-coe k vf h px)) q = k-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) (k-foldOf c)
  k-Rt {Γ = Γ} (rd-foldA {f = f} {y = y} c d) q = k-∘ (k-faRt {Γ = Γ} c (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu y)) q)) (k-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu y)) q))
  k-Rt {Γ = Γ} (rd-foldN {f = f} {y = y} c d) q = k-∘ (k-faRt {Γ = Γ} c (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu y)) q)) (k-lift (k-Lcn d))
  k-Rt (rd-closed {f = f} {y = y} c d) q = k-∘ (k-lift (k-∘ k-apω (k-∘ (k-⊗ (k-Lcn c) k-id) k-lul⁻))) (k-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu y)) q))

  -- ★ a scrutinee read in place: the context lent to it, then the arms' share kept
  lentS : ∀ {m n} {Γ : Ctx m n} {Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} {s : Expr Γ Ψs S} → Rd s
        → LTm L (Co⁺ Γ (pu s +ᵖ Φ)) (Co⁺ Γ Φ ⊗t ty S)
  lentS {Γ = Γ} {Φ = Φ} {s = s} d = (weak⁺ {Γ = Γ} (⊑ᵖ-+ʳ (pu s) Φ) ⊗l lid) ∘l lend (bsnd (Rt d (⊑ᵖ-+ˡ (pu s) Φ))) ∘l ρl⁻

  k-lentS : ∀ {m n} {Γ : Ctx m n} {Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} {s : Expr Γ Ψs S} (d : Rd s)
          → Blk (lentS {Γ = Γ} {Φ = Φ} {s = s} d)
  k-lentS {Γ = Γ} {Φ = Φ} {s = s} d =
    k-∘ (k-⊗ (k-weak⁺ {Γ = Γ} (⊑ᵖ-+ʳ (pu s) Φ)) k-id) (k-∘ (k-lend (k-snd (k-Rt d (⊑ᵖ-+ˡ (pu s) Φ)))) k-ρ⁻)

  -- ★ D494: an arm, by what it takes (`arm?`); else the whole closure, on the whole argument
  armOf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} (f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many π ] B))
        → Maybe (Arm f) → ArmD Γ (pu f) A B π
  armOf f nothing = armD _ mp-id pj-id _ (Lq f) (Lq-blk f) bev (λ { refl → k-bev })
  armOf _ (just (arm-map (pjl p))) = armD _ _ p _ lid k-id lid (λ _ → k-id)
  armOf {Γ = Γ} (comp' h g) (just (arm-comp h (pjl p))) =
    armD _ _ p _ (Lq h ∘l weak⁺ {Γ = Γ} (⊑ᵖ-+ˡ (pu h) (pu g)))
         (k-∘ (Lq-blk h) (k-weak⁺ {Γ = Γ} (⊑ᵖ-+ˡ (pu h) (pu g)))) bev (λ { refl → k-bev })
  -- a projection of a path is a path; else the projection after the term
  Lfst : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : Expr Γ Ψ (A ST.* B)) (md : Maybe (Pth (fst' p)))
       → LTm L (Co⁺ Γ (orPath md (pu p))) (ty A)
  k-Lfst : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : Expr Γ Ψ (A ST.* B)) (md : Maybe (Pth (fst' p)))
         → Blk (Lfst p md)
  Lsnd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : Expr Γ Ψ (A ST.* B)) (md : Maybe (Pth (snd' p)))
       → LTm L (Co⁺ Γ (orPath md (pu p))) (ty B)
  k-Lsnd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : Expr Γ Ψ (A ST.* B)) (md : Maybe (Pth (snd' p)))
         → Blk (Lsnd p md)
  Lmorph : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (mp : Map A B) (x : Expr Γ Ψ A) (md : Maybe (Pth (morph-app mp x)))
         → LTm L (Co⁺ Γ (orPath md (pu x))) (ty B)
  k-Lmorph : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (mp : Map A B) (x : Expr Γ Ψ A) (md : Maybe (Pth (morph-app mp x)))
           → Blk (Lmorph mp x md)
  -- a case's scrutinee and the arms' share beside it: read in place (D477), else split off
  scrutL : ∀ {m n} {Γ : Ctx m n} {Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} (s : Expr Γ Ψs S) → Maybe (Rd s)
         → LTm L (Co⁺ Γ (pu s +ᵖ Φ)) (Co⁺ Γ Φ ⊗t ty S)
  k-scrutL : ∀ {m n} {Γ : Ctx m n} {Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} (s : Expr Γ Ψs S) (d : Maybe (Rd s))
           → Blk (scrutL {Γ = Γ} {Φ = Φ} s d)

  -- a pair whose first component reads in place (D477): read over the lent context, which
  -- then goes whole to the second (the first still runs first, as in the IR)
  scrutA : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Ψs : Usage n} {S : Ty m} (s : Expr Γ Ψs S) → Maybe (Rd s)
         → LTm L (Co⁺ Γ (Φ +ᵖ pu s)) (Co⁺ Γ Φ ⊗t ty S)
  k-scrutA : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Ψs : Usage n} {S : Ty m} (s : Expr Γ Ψs S) (d : Maybe (Rd s))
           → Blk (scrutA {Γ = Γ} {Φ = Φ} s d)
  pairL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (a : Expr Γ Ψ₁ A) (b : Expr Γ Ψ₂ B) → Maybe (PairRd a b)
        → LTm L (Co⁺ Γ (pu a +ᵖ pu b)) (ty A ⊗t ty B)
  k-pairL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (a : Expr Γ Ψ₁ A) (b : Expr Γ Ψ₂ B) (d : Maybe (PairRd a b))
          → Blk (pairL {Γ = Γ} a b d)
  pairL {Γ = Γ} a b nothing  = (Lq a ⊗l Lq b) ∘l split⁺ Γ (pu a) (pu b)
  pairL {Γ = Γ} a b (just (pr-fst d)) = (lid ⊗l Lq b) ∘l lswap ∘l lentS {Γ = Γ} {Φ = pu b} {s = a} d
  pairL {Γ = Γ} a b (just (pr-snd d p)) = (Lq a ⊗l lid) ∘l scrutA {Γ = Γ} {Φ = pu a} b (just d)
  k-pairL {Γ = Γ} a b nothing  = k-∘ (k-⊗ (Lq-blk a) (Lq-blk b)) (k-split⁺ Γ (pu a) (pu b))
  k-pairL {Γ = Γ} a b (just (pr-fst d)) = k-∘ (k-⊗ k-id (Lq-blk b)) (k-∘ k-swap (k-lentS {Γ = Γ} {Φ = pu b} {s = a} d))
  k-pairL {Γ = Γ} a b (just (pr-snd d p)) = k-∘ (k-⊗ (Lq-blk a) k-id) (k-scrutA {Γ = Γ} {Φ = pu a} b (just d))

  -- an application's argument as a scrutinee, the function's share beside it:
  -- read in place (D477), else split off
  scrutA {Γ = Γ} {Φ} s nothing  = (lid ⊗l Lq s) ∘l split⁺ Γ Φ (pu s)
  scrutA {Γ = Γ} {Φ} s (just d) =
    (weak⁺ {Γ = Γ} (⊑ᵖ-+ˡ Φ (pu s)) ⊗l lid) ∘l lend (bsnd (Rt d (⊑ᵖ-+ʳ Φ (pu s)))) ∘l ρl⁻
  k-scrutA {Γ = Γ} {Φ} s nothing  = k-∘ (k-⊗ k-id (Lq-blk s)) (k-split⁺ Γ Φ (pu s))
  k-scrutA {Γ = Γ} {Φ} s (just d) =
    k-∘ (k-⊗ (k-weak⁺ {Γ = Γ} (⊑ᵖ-+ˡ Φ (pu s))) k-id) (k-∘ (k-lend (k-snd (k-Rt d (⊑ᵖ-+ʳ Φ (pu s))))) k-ρ⁻)

  -- ★ D481 (B1): an application at `Many`; a case combinator whose arms evaluate
  -- at once is a BRANCH: the argument first, then only the chosen arm built, on
  -- the arms' context distributed (each arm's share kept by `weak`)
  appL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
       → Maybe (CP f) → LTm L (Co⁺ Γ (pu f +ᵖ pu x)) (ty B)
  k-appL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         (d : Maybe (CP f)) → Blk (appL {Γ = Γ} f x d)
  appR : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
       → Maybe (Pth f) → Maybe (Rd x) → Maybe (Rd f) → LTm L (Co⁺ Γ (pu f +ᵖ pu x)) (ty B)
  appF : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
       → Maybe (Rd f) → LTm L (Co⁺ Γ (pu f +ᵖ pu x)) (ty B)
  k-appF : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         (e : Maybe (Rd f)) → Blk (appF {Γ = Γ} f x e)
  k-appR : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         (p : Maybe (Pth f)) (d : Maybe (Rd x)) (e : Maybe (Rd f)) → Blk (appR {Γ = Γ} f x p d e)
  appS : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
       → LTm L (Co⁺ Γ (pu f +ᵖ pu x)) (ty B)
  appD : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
       → Maybe (CD f) → LTm L (Co⁺ Γ (pu f +ᵖ pu x)) (ty B)
  k-appD : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         (c : Maybe (CD f)) → Blk (appD {Γ = Γ} f x c)
  -- ★ D522: the body a lambda's closure holds (β): on its captures and its argument
  lamB : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)}
       → BL f → LTm L (Co⁺ Γ (pu f) ⊗t ty A) (ty B)
  k-lamB : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)}
         (l : BL f) → Blk (lamB {Γ = Γ} l)
  appβ : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
       → Maybe (BL f) → LTm L (Co⁺ Γ (pu f +ᵖ pu x)) (ty B)
  k-appβ : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         (c : Maybe (BL f)) → Blk (appβ {Γ = Γ} f x c)
  appC : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
       → Maybe (CL f) → LTm L (Co⁺ Γ (pu f +ᵖ pu x)) (ty B)
  k-appC : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         (c : Maybe (CL f)) → Blk (appC {Γ = Γ} f x c)
  k-appS : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         → Blk (appS {Γ = Γ} f x)
  appL {Γ = Γ} f x nothing = appD {Γ = Γ} f x (cd? f)
  appL {Γ = Γ} (copair' f g) x (just (cp _ _)) =
    lcase (apω ∘l ((Lq f ∘l weak⁺ {Γ = Γ} (⊑ᵖ-+ˡ (pu f) (pu g))) ⊗l lid))
          (apω ∘l ((Lq g ∘l weak⁺ {Γ = Γ} (⊑ᵖ-+ʳ (pu f) (pu g))) ⊗l lid))
    ∘l dist ∘l scrutA {Γ = Γ} {Φ = pu f +ᵖ pu g} x (rdo? (pu f +ᵖ pu g) (pu x) x)
  k-appL {Γ = Γ} f x nothing = k-appD {Γ = Γ} f x (cd? f)
  k-appL {Γ = Γ} (copair' f g) x (just (cp _ _)) =
    k-∘ (k-case (k-∘ k-apω (k-⊗ (k-∘ (Lq-blk f) (k-weak⁺ {Γ = Γ} (⊑ᵖ-+ˡ (pu f) (pu g)))) k-id))
                (k-∘ k-apω (k-⊗ (k-∘ (Lq-blk g) (k-weak⁺ {Γ = Γ} (⊑ᵖ-+ʳ (pu f) (pu g)))) k-id)))
        (k-∘ k-dist (k-scrutA {Γ = Γ} {Φ = pu f +ᵖ pu g} x (rdo? (pu f +ᵖ pu g) (pu x) x)))
  -- ★ D495: a function read off a path, its argument read in place over the lent
  -- context first (the function evaluates at once, so the order is the IR's),
  -- then the function's share: a part both use is lent to the argument, not copied
  appR {Γ = Γ} f x (just p) (just d) me = apω ∘l (Lq f ⊗l lid) ∘l scrutA {Γ = Γ} {Φ = pu f} x (just d)
  appR {Γ = Γ} f x (just p) nothing  me = appF {Γ = Γ} f x me
  appR {Γ = Γ} f x nothing  md       me = appF {Γ = Γ} f x me
  k-appR {Γ = Γ} f x (just p) (just d) me = k-∘ k-apω (k-∘ (k-⊗ (Lq-blk f) k-id) (k-scrutA {Γ = Γ} {Φ = pu f} x (just d)))
  k-appR {Γ = Γ} f x (just p) nothing  me = k-appF {Γ = Γ} f x me
  k-appR {Γ = Γ} f x nothing  md       me = k-appF {Γ = Γ} f x me
  -- ★ (plan 0.159 arm 6) a function that is itself a read (`foldlL (mapL xs)`: a closed fold of a lent fold's answer)
  -- read in place FIRST over the lent context, as a pair's first component (`pairL`'s `pr-fst`), the argument then on
  -- the context whole: the IR's order, and a part both use lent to the function, not copied (the lent map)
  appF {Γ = Γ} f x (just e) = apω ∘l (lid ⊗l Lq x) ∘l lswap ∘l lentS {Γ = Γ} {Φ = pu x} {s = f} e
  appF {Γ = Γ} f x nothing  = appS {Γ = Γ} f x
  k-appF {Γ = Γ} f x (just e) = k-∘ k-apω (k-∘ (k-⊗ k-id (Lq-blk x)) (k-∘ k-swap (k-lentS {Γ = Γ} {Φ = pu x} {s = f} e)))
  k-appF {Γ = Γ} f x nothing  = k-appS {Γ = Γ} f x
  -- ★ D522: a definition applied: its label called directly on the argument (the context split
  -- with the reference's empty share: a move), no closure built, no call through a code word
  -- ★ D522: a linked definition applied: β on its closed lambda (no captures: the context's
  -- share of it is empty), the argument its parameter
  appD {Γ = Γ} f x (just (cd-β {e = e} l)) =
    atEmpty⊗ (pu e) (lamB l) ∘l (drop ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)
  appD {Γ = Γ} f x nothing = appC {Γ = Γ} f x (cl? f)
  appC {Γ = Γ} {A = A} {B} f x (just (cl-def name)) =
    callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) ∘l lul ∘l (drop ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)
  appC {Γ = Γ} {A = A} {B} f x (just (cl-poly name _)) =
    callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) ∘l lul ∘l (drop ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)
  appC {Γ = Γ} {A = A} {B} f x (just (cl-coe name {A′} {B′} {π′} p vf _)) =
    fnCast (cong ⟪_⟫ (erase-eq p vf)) (callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)))
      ∘l lul ∘l (drop ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)
  appC {Γ = Γ} {A = A} {B} f x (just (cl-coeC name {A′} {B′} {π′} p vf _)) =
    fnCast (cong ⟪_⟫ (erase-eq p vf)) (callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)))
      ∘l lul ∘l (drop ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)
  appC {Γ = Γ} f x nothing = appβ {Γ = Γ} f x (bl? f)
  -- ★ D522: β — a lambda applied at once is its body, on the captures (split off as the closure
  -- would have taken them) and the argument; the body the closure would hold (`lamOr`'s choice)
  appβ {Γ = Γ} f x (just l) = lamB l ∘l (lid ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)
  appβ {Γ = Γ} f x nothing = appR {Γ = Γ} f x (pth? f) (rdx? (pu f) (pu x) x) (rdx? (pu x) (pu f) f)
  lamB {Γ = Γ} (bl-lam {q' = G.Zero} p e) = Lq e ∘l bind0 {Γ = Γ} (pu e) (PU.agree-hd0 (agree e)) ∘l ρl ∘l (lid ⊗l drop)
  lamB {Γ = Γ} (bl-lam {q' = G.One} p e)  = orBody (Lq e ∘l bindP {Γ = Γ} (pu e)) (rdl? (tlP (pu e)) e) (λ d → Rt d (⊑ᵖ-hdw (pu e)))
  lamB {Γ = Γ} (bl-lam {q' = G.Many} p e) = orBody (Lq e ∘l bindP {Γ = Γ} (pu e)) (rdl? (tlP (pu e)) e) (λ d → Rt d (⊑ᵖ-hdw (pu e)))
  k-appD {Γ = Γ} f x (just (cd-β {e = e} l)) =
    k-∘ (k-atEmpty⊗ (pu e) (k-lamB l)) (k-∘ (k-⊗ k-drop (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x)))
  k-appD {Γ = Γ} f x nothing = k-appC {Γ = Γ} f x (cl? f)
  k-appC {Γ = Γ} {A = A} {B} f x (just (cl-def name)) =
    k-∘ (k-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure))) (k-∘ k-lul (k-∘ (k-⊗ k-drop (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x))))
  k-appC {Γ = Γ} {A = A} {B} f x (just (cl-poly name _)) =
    k-∘ (k-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure))) (k-∘ k-lul (k-∘ (k-⊗ k-drop (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x))))
  k-appC {Γ = Γ} {A = A} {B} f x (just (cl-coe name {A′} {B′} {π′} p vf _)) =
    k-∘ (k-fnCallM π′ (cong ⟪_⟫ (erase-eq p vf)) (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)))
        (k-∘ k-lul (k-∘ (k-⊗ k-drop (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x))))
  k-appC {Γ = Γ} {A = A} {B} f x (just (cl-coeC name {A′} {B′} {π′} p vf _)) =
    k-∘ (k-fnCallM π′ (cong ⟪_⟫ (erase-eq p vf)) (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)))
        (k-∘ k-lul (k-∘ (k-⊗ k-drop (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x))))
  k-appC {Γ = Γ} f x nothing = k-appβ {Γ = Γ} f x (bl? f)
  k-appβ {Γ = Γ} f x (just l) = k-∘ (k-lamB l) (k-∘ (k-⊗ k-id (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x)))
  k-appβ {Γ = Γ} f x nothing = k-appR {Γ = Γ} f x (pth? f) (rdx? (pu f) (pu x) x) (rdx? (pu x) (pu f) f)
  k-lamB {Γ = Γ} (bl-lam {q' = G.Zero} p e) =
    k-∘ (Lq-blk e) (k-∘ (k-bind0 {Γ = Γ} (pu e) (PU.agree-hd0 (agree e))) (k-∘ k-ρ (k-⊗ k-id k-drop)))
  k-lamB {Γ = Γ} (bl-lam {q' = G.One} p e) =
    k-orBody (k-∘ (Lq-blk e) (k-bindP {Γ = Γ} (pu e))) (rdl? (tlP (pu e)) e) (λ d → k-Rt d (⊑ᵖ-hdw (pu e)))
  k-lamB {Γ = Γ} (bl-lam {q' = G.Many} p e) =
    k-orBody (k-∘ (Lq-blk e) (k-bindP {Γ = Γ} (pu e))) (rdl? (tlP (pu e)) e) (λ d → k-Rt d (⊑ᵖ-hdw (pu e)))
  -- the application as the IR has it: the context split (by parts)
  appS {Γ = Γ} f x = apω ∘l (Lq f ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)
  k-appS {Γ = Γ} f x = k-∘ k-apω (k-∘ (k-⊗ (Lq-blk f) (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x)))

  scrutL {Γ = Γ} {Φ = Φ} s nothing  = (lid ⊗l Lq s) ∘l lswap ∘l split⁺ Γ (pu s) Φ
  scrutL {Γ = Γ} {Φ = Φ} s (just d) = lentS {Γ = Γ} {Φ = Φ} {s = s} d
  k-scrutL {Γ = Γ} {Φ = Φ} s nothing  = k-∘ (k-⊗ k-id (Lq-blk s)) (k-∘ k-swap (k-split⁺ Γ (pu s) Φ))
  k-scrutL {Γ = Γ} {Φ = Φ} s (just d) = k-lentS {Γ = Γ} {Φ = Φ} {s = s} d

  Lfst p (just d) = pathRd d
  Lfst p nothing  = pfstT ∘l Lq p
  k-Lfst p (just d) = k-pathRd d
  k-Lfst p nothing  = k-∘ k-pfstT (Lq-blk p)
  Lsnd p (just d) = pathRd d
  Lsnd p nothing  = dropl ∘l Lq p
  k-Lsnd p (just d) = k-pathRd d
  k-Lsnd p nothing  = k-∘ k-dropl (Lq-blk p)
  Lmorph mp x (just d) = pathRd d
  Lmorph mp x nothing  = mapT mp ∘l Lq x
  k-Lmorph mp x (just d) = k-pathRd d
  k-Lmorph mp x nothing  = k-∘ (k-mapT mp) (Lq-blk x)

  Lq {Γ = Γ} (var i) = vatP {Γ = Γ} i whole
  -- a lambda: a closure over the parts of the variables its body reaches; the
  -- argument cut to the parts the body reaches on entry
  Lq {Γ = Γ} (lam {q' = G.Zero} {π = π} G.Zero _ e) = clo π (Lq e ∘l bind0 {Γ = Γ} (pu e) (PU.agree-hd0 (agree e)) ∘l ρl ∘l (lid ⊗l drop)) (k-∘ (Lq-blk e) (k-∘ (k-bind0 {Γ = Γ} (pu e) (PU.agree-hd0 (agree e))) (k-∘ k-ρ (k-⊗ k-id k-drop))))
  Lq {Γ = Γ} (lam {q' = G.Zero} {π = π} G.One  _ e) = clo π (Lq e ∘l bind0 {Γ = Γ} (pu e) (PU.agree-hd0 (agree e)) ∘l ρl ∘l (lid ⊗l drop)) (k-∘ (Lq-blk e) (k-∘ (k-bind0 {Γ = Γ} (pu e) (PU.agree-hd0 (agree e))) (k-∘ k-ρ (k-⊗ k-id k-drop))))
  Lq {Γ = Γ} (lam {q' = G.Zero} {π = π} G.Many _ e) = clo π (Lq e ∘l bind0 {Γ = Γ} (pu e) (PU.agree-hd0 (agree e)) ∘l ρl ∘l (lid ⊗l drop)) (k-∘ (Lq-blk e) (k-∘ (k-bind0 {Γ = Γ} (pu e) (PU.agree-hd0 (agree e))) (k-∘ k-ρ (k-⊗ k-id k-drop))))
  Lq {Γ = Γ} (lam {q' = G.One}  {π = π} G.One  _ e) =
    lamOr π (Lq e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk e) (k-bindP {Γ = Γ} (pu e))) (rdl? (tlP (pu e)) e)
          (λ d → Rt d (⊑ᵖ-hdw (pu e))) (λ d → k-Rt d (⊑ᵖ-hdw (pu e)))
  Lq {Γ = Γ} (lam {q' = G.One}  {π = π} G.Many _ e) =
    lamOr π (Lq e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk e) (k-bindP {Γ = Γ} (pu e))) (rdl? (tlP (pu e)) e)
          (λ d → Rt d (⊑ᵖ-hdw (pu e))) (λ d → k-Rt d (⊑ᵖ-hdw (pu e)))
  Lq {Γ = Γ} (lam {q' = G.Many} {π = π} G.Many _ e) =
    lamOr π (Lq e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk e) (k-bindP {Γ = Γ} (pu e))) (rdl? (tlP (pu e)) e)
          (λ d → Rt d (⊑ᵖ-hdw (pu e))) (λ d → k-Rt d (⊑ᵖ-hdw (pu e)))
  -- an application: the context SPLIT between the function and the argument, by parts
  Lq (app {q = G.Zero} f x) = apω ∘l (Lq f ⊗l lid) ∘l ρl⁻
  Lq {Γ = Γ} (app {q = G.One} f x) = apω ∘l (Lq f ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)
  Lq {Γ = Γ} (app {q = G.Many} f x) = appL {Γ = Γ} f x (cp? f)
  -- an effectful application, suspended: a closure on `tt` that applies
  Lq (effApp {q = G.Zero} {π = π} f x) =
    llamωᶜ ((apω ∘l (Lq f ⊗l lid) ∘l ρl⁻) ∘l ρl)
           (gdB π (λ { refl → k-∘ (k-∘ k-apω (k-∘ (k-⊗ (Lq-blk f) k-id) k-ρ⁻)) k-ρ }))
  Lq {Γ = Γ} (effApp {q = G.One} {π = π} f x) =
    llamωᶜ ((apω ∘l (Lq f ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)) ∘l ρl)
           (gdB π (λ { refl → k-∘ (k-∘ k-apω (k-∘ (k-⊗ (Lq-blk f) (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x)))) k-ρ }))
  Lq {Γ = Γ} (effApp {q = G.Many} {π = π} f x) =
    llamωᶜ ((apω ∘l (Lq f ⊗l Lq x) ∘l split⁺ Γ (pu f) (pu x)) ∘l ρl)
           (gdB π (λ { refl → k-∘ (k-∘ k-apω (k-∘ (k-⊗ (Lq-blk f) (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x)))) k-ρ }))
  Lq {Γ = Γ} (pair a b) = pairL {Γ = Γ} a b (pairRd? a b)
  Lq (fst' p) = Lfst p (pth? (fst' p))
  Lq (snd' p) = Lsnd p (pth? (snd' p))
  Lq (inl' a) = linl ∘l Lq a
  Lq (inr' b) = linr ∘l Lq b
  -- a case: the scrutinee's share split off, the arms' context distributed
  Lq {Γ = Γ} (case' s l r) =
    lcase (Lq l ∘l bindP {Γ = Γ} (pu l) ∘l (weak⁺ {Γ = Γ} (⊑ᵖ-+ˡ (tlP (pu l)) (tlP (pu r))) ⊗l lid))
          (Lq r ∘l bindP {Γ = Γ} (pu r) ∘l (weak⁺ {Γ = Γ} (⊑ᵖ-+ʳ (tlP (pu l)) (tlP (pu r))) ⊗l lid))
    ∘l dist ∘l scrutL {Γ = Γ} {Φ = tlP (pu l) +ᵖ tlP (pu r)} s (rdo? (pu s) (tlP (pu l) +ᵖ tlP (pu r)) s)
  Lq unit = drop
  Lq (absurd v) = lzero ∘l Lq v
  -- a let: an erased binding is never evaluated (and its binder has no slot)
  Lq {Γ = Γ} (let' {q = G.Zero} e1 e2) = Lq e2 ∘l bind0 {Γ = Γ} (pu e2) (PU.agree-hd0 (agree e2))
  Lq {Γ = Γ} (let' {q = G.One} e1 e2) =
    Lq e2 ∘l bindP {Γ = Γ} (pu e2) ∘l (lid ⊗l Lq e1) ∘l split⁺ Γ (tlP (pu e2)) (pu e1)
  Lq {Γ = Γ} (let' {q = G.Many} e1 e2) =
    Lq e2 ∘l bindP {Γ = Γ} (pu e2) ∘l (lid ⊗l Lq e1) ∘l split⁺ Γ (tlP (pu e2)) (pu e1)
  Lq (int n) = lconst {b = int} n ∘l drop
  Lq (float d) = lconst {b = float} d ∘l drop
  Lq (num h o e) = numL h o ∘l Lq e
  Lq (coerce p f) = coeR p (voidFree? p) (Lq f)
  Lq (sigOp {A = A} name c) = cast refl (cong ⟪_⟫ (sym (⌊wk₀⌋ A))) (sigL A name c ∘l drop)
  Lq {A = A} (closure name) = refL rs A (bare name) ∘l drop
  Lq {A = A} (poly name _) = refL rs A (bare name) ∘l drop
  Lq {m = m} (closed e) = atEmpty {m = m} (pu e) (Lq e) ∘l drop
  Lq (lift-morphism {π = π} mp) = clo π (mapT mp ∘l dropl) (k-∘ (k-mapT mp) k-dropl)
  Lq (morph-app mp x) = Lmorph mp x (mpath? mp (pth? x))
  -- the combinators: closures over the closures they combine
  -- (plan 0.157 S2, D480 amended: a combinator's body READS the closures it holds —
  -- `llamω`, applied lent with `bev` — so a lent call of it copies nothing)
  Lq {Γ = Γ} (comp' {π = π} f g) =
    llamω (bfst bev ∘l bsnd bev) (gdL π (λ { refl → k-∘ (k-fst k-bev) (k-snd k-bev) }))
    ∘l (Lq f ⊗l Lq g) ∘l split⁺ Γ (pu f) (pu g)
  Lq {Γ = Γ} (copair' {π = π} f g) =
    llamω (lcase (bfst bev) (bsnd bev)) (gdL π (λ { refl → k-case (k-fst k-bev) (k-snd k-bev) }))
    ∘l (Lq f ⊗l Lq g) ∘l split⁺ Γ (pu f) (pu g)
  -- ★ D494: the fork, by what its arms take of the argument
  Lq {Γ = Γ} (fork' {π = π} f g) =
    forkL π (armOf f (arm? f)) (armOf g (arm? g)) ∘l split⁺ Γ (pu f) (pu g)
  Lq (curry' {π₀ = π₀} {π = π} f) =
    clo π₀ (llamωᶜ (apω ∘l lassoc) (gdB π (λ { refl → k-∘ k-apω k-assoc }))) k-lamωᶜ
    ∘l Lq f
  -- the fold: the algebra LENT to every layer, no copy per layer (the closure reads it: `llamω`)
  Lq (cata {F = F} {A = A} {π = π} {at = a} wfF alg) =
    llamω (lcata (lf (I.eraseF F)) {at = a} owns (cast (layerEq F wfF A) refl bev))
          (gdL π (λ { refl → k-cata (k-cast (layerEq F wfF A) refl k-bev) }))
    ∘l Lq alg
  -- the unfold: the coalgebra and the seed, a ν
  Lq (ana {F = F} {A = A} {π₀ = π₀} wfF coalg) =
    clo π₀ (lunf ∘l (cast refl (cong (Fn many act (ty A)) (layerEq F wfF A)) lid ⊗l lid))
           (k-∘ k-unf (k-⊗ (k-cast refl (cong (Fn many act (ty A)) (layerEq F wfF A)) k-id) k-id))
    ∘l Lq coalg
  -- the loop: the round LENT to every round
  Lq (loop round) =
    llamω (liter bev k-bev) tt
    ∘l Lq round

  Lq-blk {Γ = Γ} (var i) = k-vatP {Γ = Γ} i whole
  Lq-blk (lam {q' = G.Zero} G.Zero _ e) = k-lamωᶜ
  Lq-blk (lam {q' = G.Zero} G.One  _ e) = k-lamωᶜ
  Lq-blk (lam {q' = G.Zero} G.Many _ e) = k-lamωᶜ
  Lq-blk {Γ = Γ} (lam {q' = G.One}  {π = π} G.One  _ e) =
    k-lamOr π (Lq e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk e) (k-bindP {Γ = Γ} (pu e))) (rdl? (tlP (pu e)) e)
            (λ d → Rt d (⊑ᵖ-hdw (pu e))) (λ d → k-Rt d (⊑ᵖ-hdw (pu e)))
  Lq-blk {Γ = Γ} (lam {q' = G.One}  {π = π} G.Many _ e) =
    k-lamOr π (Lq e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk e) (k-bindP {Γ = Γ} (pu e))) (rdl? (tlP (pu e)) e)
            (λ d → Rt d (⊑ᵖ-hdw (pu e))) (λ d → k-Rt d (⊑ᵖ-hdw (pu e)))
  Lq-blk {Γ = Γ} (lam {q' = G.Many} {π = π} G.Many _ e) =
    k-lamOr π (Lq e ∘l bindP {Γ = Γ} (pu e)) (k-∘ (Lq-blk e) (k-bindP {Γ = Γ} (pu e))) (rdl? (tlP (pu e)) e)
            (λ d → Rt d (⊑ᵖ-hdw (pu e))) (λ d → k-Rt d (⊑ᵖ-hdw (pu e)))
  Lq-blk (app {q = G.Zero} f x) = k-∘ k-apω (k-∘ (k-⊗ (Lq-blk f) k-id) k-ρ⁻)
  Lq-blk {Γ = Γ} (app {q = G.One} f x) = k-∘ k-apω (k-∘ (k-⊗ (Lq-blk f) (Lq-blk x)) (k-split⁺ Γ (pu f) (pu x)))
  Lq-blk {Γ = Γ} (app {q = G.Many} f x) = k-appL {Γ = Γ} f x (cp? f)
  Lq-blk (effApp {q = G.Zero} f x) = k-lamωᶜ
  Lq-blk (effApp {q = G.One} f x) = k-lamωᶜ
  Lq-blk (effApp {q = G.Many} f x) = k-lamωᶜ
  Lq-blk {Γ = Γ} (pair a b) = k-pairL {Γ = Γ} a b (pairRd? a b)
  Lq-blk (fst' p) = k-Lfst p (pth? (fst' p))
  Lq-blk (snd' p) = k-Lsnd p (pth? (snd' p))
  Lq-blk (inl' a) = k-∘ k-inl (Lq-blk a)
  Lq-blk (inr' b) = k-∘ k-inr (Lq-blk b)
  Lq-blk {Γ = Γ} (case' s l r) =
    k-∘ (k-case (k-∘ (Lq-blk l) (k-∘ (k-bindP {Γ = Γ} (pu l)) (k-⊗ (k-weak⁺ {Γ = Γ} (⊑ᵖ-+ˡ (tlP (pu l)) (tlP (pu r)))) k-id)))
                (k-∘ (Lq-blk r) (k-∘ (k-bindP {Γ = Γ} (pu r)) (k-⊗ (k-weak⁺ {Γ = Γ} (⊑ᵖ-+ʳ (tlP (pu l)) (tlP (pu r)))) k-id))))
        (k-∘ k-dist (k-scrutL {Γ = Γ} {Φ = tlP (pu l) +ᵖ tlP (pu r)} s (rdo? (pu s) (tlP (pu l) +ᵖ tlP (pu r)) s)))
  Lq-blk unit = k-drop
  Lq-blk (absurd v) = k-∘ k-zero (Lq-blk v)
  Lq-blk {Γ = Γ} (let' {q = G.Zero} e1 e2) = k-∘ (Lq-blk e2) (k-bind0 {Γ = Γ} (pu e2) (PU.agree-hd0 (agree e2)))
  Lq-blk {Γ = Γ} (let' {q = G.One} e1 e2) =
    k-∘ (Lq-blk e2) (k-∘ (k-bindP {Γ = Γ} (pu e2)) (k-∘ (k-⊗ k-id (Lq-blk e1)) (k-split⁺ Γ (tlP (pu e2)) (pu e1))))
  Lq-blk {Γ = Γ} (let' {q = G.Many} e1 e2) =
    k-∘ (Lq-blk e2) (k-∘ (k-bindP {Γ = Γ} (pu e2)) (k-∘ (k-⊗ k-id (Lq-blk e1)) (k-split⁺ Γ (tlP (pu e2)) (pu e1))))
  Lq-blk (int n) = k-∘ k-const k-drop
  Lq-blk (float d) = k-∘ k-const k-drop
  Lq-blk (num h o e) = k-∘ (k-numL h o) (Lq-blk e)
  Lq-blk (coerce p f) = k-coeR p (voidFree? p) (Lq-blk f)
  Lq-blk (sigOp {A = A} name c) = k-cast refl (cong ⟪_⟫ (sym (⌊wk₀⌋ A))) (k-∘ (k-sigL A name c) k-drop)
  Lq-blk {A = A} (closure name) = k-∘ (k-refL rs A (bare name)) k-drop
  Lq-blk {A = A} (poly name _) = k-∘ (k-refL rs A (bare name)) k-drop
  Lq-blk {m = m} (closed e) = k-∘ (k-atEmpty {m = m} (pu e) (Lq-blk e)) k-drop
  Lq-blk (lift-morphism mp) = k-lamωᶜ
  Lq-blk (morph-app mp x) = k-Lmorph mp x (mpath? mp (pth? x))
  Lq-blk {Γ = Γ} (comp' f g) = k-∘ k-lamω (k-∘ (k-⊗ (Lq-blk f) (Lq-blk g)) (k-split⁺ Γ (pu f) (pu g)))
  Lq-blk {Γ = Γ} (copair' f g) = k-∘ k-lamω (k-∘ (k-⊗ (Lq-blk f) (Lq-blk g)) (k-split⁺ Γ (pu f) (pu g)))
  Lq-blk {Γ = Γ} (fork' {π = π} f g) =
    k-∘ (k-forkL π (armOf f (arm? f)) (armOf g (arm? g))) (k-split⁺ Γ (pu f) (pu g))
  Lq-blk (curry' f) = k-∘ k-lamωᶜ (Lq-blk f)
  Lq-blk (cata wfF alg) = k-∘ k-lamω (Lq-blk alg)
  Lq-blk (ana wfF coalg) = k-∘ k-lamωᶜ (Lq-blk coalg)
  Lq-blk (loop round) = k-∘ k-lamω (Lq-blk round)
