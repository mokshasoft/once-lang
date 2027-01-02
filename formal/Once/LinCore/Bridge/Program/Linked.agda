-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Program.Linked (was `ExprLinked`, T4b) — plan 0.146 B1.7 (D462): THE BRIDGE'S PROGRAM IS
-- GRADED, from the compile pipeline.
--
-- Each definition's source (`CompileSrc.srcEntries`) refers only to earlier
-- definitions, each at its declared type (`TypeIn`, D753 amended), so at its
-- definition's grade (`GradeIn`, by `type-grade`); with the table's names
-- distinct, the bridge's resolver finds
-- a reference at no other grade (`Bridge.Program.Build.GradedBodies`, `MainGraded`), and
-- the sources' FFI references are declared (`Bridge.Program.Build.SrcsDecl`).
--
-- The walk is `ProgramLinked`'s, in lockstep with master's bundle, over the
-- sources' table; its splice step is `ProgramLinked.poly-tel` at `TypeIn`.
--
-- It also holds the driver lemmas once in `Bridge.Program.Build` (master's
-- table in `Compile.tableOf`'s order, `dc-eq`): moved here (T4b, wave 9,
-- D754) so the back end's cone loads no compile driver, parser or type
-- checker; this module, on the front end's side, already does.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.Bridge.Program.Linked (fmt : TargetNum) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Sum.Properties using (inj₂-injective)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Maybe.Properties using (just-injective)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.String using (String; _==_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Nat.Base using (zero; suc)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; subst; cong; cong₂)
import Data.List.Relation.Unary.All
open import Relation.Nullary using (Dec; yes; no)
open import Data.List using (List; []; _∷_; length)

open import Once.Spec.Type using (Type; Ty)
import Once.Spec.Context as SC
import Once.Spec.Surface.Syntax as Syn
open import Once.IR using (IR; Heap)
open import Once.IRTy using (⌊_⌋)
open import Once.TypeCheck.Scope using (NamedCtx; PolyCtx)
open import Once.TypeCheck.Classify using (TopCtx; ctxWithImportsAndPolys)
import Once.TypeCheck.Elaborate as TE
open import Once.TypeCheck.Link using (resolveExpr)
open import Once.Type.DecEq using (_≟T_)
open import Once.Compile using (validateMain)
open import Once.CompileSrc using (mapSrc; srcM; src-aux; src-main-aux; srcI-aux; srcI-main-aux; srcBody; srcBody-aux; srcBodyI; srcBodyI-aux; srcBodyI-at)
open import Once.Compile.Source using (Src; src; module Src; srcIR)
import Once.Adequacy.FunBundle as FB

------------------------------------------------------------------------
-- 1. A CHECKED DEFINITION'S SOURCE: its resolved term, unoptimized.
------------------------------------------------------------------------

-- the source a successful chain returns
srcOf : ∀ {ty} {ir : IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ ty ⌋} (r : String ⊎ Src ty) → mapSrc r ≡ inj₂ ir → Src ty
srcOf (inj₂ s) _ = s
srcOf (inj₁ _) ()

srcOf-eq : ∀ {ty} {ir : IR ⌊ Once.Spec.Type.Unit {0} ⌋ ⌊ ty ⌋} (r : String ⊎ Src ty) (e : mapSrc r ≡ inj₂ ir) → r ≡ inj₂ (srcOf r e)
srcOf-eq (inj₂ s) _ = refl
srcOf-eq (inj₁ _) ()

module SrcForm (ctx : TopCtx) (polys : PolyCtx) (impsOf : String → TopCtx) (x : String) (ty : Type) (body : Syn.Expr) where
  private
    Γc = NamedCtx.debruijn (ctxWithImportsAndPolys ctx polys)
    uf = (x , ty) ∷ TopCtx.tdefs ctx

  -- `main`'s check passes before its body
  src-body : ∀ (b : Bool) {s} → src-aux Heap false ctx polys impsOf x ty body b ≡ inj₂ s
           → srcBody Heap false ctx polys impsOf x ty body ≡ inj₂ s
  src-body true {s} e = main (validateMain ty) e
    where
      main : (v : String ⊎ ⊤) → src-main-aux Heap false ctx polys impsOf x ty body v ≡ inj₂ s
           → srcBody Heap false ctx polys impsOf x ty body ≡ inj₂ s
      main (inj₁ _) ()
      main (inj₂ _) e′ = e′
  src-body false e = e

  src-bodyI : ∀ (b : Bool) {s} → srcI-aux Heap false ctx polys impsOf x ty body b ≡ inj₂ s
            → srcBodyI Heap false ctx polys impsOf x ty body ≡ inj₂ s
  src-bodyI true {s} e = main (validateMain ty) e
    where
      main : (v : String ⊎ ⊤) → srcI-main-aux Heap false ctx polys impsOf x ty body v ≡ inj₂ s
           → srcBodyI Heap false ctx polys impsOf x ty body ≡ inj₂ s
      main (inj₁ _) ()
      main (inj₂ _) e′ = e′
  src-bodyI false e = e

  body-form : ∀ {se d f} (cr : TE.CheckElabResult Γc ty) → cr ≡ TE.success SC.[] se d f
            → srcBody-aux Heap false ctx polys impsOf x ty refl cr ≡ inj₂ (src refl Heap false (resolveExpr polys impsOf uf 0 se))
  body-form (TE.success _ _ _ _) refl = refl

  bodyI-form : ∀ {se d f} (cr : TE.InferElabResult Γc) → cr ≡ TE.success ty SC.[] se d f
             → srcBodyI-aux Heap false ctx polys impsOf x ty refl cr ≡ inj₂ (src refl Heap false (resolveExpr polys impsOf uf 0 se))
  bodyI-form {se = se} (TE.success _ _ _ _ _) refl = at (ty ≟T ty)
    where
      at : (dd : Dec (ty ≡ ty))
         → srcBodyI-at se Heap false ctx polys impsOf x ty refl dd ≡ inj₂ (src refl Heap false (resolveExpr polys impsOf uf 0 se))
      at (yes refl) = refl
      at (no ¬p)    = ⊥-elim (¬p refl)

  -- ★ a checked definition's source is its checker term, resolved, unoptimized
  src-form : ∀ (ft : Maybe Type) {s se d f} → srcM ft Heap false ctx polys impsOf x ty body ≡ inj₂ s
           → FB.ElabOK ft (ctxWithImportsAndPolys ctx polys) body ty SC.[] se d f
           → s ≡ src refl Heap false (resolveExpr polys impsOf uf 0 se)
  src-form (just _) cf ce = inj₂-injective (trans (sym (src-body (x == "main") cf)) (body-form _ ce))
  src-form nothing  cf ce = inj₂-injective (trans (sym (src-bodyI (x == "main") cf)) (bodyI-form _ ce))

------------------------------------------------------------------------
-- 2. ★ A REFERENCE AT ITS DEFINITION'S GRADE: an earlier definition of the
-- name, whose grade is the reference's key grade (`Bridge.Program.Build.GradedRef`'s).
------------------------------------------------------------------------

open import Data.List.Relation.Unary.Any using (Any; here; there)
import Data.List.Relation.Unary.Any as AnyL
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Nat.Induction using (<-wellFounded)
open import Once.CompileSrc using (srcEntries; consCS; compileFunM-src; se-fun; se-prim; se-prim-conc; se-mono; se-mono-p; se-mono-src; se-poly-main; se-poly-p; se-poly)
open import Once.Compile.Source using (CompiledSrc; mkCompiledSrc; module CompiledSrc)
open CompiledSrc using (csName; csType; csSrc)
open import Once.Spec.Name using (bare)
import Once.Spec.Grade as G
import Once.Spec.Type as ST
open import Once.Spec.Type using (_⇒[_]_; ∅ₖ)
open import Once.LinCore.Core.Syntax fmt using (Gr; act)
open import Once.LinCore.Bridge.IR.Translate fmt using (grade)
import Once.LinCore.Bridge.Program.Build
module ET = Once.LinCore.Bridge.Program.Build fmt using (Bridged; Found; FoundRef; Graded; GradedBodies; GradedRef; MainFound; MainGraded; SrcsDecl; dcCod; dcDom; dcGr; dcIR; exprTable; extendR-at; irE; srcOrder; tblOf; _≟Gr_; module ETProg)
open import Once.LinCore.Bridge.Program.Build fmt using (TypeIn; NamesOK; TypedBodies)
open import Once.Contract using (ISig)
open import Once.TypeCheck.Scope using (lookupImport)
open import Once.TypeCheck.Classify using (ctxAt; baseKinds)
open import Once.TypeCheck.ElaborateSound using (checkElabV; inferElabV; checkSoundOf; soundOf)
open import Once.Weaken using (wk₀-id)
import Once.Compile as C
import Once.Parser as Parser
open Parser.FunInfo using (funName; funType; funBody; funIsPrimitive)
open Parser.PolyFunInfo using (pfunName)
open import Once.Module using (ModTele; []; ffi; mono; poly; teleSig)
open import Once.Spec.Signature using (Signature)
open import Once.Spec.Core.Syntax using (Defs)
import Once.Core.Translate as TR
import Once.Adequacy.ModuleProgram as MP
import Once.Adequacy.AcceptSound as AS
open import Data.Fin using (zero)
open import Once.Adequacy.TelePosition
  using (IAgree; Fresh; scopeNames; declImps-head; iself-step; ++⁻ʳ; fresh-head; fresh-sig; fresh-fun; fresh-poly)
open import Once.Adequacy.ProgramLinked using (SpliceOKR; spliceWith; poly-tel; resolve-refs; imp-defsR; sig-cons; ffi-decl)
open import Once.Adequacy.ElaborateLinked using (DeclIn; Refs-map)
open import Once.Denotation.SurfaceRefs using (Refs)
open import Once.Denotation.ScopeRefs using (FFIRef; ImpRef; PolyRef; InScope)
import Data.String.Properties as SProp

-- a reference's key grade
refGr : ∀ {m} → Ty m → Gr
refGr (A ⇒[ G.mk-kind q π ] B) = grade π
refGr ST.Unit       = act
refGr ST.Void       = act
refGr (X ST.* Y)    = act
refGr (X ST.+ Y)    = act
refGr (ST.μ F)      = act
refGr (ST.ν F f)    = act
refGr ST.Int        = act
refGr ST.Float      = act
refGr (ST.var i)    = act

-- a definition's grade is its type's key grade
dcGr-ref : ∀ (T : Type) → ET.dcGr T ≡ refGr T
dcGr-ref (A ⇒[ G.mk-kind q π ] B) = refl
dcGr-ref ST.Unit       = refl
dcGr-ref ST.Void       = refl
dcGr-ref (X ST.* Y)    = refl
dcGr-ref (X ST.+ Y)    = refl
dcGr-ref (ST.μ F)      = refl
dcGr-ref (ST.ν F f)    = refl
dcGr-ref ST.Int        = refl
dcGr-ref ST.Float      = refl
dcGr-ref (ST.var ())

GradeIn : List CompiledSrc → ∀ {m} → String → Ty m → Set
GradeIn pre x A = Any (λ c → (csName c ≡ bare x) × (ET.dcGr (csType c) ≡ refGr A)) pre

-- (`TypeIn`, a reference at its definition's type, and `NamesOK` are `Bridge.Program.Build`'s: the table's
-- now-induction reads them too)
type-grade : ∀ (pre : List CompiledSrc) {m} {x} {A : Ty m} → TypeIn pre x A → GradeIn pre x A
type-grade pre {zero}  {x} {A} t = AnyL.map (λ {c} p → proj₁ p , trans (cong ET.dcGr (proj₂ p)) (dcGr-ref A)) t
type-grade pre {suc m} ()

-- one more definition below
type-there : ∀ {c pre m x} {A : Ty m} → TypeIn pre x A → TypeIn (c ∷ pre) x A
type-there {m = zero}  t = there t
type-there {m = suc m} ()

-- a definition's name is a bare one (its module's own, `bare x`)
BareName : CompiledSrc → Set
BareName c = Σ String (λ y → csName c ≡ bare y)

module Walk (σ : ISig) where

  -- each definition, over the ones before it: unoptimized, its references at their types, its FFI
  -- declared, its name bare
  Bodies : List CompiledSrc → Set
  Bodies []       = ⊤
  Bodies (c ∷ cs) = Bodies cs × (Src.opt (csSrc c) ≡ false) × Refs (DeclIn σ) (TypeIn cs) (TypeIn cs) (Src.expr (csSrc c)) × BareName c

  record TInv (csc : C.CScope) (pre : List CompiledSrc) : Set where
    field
      iself  : IAgree (C.declImps (C.CScope.ctele csc)) (C.CScope.ctele csc)
      imp-ok : ∀ {x} {A : Type} → lookupImport (C.CScope.cimps csc) x ≡ just A → TypeIn pre x A
      tel-ok : ∀ (I : String → TopCtx) → IAgree I (C.CScope.ctele csc)
             → ∀ {x} {A : Type} → PolyRef (C.cpolys csc) ∅ₖ x A → SpliceOKR (DeclIn σ) (λ {m} → TypeIn pre {m}) (C.cpolys csc) I x A
      bod-ok : Bodies pre
      sig-ok : ∀ {x} {A : Type} → lookupImport (C.CScope.csig csc) x ≡ just A → (x , A) ∈ σ

  -- a reference to an import, at its ground type
  imp-refT : ∀ {csc pre} → TInv csc pre → ∀ {A : Type} {x} → ImpRef (C.CScope.cimps csc) x A → TypeIn pre x A
  imp-refT {pre = pre} inv {x = x} (T , lk , e) = subst (TypeIn pre x) (sym (trans e (wk₀-id T))) (TInv.imp-ok inv lk)

  -- the table grows
  splice-there : ∀ {c pre polys I x} {A : Type} → SpliceOKR (DeclIn σ) (λ {m} → TypeIn pre {m}) polys I x A
               → SpliceOKR (DeclIn σ) (λ {m} → TypeIn (c ∷ pre) {m}) polys I x A
  splice-there {c} {pre} {polys} {I} {x} {A} sp {s} {b} {pre′} lk ac uf fresh {Γ = Γ} =
    Refs-map {Ps = DeclIn σ} {Ps′ = DeclIn σ} {Pc = TypeIn pre} {Pp = TypeIn pre} {Pc′ = TypeIn (c ∷ pre)} {Pp′ = TypeIn (c ∷ pre)}
             (λ r → r) (λ {A′} {x′} t → type-there {c} {pre} {x = x′} {A = A′} t) (λ {A′} {x′} t → type-there {c} {pre} {x = x′} {A = A′} t)
             (spliceWith {Γ = Γ} pre′ ac I uf fresh x A (checkElabV (ctxAt baseKinds (I x) pre′) b A))
             (sp lk ac uf fresh {Γ = Γ})

  -- an FFI declaration joins Σ
  tinv-sig : ∀ {csc pre} (x : String) (ty : Type) → (x , ty) ∈ σ → TInv csc pre → TInv (C.extendSig csc x ty) pre
  tinv-sig x ty d inv = record
    { iself  = TInv.iself inv
    ; imp-ok = TInv.imp-ok inv
    ; tel-ok = TInv.tel-ok inv
    ; bod-ok = TInv.bod-ok inv
    ; sig-ok = sig-cons x ty d (TInv.sig-ok inv)
    }

  -- a definition joins the scope, its source the table
  tinv-entry : ∀ {csc pre} (x : String) (ty : Type) (s : Src ty)
             → Src.opt s ≡ false → Refs (DeclIn σ) (TypeIn pre) (TypeIn pre) (Src.expr s)
             → TInv csc pre → TInv (C.extendScope csc x ty) (mkCompiledSrc (bare x) ty s ∷ pre)
  tinv-entry {csc} {pre} x ty s o r inv = record
    { iself  = TInv.iself inv
    ; imp-ok = imp-defsR (x == "main") {R = TypeIn pre} {R′ = TypeIn (c ∷ pre)} x ty (here (refl , refl)) there (TInv.imp-ok inv)
    ; tel-ok = λ I ia pr → splice-there {c = c} {pre = pre} {polys = C.cpolys csc} {I = I} (TInv.tel-ok inv I ia pr)
    ; bod-ok = TInv.bod-ok inv , o , r , (x , refl)
    ; sig-ok = TInv.sig-ok inv
    }
    where c = mkCompiledSrc (bare x) ty s

  -- a telescope entry joins the scope (`ProgramLinked.poly-tel` at `TypeIn`)
  tinv-poly : ∀ {Σ : Signature} {s} {S : Defs s} {csc pre} {pfi : Parser.PolyFunInfo}
              (ss : TR.SigSig Σ (C.CScope.csig csc)) (is : TR.ImpSig Σ S (C.CScope.cimps csc))
              (ts : TR.TeleSig Σ S (C.telePolys (C.CScope.ctele csc))) (N : MP.Names Σ S (C.CScope.csig csc) is ts)
            → MP.PolyWit Σ (AS.scopeOf csc) pfi SC.[]
            → Data.List.Relation.Unary.All.All (pfunName pfi ≢_) (scopeNames csc)
            → TInv csc pre → TInv (C.addEntry csc pfi) pre
  tinv-poly {csc = csc} {pre} {pfi} ss is ts N W fr inv = record
    { iself  = declImps-head (pfi , C.ctop csc) (C.CScope.ctele csc) (pfunName pfi SProp.≟ pfunName pfi)
               Data.List.Relation.Unary.All.∷ iself-step (pfi , C.ctop csc) (C.CScope.ctele csc) (C.CScope.ctele csc)
                            (++⁻ʳ (Data.List.map proj₁ (C.CScope.cimps csc)) fr) (TInv.iself inv)
    ; imp-ok = TInv.imp-ok inv
    ; tel-ok = poly-tel (λ {m} → TypeIn pre {m}) ss is ts N W (λ {c = c} f → ffi-decl (C.CScope.csig csc) (TInv.sig-ok inv) c f) (imp-refT inv) (TInv.tel-ok inv)
    ; bod-ok = TInv.bod-ok inv
    ; sig-ok = TInv.sig-ok inv
    }

  ----------------------------------------------------------------------
  -- 3. ★ THE WALK, in lockstep with master's bundle and `srcEntries`
  ----------------------------------------------------------------------

  -- the checker's term refers only into its scope (its witness says so)
  inScope : ∀ (ft : Maybe Type) (ctx : NamedCtx 0) (body : Syn.Expr) (ty : Type) {Ψ se d f}
          → FB.ElabOK ft ctx body ty Ψ se d f → InScope ctx se
  inScope (just _) ctx body ty ce = proj₁ (subst (checkSoundOf ctx body ty) ce (proj₂ (checkElabV ctx body ty)))
  inScope nothing  ctx body ty ce = proj₁ (subst (soundOf ctx body) ce (proj₂ (inferElabV ctx body)))

  -- ★ a definition's source, checked in its scope: unoptimized, its references at their types
  body-refs : ∀ {csc pre} → TInv csc pre → (ft : Maybe Type) (x : String) (ty : Type) {body : Syn.Expr} {s : Src ty} → ∀ {se d f}
            → srcM ft Heap false (C.ctop csc) (C.cpolys csc) (C.declImps (C.CScope.ctele csc)) x ty body ≡ inj₂ s
            → FB.ElabOK ft (FB.ctxC csc) body ty SC.[] se d f
            → (Src.opt s ≡ false) × Refs (DeclIn σ) (TypeIn pre) (TypeIn pre) (Src.expr s)
  body-refs {csc} {pre} inv ft x ty {body} {se = se} cf ce =
    subst (λ s′ → (Src.opt s′ ≡ false) × Refs (DeclIn σ) (TypeIn pre) (TypeIn pre) (Src.expr s′))
          (sym (SrcForm.src-form (C.ctop csc) (C.cpolys csc) (C.declImps (C.CScope.ctele csc)) x ty body ft cf ce))
          (refl , resolve-refs (λ {m} → TypeIn pre {m}) (C.cpolys csc) (C.declImps (C.CScope.ctele csc))
                    (TInv.tel-ok inv (C.declImps (C.CScope.ctele csc)) (TInv.iself inv))
                    (<-wellFounded (length (C.cpolys csc))) ((x , ty) ∷ TopCtx.tdefs (C.ctop csc)) 0 se
                    (Refs-map {Ps = FFIRef (C.CScope.csig csc)} {Ps′ = DeclIn σ} {Pc = ImpRef (C.CScope.cimps csc)}
                              {Pp = PolyRef (C.cpolys csc) ∅ₖ} {Pc′ = TypeIn pre} {Pp′ = PolyRef (C.cpolys csc) ∅ₖ}
                              (λ {c = c} f → ffi-decl (C.CScope.csig csc) (TInv.sig-ok inv) c f) (imp-refT inv) (λ r → r) se (inScope ft (FB.ctxC csc) body ty ce)))

  cons-inv : ∀ (c : CompiledSrc) (r : String ⊎ List CompiledSrc) {srcs} → consCS c r ≡ inj₂ srcs
           → Σ (List CompiledSrc) (λ rest → (r ≡ inj₂ rest) × (srcs ≡ c ∷ rest))
  cons-inv c (inj₁ _)    ()
  cons-inv c (inj₂ rest) refl = rest , refl , refl

  walk : ∀ {Σ : Signature} {csc es} (mt : ModTele (AS.scopeOf csc) es) (b : FB.FunBundle csc es)
           {k} {S : Defs k} (ss : TR.SigSig Σ (C.CScope.csig csc)) (is : TR.ImpSig Σ S (C.CScope.cimps csc))
           (ts : TR.TeleSig Σ S (C.telePolys (C.CScope.ctele csc))) (N : MP.Names Σ S (C.CScope.csig csc) is ts) (F : MP.Fresh Σ N es)
           (pre : List CompiledSrc)
       → TInv csc pre → Fresh csc es
       → (∀ {d} → d ∈ teleSig mt → d ∈ σ) → TR.SigIn Σ mt
       → ∀ {srcs} → srcEntries Heap false csc es ≡ inj₂ srcs → Bodies (ET.srcOrder srcs pre)
  walk [] FB.bnil ss is ts N F pre inv fr u uΣ refl = TInv.bod-ok inv
  walk {csc = csc} {es = Parser.e-fun fi ∷ es} (ffi {ty = ty} ep et cc hh rest) (FB.bffi {ty = ty′} ep′ et′ ec eh rest-b)
       ss is ts N F pre inv fr u uΣ {srcs} hyp =
    walk rest (proj₁ packed) (TR.s-ffi cc hh (uΣ (here refl)) ss) is ts (MP.names-ffi _ fi ty F) (MP.fresh-ffi _ fi ty F) pre
         (tinv-sig (funName fi) ty (u (here refl)) inv) (fresh-sig {csc = csc} {fi = fi} {ty = ty} {es = es} fr)
         (λ m → u (there m)) (λ m → uΣ (there m)) (proj₂ packed)
    where
      h₃ : srcEntries Heap false (C.extendSig csc (funName fi) ty′) es ≡ inj₂ srcs
      h₃ = trans (cong₂ (se-prim-conc Heap false csc fi es ty′) (sym ec) (sym eh))
                 (trans (cong (se-prim Heap false csc fi es) (sym et′))
                        (trans (cong (se-fun Heap false csc fi es) (sym ep′)) hyp))
      packed : FB.FunBundle (C.extendSig csc (funName fi) ty) es × (srcEntries Heap false (C.extendSig csc (funName fi) ty) es ≡ inj₂ srcs)
      packed = subst (λ T → FB.FunBundle (C.extendSig csc (funName fi) T) es × (srcEntries Heap false (C.extendSig csc (funName fi) T) es ≡ inj₂ srcs))
                     (just-injective (trans (sym et′) et)) (rest-b , h₃)
  walk (ffi {fi = Parser.mkFunInfo x ft bd prim} refl et cc hh rest) (FB.bcons () rf fc ce cf rest-b) ss is ts N F pre inv fr u uΣ hyp
  walk {Σ = Σ} {csc = csc} {es = Parser.e-poly pfi ∷ es} (poly {Ψ = SC.[]} pr W rest) (FB.bpoly fc ce rest-b) ss is ts N F pre inv fr u uΣ {srcs} hyp =
    walk rest rest-b ss (TR.wkI Σ is) (TR.t-def zero refl (TR.wkT Σ ts)) (MP.names-polyF Σ pfi F) (MP.fresh-poly Σ pfi F) pre
         (tinv-poly ss is ts N W (fresh-head {csc = csc} {e = Parser.e-poly pfi} {es = es} fr) inv)
         (fresh-poly {csc = csc} {pfi = pfi} {es = es} fr) u uΣ (poly-src (pfunName pfi SProp.≟ "main") hyp)
    where
      poly-src : ∀ (dm : Dec (pfunName pfi ≡ "main")) → se-poly-main Heap false csc pfi es dm ≡ inj₂ srcs
               → srcEntries Heap false (C.addEntry csc pfi) es ≡ inj₂ srcs
      poly-src (yes _) ()
      poly-src (no _)  h =
        trans (cong (λ r → se-poly Heap false csc pfi es (C.checkOK r)) (sym ce)) (trans (cong (se-poly-p Heap false csc pfi es) (sym fc)) h)
  walk {Σ = Σ} {csc = csc} {es = Parser.e-fun fi ∷ es} (mono {ty = ty} refl er pr _ rest)
       (FB.bcons {ty = ty′} {Ψ = SC.[]} {irFun = irFun} refl rf fc ce cf rest-b) ss is ts N F pre inv fr u uΣ {srcs} hyp =
    subst (λ l → Bodies (ET.srcOrder l pre)) (sym (proj₂ (proj₂ ci)))
      (walk rest (proj₁ packed) ss (TR.impDefs Σ (funName fi == "main") is) (TR.wkT Σ ts)
            (MP.names-monoF Σ (funName fi == "main") fi ty F) (MP.fresh-mono Σ (funName fi == "main") fi ty F) (c ∷ pre)
            (proj₂ (proj₂ packed)) (fresh-fun {csc = csc} {fi = fi} {ty = ty} {es = es} fr) u uΣ (proj₁ (proj₂ packed)))
    where
      sM = srcM (funType fi) Heap false (C.ctop csc) (C.cpolys csc) (C.declImps (C.CScope.ctele csc)) (funName fi) ty′ (funBody fi)
      e′ : mapSrc sM ≡ inj₂ irFun
      e′ = trans (sym (compileFunM-src (funType fi) Heap false (C.ctop csc) (C.cpolys csc) (C.declImps (C.CScope.ctele csc)) (funName fi) ty′ (funBody fi))) cf
      s = srcOf sM e′
      sm : sM ≡ inj₂ s
      sm = srcOf-eq sM e′
      c = mkCompiledSrc (bare (funName fi)) ty′ s
      h₃ : consCS c (srcEntries Heap false (C.extendScope csc (funName fi) ty′) es) ≡ inj₂ srcs
      h₃ = trans (cong (se-mono-src Heap false csc fi es ty′) (sym sm))
                 (trans (cong (se-mono-p Heap false csc fi es ty′) (sym fc))
                        (trans (cong (se-mono Heap false csc fi es) (sym rf)) hyp))
      ci = cons-inv c (srcEntries Heap false (C.extendScope csc (funName fi) ty′) es) h₃
      br = body-refs inv (funType fi) (funName fi) ty′ sm ce
      P : Type → Set
      P T = FB.FunBundle (C.extendScope csc (funName fi) T) es
            × (srcEntries Heap false (C.extendScope csc (funName fi) T) es ≡ inj₂ (proj₁ ci))
            × TInv (C.extendScope csc (funName fi) T) (c ∷ pre)
      packed : P ty
      packed = subst P (inj₂-injective (trans (sym rf) er))
                     (rest-b , proj₁ (proj₂ ci) , tinv-entry (funName fi) ty′ s (proj₁ br) (proj₂ br) inv)

------------------------------------------------------------------------
-- 4. ★ THE PROGRAM: with the table's names distinct, every hit of the
-- resolver is the one definition of its name, at that definition's grade.
------------------------------------------------------------------------

import Data.List.Relation.Unary.AllPairs as AP
import Data.List.Relation.Unary.AllPairs.Properties as APP
import Data.List.Relation.Unary.All as All
open import Once.Spec.Name using (CanonicalName)
open import Once.CanonicalName using (_≟ᶜ_)
open import Once.IRTy using (_≟IRTy_)
import Once.IRTy as I
open import Once.Spec.Sub using (_<:_; sub-arr; sub-unit; sub-void)
open import Once.Compile using (findMain; findMain-here; moduleToIR; moduleToIR-aux; moduleTable; tableOf; tableOfResult; directCallIR; irFunOf; tableOf-go; CompiledFun)
open import Once.Compile.Main using (EffUU; mainEntry)
open import Once.Type.SubDecide using (_<:?_)
open import Once.CompileSrc using (toCF; mapCF; srcModule; srcModule-aux; module-src; mainOf; mainOf-at)
open import Once.Denotation.Program using (NamesDistinct; IRFun)
open import Once.LinCore.Bridge.Expr.Translate fmt using (Rs)
open import Once.LinCore.Core.Syntax fmt using (Cx)
import Once.Parser.Module.Core as P
open import Once.Module using (ModuleTyped-ef; moduleSig; moduleSig-ef)
open import Once.Adequacy.ModuleLaws using (teleSig≡entrySig)
open import Once.Adequacy.ModuleSig using (sigOf; sig-in)
open import Once.Adequacy.TelePosition using (entries-distinct; none-in-empty)
import Once.Spec.Core.Syntax


------------------------------------------------------------------------
-- MASTER'S TABLE is the sources', in `Compile.tableOf`'s order (moved here from `Bridge.Program.Build`, plan
-- 0.159 T4b: the bridge's back end does not load the compile driver). Master's direct call is
-- `Bridge.Program.Build.dcIR`, by the same cases.
------------------------------------------------------------------------

dc-eq : (T : Type) (ir : IR ⌊ ST.Unit {0} ⌋ ⌊ T ⌋) → directCallIR T ir ≡ (ET.dcDom T , ET.dcCod T , ET.dcIR T ir)
dc-eq (A ⇒[ G.mk-kind G.Zero π ] B) ir = refl
dc-eq (A ⇒[ G.mk-kind G.One π ] B)  ir = refl
dc-eq (A ⇒[ G.mk-kind G.Many π ] B) ir = refl
dc-eq ST.Unit ir = refl
dc-eq ST.Void ir = refl
dc-eq (X ST.* Y) ir = refl
dc-eq (X ST.+ Y) ir = refl
dc-eq (ST.μ F) ir = refl
dc-eq (ST.ν F f) ir = refl
dc-eq ST.Int ir = refl
dc-eq ST.Float ir = refl
dc-eq (ST.var ()) ir

irFunOf-irE : ∀ c → irFunOf (toCF c) ≡ ET.irE c
irFunOf-irE c = cong (λ d → Once.Denotation.Program.irFun (csName c) ⌊ proj₁ d ⌋ ⌊ proj₁ (proj₂ d) ⌋ (proj₂ (proj₂ d))) (dc-eq (csType c) (srcIR (csSrc c)))

tableOf-go-src : ∀ (cs sofar : List CompiledSrc)
               → tableOf-go (Data.List.map toCF cs) (ET.tblOf sofar) ≡ ET.tblOf (ET.srcOrder cs sofar)
tableOf-go-src []       sofar = refl
tableOf-go-src (c ∷ cs) sofar =
  Relation.Binary.PropositionalEquality.trans
    (cong (λ e → tableOf-go (Data.List.map toCF cs) (e ∷ ET.tblOf sofar)) (irFunOf-irE c))
    (tableOf-go-src cs (c ∷ sofar))

-- ★ master's table of a module's compiled definitions is its sources'
tableOf-src : ∀ (cs : List CompiledSrc) → tableOf (Data.List.map toCF cs) ≡ ET.tblOf (ET.srcOrder cs [])
tableOf-src cs = tableOf-go-src cs []

-- a definition of the name, at the grade
Named : CanonicalName → Gr → CompiledSrc → Set
Named f g c = (csName c ≡ f) × (ET.dcGr (csType c) ≡ g)


private
  map-just : ∀ {X Y : Set} {f : X → Y} (r : Maybe X) {h : Y} → Data.Maybe.map f r ≡ just h → Σ X (λ h′ → r ≡ just h′)
  map-just (just x) _ = x , refl
  map-just nothing  ()
    where import Data.Maybe

-- ★ the resolver hits only a definition of the name at the grade
hit : ∀ (cs : List CompiledSrc) {f A B g h} → ET.ETProg.rs (ET.exprTable cs) f A B g ≡ just h → Any (Named f g) cs
hit-at : ∀ (c : CompiledSrc) (cs : List CompiledSrc) {f A B g} dn dd dc dg {h}
       → ET.extendR-at (ET.ETProg.rs (ET.exprTable cs)) c f A B g dn dd dc dg ≡ just h → Any (Named f g) (c ∷ cs)

hit []       ()
hit (c ∷ cs) {f} {A} {B} {g} e =
  hit-at c cs (csName c ≟ᶜ f) (⌊ ET.dcDom (csType c) ⌋ ≟IRTy A) (⌊ ET.dcCod (csType c) ⌋ ≟IRTy B) (ET.dcGr (csType c) ET.≟Gr g) e

hit-at c cs (yes n) (yes _) (yes _) (yes r) e = here (n , r)
hit-at c cs (yes _) (yes _) (yes _) (no _)  ()
hit-at c cs (yes _) (yes _) (no _)  _       e = there (hit cs (proj₂ (map-just _ e)))
hit-at c cs (yes _) (no _)  _       _       e = there (hit cs (proj₂ (map-just _ e)))
hit-at c cs (no _)  _       _       _       e = there (hit cs (proj₂ (map-just _ e)))

-- two definitions of a name in a table of distinct names are one
private
  none : ∀ {nm : CanonicalName} {f g} {cs : List CompiledSrc} → All.All (λ c′ → nm ≢ csName c′) cs → nm ≡ f → Any (Named f g) cs → ⊥
  none (ne All.∷ _)  n (here (n′ , _)) = ne (trans n (sym n′))
  none (_ All.∷ nes) n (there a)       = none nes n a

uniq : ∀ {f g g′} (cs : List CompiledSrc) → NamesOK cs → Any (Named f g) cs → Any (Named f g′) cs → g ≡ g′
uniq (c ∷ cs) (_  AP.∷ _)  (here (_ , r)) (here (_ , r′)) = trans (sym r) r′
uniq (c ∷ cs) (ne AP.∷ _)  (here (n , _)) (there a′)      = ⊥-elim (none ne n a′)
uniq (c ∷ cs) (ne AP.∷ _)  (there a)      (here (n , _))  = ⊥-elim (none ne n a)
uniq (c ∷ cs) (_  AP.∷ nd) (there a)      (there a′)      = uniq cs nd a a′

-- ★ so a key whose name is defined at the grade is graded
graded : ∀ (cs : List CompiledSrc) → NamesOK cs → ∀ {f g} → Any (Named f g) cs → ∀ {A B} → ET.Graded (ET.ETProg.rs (ET.exprTable cs)) f A B g
graded cs nd a g′ e = uniq cs nd (hit cs e) a

graded-ref : ∀ {L : Cx} (rs : Rs L) (x : String) {m} (A : Ty m) → (∀ {D C} → ET.Graded rs (bare x) D C (refGr A)) → ET.GradedRef rs x A
graded-ref rs x (A ⇒[ G.mk-kind G.Zero π ] B) k = k
graded-ref rs x (A ⇒[ G.mk-kind G.One π ] B)  k = k
graded-ref rs x (A ⇒[ G.mk-kind G.Many π ] B) k = k
graded-ref rs x ST.Unit       k = k
graded-ref rs x ST.Void       k = k
graded-ref rs x (X ST.* Y)    k = k
graded-ref rs x (X ST.+ Y)    k = k
graded-ref rs x (ST.μ F)      k = k
graded-ref rs x (ST.ν F f)    k = k
graded-ref rs x ST.Int        k = k
graded-ref rs x ST.Float      k = k
graded-ref rs x (ST.var i)    k = k

-- ★ plan 0.111 S4: A DEFINITION'S KEY RESOLVES, at its type (the names distinct: no
-- later definition stops the lookup at another grade)
Typed : CanonicalName → Type → CompiledSrc → Set
Typed f T c = (csName c ≡ f) × (csType c ≡ T)

private
  weak-found : ∀ {X Y : Set} {f : X → Y} {r : Maybe X} → r ≢ nothing → Data.Maybe.map f r ≢ nothing
  weak-found {r = just _}  h ()
  weak-found {r = nothing} h e = h refl

  none-typed : ∀ {nm : CanonicalName} {f T} {cs : List CompiledSrc} → All.All (λ c′ → nm ≢ csName c′) cs → nm ≡ f → Any (Typed f T) cs → ⊥
  none-typed (ne All.∷ _)  n (here (n′ , _)) = ne (trans n (sym n′))
  none-typed (_ All.∷ nes) n (there a)       = none-typed nes n a

found : ∀ (cs : List CompiledSrc) → NamesOK cs → ∀ {f T} → Any (Typed f T) cs
      → ET.Found (ET.ETProg.rs (ET.exprTable cs)) f ⌊ ET.dcDom T ⌋ ⌊ ET.dcCod T ⌋ (ET.dcGr T)
found (c ∷ cs) _ (here (refl , refl)) =
  go (csName c ≟ᶜ csName c) (⌊ ET.dcDom (csType c) ⌋ ≟IRTy ⌊ ET.dcDom (csType c) ⌋) (⌊ ET.dcCod (csType c) ⌋ ≟IRTy ⌊ ET.dcCod (csType c) ⌋)
     (ET.dcGr (csType c) ET.≟Gr ET.dcGr (csType c))
  where
    go : ∀ dn dd dc dg → ET.extendR-at (ET.ETProg.rs (ET.exprTable cs)) c (csName c) ⌊ ET.dcDom (csType c) ⌋ ⌊ ET.dcCod (csType c) ⌋ (ET.dcGr (csType c)) dn dd dc dg ≢ nothing
    go (yes _) (yes _) (yes _) (yes _) ()
    go (yes _) (yes _) (yes _) (no n)  _ = n refl
    go (yes _) (yes _) (no n)  _       _ = n refl
    go (yes _) (no n)  _       _       _ = n refl
    go (no n)  _       _       _       _ = n refl
found (c ∷ cs) (ne AP.∷ nd) {f} {T} (there a) =
  go (csName c ≟ᶜ f) (⌊ ET.dcDom (csType c) ⌋ ≟IRTy ⌊ ET.dcDom T ⌋) (⌊ ET.dcCod (csType c) ⌋ ≟IRTy ⌊ ET.dcCod T ⌋) (ET.dcGr (csType c) ET.≟Gr ET.dcGr T)
  where
    go : ∀ dn dd dc dg → ET.extendR-at (ET.ETProg.rs (ET.exprTable cs)) c f ⌊ ET.dcDom T ⌋ ⌊ ET.dcCod T ⌋ (ET.dcGr T) dn dd dc dg ≢ nothing
    go (yes n) _ _ _ _ = none-typed ne n a
    go (no _)  _ _ _   = weak-found (found cs nd a)

private
  found-at : ∀ {L : Cx} (rs : Rs L) (x : String) (A : Type) → ET.Found rs (bare x) ⌊ ET.dcDom A ⌋ ⌊ ET.dcCod A ⌋ (ET.dcGr A) → ET.FoundRef rs x A
  found-at rs x (A ⇒[ G.mk-kind G.Zero π ] B) k = k
  found-at rs x (A ⇒[ G.mk-kind G.One π ] B)  k = k
  found-at rs x (A ⇒[ G.mk-kind G.Many π ] B) k = k
  found-at rs x ST.Unit       k = k
  found-at rs x ST.Void       k = k
  found-at rs x (X ST.* Y)    k = k
  found-at rs x (X ST.+ Y)    k = k
  found-at rs x (ST.μ F)      k = k
  found-at rs x (ST.ν F f)    k = k
  found-at rs x ST.Int        k = k
  found-at rs x ST.Float      k = k
  found-at rs x (ST.var ())   k

  found-ref : ∀ (cs : List CompiledSrc) → NamesOK cs → ∀ {m} (x : String) (A : Ty m) → TypeIn cs x A → ET.FoundRef (ET.ETProg.rs (ET.exprTable cs)) x A
  found-ref cs nd {zero}  x A t = found-at (ET.ETProg.rs (ET.exprTable cs)) x A (found cs nd t)
  found-ref cs nd {suc m} x A ()

main-found : ∀ {L : Cx} (rs : Rs L) {T : Type} (pm : T <: EffUU) → ET.Found rs (bare "main") ⌊ ET.dcDom T ⌋ ⌊ ET.dcCod T ⌋ (ET.dcGr T) → ET.MainFound rs pm
main-found rs (sub-arr sub-unit sub-unit g) k = k
main-found rs (sub-arr sub-unit sub-void g) k = k
main-found rs sub-void                      k = k

main-graded : ∀ {L : Cx} (rs : Rs L) {T : Type} (pm : T <: EffUU) → (∀ {D C} → ET.Graded rs (bare "main") D C (ET.dcGr T)) → ET.MainGraded rs pm
main-graded rs (sub-arr a sub-unit g) k = k
main-graded rs (sub-arr a sub-void g) k = k
main-graded rs sub-void               k = k

-- ★ the walk's bodies are the bridge's premises
module Prog (σ : ISig) where
  open Walk σ using (Bodies)

  -- (plan 0.159 imf-cl) the walk's bodies, their references typed (the table's now-induction)
  typed-bodies : ∀ (tl : List CompiledSrc) → Bodies tl → TypedBodies σ tl
  typed-bodies []       _               = tt
  typed-bodies (c ∷ cs) (b , o , r , _) = typed-bodies cs b , o , r

  bodies-graded : ∀ (tl : List CompiledSrc) → NamesOK tl → Bodies tl → ET.GradedBodies tl × ET.SrcsDecl σ tl
  bodies-graded []       _            _           = tt , tt
  bodies-graded (c ∷ cs) (_ AP.∷ nd) (b , o , r , _) =
    (proj₁ rest , o ,
     Refs-map (λ _ → tt)
              (λ {A} {x} t → graded-ref (ET.ETProg.rs (ET.exprTable cs)) x A (graded cs nd (type-grade cs t)))
              (λ {A} {x} t → graded-ref (ET.ETProg.rs (ET.exprTable cs)) x A (graded cs nd (type-grade cs t)))
              (Src.expr (csSrc c)) r) ,
    (Refs-map (λ d → d) (λ {A} {x} t → found-ref cs nd x A t) (λ {A} {x} t → found-ref cs nd x A t) (Src.expr (csSrc c)) r , proj₂ rest)
    where rest = bodies-graded cs nd b

------------------------------------------------------------------------
-- 5. ★★ FROM THE COMPILE PIPELINE: a compiled program's sources, with the
-- bridge's premises (`FlatTop.ExprTop`'s `gb`, `gm`, `srcs`).
------------------------------------------------------------------------

-- main, found among the sources (`Compile.findMain`)
record MainOf (srcs : List CompiledSrc) (ir : IR ⌊ ST.Unit {0} ⌋ ⌊ ST.Unit {0} ⌋) : Set where
  field
    mty : Type
    mpm : mty <: EffUU
    mir : ir ≡ mainEntry mpm
    min : Any (Typed (bare "main") mty) srcs

find-main    : ∀ (srcs : List CompiledSrc) {ir} → findMain (Data.List.map toCF srcs) ≡ just ir → MainOf srcs ir
find-main-at : ∀ (c : CompiledSrc) (cs : List CompiledSrc) {ir} dn dt
             → findMain-here (toCF c) dn dt (findMain (Data.List.map toCF cs)) ≡ just ir → MainOf (c ∷ cs) ir
find-main []       ()
find-main (c ∷ cs) e = find-main-at c cs (csName c ≟ᶜ bare "main") (csType c <:? EffUU) e

private
  there-main : ∀ {c cs ir} → MainOf cs ir → MainOf (c ∷ cs) ir
  there-main mo = record { mty = MainOf.mty mo ; mpm = MainOf.mpm mo ; mir = MainOf.mir mo ; min = there (MainOf.min mo) }

find-main-at c cs (yes n) (yes p) e′ = record { mty = csType c ; mpm = p ; mir = sym (just-injective e′) ; min = here (n , refl) }
find-main-at c cs (yes _) (no _)  e′ = there-main (find-main cs e′)
find-main-at c cs (no _)  _       e′ = there-main (find-main cs e′)

-- ★ …and it is the one the sources' `mainOf` finds (what `Emit` writes the image of)
main-of    : ∀ (srcs : List CompiledSrc) {ir} (e : findMain (Data.List.map toCF srcs) ≡ just ir)
           → mainOf srcs ≡ just (MainOf.mty (find-main srcs e) , MainOf.mpm (find-main srcs e))
main-of-at : ∀ (c : CompiledSrc) (cs : List CompiledSrc) {ir} dn dt
             (e : findMain-here (toCF c) dn dt (findMain (Data.List.map toCF cs)) ≡ just ir)
           → mainOf-at c cs dn dt ≡ just (MainOf.mty (find-main-at c cs dn dt e) , MainOf.mpm (find-main-at c cs dn dt e))
main-of []       ()
main-of (c ∷ cs) e = main-of-at c cs (csName c ≟ᶜ bare "main") (csType c <:? EffUU) e
main-of-at c cs (yes n) (yes p) e′ = refl
main-of-at c cs (yes _) (no _)  e′ = main-of cs e′
main-of-at c cs (no _)  _       e′ = main-of cs e′

-- the table's order keeps what is in it
any-srcOrder : ∀ {P : CompiledSrc → Set} (cs sofar : List CompiledSrc) → Any P cs ⊎ Any P sofar → Any P (ET.srcOrder cs sofar)
any-srcOrder []       sofar (inj₁ ())
any-srcOrder []       sofar (inj₂ a)         = a
any-srcOrder (c ∷ cs) sofar (inj₁ (here p))  = any-srcOrder cs (c ∷ sofar) (inj₂ (here p))
any-srcOrder (c ∷ cs) sofar (inj₁ (there a)) = any-srcOrder cs (c ∷ sofar) (inj₁ a)
any-srcOrder (c ∷ cs) sofar (inj₂ a)         = any-srcOrder cs (c ∷ sofar) (inj₂ (there a))

private
  srcs-of : ∀ (r : String ⊎ List CompiledSrc) {cfs : List CompiledFun} → mapCF r ≡ inj₂ cfs
          → Σ (List CompiledSrc) (λ srcs → (r ≡ inj₂ srcs) × (Data.List.map toCF srcs ≡ cfs))
  srcs-of (inj₁ _)    ()
  srcs-of (inj₂ srcs) refl = srcs , refl , refl

  typed-ef : ∀ (m : P.Resolved) (ef : _) → ModuleTyped-ef m ef → ∀ {es} → ef ≡ inj₂ es → ModTele (AS.scopeOf C.emptyCScope) es
  typed-ef m .(inj₂ _) mt refl = mt

  -- the walk's start: the empty scope
  tinv₀ : ∀ {σ : ISig} → Walk.TInv σ C.emptyCScope []
  tinv₀ = record { iself = All.[] ; imp-ok = λ () ; tel-ok = λ _ _ {x} {A} pr _ → ⊥-elim (no-poly {x} {A} pr) ; bod-ok = tt ; sig-ok = λ () }
    where no-poly : ∀ {x} {A : Type} → PolyRef [] ∅ₖ x A → ⊥
          no-poly (_ , () , _)

record ExprProgram (m : P.Resolved) (ir : IR ⌊ ST.Unit {0} ⌋ ⌊ ST.Unit {0} ⌋) : Set where
  field
    srcs   : List CompiledSrc
    src-eq : srcModule Heap false m ≡ inj₂ srcs
    -- master's table is the sources' (`tableOf-src`)
    tbl-eq : moduleTable m ≡ ET.tblOf (ET.srcOrder srcs [])
    gb     : ET.GradedBodies (ET.srcOrder srcs [])
    sd     : ET.SrcsDecl (moduleSig m) (ET.srcOrder srcs [])
    mty    : Type
    mpm    : mty <: EffUU
    mir    : ir ≡ mainEntry mpm
    mg     : ET.MainGraded (ET.ETProg.rs (ET.exprTable (ET.srcOrder srcs []))) mpm
    mf     : ET.MainFound (ET.ETProg.rs (ET.exprTable (ET.srcOrder srcs []))) mpm
    -- the sources' main is it (`CompileSrc.mainOf`: what `Emit` writes the image of)
    main-eq : mainOf srcs ≡ just (mty , mpm)
    -- the walk's facts the bridge's are derived from (`Prog.bodies-graded`, `graded`):
    -- what a source pass carries over (`LinCore.Inline.Bridged`, D753)
    names  : NamesOK (ET.srcOrder srcs [])
    bod    : Walk.Bodies (moduleSig m) (ET.srcOrder srcs [])
    mmin   : Any (Typed (bare "main") mty) (ET.srcOrder srcs [])

-- the program's facts are used by their types: sealed, so their walk never
-- unfolds where they are used
opaque
  seal : ∀ {A : Set} → A → A
  seal a = a

-- ★★ a compiled program (`moduleToProgram-linked`'s premises) is the bridge's
-- (sealed whole: `expr-program` unfolds to `seal (expr-program′ …)`, a short stuck term, so two
-- uses of it are equal without comparing its fields)
expr-program′ : ∀ (m : P.Resolved) (ir : IR ⌊ ST.Unit {0} ⌋ ⌊ ST.Unit {0} ⌋)
              → moduleToIR m ≡ just ir → NamesDistinct (moduleTable m) → ExprProgram m ir

expr-program : ∀ (m : P.Resolved) (ir : IR ⌊ ST.Unit {0} ⌋ ⌊ ST.Unit {0} ⌋)
             → moduleToIR m ≡ just ir → NamesDistinct (moduleTable m) → ExprProgram m ir
expr-program m ir mi nd = seal (expr-program′ m ir mi nd)

expr-program′ m ir mi nd = record
  { srcs   = srcs
  ; src-eq = proj₁ (proj₂ so)
  ; tbl-eq = tbl-eq
  ; gb     = proj₁ bg
  ; sd     = proj₂ bg
  ; mty    = MainOf.mty mo
  ; mpm    = MainOf.mpm mo
  ; mir    = MainOf.mir mo
  ; mg     = main-graded (ET.ETProg.rs (ET.exprTable tl)) (MainOf.mpm mo)
                         (graded tl names (AnyL.map (λ p → proj₁ p , cong ET.dcGr (proj₂ p)) (any-srcOrder srcs [] (inj₁ (MainOf.min mo)))))
  ; mf     = main-found (ET.ETProg.rs (ET.exprTable tl)) (MainOf.mpm mo) (found tl names (any-srcOrder srcs [] (inj₁ (MainOf.min mo))))
  ; main-eq = main-of srcs fm
  ; names  = names
  ; bod    = bodies
  ; mmin   = any-srcOrder srcs [] (inj₁ (MainOf.min mo))
  }
  where
    node = FB.program-node m ir mi
    es   = proj₁ node
    ef   = proj₁ (proj₂ node)
    b    = proj₁ (proj₂ (proj₂ node))
    ceq  = proj₂ (proj₂ (proj₂ node))
    so   = srcs-of (srcModule Heap false m) (trans (sym (module-src Heap false m)) ceq)
    srcs = proj₁ so
    tl   = ET.srcOrder srcs []
    tbl-eq : moduleTable m ≡ ET.tblOf tl
    tbl-eq = trans (cong tableOfResult ceq) (trans (cong tableOf (sym (proj₂ (proj₂ so)))) (tableOf-src srcs))
    names : NamesOK tl
    names = APP.map⁻ (subst NamesDistinct tbl-eq nd)
    mt₀ = typed-ef m _ (AS.moduleToIR-typed m mi) ef
    u : ∀ {d} → d ∈ teleSig mt₀ → d ∈ moduleSig m
    u {d} k = subst (d ∈_) (trans (teleSig≡entrySig mt₀) (sym (cong moduleSig-ef ef))) k
    hyp : srcEntries Heap false C.emptyCScope es ≡ inj₂ srcs
    hyp = trans (sym (cong (srcModule-aux Heap false m) ef)) (proj₁ (proj₂ so))
    bodies = Walk.walk (moduleSig m) mt₀ b {S = Once.Spec.Core.Syntax.[]} TR.[] TR.[] TR.[] (MP.names₀ (sigOf (teleSig mt₀)))
                       (MP.fresh₀ (sigOf (teleSig mt₀)) (entries-distinct m ef)) [] tinv₀
                       (entries-distinct m ef , none-in-empty _) u (sig-in mt₀) hyp
    bg = Prog.bodies-graded (moduleSig m) tl names bodies
    fm : findMain (Data.List.map toCF srcs) ≡ just ir
    fm = trans (cong findMain (proj₂ (proj₂ so))) (trans (sym (cong moduleToIR-aux ceq)) mi)
    mo = find-main srcs fm

-- ★★ …as the arch apexes take it (`Bridge.Program.Build.Bridged`), over any table equal to master's
bridged : ∀ (m : P.Resolved) (ir : IR ⌊ ST.Unit {0} ⌋ ⌊ ST.Unit {0} ⌋) {tbl : List IRFun}
        → moduleToIR m ≡ just ir → NamesDistinct (moduleTable m) → moduleTable m ≡ tbl
        → ET.Bridged (moduleSig m) tbl ir
bridged m ir mi nd te = record
  { tl = ET.srcOrder EPm.srcs [] ; gb = EPm.gb ; sd = EPm.sd ; nd = EPm.names ; tb = Prog.typed-bodies (moduleSig m) (ET.srcOrder EPm.srcs []) EPm.bod ; mty = EPm.mty ; mpm = EPm.mpm ; mg = EPm.mg ; mf = EPm.mf
  ; tbl-eq = trans (sym EPm.tbl-eq) te ; mir = EPm.mir }
  where module EPm = ExprProgram (expr-program m ir mi nd)
