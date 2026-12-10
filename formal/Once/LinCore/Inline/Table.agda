-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Inline.Table — plan 0.159, D753 (amended): THE INLINED
-- TABLE MEANS WHAT THE SOURCES' TABLE MEANS, for every decider.
--
-- By induction over the definitions in source order, the pass's own order
-- (`Inline.Defs.pass`; no recursion, D241: each entry is evaluated in the
-- table below it). At each point, over the original table below (`acc`)
-- and the inlined one (`accᵢ`, the same names and types, `Inline.Pass.Same`):
--
--   * `re`: the two tables' call environments are related at every call
--     (`EvalRel.RelEnv`), so the next entries are too (`re-cons`): an
--     inlined body is `Sim` its original (`Inline.Step.sim-inl`);
--   * `qt`: EFFECT SOUNDNESS AT THE TABLE (the premise `QRef` of
--     `EffectSoundness.Fundamental`): a reference at its definition's type
--     (`Bridge.Program.Linked.TypeIn`) returns a silent value at once, discharged entry
--     by entry from the fundamental lemma at the entry's body (`qref-hit`)
--     and kept as the table grows (`qref-skip`);
--   * `bo`: each body the pass keeps is related to the reference it
--     replaces (`BodyInv`). That is the step `closure f ↦ closed e_f`: at an
--     arrow, the reference is the closure that runs `f`'s body at each call,
--     the body runs once; they agree because the body is silent
--     (`abi-quiet`, the η-step effect soundness gives). Kept as the table
--     grows: a term's meaning does not change by entries it never calls
--     (`weakˡ`, `weakʳ`, names distinct).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (Interp)
open import Once.LinCore.Inline.Defs using (Decider)

module Once.LinCore.Inline.Table (fmt : TargetNum) (ι : Interp) (d : Decider) where

open import Data.Bool using (Bool; true; false)
open import Data.Nat using (zero; suc)
open import Data.Unit using (⊤; tt)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (inj₁)
open import Data.String using (String)
open import Data.List using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All as All
open import Data.List.Relation.Unary.Any using (Any; here; there)
open import Data.List.Relation.Unary.AllPairs using ([]; _∷_)
open import Data.List.Relation.Binary.Pointwise using ([]; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe.Relation.Unary.All as MAll
open import Relation.Nullary using (yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst; subst₂)

open import Once.Spec.Grade using (mk-kind; Zero; One; Many; fin; pureᶠ; actᶠ; eff)
open import Once.Spec.Type using (Ty; Type; Unit; Void; Int; Float; _*_; _+_; _⇒[_]_; μ; ν; var)
open import Once.Spec.Name using (CanonicalName; bare)
open import Once.Spec.Context using (Ctx; ∅; []; _▸_)
open import Once.CanonicalName using (_≟ᶜ_)
open import Once.Contract using (ISig)
open import Once.IR using (IR; AllocMode; _∘_; ⟨_,_⟩; id; apply; terminal)
open import Once.IRTy using (IRTy; ⌊_⌋; ⌈_⌉; _≟IRTy_; _⇛[_]_)
import Once.IRTy as II
open import Once.IR.Ref using (refIR)
open import Once.IR.Semantics.Trace using (T; ret; pureHalf)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; bindBlock)
open T∞ using (force)
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.Denotation.Program using (IRFun; irFun; tableEnv; tableCalls; tableEnv-at; LinkedAt; LinkedAt-at; Linked; Declared; leaves-map)
open Once.Denotation.Program.IRFun using (fname; fdom; fcod)
open import Once.Denotation.EvalRel using (RelEnv; eval-rel; table-self; calls-self)
open import Once.Denotation.TraceMonadInfLaws using (RelS; RelSB; s-ret; module RelS)
open RelS using (forceS)
open import Once.Denotation.ValueRel using (RelD; retargetˡ; retargetʳ)
open import Once.Denotation.ValueRelPER using (RelS-trans; RelD-trans)
open import Once.Denotation.SurfaceRefs using (Refs)
open import Once.Surface.Syntax using (Expr)
open import Once.Surface.Elaborate using (elaborate)
open import Once.Adequacy.ElaborateLinked using (DeclIn; RefLinked; Refs-map; elaborate-linked′; linkedAt-here; linkedAt-cons)
import Once.Adequacy.TableCall
open import Once.Compile.Source using (CompiledSrc; mkCompiledSrc; module CompiledSrc; Src; src; module Src)
open CompiledSrc using (csName; csType; csSrc)
import Once.LinCore.Bridge.Program.Build
open import Once.LinCore.Bridge.Program.Linked fmt using (TypeIn; type-there; BareName; NamesOK; module Walk)
open import Once.LinCore.Inline.Defs using (Bodies; pass; inl; inlCs; addBody; nameOf; closedOf; rootOf)
open import Once.LinCore.Inline.Pass using (Same; module RefsKept)
open import Once.LinCore.Inline.Bridged fmt using (type-same)
import Once.LinCore.Inline.Sim
import Once.LinCore.Inline.Step
open import Once.Metatheory.EffectSoundness.Predicate using (Quiet; quiet; quiet-≡; Q; QNow)
import Once.Metatheory.EffectSoundness.Fundamental as F
import Once.Metatheory.EffectSoundness.World as W

private
  module ET = Once.LinCore.Bridge.Program.Build fmt
  φ = pureHalf ι
  σ : ISig
  σ = Interp.sig ι
  module TC = Once.Adequacy.TableCall fmt φ

-- a table's call environment
Env : List CompiledSrc → CallEnv
Env pre = tableEnv fmt φ (ET.tblOf pre)

------------------------------------------------------------------------
-- 1. NAMES: a call a table links, a definition apart from every name of it.
------------------------------------------------------------------------

linked-name    : ∀ (tbl : List IRFun) {f A B} → LinkedAt tbl f A B → Any (λ e → fname e ≡ f) tbl
linked-name-at : ∀ (e : IRFun) (es : List IRFun) {f A B} d₁ d₂ d₃ → LinkedAt-at e es f A B d₁ d₂ d₃ → Any (λ e′ → fname e′ ≡ f) (e ∷ es)
linked-name []       ()
linked-name (e ∷ es) {f} {A} {B} l = linked-name-at e es (fname e ≟ᶜ f) (fdom e ≟IRTy A) (fcod e ≟IRTy B) l
linked-name-at e es (yes p) (yes _) (yes _) _ = here p
linked-name-at e es (yes _) (yes _) (no _)  l = there (linked-name es l)
linked-name-at e es (yes _) (no _)  _       l = there (linked-name es l)
linked-name-at e es (no _)  _       _       l = there (linked-name es l)

apart : ∀ {n : CanonicalName} (xs : List CompiledSrc) → All (λ c → n ≢ csName c) xs → ∀ {f} → Any (λ e → fname e ≡ f) (ET.tblOf xs) → n ≢ f
apart (c ∷ cs) (ne ∷ _)   (here p)  q = ne (trans q (sym p))
apart (c ∷ cs) (_  ∷ nes) (there a) q = apart cs nes a q

apart-ref : ∀ {n : CanonicalName} (xs : List CompiledSrc) → All (λ c → n ≢ csName c) xs → ∀ {x} {A : Type} → TypeIn xs x A → n ≢ bare x
apart-ref (c ∷ cs) (ne ∷ _)   (here (p , _)) q = ne (trans q (sym p))
apart-ref (c ∷ cs) (_  ∷ nes) (there t)      q = apart-ref cs nes t q

fresh-same : ∀ {n : CanonicalName} {xs ys} → Same xs ys → All (λ c → n ≢ csName c) xs → All (λ c → n ≢ csName c) ys
fresh-same []             []         = []
fresh-same ((e , _) ∷ s) (ne ∷ nes) = (λ q → ne (trans q (sym e))) ∷ fresh-same s nes

-- ★ a reference at its definition's type calls the definition's entry
entry-linked : ∀ (xs : List CompiledSrc) {x} {T : Type} → TypeIn xs x T → LinkedAt (ET.tblOf xs) (bare x) ⌊ ET.dcDom T ⌋ ⌊ ET.dcCod T ⌋
entry-linked (mkCompiledSrc n T′ s ∷ cs) (here (refl , refl)) = linkedAt-here (ET.irE (mkCompiledSrc n T′ s)) (ET.tblOf cs)
entry-linked (c ∷ cs)                    (there t)            = linkedAt-cons (ET.irE c) (ET.tblOf cs) (entry-linked cs t)

type-linked : ∀ (xs : List CompiledSrc) {x} {A : Type} → TypeIn xs x A → RefLinked σ (ET.tblOf xs) x A
type-linked xs {A = A ⇒[ mk-kind Zero π ] B} t = entry-linked xs t , tt
type-linked xs {A = A ⇒[ mk-kind One π ] B}  t = entry-linked xs t , tt
type-linked xs {A = A ⇒[ mk-kind Many π ] B} t = entry-linked xs t , tt
type-linked xs {A = Unit}    t = entry-linked xs t , tt
type-linked xs {A = Void}    t = entry-linked xs t , tt
type-linked xs {A = A * B}   t = entry-linked xs t , tt
type-linked xs {A = A + B}   t = entry-linked xs t , tt
type-linked xs {A = μ F}     t = entry-linked xs t , tt
type-linked xs {A = ν F π}   t = entry-linked xs t , tt
type-linked xs {A = Int}     t = entry-linked xs t , tt
type-linked xs {A = Float}   t = entry-linked xs t , tt
type-linked xs {A = var ()}  t

-- …and so a term whose references are at their types calls only the table's entries
refs-linked : ∀ (xs : List CompiledSrc) (am : AllocMode) {n} {Γ : Ctx 0 n} {Ψ} {A : Type} (e : Expr Γ Ψ A)
            → Refs (DeclIn σ) (TypeIn xs) (TypeIn xs) e → Linked σ (ET.tblOf xs) (elaborate am e)
refs-linked xs am e r =
  elaborate-linked′ {σ = σ} (ET.tblOf xs) am e
    (Refs-map {Ps = DeclIn σ} {Ps′ = DeclIn σ} {Pc = TypeIn xs} {Pp = TypeIn xs} {Pc′ = RefLinked σ (ET.tblOf xs)} {Pp′ = RefLinked σ (ET.tblOf xs)}
              (λ x → x) (λ t → type-linked xs t) (λ t → type-linked xs t) e r)

------------------------------------------------------------------------
-- 2. WEAKENING: an entry a term never calls does not change its meaning.
------------------------------------------------------------------------

module _ (e : IRFun) (es : List IRFun) (ne : ∀ {f} → Any (λ e′ → fname e′ ≡ f) es → fname e ≢ f) where
  private
    module L = Once.LinCore.Inline.Sim fmt (tableEnv fmt φ (e ∷ es)) (tableEnv fmt φ es) refl
    module R = Once.LinCore.Inline.Sim fmt (tableEnv fmt φ es) (tableEnv fmt φ (e ∷ es)) refl

  weakˡ : ∀ {A B} (ir : IR A B) → Linked σ es ir → ∀ {a a′} → RelD ⌈ A ⌉ a a′
        → RelS (RelD ⌈ B ⌉) (evalᴰ fmt (tableEnv fmt φ (e ∷ es)) ir a) (evalᴰ fmt (tableEnv fmt φ es) ir a′)
  weakˡ ir lk =
    L.eval-rel-at ir
      (leaves-map {C = LinkedAt} {C′ = λ _ f A B → L.RelAt f A B} {i = es} {i′ = tt} {S = Declared σ} {S′ = λ _ → ⊤}
                  (λ f A B l {a} r → retargetˡ (cong force (TC.tableEnv-skip e es (ne (linked-name es l)) a)) (calls-self fmt φ es f A B r))
                  (λ si _ → tt) ir lk)

  weakʳ : ∀ {A B} (ir : IR A B) → Linked σ es ir → ∀ {a a′} → RelD ⌈ A ⌉ a a′
        → RelS (RelD ⌈ B ⌉) (evalᴰ fmt (tableEnv fmt φ es) ir a) (evalᴰ fmt (tableEnv fmt φ (e ∷ es)) ir a′)
  weakʳ ir lk =
    R.eval-rel-at ir
      (leaves-map {C = LinkedAt} {C′ = λ _ f A B → R.RelAt f A B} {i = es} {i′ = tt} {S = Declared σ} {S′ = λ _ → ⊤}
                  (λ f A B l {a} {a′} r → retargetʳ (cong force (TC.tableEnv-skip e es (ne (linked-name es l)) a′)) (calls-self fmt φ es f A B r))
                  (λ si _ → tt) ir lk)

------------------------------------------------------------------------
-- 3. AN ENTRY'S REFERENCE: the closure that runs its body (the direct-call
-- ABI, D064), which a silent body's value is related to (the η-step).
------------------------------------------------------------------------

-- an uncurried entry runs its body's closure on the argument
uncurry-force : ∀ (ρ : CallEnv) {X Y π} (ir : IR II.Unit (X ⇛[ π ] Y)) {v} → force (evalᴰ fmt ρ ir tt) ≡ ret (inj₁ v)
              → ∀ a → force (evalᴰ fmt ρ (apply ∘ ⟨ ir ∘ terminal , id ⟩) a) ≡ force (v a)
uncurry-force ρ {X} {Y} {π} ir e a =
  cong (λ b → bindBlock (bindBlock b (λ f′ → evalᴰ fmt ρ (id {A = X}) a >>=∞ λ c → return∞ (f′ , c))) (evalᴰ fmt ρ (apply {A = X} {B = Y} {π = π}))) e

private
  ret-inv : ∀ {X Y} {R : X → Y → Set} {x y} → RelSB R (ret (inj₁ x)) (ret (inj₁ y)) → R x y
  ret-inv (s-ret r) = r

-- ★ THE η-STEP: a run that returns a closure at once is related to the closure that runs it
quiet-rel : ∀ {X Y : IRTy} {π} {M : T∞ ⟦ X ⇛[ π ] Y ⟧ᴰᴵ} {v} {g : ⟦ X ⇛[ π ] Y ⟧ᴰᴵ} → force M ≡ ret (inj₁ v)
          → RelS (RelD ⌈ X ⇛[ π ] Y ⌉) M M → (∀ a → force (g a) ≡ force (v a))
          → RelS (RelD ⌈ X ⇛[ π ] Y ⌉) M (return∞ g)
forceS (quiet-rel {X = X} {Y} {π} {M} {v} {g} e self gv) =
  subst (λ t → RelSB (RelD ⌈ X ⇛[ π ] Y ⌉) t (ret (inj₁ g))) (sym e)
        (s-ret (λ {a} {a′} ra → retargetʳ (gv a′) (ret-inv (subst₂ (RelSB (RelD ⌈ X ⇛[ π ] Y ⌉)) e e (forceS self)) ra)))

private
  self : ∀ (es : List IRFun) {A} (ir : IR II.Unit A) → RelS (RelD ⌈ A ⌉) (evalᴰ fmt (tableEnv fmt φ es) ir tt) (evalᴰ fmt (tableEnv fmt φ es) ir tt)
  self es ir = eval-rel fmt (table-self fmt φ es) ir {tt} {tt} tt

-- ★ a silent body's run is related to its entry's reference (S1, at the table)
abi-quiet : ∀ (T : Type) (y : String) (es : List IRFun) (ir : IR II.Unit ⌊ T ⌋) {v} → force (evalᴰ fmt (tableEnv fmt φ es) ir tt) ≡ ret (inj₁ v)
          → RelS (RelD ⌈ ⌊ T ⌋ ⌉) (evalᴰ fmt (tableEnv fmt φ es) ir tt)
                 (evalᴰ fmt (tableEnv fmt φ (irFun (bare y) ⌊ ET.dcDom T ⌋ ⌊ ET.dcCod T ⌋ (ET.dcIR T ir) ∷ es)) (refIR T (bare y)) tt)
abi-quiet (A ⇒[ mk-kind Zero π ] B) y es ir e =
  quiet-rel {X = II.Unit} {Y = ⌊ B ⌋} {π = π} e (self es ir) (λ a → trans (cong force (TC.tableEnv-hit (bare y) _ _ (ET.dcIR (A ⇒[ mk-kind Zero π ] B) ir) es a)) (uncurry-force (tableEnv fmt φ es) ir e a))
abi-quiet (A ⇒[ mk-kind One π ] B) y es ir e =
  quiet-rel {X = ⌊ A ⌋} {Y = ⌊ B ⌋} {π = π} e (self es ir) (λ a → trans (cong force (TC.tableEnv-hit (bare y) _ _ (ET.dcIR (A ⇒[ mk-kind One π ] B) ir) es a)) (uncurry-force (tableEnv fmt φ es) ir e a))
abi-quiet (A ⇒[ mk-kind Many π ] B) y es ir e =
  quiet-rel {X = ⌊ A ⌋} {Y = ⌊ B ⌋} {π = π} e (self es ir) (λ a → trans (cong force (TC.tableEnv-hit (bare y) _ _ (ET.dcIR (A ⇒[ mk-kind Many π ] B) ir) es a)) (uncurry-force (tableEnv fmt φ es) ir e a))
abi-quiet Unit    y es ir e = retargetʳ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) (self es ir)
abi-quiet Void    y es ir e = retargetʳ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) (self es ir)
abi-quiet (A * B) y es ir e = retargetʳ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) (self es ir)
abi-quiet (A + B) y es ir e = retargetʳ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) (self es ir)
abi-quiet (μ F)   y es ir e = retargetʳ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) (self es ir)
abi-quiet (ν F π) y es ir e = retargetʳ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) (self es ir)
abi-quiet Int     y es ir e = retargetʳ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) (self es ir)
abi-quiet Float   y es ir e = retargetʳ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) (self es ir)
abi-quiet (var ()) y es ir e

------------------------------------------------------------------------
-- 4. ★ EFFECT SOUNDNESS AT THE TABLE: `QRef`, entry by entry.
------------------------------------------------------------------------

-- the head entry's reference, from its body's silence
qref-hit : ∀ (T : Type) (y : String) (es : List IRFun) (ir : IR II.Unit ⌊ T ⌋) → QNow T (evalᴰ fmt (tableEnv fmt φ es) ir tt)
         → F.QRef fmt (tableEnv fmt φ (irFun (bare y) ⌊ ET.dcDom T ⌋ ⌊ ET.dcCod T ⌋ (ET.dcIR T ir) ∷ es)) y T
qref-hit (A ⇒[ mk-kind Zero (fin pureᶠ) ] B) y es ir (quiet v e qv) =
  quiet _ refl (quiet-≡ (trans (cong force (TC.tableEnv-hit (bare y) _ _ (ET.dcIR (A ⇒[ mk-kind Zero (fin pureᶠ) ] B) ir) es tt)) (uncurry-force (tableEnv fmt φ es) ir e tt)) qv)
qref-hit (A ⇒[ mk-kind One (fin pureᶠ) ] B) y es ir (quiet v e qv) =
  quiet _ refl (λ a qa → quiet-≡ (trans (cong force (TC.tableEnv-hit (bare y) _ _ (ET.dcIR (A ⇒[ mk-kind One (fin pureᶠ) ] B) ir) es a)) (uncurry-force (tableEnv fmt φ es) ir e a)) (qv a qa))
qref-hit (A ⇒[ mk-kind Many (fin pureᶠ) ] B) y es ir (quiet v e qv) =
  quiet _ refl (λ a qa → quiet-≡ (trans (cong force (TC.tableEnv-hit (bare y) _ _ (ET.dcIR (A ⇒[ mk-kind Many (fin pureᶠ) ] B) ir) es a)) (uncurry-force (tableEnv fmt φ es) ir e a)) (qv a qa))
qref-hit (A ⇒[ mk-kind Zero (fin actᶠ) ] B) y es ir q = quiet _ refl tt
qref-hit (A ⇒[ mk-kind One (fin actᶠ) ] B)  y es ir q = quiet _ refl tt
qref-hit (A ⇒[ mk-kind Many (fin actᶠ) ] B) y es ir q = quiet _ refl tt
qref-hit (A ⇒[ mk-kind Zero eff ] B)        y es ir q = quiet _ refl tt
qref-hit (A ⇒[ mk-kind One eff ] B)         y es ir q = quiet _ refl tt
qref-hit (A ⇒[ mk-kind Many eff ] B)        y es ir q = quiet _ refl tt
qref-hit Unit    y es ir q = quiet-≡ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) q
qref-hit Void    y es ir q = quiet-≡ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) q
qref-hit (A * B) y es ir q = quiet-≡ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) q
qref-hit (A + B) y es ir q = quiet-≡ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) q
qref-hit (μ F)   y es ir q = quiet-≡ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) q
qref-hit (ν F π) y es ir q = quiet-≡ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) q
qref-hit Int     y es ir q = quiet-≡ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) q
qref-hit Float   y es ir q = quiet-≡ (cong force (TC.tableEnv-hit (bare y) _ _ ir es tt)) q
qref-hit (var ()) y es ir q

-- an entry of another name keeps a reference's silence
qref-skip : ∀ (A : Type) (x : String) (e : IRFun) (es : List IRFun) → fname e ≢ bare x
          → F.QRef fmt (tableEnv fmt φ es) x A → F.QRef fmt (tableEnv fmt φ (e ∷ es)) x A
qref-skip (A ⇒[ mk-kind Zero (fin pureᶠ) ] B) x e es ne (quiet v refl qv) =
  quiet _ refl (quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) qv)
qref-skip (A ⇒[ mk-kind One (fin pureᶠ) ] B) x e es ne (quiet v refl qv) =
  quiet _ refl (λ a qa → quiet-≡ (cong force (TC.tableEnv-skip e es ne a)) (qv a qa))
qref-skip (A ⇒[ mk-kind Many (fin pureᶠ) ] B) x e es ne (quiet v refl qv) =
  quiet _ refl (λ a qa → quiet-≡ (cong force (TC.tableEnv-skip e es ne a)) (qv a qa))
qref-skip (A ⇒[ mk-kind Zero (fin actᶠ) ] B) x e es ne q = quiet _ refl tt
qref-skip (A ⇒[ mk-kind One (fin actᶠ) ] B)  x e es ne q = quiet _ refl tt
qref-skip (A ⇒[ mk-kind Many (fin actᶠ) ] B) x e es ne q = quiet _ refl tt
qref-skip (A ⇒[ mk-kind Zero eff ] B)        x e es ne q = quiet _ refl tt
qref-skip (A ⇒[ mk-kind One eff ] B)         x e es ne q = quiet _ refl tt
qref-skip (A ⇒[ mk-kind Many eff ] B)        x e es ne q = quiet _ refl tt
qref-skip Unit    x e es ne q = quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) q
qref-skip Void    x e es ne q = quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) q
qref-skip (A * B) x e es ne q = quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) q
qref-skip (A + B) x e es ne q = quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) q
qref-skip (μ F)   x e es ne q = quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) q
qref-skip (ν F π) x e es ne q = quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) q
qref-skip Int     x e es ne q = quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) q
qref-skip Float   x e es ne q = quiet-≡ (cong force (TC.tableEnv-skip e es ne tt)) q
qref-skip (var ()) x e es ne q

-- every reference into a table, at its definition's type, is silent
QTable : List CompiledSrc → Set
QTable pre = ∀ {x} {A : Type} → TypeIn pre x A → F.QRef fmt (Env pre) x A

------------------------------------------------------------------------
-- 5. TWO TABLES OF THE SAME KEYS, their bodies related, are related.
------------------------------------------------------------------------

re-cons : ∀ (f : CanonicalName) (D E : IRTy) (bᵢ b : IR D E) (esᵢ es : List IRFun)
        → RelEnv fmt (tableEnv fmt φ esᵢ) (tableEnv fmt φ es)
        → (∀ {a a′} → RelD ⌈ D ⌉ a a′ → RelS (RelD ⌈ E ⌉) (evalᴰ fmt (tableEnv fmt φ esᵢ) bᵢ a) (evalᴰ fmt (tableEnv fmt φ es) b a′))
        → RelEnv fmt (tableEnv fmt φ (irFun f D E bᵢ ∷ esᵢ)) (tableEnv fmt φ (irFun f D E b ∷ es))
re-cons f D E bᵢ b esᵢ es re h = (λ g A B r → at g A B (f ≟ᶜ g) (D ≟IRTy A) (E ≟IRTy B) r) , refl
  where
    at : ∀ g A B d₁ d₂ d₃ {a a′} → RelD ⌈ A ⌉ a a′
       → RelS (RelD ⌈ B ⌉) (tableEnv-at fmt φ (irFun f D E bᵢ) esᵢ g A B d₁ d₂ d₃ a) (tableEnv-at fmt φ (irFun f D E b) es g A B d₁ d₂ d₃ a′)
    hit : ∀ {A B} (p : D ≡ A) (q : E ≡ B) {a a′} → RelD ⌈ A ⌉ a a′
        → RelS (RelD ⌈ B ⌉) (subst (λ Y → T∞ ⟦ Y ⟧ᴰᴵ) q (evalᴰ fmt (tableEnv fmt φ esᵢ) bᵢ (subst ⟦_⟧ᴰᴵ (sym p) a)))
                            (subst (λ Y → T∞ ⟦ Y ⟧ᴰᴵ) q (evalᴰ fmt (tableEnv fmt φ es) b (subst ⟦_⟧ᴰᴵ (sym p) a′)))
    hit refl refl r = h r

    at g A B (yes _) (yes p) (yes q) r = hit p q r
    at g A B (yes _) (yes _) (no _)  r = proj₁ re g A B r
    at g A B (yes _) (no _)     _          r = proj₁ re g A B r
    at g A B (no _)  _          _          r = proj₁ re g A B r

-- an entry's direct-call form, at related bodies
module _ {ρ₁ ρ₂ : CallEnv} (re : RelEnv fmt ρ₁ ρ₂) where
  open Once.LinCore.Inline.Sim fmt ρ₁ ρ₂ (proj₂ re) using (Sim; s-∘; s-pair; sim-refl)

  dc-sim : ∀ (T : Type) {x y : IR II.Unit ⌊ T ⌋} → Sim x y → Sim (ET.dcIR T x) (ET.dcIR T y)
  dc-sim (A ⇒[ mk-kind Zero π ] B) s = s-∘ (sim-refl re apply) (s-pair (s-∘ s (sim-refl re terminal)) (sim-refl re id))
  dc-sim (A ⇒[ mk-kind One π ] B)  s = s-∘ (sim-refl re apply) (s-pair (s-∘ s (sim-refl re terminal)) (sim-refl re id))
  dc-sim (A ⇒[ mk-kind Many π ] B) s = s-∘ (sim-refl re apply) (s-pair (s-∘ s (sim-refl re terminal)) (sim-refl re id))
  dc-sim Unit    s = s
  dc-sim Void    s = s
  dc-sim (A * B) s = s
  dc-sim (A + B) s = s
  dc-sim (μ F)   s = s
  dc-sim (ν F π) s = s
  dc-sim Int     s = s
  dc-sim Float   s = s
  dc-sim (var ()) s

------------------------------------------------------------------------
-- 6. ★★ THE INVARIANT, and its step.
------------------------------------------------------------------------

-- a body kept for `f` at `T`: `f`'s entry is below, the body's references are at their types, and it
-- runs related to the reference it replaces
BodyInv : List CompiledSrc → List CompiledSrc → String × Σ Type (λ T → Expr {0} ∅ [] T) → Set
BodyInv accᵢ acc (f , T , b) =
  TypeIn acc f T × Refs (DeclIn σ) (TypeIn accᵢ) (TypeIn accᵢ) b
  × (∀ (am : AllocMode) → RelS (RelD ⌈ ⌊ T ⌋ ⌉) (evalᴰ fmt (Env accᵢ) (elaborate am b) tt) (evalᴰ fmt (Env acc) (refIR T (bare f)) tt))

record Inv (acc accᵢ : List CompiledSrc) (bs : Bodies) : Set where
  field
    re : RelEnv fmt (Env accᵢ) (Env acc)
    qt : QTable acc
    bo : All (BodyInv accᵢ acc) bs

inv₀ : Inv [] [] []
inv₀ = record { re = table-self fmt φ [] ; qt = λ () ; bo = [] }

add-inv : ∀ {accᵢ acc} (b : Bool) (f : String) (T : Type) (me : Maybe (Expr {0} ∅ [] T)) (bs : Bodies)
        → MAll.All (λ b′ → BodyInv accᵢ acc (f , T , b′)) me → All (BodyInv accᵢ acc) bs
        → All (BodyInv accᵢ acc) (addBody b f (T , me) bs)
add-inv true  f T (just e) bs (MAll.just h) hs = h ∷ hs
add-inv true  f T nothing  bs _             hs = hs
add-inv false f T me       bs _             hs = hs

-- ★ ONE DEFINITION: its entry and its inlined entry join the tables
step : ∀ (bs : Bodies) {acc accᵢ} → Same acc accᵢ → ∀ (c : CompiledSrc)
     → Src.opt (csSrc c) ≡ false → Refs (DeclIn σ) (TypeIn acc) (TypeIn acc) (Src.expr (csSrc c)) → BareName c
     → All (λ c′ → csName c ≢ csName c′) acc
     → Inv acc accᵢ bs
     → Inv (c ∷ acc) (inlCs bs c ∷ accᵢ) (addBody (d c) (nameOf c) (csType c , closedOf (csSrc (inlCs bs c))) bs)
step bs s (mkCompiledSrc n T (src {Γ = Γ ▸ A} () am o e)) o≡ r bn fr inv
step bs {acc} {accᵢ} s (mkCompiledSrc n T (src {Γ = ∅} {Ψ = []} refl am o e)) refl r (y , refl) fr inv = record
  { re = re′
  ; qt = qt′
  ; bo = add-inv (d c) y T (just (inl bs (rootOf c) e)) bs (MAll.just new) (All.map (λ {b} i → old b i) (Inv.bo inv))
  }
  where
    c  = mkCompiledSrc (bare y) T (src refl am false e)
    cᵢ = mkCompiledSrc (bare y) T (src refl am false (inl bs (rootOf c) e))

    module SimA = Once.LinCore.Inline.Sim fmt (Env accᵢ) (Env acc) (proj₂ (Inv.re inv))
    module S = Once.LinCore.Inline.Step fmt (Env accᵢ) (Env acc) (Inv.re inv)
    module K = RefsKept (DeclIn σ) (λ {m} → TypeIn accᵢ {m}) (λ {m} → TypeIn accᵢ {m})

    -- the bodies kept so far, as the step takes them
    hb : S.BodiesOK bs
    hb = All.map (λ i am → SimA.s-sem (λ _ → proj₂ (proj₂ i) am)) (Inv.bo inv)

    -- ★ effect soundness at the definition's body (the fundamental lemma, its premises from the table)
    refsQ : Refs (F.QSig fmt (Env acc)) (F.QRef fmt (Env acc)) (F.QRef fmt (Env acc)) e
    refsQ = Refs-map {Ps = DeclIn σ} {Ps′ = F.QSig fmt (Env acc)} {Pc = TypeIn acc} {Pp = TypeIn acc}
                     {Pc′ = F.QRef fmt (Env acc)} {Pp′ = F.QRef fmt (Env acc)}
                     (λ {A′} {c′} dn → W.q-sig fmt (Env acc) (W.pureHalf-ok fmt (Env acc) ι) c′ A′ (proj₁ dn))
                     (λ t → Inv.qt inv t) (λ t → Inv.qt inv t) e r

    qM : QNow T (evalᴰ fmt (Env acc) (elaborate am e) tt)
    qM = F.fundamental fmt (Env acc) am e refsQ tt tt

    -- the two entries' tables stay related
    re′ : RelEnv fmt (Env (cᵢ ∷ accᵢ)) (Env (c ∷ acc))
    re′ = re-cons (bare y) ⌊ ET.dcDom T ⌋ ⌊ ET.dcCod T ⌋ _ _ (ET.tblOf accᵢ) (ET.tblOf acc) (Inv.re inv)
                  (SimA.eval-sim (dc-sim (Inv.re inv) T (SimA.s-∘ (S.sim-inl am am bs hb e) (SimA.sim-refl (Inv.re inv) id))))

    -- …and so does the silence of the references
    qt′ : QTable (c ∷ acc)
    qt′ (here (refl , refl)) = qref-hit T y (ET.tblOf acc) (elaborate am e ∘ id) (quiet-≡ refl qM)
    qt′ {x} {A′} (there t)   = qref-skip A′ x (ET.irE c) (ET.tblOf acc) (apart-ref acc fr t) (Inv.qt inv t)

    frᵢ : All (λ c′ → bare y ≢ csName c′) accᵢ
    frᵢ = fresh-same s fr

    weaken-refs : ∀ {m n} {Γ′ : Ctx m n} {Ψ′} {A′ : Ty m} (e′ : Expr Γ′ Ψ′ A′)
                → Refs (DeclIn σ) (TypeIn accᵢ) (TypeIn accᵢ) e′ → Refs (DeclIn σ) (TypeIn (cᵢ ∷ accᵢ)) (TypeIn (cᵢ ∷ accᵢ)) e′
    weaken-refs e′ q =
      Refs-map {Ps = DeclIn σ} {Ps′ = DeclIn σ} {Pc = TypeIn accᵢ} {Pp = TypeIn accᵢ} {Pc′ = TypeIn (cᵢ ∷ accᵢ)} {Pp′ = TypeIn (cᵢ ∷ accᵢ)}
               (λ x → x) (λ {A′} {x} t → type-there {cᵢ} {accᵢ} {x = x} {A = A′} t) (λ {A′} {x} t → type-there {cᵢ} {accᵢ} {x = x} {A = A′} t) e′ q

    -- a body kept before, against the grown tables
    old : ∀ b → BodyInv accᵢ acc b → BodyInv (cᵢ ∷ accᵢ) (c ∷ acc) b
    old (f , T′ , b′) (tf , rb , h) =
      there tf , weaken-refs b′ rb ,
      λ am′ → RelS-trans (RelD-trans ⌈ ⌊ T′ ⌋ ⌉)
                (weakˡ (ET.irE cᵢ) (ET.tblOf accᵢ) (apart accᵢ frᵢ) (elaborate am′ b′) (refs-linked accᵢ am′ b′ rb) {tt} {tt} tt)
                (RelS-trans (RelD-trans ⌈ ⌊ T′ ⌋ ⌉) (h am′)
                   (weakʳ (ET.irE c) (ET.tblOf acc) (apart acc fr) (refIR T′ (bare f)) (type-linked acc tf) {tt} {tt} tt))

    -- ★ the body kept now: the reference `y` at `T` becomes the inlined body (S1)
    rᵢ : Refs (DeclIn σ) (TypeIn accᵢ) (TypeIn accᵢ) (inl bs (rootOf c) e)
    rᵢ = K.refs-inl bs (All.map (λ i → proj₁ (proj₂ i)) (Inv.bo inv)) e
           (Refs-map {Ps = DeclIn σ} {Ps′ = DeclIn σ} {Pc = TypeIn acc} {Pp = TypeIn acc} {Pc′ = TypeIn accᵢ} {Pp′ = TypeIn accᵢ}
                     (λ x → x) (λ t → type-same s t) (λ t → type-same s t) e r)

    new : BodyInv (cᵢ ∷ accᵢ) (c ∷ acc) (y , T , inl bs (rootOf c) e)
    new =
      here (refl , refl) , weaken-refs (inl bs (rootOf c) e) rᵢ ,
      λ am′ → RelS-trans (RelD-trans ⌈ ⌊ T ⌋ ⌉)
                (weakˡ (ET.irE cᵢ) (ET.tblOf accᵢ) (apart accᵢ frᵢ) (elaborate am′ (inl bs (rootOf c) e)) (refs-linked accᵢ am′ (inl bs (rootOf c) e) rᵢ) {tt} {tt} tt)
                (RelS-trans (RelD-trans ⌈ ⌊ T ⌋ ⌉)
                   (SimA.eval-sim (S.sim-inl am′ am bs hb e) {tt} {tt} tt)
                   (retargetˡ refl (abi-quiet T y (ET.tblOf acc) (elaborate am e ∘ id) (Quiet.is qM))))

------------------------------------------------------------------------
-- 7. ★★ THE TABLES, over the definitions in source order.
------------------------------------------------------------------------

private
  bodies-suffix : ∀ (cs : List CompiledSrc) acc → Walk.Bodies σ (ET.srcOrder cs acc) → Walk.Bodies σ acc
  bodies-suffix []       acc b = b
  bodies-suffix (c ∷ cs) acc b = proj₁ (bodies-suffix cs (c ∷ acc) b)

  names-tail : ∀ {c cs} → NamesOK (c ∷ cs) → NamesOK cs
  names-tail (_ ∷ nd) = nd

  names-head : ∀ {c cs} → NamesOK (c ∷ cs) → All (λ c′ → csName c ≢ csName c′) cs
  names-head (a ∷ _) = a

  names-suffix : ∀ (cs : List CompiledSrc) acc → NamesOK (ET.srcOrder cs acc) → NamesOK acc
  names-suffix []       acc nd = nd
  names-suffix (c ∷ cs) acc nd = names-tail (names-suffix cs (c ∷ acc) nd)

go : ∀ (bs : Bodies) (cs : List CompiledSrc) {acc accᵢ} → Same acc accᵢ
   → Walk.Bodies σ (ET.srcOrder cs acc) → NamesOK (ET.srcOrder cs acc) → Inv acc accᵢ bs
   → RelEnv fmt (Env (ET.srcOrder (pass d bs cs) accᵢ)) (Env (ET.srcOrder cs acc))
go bs []       s b nd inv = Inv.re inv
go bs (c ∷ cs) {acc} {accᵢ} s b nd inv =
  go (addBody (d c) (nameOf c) (csType c , closedOf (csSrc (inlCs bs c))) bs) cs ((refl , refl) ∷ s) b nd
     (step bs s c (proj₁ (proj₂ bc)) (proj₁ (proj₂ (proj₂ bc))) (proj₂ (proj₂ (proj₂ bc))) (names-head (names-suffix cs (c ∷ acc) nd)) inv)
  where bc = bodies-suffix cs (c ∷ acc) b

-- ★★ the inlined sources' table is related to the sources' table, call for call
table-rel : ∀ (srcs : List CompiledSrc) → Walk.Bodies σ (ET.srcOrder srcs []) → NamesOK (ET.srcOrder srcs [])
          → RelEnv fmt (Env (ET.srcOrder (pass d [] srcs) [])) (Env (ET.srcOrder srcs []))
table-rel srcs b nd = go [] srcs [] b nd inv₀
