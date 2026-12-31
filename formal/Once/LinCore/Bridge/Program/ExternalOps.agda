-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Program.ExternalOps (was `ExtOps`, T4b) — plan 0.159 (D752, D753 amended): ★ THE BRIDGE'S
-- PROGRAM'S EXTERNAL OPS ARE NAMED BY ITS REFERENCES, word names, so their
-- symbols are no arith block's (`Bridge.Program.ExternalNames.ExtOK`).
--
-- `Bridge.Program.OpsDeclared`' traversal at the predicate `De s = ExtOK Σι (info s)` (its
-- generic part, `OK`/`DefsOK`/`univ-ok`, is `Bridge.Program.OpsDeclared`' own; its bridge
-- part is stated at `Bridge.Program.OpsDeclared.Ops.Dc`, whose `Declared` says nothing of an
-- emit's or a halt's name, so it is restated here at `De`, case for case).
-- The leaves: an FFI reference's op is named by the reference, a word name
-- (`ElaborateLinked.DeclIn`, the checker's D329 guard; `Bridge.Program.ExternalNames.word-nb`);
-- a numeric op and `toFloat`
-- are primitives (internal); a reference resolves (`Build.FoundRef`: no unlinked op); `as-block` keeps an external op
-- (`Bridge.Program.ExternalNames.ext-as-block`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.Bridge.Program.ExternalOps (fmt : TargetNum) (bw : Base → ℕ) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_×_; _,_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)

open import Once.LinCore.Core.Syntax fmt
open import Once.IR.Semantics.Trace using (T)
open Sig using (info)
open import Once.LinCore.Image.Universe fmt bw using (univ; tabOps; module Univ)
open Univ using (ops)
open import Once.LinCore.Bridge.Program.OpsDeclared fmt bw using (OK; DefsOK; ε; _▸₁_; univ-ok; table-ok)
open import Once.LinCore.Bridge.Program.ExternalNames using (ExtOK; ext-declared; ext-as-block)

------------------------------------------------------------------------
-- 2. ★ THE BRIDGE'S OPS (`Bridge.Program.OpsDeclared` §2, at `De`)
------------------------------------------------------------------------

import Relation.Binary.PropositionalEquality
open import Once.LinCore.Core.LentFold.Layer fmt using (shapeL)
open import Once.Contract using (ISig)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.SigOp.AsBlock using (as-block)
open import Once.LinCore.Bridge.IR.Translate fmt using (⟪⌊⌋⟫-flat)
open import Once.IRTy using (IRTy)
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; []; _∷_)
import Once.Spec.Grade as G
import Data.Fin
open import Once.LinCore.Bridge.Expr.Translate fmt
  using (weakR; splitR; vatR; navR; bindR; eraseR; eraseL⁺; navC; lvNav; pthS; pvar; pcOf; pathRd; pathPU; pu; agree; mpath?;
         apω; dist; cast; appS; bind0; atEmpty; Lfst; Lsnd; Lmorph;
         Pth; p-var; p-fst; p-snd; p-mfst; p-msnd; Rd; rd-path; rd-int; rd-float; rd-num; rd-pair; rd-coe; rd-app; rd-fold; rd-call; rd-foldA; rd-foldN; rd-closed; FDA; fda; CN; cn-unit; cn-closed; cn-coe; cn-app; foldAt; faRt; Lcn; fdc; fdc-coe; fc; fa-path; fa-coe; FDC; foldOf; PairRd; pr-fst; pr-snd; pairRd?; coeRd; rdo?; rdx?; pth?; Rp; Rt; lentS; scrutL; pairL; scrutA; appL; appR; cp?; CP; cp;
         IsPj; pj-id; pj-fst; pj-snd; PjL; pjl; Arm; arm-map; arm-comp; arm?; splitP; ArmD; armOf)
open import Once.LinCore.Bridge.Expr.PathUse
  using (LU; whole; onlyL; onlyR; bothLR; _⊑ₗ_; ⊑w; ⊑L; ⊑LB; ⊑R; ⊑RB; ⊑B; PUse; []; _∷_; _+ᵖ_; ⊑none; ⊑just; _⊑ᵖ_;
         ⊑ᵖ-+ˡ; ⊑ᵖ-+ʳ; ⊑ᵖ-trans; ⊑ᵖ-hdw; hdP; tlP; PC; here; inL; inR; plug; pathAt; agree-hd0)
open import Once.Spec.Type using (Ty)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Once.LinCore.Bridge.Expr.Routing fmt using (Rw; rid; _∘r_; _⊗r_; rρ; rρ⁻; rul; rul⁻; rassoc; rassoc⁻; rswap; rdup; rdrop; ⟦_⟧ʳ)
open import Data.Bool.Base using (false)
open import Once.LinCore.Bridge.IR.PassSyntax fmt using (copyIn)

open import Data.Empty using (⊥-elim)
open import Data.String.Base using (String)
open import Relation.Binary.PropositionalEquality using (_≢_)
open import Once.SigOp.Declared using (constant; function)
import Once.LinCore.Bridge.Program.Build
open Once.LinCore.Bridge.Program.Build fmt using (FoundRef)

module Ops (Σι : ISig) where
  -- an external op's symbol is no block's (D752), and the op is declared (plan 0.111 S4)
  De : Sig → Set
  De s = ExtOK Σι (info s)
  ok-cast : ∀ {L E A A′ B B′} (p : A ≡ A′) (q : B ≡ B′) {t : Tm L E A B} → OK De t → OK De (cast p q t)
  ok-cast refl refl o = o

  -- ★ D518, D521: the bridge's plumbing is routing words, and a word runs no op
  ok-rt : ∀ {d L E A B} (r : Rw d A B) → OK De (⟦_⟧ʳ {L = L} {E = E} r)
  ok-rt rid      = tt
  ok-rt (f ∘r g) = ok-rt f , ok-rt g
  ok-rt (f ⊗r g) = ok-rt f , ok-rt g
  ok-rt rρ       = tt
  ok-rt rρ⁻      = tt
  ok-rt rul      = tt
  ok-rt rul⁻     = tt
  ok-rt rassoc   = tt
  ok-rt rassoc⁻  = tt
  ok-rt rswap    = tt
  ok-rt rdrop    = tt
  ok-rt (rdup _) = tt

  open import Once.LinCore.Bridge.Expr.Translate fmt
    using (ty; Rs; Lq; opL; numL; sigL; mapT; callM; refL; coeL; coeR; clo; wrap; wrap₀; layerEq; lamOr; rdl?; CL; cl-def; cl-poly; cl-coe; cl-coeC; cl?; appC; fnCast; CD; cd-β; cd?; appD; BL; bl-lam; bl?; appβ; lamB; orBody; atEmpty⊗)
  open import Once.TypeCheck.Table using (mapIR)
  open import Once.Surface.Map
    using (Map; mp-id; mp-fst; mp-snd; mp-terminal; mp-inl; mp-inr; mp-initial; mp-apply; mp-In; mp-Out; mp-toFloat)
  open import Once.Spec.Sub using (_<:_; sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
  open import Once.Spec.Type using (Ty; Type; _⇒[_]_)
  import Once.Spec.Type as ST
  import Once.Spec.Theory as Th
  open import Once.Spec.Theory using (Has; Sym)
  open import Once.Type.Concrete using (IsConcrete; con-base; con-fun)
  open import Once.Arith.SigOp.Builders using (numInfo; value-info; arrow-info)
  open import Once.Spec.Name using (CanonicalName)
  open import Data.Maybe.Base using (Maybe; just; nothing)
  open import Data.Product.Base using (Σ; proj₁; proj₂)
  open import Relation.Binary.PropositionalEquality using (sym; cong)
  open import Relation.Nullary using (Dec; yes; no)
  open import Once.Surface.CoerceIR using (VoidFree; erase-eq)
  open import Once.Arith.SigOp.Builders using (i2f-info)
  open import Once.Adequacy.ElaborateLinked using (DeclIn)
  open import Once.Denotation.Program using (Linked)
  open import Once.IRTy using (⌊_⌋)
  import Once.IRTy as I
  open import Once.LinCore.Bridge.IR.Translate fmt using (⟪_⟫; grade)
  import Once.Surface.Syntax as S
  open import Once.Denotation.SurfaceRefs using (Refs)
  open import Once.Surface.CoerceIR using (voidFree?)
  open import Once.Spec.Name using (bare)
  open import Once.IRTy using (⌊wk₀⌋)

  ok-opL : ∀ {L E A B} (si : SigOpInfo A B) → ExtOK Σι si → OK De (opL {L} {E} si)
  ok-opL {L} {E} si d = ok-cast {L} {E} (Relation.Binary.PropositionalEquality.sym (⟪⌊⌋⟫-flat (SigOpInfo.baseA si)))
                                   (Relation.Binary.PropositionalEquality.sym (⟪⌊⌋⟫-flat (SigOpInfo.conB si)))
                                   {t = lop (sig (as-block si))} (ext-as-block si d)

  ok-apω : ∀ {L E g A B} → OK De (apω {L} {E} {g} {A} {B})
  ok-apω = _

  ok-dist : ∀ {L E X A B} → OK De (dist {L} {E} {X} {A} {B})
  ok-dist = _

  -- ★ D522: a direct call moved along a coercion's equation needs what the call needs
  ok-fnCast : ∀ {L g g′ X X′ Y Y′} (e : Fn many g X Y ≡ Fn many g′ X′ Y′) {t : LTm L X Y} → OK De t → OK De (fnCast e t)
  ok-fnCast refl o = o

  ok-callM : ∀ {L g A B} (r : Maybe (Σ ℕ λ l → L ∋[ l ] sg once g One A B)) → r ≢ nothing → OK De (callM r)
  ok-callM (just (l , p)) _ = _
  ok-callM nothing        n = ⊥-elim (n refl)
  -- a closure runs its body's ops (`OK (llamωᶜ b₀ γ) = OK b₀`, D480; stated
  -- over a plain `P`, so `b₀` is never inferred through `OK`, which is not injective)
  ok-clo : ∀ {P : Set} → P → P
  ok-clo ob = ob

  -- a structure map runs none but `toFloat`'s
  ok-mapT : ∀ {L m} {A B : Ty m} (mp : Map A B) → Linked [] [] (mapIR mp) → OK De (mapT {L} mp)
  ok-mapT mp-id                         l = tt
  ok-mapT mp-fst                        l = _
  ok-mapT mp-snd                        l = _
  ok-mapT mp-terminal                   l = tt
  ok-mapT mp-inl                        l = tt
  ok-mapT mp-inr                        l = tt
  ok-mapT mp-initial                    l = tt
  ok-mapT (mp-apply A B (G.fin G.pureᶠ)) l = _
  ok-mapT (mp-apply A B (G.fin G.actᶠ))  l = ok-clo (_ , tt)
  ok-mapT (mp-apply A B G.eff)          l = ok-clo (_ , tt)
  ok-mapT {L} (mp-In F w)               l = ok-cast {L} (sym (layerEq F w (ST.μ F))) refl {t = lIn} tt
  ok-mapT {L} (mp-Out F G.pureᶠ w)      l = ok-cast {L} refl (sym (layerEq F w (ST.ν F G.pureᶠ))) {t = lout} tt
  ok-mapT {L} (mp-Out F G.actᶠ w)       l = ok-clo (ok-cast {L} refl (sym (layerEq F w (ST.ν F G.actᶠ))) {t = lout} tt , tt)
  ok-mapT {L} mp-toFloat                l = ok-opL {L} {One} i2f-info (λ ())

  -- a conversion runs none
  ok-coeL : ∀ {L m} {A B : Ty m} (p : A <: B) → OK De (coeL {L} p)
  ok-coeL sub-void   = tt
  ok-coeL sub-unit   = tt
  ok-coeL sub-int    = tt
  ok-coeL sub-float  = tt
  ok-coeL (sub-arr {q = G.Zero} a b r) = ok-clo (ok-coeL b , tt)
  ok-coeL (sub-arr {q = G.One}  a b r) = ok-clo (ok-coeL b , (tt , ok-coeL a))
  ok-coeL (sub-arr {q = G.Many} a b r) = ok-clo (ok-coeL b , (tt , ok-coeL a))
  ok-coeL (sub-* a b) = ok-coeL a , ok-coeL b
  ok-coeL (sub-+ a b) = (tt , ok-coeL a) , (tt , ok-coeL b)
  ok-coeL sub-μ      = tt
  ok-coeL (sub-ν _)  = tt
  ok-coeL sub-var    = tt

  ok-coeR : ∀ {L m Z} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p)) {t : LTm L Z (ty A)} → OK De t → OK De (coeR p d t)
  ok-coeR p (yes vf) o = ok-cast refl (cong ⟪_⟫ (erase-eq p vf)) o
  ok-coeR p (no _)   o = ok-coeL p , o

  -- a reference runs none: it resolves (`FoundRef`)
  ok-refL : ∀ {L} (rs : Rs L) {m} (T : Ty m) (x : String) → FoundRef rs x T → OK De (refL rs T (bare x))
  ok-refL rs (A ⇒[ G.mk-kind G.Zero π ] B) x n = ok-clo (ok-callM (rs (bare x) I.Unit ⌊ B ⌋ (grade π)) n , _)
  ok-refL rs (A ⇒[ G.mk-kind G.One π ] B) x n  = ok-clo (ok-callM (rs (bare x) ⌊ A ⌋ ⌊ B ⌋ (grade π)) n , _)
  ok-refL rs (A ⇒[ G.mk-kind G.Many π ] B) x n = ok-clo (ok-callM (rs (bare x) ⌊ A ⌋ ⌊ B ⌋ (grade π)) n , _)
  ok-refL rs T@ST.Unit      x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt
  ok-refL rs T@ST.Void      x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt
  ok-refL rs T@(_ ST.* _)   x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt
  ok-refL rs T@(_ ST.+ _)   x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt
  ok-refL rs T@(ST.μ _)     x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt
  ok-refL rs T@(ST.ν _ _)   x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt
  ok-refL rs T@ST.Int       x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt
  ok-refL rs T@ST.Float     x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt
  ok-refL rs T@(ST.var _)   x n = ok-callM (rs (bare x) I.Unit ⌊ T ⌋ act) n , tt

  -- ★ a declared FFI reference: its op is the one `elaborate` links
  -- (`ElaborateLinked.sigOpIR-linked`)
  ok-sigL : ∀ {L} (A : ST.Type) (name : CanonicalName) (c : IsConcrete A) → DeclIn Σι name A → OK De (sigL {L} A name c)
  ok-sigL (Dom ⇒[ G.mk-kind G.Zero (G.fin G.pureᶠ) ] Cod) name c@(con-fun bDom cCod) d =
    ok-clo (ok-opL (value-info name ST.b-Unit cCod) (ext-declared d (function refl refl refl)) , _)
  ok-sigL (Dom ⇒[ G.mk-kind G.Zero G.eff ] Cod) name c@(con-fun bDom cCod) d =
    ok-clo (ok-opL (arrow-info (G.mk-kind G.Zero G.eff) name ST.b-Unit cCod) (ext-declared d (function refl refl refl)) , _)
  ok-sigL (Dom ⇒[ G.mk-kind G.Zero (G.fin G.actᶠ) ] Cod) name c@(con-fun bDom cCod) d =
    ok-clo (ok-opL (arrow-info (G.mk-kind G.Zero G.act) name ST.b-Unit cCod) (ext-declared d (function refl refl refl)) , _)
  ok-sigL (Dom ⇒[ G.mk-kind G.One π ] Cod) name c@(con-fun bDom cCod) d =
    ok-clo (ok-opL (arrow-info (G.mk-kind G.One π) name bDom cCod) (ext-declared d (function refl refl refl)) , _)
  ok-sigL (Dom ⇒[ G.mk-kind G.Many π ] Cod) name c@(con-fun bDom cCod) d =
    ok-clo (ok-opL (arrow-info (G.mk-kind G.Many π) name bDom cCod) (ext-declared d (function refl refl refl)) , _)
  ok-sigL _ name (con-base (ST.b-var {i = ()} _)) d
  ok-sigL {L} _ name c@(con-base ib@ST.b-Unit) d = ok-opL {L} {One} (value-info name ST.b-Unit ib) (ext-declared d (constant refl ib refl refl)) , tt
  ok-sigL {L} _ name c@(con-base ib@ST.b-Void) d = ok-opL {L} {One} (value-info name ST.b-Unit ib) (ext-declared d (constant refl ib refl refl)) , tt
  ok-sigL {L} _ name c@(con-base ib@ST.b-Int) d = ok-opL {L} {One} (value-info name ST.b-Unit ib) (ext-declared d (constant refl ib refl refl)) , tt
  ok-sigL {L} _ name c@(con-base ib@ST.b-Float) d = ok-opL {L} {One} (value-info name ST.b-Unit ib) (ext-declared d (constant refl ib refl refl)) , tt
  ok-sigL {L} _ name c@(con-base ib@(ST.b-* a b)) d = ok-opL {L} {One} (value-info name ST.b-Unit ib) (ext-declared d (constant refl ib refl refl)) , tt
  ok-sigL {L} _ name c@(con-base ib@(ST.b-+ a b)) d = ok-opL {L} {One} (value-info name ST.b-Unit ib) (ext-declared d (constant refl ib refl refl)) , tt

  -- a numeric symbol is a primitive, which owes nothing (`Builders`: every
  -- numeric SigOp is internal)
  ok-numL′ : ∀ {L E m A U k} (h : Has A U) (o : Sym U k) → OK De (numL {L} {E} {m} h o)
  ok-numL′ {L} {E} {A = Th.int}   {k = Th.unary}   h o = ok-opL {L} {E} (numInfo h o) (λ ())
  ok-numL′ {L} {E} {A = Th.int}   {k = Th.binary}  h o = ok-opL {L} {E} (numInfo h o) (λ ())
  ok-numL′ {L} {E} {A = Th.int}   {k = Th.compare} h o = ok-opL {L} {E} (numInfo h o) (λ ())
  ok-numL′ {L} {E} {A = Th.float} {k = Th.unary}   h o = ok-opL {L} {E} (numInfo h o) (λ ())
  ok-numL′ {L} {E} {A = Th.float} {k = Th.binary}  h o = ok-opL {L} {E} (numInfo h o) (λ ())
  ok-numL′ {L} {E} {A = Th.float} {k = Th.compare} h o = ok-opL {L} {E} (numInfo h o) (λ ())

  -- ★ the bridge of an expression whose FFI references are declared runs
  -- only declared ops (calls owe nothing here: their bodies are the table's)
  module _ {L : Cx} (rs : Rs L) where
    DRefs : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → S.Expr Γ Ψ A → Set
    DRefs = Refs (DeclIn Σι) (FoundRef rs) (FoundRef rs)

    -- ★ D477/D518: a read in place runs only `numL`'s ops
    ok-navC : ∀ {m} {A B : Ty m} {X C} (pc : PC A B) {u : LU A} (s : plug pc ⊑ₗ u) {t : Tm L (ty B) X C}
            → OK De t → OK De (navC {L} pc s t)
    ok-navC here     ⊑w      o = o
    ok-navC (inL pc) ⊑w      o = ok-navC pc ⊑w o
    ok-navC (inL pc) (⊑L s)  o = ok-navC pc s o
    ok-navC (inL pc) (⊑LB s) o = ok-navC pc s o
    ok-navC (inR pc) ⊑w      o = ok-navC pc ⊑w o
    ok-navC (inR pc) (⊑R s)  o = ok-navC pc s o
    ok-navC (inR pc) (⊑RB s) o = ok-navC pc s o

    ok-lvNav : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {B : Ty m} {X C} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
               (s : pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ) {t : Tm L (ty B) X C}
             → OK De t → OK De (lvNav {L} {Γ = Γ} i pc s t)
    ok-lvNav {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            o = ok-navC pc r o
    ok-lvNav {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) o = ok-lvNav {Γ = Γ} i pc s o
    ok-lvNav {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  o = ok-lvNav {Γ = Γ} i pc s o

    ok-Rp : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {X C} {e : S.Expr Γ Ψ A} (d : Pth e)
            (s : pathPU d ⊑ᵖ Φ) {t : Tm L (ty A) X C}
          → OK De t → OK De (Rp {L} {Γ = Γ} d s t)
    ok-Rp {Γ = Γ} d s o = ok-lvNav {Γ = Γ} (pvar d) (pcOf d) s o

    ok-Lq : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : S.Expr Γ Ψ A) → DRefs e → OK De (Lq rs e)

    ok-atEmpty : ∀ {m B} (P : PUse {m} SC.∅) {t : LTm L _ B} → OK De t → OK De (atEmpty rs P t)
    ok-atEmpty [] o = o

    -- ★ D522 (c): the lent fold runs the algebra's closure, built as `Lq` builds it
    ok-foldOf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : S.Expr Γ Ψ (A ST.⇒[ G.mk-kind G.Many G.pure ] B)}
                (c : FDC f) → DRefs f → OK De (foldOf rs c)
    ok-foldOf (fdc (fc {F = F} {A = A} wf alg n)) ra =
      tt , ((tt , tt) , (ok-cast {L} (sym (shapeL n (ty A))) refl (ok-cast {L} (layerEq F wf A) refl tt) , (tt , ok-atEmpty (pu alg) (ok-Lq alg ra))))
    ok-foldOf (fdc-coe _ _ _ (fc {F = F} {A = A} wf alg n)) ra =
      tt , ((tt , tt) , (ok-cast {L} (sym (shapeL n (ty A))) refl (ok-cast {L} (layerEq F wf A) refl tt) , (tt , ok-atEmpty (pu alg) (ok-Lq alg ra))))

    -- (plan 0.159 C10) such a fold into a function, called with its accumulator
    ok-foldAt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B C : Ty m} {f : S.Expr Γ Ψ (A ST.⇒[ G.mk-kind G.Many G.pure ] (B ST.⇒[ G.mk-kind G.Many G.pure ] C))}
                (c : FDC f) → DRefs f → OK De (foldAt rs c)
    ok-foldAt c ra = tt , ((ok-foldOf c ra , tt) , tt)

    ok-faRt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {B C : Ty m} {f : S.Expr Γ Ψ (B ST.⇒[ G.mk-kind G.Many G.pure ] C)} (d : FDA f) (q : pu f ⊑ᵖ Φ)
            → DRefs f → OK De (faRt rs {Γ = Γ} d q)
    ok-faRt {Γ = Γ} (fda {f = g} {x = x} c (fa-path px)) q (ra , rx) =
      ok-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q)) (ok-foldAt c ra)
    ok-faRt {Γ = Γ} (fda {f = g} {x = x} c (fa-coe k vf h px)) q (ra , rx) =
      ok-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu g) (pu x)) q)) (ok-foldAt c ra)

    -- a term that uses nothing of the context
    ok-Lcn : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : S.Expr Γ Ψ A} (d : CN e) → DRefs e → OK De (Lcn rs d)
    ok-Lcn cn-unit       r         = tt
    ok-Lcn (cn-closed e) r         = ok-atEmpty (pu e) (ok-Lq e r)
    ok-Lcn (cn-coe p d)  r         = ok-coeL p , ok-Lcn d r
    ok-Lcn (cn-app c d)  (rf , rx) = tt , ((ok-Lcn c rf , ok-Lcn d rx) , tt)

    ok-Rt : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {A : Ty m} {e : S.Expr Γ Ψ A} (d : Rd e) (q : pu e ⊑ᵖ Φ)
          → DRefs e → OK De (Rt rs {Γ = Γ} d q)
    ok-Rt {Γ = Γ} (rd-path d) q r = ok-Rp {Γ = Γ} d (pthS {L = L} d q) tt
    ok-Rt (rd-int z) q r = tt
    ok-Rt (rd-float d) q r = tt
    ok-Rt (rd-num h o d) q r = ok-numL′ h o , ok-Rt d q r
    ok-Rt (rd-coe c d) q r = ok-coeRd c (voidFree? c) (ok-Rt d q r)
      where
        ok-coeRd : ∀ {m X} {A B : Ty m} (c : A <: B) (dc : Dec (VoidFree c)) {t : Tm L X One _}
                 → OK De t → OK De (coeRd {L} c dc t)
        ok-coeRd c (yes vf) o = ok-cast refl (cong ⟪_⟫ (erase-eq c vf)) o
        ok-coeRd c (no _)   o = ok-coeL c , o
    ok-Rt (rd-pair {a = a} {b = b} da db) q (ra , rb) =
      (ok-Rt da (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu a) (pu b)) q) ra , ok-Rt db (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu a) (pu b)) q) rb) , tt
    ok-Rt {Γ = Γ} (rd-app {f = f} {x = x} p d) q (rf , rx) =
      ok-Rp {Γ = Γ} p (pthS {L = L} p (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu x)) q)) tt , ok-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) rx
    -- (plan 0.159 M-Bridge (a)) a named definition applied to a read: its label's call, no op
    ok-Rt (rd-call {A = A} {B} {f = f} {x = x} (cl-def name) d) q (rf , rx) =
      ok-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) rf , ok-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) rx
    ok-Rt (rd-call {A = A} {B} {f = f} {x = x} (cl-poly name _) d) q (rf , rx) =
      ok-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) rf , ok-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) rx
    ok-Rt (rd-call {f = f} {x = x} (cl-coe name {A′} {B′} {π′} p vf _) d) q (rf , rx) =
      ok-fnCast (cong ⟪_⟫ (erase-eq p vf)) (ok-callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)) rf) , ok-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) rx
    ok-Rt (rd-call {f = f} {x = x} (cl-coeC name {A′} {B′} {π′} p vf _) d) q (rf , rx) =
      ok-fnCast (cong ⟪_⟫ (erase-eq p vf)) (ok-callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)) rf) , ok-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) rx
    -- ★ D522 (c): the lent fold runs the algebra's closure, built as `Lq` builds it
    ok-Rt {Γ = Γ} (rd-fold {f = f} {x = x} c (fa-path px)) q (ra , rx) =
      ok-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) (ok-foldOf c ra)
    ok-Rt {Γ = Γ} (rd-fold {f = f} {x = x} c (fa-coe k vf h px)) q (ra , rx) =
      ok-Rp {Γ = Γ} px (pthS {L = L} px (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) (ok-foldOf c ra)
    ok-Rt {Γ = Γ} (rd-foldA {f = f} {y = y} c d) q (rf , ry) =
      ok-faRt {Γ = Γ} c (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu y)) q) rf , ok-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu y)) q) ry
    ok-Rt {Γ = Γ} (rd-foldN {f = f} {y = y} c d) q (rf , ry) = ok-faRt {Γ = Γ} c (⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu y)) q) rf , ok-Lcn d ry
    ok-Rt (rd-closed {f = f} {y = y} c d) q (rf , ry) =
      (tt , ((ok-Lcn c rf , tt) , tt)) , ok-Rt d (⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu y)) q) ry

    ok-lentS : ∀ {m n} {Γ : Ctx m n} {Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} {s : S.Expr Γ Ψs S} (d : Rd s)
             → DRefs s → OK De (lentS rs {Γ = Γ} {Φ = Φ} {s = s} d)
    ok-lentS {Γ = Γ} {Φ = Φ} {s = s} d r = (ok-rt (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ʳ (pu s) Φ)) , tt) , (ok-Rt d (⊑ᵖ-+ˡ (pu s) Φ) r , tt)

    ok-pathRd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : S.Expr Γ Ψ A} (d : Pth e) → OK De (pathRd rs {Γ = Γ} d)
    ok-pathRd {Γ = Γ} d = ok-rt (navR {d = false} (pcOf d)) , ok-rt (vatR {d = false} {Γ = Γ} (pvar d) (plug (pcOf d)))

    ok-bind0 : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) (h : hdP P ≡ nothing) → OK De (bind0 rs {Γ = Γ} P h)
    ok-bind0 (nothing ∷ P) refl = tt


    -- ★ D522: β's body has what its lambda's closure has
    ok-atEmpty⊗ : ∀ {m A B} (P : PUse {m} SC.∅) {t : LTm L _ B} → OK De t → OK De (atEmpty⊗ rs {A = A} P t)
    ok-atEmpty⊗ [] o = o

    ok-orBody : ∀ {R : Set} {X A B} (π : G.Purity) {b : LTm L (X ⊗t A) B} {β : Blk b} (md : Maybe R)
                {rt : R → Tm L (X ⊗t A) One B} {kt : ∀ d → Blk (rt d)} → OK De (lamOr rs π b β md rt kt) → OK De (orBody rs b md rt)
    ok-orBody π nothing  o = o
    ok-orBody π (just d) o = _ , ((_ , _) , o)

    ok-scrutL : ∀ {m n} {Γ : Ctx m n} {Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} (s : S.Expr Γ Ψs S) (d : Maybe (Rd s))
              → DRefs s → OK De (scrutL rs {Γ = Γ} {Φ = Φ} s d)
    ok-scrutL {Γ = Γ} {Φ = Φ} s nothing  r = (tt , ok-Lq s r) , (tt , ok-rt (splitR Γ (pu s) Φ))
    ok-scrutL {Γ = Γ} {Φ = Φ} s (just d) r = ok-lentS {Γ = Γ} {Φ = Φ} {s = s} d r

    ok-scrutA : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Ψs : Usage n} {S : Ty m} (s : S.Expr Γ Ψs S) (d : Maybe (Rd s))
              → DRefs s → OK De (scrutA rs {Γ = Γ} {Φ = Φ} s d)
    ok-pairL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (a : S.Expr Γ Ψ₁ A) (b : S.Expr Γ Ψ₂ B) (d : Maybe (PairRd a b))
             → DRefs a → DRefs b → OK De (pairL rs {Γ = Γ} a b d)
    ok-pairL {Γ = Γ} a b nothing  ra rb = (ok-Lq a ra , ok-Lq b rb) , ok-rt (splitR Γ (pu a) (pu b))
    ok-pairL {Γ = Γ} a b (just (pr-fst d)) ra rb = (tt , ok-Lq b rb) , (tt , ok-lentS {Γ = Γ} {Φ = pu b} {s = a} d ra)
    ok-pairL {Γ = Γ} a b (just (pr-snd d p)) ra rb = (ok-Lq a ra , tt) , ok-scrutA {Γ = Γ} {Φ = pu a} b (just d) rb

    -- ★ D494: a fork's routing runs no op
    ok-splitP : ∀ {m E} {A Af Ag : Ty m} {pf : Map A Af} {pg : Map A Ag} (p : IsPj pf) (q : IsPj pg)
              → OK De (splitP {L} {E = E} p q)
    ok-splitP pj-id  pj-id  = _
    ok-splitP pj-id  pj-fst = _
    ok-splitP pj-id  pj-snd = _
    ok-splitP pj-fst pj-id  = _
    ok-splitP pj-fst pj-fst = _
    ok-splitP pj-fst pj-snd = _
    ok-splitP pj-snd pj-id  = _
    ok-splitP pj-snd pj-fst = _
    ok-splitP pj-snd pj-snd = _

    -- ★ D499: a lambda, its body read or owned
    ok-lamOr : ∀ {R : Set} {X A B} (π : G.Purity) {b : LTm L (X ⊗t A) B} {β : Blk b} (md : Maybe R)
               {rt : R → Tm L (X ⊗t A) One B} {kt : ∀ d → Blk (rt d)}
             → OK De b → (∀ d → OK De (rt d)) → OK De (lamOr rs π b β md rt kt)
    ok-lamOr π nothing  ob or = ok-clo ob
    ok-lamOr π (just d) ob or = ok-clo ((tt , (tt , tt)) , (or d , tt))


    -- ★ D494: an arm's keep and its run
    ok-armOf : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} (f : S.Expr Γ Ψ (A ST.⇒[ G.mk-kind G.Many π ] B))
               (d : Maybe (Arm f)) → DRefs f
             → OK De (ArmD.env (armOf rs f d)) × OK De (ArmD.ap (armOf rs f d))
    ok-armOf f nothing r = ok-Lq f r , tt
    ok-armOf _ (just (arm-map (pjl p))) r = tt , tt
    ok-armOf {Γ = Γ} (S.comp' h g) (just (arm-comp h (pjl p))) (rh , _) =
      (ok-Lq h rh , ok-rt (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ˡ (pu h) (pu g)))) , tt

    -- a projection read along its path, or the projection of the whole
    ok-Lfst : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : S.Expr Γ Ψ (A ST.* B)) (md : Maybe (Pth (S.fst' p)))
            → DRefs p → OK De (Lfst rs p md)
    ok-Lfst p (just d) r = ok-pathRd d
    ok-Lfst p nothing  r = _ , ok-Lq p r

    ok-Lsnd : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : S.Expr Γ Ψ (A ST.* B)) (md : Maybe (Pth (S.snd' p)))
            → DRefs p → OK De (Lsnd rs p md)
    ok-Lsnd p (just d) r = ok-pathRd d
    ok-Lsnd p nothing  r = _ , ok-Lq p r

    ok-Lmorph : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (mp : Map A B) (x : S.Expr Γ Ψ A)
                (md : Maybe (Pth (S.morph-app mp x))) → DRefs (S.morph-app mp x) → OK De (Lmorph rs mp x md)
    ok-Lmorph mp x (just d) r        = ok-pathRd d
    ok-Lmorph mp x nothing  (rm , rx) = ok-mapT mp rm , ok-Lq x rx

    -- D481 B1: an argument as a scrutinee, and an application at `Many` (a branch where `appL` makes one)
    ok-scrutA {Γ = Γ} {Φ} s nothing  r = (tt , ok-Lq s r) , ok-rt (splitR Γ Φ (pu s))
    ok-scrutA {Γ = Γ} {Φ} s (just d) r =
      (ok-rt (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ˡ Φ (pu s))) , tt) , (ok-Rt d (⊑ᵖ-+ʳ Φ (pu s)) r , tt)

    ok-appS : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : S.Expr Γ Ψ₁ (A ST.⇒[ G.mk-kind G.Many G.pure ] B)) (x : S.Expr Γ Ψ₂ A)
            → DRefs f → DRefs x → OK De (appS rs {Γ = Γ} f x)
    ok-appS {Γ = Γ} f x rf rx = _ , ((ok-Lq f rf , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x)))

    ok-appC : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : S.Expr Γ Ψ₁ (A ST.⇒[ G.mk-kind G.Many G.pure ] B)) (x : S.Expr Γ Ψ₂ A)
              (c : Maybe (CL f)) → DRefs f → DRefs x → OK De (appC rs {Γ = Γ} f x c)
    ok-appD : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : S.Expr Γ Ψ₁ (A ST.⇒[ G.mk-kind G.Many G.pure ] B)) (x : S.Expr Γ Ψ₂ A)
              (c : Maybe (CD f)) → DRefs f → DRefs x → OK De (appD rs {Γ = Γ} f x c)
    ok-appβ : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : S.Expr Γ Ψ₁ (A ST.⇒[ G.mk-kind G.Many G.pure ] B)) (x : S.Expr Γ Ψ₂ A)
              (c : Maybe (BL f)) → DRefs f → DRefs x → OK De (appβ rs {Γ = Γ} f x c)
    ok-lamB : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : S.Expr Γ Ψ (A ST.⇒[ G.mk-kind G.Many G.pure ] B)}
              (l : BL f) → DRefs f → OK De (lamB rs {Γ = Γ} l)
    ok-appL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : S.Expr Γ Ψ₁ (A ST.⇒[ G.mk-kind G.Many G.pure ] B)) (x : S.Expr Γ Ψ₂ A)
              (d : Maybe (CP f)) → DRefs f → DRefs x → OK De (appL rs {Γ = Γ} f x d)
    ok-appR : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (f : S.Expr Γ Ψ₁ (A ST.⇒[ G.mk-kind G.Many G.pure ] B)) (x : S.Expr Γ Ψ₂ A)
              (p : Maybe (Pth f)) (d : Maybe (Rd x)) (e : Maybe (Rd f)) → DRefs f → DRefs x → OK De (appR rs {Γ = Γ} f x p d e)
    ok-Lq {Γ = Γ} (S.var i) r = ok-rt (vatR {d = false} {Γ = Γ} i whole)
    ok-Lq {Γ = Γ} (S.lam {q' = G.Zero} G.Zero _ e) r = ok-clo (ok-Lq e r , (ok-bind0 {Γ = Γ} (pu e) (agree-hd0 (agree e)) , _))
    ok-Lq {Γ = Γ} (S.lam {q' = G.Zero} G.One  _ e) r = ok-clo (ok-Lq e r , (ok-bind0 {Γ = Γ} (pu e) (agree-hd0 (agree e)) , _))
    ok-Lq {Γ = Γ} (S.lam {q' = G.Zero} G.Many _ e) r = ok-clo (ok-Lq e r , (ok-bind0 {Γ = Γ} (pu e) (agree-hd0 (agree e)) , _))
    ok-Lq {Γ = Γ} (S.lam {q' = G.One}  {π = π} G.One  _ e) r =
      ok-lamOr π (rdl? (tlP (pu e)) e) (ok-Lq e r , ok-rt (bindR {d = false} {Γ = Γ} (pu e))) (λ d → ok-Rt d (⊑ᵖ-hdw (pu e)) r)
    ok-Lq {Γ = Γ} (S.lam {q' = G.One}  {π = π} G.Many _ e) r =
      ok-lamOr π (rdl? (tlP (pu e)) e) (ok-Lq e r , ok-rt (bindR {d = false} {Γ = Γ} (pu e))) (λ d → ok-Rt d (⊑ᵖ-hdw (pu e)) r)
    ok-Lq {Γ = Γ} (S.lam {q' = G.Many} {π = π} G.Many _ e) r =
      ok-lamOr π (rdl? (tlP (pu e)) e) (ok-Lq e r , ok-rt (bindR {d = false} {Γ = Γ} (pu e))) (λ d → ok-Rt d (⊑ᵖ-hdw (pu e)) r)
    ok-Lq (S.app {q = G.Zero} f x) (rf , rx) = _ , ((ok-Lq f rf , tt) , tt)
    ok-Lq {Γ = Γ} (S.app {q = G.One} f x) (rf , rx) = _ , ((ok-Lq f rf , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x)))
    ok-Lq {Γ = Γ} (S.app {q = G.Many} f x) (rf , rx) = ok-appL {Γ = Γ} f x (cp? f) rf rx
    ok-Lq (S.effApp {q = G.Zero} f x) (rf , rx) = ok-clo ((_ , ((ok-Lq f rf , tt) , tt)) , tt)
    ok-Lq {Γ = Γ} (S.effApp {q = G.One} f x) (rf , rx) =
      ok-clo ((_ , ((ok-Lq f rf , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x)))) , tt)
    ok-Lq {Γ = Γ} (S.effApp {q = G.Many} f x) (rf , rx) =
      ok-clo ((_ , ((ok-Lq f rf , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x)))) , tt)
    ok-Lq {Γ = Γ} (S.pair a b) (ra , rb) = ok-pairL {Γ = Γ} a b (pairRd? a b) ra rb
    ok-Lq (S.fst' p) r = ok-Lfst p (pth? (S.fst' p)) r
    ok-Lq (S.snd' p) r = ok-Lsnd p (pth? (S.snd' p)) r
    ok-Lq (S.inl' a) r = tt , ok-Lq a r
    ok-Lq (S.inr' b) r = tt , ok-Lq b r
    ok-Lq {Γ = Γ} (S.case' s l r′) (rs′ , rl , rr) =
      ((ok-Lq l rl , (ok-rt (bindR {d = false} {Γ = Γ} (pu l)) , (ok-rt (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ˡ (tlP (pu l)) (tlP (pu r′)))) , tt))) ,
       (ok-Lq r′ rr , (ok-rt (bindR {d = false} {Γ = Γ} (pu r′)) , (ok-rt (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ʳ (tlP (pu l)) (tlP (pu r′)))) , tt)))) ,
      (_ , ok-scrutL {Γ = Γ} {Φ = tlP (pu l) +ᵖ tlP (pu r′)} s (rdo? (pu s) (tlP (pu l) +ᵖ tlP (pu r′)) s) rs′)
    ok-Lq S.unit r = tt
    ok-Lq (S.absurd v) r = tt , ok-Lq v r
    ok-Lq {Γ = Γ} (S.let' {q = G.Zero} e1 e2) (r1 , r2) =
      ok-Lq e2 r2 , ok-bind0 {Γ = Γ} (pu e2) (agree-hd0 (agree e2))
    ok-Lq {Γ = Γ} (S.let' {q = G.One} e1 e2) (r1 , r2) =
      ok-Lq e2 r2 , (ok-rt (bindR {d = false} {Γ = Γ} (pu e2)) , ((tt , ok-Lq e1 r1) , ok-rt (splitR Γ (tlP (pu e2)) (pu e1))))
    ok-Lq {Γ = Γ} (S.let' {q = G.Many} e1 e2) (r1 , r2) =
      ok-Lq e2 r2 , (ok-rt (bindR {d = false} {Γ = Γ} (pu e2)) , ((tt , ok-Lq e1 r1) , ok-rt (splitR Γ (tlP (pu e2)) (pu e1))))
    ok-Lq (S.int n) r = tt , tt
    ok-Lq (S.float d) r = tt , tt
    ok-Lq (S.num h o e) r = ok-numL′ h o , ok-Lq e r
    ok-Lq (S.coerce p f) r = ok-coeR p (voidFree? p) (ok-Lq f r)
    ok-Lq (S.sigOp {A = A} name c) r = ok-cast refl (cong ⟪_⟫ (sym (⌊wk₀⌋ A))) {t = sigL A name c ∘l drop} (ok-sigL A name c r , tt)
    ok-Lq {A = A} (S.closure name) r = ok-refL rs A name r , tt
    ok-Lq {A = A} (S.poly name _) r = ok-refL rs A name r , tt
    ok-Lq {m = m} (S.closed e) r = ok-atEmpty {m = m} (pu e) (ok-Lq e r) , tt
    ok-Lq (S.lift-morphism mp) r = ok-clo (ok-mapT mp r , _)
    ok-Lq (S.morph-app mp x) r = ok-Lmorph mp x (mpath? mp (pth? x)) r
    ok-Lq {Γ = Γ} (S.comp' f g) (rf , rg) =
      _ , ((ok-Lq f rf , ok-Lq g rg) , ok-rt (splitR Γ (pu f) (pu g)))
    ok-Lq {Γ = Γ} (S.copair' f g) (rf , rg) =
      _ , ((ok-Lq f rf , ok-Lq g rg) , ok-rt (splitR Γ (pu f) (pu g)))
    ok-Lq {Γ = Γ} (S.fork' f g) (rf , rg) =
      (((proj₂ (ok-armOf f (arm? f) rf) , proj₂ (ok-armOf g (arm? g) rg))
         , ok-splitP (ArmD.pj (armOf rs f (arm? f))) (ArmD.pj (armOf rs g (arm? g))))
       , (proj₁ (ok-armOf f (arm? f) rf) , proj₁ (ok-armOf g (arm? g) rg)))
      , ok-rt (splitR Γ (pu f) (pu g))
    ok-Lq (S.curry' f) r = ok-clo (ok-clo (_ , tt)) , ok-Lq f r
    ok-Lq (S.cata {F = F} {A = A} wfF alg) r =
      ok-cast (layerEq F wfF A) refl {t = bev} tt , ok-Lq alg r
    ok-Lq (S.ana {F = F} {A = A} wfF coalg) r =
      ok-clo (tt , (ok-cast refl (cong (Fn many act (ty A)) (layerEq F wfF A)) {t = lid} tt , tt)) , ok-Lq coalg r
    ok-Lq (S.loop round) r = _ , ok-Lq round r

    ok-appL {Γ = Γ} f x nothing rf rx = ok-appD {Γ = Γ} f x (cd? f) rf rx
    ok-appL {Γ = Γ} (S.copair' f g) x (just (cp _ _)) (rf , rg) rx =
      ((_ , ((ok-Lq f rf , ok-rt (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ˡ (pu f) (pu g)))) , tt)) , (_ , ((ok-Lq g rg , ok-rt (weakR {d = false} {Γ = Γ} (⊑ᵖ-+ʳ (pu f) (pu g)))) , tt))) ,
      (_ , ok-scrutA {Γ = Γ} {Φ = pu f +ᵖ pu g} x (rdo? (pu f +ᵖ pu g) (pu x) x) rx)
    -- ★ D522: a definition called directly: its label's call, no op
    ok-appC {Γ = Γ} {A = A} {B} f x (just (cl-def name)) rf rx =
      ok-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) rf , (_ , ((_ , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x))))
    ok-appC {Γ = Γ} {A = A} {B} f x (just (cl-poly name _)) rf rx =
      ok-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) rf , (_ , ((_ , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x))))
    ok-appC {Γ = Γ} {A = A} {B} f x (just (cl-coe name {A′} {B′} {π′} p vf _)) rf rx =
      ok-fnCast (cong ⟪_⟫ (erase-eq p vf)) (ok-callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)) rf)
      , (_ , ((_ , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x))))
    ok-appC {Γ = Γ} {A = A} {B} f x (just (cl-coeC name {A′} {B′} {π′} p vf _)) rf rx =
      ok-fnCast (cong ⟪_⟫ (erase-eq p vf)) (ok-callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′)) rf)
      , (_ , ((_ , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x))))
    ok-appC {Γ = Γ} f x nothing rf rx = ok-appβ {Γ = Γ} f x (bl? f) rf rx

    -- ★ D522: a linked definition's closed lambda, β; a lambda, β
    ok-appD {Γ = Γ} f x (just (cd-β {e = e} l)) rf rx = ok-atEmpty⊗ (pu e) (ok-lamB l rf) , ((_ , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x)))
    ok-appD {Γ = Γ} f x nothing rf rx = ok-appC {Γ = Γ} f x (cl? f) rf rx

    ok-appβ {Γ = Γ} f x (just l) rf rx = ok-lamB l rf , ((_ , ok-Lq x rx) , ok-rt (splitR Γ (pu f) (pu x)))
    ok-appβ {Γ = Γ} f x nothing rf rx = ok-appR {Γ = Γ} f x (pth? f) (rdx? (pu f) (pu x) x) (rdx? (pu x) (pu f) f) rf rx

    ok-lamB (bl-lam {q' = G.Zero} p e) r = ok-Lq (S.lam {π = G.pure} G.Many p e) r
    ok-lamB (bl-lam {q' = G.One} p e)  r = ok-orBody G.pure (rdl? (tlP (pu e)) e) (ok-Lq (S.lam {π = G.pure} G.Many p e) r)
    ok-lamB (bl-lam {q' = G.Many} p e) r = ok-orBody G.pure (rdl? (tlP (pu e)) e) (ok-Lq (S.lam {π = G.pure} G.Many p e) r)

    -- ★ D495: an argument read in place, or the split
    ok-appR {Γ = Γ} f x (just p) (just d) me rf rx =
      _ , ((ok-Lq f rf , tt) , ok-scrutA {Γ = Γ} {Φ = pu f} x (just d) rx)
    ok-appR {Γ = Γ} f x (just p) nothing (just e) rf rx = _ , ((tt , ok-Lq x rx) , (tt , ok-lentS {Γ = Γ} {Φ = pu x} {s = f} e rf))
    ok-appR {Γ = Γ} f x (just p) nothing nothing rf rx = ok-appS {Γ = Γ} f x rf rx
    ok-appR {Γ = Γ} f x nothing  md (just e) rf rx = _ , ((tt , ok-Lq x rx) , (tt , ok-lentS {Γ = Γ} {Φ = pu x} {s = f} e rf))
    ok-appR {Γ = Γ} f x nothing  md nothing rf rx = ok-appS {Γ = Γ} f x rf rx

------------------------------------------------------------------------
-- 3. ★ THE BRIDGE'S PROGRAM (`Bridge.Program.Build`): its table and its `main` run
-- only declared ops, so its universe's ops are declared (`FlatTop.ExprTop`'s
-- `decl`), when every definition's FFI references are.
------------------------------------------------------------------------

open import Once.Compile.Source using (CompiledSrc; module CompiledSrc; Src; src; module Src)
open import Once.Compile.Main using (EffUU)

module Table (Σι : ISig) where
  open Ops Σι
  private
    module ET = Once.LinCore.Bridge.Program.Build fmt
  open import Once.Spec.Sub using (_<:_; sub-arr; sub-unit; sub-void)
  open import Once.Spec.Type using (Type; _⇒[_]_)
  import Once.Spec.Type as ST
  import Once.Spec.Grade as G
  open import Once.Spec.Context using (Ctx; Usage; []; _∷_)
  import Once.Spec.Context as SC
  open import Once.Spec.Name using (bare)
  open import Once.Adequacy.ElaborateLinked using (DeclIn)
  open import Once.Denotation.SurfaceRefs using (Refs)
  open import Once.LinCore.Bridge.Expr.Translate fmt using (ty; Rs; Lq)
  open import Once.LinCore.Bridge.IR.Translate fmt using (⟪_⟫; grade)
  open import Once.IRTy using (⌊_⌋)
  import Once.IRTy as I
  open import Relation.Binary.PropositionalEquality using (cong)

  ok-dc : ∀ {L} (T : Type) (v : LTm L One (ty T)) → OK De v → OK De (ET.dc T v)
  ok-dc (A ⇒[ G.mk-kind G.Zero π ] B) v o = _ , ((o , tt) , tt)
  ok-dc (A ⇒[ G.mk-kind G.One π ] B)  v o = _ , ((o , tt) , tt)
  ok-dc (A ⇒[ G.mk-kind G.Many π ] B) v o = _ , ((o , tt) , tt)
  ok-dc ST.Unit       v o = o
  ok-dc ST.Void       v o = o
  ok-dc (X ST.* Y)    v o = o
  ok-dc (X ST.+ Y)    v o = o
  ok-dc (ST.μ F)      v o = o
  ok-dc (ST.ν F f)    v o = o
  ok-dc ST.Int        v o = o
  ok-dc ST.Float      v o = o
  ok-dc (ST.var ())   v o

  ok-val : ∀ {L T} (rs : Rs L) (s : Src T) → Refs (DeclIn Σι) (FoundRef rs) (FoundRef rs) (Src.expr s) → OK De (ET.val rs s)
  ok-val rs (src {Γ = Γ} {Ψ = Ψ} δ₀ m opt e) r =
    ok-cast (cong ⟪_⟫ (cong ⌊_⌋ δ₀)) refl {t = Lq rs e ∘l eraseL⁺ Γ (pu e)} (ok-Lq rs e r , ok-rt (eraseR {d = false} Γ (pu e)))

  -- ★ the table
  ok-table : ∀ cs → ET.SrcsDecl Σι cs → DefsOK De (ET.ETProg.defs (ET.exprTable cs))
  ok-table []       tt        = ε
  ok-table (c ∷ cs) (r , rs′) =
    ok-table cs rs′ ▸₁ (ok-dc (CompiledSrc.csType c) _ (ok-val (ET.ETProg.rs (ET.exprTable cs)) (CompiledSrc.csSrc c) r) , tt)

  -- main calls
  ok-main : ∀ {L} (rs : Rs L) {T : Type} (pm : T <: EffUU) → ET.MainFound rs pm → OK De (ET.mainCore rs pm)
  ok-main rs (sub-arr {π = π} a sub-unit g) n = ok-callM (rs (bare "main") I.Unit I.Unit (grade π)) n
  ok-main rs (sub-arr {π = π} a sub-void g) n = tt , ok-callM (rs (bare "main") I.Unit I.Void (grade π)) n
  ok-main rs sub-void n                      = tt , ok-callM (rs (bare "main") I.Unit I.Void act) n

  -- ★★ the bridge's program's external ops are named as declared: no block's symbol
  ext-ok : ∀ cs → ET.SrcsDecl Σι cs → ∀ {T : Type} (pm : T <: EffUU) → ET.MainFound (ET.ETProg.rs (ET.exprTable cs)) pm
         → ∀ {s} → s ∈ ops (univ (ET.ETProg.defs (ET.exprTable cs)) (ET.mainCore (ET.ETProg.rs (ET.exprTable cs)) pm)) → De s
  ext-ok cs ok pm n = univ-ok De (ET.ETProg.defs (ET.exprTable cs)) (ET.mainCore (ET.ETProg.rs (ET.exprTable cs)) pm)
                            (ok-table cs ok) (ok-main (ET.ETProg.rs (ET.exprTable cs)) pm n)

  -- (D809) …every op of its table
  ext-tab : ∀ cs → ET.SrcsDecl Σι cs → ∀ {T : Type} (pm : T <: EffUU) → ET.MainFound (ET.ETProg.rs (ET.exprTable cs)) pm
          → ∀ {s} → s ∈ tabOps (ET.ETProg.defs (ET.exprTable cs)) (ET.mainCore (ET.ETProg.rs (ET.exprTable cs)) pm) → De s
  ext-tab cs ok pm n = table-ok De (ET.ETProg.defs (ET.exprTable cs)) (ET.mainCore (ET.ETProg.rs (ET.exprTable cs)) pm)
                              (ok-table cs ok) (ok-main (ET.ETProg.rs (ET.exprTable cs)) pm n)
