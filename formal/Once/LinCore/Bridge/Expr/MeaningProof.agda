-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.MeaningProof (was `FromExprMain`, T4b):
-- Once.LinCore.Bridge.Expr.Meaning — plan 0.146 B1.7 step 2c (D461): THE BRIDGE'S
-- MEANING, against `elaborate`'s.
--
-- On related contexts, the core's meaning of `Lq e` (`Sem.Lᶜ`) is bisimilar,
-- up to the IR's value relation (`Bridge.W`), to master's meaning of
-- `elaborate e` (`evalᴰ`). By induction on `e`, clause for clause.
--
-- The context's plumbing is PURE on both sides: the core's `weak`, `split`,
-- `bindL`, `var-at` and the IR's `restrictEnv`, `projUsed`, `bindEnv` each
-- return a value at once (`Pure`, `PureI`), and the two values are related
-- (`weak-W`, `split-W`, …). Where the IR copies a context into two
-- restrictions (`⟨ f ∘ envˡ , g ∘ envʳ ⟩`), the core's split gives the same two
-- restrictions, linearly.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.MeaningProof (fmt : TargetNum) (ans : FFIAnswers) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (cong; subst; sym)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
import Data.Sum.Relation.Binary.Pointwise

import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty; Type; _⇒[_]_; _+_; μ; ν; WFFun; KCtx; Fun)
import Once.Spec.Type as ST
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; []; _∷_; _+ᵘ_; _*ᵘ_; _⊑ᵘ_)
open import Once.Context using (⟦_⟧ᶜ; _↾_; ⊑ᵘ-+ˡ; ⊑ᵘ-+ʳ; ⊑ᵘ-trans; ⊑ᵘ-*One; ⊑ᵘ-*Many)
open import Once.IRTy using (⌊_⌋)
import Once.IR as M
open import Once.Surface.Elaborate using (restrictEnv; projUsed; bindEnv; elaborate; numIR; sigOpIR; distribute; distribIR)
open import Once.Arith.SigOp.Builders using (numInfo; value-info)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.SigOp.AsBlock using (as-block)
open import Once.Arith.SigOp.AsBlockSound using (as-block-ev)
import Once.Spec.Theory as Th
open import Once.IRTy using (⌊wk₀⌋)
open import Once.Type.Concrete using (con-base; con-fun)
open import Once.Surface.Syntax
open import Once.SourcePath using (SrcPath)
open import Once.Surface.Map using (Map)
open import Once.Spec.Sub using (_<:_; sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
open import Once.Surface.CoerceIR using (coeIR; runCoe-dec; voidFree?; erase-eq; VoidFree)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Spec.Theory using (Has; Sym; symDom)
open import Once.Type.Concrete using (IsConcrete)
open import Once.Spec.Name using (CanonicalName)
open import Data.String.Base using (String)
import Data.Fin
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv; callEnv)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (⟦_⟧F; int; float)
open import Once.IR.Semantics.Trace using (T)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; fmap∞)
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; cataC; travC)
open import Once.LinCore.Bridge.Expr.Translate fmt using (ty; Co⁺; apω; Rs; Lq; opL; numL; sigL; cast; clo; callM; k-callM; refL; mapT; layerEq; dist; coeL; coeR; pu; agree; split⁺; bindP; bind0; atEmpty; Lfst; Lsnd; Lmorph; mpath?; agree-or)
open import Once.LinCore.Bridge.Expr.Translate fmt using (Pth; p-var; p-fst; p-snd; p-mfst; p-msnd; mq; Rd; rd-path; rd-int; rd-float; rd-num; rd-pair; rd-coe; rd-app; rd-call; rd-fold; fdc; fdc-coe; fc; fa-path; fa-coe; foldRd; FA; FDC; AlgIm; PRd; pr-path; pr-int; pr-float; pr-num; pr-pair; pr-coe; pr-fold; PairRd; pr-fst; pr-snd; pairRd?; coeRd; k-Rt; rdw?; rdx?; pth?; Rt; scrutL; pairL; pthS)
open import Once.LinCore.Bridge.Expr.Translate fmt using (Im; im-var; im-lam; im-closed; im-coe; im-app1; im-appω; im-int; im-float; im-unit; im-num; im-pair; im-fst; im-snd; im-mfst; im-msnd; im-inl; im-inr; ImF; imf-lam; imf-closed; imf-coe; imf-copair; imf-cl; CP; cp; cp?; CL; cl-def; cl-poly; cl-coe; cl-coeC; cl?; appC; fnCast; CD; cd-β; cd?; appD; BL; bl-lam; bl?; appβ; lamB; k-lamB; orBody; atEmpty⊗; readClo; readB; appL; appR; appS; scrutA; lamOr; rdl?)
open import Once.LinCore.Bridge.Expr.Translate fmt using (IsPj; pj-id; pj-fst; pj-snd; pjl; Arm; arm-map; arm-comp; arm?; ArmD; armOf; forkB)
open import Once.Surface.Elaborate using (copairIR)
open import Once.Context using (⊑ᵘ-⊔ˡ; ⊑ᵘ-⊔ʳ; ⊑ᵘ-refl)
open import Once.Surface.Map using (mp-id; mp-fst; mp-snd; mp-terminal; mp-inl; mp-inr; mp-initial; mp-apply; mp-In; mp-Out; mp-toFloat)
open import Once.TypeCheck.Table using (mapIR)
open import Once.IRTy using (⌊⟧T-commute; WellFormedFI; ⟦_⟧TI; μ-type; ν-type)
open import Once.IRTy.WF using (wf-⌊⌋)
open import Once.LinCore.Bridge.IR.Translate fmt using (lf; ⟪⟫-TI)
open import Once.Arith.SigOp.Builders using (i2f-info)
open import Once.IR.Semantics.Trace using (unlinkedT)
open import Once.IR.Semantics.Iterative using (embed)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ)
open import Once.IR.Ref using (refIR)
open import Once.Spec.Name using (bare)
open import Once.Denotation.SurfaceRefs using (Refs)
import Once.LinCore.Bridge.Expr.Now fmt ans as Nw
import Once.LinCore.Bridge.Expr.Now.Total fmt ans as NwT
open import Once.LinCore.Bridge.Expr.Total using (Total)
open import Once.LinCore.Bridge.IR.Translate fmt using (⟪⌊⌋⟫-flat)
open import Once.LinCore.Bridge.IR.PassMeaning fmt ans using (ev; evB)
import Once.LinCore.Bridge.IR.Casts
open import Once.LinCore.Bridge.IR.Casts fmt ans using (casts)
import Once.LinCore.Bridge.IR.Proof
open import Relation.Binary.PropositionalEquality.Core using (subst₂; trans)
open import Once.Surface.Properties using (erase-arg-usage)
open import Once.LinCore.Bridge.IR.Translate fmt using (⟪_⟫; grade)
import Once.LinCore.Bridge.IR.PassSyntax
open import Once.LinCore.Bridge.IR.PassSyntax fmt using (copyIn)
open import Once.LinCore.Core.GradeMeaning fmt ans using (blk-coh)
open import Once.LinCore.Core.LentFold.Layer fmt using (NoMu; shapeL; toFS; subst-coh)
open import Once.LinCore.Core.LentFold.Meaning fmt ans using (bcata≈)
open import Once.LinCore.Bridge.IR.FoldNow fmt ans using (cataE; algNow)
open import Once.Surface.Elaborate using (cataM)
open import Axiom.UniquenessOfIdentityProofs using (module Decidable⇒UIP)
open import Once.IRTy using (_≟IRTy_)
open import Once.IRTy using (IRTy; _⇛[_]_)
import Once.IRTy as I
open import Once.LinCore.Bridge.IR.Relation fmt ans using (W)
open import Function.Base using (case_of_)
open import Once.LinCore.Events.Bisimilarity fmt ans using (≈retR; _≈_; ≈-blk; ret-bind; bind-return; bind-assoc; ≈-refl; ≈-trans; ≈-sym; >>=-cong; _≈[_]_; ret≈R; >>=-congR; ≈-≈R; ≈R-≈; ≈haltR; iter-congR; module _≈_; module _≈[_]_)
open _≈[_]_ using (blockR)
open _≈_ using (block≈)
open import Data.Sum using (inj₁; inj₂)

open import Once.LinCore.Bridge.Expr.Meaning fmt ans
open import Once.LinCore.Bridge.Expr.ContextParts fmt ans using (WP; module RelU; module PathOK)
open import Once.LinCore.Bridge.Expr.ContextLaws fmt ans
open import Once.LinCore.Bridge.Expr.PathUse using (PUse; []; _∷_; zeroP; _+ᵖ_; _⊑ᵖ_; tlP; Agree; ⊑ᵖ-+ˡ; ⊑ᵖ-+ʳ; ⊑ᵖ-hdw)
import Once.LinCore.Bridge.Expr.PathUse as PU

------------------------------------------------------------------------
-- 10. ★★ THE BRIDGE'S MEANING, by induction on the expression, every clause
-- proved; its premise is the expression's references, related (`RefOK`, by
-- `SurfaceRefs.Refs`): a reference at another grade than its definition's could
-- not be a block, so the program's linking, grades included, is its obligation
-- (`Calls.rel-ref` gives it from a table where it holds, `CallsOK`).
------------------------------------------------------------------------

module Main {L : Cx} (rs : Rs L) (δ : Env L) (cs : CanonicalName → (A B : IRTy) → ⟦ A ⟧ᴰᴵ → T∞ ⟦ B ⟧ᴰᴵ) (am : M.AllocMode) where
  ρ : CallEnv
  ρ = callEnv cs ans

  open RelM δ ρ
  open RelGen δ ρ am
  open RelClo δ ρ
  open Laws rs δ ρ am
  open RelU δ ρ am using (RelG; mkRelG; relGOf; RelU; rel-∘G; rel-pairU; rel-restrictU; rel-agreeU)
  open PathOK rs δ ρ am using (path-ok)

  -- ★ D518: the theorem's statement at one expression: on a context restricted to
  -- the parts the expression reaches, against the IR's environment projected onto them
  Goal : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set
  Goal e = RelU (agree e) (Lq rs e) (elaborate am e)

  RefOK : ∀ {m} → String → Ty m → Set
  RefOK x A = Rel (refL rs A (bare x)) (refIR A (bare x)) × Nw.NowT ρ tt (Nw.gr A) (refIR A (bare x))

  -- a closed term: at the empty context, then the context dropped
  closedU : ∀ {m} {B : IRTy} (P : PUse {m} SC.∅) (a : Agree P []) {t : LTm L (Co⁺ SC.∅ P) ⟪ B ⟫} {t′ : M.IR I.Unit B}
          → RelU a t t′ → RelG (W I.Unit) (W B) (atEmpty rs P t) t′
  closedU [] [] r = r

  -- an expression's references, related (the premise of `Lq-ok`)
  RO : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} → Expr Γ Ψ A → Set
  RO e = Refs (λ _ _ → ⊤) RefOK RefOK e

  -- ★ an erased binding: the body alone
  ok-let0 : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
              (e1 : Expr Γ Ψ₁ A) (e2 : Expr (Γ SC.▸ A) (G.Zero ∷ Ψ₂) B) → Goal e2 → Goal (let' e1 e2)
  ok-let0 {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} e1 e2 g =
    rel-substU {Γ = Γ} (sym (erase-arg-usage Ψ₂ Ψ₁)) (bind0-U {Γ = Γ} (pu e2) (PU.agree-hd0 (agree e2)) (agree e2) g)

  -- the function on `tt`, at any grade
  rel-app0G : ∀ {π} {X : LTy} {Y B : IRTy} {Ri : ⟦ X ⟧ → ⟦ Y ⟧ᴰᴵ → Set} {f : LTm L X ⟪ I.Unit ⇛[ π ] B ⟫} {f′ : M.IR Y (I.Unit ⇛[ π ] B)}
            → RelG Ri (W (I.Unit ⇛[ π ] B)) f f′ → RelG Ri (W B) (apω {g = grade π} ∘l (f ⊗l lid) ∘l ρl⁻) (M.apply {I.Unit} {B} {π} M.∘ M.⟨ f′ , M.terminal ⟩)
  rel-app0G {π} g =
    rel-∘GG (asG (rel-apω {π = π}))
      (mkRelG λ w → ≈-≈R ret-bind (>>=-congR (relGOf g w) (λ r → ≈-≈R ret-bind (≈R-≈ (ret≈R (r , tt)) (≈-sym ret-bind)))))

  -- dropping the unit argument
  rel-ρ : ∀ {X : IRTy} → Rel (ρl {A = ⟪ X ⟫}) (M.fst {X} {I.Unit})
  rel-ρ = mkRel λ { {x , tt} (w , _) → ret≈R w }

  -- ★ an erased argument: the function on `tt`
  ok-app0 : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
              (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Zero G.pure ] B)) (x : Expr Γ Ψ₂ A) → Goal f → Goal (app f x)
  ok-app0 {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} f x g =
    rel-substU {Γ = Γ} (sym (erase-arg-usage Ψ₁ Ψ₂)) (rel-app0G g)

  -- applying owned is applying
  apω-≈ : ∀ {g A B} (f : ⟦ Fn many g A B ⟧) (a : ⟦ A ⟧) → Lᶜ δ (apω {L} {One} {g = g} {A} {B}) tt (f , a) ≈ up g (f a)
  apω-≈ {g} {A} {B} f a = ≈-refl

  ok-comp : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B C : Ty m} {π}
              (f : Expr Γ Ψ₁ (B ⇒[ G.mk-kind G.Many π ] C)) (g : Expr Γ Ψ₂ (A ⇒[ G.mk-kind G.Many π ] B))
            → Goal f → Goal g → Goal (comp' f g)
  ok-comp {Γ = Γ} {Ψ₁} {Ψ₂} {π = π} f g rf rg =
    rel-∘G (rel-cloL π _ compL)
           (rel-pairU Γ (pu f) (pu g) (agree (comp' f g)) (agree f) (agree g)
                      (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂)) (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) rf rg)
    where
      -- the lent body: `g` applied lent, then `f`
      compL : ∀ {A B C : IRTy} {x x′} → W ((B I.⇛[ π ] C) I.* (A I.⇛[ π ] B)) x x′ → ∀ {a a′} → W A a a′
            → Lᶜ δ (bfst (bev {g = grade π} {⟪ B ⟫} {⟪ C ⟫}) ∘l bsnd (bev {g = grade π} {⟪ A ⟫} {⟪ B ⟫})) x a
              ≈[ W C ] evalᴰ fmt ρ (M.apply {B} {C} {π} M.∘ M.⟨ M.fst M.∘ M.fst , M.apply {A} {B} {π} M.∘ M.⟨ M.snd M.∘ M.fst , M.snd ⟩ ⟩) (x′ , a′)
      compL {x = f₀ , g₀} {f′ , g′} (wf , wg) {a} {a′} wa =
        ≈R-≈ (>>=-congR (wg wa) (λ wb → wf wb))
             (≈-sym (≈-trans (>>=-cong (≈-trans (bind-pure ret-bind) (>>=-cong (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (λ _ → ≈-refl))) (λ _ → ≈-refl))
                             (≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ _ → ret-bind)))))

  ------------------------------------------------------------------------
  -- ★ D494: THE FORK, BY ITS ARMS. What the fork keeps for an arm, run on
  -- the arm's part of an argument, is the IR's closure of the arm applied to
  -- the whole argument (`ArmR`); each kind of arm keeps such a thing
  -- (`ArmOK`); the routing returns the parts at once (`p-splitP`).
  ------------------------------------------------------------------------

  ArmR : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {A B : Ty m} {π} (a : ArmD rs Γ P A B π)
       → ⟦ ArmD.Ek a ⟧ → ⟦ ⌊ A ⌋ I.⇛[ π ] ⌊ B ⌋ ⟧ᴰᴵ → Set
  ArmR {A = A} {B} a e fv = ∀ {x x′} → W ⌊ A ⌋ x x′ → Lᶜ δ (ArmD.ap a) e (pjv (ArmD.pj a) x) ≈[ W ⌊ B ⌋ ] fv x′

  ArmOK : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} (f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many π ] B)) → Maybe (Arm f) → Set
  ArmOK {Γ = Γ} {Ψ} f d = ∀ {γ γ′} → WP (agree f) γ γ′
                         → Lᶜ δ (ArmD.env (armOf rs f d)) tt γ ≈[ ArmR (armOf rs f d) ] evalᴰ fmt ρ (elaborate am f) γ′

  -- a projection's map returns its part at once
  mapT-pj : ∀ {m} {A B : Ty m} {mp : Map A B} (p : IsPj mp) → Pure δ (mapT {L} mp) (pjv p)
  mapT-pj pj-id  e x = ≈-refl
  mapT-pj pj-fst e x = bind-pure (≈-trans ret-bind ret-bind)
  mapT-pj pj-snd e x = bind-pure (≈-trans ret-bind ret-bind)

  -- the fork's body on what it keeps, against `forkIR`'s: each arm on its part, in order
  forkB-≈ : ∀ {m n} {Γ : Ctx m n} {P₁ P₂ : PUse Γ} {A B C : Ty m} {π} (af : ArmD rs Γ P₁ A B π) (ag : ArmD rs Γ P₂ A C π)
              {ef eg fv gv} → ArmR af ef fv → ArmR ag eg gv
          → ∀ {x x′} → W ⌊ A ⌋ x x′
          → Lᶜ δ (forkB rs af ag) (ef , eg) x
            ≈[ W (⌊ B ⌋ I.* ⌊ C ⌋) ] evalᴰ fmt ρ (M.⟨ M.apply {⌊ A ⌋} {⌊ B ⌋} {π} M.∘ M.⟨ M.fst M.∘ M.fst , M.snd ⟩
                                                 , M.apply {⌊ A ⌋} {⌊ C ⌋} {π} M.∘ M.⟨ M.snd M.∘ M.fst , M.snd ⟩ ⟩) ((fv , gv) , x′)
  forkB-≈ af ag {ef} {eg} rf rg {x} wx =
    ≈-≈R (bind-pure (p-splitP δ (ArmD.pj af) (ArmD.pj ag) (ef , eg) x))
      (≈R-≈ (>>=-congR (rf wx) (λ r → >>=-congR (rg wx) (λ r′ → ret≈R (r , r′))))
            (≈-sym (>>=-cong (bind-pure (≈-trans (bind-pure ret-bind) ret-bind))
                             (λ _ → >>=-cong (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (λ _ → ≈-refl)))))

  -- a closure whose body reads what it keeps, related through any relation on what it keeps
  cloLR : ∀ (π : G.Purity) {Xc : LTy} {X A B : IRTy} {b : Tm L Xc ⟪ A ⟫ ⟪ B ⟫} {b′ : M.IR (X I.* A) B}
            (γ : Gd (grade π) b) (R : ⟦ Xc ⟧ → ⟦ X ⟧ᴰᴵ → Set)
        → (∀ {x x′} → R x x′ → ∀ {a a′} → W A a a′ → Lᶜ δ b x a ≈[ W B ] evalᴰ fmt ρ b′ (x′ , a′))
        → ∀ {x x′} → R x x′ → Lᶜ δ (llamω {E = One} b γ) tt x ≈[ W (A I.⇛[ π ] B) ] evalᴰ fmt ρ (M.curry {π = π} b′) x′
  cloLR (G.fin φ) γ R rb {x} r = ret≈R (λ {a} {a′} wa → ≈-≈R (≈-sym (blk-coh δ γ x a)) (rb r wa))
  cloLR G.eff     γ R rb r = ret≈R (λ wa → rb r wa)

  ok-fork : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B C : Ty m} {π}
              (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many π ] B)) (g : Expr Γ Ψ₂ (A ⇒[ G.mk-kind G.Many π ] C))
            → ArmOK f (arm? f) → ArmOK g (arm? g) → Goal (fork' f g)
  ok-fork {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} {C} {π} f g af ag = mkRelG λ {x} {x′} w →
    ≈-≈R (≈-sym (bind-assoc (Lᶜ δ (split⁺ {L} {One} Γ (pu f) (pu g)) tt x) _ _))
      (>>=-congR (relGOf (rel-pairUR Γ (pu f) (pu g) (agree (fork' f g)) (agree f) (agree g) (⊑ᵘ-+ˡ Ψ₁ Ψ₂) (⊑ᵘ-+ʳ Ψ₁ Ψ₂)
                                     {X = ArmD.Ek AF} {Y = ArmD.Ek AG} {A = ⌊ A ⌋ I.⇛[ π ] ⌊ B ⌋} {B = ⌊ A ⌋ I.⇛[ π ] ⌊ C ⌋} {R₁ = ArmR AF} {R₂ = ArmR AG}
                                     {a = ArmD.env AF} {a′ = elaborate am f} {b = ArmD.env AG} {b′ = elaborate am g}
                                     (mkRelG {B = ⌊ A ⌋ I.⇛[ π ] ⌊ B ⌋} {Ro = ArmR AF} af) (mkRelG {B = ⌊ A ⌋ I.⇛[ π ] ⌊ C ⌋} {Ro = ArmR AG} ag)) w)
        (cloLR π {X = (⌊ A ⌋ I.⇛[ π ] ⌊ B ⌋) I.* (⌊ A ⌋ I.⇛[ π ] ⌊ C ⌋)} {A = ⌊ A ⌋} {B = ⌊ B ⌋ I.* ⌊ C ⌋}
               {b′ = M.⟨ M.apply {⌊ A ⌋} {⌊ B ⌋} {π} M.∘ M.⟨ M.fst M.∘ M.fst , M.snd ⟩
                       , M.apply {⌊ A ⌋} {⌊ C ⌋} {π} M.∘ M.⟨ M.snd M.∘ M.fst , M.snd ⟩ ⟩}
               _ (λ e e′ → ArmR AF (proj₁ e) (proj₁ e′) × ArmR AG (proj₂ e) (proj₂ e′))
               (λ r wa → forkB-≈ AF AG (proj₁ r) (proj₂ r) wa)))
    where
      AF = armOf rs f (arm? f)
      AG = armOf rs g (arm? g)

  -- ★ the curried: a closure that builds a closure, whose body applies the
  -- first to the pair
  curryB : ∀ {π} {A B C : IRTy}
         → Rel (apω {g = grade π} {⟪ A ⟫ ⊗t ⟪ B ⟫} {⟪ C ⟫} ∘l lassoc)
               (M.apply {A I.* B} {C} {π} M.∘ M.⟨ M.fst M.∘ M.fst , M.⟨ M.snd M.∘ M.fst , M.snd ⟩ ⟩)
  curryB {π} {A} {B} {C} = mkRel λ { {(f , a) , b} {(f′ , a′) , b′} ((wf , wa) , wb) →
    ≈-≈R (≈-trans ret-bind (apω-≈ {grade π} {⟪ A ⟫ ⊗t ⟪ B ⟫} {⟪ C ⟫} f (a , b)))
      (≈R-≈ (wf (wa , wb))
            (≈-sym (bind-pure (≈-trans (bind-pure ret-bind) (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)))))) }

  ok-curry : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B C : Ty m} {π₀ π}
               (f : Expr Γ Ψ ((A Once.Spec.Type.* B) ⇒[ G.mk-kind G.Many π ] C)) → Goal f → Goal (curry' {π₀ = π₀} f)
  ok-curry {π₀ = π₀} {π} f rf = rel-∘G (rel-cloG π₀ _ (rel-cloG π _ curryB)) rf

  -- ★ an effectful application, suspended: a closure on `tt` whose body applies
  -- a suspended application: a closure on `tt` over the split, against `curry (… ∘ fst)`
  effApp-U : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} {a : Agree P Ψ} {X B : IRTy} (π : G.Purity)
               {t : LTm L (Co⁺ Γ P) ⟪ X ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ X} {f : LTm L ⟪ X ⟫ ⟪ B ⟫} {f′ : M.IR X B}
               (γ : Gd (grade π) ((f ∘l t) ∘l ρl))
           → Rel f f′ → RelU a t t′
           → RelU a (llamωᶜ ((f ∘l t) ∘l ρl) γ) (M.curry {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {I.Unit} {B} {π} ((f′ M.∘ t′) M.∘ M.fst {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {I.Unit}))
  effApp-U {Γ = Γ} {P} {Ψ} {a} {X} {B} π γ rf rt =
    rel-cloGU π {Γ = Γ} {P = P} {Ψ = Ψ} {a = a} {A = I.Unit} {B = B} γ (rel-ρU {Γ = Γ} {P = P} {Ψ = Ψ} {a = a} {B = B} (rel-∘G rf rt))

  ok-effApp : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} {q π g}
                (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind q π ] B)) (x : Expr Γ Ψ₂ A) → Goal f → Goal x → Goal (effApp {g = g} f x)
  ok-effApp {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} {q = G.Zero} {π} f x rf rx =
    rel-substU {Γ = Γ} (sym (erase-arg-usage Ψ₁ Ψ₂))
      (rel-cloGU π {Γ = Γ} {P = pu f} {Ψ = Ψ₁} {a = agree f} {A = I.Unit} {B = ⌊ B ⌋} _
                 (rel-ρU {Γ = Γ} {P = pu f} {Ψ = Ψ₁} {a = agree f} {B = ⌊ B ⌋} (rel-app0G rf)))
  ok-effApp {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} {q = G.One} {π} f x rf rx =
    effApp-U {Γ = Γ} {P = pu f +ᵖ pu x} {a = PU.agree-+ (agree f) (PU.agree-*One (agree x))} π _ (rel-apω {π = π} {⌊ A ⌋} {⌊ B ⌋})
      (rel-pairU Γ (pu f) (pu x) (PU.agree-+ (agree f) (PU.agree-*One (agree x))) (agree f) (agree x)
                 (⊑ᵘ-+ˡ Ψ₁ (G.One *ᵘ Ψ₂)) (⊑ᵘ-trans (⊑ᵘ-*One Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.One *ᵘ Ψ₂))) rf rx)
  ok-effApp {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} {q = G.Many} {π} f x rf rx =
    effApp-U {Γ = Γ} {P = pu f +ᵖ pu x} {a = PU.agree-+ (agree f) (PU.agree-*Many (agree x))} π _ (rel-apω {π = π} {⌊ A ⌋} {⌊ B ⌋})
      (rel-pairU Γ (pu f) (pu x) (PU.agree-+ (agree f) (PU.agree-*Many (agree x))) (agree f) (agree x)
                 (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂)) (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) rf rx)

  private
    module P = Once.LinCore.Bridge.IR.PassSyntax fmt
    module BP = Once.LinCore.Bridge.IR.Proof fmt ans

  -- the core's term and the pass's, moved along the same equal types
  subst₂-ev : ∀ {X X′ Y Y′} (p : X ≡ X′) (q : Y ≡ Y′) {t : LTm L X Y} {c : P.IR L X Y}
            → (∀ y → Lᶜ δ t tt y ≡ ev δ c y) → ∀ x → Lᶜ δ (subst₂ (Tm L One) p q t) tt x ≡ ev δ (subst₂ (P.IR L) p q c) x
  subst₂-ev refl refl h x = h x

  -- ★ A SIGOP: the pass's cast (`Bridge.IR.Casts.op≈`), the core's op being the pass's op
  rel-op : ∀ {A B} (si : SigOpInfo A B) → Rel (opL si) (M.SigOp si)
  -- (the core runs the op as its block, D464: master's op means the same, `as-block-ev`)
  rel-op {A} {B} si = mkRel λ {x} {x′} w →
    subst (λ m → Lᶜ δ (opL {L} {One} si) tt x ≈[ W ⌊ B ⌋ ] m) (as-block-ev fmt ρ si x′)
      (subst (λ m → m ≈[ W ⌊ B ⌋ ] _)
             (sym (subst₂-ev (sym (⟪⌊⌋⟫-flat (SigOpInfo.baseA si))) (sym (⟪⌊⌋⟫-flat (SigOpInfo.conB si))) (λ y → refl) x))
             (BP.Casts.op≈ (casts δ cs) (as-block si) w))

  -- a numeric operation, case for case `numIR`
  rel-num : ∀ {m A U k} (h : Has A U) (o : Sym U k) → Rel (numL {L} {One} {m} h o) (numIR {m} h o)
  rel-num {A = Th.int}   {k = Th.unary}   h o = rel-op (numInfo h o)
  rel-num {A = Th.int}   {k = Th.binary}  h o = rel-op (numInfo h o)
  rel-num {A = Th.int}   {k = Th.compare} h o = rel-op (numInfo h o)
  rel-num {A = Th.float} {k = Th.unary}   h o = rel-op (numInfo h o)
  rel-num {A = Th.float} {k = Th.binary}  h o = rel-op (numInfo h o)
  rel-num {A = Th.float} {k = Th.compare} h o = rel-op (numInfo h o)

  ok-num : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A U k} (h : Has A U) (o : Sym U k) (e : Expr Γ Ψ (symDom {m} A k))
         → Goal e → Goal (num h o e)
  ok-num h o e re = rel-∘G (rel-num h o) re

  -- a result moved along equal types, on both sides
  rel-cod : ∀ {X B B′ : IRTy} (e : B ≡ B′) {t : LTm L ⟪ X ⟫ ⟪ B ⟫} {t′ : M.IR X B}
          → Rel t t′ → Rel (cast refl (cong ⟪_⟫ e) t) (subst (M.IR X) e t′)
  rel-cod refl r = r

  rel-codG : ∀ {X : LTy} {Y B B′ : IRTy} {Ri : ⟦ X ⟧ → ⟦ Y ⟧ᴰᴵ → Set} (e : B ≡ B′) {t : LTm L X ⟪ B ⟫} {t′ : M.IR Y B}
           → RelG Ri (W B) t t′ → RelG Ri (W B′) (cast refl (cong ⟪_⟫ e) t) (subst (M.IR Y) e t′)
  rel-codG refl r = r

  -- ★ a closure built after dropping the environment, against one that
  -- ignores it (`elaborate`'s `curry (… ∘ snd)`)
  rel-cloD : ∀ (π : G.Purity) {X : LTy} {Y A B : IRTy} {Ri : ⟦ X ⟧ → ⟦ Y ⟧ᴰᴵ → Set} {bc : LTm L ⟪ A ⟫ ⟪ B ⟫} {b″ : M.IR A B}
               (γ : Gd (grade π) (bc ∘l Once.LinCore.Bridge.IR.PassSyntax.dropl fmt {E = One} {A = One}))
           → Rel bc b″ → RelG Ri (W (A I.⇛[ π ] B)) (llamωᶜ (bc ∘l Once.LinCore.Bridge.IR.PassSyntax.dropl fmt) γ ∘l drop {A = X}) (M.curry {Y} {A} {B} {π} (b″ M.∘ M.snd))
  rel-cloD (G.fin φ) {bc = bc} γ rb = mkRelG λ {x} {x′} w → ≈-≈R ret-bind (ret≈R (λ {a} {a′} wa →
    ≈-≈R (≈-trans (≈-sym (blk-coh δ γ tt (tt , a))) (bind-pure (bind-pure (≈-trans ret-bind ret-bind))))
         (≈R-≈ (relOf rb wa) (≈-sym ret-bind))))
  rel-cloD G.eff {bc = bc} γ rb = mkRelG λ {x} {x′} w → ≈-≈R ret-bind (ret≈R (λ {a} {a′} wa →
    ≈-≈R (bind-pure (bind-pure (≈-trans ret-bind ret-bind)))
         (≈R-≈ (relOf rb wa) (≈-sym ret-bind))))

  -- ★ a SigOp named in the source, against `sigOpIR`, case for case
  rel-sig : ∀ {X : LTy} {Y : IRTy} {Ri : ⟦ X ⟧ → ⟦ Y ⟧ᴰᴵ → Set} (A : Type) (name : CanonicalName) (c : IsConcrete A)
          → RelG Ri (W ⌊ A ⌋) (sigL A name c ∘l drop {A = X}) (sigOpIR {Y} A name c)
  rel-sig (Dom ⇒[ G.mk-kind G.Zero (G.fin G.pureᶠ) ] Cod) name (con-fun bDom cCod) = rel-cloD G.pure _ (rel-op _)
  rel-sig (Dom ⇒[ G.mk-kind G.Zero G.eff ] Cod) name (con-fun bDom cCod) = rel-cloD G.eff _ (rel-op _)
  rel-sig (Dom ⇒[ G.mk-kind G.Zero (G.fin G.actᶠ) ] Cod) name (con-fun bDom cCod) = rel-cloD G.act _ (rel-op _)
  rel-sig (Dom ⇒[ G.mk-kind G.One π ] Cod) name (con-fun bDom cCod) = rel-cloD π _ (rel-op _)
  rel-sig (Dom ⇒[ G.mk-kind G.Many π ] Cod) name (con-fun bDom cCod) = rel-cloD π _ (rel-op _)
  rel-sig _ name (con-base (ST.b-var {i = ()} _))
  rel-sig _ name (con-base ib@ST.b-Unit)    = rel-≈ʳG (rel-∘GG (asG (rel-∘ (rel-op (value-info name ST.b-Unit ib)) rel-drop)) rel-dropG) (λ _ → ret-bind)
  rel-sig _ name (con-base ib@ST.b-Void)    = rel-≈ʳG (rel-∘GG (asG (rel-∘ (rel-op (value-info name ST.b-Unit ib)) rel-drop)) rel-dropG) (λ _ → ret-bind)
  rel-sig _ name (con-base ib@ST.b-Int)     = rel-≈ʳG (rel-∘GG (asG (rel-∘ (rel-op (value-info name ST.b-Unit ib)) rel-drop)) rel-dropG) (λ _ → ret-bind)
  rel-sig _ name (con-base ib@ST.b-Float)   = rel-≈ʳG (rel-∘GG (asG (rel-∘ (rel-op (value-info name ST.b-Unit ib)) rel-drop)) rel-dropG) (λ _ → ret-bind)
  rel-sig _ name (con-base ib@(ST.b-* a b)) = rel-≈ʳG (rel-∘GG (asG (rel-∘ (rel-op (value-info name ST.b-Unit ib)) rel-drop)) rel-dropG) (λ _ → ret-bind)
  rel-sig _ name (con-base ib@(ST.b-+ a b)) = rel-≈ʳG (rel-∘GG (asG (rel-∘ (rel-op (value-info name ST.b-Unit ib)) rel-drop)) rel-dropG) (λ _ → ret-bind)

  ok-sigOp : ∀ {m n} {Γ : Ctx m n} {A : Type} (name : CanonicalName) (c : IsConcrete A) → Goal (sigOp {Γ = Γ} name c)
  ok-sigOp {A = A} name c = rel-codG (sym (⌊wk₀⌋ A)) (rel-sig A name c)

  -- ★ THE TABLE'S TWO MEANINGS, related (a hypothesis on the program's table,
  -- discharged by its construction, as `Bridge.IR.Proof.EnvOK`): a resolved call
  -- against the table's, an unlinked one master's `unlinkedT`
  record CallsOK : Set where
    field
      hit≈  : ∀ {f A B g l} {p : L ∋[ l ] sg once g One ⟪ A ⟫ ⟪ B ⟫} → rs f A B g ≡ just (l , p)
            → ∀ {a a′} → W A a a′ → up g (lookup δ p tt a) ≈[ W B ] cs f A B a′
      miss≡ : ∀ {f A B g} → rs f A B g ≡ nothing → ∀ a′ → cs f A B a′ ≡ embed unlinkedT

  module Calls (ck : CallsOK) where
    open CallsOK ck

    -- the unlinked op halts as master's `unlinkedT`
    unlinked≈ : ∀ {g} {A B : IRTy} {a} → Lᶜ δ (callM {L} {g} {⟪ A ⟫} {⟪ B ⟫} nothing) tt a ≈[ W B ] embed unlinkedT
    blockR unlinked≈ = ≈haltR

    callM-rel : ∀ {f A B g} (r : Maybe (Σ ℕ λ l → L ∋[ l ] sg once g One ⟪ A ⟫ ⟪ B ⟫)) → rs f A B g ≡ r
              → Rel (callM r) (M.Call {A} {B} f)
    callM-rel (just (l , p)) e = mkRel λ w → ≈-≈R (bind-pure (≈-trans ret-bind (≈-trans ret-bind ret-bind))) (hit≈ e w)
    callM-rel {f} {A} {B} {g} nothing e = mkRel λ {a} {a′} w →
      subst (λ m → Lᶜ δ (callM {L} {g} {⟪ A ⟫} {⟪ B ⟫} nothing) tt a ≈[ W B ] m) (sym (miss≡ {f} {A} {B} {g} e a′)) (unlinked≈ {g} {A} {B} {a})

    -- ★ a call of a definition
    rel-call : ∀ f (A B : IRTy) g → Rel (callM (rs f A B g)) (M.Call {A} {B} f)
    rel-call f A B g = callM-rel (rs f A B g) refl

    -- ★ a reference to a definition, case for case `refIR`
    rel-ref : ∀ {m} (T : Ty m) (f : CanonicalName) → Rel (refL rs T f) (refIR T f)
    rel-ref (A ⇒[ G.mk-kind G.Zero π ] B) f = rel-cloG π _ (rel-∘ (rel-call f I.Unit ⌊ B ⌋ (grade π)) rel-snd)
    rel-ref (A ⇒[ G.mk-kind G.One π ] B) f  = rel-cloG π _ (rel-∘ (rel-call f ⌊ A ⌋ ⌊ B ⌋ (grade π)) rel-snd)
    rel-ref (A ⇒[ G.mk-kind G.Many π ] B) f = rel-cloG π _ (rel-∘ (rel-call f ⌊ A ⌋ ⌊ B ⌋ (grade π)) rel-snd)
    rel-ref T@ST.Unit      f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop
    rel-ref T@ST.Void      f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop
    rel-ref T@(_ ST.* _)   f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop
    rel-ref T@(_ ST.+ _)   f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop
    rel-ref T@(ST.μ _)     f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop
    rel-ref T@(ST.ν _ _)   f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop
    rel-ref T@ST.Int       f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop
    rel-ref T@ST.Float     f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop
    rel-ref T@(ST.var _)   f = rel-∘ (rel-call f I.Unit ⌊ T ⌋ act) rel-drop

    ok-closure : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (name : String) → Goal (closure {Γ = Γ} {A = A} name)
    ok-closure {A = A} name = rel-∘G (rel-ref A (bare name)) rel-dropG

    ok-poly : ∀ {m n} {Γ : Ctx m n} (name : String) (T : Ty m) → Goal (poly {Γ = Γ} name T)
    ok-poly name T = rel-∘G (rel-ref T (bare name)) rel-dropG

  -- (K: two proofs of one equation are one)
  uip : ∀ {X : Set} {x y : X} (p q : x ≡ y) → p ≡ q
  uip refl refl = refl

  -- two casts of the input, as one
  cast-fuse : ∀ {X Y Z B} (p : X ≡ Y) (q : Y ≡ Z) (t : LTm L X B) → cast q refl (cast p refl t) ≡ cast (trans p q) refl t
  cast-fuse refl refl t = refl

  cast-fuseᶜ : ∀ {A X Y Z} (p : X ≡ Y) (q : Y ≡ Z) (t : LTm L A X) → cast refl q (cast refl p t) ≡ cast refl (trans p q) t
  cast-fuseᶜ refl refl t = refl

  -- a relation moved along a term's equality
  rel-≡ : ∀ {A B} {t u : LTm L ⟪ A ⟫ ⟪ B ⟫} {t′ : M.IR A B} → t ≡ u → Rel t t′ → Rel u t′
  rel-≡ refl r = r

  -- an input moved along equal types, on both sides
  rel-dom : ∀ {X Y B : IRTy} (e : X ≡ Y) {t : LTm L ⟪ Y ⟫ ⟪ B ⟫} {t′ : M.IR Y B}
          → Rel t t′ → Rel (cast (cong ⟪_⟫ (sym e)) refl t) (subst (λ o → M.IR o B) (sym e) t′)
  rel-dom refl r = r

  -- the core's term and the pass's, moved along the same input or result
  subst-ev₁ : ∀ {X X′ Y} (p : X ≡ X′) {t : LTm L X Y} {c : P.IR L X Y}
            → (∀ y → Lᶜ δ t tt y ≡ ev δ c y) → ∀ x → Lᶜ δ (cast p refl t) tt x ≡ ev δ (subst (λ Z → P.IR L Z Y) p c) x
  subst-ev₁ refl h x = h x

  subst-ev₂ : ∀ {X Y Y′} (q : Y ≡ Y′) {t : LTm L X Y} {c : P.IR L X Y}
            → (∀ y → Lᶜ δ t tt y ≡ ev δ c y) → ∀ x → Lᶜ δ (cast refl q t) tt x ≡ ev δ (subst (λ Z → P.IR L X Z) q c) x
  subst-ev₂ refl h x = h x

  -- ★ the initial algebra's constructor and the ν's observation, from the pass's casts
  rel-In₀ : ∀ {F} (wf : WellFormedFI F) → Rel (cast (sym (⟪⟫-TI wf (μ-type F))) refl (lIn {F = lf F})) (M.In wf)
  rel-In₀ {F} wf = mkRel λ {x} w →
    subst (λ m → m ≈[ W (μ-type F) ] _) (sym (subst-ev₁ (sym (⟪⟫-TI wf (μ-type F))) (λ y → refl) x)) (BP.Casts.In≈ (casts δ cs) wf w)

  rel-Out₀ : ∀ {F} (wf : WellFormedFI F) → Rel (cast refl (sym (⟪⟫-TI wf (ν-type F))) (lout {F = lf F})) (M.Out wf)
  rel-Out₀ {F} wf = mkRel λ {x} w →
    subst (λ m → m ≈[ W (⟦ F ⟧TI (ν-type F)) ] _) (sym (subst-ev₂ (sym (⟪⟫-TI wf (ν-type F))) (λ y → refl) x)) (BP.Casts.Out≈ (casts δ cs) wf w)

  -- the Spec's functor's layer, the IR's, the core's code: one cast
  rel-In : ∀ {m} {Δ : KCtx m} (F : Fun m) (w : WFFun Δ F) → Rel (mapT {L} (mp-In F w)) (mapIR (mp-In F w))
  rel-In F w =
    rel-≡ (trans (cast-fuse (sym (⟪⟫-TI (wf-⌊⌋ w) (μ-type (I.eraseF F)))) (cong ⟪_⟫ (sym (⌊⟧T-commute F (μ F)))) lIn)
                 (cong (λ e → cast e refl lIn) (uip _ _)))
          (rel-dom (⌊⟧T-commute F (μ F)) (rel-In₀ (wf-⌊⌋ w)))

  rel-Out : ∀ {m} {Δ : KCtx m} (F : Fun m) (f : G.Finite) (w : WFFun Δ F)
          → Rel (cast refl (sym (layerEq F w (ν F f))) (lout {L} {lf (I.eraseF F)})) (Once.TypeCheck.Table.outIR F f w)
  rel-Out F f w =
    rel-≡ (trans (cast-fuseᶜ (sym (⟪⟫-TI (wf-⌊⌋ w) (ν-type (I.eraseF F)))) (cong ⟪_⟫ (sym (⌊⟧T-commute F (ν F f)))) lout)
                 (cong (λ e → cast refl e lout) (uip _ _)))
          (rel-cod (sym (⌊⟧T-commute F (ν F f))) (rel-Out₀ (wf-⌊⌋ w)))

  -- ★ a structure map, entry for entry
  rel-map : ∀ {m} {A B : Ty m} (mp : Map A B) → Rel (mapT {L} mp) (mapIR mp)
  rel-map mp-id                         = rel-id
  rel-map mp-fst                        = rel-fst
  rel-map mp-snd                        = rel-snd
  rel-map mp-terminal                   = rel-drop
  rel-map mp-inl                        = rel-inl
  rel-map mp-inr                        = rel-inr
  rel-map mp-initial                    = rel-zero
  rel-map (mp-apply A B (G.fin G.pureᶠ)) = rel-apω {π = G.pure}
  rel-map (mp-apply A B (G.fin G.actᶠ))  = rel-cloG G.act _ (rel-∘ (rel-apω {π = G.act}) rel-ρ)
  rel-map (mp-apply A B G.eff)          = rel-cloG G.eff _ (rel-∘ (rel-apω {π = G.eff}) rel-ρ)
  rel-map (mp-In F w)                   = rel-In F w
  rel-map (mp-Out F G.pureᶠ w)          = rel-Out F G.pureᶠ w
  rel-map (mp-Out F G.actᶠ w)           = rel-cloG G.act _ (rel-∘ (rel-Out F G.actᶠ w) rel-ρ)
  rel-map mp-toFloat                    = rel-op i2f-info

  -- the projection, against the IR's map, on related arguments
  pj-W : ∀ {m} {A B : Ty m} {mp : Map A B} (p : IsPj mp) {x x′} → W ⌊ A ⌋ x x′
       → return∞ (pjv p x) ≈[ W ⌊ B ⌋ ] evalᴰ fmt ρ (mapIR mp) x′
  pj-W {mp = mp} p {x} wx = ≈-≈R (≈-sym (mapT-pj p tt x)) (relOf (rel-map mp) wx)

  -- the whole closure, on the whole argument: its relation is the arm's
  armOk-all : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} (f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many π ] B))
            → Goal f → ArmOK f nothing
  armOk-all f rf w = relGOf rf w

  -- a projection: nothing kept, the part itself
  armOk-map : ∀ {m n} {Γ : Ctx m n} {A B : Ty m} {π} {mp : Map A B} (p : IsPj mp)
            → ArmOK (lift-morphism {Γ = Γ} {π = π} mp) (just (arm-map (pjl p)))
  armOk-map {mp = mp} p w = ret≈R (λ {x} {x′} wx → ≈R-≈ (pj-W p wx) (≈-sym ret-bind))

  -- the IR's composite applied: the inner closure, then the outer
  comp-ev : ∀ {π} {A B C : IRTy} (hv : ⟦ B I.⇛[ π ] C ⟧ᴰᴵ) (mv : ⟦ A I.⇛[ π ] B ⟧ᴰᴵ) (a′ : ⟦ A ⟧ᴰᴵ)
          → evalᴰ fmt ρ (M.apply {B} {C} {π} M.∘ M.⟨ M.fst M.∘ M.fst , M.apply {A} {B} {π} M.∘ M.⟨ M.snd M.∘ M.fst , M.snd ⟩ ⟩) ((hv , mv) , a′)
            ≈ (mv a′ >>=∞ hv)
  comp-ev hv mv a′ =
    ≈-trans (>>=-cong (≈-trans (bind-pure ret-bind) (>>=-cong (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (λ _ → ≈-refl))) (λ _ → ≈-refl))
            (≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ _ → ret-bind)))

  -- a closure after a projection: the closure kept, run on the part
  armOk-comp : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A A′ B : Ty m} {π} (h : Expr Γ Ψ (A′ ⇒[ G.mk-kind G.Many π ] B))
               {mp : Map A A′} (p : IsPj mp) → Goal h
             → ArmOK (comp' h (lift-morphism {Γ = Γ} {π = π} mp)) (just (arm-comp h (pjl p)))
  armOk-comp {Γ = Γ} {Ψ} {A} {A′} {B} {π} h {mp} p rh {γ} {γ′} w =
    ≈-≈R (≈-sym bind-return)
      (≈R-≈ (>>=-congR (relGOf (rel-weakU (⊑ᵖ-+ˡ (pu h) (pu (lift-morphism {Γ = Γ} {π = π} mp))) (agree h) (agree (comp' h (lift-morphism {Γ = Γ} {π = π} mp))) q rh) w)
                       (λ {e} {hv} wh → ret≈R (λ {x} {x′} wx →
                          ≈-≈R (≈-sym ret-bind)
                            (≈R-≈ (>>=-congR (pj-W p wx) (λ wy → wh wy))
                                  (≈-sym (≈-trans (comp-ev {π} {⌊ A ⌋} {⌊ A′ ⌋} {⌊ B ⌋} hv _ x′) (>>=-cong ret-bind (λ _ → ≈-refl))))))))
            (≈-sym (≈-trans (>>=-cong (>>=-cong ≈-refl
                                                (λ _ → bind-pure (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} q′ γ′)) ≈-refl)))
                                      (λ _ → ≈-refl))
                            (≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ _ → ret-bind))))))
    where
      q  = ⊑ᵘ-+ˡ Ψ (G.Many *ᵘ SC.zeroUsage)
      q′ = ⊑ᵘ-trans (⊑ᵘ-*Many SC.zeroUsage) (⊑ᵘ-+ʳ Ψ (G.Many *ᵘ SC.zeroUsage))

  -- ★ DISTRIBUTIVITY: the core's one-shot closures against master's curried injections
  dv : ∀ {X A B : IRTy} → ⟦ ⟪ X ⟫ ⊗t (⟪ A ⟫ ⊕t ⟪ B ⟫) ⟧ → ⟦ (⟪ X ⟫ ⊗t ⟪ A ⟫) ⊕t (⟪ X ⟫ ⊗t ⟪ B ⟫) ⟧
  dv (x , inj₁ a) = inj₁ (x , a)
  dv (x , inj₂ b) = inj₂ (x , b)

  dv′ : ∀ {X A B : IRTy} → ⟦ X I.* (A I.+ B) ⟧ᴰᴵ → ⟦ (X I.* A) I.+ (X I.* B) ⟧ᴰᴵ
  dv′ (x , inj₁ a) = inj₁ (x , a)
  dv′ (x , inj₂ b) = inj₂ (x , b)

  dist-pure : ∀ {X A B : IRTy} → Pure δ (dist {L} {One} {⟪ X ⟫} {⟪ A ⟫} {⟪ B ⟫}) (dv {X} {A} {B})
  dist-pure {X} {A} {B} e (x , inj₁ a) = ≈-refl
  dist-pure {X} {A} {B} e (x , inj₂ b) = ≈-refl

  distribute-pure : ∀ {X A B : IRTy} → PureI ρ (distribute {X} {A} {B} am) (dv′ {X} {A} {B})
  distribute-pure (x , inj₁ a) =
    ≈-trans (bind-pure (≈-trans ret-bind ret-bind))
      (≈-trans (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (bind-pure (≈-trans ret-bind ret-bind)))
  distribute-pure (x , inj₂ b) =
    ≈-trans (bind-pure (≈-trans ret-bind ret-bind))
      (≈-trans (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (bind-pure (≈-trans ret-bind ret-bind)))

  rel-dist : ∀ {X A B : IRTy} → Rel (dist {L} {One} {⟪ X ⟫} {⟪ A ⟫} {⟪ B ⟫}) (distribute {X} {A} {B} am)
  rel-dist {X} {A} {B} = rel-pure (dist-pure {X} {A} {B}) (distribute-pure {X} {A} {B}) dW
    where
      dW : ∀ {x x′} → W (X I.* (A I.+ B)) x x′ → W ((X I.* A) I.+ (X I.* B)) (dv {X} {A} {B} x) (dv′ {X} {A} {B} x′)
      dW {_ , inj₁ _} {_ , inj₁ _} (wx , Data.Sum.Relation.Binary.Pointwise.inj₁ wa) = Data.Sum.Relation.Binary.Pointwise.inj₁ (wx , wa)
      dW {_ , inj₂ _} {_ , inj₂ _} (wx , Data.Sum.Relation.Binary.Pointwise.inj₂ wb) = Data.Sum.Relation.Binary.Pointwise.inj₂ (wx , wb)

  -- a case against `case`
  rel-lcase : ∀ {A B C : IRTy} {f : LTm L ⟪ A ⟫ ⟪ C ⟫} {f′ : M.IR A C} {g : LTm L ⟪ B ⟫ ⟪ C ⟫} {g′ : M.IR B C}
            → Rel f f′ → Rel g g′ → Rel (lcase f g) (M.case f′ g′)
  rel-lcase rf rg = mkRel λ { (Data.Sum.Relation.Binary.Pointwise.inj₁ w) → relOf rf w ; (Data.Sum.Relation.Binary.Pointwise.inj₂ w) → relOf rg w }

  -- ★ A CONVERSION, along the subtyping derivation (`coeIR`)
  -- (the argument converted, the closure beside it)
  rel-arg : ∀ {F X X′ : IRTy} {f : LTm L ⟪ X′ ⟫ ⟪ X ⟫} {f′ : M.IR X′ X}
          → Rel f f′ → Rel (lid {A = ⟪ F ⟫} ⊗l f) M.⟨ M.fst {F} {X′} , f′ M.∘ M.snd ⟩
  rel-arg rf = mkRel λ { {Fv , x} {Fv′ , x′} (wF , wx) →
    ≈-≈R ret-bind (≈R-≈ (>>=-congR (relOf rf wx) (λ r → ret≈R (wF , r)))
                        (≈-sym (≈-trans ret-bind (>>=-cong ret-bind (λ _ → ≈-refl))))) }

  -- ★ D497: a coerced arrow's lent body (the closure read) means its owned body (the closure moved in)
  lent≈ : ∀ {g X X′ Y Y′} (f : LTm L X′ X) (h : LTm L Y Y′) (c : ⟦ Fn many g X Y ⟧) (a : ⟦ X′ ⟧)
        → Lᶜ δ (blift h ∘l bev {g = g} ∘l blift f) c a ≈ Lᶜ δ (h ∘l apω {g = g} ∘l (lid ⊗l f)) tt (c , a)
  lent≈ f h c a =
    ≈-sym (≈-blk refl (>>=-cong (≈-trans (bind-assoc (Lᶜ δ f tt a) _ _) (>>=-cong ≈-refl (λ b → ret-bind))) (λ _ → ≈-refl)))

  rel-coeL : ∀ {m} {A B : Ty m} (p : A <: B) → Rel (coeL {L} p) (coeIR p)
  rel-coeL sub-void   = rel-zero
  rel-coeL sub-unit   = rel-id
  rel-coeL sub-int    = rel-id
  rel-coeL sub-float  = rel-id
  -- (D497: the coerced arrow reads the closure it holds; its lent body means the owned one)
  rel-coeL (sub-arr {q = G.Zero} {π = π} {π′ = π′} a b r) =
    rel-cloL π′ _ (λ w wa → relOf (rel-∘ (rel-coeL b) (rel-apω {π = π})) (w , wa))
  rel-coeL (sub-arr {q = G.One}  {π = π} {π′ = π′} a b r) =
    rel-cloL π′ _ (λ {x} w {a₀} wa → ≈-≈R (lent≈ (coeL a) (coeL b) x a₀)
                                      (relOf (rel-∘ (rel-coeL b) (rel-∘ (rel-apω {π = π}) (rel-arg (rel-coeL a)))) (w , wa)))
  rel-coeL (sub-arr {q = G.Many} {π = π} {π′ = π′} a b r) =
    rel-cloL π′ _ (λ {x} w {a₀} wa → ≈-≈R (lent≈ (coeL a) (coeL b) x a₀)
                                      (relOf (rel-∘ (rel-coeL b) (rel-∘ (rel-apω {π = π}) (rel-arg (rel-coeL a)))) (w , wa)))
  rel-coeL (sub-* a b) = mkRel λ { {x , y} {x′ , y′} (wx , wy) →
    ≈R-≈ (>>=-congR (relOf (rel-coeL a) wx) (λ r → >>=-congR (relOf (rel-coeL b) wy) (λ r′ → ret≈R (r , r′))))
         (≈-sym (>>=-cong ret-bind (λ _ → >>=-cong ret-bind (λ _ → ≈-refl)))) }
  rel-coeL (sub-+ a b) = rel-lcase (rel-∘ rel-inl (rel-coeL a)) (rel-∘ rel-inr (rel-coeL b))
  rel-coeL sub-μ      = rel-id
  rel-coeL (sub-ν _)  = rel-id
  rel-coeL sub-var    = rel-id

  rel-coeR : ∀ {m} {Z : IRTy} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p)) {t : LTm L ⟪ Z ⟫ (ty A)} {t′ : M.IR Z ⌊ A ⌋}
           → Rel t t′ → Rel (coeR p d t) (runCoe-dec p d t′)
  rel-coeR p (yes vf) r = rel-cod (erase-eq p vf) r
  rel-coeR p (no _)   r = rel-∘ (rel-coeL p) r


  -- ★ D518: the same over any input relation (a restricted context)

  rel-coeRG : ∀ {m} {X : LTy} {Z : IRTy} {Ri : ⟦ X ⟧ → ⟦ Z ⟧ᴰᴵ → Set} {A B : Ty m} (p : A <: B) (d : Dec (VoidFree p))
                {t : LTm L X (ty A)} {t′ : M.IR Z ⌊ A ⌋}
            → RelG Ri (W ⌊ A ⌋) t t′ → RelG Ri (W ⌊ B ⌋) (coeR p d t) (runCoe-dec p d t′)
  rel-coeRG p (yes vf) r = rel-codG (erase-eq p vf) r
  rel-coeRG p (no _)   r = rel-∘G (rel-coeL p) r

  ok-coerce : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : A <: B) (f : Expr Γ Ψ A) → Goal f → Goal (coerce p f)
  ok-coerce p f rf = rel-coeRG p (voidFree? p) rf
  -- the combinators' distribution (`distribIR`), the same values
  distribIR-pure : ∀ {X A B : IRTy} → PureI ρ (distribIR {X} {A} {B} am) (dv′ {X} {A} {B})
  distribIR-pure (x , inj₁ a) =
    ≈-trans (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (bind-pure (≈-trans ret-bind ret-bind))
  distribIR-pure (x , inj₂ b) =
    ≈-trans (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (bind-pure (≈-trans ret-bind ret-bind))

  ------------------------------------------------------------------------
  -- ★ D481 (B1): WHAT EVALUATES AT ONCE does so in the IR — a value, no
  -- event — so a case combinator's arms may be built in the branch.
  ------------------------------------------------------------------------

  -- a pure IR morphism, its value named (a record: the morphism stays visible)
  record PI {A B : IRTy} (t : M.IR A B) : Set where
    constructor pi
    field
      ival : ⟦ A ⟧ᴰᴵ → ⟦ B ⟧ᴰᴵ
      iprf : PureI ρ t ival
  open PI using (ival; iprf)

  -- a function value whose every application returns at once
  AppNow : ∀ (C : IRTy) → ⟦ C ⟧ᴰᴵ → Set
  AppNow (X I.⇛[ π ] Y) v = ∀ b → Σ ⟦ Y ⟧ᴰᴵ (λ c → v b ≈ return∞ c)
  {-# CATCHALL #-}
  AppNow _ _ = ⊤

  record PF {A C : IRTy} (t : M.IR A C) : Set where
    constructor pf
    field
      fv : ⟦ A ⟧ᴰᴵ → ⟦ C ⟧ᴰᴵ
      fp : PureI ρ t fv
      fn : ∀ a → AppNow C (fv a)
  open PF using (fv; fp; fn)

  pi-id : ∀ {A} → PI (M.id {A})
  pi-id = pi (λ x → x) (λ x → ≈-refl)

  pi-∘ : ∀ {A B C} {f : M.IR B C} {g : M.IR A B} → PI f → PI g → PI (f M.∘ g)
  pi-∘ {f = f} {g = g} (pi u pu) (pi v pg) = pi (λ x → u (v x)) (q-∘ ρ {f = f} {g = g} pu pg)

  pi-pair : ∀ {A B C} {f : M.IR A B} {g : M.IR A C} → PI f → PI g → PI M.⟨ f , g ⟩
  pi-pair {f = f} {g = g} (pi u pu) (pi v pg) = pi (λ x → u x , v x) (q-pair ρ {f = f} {g = g} pu pg)

  pi-fst : ∀ {A B} → PI (M.fst {A} {B})
  pi-fst = pi proj₁ (λ x → ≈-refl)

  pi-snd : ∀ {A B} → PI (M.snd {A} {B})
  pi-snd = pi proj₂ (λ x → ≈-refl)

  pi-term : ∀ {A} → PI (M.terminal {A})
  pi-term = pi (λ _ → tt) (λ x → ≈-refl)

  pi-curry : ∀ {A X Y π} (t : M.IR (A I.* X) Y) → PI (M.curry {π = π} t)
  pi-curry t = pi (λ a b → evalᴰ fmt ρ t (a , b)) (λ x → ≈-refl)

  pi-inl : ∀ {A B} → PI (M.inl {A} {B})
  pi-inl = pi inj₁ (λ x → ≈-refl)

  pi-inr : ∀ {A B} → PI (M.inr {A} {B})
  pi-inr = pi inj₂ (λ x → ≈-refl)

  pi-case : ∀ {A B C} {f : M.IR A C} {g : M.IR B C} → PI f → PI g → PI (M.case f g)
  pi-case (pi u pu) (pi v pg) = pi (λ { (inj₁ a) → u a ; (inj₂ b) → v b }) (λ { (inj₁ a) → pu a ; (inj₂ b) → pg b })

  pi-restrict : ∀ {m n} {Γ : Ctx m n} {Ψ Ψ′ : Usage n} (p : Ψ ⊑ᵘ Ψ′) → PI (restrictEnv {Γ = Γ} am p)
  pi-restrict {Γ = Γ} p = pi (rv {Γ = Γ} p) (restrict-pure ρ am {Γ = Γ} p)

  pi-subst : ∀ {Z X Y : IRTy} (e : X ≡ Y) {t : M.IR Z X} → PI t → PI (subst (M.IR Z) e t)
  pi-subst refl p = p

  -- every conversion is pure
  coe-pure : ∀ {m} {A B : Ty m} (c : A <: B) → PI (coeIR c)
  coe-pure sub-void = pi (λ ()) (λ ())
  coe-pure sub-unit = pi-id
  coe-pure sub-int = pi-id
  coe-pure sub-float = pi-id
  coe-pure (sub-arr {q = G.Zero} a b _) = pi-curry _
  coe-pure (sub-arr {q = G.One} a b _)  = pi-curry _
  coe-pure (sub-arr {q = G.Many} a b _) = pi-curry _
  coe-pure (sub-* a b) = pi-pair (pi-∘ (coe-pure a) pi-fst) (pi-∘ (coe-pure b) pi-snd)
  coe-pure (sub-+ a b) = pi-case (pi-∘ pi-inl (coe-pure a)) (pi-∘ pi-inr (coe-pure b))
  coe-pure sub-μ = pi-id
  coe-pure (sub-ν _) = pi-id
  coe-pure sub-var = pi-id

  coe-I : ∀ {m} {A B : Ty m} {Z : IRTy} (c : A <: B) (d : Dec (VoidFree c)) {t : M.IR Z ⌊ A ⌋} → PI t → PI (runCoe-dec c d t)
  coe-I c (yes vf) p = pi-subst (erase-eq c vf) p
  coe-I c (no _)   p = pi-∘ (coe-pure c) p

  proj-pure : ∀ {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n) → PI (projUsed {Γ = Γ} i)
  proj-pure {Γ = Γ SC.▸ A} Data.Fin.zero    = pi-snd
  proj-pure {Γ = Γ SC.▸ A} (Data.Fin.suc i) = proj-pure {Γ = Γ} i

  -- a function that returns at once, after what returns at once
  pf-∘ : ∀ {A B C} {f : M.IR B C} {g : M.IR A B} → PF f → PI g → PF (f M.∘ g)
  pf-∘ {f = f} {g = g} (pf u pu nu) (pi v pg) = pf (λ x → u (v x)) (q-∘ ρ {f = f} {g = g} pu pg) (λ x → nu (v x))

  pf-closed : ∀ {A C} {f : M.IR I.Unit C} → PF f → PF (f M.∘ M.terminal {A})
  pf-closed {A} {f = f} (pf u pu nu) = pf (λ _ → u tt) (q-∘ ρ {f = f} {g = M.terminal {A}} pu (λ _ → ≈-refl)) (λ _ → nu tt)

  -- ... applied to what returns at once
  app-I : ∀ {A B C : IRTy} {π} {F : M.IR A (B I.⇛[ π ] C)} {X : M.IR A B} → PF F → PI X → PI (M.apply M.∘ M.⟨ F , X ⟩)
  app-I {F = F} {X = X} (pf vF pF nF) (pi vX pX) =
    pi (λ y → proj₁ (nF y (vX y))) (λ y → ≈-trans (bind-pure (q-pair ρ {f = F} {g = X} pF pX y)) (proj₂ (nF y (vX y))))

  -- a closure whose body returns at once
  pf-curry : ∀ {A X Y π} {t : M.IR (A I.* X) Y} → PI t → PF (M.curry {π = π} t)
  pf-curry {t = t} (pi u pu) = pf (λ a b → evalᴰ fmt ρ t (a , b)) (λ x → ≈-refl) (λ a b → u (a , b) , pu (a , b))

  -- ★ D522 (A1): a numeric operation returns at once (a pure primitive, D055: `primV`)
  pi-num : ∀ {m A U k} (h : Has A U) (o : Sym U k) → PI (numIR {m} h o)
  pi-num {A = Th.int}   {k = Th.unary}   h o = pi _ (λ x → ≈-ofBlock refl)
  pi-num {A = Th.int}   {k = Th.binary}  h o = pi _ (λ x → ≈-ofBlock refl)
  pi-num {A = Th.int}   {k = Th.compare} h o = pi _ (λ x → ≈-ofBlock refl)
  pi-num {A = Th.float} {k = Th.unary}   h o = pi _ (λ x → ≈-ofBlock refl)
  pi-num {A = Th.float} {k = Th.binary}  h o = pi _ (λ x → ≈-ofBlock refl)
  pi-num {A = Th.float} {k = Th.compare} h o = pi _ (λ x → ≈-ofBlock refl)

  pf-subst : ∀ {Z X Y : IRTy} (e : X ≡ Y) {t : M.IR Z X} → PF t → PF (subst (M.IR Z) e t)
  pf-subst refl p = p

  -- a case combinator of closures that return at once
  pf-copair : ∀ {Z A B C : IRTy} {π₁ π₂ π₃} {F : M.IR Z (A I.⇛[ π₁ ] C)} {G : M.IR Z (B I.⇛[ π₂ ] C)}
            → PF F → PF G → PF {C = (A I.+ B) I.⇛[ π₃ ] C} (copairIR am M.∘ M.⟨ F , G ⟩)
  pf-copair {F = F} {G = G} (pf u pu nu) (pf v pv nv) =
    pf _ (λ x → bind-pure (q-pair ρ {f = F} {g = G} pu pv x))
       (λ x → λ { (inj₁ a) → proj₁ (nu x a)
                            , ≈-trans (bind-pure (distribIR-pure ((u x , v x) , inj₁ a)))
                                (≈-trans (bind-pure (≈-trans (>>=-cong ret-bind (λ _ → ret-bind)) ret-bind)) (proj₂ (nu x a)))
                ; (inj₂ b) → proj₁ (nv x b)
                            , ≈-trans (bind-pure (distribIR-pure ((u x , v x) , inj₂ b)))
                                (≈-trans (bind-pure (≈-trans (>>=-cong ret-bind (λ _ → ret-bind)) ret-bind)) (proj₂ (nv x b))) })

  -- a fold whose algebra's closure returns at once (`Bridge.IR.FoldNow.cataE`, by the fold's induction)
  pf-cata : ∀ {m} {Δₖ : KCtx m} {F : ST.Fun m} {A : Ty m} {π₁ π₂} {Z : IRTy} (wf : WFFun Δₖ F)
              {G : M.IR Z (⌊ ST.⟦ F ⟧F A ⌋ I.⇛[ π₁ ] ⌊ A ⌋)} → PF G → PF {C = ⌊ ST.μ F ⌋ I.⇛[ π₂ ] ⌊ A ⌋} (cataM {F = F} {A = A} wf am M.∘ G)
  pf-cata {F = F} {A = A} {π₁ = π₁} wf (pf u pu nu) =
    pf _ (λ x → bind-pure (pu x)) (λ x b → cataE ρ (wf-⌊⌋ wf) (subst (λ o → M.IR ((⌊ ST.⟦ F ⟧F A ⌋ I.⇛[ π₁ ] ⌊ A ⌋) I.* o) ⌊ A ⌋) (⌊⟧T-commute F A) (M.apply M.∘ M.⟨ M.fst , M.snd ⟩)) (u x) (algNow ρ (⌊⟧T-commute F A) (u x) (nu x)) b)

  -- ★ plan 0.159 imf-cl: a named definition at a pure arrow from a `Total` type, its reference related
  -- (`RefOK`'s now-part): its value applies at once to every argument
  pf-of : ∀ {m} {A B : Ty m} → Total A → {t : M.IR I.Unit ⌊ A ⇒[ G.mk-kind G.Many G.pure ] B ⌋}
        → Nw.NowR ⌊ A ⇒[ G.mk-kind G.Many G.pure ] B ⌋ (Nw.gr (A ⇒[ G.mk-kind G.Many G.pure ] B)) (evalᴰ fmt ρ t tt) → PF t
  pf-of ta (c , e , nc) = pf (λ _ → c) (λ _ → e) (λ _ b → proj₁ (nc b (NwT.total-now ta b)) , proj₁ (proj₂ (nc b (NwT.total-now ta b))))

  pf-ref : ∀ {m} {A B : Ty m} → Total A → {t : M.IR I.Unit ⌊ A ⇒[ G.mk-kind G.Many G.pure ] B ⌋}
         → Nw.NowT ρ tt (Nw.gr (A ⇒[ G.mk-kind G.Many G.pure ] B)) t → PF t
  pf-ref {A = A} {B} ta n = pf-of {A = A} {B = B} ta (Nw.at n tt tt)


  im-I : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Im e → RO e → PI (elaborate am e)
  imf-I : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} {e : Expr Γ Ψ T} → ImF e → RO e → PF (elaborate am e)
  im-I {Γ = Γ} (im-var i) r = proj-pure {Γ = Γ} i
  im-I (im-lam {q′ = G.Zero} {q = G.Zero}) r = pi-curry _
  im-I (im-lam {q′ = G.Zero} {q = G.One})  r = pi-curry _
  im-I (im-lam {q′ = G.Zero} {q = G.Many}) r = pi-curry _
  im-I (im-lam {q′ = G.One}  {q = G.One})  r = pi-curry _
  im-I (im-lam {q′ = G.One}  {q = G.Many}) r = pi-curry _
  im-I (im-lam {q′ = G.Many} {q = G.Many}) r = pi-curry _
  im-I (im-lam {q′ = G.One}  {q = G.Zero} {p = ()}) r
  im-I (im-lam {q′ = G.Many} {q = G.Zero} {p = ()}) r
  im-I (im-lam {q′ = G.Many} {q = G.One}  {p = ()}) r
  im-I (im-closed p) r = pi-∘ (im-I p r) pi-term
  im-I (im-coe c p) r = coe-I c (voidFree? c) (im-I p r)
  im-I (im-int z) r = pi-∘ (pi _ (λ _ → ≈-refl)) pi-term
  im-I (im-float d) r = pi-∘ (pi _ (λ _ → ≈-refl)) pi-term
  im-I im-unit r = pi-term
  im-I (im-num h o p) r = pi-∘ (pi-num h o) (im-I p r)
  im-I {Γ = Γ} (im-pair {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} pa pb) (ra , rb) =
    pi-pair (pi-∘ (im-I pa ra) (pi-restrict {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ Ψ₂))) (pi-∘ (im-I pb rb) (pi-restrict {Γ = Γ} (⊑ᵘ-+ʳ Ψ₁ Ψ₂)))
  im-I (im-fst p) r = pi-∘ pi-fst (im-I p r)
  im-I (im-snd p) r = pi-∘ pi-snd (im-I p r)
  im-I {Γ = Γ} (im-mfst {Ψ = Ψ} p) (_ , r) = pi-∘ pi-fst (pi-∘ (im-I p r) (pi-restrict {Γ = Γ} (mq Ψ)))
  im-I {Γ = Γ} (im-msnd {Ψ = Ψ} p) (_ , r) = pi-∘ pi-snd (pi-∘ (im-I p r) (pi-restrict {Γ = Γ} (mq Ψ)))
  im-I (im-inl p) r = pi-∘ pi-inl (im-I p r)
  im-I (im-inr p) r = pi-∘ pi-inr (im-I p r)
  im-I {Γ = Γ} (im-app1 {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} f x) (rf , rx) =
    app-I (pf-∘ (imf-I f rf) (pi-restrict {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (G.One *ᵘ Ψ₂))))
          (pi-∘ (im-I x rx) (pi-restrict {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*One Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.One *ᵘ Ψ₂)))))
  im-I {Γ = Γ} (im-appω {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} f x) (rf , rx) =
    app-I (pf-∘ (imf-I f rf) (pi-restrict {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))))
          (pi-∘ (im-I x rx) (pi-restrict {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂)))))
  imf-I (imf-lam {q′ = G.Zero} {q = G.Zero} p) r = pf-curry (pi-∘ (im-I p r) pi-fst)
  imf-I (imf-lam {q′ = G.Zero} {q = G.One} p)  r = pf-curry (pi-∘ (im-I p r) pi-fst)
  imf-I (imf-lam {q′ = G.Zero} {q = G.Many} p) r = pf-curry (pi-∘ (im-I p r) pi-fst)
  imf-I (imf-lam {q′ = G.One}  {q = G.One} p)  r = pf-curry (im-I p r)
  imf-I (imf-lam {q′ = G.One}  {q = G.Many} p) r = pf-curry (im-I p r)
  imf-I (imf-lam {q′ = G.Many} {q = G.Many} p) r = pf-curry (im-I p r)
  imf-I (imf-lam {q′ = G.One}  {q = G.Zero} {p = ()} _) r
  imf-I (imf-lam {q′ = G.Many} {q = G.Zero} {p = ()} _) r
  imf-I (imf-lam {q′ = G.Many} {q = G.One}  {p = ()} _) r
  imf-I (imf-closed p) r = pf-closed (imf-I p r)
  imf-I (imf-coe c vf h p) r = subst (λ d → PF (runCoe-dec c d _)) (sym h) (pf-subst (erase-eq c vf) (imf-I p r))
  imf-I {Γ = Γ} (imf-copair {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} p q) (rp , rq) =
    pf-copair (pf-∘ (imf-I p rp) (pi-restrict {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ Ψ₂))) (pf-∘ (imf-I q rq) (pi-restrict {Γ = Γ} (⊑ᵘ-+ʳ Ψ₁ Ψ₂)))
  imf-I (imf-cl {A = A} {B} (cl-def name) ta) r = pf-closed (pf-ref {A = A} {B = B} ta (proj₂ r))
  imf-I (imf-cl {A = A} {B} (cl-poly name T) ta) r = pf-closed (pf-ref {A = A} {B = B} ta (proj₂ r))
  imf-I (imf-cl (cl-coe name {A′} {B′} p@(sub-arr a b G.⊑-pure) vf h) ta) r =
    subst (λ d → PF (runCoe-dec p d _)) (sym h) (pf-subst (erase-eq p vf) (pf-closed (pf-ref {A = A′} {B = B′} ta (proj₂ r))))
  imf-I (imf-cl (cl-coeC name {A′} {B′} p@(sub-arr a b G.⊑-pure) vf h) ta) r =
    subst (λ d → PF (runCoe-dec p d _)) (sym h) (pf-subst (erase-eq p vf) (pf-closed (pf-ref {A = A′} {B = B′} ta (proj₂ r))))


  -- ★ D495: a path's elaboration returns at once
  pth-I : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Pth e → PI (elaborate am e)
  pth-I {Γ = Γ} (p-var i) = proj-pure {Γ = Γ} i
  pth-I (p-fst d) = pi-∘ pi-fst (pth-I d)
  pth-I (p-snd d) = pi-∘ pi-snd (pth-I d)
  pth-I {Γ = Γ} (p-mfst {Ψ = Ψ} d) = pi-∘ pi-fst (pi-∘ (pth-I d) (pi-restrict {Γ = Γ} (mq Ψ)))
  pth-I {Γ = Γ} (p-msnd {Ψ = Ψ} d) = pi-∘ pi-snd (pi-∘ (pth-I d) (pi-restrict {Γ = Γ} (mq Ψ)))

  -- ★ D522 (A1): a pure read's elaboration returns at once
  faPI : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {x : Expr Γ Ψ A} → FA x → PI (elaborate am x)
  faPI (fa-path px) = pth-I px
  faPI (fa-coe k vf h px) = coe-I k (voidFree? k) (pth-I px)

  foldPF : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (c : FDC f)
         → AlgIm c → RO f → PF (elaborate am f)
  foldPF {m = m} {Γ = Γ} (fdc (fc wf alg n)) q r = pf-closed {A = ⌊ ⟦ Γ ↾ SC.zeroUsage ⟧ᶜ ⌋} (pf-cata wf (pf-∘ (imf-I q r) (pi-restrict {Γ = SC.∅ {m}} (⊑ᵘ-*Many []))))
  foldPF {Γ = Γ} (fdc-coe c vf h (fc {at = a} wf alg n)) q r =
    subst (λ d → PF (runCoe-dec c d (elaborate am (closed {Γ = Γ} (cata {at = a} wf alg))))) (sym h)
          (pf-subst (erase-eq c vf) (foldPF {Γ = Γ} (fdc (fc {at = a} wf alg n)) q r))

  rdPI : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Rd e) → PRd d → RO e → PI (elaborate am e)
  rdPI (rd-path d) pr-path r = pth-I d
  rdPI (rd-int z) pr-int r = pi-∘ (pi _ (λ _ → ≈-refl)) pi-term
  rdPI (rd-float d) pr-float r = pi-∘ (pi _ (λ _ → ≈-refl)) pi-term
  rdPI (rd-num h o d) (pr-num p) r = pi-∘ (pi-num h o) (rdPI d p r)
  rdPI {Γ = Γ} (rd-pair {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} da db) (pr-pair pa pb) (ra , rb) =
    pi-pair (pi-∘ (rdPI da pa ra) (pi-restrict {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ Ψ₂))) (pi-∘ (rdPI db pb rb) (pi-restrict {Γ = Γ} (⊑ᵘ-+ʳ Ψ₁ Ψ₂)))
  rdPI (rd-coe c d) (pr-coe p) r = coe-I c (voidFree? c) (rdPI d p r)
  rdPI {Γ = Γ} (rd-fold {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} c a) (pr-fold q) (rf , rx) =
    app-I (pf-∘ (foldPF c q rf) (pi-restrict {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))))
          (pi-∘ (faPI a) (pi-restrict {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂)))))

  ------------------------------------------------------------------------
  -- ★ D519: THE CLAUSES THAT MEET THE CONTEXT, through the interface's laws
  -- (`Bridge.Expr.ContextLaws.Laws`) only.
  ------------------------------------------------------------------------

  -- the sum's distribution over a context, any context relation
  rel-distG : ∀ {X : LTy} {Y A B : IRTy} {R : ⟦ X ⟧ → ⟦ Y ⟧ᴰᴵ → Set}
            → RelG (λ c c′ → R (fst c) (proj₁ c′) × W (A I.+ B) (snd c) (proj₂ c′))
                   (Data.Sum.Relation.Binary.Pointwise.Pointwise (λ u u′ → R (fst u) (proj₁ u′) × W A (snd u) (proj₂ u′))
                                                                  (λ u u′ → R (fst u) (proj₁ u′) × W B (snd u) (proj₂ u′)))
                   (dist {L} {One} {X} {⟪ A ⟫} {⟪ B ⟫}) (distribute {Y} {A} {B} am)
  rel-distG {X} {Y} {A} {B} {R} = mkRelG dW
    where
      dW : ∀ {c c′} → (R (fst c) (proj₁ c′) × W (A I.+ B) (snd c) (proj₂ c′))
         → Lᶜ δ (dist {L} {One} {X} {⟪ A ⟫} {⟪ B ⟫}) tt c
           ≈[ Data.Sum.Relation.Binary.Pointwise.Pointwise (λ u u′ → R (fst u) (proj₁ u′) × W A (snd u) (proj₂ u′))
                                                          (λ u u′ → R (fst u) (proj₁ u′) × W B (snd u) (proj₂ u′)) ]
             evalᴰ fmt ρ (distribute {Y} {A} {B} am) c′
      dW {_ , inj₁ a} {y′ , inj₁ a′} (wx , Data.Sum.Relation.Binary.Pointwise.inj₁ wa) =
        ≈R-≈ (ret≈R (Data.Sum.Relation.Binary.Pointwise.inj₁ (wx , wa))) (≈-sym (distribute-pure (y′ , inj₁ a′)))
      dW {_ , inj₂ b} {y′ , inj₂ b′} (wx , Data.Sum.Relation.Binary.Pointwise.inj₂ wb) =
        ≈R-≈ (ret≈R (Data.Sum.Relation.Binary.Pointwise.inj₂ (wx , wb))) (≈-sym (distribute-pure (y′ , inj₂ b′)))

  -- a case against `case`, any input relations
  rel-lcaseG : ∀ {X Y Z : LTy} {A B C : IRTy} {R₁ : ⟦ X ⟧ → ⟦ A ⟧ᴰᴵ → Set} {R₂ : ⟦ Y ⟧ → ⟦ B ⟧ᴰᴵ → Set} {Ro : ⟦ Z ⟧ → ⟦ C ⟧ᴰᴵ → Set}
                 {f : LTm L X Z} {f′ : M.IR A C} {g : LTm L Y Z} {g′ : M.IR B C}
             → RelG R₁ Ro f f′ → RelG R₂ Ro g g′
             → RelG (Data.Sum.Relation.Binary.Pointwise.Pointwise R₁ R₂) Ro (lcase f g) (M.case f′ g′)
  rel-lcaseG rf rg = mkRelG λ { (Data.Sum.Relation.Binary.Pointwise.inj₁ w) → relGOf rf w
                              ; (Data.Sum.Relation.Binary.Pointwise.inj₂ w) → relGOf rg w }

  -- a term beside a value it passes on, the term over a restricted context
  rel-sideU : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} {a : Agree P Ψ} {A B : IRTy}
                {t : LTm L (Co⁺ Γ P) ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B}
            → RelU a t t′ → RelG (WPA a A) (W (B I.* A)) (t ⊗l lid {A = ⟪ A ⟫}) M.⟨ t′ M.∘ M.fst {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {A} , M.snd {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {A} ⟩
  rel-sideU r = mkRelG λ { {x , u} {x′ , u′} (w , wu) →
    ≈-≈R (>>=-cong ≈-refl (λ _ → ret-bind))
      (≈R-≈ (>>=-congR (relGOf r w) (λ r′ → ret≈R (r′ , wu))) (≈-sym (>>=-cong ret-bind (λ _ → ret-bind)))) }

  -- ★ A LENT READ means its expression, by induction on the read
  read-coe : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ : Usage n} {aΦ : Agree Φ Σᵘ} {p : Ψ ⊑ᵘ Σᵘ} {A B : Ty m}
               (c : A <: B) (dc : Dec (VoidFree c)) {r : Tm L (Co⁺ Γ Φ) One (ty A)} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⌊ A ⌋}
           → ReadU aΦ p r t′ → ReadU aΦ p (coeRd c dc r) (runCoe-dec c dc t′)
  read-coe {Γ = Γ} {Φ} {Σᵘ} {Ψ} {aΦ} {p} c (yes vf) rr = read-cast {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ = Ψ} {aΦ = aΦ} {p = p} (erase-eq c vf) rr
  read-coe {Γ = Γ} {Φ} {Σᵘ} {Ψ} {aΦ} {p} {A} {B} c (no _) {r} {t′} rr = read-lift {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ = Ψ} {aΦ = aΦ} {p = p} {f = coeL c} {f′ = coeIR c} {r = r} {t′ = t′} (rel-coeL c) rr

  Lq-ok : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (e : Expr Γ Ψ A)
        → Refs (λ _ _ → ⊤) RefOK RefOK e → Goal e

  -- ★ D522 (c): a cast of the input means the term on the value moved back
  castIn′ : ∀ {E X Y B : LTy} (q : Y ≡ X) (t : Tm L E X B) (e : ⟦ E ⟧) (y : ⟦ Y ⟧)
          → Lᶜ δ (cast {L} {E} (sym q) refl t) e y ≡ Lᶜ δ t e (subst ⟦_⟧ q y)
  castIn′ refl t e y = refl

  -- ★ D522 (c): the fold read in place over a node means the owned fold's closure,
  -- built from the algebra's closure, applied to it (`Core.LentFold.Meaning.bcata≈`: no `Kμ`,
  -- the algebra cast to the shape, `subst-coh`)
  foldCore : ∀ {m} {F : ST.Fun m} {Δₖ : KCtx m} {A : Ty m} {at : SrcPath} (wf : WFFun Δₖ F) (n : NoMu (lf (I.eraseF F)))
               (P : PUse {m} SC.∅) (X : LTm L (Co⁺ SC.∅ P) (Fn many act (ty (ST.⟦ F ⟧F A)) (ty A)))
               (γ : Blk (lcata (lf (I.eraseF F)) {at = at} owns (cast {L} (layerEq F wf A) refl (bev {g = act} {ty (ST.⟦ F ⟧F A)} {ty A}))))
               (v : Mu (lf (I.eraseF F)))
           → Lᶜ δ (lul ∘l (drop ⊗l lid)
                   ∘l lend (lcata (lf (I.eraseF F)) {at = at} (borrows refl)
                              (bsnd (cast {L} (sym (shapeL n (ty A))) refl (cast {L} (layerEq F wf A) refl (bev {g = act} {ty (ST.⟦ F ⟧F A)} {ty A})))))
                   ∘l ρl⁻ ∘l blift (atEmpty rs P X)) v tt
             ≈ (Lᶜ δ (atEmpty rs P (llamω (lcata (lf (I.eraseF F)) {at = at} owns (cast {L} (layerEq F wf A) refl (bev {g = act} {ty (ST.⟦ F ⟧F A)} {ty A}))) γ ∘l X)) tt tt
                >>=∞ λ cl → Lᶜ δ (apω {E = One} {g = act} {ty (ST.μ F)} {ty A}) tt (cl , v))
  foldCore {F = F} {A = A} {at = a₀} wf n [] X γ v =
    ≈-trans (bind-assoc _ _ _)
      (≈-trans (bind-assoc _ _ _)
        (≈-trans (bind-assoc _ _ _)
          (≈-trans (>>=-cong ≈-refl (λ x → ≈-trans ret-bind (body x)))
            (≈-trans (>>=-cong ≈-refl (λ x → bcata≈ δ F′ n (algo x) _ (h x) v))
              (≈-sym (≈-trans (bind-assoc _ _ _)
                              (>>=-cong ≈-refl (λ x → ≈-trans ret-bind (≈-sym (blk-coh δ γ x v))))))))))
    where
      F′ = lf (I.eraseF F)
      algO = cast {L} (layerEq F wf A) refl (bev {g = act} {ty (ST.⟦ F ⟧F A)} {ty A})
      algo : ⟦ Fn many act (ty (ST.⟦ F ⟧F A)) (ty A) ⟧ → FS F′ ⟦ ty A ⟧ → T∞ ⟦ ty A ⟧
      algo x z = Lᶜ δ algO x (coh⁻¹ F′ (ty A) z)
      h : ∀ x w y → Lᶜ δ (cast {L} (sym (shapeL n (ty A))) refl algO) x (coh⁻¹ (shapeF F′) (ty A) y) ≡ algo x (toFS n y)
      h x w y = trans (castIn′ (shapeL n (ty A)) algO x (coh⁻¹ (shapeF F′) (ty A) y)) (cong (Lᶜ δ algO x) (subst-coh n (ty A) y))
      FnT = Fn many act (ty (ST.⟦ F ⟧F A)) (ty A)
      K : ∀ (x : ⟦ FnT ⟧) (r : ⟦ ty A ⟧) → (Lᶜ δ (drop {A = FnT} {E = μt F′} ⊗l lid {A = ty A} {E = μt F′}) v (x , r) >>=∞ Lᶜ δ (lul {A = ty A} {E = μt F′}) v) ≈ return∞ r
      K x r = ≈-trans (>>=-cong (≈-trans ret-bind ret-bind) (λ _ → ≈-refl)) ret-bind
      body : ∀ x → (fmap∞ (x ,_) (Lᶜ δ (lcata F′ {at = a₀} (borrows refl) (bsnd (cast {L} (sym (shapeL n (ty A))) refl algO))) (v , x) tt)
                    >>=∞ λ y → Lᶜ δ (drop {A = FnT} {E = μt F′} ⊗l lid {A = ty A} {E = μt F′}) v y >>=∞ Lᶜ δ (lul {A = ty A} {E = μt F′}) v)
                   ≈ Lᶜ δ (lcata F′ {at = a₀} (borrows refl) (bsnd (cast {L} (sym (shapeL n (ty A))) refl algO))) (v , x) tt
      body x = ≈-trans (bind-assoc _ _ _) (≈-trans (>>=-cong ≈-refl (λ r → ≈-trans ret-bind (K x r))) bind-return)

  -- ★ D522 (c): a linked fold's closure, at the empty context, against its elaboration
  -- after the application's restriction
  closedK : ∀ {m n} {Γ : Ctx m n} {Ψ₂ : Usage n} {F : ST.Fun m} {Δₖ : KCtx m} {A : Ty m} {at : SrcPath} (wf : WFFun Δₖ F)
              (alg : Expr SC.∅ [] (ST.⟦ F ⟧F A ⇒[ G.mk-kind G.Many G.pure ] A)) → Goal (cata {at = at} wf alg)
          → ∀ z → Lᶜ δ (atEmpty rs (pu alg) (Lq rs (cata {at = at} wf alg))) tt tt
                  ≈[ W (⌊ ST.μ F ⌋ I.⇛[ G.pure ] ⌊ A ⌋) ] evalᴰ fmt ρ (elaborate am (closed {Γ = Γ} (cata {at = at} wf alg)) M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ SC.zeroUsage (G.Many *ᵘ Ψ₂))) z
  closedK {Γ = Γ} {Ψ₂ = Ψ₂} wf alg g z =
    ≈R-≈ (relGOf (closedU (pu alg) (PU.agree-*Many (agree alg)) g) {tt} {tt} tt)
         (≈-sym (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} (⊑ᵘ-+ˡ SC.zeroUsage (G.Many *ᵘ Ψ₂)) z)) ret-bind))

  -- a void-free coercion from a type to itself is the identity (UIP on `IRTy`)
  coeId : ∀ {m} {Y : IRTy} {X : Ty m} (c : X <: X) (vf : VoidFree c) → voidFree? c ≡ yes vf → (t′ : M.IR Y ⌊ X ⌋) → runCoe-dec c (voidFree? c) t′ ≡ t′
  coeId c vf h t′ = trans (cong (λ d → runCoe-dec c d t′) h)
                          (cong (λ q → subst (M.IR _) q t′) (Decidable⇒UIP.≡-irrelevant _≟IRTy_ (erase-eq c vf) refl))

  -- a returned value's relation, read off the two returns
  retR⁻ : ∀ {X Y} {R : X → Y → Set} {x : X} {y : Y} → return∞ x ≈[ R ] return∞ y → R x y
  retR⁻ q = case blockR q of λ { (≈retR r) → r }

  -- ★ plan 0.159 (rd-call): a reference's closure related gives its label's call related (`rel-cloD`
  -- backwards: the closure's body is the call after dropping the empty environment, `curry (Call ∘ snd)`)
  rel-callRef : ∀ {m} {A B : Ty m} (name : String)
              → Rel (refL rs (A ⇒[ G.mk-kind G.Many G.pure ] B) (bare name)) (refIR (A ⇒[ G.mk-kind G.Many G.pure ] B) (bare name))
              → Rel (callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure))) (M.Call {⌊ A ⌋} {⌊ B ⌋} (bare name))
  rel-callRef {A = A} {B} name r = mkRel λ {a} {a′} wa →
    ≈-≈R (≈-sym (bind-pure (bind-pure (≈-trans ret-bind ret-bind))))
         (≈-≈R (blk-coh δ (k-∘ (k-callM (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ act)) (Once.LinCore.Bridge.IR.PassSyntax.k-dropl fmt {E = One} {A = One})) tt (tt , a)) (≈R-≈ (retR⁻ (relOf r {tt} {tt} tt) wa) ret-bind))

  -- the reference's function value: it returns at once, whatever the environment, a value meaning the call
  refFv : ∀ {m} (A B : Ty m) (name : String) → ⟦ ⌊ A ⌋ I.⇛[ G.pure ] ⌊ B ⌋ ⟧ᴰᴵ
  refFv A B name b = evalᴰ fmt ρ (M.Call {⌊ A ⌋} {⌊ B ⌋} (bare name) M.∘ M.snd {I.Unit}) (tt , b)

  refFv-at : ∀ {m n} {Γ : Ctx m n} {Ψ Ψ′ : Usage n} {A B : Ty m} (name : String) (q : Ψ ⊑ᵘ Ψ′)
           → ∀ z → evalᴰ fmt ρ ((refIR (A ⇒[ G.mk-kind G.Many G.pure ] B) (bare name) M.∘ M.terminal {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋}) M.∘ restrictEnv {Γ = Γ} am q) z
                   ≈ return∞ (refFv A B name)
  refFv-at {Γ = Γ} name q z = ≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} q z)) ret-bind

  refFv-call : ∀ {m} (A B : Ty m) (name : String) → ∀ b → refFv A B name b ≈ evalᴰ fmt ρ (M.Call {⌊ A ⌋} {⌊ B ⌋} (bare name)) b
  refFv-call A B name b = ret-bind

  read-ok : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {Σᵘ : Usage n} {A : Ty m} {e : Expr Γ Ψ A}
              (d : Rd e) (q : pu e ⊑ᵖ Φ) (aΦ : Agree Φ Σᵘ) (p : Ψ ⊑ᵘ Σᵘ) → RO e → ReadU aΦ p (Rt rs {Γ = Γ} d q) (elaborate am e)
  read-ok (rd-path d) q aΦ p r = read-path d q aΦ p
  read-ok (rd-int z) q aΦ p r w = ≈R-≈ (ret≈R refl) (≈-sym ret-bind)
  read-ok (rd-float z) q aΦ p r w = ≈R-≈ (ret≈R refl) (≈-sym ret-bind)
  read-ok {Γ = Γ} {Ψ} {Φ} {Σᵘ} (rd-num h o {e = e} d) q aΦ p r = read-lift {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ = Ψ} {aΦ = aΦ} {p = p} {f = numL h o} {f′ = numIR h o} {r = Rt rs d q} {t′ = elaborate am e} (rel-num h o) (read-ok d q aΦ p r)
  read-ok {Γ = Γ} {Ψ} {Φ} {Σᵘ} (rd-coe c d) q aΦ p r = read-coe {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ = Ψ} {aΦ = aΦ} {p = p} c (voidFree? c) (read-ok d q aΦ p r)
  read-ok {Γ = Γ} (rd-pair {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {a = a} {b = b} da db) q aΦ p (ra , rb) =
    read-pair {Γ = Γ} {aΦ = aΦ} p {r₁ = Rt rs da (PU.⊑ᵖ-trans (⊑ᵖ-+ˡ (pu a) (pu b)) q)} {a′ = elaborate am a} {r₂ = Rt rs db (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu a) (pu b)) q)} {b′ = elaborate am b} (read-ok da (PU.⊑ᵖ-trans (⊑ᵖ-+ˡ (pu a) (pu b)) q) aΦ (⊑ᵘ-trans (⊑ᵘ-+ˡ Ψ₁ Ψ₂) p) ra)
                        (read-ok db (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu a) (pu b)) q) aΦ (⊑ᵘ-trans (⊑ᵘ-+ʳ Ψ₁ Ψ₂) p) rb)
  -- ★ plan 0.159 (rd-call): a definition called on a read: the call after the read (`read-callG`), the
  -- reference's relation giving the call's (`rel-callRef`)
  read-ok {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (rd-call {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B = B} {f = f} {x = x} (cl-def name) d) q aΦ p (rf , rx) =
    read-callG {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {aΦ = aΦ} {X = ⌊ A ⌋} {Y = ⌊ B ⌋} {X′ = ⌊ A ⌋} {Y′ = ⌊ B ⌋} refl p (refIR (A ⇒[ G.mk-kind G.Many G.pure ] B) (bare name) M.∘ M.terminal) (refFv A B name) {r = Rt rs {Γ = Γ} d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)} {Xe = elaborate am x}
               (rel-callRef {A = A} {B = B} name (proj₁ rf)) (refFv-at {Γ = Γ} {A = A} {B = B} name (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))) (refFv-call A B name)
               (read-ok d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) aΦ (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) rx)
  read-ok {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (rd-call {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B = B} {f = f} {x = x} (cl-poly name T) d) q aΦ p (rf , rx) =
    read-callG {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {aΦ = aΦ} {X = ⌊ A ⌋} {Y = ⌊ B ⌋} {X′ = ⌊ A ⌋} {Y′ = ⌊ B ⌋} refl p (refIR (A ⇒[ G.mk-kind G.Many G.pure ] B) (bare name) M.∘ M.terminal) (refFv A B name) {r = Rt rs {Γ = Γ} d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)} {Xe = elaborate am x}
               (rel-callRef {A = A} {B = B} name (proj₁ rf)) (refFv-at {Γ = Γ} {A = A} {B = B} name (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))) (refFv-call A B name)
               (read-ok d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) aΦ (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) rx)
  read-ok {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (rd-call {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B = B} {f = f} {x = x} (cl-coe name {A′} {B′} c@(sub-arr a b G.⊑-pure) vf h) d) q aΦ p (rf , rx) =
    subst (λ dd → ReadU aΦ p (Rt rs {Γ = Γ} (rd-call (cl-coe name c vf h) d) q)
                    (M.apply M.∘ M.⟨ runCoe-dec c dd (refIR (A′ ⇒[ G.mk-kind G.Many G.pure ] B′) (bare name) M.∘ M.terminal) M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))
                                  , elaborate am x M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) ⟩))
          (sym h)
          (read-callG {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {aΦ = aΦ} {X = ⌊ A ⌋} {Y = ⌊ B ⌋} {X′ = ⌊ A′ ⌋} {Y′ = ⌊ B′ ⌋} (erase-eq c vf) p (refIR (A′ ⇒[ G.mk-kind G.Many G.pure ] B′) (bare name) M.∘ M.terminal) (refFv A′ B′ name) {r = Rt rs {Γ = Γ} d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)} {Xe = elaborate am x}
                      (rel-callRef {A = A′} {B = B′} name (proj₁ rf)) (refFv-at {Γ = Γ} {A = A′} {B = B′} name (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))) (refFv-call A′ B′ name)
                      (read-ok d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) aΦ (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) rx))
  read-ok {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (rd-call {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B = B} {f = f} {x = x} (cl-coeC name {A′} {B′} c@(sub-arr a b G.⊑-pure) vf h) d) q aΦ p (rf , rx) =
    subst (λ dd → ReadU aΦ p (Rt rs {Γ = Γ} (rd-call (cl-coeC name c vf h) d) q)
                    (M.apply M.∘ M.⟨ runCoe-dec c dd (refIR (A′ ⇒[ G.mk-kind G.Many G.pure ] B′) (bare name) M.∘ M.terminal) M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))
                                  , elaborate am x M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) ⟩))
          (sym h)
          (read-callG {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {aΦ = aΦ} {X = ⌊ A ⌋} {Y = ⌊ B ⌋} {X′ = ⌊ A′ ⌋} {Y′ = ⌊ B′ ⌋} (erase-eq c vf) p (refIR (A′ ⇒[ G.mk-kind G.Many G.pure ] B′) (bare name) M.∘ M.terminal) (refFv A′ B′ name) {r = Rt rs {Γ = Γ} d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)} {Xe = elaborate am x}
                      (rel-callRef {A = A′} {B = B′} name (proj₁ rf)) (refFv-at {Γ = Γ} {A = A′} {B = B′} name (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))) (refFv-call A′ B′ name)
                      (read-ok d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) aΦ (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) rx))
  read-ok {Γ = Γ} (rd-app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {f = f} {x = x} pth d) q aΦ p (rf , rx) =
    read-app pth x (pthS {L = L} pth (PU.⊑ᵖ-trans (⊑ᵖ-+ˡ (pu f) (pu x)) q)) aΦ p {r = Rt rs d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)}
             (read-ok d (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q) aΦ (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) rx)
  -- ★ D522 (c): the fold read in place means the fold's closure applied to the path's end; the
  -- checker's coercions from a type to itself, on the function or the argument, are the identity (`coeId`)
  read-ok {Γ = Γ} (rd-fold {Ψ₂ = Ψ₂} {f = f} {x = x} (fdc (fc {F = F} {A = A} {at = a} wf alg n)) (fa-path px)) q aΦ p (ra , rx) =
    read-closed f x x px refl (pthS {L = L} px (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) aΦ p (foldRd rs (fc {at = a} wf alg n))
                {K = atEmpty rs (pu alg) (Lq rs (cata {at = a} wf alg))}
                (closedK {Γ = Γ} {Ψ₂ = Ψ₂} wf alg (Lq-ok (cata {at = a} wf alg) ra))
                (λ v → foldCore wf n (pu alg) (Lq rs alg) _ v)
  read-ok {Γ = Γ} (rd-fold {Ψ₂ = Ψ₂} {f = f} {x = x} (fdc (fc {F = F} {A = A} {at = a} wf alg n)) (fa-coe {x = x′} k vf h px)) q aΦ p (ra , rx) =
    read-closed f x x′ px (coeId k vf h (elaborate am x′)) (pthS {L = L} px (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) aΦ p (foldRd rs (fc {at = a} wf alg n))
                {K = atEmpty rs (pu alg) (Lq rs (cata {at = a} wf alg))}
                (closedK {Γ = Γ} {Ψ₂ = Ψ₂} wf alg (Lq-ok (cata {at = a} wf alg) ra))
                (λ v → foldCore wf n (pu alg) (Lq rs alg) _ v)
  read-ok {Γ = Γ} (rd-fold {Ψ₂ = Ψ₂} {f = f} {x = x} (fdc-coe cf vff hf (fc {F = F} {A = A} {at = a} wf alg n)) (fa-path px)) q aΦ p (ra , rx) =
    read-closed f x x px refl (pthS {L = L} px (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) aΦ p (foldRd rs (fc {at = a} wf alg n))
                {K = atEmpty rs (pu alg) (Lq rs (cata {at = a} wf alg))}
                (λ z → subst (λ T′ → Lᶜ δ (atEmpty rs (pu alg) (Lq rs (cata {at = a} wf alg))) tt tt
                                     ≈[ W (⌊ ST.μ F ⌋ I.⇛[ G.pure ] ⌊ A ⌋) ] evalᴰ fmt ρ (T′ M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ SC.zeroUsage (G.Many *ᵘ Ψ₂))) z)
                             (sym (coeId cf vff hf (elaborate am (closed {Γ = Γ} (cata {at = a} wf alg)))))
                             (closedK {Γ = Γ} {Ψ₂ = Ψ₂} wf alg (Lq-ok (cata {at = a} wf alg) ra) z))
                (λ v → foldCore wf n (pu alg) (Lq rs alg) _ v)
  read-ok {Γ = Γ} (rd-fold {Ψ₂ = Ψ₂} {f = f} {x = x} (fdc-coe cf vff hf (fc {F = F} {A = A} {at = a} wf alg n)) (fa-coe {x = x′} k vf h px)) q aΦ p (ra , rx) =
    read-closed f x x′ px (coeId k vf h (elaborate am x′)) (pthS {L = L} px (PU.⊑ᵖ-trans (⊑ᵖ-+ʳ (pu f) (pu x)) q)) aΦ p (foldRd rs (fc {at = a} wf alg n))
                {K = atEmpty rs (pu alg) (Lq rs (cata {at = a} wf alg))}
                (λ z → subst (λ T′ → Lᶜ δ (atEmpty rs (pu alg) (Lq rs (cata {at = a} wf alg))) tt tt
                                     ≈[ W (⌊ ST.μ F ⌋ I.⇛[ G.pure ] ⌊ A ⌋) ] evalᴰ fmt ρ (T′ M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ SC.zeroUsage (G.Many *ᵘ Ψ₂))) z)
                             (sym (coeId cf vff hf (elaborate am (closed {Γ = Γ} (cata {at = a} wf alg)))))
                             (closedK {Γ = Γ} {Ψ₂ = Ψ₂} wf alg (Lq-ok (cata {at = a} wf alg) ra) z))
                (λ v → foldCore wf n (pu alg) (Lq rs alg) _ v)

  -- ★ the case's scrutinee and the arms' share: split off, or read in place
  rel-scrutCase : ∀ {m n} {Γ : Ctx m n} {Ψs Φᵘ : Usage n} {Φ : PUse Γ} {S : Ty m} (s : Expr Γ Ψs S) (md : Maybe (Rd s))
                    (aΦ : Agree Φ Φᵘ) → Goal s → RO s
                → RelG (WP (PU.agree-+ (agree s) aΦ)) (λ c c′ → WP aΦ (fst c) (proj₁ c′) × W ⌊ S ⌋ (snd c) (proj₂ c′))
                       (scrutL rs {Γ = Γ} {Φ = Φ} s md)
                       M.⟨ restrictEnv {Γ = Γ} am (⊑ᵘ-+ʳ Ψs Φᵘ) , elaborate am s M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψs Φᵘ) ⟩
  rel-scrutCase {Γ = Γ} {Ψs} {Φᵘ} {Φ} s nothing aΦ rs′ rr =
    rel-swapSplitU Γ (pu s) Φ (PU.agree-+ (agree s) aΦ) (agree s) aΦ (⊑ᵘ-+ˡ Ψs Φᵘ) (⊑ᵘ-+ʳ Ψs Φᵘ) rs′
  rel-scrutCase {Γ = Γ} {Ψs} {Φᵘ} {Φ} s (just d) aΦ rs′ rr =
    rel-lentG (⊑ᵖ-+ʳ (pu s) Φ) aΦ (PU.agree-+ (agree s) aΦ) (⊑ᵘ-+ʳ Ψs Φᵘ) (⊑ᵘ-+ˡ Ψs Φᵘ) {r = Rt rs d (⊑ᵖ-+ˡ (pu s) Φ)} {t′ = elaborate am s}
              (read-ok d (⊑ᵖ-+ˡ (pu s) Φ) (PU.agree-+ (agree s) aΦ) (⊑ᵘ-+ˡ Ψs Φᵘ) rr)

  -- ★ an application's argument and the function's share: split off, or read in place
  rel-scrutA : ∀ {m n} {Γ : Ctx m n} {Φᵘ Ψs : Usage n} {Φ : PUse Γ} {S : Ty m} (s : Expr Γ Ψs S) (md : Maybe (Rd s))
                 (aΦ : Agree Φ Φᵘ) → Goal s → RO s
             → RelG (WP (PU.agree-+ aΦ (PU.agree-*Many (agree s)))) (λ c c′ → WP aΦ (fst c) (proj₁ c′) × W ⌊ S ⌋ (snd c) (proj₂ c′))
                    (scrutA rs {Γ = Γ} {Φ = Φ} s md)
                    M.⟨ M.id M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Φᵘ (G.Many *ᵘ Ψs))
                      , elaborate am s M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψs) (⊑ᵘ-+ʳ Φᵘ (G.Many *ᵘ Ψs))) ⟩
  rel-scrutA {Γ = Γ} {Φᵘ} {Ψs} {Φ} s nothing aΦ rs′ rr =
    rel-pairUR Γ Φ (pu s) (PU.agree-+ aΦ (PU.agree-*Many (agree s))) aΦ (agree s)
               (⊑ᵘ-+ˡ Φᵘ (G.Many *ᵘ Ψs)) (⊑ᵘ-trans (⊑ᵘ-*Many Ψs) (⊑ᵘ-+ʳ Φᵘ (G.Many *ᵘ Ψs))) (rel-ctxU aΦ) rs′
  rel-scrutA {Γ = Γ} {Φᵘ} {Ψs} {Φ} s (just d) aΦ rs′ rr =
    rel-≈ʳG (rel-lentG (⊑ᵖ-+ˡ Φ (pu s)) aΦ aS (⊑ᵘ-+ˡ Φᵘ (G.Many *ᵘ Ψs)) q₂ {r = Rt rs d (⊑ᵖ-+ʳ Φ (pu s))} {t′ = elaborate am s} (read-ok d (⊑ᵖ-+ʳ Φ (pu s)) aS q₂ rr))
            (λ y′ → >>=-cong (≈-sym bind-return) (λ _ → ≈-refl))
    where
      aS = PU.agree-+ aΦ (PU.agree-*Many (agree s))
      q₂ = ⊑ᵘ-trans (⊑ᵘ-*Many Ψs) (⊑ᵘ-+ʳ Φᵘ (G.Many *ᵘ Ψs))

  -- ★ the branch against the IR's eager copairing: the arms return at once,
  -- so building both first and choosing after is choosing first and building one
  rel-appB : ∀ {m n} {Γ : Ctx m n} {Ψf Ψg Ψx : Usage n} {A B C : Ty m}
               (f : Expr Γ Ψf (A ⇒[ G.mk-kind G.Many G.pure ] C)) (g : Expr Γ Ψg (B ⇒[ G.mk-kind G.Many G.pure ] C))
               (x : Expr Γ Ψx (A + B)) (i : Im f) (j : Im g)
           → Goal f → Goal g → RO f → RO g → Goal x → RO x
           → RelU (agree (app {q = G.Many} (copair' f g) x)) (appL rs {Γ = Γ} (copair' f g) x (just (cp i j))) (elaborate am (app (copair' f g) x))
  rel-appB {Γ = Γ} {Ψf} {Ψg} {Ψx} {A} {B} {C} f g x i j rf rg rrf rrg rx rrx =
    rel-≈ʳG (rel-∘GG (rel-lcaseG (rel-∘G (rel-apω {π = G.pure}) (rel-sideWU (⊑ᵖ-+ˡ (pu f) (pu g)) (agree f) aFG pl rf))
                                 (rel-∘G (rel-apω {π = G.pure}) (rel-sideWU (⊑ᵖ-+ʳ (pu f) (pu g)) (agree g) aFG pr rg)))
                     (rel-∘GG rel-distG (rel-scrutA {Γ = Γ} {Φ = pu f +ᵖ pu g} x (rdw? x) aFG rx rrx)))
            eq
    where
      aFG = PU.agree-+ (agree f) (agree g)
      pl = ⊑ᵘ-+ˡ Ψf Ψg
      pr = ⊑ᵘ-+ʳ Ψf Ψg
      q₁ = ⊑ᵘ-+ˡ (Ψf +ᵘ Ψg) (G.Many *ᵘ Ψx)
      q₂ = ⊑ᵘ-trans (⊑ᵘ-*Many Ψx) (⊑ᵘ-+ʳ (Ψf +ᵘ Ψg) (G.Many *ᵘ Ψx))
      Fe = elaborate am f
      Ge = elaborate am g
      Xe = elaborate am x
      PFl = pi-∘ (im-I i rrf) (pi-restrict {Γ = Γ} pl)
      PGr = pi-∘ (im-I j rrg) (pi-restrict {Γ = Γ} pr)
      A1 = M.apply M.∘ M.⟨ (Fe M.∘ restrictEnv {Γ = Γ} am pl) M.∘ M.fst , M.snd ⟩
      A2 = M.apply M.∘ M.⟨ (Ge M.∘ restrictEnv {Γ = Γ} am pr) M.∘ M.fst , M.snd ⟩
      B1 : M.IR (((⌊ A ⌋ I.⇛[ G.pure ] ⌊ C ⌋) I.* (⌊ B ⌋ I.⇛[ G.pure ] ⌊ C ⌋)) I.* ⌊ A ⌋) ⌊ C ⌋
      B1 = M.apply M.∘ M.⟨ M.fst M.∘ M.fst , M.snd ⟩
      B2 : M.IR (((⌊ A ⌋ I.⇛[ G.pure ] ⌊ C ⌋) I.* (⌊ B ⌋ I.⇛[ G.pure ] ⌊ C ⌋)) I.* ⌊ B ⌋) ⌊ C ⌋
      B2 = M.apply M.∘ M.⟨ M.snd M.∘ M.fst , M.snd ⟩
      FnA = ⌊ A ⌋ I.⇛[ G.pure ] ⌊ C ⌋
      FnB = ⌊ B ⌋ I.⇛[ G.pure ] ⌊ C ⌋
      Cx₀ = ⌊ ⟦ Γ ↾ (Ψf +ᵘ Ψg) ⟧ᶜ ⌋
      PA1 : PI {Cx₀ I.* ⌊ A ⌋} {FnA I.* ⌊ A ⌋} M.⟨ (Fe M.∘ restrictEnv {Γ = Γ} am pl) M.∘ M.fst , M.snd ⟩
      PA1 = pi-pair (pi-∘ PFl pi-fst) pi-snd
      PA2 : PI {Cx₀ I.* ⌊ B ⌋} {FnB I.* ⌊ B ⌋} M.⟨ (Ge M.∘ restrictEnv {Γ = Γ} am pr) M.∘ M.fst , M.snd ⟩
      PA2 = pi-pair (pi-∘ PGr pi-fst) pi-snd
      PB1 : PI {(FnA I.* FnB) I.* ⌊ A ⌋} {FnA I.* ⌊ A ⌋} M.⟨ M.fst M.∘ M.fst , M.snd ⟩
      PB1 = pi-pair (pi-∘ pi-fst pi-fst) pi-snd
      PB2 : PI {(FnA I.* FnB) I.* ⌊ B ⌋} {FnB I.* ⌊ B ⌋} M.⟨ M.snd M.∘ M.fst , M.snd ⟩
      PB2 = pi-pair (pi-∘ pi-snd pi-fst) pi-snd

      -- one branch's two runs: the arm built after the choice, or chosen among two built
      arm : ∀ (r : ⟦ ⌊ ⟦ Γ ↾ (Ψf +ᵘ Ψg) ⟧ᶜ ⌋ ⟧ᴰᴵ) (c : ⟦ ⌊ A ⌋ I.+ ⌊ B ⌋ ⟧ᴰᴵ)
          → (evalᴰ fmt ρ (distribute am) (r , c) >>=∞ evalᴰ fmt ρ (M.case A1 A2))
            ≈ (evalᴰ fmt ρ (distribIR am) ((ival PFl r , ival PGr r) , c) >>=∞ evalᴰ fmt ρ (M.case B1 B2))
      arm r (inj₁ a) =
        ≈-trans (bind-pure (distribute-pure (r , inj₁ a)))
          (≈-trans (bind-pure {k = λ p → proj₁ p (proj₂ p)} (iprf PA1 (r , a)))
            (≈-sym (≈-trans (bind-pure (distribIR-pure ((ival PFl r , ival PGr r) , inj₁ a)))
                            (bind-pure {k = λ p → proj₁ p (proj₂ p)} (iprf PB1 ((ival PFl r , ival PGr r) , a))))))
      arm r (inj₂ b) =
        ≈-trans (bind-pure (distribute-pure (r , inj₂ b)))
          (≈-trans (bind-pure {k = λ p → proj₁ p (proj₂ p)} (iprf PA2 (r , b)))
            (≈-sym (≈-trans (bind-pure (distribIR-pure ((ival PFl r , ival PGr r) , inj₂ b)))
                            (bind-pure {k = λ p → proj₁ p (proj₂ p)} (iprf PB2 ((ival PFl r , ival PGr r) , b))))))

      eq : ∀ y → evalᴰ fmt ρ (M.case A1 A2 M.∘ (distribute am M.∘ M.⟨ M.id M.∘ restrictEnv {Γ = Γ} am q₁ , Xe M.∘ restrictEnv {Γ = Γ} am q₂ ⟩)) y
                 ≈ evalᴰ fmt ρ (elaborate am (app {q = G.Many} (copair' f g) x)) y
      eq y =
        ≈-trans (>>=-cong (>>=-cong (bind-pure (iprf (pi-∘ pi-id (pi-restrict {Γ = Γ} q₁)) y)) (λ _ → ≈-refl)) (λ _ → ≈-refl))
          (≈-trans (bind-assoc _ _ _) (≈-trans (bind-assoc (evalᴰ fmt ρ (Xe M.∘ restrictEnv {Γ = Γ} am q₂) y) _ _)
            (≈-trans (>>=-cong ≈-refl (λ c → ≈-trans ret-bind (arm (rv {Γ = Γ} q₁ y) c)))
              (≈-sym (≈-trans (>>=-cong (bind-pure (iprf (pi-∘ (pi-∘ (pi-curry {π = G.pure} (M.case B1 B2 M.∘ distribIR am)) (pi-pair PFl PGr)) (pi-restrict {Γ = Γ} q₁)) y))
                                        (λ _ → ≈-refl))
                        (≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ _ → ret-bind))))))))

  -- ★ AN APPLICATION, the context split by parts between the function and the argument
  appS-U : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
             (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
         → Goal f → Goal x → RelU (agree (app {q = G.Many} f x)) (appS rs {Γ = Γ} f x) (elaborate am (app {q = G.Many} f x))
  appS-U {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} f x rf rx =
    rel-∘G (rel-apω {π = G.pure} {⌊ A ⌋} {⌊ B ⌋})
      (rel-pairU Γ (pu f) (pu x) (agree (app {q = G.Many} f x)) (agree f) (agree x)
                 (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂)) (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) rf rx)

  ≡→≈ : ∀ {X : Set} {m m′ : T∞ X} → m ≡ m′ → m ≈ m′
  ≡→≈ refl = ≈-refl

  -- ★ D522 (β): a pair bound, then its parts used
  bindPair : ∀ {X Y Z : Set} (M : T∞ X) (N : T∞ Y) (k : X × Y → T∞ Z)
           → ((M >>=∞ λ x → fmap∞ (x ,_) N) >>=∞ k) ≈ (M >>=∞ λ x → N >>=∞ λ y → k (x , y))
  bindPair M N k = ≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ x → ≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ y → ret-bind))))

  -- ★ D522 (β): a lambda's closure applied means its body on the captures and the argument — the
  -- closure of an owned body (`clo`), its captures from a term (`cap`, a linked lambda's: none)
  -- or the context's share itself
  βcloC : ∀ {Cin C₁ C₂ X A B} (b : LTm L (X ⊗t A) B) (β : Blk b) (cap : LTm L C₁ X) (t : LTm L C₂ A) (sp : LTm L Cin (C₁ ⊗t C₂)) c
        → Lᶜ δ (b ∘l (cap ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((clo {E = One} G.pure b β ∘l cap) ⊗l t) ∘l sp) tt c
  βcloC {X = X} {A} {B} b β cap t sp c =
    ≈-trans (bind-assoc _ _ _) (≈-trans (>>=-cong ≈-refl (λ { (c1 , c2) → inner c1 c2 })) (≈-sym (bind-assoc _ _ _)))
    where
      inner : ∀ c1 c2 → (Lᶜ δ (cap ⊗l t) tt (c1 , c2) >>=∞ Lᶜ δ b tt)
                        ≈ (Lᶜ δ ((clo {E = One} G.pure b β ∘l cap) ⊗l t) tt (c1 , c2) >>=∞ Lᶜ δ (apω {E = One} {g = act} {A} {B}) tt)
      inner c1 c2 = ≈-trans (bindPair (Lᶜ δ cap tt c1) (Lᶜ δ t tt c2) (Lᶜ δ b tt))
                     (≈-sym (≈-trans (bindPair (Lᶜ δ cap tt c1 >>=∞ Lᶜ δ (clo {E = One} G.pure b β) tt) (Lᶜ δ t tt c2) (Lᶜ δ (apω {E = One} {g = act} {A} {B}) tt))
                              (≈-trans (bind-assoc _ _ _)
                                (>>=-cong ≈-refl (λ x → ≈-trans ret-bind (>>=-cong ≈-refl (λ a → ≈-sym (blk-coh δ β tt (x , a)))))))))

  βcloB : ∀ {Cin C₂ X A B} (b : LTm L (X ⊗t A) B) (β : Blk b) (t : LTm L C₂ A) (sp : LTm L Cin (X ⊗t C₂)) c
        → Lᶜ δ (b ∘l (lid ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((clo {E = One} G.pure b β) ⊗l t) ∘l sp) tt c
  βcloB {X = X} {A} {B} b β t sp c =
    ≈-trans (bind-assoc _ _ _) (≈-trans (>>=-cong ≈-refl (λ { (c1 , c2) → inner c1 c2 })) (≈-sym (bind-assoc _ _ _)))
    where
      inner : ∀ c1 c2 → (Lᶜ δ (lid {A = X} ⊗l t) tt (c1 , c2) >>=∞ Lᶜ δ b tt)
                        ≈ (Lᶜ δ ((clo {E = One} G.pure b β) ⊗l t) tt (c1 , c2) >>=∞ Lᶜ δ (apω {E = One} {g = act} {A} {B}) tt)
      inner c1 c2 = ≈-trans (≈-trans (bindPair (return∞ c1) (Lᶜ δ t tt c2) (Lᶜ δ b tt)) ret-bind)
                     (≈-sym (≈-trans (≈-trans (bindPair (Lᶜ δ (clo {E = One} G.pure b β) tt c1) (Lᶜ δ t tt c2) (Lᶜ δ (apω {E = One} {g = act} {A} {B}) tt)) ret-bind)
                              (>>=-cong ≈-refl (λ a → ≈-sym (blk-coh δ β tt (c1 , a))))))

  -- the read body (`readClo`): the captures lent to it, freed after
  orJ : ∀ {X A B} {R : Set} (b : LTm L (X ⊗t A) B) (d : R) (rt : R → Tm L (X ⊗t A) One B) x a
      → Lᶜ δ (orBody rs b (just d) rt) tt (x , a) ≈ Lᶜ δ (readB rs (rt d)) x a
  orJ b d rt x a =
    ≈-trans (bind-assoc _ _ _)
      (≈-trans (bind-assoc _ _ _)
        (≈-trans (>>=-cong ≈-refl (λ y → ≈-trans ret-bind (≈-trans (>>=-cong (≈-trans ret-bind ret-bind) (λ _ → ≈-refl)) ret-bind)))
                 bind-return))

  βreadC : ∀ {Cin C₁ C₂ X A B} (r : Tm L (X ⊗t A) One B) (ρ : Blk r) (b : LTm L (X ⊗t A) B) {R : Set} (d : R) (rt : R → Tm L (X ⊗t A) One B)
             → rt d ≡ r → ∀ (cap : LTm L C₁ X) (t : LTm L C₂ A) (sp : LTm L Cin (C₁ ⊗t C₂)) c
         → Lᶜ δ (orBody rs b (just d) rt ∘l (cap ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((readClo rs G.pure r ρ ∘l cap) ⊗l t) ∘l sp) tt c
  βreadC {X = X} {A} {B} r ρ b d rt refl cap t sp c =
    ≈-trans (bind-assoc _ _ _) (≈-trans (>>=-cong ≈-refl (λ { (c1 , c2) → inner c1 c2 })) (≈-sym (bind-assoc _ _ _)))
    where
      inner : ∀ c1 c2 → (Lᶜ δ (cap ⊗l t) tt (c1 , c2) >>=∞ Lᶜ δ (orBody rs b (just d) rt) tt)
                        ≈ (Lᶜ δ ((readClo rs G.pure r ρ ∘l cap) ⊗l t) tt (c1 , c2) >>=∞ Lᶜ δ (apω {E = One} {g = act} {A} {B}) tt)
      inner c1 c2 = ≈-trans (bindPair (Lᶜ δ cap tt c1) (Lᶜ δ t tt c2) (Lᶜ δ (orBody rs b (just d) rt) tt))
                     (≈-trans (>>=-cong ≈-refl (λ x → >>=-cong ≈-refl (λ a → orJ b d rt x a)))
                     (≈-sym (≈-trans (bindPair (Lᶜ δ cap tt c1 >>=∞ Lᶜ δ (readClo rs G.pure r ρ) tt) (Lᶜ δ t tt c2) (Lᶜ δ (apω {E = One} {g = act} {A} {B}) tt))
                              (≈-trans (bind-assoc _ _ _)
                                (>>=-cong ≈-refl (λ x → ≈-trans ret-bind (>>=-cong ≈-refl (λ a →
                                  ≈-sym (blk-coh δ (k-∘ (k-∘ k-lul (k-⊗ k-drop k-id)) (k-∘ (k-lend ρ) k-ρ⁻)) x a)))))))))

  βreadB : ∀ {Cin C₂ X A B} (r : Tm L (X ⊗t A) One B) (ρ : Blk r) (b : LTm L (X ⊗t A) B) {R : Set} (d : R) (rt : R → Tm L (X ⊗t A) One B)
             → rt d ≡ r → ∀ (t : LTm L C₂ A) (sp : LTm L Cin (X ⊗t C₂)) c
         → Lᶜ δ (orBody rs b (just d) rt ∘l (lid ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((readClo rs G.pure r ρ) ⊗l t) ∘l sp) tt c
  βreadB {X = X} {A} {B} r ρ b d rt refl t sp c =
    ≈-trans (bind-assoc _ _ _) (≈-trans (>>=-cong ≈-refl (λ { (c1 , c2) → inner c1 c2 })) (≈-sym (bind-assoc _ _ _)))
    where
      inner : ∀ c1 c2 → (Lᶜ δ (lid {A = X} ⊗l t) tt (c1 , c2) >>=∞ Lᶜ δ (orBody rs b (just d) rt) tt)
                        ≈ (Lᶜ δ ((readClo rs G.pure r ρ) ⊗l t) tt (c1 , c2) >>=∞ Lᶜ δ (apω {E = One} {g = act} {A} {B}) tt)
      inner c1 c2 = ≈-trans (≈-trans (bindPair (return∞ c1) (Lᶜ δ t tt c2) (Lᶜ δ (orBody rs b (just d) rt) tt)) ret-bind)
                     (≈-trans (>>=-cong ≈-refl (λ a → orJ b d rt c1 a))
                     (≈-sym (≈-trans (≈-trans (bindPair (Lᶜ δ (readClo rs G.pure r ρ) tt c1) (Lᶜ δ t tt c2) (Lᶜ δ (apω {E = One} {g = act} {A} {B}) tt)) ret-bind)
                              (>>=-cong ≈-refl (λ a → ≈-sym (blk-coh δ (k-∘ (k-∘ k-lul (k-⊗ k-drop k-id)) (k-∘ (k-lend ρ) k-ρ⁻)) c1 a))))))

  -- a `lamOr` lambda: by the body it chose
  βOrC : ∀ {Cin C₁ C₂ X A B} {R : Set} (b : LTm L (X ⊗t A) B) (β : Blk b) (md : Maybe R) (rt : R → Tm L (X ⊗t A) One B) (kt : ∀ d → Blk (rt d))
           (cap : LTm L C₁ X) (t : LTm L C₂ A) (sp : LTm L Cin (C₁ ⊗t C₂)) c
       → Lᶜ δ (orBody rs b md rt ∘l (cap ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((lamOr rs G.pure b β md rt kt ∘l cap) ⊗l t) ∘l sp) tt c
  βOrC b β nothing  rt kt cap t sp c = βcloC b β cap t sp c
  βOrC b β (just d) rt kt cap t sp c = βreadC (rt d) (kt d) b d rt refl cap t sp c

  βOrB : ∀ {Cin C₂ X A B} {R : Set} (b : LTm L (X ⊗t A) B) (β : Blk b) (md : Maybe R) (rt : R → Tm L (X ⊗t A) One B) (kt : ∀ d → Blk (rt d))
           (t : LTm L C₂ A) (sp : LTm L Cin (X ⊗t C₂)) c
       → Lᶜ δ (orBody rs b md rt ∘l (lid ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((lamOr rs G.pure b β md rt kt) ⊗l t) ∘l sp) tt c
  βOrB b β nothing  rt kt t sp c = βcloB b β t sp c
  βOrB b β (just d) rt kt t sp c = βreadB (rt d) (kt d) b d rt refl t sp c

  -- a linked lambda (no captures: the empty context's use is empty)
  closedβ : ∀ {m Cin C₁ C₂ A B} (P : PUse {m} SC.∅) {lb : LTm L (Co⁺ SC.∅ P ⊗t A) B} {K : LTm L (Co⁺ SC.∅ P) (Fn many act A B)}
              (t : LTm L C₂ A) (sp : LTm L Cin (C₁ ⊗t C₂)) c
          → (∀ (cap : LTm L C₁ (Co⁺ SC.∅ P)) {Cin′} (sp′ : LTm L Cin′ (C₁ ⊗t C₂)) c′ → Lᶜ δ (lb ∘l (cap ⊗l t) ∘l sp′) tt c′ ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((K ∘l cap) ⊗l t) ∘l sp′) tt c′)
          → Lᶜ δ (atEmpty⊗ rs P lb ∘l (drop ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((atEmpty rs P K ∘l drop) ⊗l t) ∘l sp) tt c
  closedβ [] t sp c h = h drop sp c

  -- ★ D522 (β): by the lambda's binder, its body and its closure as `Lq` builds them
  βLC : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {Cin C₁ C₂}
          (l : BL f) (cap : LTm L C₁ (Co⁺ Γ (pu f))) (t : LTm L C₂ (ty A)) (sp : LTm L Cin (C₁ ⊗t C₂)) c
      → Lᶜ δ (lamB rs l ∘l (cap ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l ((Lq rs f ∘l cap) ⊗l t) ∘l sp) tt c
  βLC {Γ = Γ} l@(bl-lam {q' = G.Zero} p e) cap t sp c = βcloC (lamB rs {Γ = Γ} l) (k-lamB rs {Γ = Γ} l) cap t sp c
  βLC (bl-lam {q' = G.One} p e)  cap t sp c = βOrC _ _ (rdl? (tlP (pu e)) e) _ _ cap t sp c
  βLC (bl-lam {q' = G.Many} p e) cap t sp c = βOrC _ _ (rdl? (tlP (pu e)) e) _ _ cap t sp c

  βLB : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} {Cin C₂}
          (l : BL f) (t : LTm L C₂ (ty A)) (sp : LTm L Cin (Co⁺ Γ (pu f) ⊗t C₂)) c
      → Lᶜ δ (lamB rs l ∘l (lid ⊗l t) ∘l sp) tt c ≈ Lᶜ δ (apω {E = One} {g = act} ∘l (Lq rs f ⊗l t) ∘l sp) tt c
  βLB {Γ = Γ} l@(bl-lam {q' = G.Zero} p e) t sp c = βcloB (lamB rs {Γ = Γ} l) (k-lamB rs {Γ = Γ} l) t sp c
  βLB (bl-lam {q' = G.One} p e)  t sp c = βOrB _ _ (rdl? (tlP (pu e)) e) _ _ t sp c
  βLB (bl-lam {q' = G.Many} p e) t sp c = βOrB _ _ (rdl? (tlP (pu e)) e) _ _ t sp c

  -- ★ D522: a label called directly means its reference's closure applied: both sides
  -- reassociate to the split, then the argument, then the label's call (`ret-bind` past the
  -- reference's closure, its owned call, `blk-coh` its block back to `callM ∘ dropl`)
  directGen : ∀ {Cin C₁ C₂ X Y} (r : Maybe (Σ ℕ λ l → L ∋[ l ] sg once act One X Y)) (t : LTm L C₂ X)
                (sp : LTm L Cin (C₁ ⊗t C₂)) c
            → Lᶜ δ (callM r ∘l lul ∘l (drop {A = C₁} {E = One} ⊗l t) ∘l sp) tt c
              ≈ Lᶜ δ (apω {E = One} {g = act} ∘l
                       ((llamωᶜ {E = One} (callM r ∘l Once.LinCore.Bridge.IR.PassSyntax.dropl fmt {E = One} {A = One})
                                (k-∘ (k-callM r) (Once.LinCore.Bridge.IR.PassSyntax.k-dropl fmt {E = One} {A = One})) ∘l drop {A = C₁} {E = One})
                        ⊗l t) ∘l sp) tt c
  directGen {C₁ = C₁} {C₂} {X} {Y} r t sp c =
    ≈-trans (≈-trans (bind-assoc _ _ _) (bind-assoc _ _ _))
      (≈-trans (>>=-cong ≈-refl (λ p → inner p)) (≈-sym (bind-assoc _ _ _)))
    where
      CM : ⟦ X ⟧ → T∞ ⟦ Y ⟧
      CM w = Lᶜ δ (callM r) tt w
      Tx : ⟦ C₂ ⟧ → T∞ ⟦ X ⟧
      Tx cx = Lᶜ δ t tt cx
      refC = llamωᶜ {E = One} (callM r ∘l Once.LinCore.Bridge.IR.PassSyntax.dropl fmt {E = One} {A = One})
                   (k-∘ (k-callM r) (Once.LinCore.Bridge.IR.PassSyntax.k-dropl fmt {E = One} {A = One}))
      lhs : ∀ (cf : ⟦ C₁ ⟧) cx
          → (Lᶜ δ (drop {A = C₁} {E = One} ⊗l t) tt (cf , cx) >>=∞ λ y → Lᶜ δ (lul {A = X} {E = One}) tt y >>=∞ CM) ≈ (Tx cx >>=∞ CM)
      lhs cf cx = ≈-trans (>>=-cong ret-bind (λ _ → ≈-refl))
                    (≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ w → ≈-trans ret-bind ret-bind)))
      rhs : ∀ (cf : ⟦ C₁ ⟧) cx
          → (Lᶜ δ ((refC ∘l drop {A = C₁} {E = One}) ⊗l t) tt (cf , cx) >>=∞ Lᶜ δ (apω {E = One} {g = act} {X} {Y}) tt) ≈ (Tx cx >>=∞ CM)
      rhs cf cx = ≈-trans (>>=-cong (≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) ret-bind) (λ _ → ≈-refl))
                    (≈-trans (bind-assoc _ _ _)
                      (>>=-cong ≈-refl (λ w → ≈-trans ret-bind
                        (≈-trans (≈-sym (blk-coh δ (k-∘ (k-callM r) (Once.LinCore.Bridge.IR.PassSyntax.k-dropl fmt {E = One} {A = One})) tt (tt , w)))
                                 (≈-trans (>>=-cong (≈-trans (>>=-cong (≈-trans ret-bind ret-bind) (λ _ → ≈-refl)) ret-bind) (λ _ → ≈-refl)) ret-bind)))))
      inner : ∀ (p : ⟦ C₁ ⟧ × ⟦ C₂ ⟧)
            → (Lᶜ δ (drop {A = C₁} {E = One} ⊗l t) tt p >>=∞ λ y → Lᶜ δ (lul {A = X} {E = One}) tt y >>=∞ CM)
              ≈ (Lᶜ δ ((refC ∘l drop {A = C₁} {E = One}) ⊗l t) tt p >>=∞ Lᶜ δ (apω {E = One} {g = act} {X} {Y}) tt)
      inner (cf , cx) = ≈-trans (lhs cf cx) (≈-sym (rhs cf cx))

  -- ★ D522: the same through the coercion a reference is used at: its cast's equation (an arrow
  -- at `act`: the definition's arrow is at `act` too, `eff` cannot be cast to it)
  directGenC : ∀ {Cin C₁ C₂ X′ Y′} name {m} {A′ B′ : Ty m} (π′ : G.Purity)
                 (e : ty (A′ ⇒[ G.mk-kind G.Many π′ ] B′) ≡ Fn many act X′ Y′) (t : LTm L C₂ X′)
                 (sp : LTm L Cin (C₁ ⊗t C₂)) c
             → Lᶜ δ (fnCast e (callM (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ (grade π′))) ∘l lul ∘l (drop {A = C₁} {E = One} ⊗l t) ∘l sp) tt c
               ≈ Lᶜ δ (apω {E = One} {g = act} ∘l (cast refl e (refL rs (A′ ⇒[ G.mk-kind G.Many π′ ] B′) (bare name) ∘l drop {A = C₁} {E = One}) ⊗l t) ∘l sp) tt c
  directGenC name {A′ = A′} {B′ = B′} (G.fin φ) refl t sp c = directGen (rs (bare name) ⌊ A′ ⌋ ⌊ B′ ⌋ act) t sp c
  directGenC name G.eff () t sp c

  -- ★ D495: a function off a path, its argument read in place first, against the
  -- IR's function-then-argument: the function's elaboration returns at once
  rel-appR : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
               (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A) (mp : Maybe (Pth f)) (md : Maybe (Rd x))
           → Goal f → Goal x → RO x → RelU (agree (app {q = G.Many} f x)) (appR rs {Γ = Γ} f x mp md) (elaborate am (app {q = G.Many} f x))
  rel-appR {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} f x (just p) (just d) rf rx rrx =
    rel-≈ʳG (rel-∘G (rel-apω {π = G.pure} {⌊ A ⌋} {⌊ B ⌋}) (rel-∘GG {Rm = WPA (agree f) ⌊ A ⌋} (rel-sideU {Γ = Γ} {P = pu f} {Ψ = Ψ₁} {a = agree f} {A = ⌊ A ⌋} {B = ⌊ A ⌋ I.⇛[ G.pure ] ⌊ B ⌋} rf) (rel-scrutA {Γ = Γ} {Φ = pu f} x (just d) (agree f) rx rrx))) eq
    where
      q₁ = ⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂)
      q₂ = ⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))
      Fe = elaborate am f
      Xe = elaborate am x
      PFp = pth-I p
      N = λ y → evalᴰ fmt ρ (Xe M.∘ restrictEnv {Γ = Γ} am q₂) y >>=∞ λ w → evalᴰ fmt ρ (M.apply {⌊ A ⌋} {⌊ B ⌋} {G.pure}) (ival PFp (rv {Γ = Γ} q₁ y) , w)
      lhs : ∀ y → evalᴰ fmt ρ (M.apply {⌊ A ⌋} {⌊ B ⌋} {G.pure} M.∘ (M.⟨ Fe M.∘ M.fst {⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋} {⌊ A ⌋} , M.snd ⟩ M.∘ M.⟨ M.id M.∘ restrictEnv {Γ = Γ} am q₁ , Xe M.∘ restrictEnv {Γ = Γ} am q₂ ⟩)) y ≈ N y
      lhs y =
        ≈-trans (>>=-cong (>>=-cong (bind-pure (iprf (pi-∘ pi-id (pi-restrict {Γ = Γ} q₁)) y)) (λ _ → ≈-refl)) (λ _ → ≈-refl))
          (≈-trans (bind-assoc _ _ _) (≈-trans (bind-assoc (evalᴰ fmt ρ (Xe M.∘ restrictEnv {Γ = Γ} am q₂) y) _ _)
            (>>=-cong ≈-refl (λ w → ≈-trans ret-bind
               (≈-trans (>>=-cong (bind-pure (iprf (pi-∘ PFp (pi-fst {⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋} {⌊ A ⌋})) (rv {Γ = Γ} q₁ y , w))) (λ _ → ≈-refl))
                 (≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) ret-bind))))))
      rhs : ∀ y → evalᴰ fmt ρ (elaborate am (app {q = G.Many} f x)) y ≈ N y
      rhs y =
        ≈-trans (>>=-cong (bind-pure (iprf (pi-∘ PFp (pi-restrict {Γ = Γ} q₁)) y)) (λ _ → ≈-refl))
          (≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ _ → ret-bind)))
      eq : ∀ y → _ ≈ _
      eq y = ≈-trans (lhs y) (≈-sym (rhs y))
  rel-appR {Γ = Γ} {Ψ₁} {Ψ₂} f x (just p) nothing rf rx rrx = appS-U f x rf rx
  rel-appR {Γ = Γ} {Ψ₁} {Ψ₂} f x nothing md rf rx rrx  = appS-U f x rf rx

  -- ★ A PAIR: split by parts, or its first component read in place
  rel-pairLq : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} (a : Expr Γ Ψ₁ A) (b : Expr Γ Ψ₂ B) (md : Maybe (PairRd a b))
             → Goal a → RO a → Goal b → RO b → RelU (agree (pair a b)) (pairL rs {Γ = Γ} a b md) (elaborate am (pair a b))
  rel-pairLq {Γ = Γ} {Ψ₁} {Ψ₂} a b nothing ra rra rb rrb =
    rel-pairU Γ (pu a) (pu b) (agree (pair a b)) (agree a) (agree b) (⊑ᵘ-+ˡ Ψ₁ Ψ₂) (⊑ᵘ-+ʳ Ψ₁ Ψ₂) ra rb
  rel-pairLq {Γ = Γ} {Ψ₁} {Ψ₂} a b (just (pr-fst d)) ra rra rb rrb =
    rel-pairLU (⊑ᵖ-+ʳ (pu a) (pu b)) (agree b) (agree (pair a b)) (⊑ᵘ-+ˡ Ψ₁ Ψ₂) (⊑ᵘ-+ʳ Ψ₁ Ψ₂)
               {r = Rt rs d (⊑ᵖ-+ˡ (pu a) (pu b))} {a′ = elaborate am a} {t = Lq rs b} {b′ = elaborate am b}
               (read-ok d (⊑ᵖ-+ˡ (pu a) (pu b)) (agree (pair a b)) (⊑ᵘ-+ˡ Ψ₁ Ψ₂) rra) rb
  -- ★ D522 (A1): the second component read in place first (it returns at once: `rdPI`)
  rel-pairLq {Γ = Γ} {Ψ₁} {Ψ₂} a b (just (pr-snd d p)) ra rra rb rrb =
    rel-pairRU (⊑ᵖ-+ˡ (pu a) (pu b)) (agree a) (agree (pair a b)) (⊑ᵘ-+ˡ Ψ₁ Ψ₂) (⊑ᵘ-+ʳ Ψ₁ Ψ₂)
               {t = Lq rs a} {a′ = elaborate am a} {r = Rt rs d (⊑ᵖ-+ʳ (pu a) (pu b))} {b′ = elaborate am b}
               ra (read-ok d (⊑ᵖ-+ʳ (pu a) (pu b)) (agree (pair a b)) (⊑ᵘ-+ʳ Ψ₁ Ψ₂) rrb) (iprf (rdPI d p rrb))

  -- ★ A CASE: the scrutinee's share split off (or read), the arms' share distributed,
  -- each arm on its share and the bound value cut to the parts it reaches
  ok-case : ∀ {m n} {Γ : Ctx m n} {Ψs Ψₗ Ψᵣ : Usage n} {qℓ qr : G.Quantity} {A B C : Ty m}
              (s : Expr Γ Ψs (A + B)) (l : Expr (Γ SC.▸ A) (qℓ ∷ Ψₗ) C) (r : Expr (Γ SC.▸ B) (qr ∷ Ψᵣ) C)
            → Goal s → RO s → Goal l → Goal r → Goal (case' s l r)
  ok-case {Γ = Γ} {Ψs} {Ψₗ} {Ψᵣ} {qℓ} {qr} {A} {B} s l r rs′ rrs rl rr =
    rel-∘GG (rel-lcaseG (rel-∘GG rl (rel-∘GG (bindArm-U (pu l) (agree l)) (weakArm-U (⊑ᵖ-+ˡ Tl Tr) (PU.agree-tl (agree l)) aΦ (⊑ᵘ-⊔ˡ Ψₗ Ψᵣ))))
                        (rel-∘GG rr (rel-∘GG (bindArm-U (pu r) (agree r)) (weakArm-U (⊑ᵖ-+ʳ Tl Tr) (PU.agree-tl (agree r)) aΦ (⊑ᵘ-⊔ʳ Ψₗ Ψᵣ)))))
            (rel-∘GG rel-distG (rel-scrutCase {Γ = Γ} {Φ = Tl +ᵖ Tr} s (rdw? s) aΦ rs′ rrs))
    where
      Tl = tlP (pu l)
      Tr = tlP (pu r)
      aΦ = PU.agree-⊔ (PU.agree-tl (agree l)) (PU.agree-tl (agree r))

  ok-copair : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B C : Ty m} {π}
                (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many π ] C)) (g : Expr Γ Ψ₂ (B ⇒[ G.mk-kind G.Many π ] C))
              → Goal f → Goal g → Goal (copair' f g)
  ok-copair {Γ = Γ} {Ψ₁} {Ψ₂} {A} {B} {C} {π = π} f g rf rg =
    rel-∘G (rel-cloL π _ copairL) (rel-pairU Γ (pu f) (pu g) (agree (copair' f g)) (agree f) (agree g) (⊑ᵘ-+ˡ Ψ₁ Ψ₂) (⊑ᵘ-+ʳ Ψ₁ Ψ₂) rf rg)
    where
      -- the lent body: the chosen arm applied lent
      copairL : ∀ {x x′} → W ((⌊ A ⌋ I.⇛[ π ] ⌊ C ⌋) I.* (⌊ B ⌋ I.⇛[ π ] ⌊ C ⌋)) x x′ → ∀ {s s′} → W (⌊ A ⌋ I.+ ⌊ B ⌋) s s′
              → Lᶜ δ (lcase (bfst (bev {g = grade π} {ty A} {ty C})) (bsnd (bev {g = grade π} {ty B} {ty C}))) x s
                ≈[ W ⌊ C ⌋ ] evalᴰ fmt ρ (M.case (M.apply {⌊ A ⌋} {⌊ C ⌋} {π} M.∘ M.⟨ M.fst M.∘ M.fst , M.snd ⟩)
                                                 (M.apply {⌊ B ⌋} {⌊ C ⌋} {π} M.∘ M.⟨ M.snd M.∘ M.fst , M.snd ⟩) M.∘ distribIR am) (x′ , s′)
      copairL {x = f₀ , g₀} {f′ , g′} (wf , wg) {inj₁ a} {inj₁ a′} (Data.Sum.Relation.Binary.Pointwise.inj₁ wa) =
        ≈R-≈ (wf wa) (≈-sym (≈-trans (bind-pure (distribIR-pure ((f′ , g′) , inj₁ a′))) (bind-pure (≈-trans (bind-pure ret-bind) ret-bind))))
      copairL {x = f₀ , g₀} {f′ , g′} (wf , wg) {inj₂ b} {inj₂ b′} (Data.Sum.Relation.Binary.Pointwise.inj₂ wb) =
        ≈R-≈ (wg wb) (≈-sym (≈-trans (bind-pure (distribIR-pure ((f′ , g′) , inj₂ b′))) (bind-pure (≈-trans (bind-pure ret-bind) ret-bind))))

  -- ★ THE LOOP: the round lent to every round, against master's `Iter` of `apply`
  -- (the closure reads the round: `llamω`, plan 0.157 S2)
  loopL : ∀ {A B : IRTy} {F F′} → W (A I.⇛[ G.act ] (B I.+ A)) F F′ → ∀ {a a′} → W A a a′
        → Lᶜ δ (liter (bev {g = act} {⟪ A ⟫} {⟪ B ⟫ ⊕t ⟪ A ⟫}) k-bev) F a
          ≈[ W B ] evalᴰ fmt ρ (M.Iter (M.apply {A} {B I.+ A} {G.act} M.∘ M.⟨ M.fst , M.snd ⟩)) (F′ , a′)
  loopL wF wa =
    iter-congR (λ r → ≈R-≈ (wF r) (≈-sym (bind-pure (≈-trans ret-bind ret-bind))))
               (≈R-≈ (wF wa) (≈-sym (bind-pure (≈-trans ret-bind ret-bind))))

  ok-loop : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m}
              (r : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.act ] (B + A))) → Goal r → Goal (loop r)
  ok-loop {Γ = Γ} {Ψ} r rr = rel-∘G (rel-cloL G.eff tt loopL) (rel-restrictU (agree r) (agree (loop r)) (⊑ᵘ-*Many Ψ) rr)

  -- ★ THE FOLD. A fold's congruence, for pointwise-equal algebras
  cataC-≡ : ∀ F {X : Set} {a₁ a₂ : FS F X → T∞ X} → (∀ y → a₁ y ≡ a₂ y) → ∀ x → cataC δ F a₁ x ≈ cataC δ F a₂ x
  travC-≡ : ∀ F G {X : Set} {a₁ a₂ : FS F X → T∞ X} → (∀ y → a₁ y ≡ a₂ y) → ∀ w → travC δ F G a₁ w ≈ travC δ F G a₂ w
  cataC-≡ F {a₁ = a₁} h (inμ w) = >>=-cong (travC-≡ F F h w) (λ y → subst (λ m → a₁ y ≈ m) (h y) ≈-refl)

  travC-≡ F Idf      h y        = cataC-≡ F h y
  travC-≡ F Kone     h y        = ≈-refl
  travC-≡ F Kzero    h ()
  travC-≡ F (Kb _)   h y        = ≈-refl
  travC-≡ F (Kμ _)   h y        = ≈-refl
  travC-≡ F (G ⊕f H) h (inj₁ y) = >>=-cong (travC-≡ F G h y) (λ _ → ≈-refl)
  travC-≡ F (G ⊕f H) h (inj₂ z) = >>=-cong (travC-≡ F H h z) (λ _ → ≈-refl)
  travC-≡ F (G ⊗f H) h (y , z)  = >>=-cong (travC-≡ F G h y) (λ _ → >>=-cong (travC-≡ F H h z) (λ _ → ≈-refl))

  -- the core's lent algebra is the pass's `apply`, moved along the same type equation
  alg-eq : ∀ {g} {X₀ Z B : LTy} (p : X₀ ≡ Z) (f : ⟦ Fn many g X₀ B ⟧) (z : ⟦ Z ⟧)
         → Lᶜ δ (cast {L} {Fn many g X₀ B} p refl (bev {g = g} {X₀} {B})) f z
           ≡ ev δ (subst (λ X → P.IR L (Fn many g X₀ B ⊗t X) B) p (P.apply {g = g})) (f , z)
  alg-eq refl f z = refl

  subst-trans′ : ∀ {E B X Y Z : LTy} (p : X ≡ Y) (q : Y ≡ Z) (c : P.IR L (E ⊗t X) B)
               → subst (λ W′ → P.IR L (E ⊗t W′) B) q (subst (λ W′ → P.IR L (E ⊗t W′) B) p c)
                 ≡ subst (λ W′ → P.IR L (E ⊗t W′) B) (trans p q) c
  subst-trans′ refl refl c = refl

  -- the pass's algebra against master's, moved along the Spec's layer
  fold-ih : ∀ {X Y B : IRTy} {π} (c : X ≡ Y) {x x′} → W ((X I.⇛[ π ] B) I.* Y) x x′
          → ev δ (subst (λ Z → P.IR L (Fn many (grade π) ⟪ X ⟫ ⟪ B ⟫ ⊗t Z) ⟪ B ⟫) (cong ⟪_⟫ c) (P.apply {g = grade π})) x
            ≈[ W B ] evalᴰ fmt ρ (subst (λ o → M.IR ((X I.⇛[ π ] B) I.* o) B) c (M.apply M.∘ M.⟨ M.fst , M.snd ⟩)) x′
  fold-ih refl {f , y} {f′ , y′} (wf , wy) = ≈R-≈ (wf wy) (≈-sym (bind-pure (≈-trans ret-bind ret-bind)))

  rel-foldL : ∀ {m} {Δ : KCtx m} (F : Fun m) (wf : WFFun Δ F) (A : Ty m) {π} {at : SrcPath} {e e′}
            → W (⌊ ST.⟦ F ⟧F A ⌋ I.⇛[ π ] ⌊ A ⌋) e e′ → ∀ {x x′} → W ⌊ ST.μ F ⌋ x x′
            → Lᶜ δ (lcata (lf (I.eraseF F)) {at = at} owns (cast (layerEq F wf A) refl (bev {g = grade π} {ty (ST.⟦ F ⟧F A)} {ty A}))) e x
              ≈[ W ⌊ A ⌋ ] evalᴰ fmt ρ (M.Cata (wf-⌊⌋ wf) (subst (λ o → M.IR ((⌊ ST.⟦ F ⟧F A ⌋ I.⇛[ π ] ⌊ A ⌋) I.* o) ⌊ A ⌋) (⌊⟧T-commute F A) (M.apply M.∘ M.⟨ M.fst , M.snd ⟩))) (e′ , x′)
  rel-foldL F wf A {π} {_} {e} {e′} we {x} {x′} wx =
    ≈-≈R (cataC-≡ (lf (I.eraseF F))
            (λ y → trans (alg-eq (layerEq F wf A) e (coh⁻¹ (lf (I.eraseF F)) _ y))
                         (cong (λ c → ev δ c (e , coh⁻¹ (lf (I.eraseF F)) _ y))
                               (sym (subst-trans′ (cong ⟪_⟫ (⌊⟧T-commute F A)) (⟪⟫-TI (wf-⌊⌋ wf) ⌊ A ⌋) P.apply))))
            x)
         (BP.Casts.cata≈ (casts δ cs) (wf-⌊⌋ wf)
            (subst (λ o → M.IR ((⌊ ST.⟦ F ⟧F A ⌋ I.⇛[ π ] ⌊ A ⌋) I.* o) ⌊ A ⌋) (⌊⟧T-commute F A) (M.apply M.∘ M.⟨ M.fst , M.snd ⟩))
            (subst (λ Z → P.IR L (Fn many (grade π) (ty (ST.⟦ F ⟧F A)) (ty A) ⊗t Z) (ty A)) (cong ⟪_⟫ (⌊⟧T-commute F A)) (P.apply {g = grade π}))
            (fold-ih (⌊⟧T-commute F A)) (we , wx))

  ok-cata : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {F : Fun m} {Δₖ : KCtx m} {A : Ty m} {π} {at : SrcPath}
              (wf : WFFun Δₖ F) (alg : Expr Γ Ψ (ST.⟦ F ⟧F A ⇒[ G.mk-kind G.Many π ] A)) → Goal alg → Goal (cata {at = at} wf alg)
  ok-cata {Γ = Γ} {Ψ} {F} {A = A} {π} {a₀} wf alg ra = rel-∘G (rel-cloL π _ (rel-foldL F wf A {π} {a₀})) (rel-restrictU (agree alg) (agree (cata {at = a₀} wf alg)) (⊑ᵘ-*Many Ψ) ra)

  -- ★ THE UNFOLD. A cast of the identity returns its input, moved
  cast-id : ∀ {X Y : LTy} (q : X ≡ Y) (v : ⟦ X ⟧) → Lᶜ δ (cast {L} {One} refl q (lid {A = X})) tt v ≡ return∞ (subst ⟦_⟧ q v)
  cast-id refl v = refl

  -- a block moved along its result's type, and its meaning
  blk-sub : ∀ {X Y Y′} (q : Y ≡ Y′) {t : P.IR L X Y} → P.BlkIR L t → P.BlkIR L (subst (λ Z → P.IR L X Z) q t)
  blk-sub refl φ = φ

  evB-sub : ∀ {X Y Y′} (q : Y ≡ Y′) {t : P.IR L X Y} (φ : P.BlkIR L t) x
          → evB δ (blk-sub q φ) x ≡ subst (λ Z → T ⟦ Z ⟧) q (evB δ φ x)
  evB-sub refl φ x = refl

  -- a closure moved along its result's type, applied
  app-sub : ∀ {S Y Y′ : LTy} (q : Y ≡ Y′) (f : ⟦ Fn many act S Y ⟧) a
          → subst ⟦_⟧ (cong (Fn many act S) q) f a ≡ subst (λ Z → T ⟦ Z ⟧) q (f a)
  app-sub refl f a = refl

  T-trans : ∀ {X Y Z : LTy} (p : X ≡ Y) (q : Y ≡ Z) (v : T ⟦ X ⟧)
          → subst (λ W′ → T ⟦ W′ ⟧) (trans p q) v ≡ subst (λ W′ → T ⟦ W′ ⟧) q (subst (λ W′ → T ⟦ W′ ⟧) p v)
  T-trans refl refl v = refl

  -- the pass's coalgebra against master's, moved along the Spec's layer
  unfold-ih : ∀ {X Y : IRTy} {A : IRTy} {φ : G.Finite} (c : X ≡ Y) {x x′} → W ((A I.⇛[ G.fin φ ] X) I.* A) x x′
            → ev δ (subst (λ Z → P.IR L (Fn many act ⟪ A ⟫ ⟪ X ⟫ ⊗t ⟪ A ⟫) Z) (cong ⟪_⟫ c) (P.apply {g = act})) x
              ≈[ W Y ] evalᴰ fmt ρ (subst (λ o → M.IR ((A I.⇛[ G.fin φ ] X) I.* A) o) c (M.apply M.∘ M.⟨ M.fst , M.snd ⟩)) x′
  unfold-ih refl {f , a} {f′ , a′} (wf , wa) = ≈R-≈ (wf wa) (≈-sym (bind-pure (≈-trans ret-bind ret-bind)))

  module UF {m} {Δ : KCtx m} (F : Fun m) (wf : WFFun Δ F) (A : Ty m) (φf : G.Finite) where
    F′ = I.eraseF F
    wfI = wf-⌊⌋ wf
    c₀q = ⌊⟧T-commute F A
    dq = ⟪⟫-TI wfI ⌊ A ⌋
    Eᵢ = ⌊ A ⌋ I.⇛[ G.fin φf ] ⌊ ST.⟦ F ⟧F A ⌋

    cIR : M.IR (Eᵢ I.* ⌊ A ⌋) (⟦ F′ ⟧TI ⌊ A ⌋)
    cIR = subst (λ o → M.IR (Eᵢ I.* ⌊ A ⌋) o) c₀q (M.apply M.∘ M.⟨ M.fst , M.snd ⟩)

    c′ : P.IR L (⟪ Eᵢ ⟫ ⊗t ⟪ ⌊ A ⌋ ⟫) ⟪ ⟦ F′ ⟧TI ⌊ A ⌋ ⟫
    c′ = subst (λ Z → P.IR L (⟪ Eᵢ ⟫ ⊗t ⟪ ⌊ A ⌋ ⟫) Z) (cong ⟪_⟫ c₀q) (P.apply {g = act})

    φ : P.BlkIR L (subst (λ Z → P.IR L (⟪ Eᵢ ⟫ ⊗t ⟪ ⌊ A ⌋ ⟫) Z) dq c′)
    φ = blk-sub dq (blk-sub (cong ⟪_⟫ c₀q) P.i-apply)

    -- the core's coalgebra: the closure's function, moved
    k : ⟦ ⟪ Eᵢ ⟫ ⟧ → ⟦ ty A ⟧ → T (FS (lf F′) ⟦ ty A ⟧)
    k e = cohc (lf F′) (ty A) (subst ⟦_⟧ (cong (Fn many act (ty A)) (layerEq F wf A)) e)

    k≡ : ∀ e a → k e a ≡ fmapT (coh (lf F′) (ty A)) (evB δ φ (e , a))
    k≡ e a = cong (fmapT (coh (lf F′) (ty A)))
      (trans (app-sub (layerEq F wf A) e a)
        (trans (T-trans (cong ⟪_⟫ c₀q) dq (e a))
               (sym (trans (evB-sub dq (blk-sub (cong ⟪_⟫ c₀q) P.i-apply) (e , a))
                           (cong (subst (λ Z → T ⟦ Z ⟧) dq) (evB-sub (cong ⟪_⟫ c₀q) P.i-apply (e , a)))))))

    -- ★ the unfold: the coalgebra and the seed, a ν, against master's `Ana`
    rel-unfold : Rel (lunf ∘l (cast {L} {One} refl (cong (Fn many act (ty A)) (layerEq F wf A)) lid ⊗l lid)) (M.Ana wfI cIR)
    rel-unfold = mkRel λ { {e , a} {e′ , a′} (we , wa) →
      ≈-≈R (bind-pure (≈-trans (bind-pure (subst (λ m′ → m′ ≈ return∞ (subst ⟦_⟧ (cong (Fn many act (ty A)) (layerEq F wf A)) e)) (sym (cast-id (cong (Fn many act (ty A)) (layerEq F wf A)) e)) ≈-refl)) ret-bind))
           (ret≈R (Once.LinCore.Bridge.IR.Casts.Unfold.ana-W fmt ans δ cs wfI cIR c′ φ (unfold-ih {φ = φf} c₀q) e e′ we (k e) (k≡ e) wa)) }

  ok-ana : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {F : Fun m} {Δₖ : KCtx m} {A : Ty m} {π₀} {φ : G.Finite}
             (wf : WFFun Δₖ F) (c : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many (G.fin φ) ] ST.⟦ F ⟧F A))
           → Goal c → Goal (ana {π₀ = π₀} wf c)
  ok-ana {Γ = Γ} {Ψ} {F} {A = A} {π₀} {φ} wf c rc =
    rel-∘G (rel-cloG π₀ _ (UF.rel-unfold F wf A φ)) (rel-restrictU (agree c) (agree (ana {π₀ = π₀} wf c)) (⊑ᵘ-*Many Ψ) rc)


  -- ★ D518: a projection of a path is a path (its slot moved out); else the projection after the term
  Lfst-ok : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : Expr Γ Ψ (A Once.Spec.Type.* B)) (md : Maybe (Pth (fst' p)))
          → Goal p → RelU (agree-or md (agree p)) (Lfst rs p md) (elaborate am (fst' p))
  Lfst-ok p (just d) rp = path-ok d
  Lfst-ok p nothing  rp = rel-∘G rel-fst rp

  Lsnd-ok : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (p : Expr Γ Ψ (A Once.Spec.Type.* B)) (md : Maybe (Pth (snd' p)))
          → Goal p → RelU (agree-or md (agree p)) (Lsnd rs p md) (elaborate am (snd' p))
  Lsnd-ok p (just d) rp = path-ok d
  Lsnd-ok p nothing  rp = rel-∘G rel-snd rp

  -- a structure map: a projection of a path is a path; else the map after the term, the IR restricting
  Lmorph-ok : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} (mp : Map A B) (x : Expr Γ Ψ A) (md : Maybe (Pth (morph-app mp x)))
                (a′ : Agree (pu x) (SC.zeroUsage +ᵘ (G.Many *ᵘ Ψ)))
            → Goal x → RelU (agree-or md a′) (Lmorph rs mp x md) (elaborate am (morph-app mp x))
  Lmorph-ok mp x (just d) a′ rx = path-ok d
  Lmorph-ok {Ψ = Ψ} mp x nothing a′ rx =
    rel-∘G (rel-map mp) (rel-restrictU (agree x) a′ (⊑ᵘ-trans (⊑ᵘ-*Many Ψ) (⊑ᵘ-+ʳ SC.zeroUsage (G.Many *ᵘ Ψ))) rx)

  -- the first component of the context beside a value: the context
  rel-fstG : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} {a : Agree P Ψ} {X : IRTy}
           → RelG (WPA a X) (WP a) (ρl {A = Co⁺ Γ P} ∘l (lid {A = Co⁺ Γ P} ⊗l drop {A = ⟪ X ⟫})) (M.fst {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {X})
  rel-fstG = mkRelG λ { {x , u} {x′ , u′} (w , _) → ≈-≈R (bind-pure (≈-trans ret-bind ret-bind)) (ret≈R w) }

  -- the second: the value
  rel-sndG : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} {a : Agree P Ψ} {X : IRTy}
           → RelG (WPA a X) (W X) (Once.LinCore.Bridge.IR.PassSyntax.dropl fmt {L} {One} {Co⁺ Γ P} {⟪ X ⟫}) (M.snd {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {X})
  rel-sndG = mkRelG λ { {x , u} {x′ , u′} (w , wu) → ≈-≈R (bind-pure (≈-trans ret-bind ret-bind)) (ret≈R wu) }

  -- ★ A STRUCTURE MAP AS A CLOSURE: the context dropped, the map on the argument
  ok-lift : ∀ {m n} {Γ : Ctx m n} {A B : Ty m} {π} (mp : Map A B) → Goal (lift-morphism {Γ = Γ} {π = π} mp)
  ok-lift {Γ = Γ} {A} {B} {π = π} mp =
    rel-cloGU π {Γ = Γ} {P = zeroP} {Ψ = SC.zeroUsage} {a = PU.agree-zero} {A = ⌊ A ⌋} {B = ⌊ B ⌋} _
              (rel-∘GG (asG (rel-map mp)) (rel-sndG {Γ = Γ} {P = zeroP} {Ψ = SC.zeroUsage} {a = PU.agree-zero} {X = ⌊ A ⌋}))

  -- an IR identity before a term, dropped
  id-∘≈ : ∀ {X Y Z : IRTy} (f : M.IR Y Z) (g : M.IR X Y) (y : ⟦ X ⟧ᴰᴵ)
        → evalᴰ fmt ρ (f M.∘ (M.id M.∘ g)) y ≈ evalᴰ fmt ρ (f M.∘ g) y
  id-∘≈ f g y = >>=-cong bind-return (λ _ → ≈-refl)

  -- ★ A LAMBDA whose body does not use its argument: the argument dropped, no slot
  ok-lam0 : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} {Xa : IRTy} (q : G.Quantity) (e : Expr (Γ SC.▸ A) (G.Zero ∷ Ψ) B) (γ : _)
          → Goal e
          → RelU (PU.agree-tl (agree e))
                 (llamωᶜ (Lq rs e ∘l bind0 rs {Γ = Γ} (pu e) (PU.agree-hd0 (agree e)) ∘l ρl ∘l (lid ⊗l drop {A = ⟪ Xa ⟫})) γ)
                 (M.curry {π = π} (elaborate am e M.∘ M.fst {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {Xa}))
  ok-lam0 {Γ = Γ} {Ψ} {A} {B} {π = π} {Xa} q e γ re =
    rel-cloGU π {Γ = Γ} {P = tlP (pu e)} {Ψ = Ψ} {a = PU.agree-tl (agree e)} {A = Xa} {B = ⌊ B ⌋} γ
      (rel-≈ʳG {Ri = WPA (PU.agree-tl (agree e)) Xa} {Ro = W ⌊ B ⌋} body (λ y → id-∘≈ (elaborate am e) (M.fst {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {Xa}) y))
    where
      fstR : RelG (WPA (PU.agree-tl (agree e)) Xa) (WP (PU.agree-tl (agree e))) (ρl ∘l (lid ⊗l drop {A = ⟪ Xa ⟫})) (M.fst {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {Xa})
      fstR = rel-fstG {Γ = Γ} {P = tlP (pu e)} {Ψ = Ψ} {a = PU.agree-tl (agree e)} {X = Xa}
      b0R : RelG (WP (PU.agree-tl (agree e))) (WP (agree e)) (bind0 rs {Γ = Γ} (pu e) (PU.agree-hd0 (agree e))) (M.id {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋})
      b0R = bind0-G (pu e) (PU.agree-hd0 (agree e)) (agree e)
      body : RelG (WPA (PU.agree-tl (agree e)) Xa) (W ⌊ B ⌋)
                  (Lq rs e ∘l bind0 rs {Γ = Γ} (pu e) (PU.agree-hd0 (agree e)) ∘l ρl ∘l (lid ⊗l drop {A = ⟪ Xa ⟫}))
                  (elaborate am e M.∘ (M.id M.∘ M.fst {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {Xa}))
      body = rel-∘GG re (rel-∘GG b0R fstR)

  -- ★ A LAMBDA, its body owning the captures (the argument cut to the parts it reaches), or a read
  ok-lamOne : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} (e : Expr (Γ SC.▸ A) (G.One ∷ Ψ) B) (md : Maybe (Rd e)) {β : _}
            → Goal e → RO e
            → RelU (PU.agree-tl (agree e))
                   (lamOr rs π (Lq rs e ∘l bindP {Γ = Γ} (pu e)) β md (λ d → Rt rs d (⊑ᵖ-hdw (pu e))) (λ d → k-Rt rs d (⊑ᵖ-hdw (pu e))))
                   (M.curry {π = π} (elaborate am e))
  ok-lamOne {Γ = Γ} {Ψ} {A} {B} {π = π} e nothing re rre =
    rel-cloGU π {Γ = Γ} {P = tlP (pu e)} {Ψ = Ψ} {a = PU.agree-tl (agree e)} {A = ⌊ A ⌋} {B = ⌊ B ⌋} _ (rel-≈ʳG (rel-∘GG re (bindArm-U (pu e) (agree e))) (λ y → ret-bind))
  ok-lamOne {Γ = Γ} {Ψ} {A} {B} {π = π} e (just d) re rre =
    rel-readCloU {Γ = Γ} {T = tlP (pu e)} {Ψ = Ψ} {A = ⌊ A ⌋} {B = ⌊ B ⌋} π (PU.agree-tl (agree e)) (k-Rt rs d (⊑ᵖ-hdw (pu e))) λ {x} {x′} {u} {u′} w wu →
      subst (λ v → Lᶜ δ (Rt rs d (⊑ᵖ-hdw (pu e))) (x , u) tt ≈[ W ⌊ B ⌋ ] evalᴰ fmt ρ (elaborate am e) v)
            (rv-refl {Γ = Γ SC.▸ A} (G.One ∷ Ψ) (x′ , u′))
            (read-ok d (⊑ᵖ-hdw (pu e)) (hdw-one (pu e) (agree e)) (⊑ᵘ-refl (G.One ∷ Ψ)) rre (hdw-one-W (pu e) (agree e) w wu))

  ok-lamMany : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} (e : Expr (Γ SC.▸ A) (G.Many ∷ Ψ) B) (md : Maybe (Rd e)) {β : _}
             → Goal e → RO e
             → RelU (PU.agree-tl (agree e))
                    (lamOr rs π (Lq rs e ∘l bindP {Γ = Γ} (pu e)) β md (λ d → Rt rs d (⊑ᵖ-hdw (pu e))) (λ d → k-Rt rs d (⊑ᵖ-hdw (pu e))))
                    (M.curry {π = π} (elaborate am e))
  ok-lamMany {Γ = Γ} {Ψ} {A} {B} {π = π} e nothing re rre =
    rel-cloGU π {Γ = Γ} {P = tlP (pu e)} {Ψ = Ψ} {a = PU.agree-tl (agree e)} {A = ⌊ A ⌋} {B = ⌊ B ⌋} _ (rel-≈ʳG (rel-∘GG re (bindArm-U (pu e) (agree e))) (λ y → ret-bind))
  ok-lamMany {Γ = Γ} {Ψ} {A} {B} {π = π} e (just d) re rre =
    rel-readCloU {Γ = Γ} {T = tlP (pu e)} {Ψ = Ψ} {A = ⌊ A ⌋} {B = ⌊ B ⌋} π (PU.agree-tl (agree e)) (k-Rt rs d (⊑ᵖ-hdw (pu e))) λ {x} {x′} {u} {u′} w wu →
      subst (λ v → Lᶜ δ (Rt rs d (⊑ᵖ-hdw (pu e))) (x , u) tt ≈[ W ⌊ B ⌋ ] evalᴰ fmt ρ (elaborate am e) v)
            (rv-refl {Γ = Γ SC.▸ A} (G.Many ∷ Ψ) (x′ , u′))
            (read-ok d (⊑ᵖ-hdw (pu e)) (hdw-many (pu e) (agree e)) (⊑ᵘ-refl (G.Many ∷ Ψ)) rre (hdw-many-W (pu e) (agree e) w wu))


  -- a let's body and its binding: the body's share kept, the bound term on its share
  ok-let : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m} {q : G.Quantity}
             (e1 : Expr Γ Ψ₁ A) (e2 : Expr (Γ SC.▸ A) (q ∷ Ψ₂) B) (pq : Ψ₁ ⊑ᵘ (q *ᵘ Ψ₁)) (aS : Agree (tlP (pu e2) +ᵖ pu e1) (Ψ₂ +ᵘ (q *ᵘ Ψ₁)))
         → Goal e1 → Goal e2
         → RelU aS (Lq rs e2 ∘l bindP {Γ = Γ} (pu e2) ∘l (lid ⊗l Lq rs e1) ∘l split⁺ Γ (tlP (pu e2)) (pu e1))
                   (elaborate am e2 M.∘ bindEnv {Γ = Γ} {A = A} am q
                    M.∘ M.⟨ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₂ (q *ᵘ Ψ₁)) , elaborate am e1 M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans pq (⊑ᵘ-+ʳ Ψ₂ (q *ᵘ Ψ₁))) ⟩)
  ok-let {Γ = Γ} {Ψ₁} {Ψ₂} {q = q} e1 e2 pq aS r1 r2 =
    rel-∘GG r2 (rel-∘GG (bindArm-U (pu e2) (agree e2))
      (rel-≈ʳG (rel-pairUR Γ (tlP (pu e2)) (pu e1) aS (PU.agree-tl (agree e2)) (agree e1)
                           (⊑ᵘ-+ˡ Ψ₂ (q *ᵘ Ψ₁)) (⊑ᵘ-trans pq (⊑ᵘ-+ʳ Ψ₂ (q *ᵘ Ψ₁))) (rel-ctxU (PU.agree-tl (agree e2))) r1)
               (λ y → >>=-cong bind-return (λ _ → ≈-refl))))

  -- ★ a reference, related: the program's obligation (a reference names its
  -- definition at its declared type, grade and all; `Calls.rel-ref` derives it
  -- from the table where it holds)

  -- ★★ THE BRIDGE'S MEANING: for every expression whose references are related
  -- ★ D494: a fork's arm, by what it takes
  armOk : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {π} (f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many π ] B))
          (d : Maybe (Arm f)) → Refs (λ _ _ → ⊤) RefOK RefOK f → ArmOK f d
  armOk f nothing r = armOk-all f (Lq-ok f r)
  armOk {Γ = Γ} {π = π} _ (just (arm-map (pjl p))) r = armOk-map {Γ = Γ} {π = π} p
  armOk _ (just (arm-comp h (pjl p))) (rh , _) = armOk-comp h p (Lq-ok h rh)
  ok-appD : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
              (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A) (c : Maybe (CD f))
          → Refs (λ _ _ → ⊤) RefOK RefOK f → Refs (λ _ _ → ⊤) RefOK RefOK x
          → RelU (agree (app {q = G.Many} f x)) (appD rs {Γ = Γ} f x c) (elaborate am (app f x))
  ok-appβ : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
              (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A) (c : Maybe (BL f))
          → Refs (λ _ _ → ⊤) RefOK RefOK f → Refs (λ _ _ → ⊤) RefOK RefOK x
          → RelU (agree (app {q = G.Many} f x)) (appβ rs {Γ = Γ} f x c) (elaborate am (app f x))
  ok-appC : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
              (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A) (c : Maybe (CL f))
          → Refs (λ _ _ → ⊤) RefOK RefOK f → Refs (λ _ _ → ⊤) RefOK RefOK x
          → RelU (agree (app {q = G.Many} f x)) (appC rs {Γ = Γ} f x c) (elaborate am (app f x))
  -- an application at `Many`, a branch where `appL` makes one (D481 B1)
  ok-appL : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
              (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A) (md : Maybe (CP f))
          → Refs (λ _ _ → ⊤) RefOK RefOK f → Refs (λ _ _ → ⊤) RefOK RefOK x
          → RelU (agree (app {q = G.Many} f x)) (appL rs {Γ = Γ} f x md) (elaborate am (app f x))
  Lq-ok {Γ = Γ} (var i) r = var-U {Γ = Γ} i
  Lq-ok (lam {q' = G.Zero} G.Zero _ e) r = ok-lam0 {Xa = I.Unit} G.Zero e _ (Lq-ok e r)
  Lq-ok (lam {q' = G.Zero} {A = A} G.One  _ e) r = ok-lam0 {Xa = ⌊ A ⌋} G.One e _ (Lq-ok e r)
  Lq-ok (lam {q' = G.Zero} {A = A} G.Many _ e) r = ok-lam0 {Xa = ⌊ A ⌋} G.Many e _ (Lq-ok e r)
  Lq-ok (lam {q' = G.One}  G.One  _ e) r = ok-lamOne e (rdl? (tlP (pu e)) e) (Lq-ok e r) r
  Lq-ok (lam {q' = G.One}  G.Many _ e) r = ok-lamOne e (rdl? (tlP (pu e)) e) (Lq-ok e r) r
  Lq-ok (lam {q' = G.Many} G.Many _ e) r = ok-lamMany e (rdl? (tlP (pu e)) e) (Lq-ok e r) r
  Lq-ok (app {q = G.Zero} f x) (rf , rx) = ok-app0 f x (Lq-ok f rf)
  Lq-ok {Γ = Γ} (app {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {A = A} {B = B} {q = G.One} f x) (rf , rx) =
    rel-∘G (rel-apω {π = G.pure} {⌊ A ⌋} {⌊ B ⌋})
      (rel-pairU Γ (pu f) (pu x) (agree (app {q = G.One} f x)) (agree f) (agree x)
                 (⊑ᵘ-+ˡ Ψ₁ (G.One *ᵘ Ψ₂)) (⊑ᵘ-trans (⊑ᵘ-*One Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.One *ᵘ Ψ₂))) (Lq-ok f rf) (Lq-ok x rx))
  Lq-ok {Γ = Γ} (app {q = G.Many} f x) (rf , rx) = ok-appL {Γ = Γ} f x (cp? f) rf rx
  Lq-ok (effApp f x) (rf , rx) = ok-effApp f x (Lq-ok f rf) (Lq-ok x rx)
  Lq-ok {Γ = Γ} (pair a b) (ra , rb) = rel-pairLq {Γ = Γ} a b (pairRd? a b) (Lq-ok a ra) ra (Lq-ok b rb) rb
  Lq-ok (fst' p) r = Lfst-ok p (pth? (fst' p)) (Lq-ok p r)
  Lq-ok (snd' p) r = Lsnd-ok p (pth? (snd' p)) (Lq-ok p r)
  Lq-ok (inl' a) r = rel-∘G rel-inl (Lq-ok a r)
  Lq-ok (inr' b) r = rel-∘G rel-inr (Lq-ok b r)
  Lq-ok (case' s l r) (rs′ , rl , rr) = ok-case s l r (Lq-ok s rs′) rs′ (Lq-ok l rl) (Lq-ok r rr)
  Lq-ok unit r = rel-dropG
  Lq-ok (absurd v) r = rel-∘G rel-zero (Lq-ok v r)
  Lq-ok (let' {q = G.Zero} e1 e2) (r1 , r2) = ok-let0 e1 e2 (Lq-ok e2 r2)
  Lq-ok {Γ = Γ} (let' {Ψ₁ = Ψ₁} {q = G.One} e1 e2) (r1 , r2) =
    ok-let e1 e2 (⊑ᵘ-*One Ψ₁) (PU.agree-+ (PU.agree-tl (agree e2)) (PU.agree-*One (agree e1))) (Lq-ok e1 r1) (Lq-ok e2 r2)
  Lq-ok {Γ = Γ} (let' {Ψ₁ = Ψ₁} {q = G.Many} e1 e2) (r1 , r2) =
    ok-let e1 e2 (⊑ᵘ-*Many Ψ₁) (PU.agree-+ (PU.agree-tl (agree e2)) (PU.agree-*Many (agree e1))) (Lq-ok e1 r1) (Lq-ok e2 r2)
  Lq-ok (int n) r = rel-∘GG (asG (mkRel λ _ → ret≈R refl)) rel-dropG
  Lq-ok (float d) r = rel-∘GG (asG (mkRel λ _ → ret≈R refl)) rel-dropG
  Lq-ok (num h o e) r = ok-num h o e (Lq-ok e r)
  Lq-ok (coerce p f) r = ok-coerce p f (Lq-ok f r)
  Lq-ok {Γ = Γ} (sigOp name c) r = ok-sigOp {Γ = Γ} name c
  Lq-ok (closure name) r = rel-∘G (proj₁ r) rel-dropG
  Lq-ok (poly name T) r = rel-∘G (proj₁ r) rel-dropG
  Lq-ok (closed e) r = rel-∘GG (closedU (pu e) (agree e) (Lq-ok e r)) rel-dropG
  Lq-ok {Γ = Γ} (lift-morphism mp) r = ok-lift {Γ = Γ} mp
  Lq-ok (morph-app mp x) (_ , r) = Lmorph-ok mp x (mpath? mp (pth? x)) _ (Lq-ok x r)
  Lq-ok (comp' f g) (rf , rg) = ok-comp f g (Lq-ok f rf) (Lq-ok g rg)
  Lq-ok (copair' f g) (rf , rg) = ok-copair f g (Lq-ok f rf) (Lq-ok g rg)
  Lq-ok (fork' f g) (rf , rg) = ok-fork f g (armOk f (arm? f) rf) (armOk g (arm? g) rg)
  Lq-ok (curry' f) r = ok-curry f (Lq-ok f r)
  Lq-ok (cata wf alg) r = ok-cata wf alg (Lq-ok alg r)
  Lq-ok (ana wf c) r = ok-ana wf c (Lq-ok c r)
  Lq-ok (loop round) r = ok-loop round (Lq-ok round r)

  ok-appL {Γ = Γ} f x nothing rf rx = ok-appD {Γ = Γ} f x (cd? f) rf rx
  ok-appL {Γ = Γ} (copair' f g) x (just (cp i j)) (rf , rg) rx =
    rel-appB {Γ = Γ} f g x i j (Lq-ok f rf) (Lq-ok g rg) rf rg (Lq-ok x rx) rx
  -- ★ D522: a definition called directly: the closure applied (`appS-U`), the same meaning
  ok-appC {Γ = Γ} {A = A} {B} f x (just (cl-def name)) rf rx =
    let r = appS-U {Γ = Γ} f x (Lq-ok f rf) (Lq-ok x rx)
    in mkRelG λ {c} w → ≈-≈R (directGen (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) (Lq rs x) (split⁺ Γ (pu f) (pu x)) c) (relGOf r w)
  ok-appC {Γ = Γ} {A = A} {B} f x (just (cl-poly name _)) rf rx =
    let r = appS-U {Γ = Γ} f x (Lq-ok f rf) (Lq-ok x rx)
    in mkRelG λ {c} w → ≈-≈R (directGen (rs (bare name) ⌊ A ⌋ ⌊ B ⌋ (grade G.pure)) (Lq rs x) (split⁺ Γ (pu f) (pu x)) c) (relGOf r w)
  ok-appC {Γ = Γ} {A = A} {B} f x (just (cl-coe name {A′} {B′} {π′} p vf deq)) rf rx =
    let r = appS-U {Γ = Γ} f x (Lq-ok f rf) (Lq-ok x rx)
        e = cong ⟪_⟫ (erase-eq p vf)
        lq≡ = cong (λ d → coeR {Z = Co⁺ Γ (pu f)} p d (Lq rs (poly {Γ = Γ} name (A′ ⇒[ G.mk-kind G.Many π′ ] B′)))) deq
    in mkRelG λ {c} w → ≈-≈R (≈-trans (directGenC {Cin = Co⁺ Γ (pu f +ᵖ pu x)} {C₁ = Co⁺ Γ (pu f)} {C₂ = Co⁺ Γ (pu x)} name {A′ = A′} {B′ = B′} π′ e (Lq rs x) (split⁺ Γ (pu f) (pu x)) c)
                                        (≡→≈ (cong (λ (q : LTm L (Co⁺ Γ (pu f)) (ty (A ⇒[ G.mk-kind G.Many G.pure ] B))) → Lᶜ δ (apω {E = One} {g = act} ∘l (q ⊗l Lq rs x) ∘l split⁺ Γ (pu f) (pu x)) tt c) (sym lq≡))))
                             (relGOf r w)
  ok-appC {Γ = Γ} {A = A} {B} f x (just (cl-coeC name {A′} {B′} {π′} p vf deq)) rf rx =
    let r = appS-U {Γ = Γ} f x (Lq-ok f rf) (Lq-ok x rx)
        e = cong ⟪_⟫ (erase-eq p vf)
        lq≡ = cong (λ d → coeR {Z = Co⁺ Γ (pu f)} p d (Lq rs (closure {Γ = Γ} {A = A′ ⇒[ G.mk-kind G.Many π′ ] B′} name))) deq
    in mkRelG λ {c} w → ≈-≈R (≈-trans (directGenC {Cin = Co⁺ Γ (pu f +ᵖ pu x)} {C₁ = Co⁺ Γ (pu f)} {C₂ = Co⁺ Γ (pu x)} name {A′ = A′} {B′ = B′} π′ e (Lq rs x) (split⁺ Γ (pu f) (pu x)) c)
                                        (≡→≈ (cong (λ (q : LTm L (Co⁺ Γ (pu f)) (ty (A ⇒[ G.mk-kind G.Many G.pure ] B))) → Lᶜ δ (apω {E = One} {g = act} ∘l (q ⊗l Lq rs x) ∘l split⁺ Γ (pu f) (pu x)) tt c) (sym lq≡))))
                             (relGOf r w)
  ok-appC {Γ = Γ} f x nothing rf rx = ok-appβ {Γ = Γ} f x (bl? f) rf rx

  -- ★ D522: a linked definition's closed lambda, β (its closure applied, `appS-U`, the same meaning)
  ok-appD {Γ = Γ} f x (just (cd-β {e = e} l)) rf rx =
    let r = appS-U {Γ = Γ} f x (Lq-ok f rf) (Lq-ok x rx)
    in mkRelG λ {c} w → ≈-≈R (closedβ (pu e) (Lq rs x) (split⁺ Γ (pu f) (pu x)) c (λ cap sp′ c′ → βLC l cap (Lq rs x) sp′ c′)) (relGOf r w)
  ok-appD {Γ = Γ} f x nothing rf rx = ok-appC {Γ = Γ} f x (cl? f) rf rx

  -- ★ D522: a lambda applied, β
  ok-appβ {Γ = Γ} f x (just l) rf rx =
    let r = appS-U {Γ = Γ} f x (Lq-ok f rf) (Lq-ok x rx)
    in mkRelG λ {c} w → ≈-≈R (βLB l (Lq rs x) (split⁺ Γ (pu f) (pu x)) c) (relGOf r w)
  ok-appβ {Γ = Γ} f x nothing rf rx =
    rel-appR {Γ = Γ} f x (pth? f) (rdx? (pu f) (pu x) x) (Lq-ok f rf) (Lq-ok x rx) rx
