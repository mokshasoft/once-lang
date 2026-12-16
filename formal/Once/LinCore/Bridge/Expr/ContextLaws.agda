{-# OPTIONS --guardedness #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.ContextLaws (was `FromExprLaws`, T4b) — plan 0.159 S1, D519: THE BRIDGE'S CONTEXT, AS AN
-- INTERFACE. The laws the proof of the bridge (`Bridge.Expr.MeaningProof`) uses of its
-- context, proved here from its representation (`Bridge.Expr.ContextParts`); the proof's
-- clauses import only these.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.ContextLaws (fmt : TargetNum) (ans : FFIAnswers) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (just; nothing)
import Data.Fin

open import Once.Spec.Type using (Ty; _⇒[_]_)
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; _⊑ᵘ_; []; _∷_)
import Once.Spec.Grade as G
open import Once.Context using (⟦_⟧ᶜ; _↾_)
open import Once.IRTy using (⌊_⌋)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Bridge.Expr.PathUse
  using (LU; whole; onlyL; onlyR; bothLR; rt; _∪_; _⊑ₗ_; ⊑w; ⊑L; ⊑LB; ⊑R; ⊑RB; ⊑B; PC; here; inL; inR; snocL; snocR; plug; pathAt;
         PUse; []; _∷_; _⊑ₘ_; ⊑none; ⊑just; _⊑ᵖ_; _↾⁺_; Agree; ag-zero; ag-one; ag-many; _+ᵖ_; hdP; tlP)
open import Once.LinCore.Bridge.Expr.Translate fmt
  using (ty; Co⁺; pfstT; psndT; cutS; wkS; weak⁺; spW; spS; split⁺; vatP; navO; bindP; bind0; Rs; pathRd; Pth; p-var; p-fst; p-snd; p-mfst; p-msnd; pvar; pcOf; agree-path; navC; lvNav; pu; agree; Rp; Rt; pthS; lentS; scrutA; scrutL; pairL; Lq; Rd; cast; pathPU; apω; readB; readClo; eraseL⁺; eraseR; fnCast)
import Once.LinCore.Bridge.Expr.PathUse as PU
open import Once.Surface.Syntax using (Expr; app)
open import Once.Surface.Elaborate using (elaborate; projUsed; bindEnv; eraseCtx)
open import Once.Context using (⊑ᵘ-trans; ⊑ᵘ-*Many; ⊑ᵘ-+ʳ; ⊑ᵘ-+ˡ; ⊑ᵘ-refl)
open import Once.Spec.Context using (zeroUsage; _*ᵘ_; _+ᵘ_)
open import Once.IR.Semantics.Iterative using (T∞; return∞)
import Once.IR.Semantics.Trace as Tr
open import Data.Sum.Base using (_⊎_; inj₁)
open import Relation.Binary.PropositionalEquality using (trans)
open import Once.LinCore.Bridge.IR.Relation fmt ans using (W)
open import Once.LinCore.Events.Bisimilarity fmt ans using (Bl; ≈ret; BlR; ≈retR; module _≈_; module _≈[_]_; _≈_; ≈-refl; ≈-trans; ≈-sym; ret-bind; bind-assoc; bind-return; ≈-blk; >>=-cong; _≈[_]_; ret≈R; >>=-congR; ≈-≈R; ≈R-≈)
import Once.IR as M
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.Bridge.IR.Translate fmt using (⟪_⟫)
open import Once.Surface.Elaborate using (restrictEnv)
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv)
open import Once.IRTy using (IRTy)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym)
open import Once.LinCore.Bridge.Expr.Meaning fmt ans using (Pure; rt-pure; bind-pure; rv; rv-trans; restrict-pure; module RelM)
open import Once.LinCore.Bridge.Expr.Routing fmt using (⟦_⟧ᵛ)
open import Data.Bool.Base using (false)
open import Once.LinCore.Core.GradeMeaning fmt ans using (blk-coh)
open import Once.LinCore.Bridge.IR.Translate fmt using (grade)
open import Once.IR.Semantics.Iterative using (_>>=∞_)
import Once.IRTy as I

open import Once.LinCore.Bridge.Expr.ContextParts fmt ans

------------------------------------------------------------------------
-- 12. ★★ THE INTERFACE (D519): the laws the bridge's proof uses of its
-- context, and only these. Each relates a plumbing term of the bridge (or a
-- combinator over one) to the IR's; the clauses of `Bridge.Expr.MeaningProof` never unfold
-- the plumbing (`split⁺`, `spS`, `πP`, `sv⁺`, the lent navigation), so a
-- change of how the context is held re-proves these laws, not the clauses.
------------------------------------------------------------------------

module Laws {L : Cx} (rs : Rs L) (δ : Env L) (ρ : CallEnv) (am : M.AllocMode) where
  open RelM δ ρ
  open RelBind δ ρ am using (bind-W)
  open PathOK rs δ ρ am using (projUsed-pure; pthv-eq)

  -- the theorem's relation (an importer opens `ContextParts.RelU`/`PathOK` itself)
  open RelU δ ρ am using (RelG; mkRelG; relGOf; RelU; rel-∘G; rel-pairU; rel-restrictU; rel-agreeU)
  open PathOK rs δ ρ am using (path-ok)

  -- related terms in sequence, through any middle relation
  rel-∘GG : ∀ {X Y Z : LTy} {A B C : IRTy} {Ri : ⟦ X ⟧ → ⟦ A ⟧ᴰᴵ → Set} {Rm : ⟦ Y ⟧ → ⟦ B ⟧ᴰᴵ → Set} {Ro : ⟦ Z ⟧ → ⟦ C ⟧ᴰᴵ → Set}
              {f : LTm L Y Z} {f′ : M.IR B C} {g : LTm L X Y} {g′ : M.IR A B}
          → RelG Rm Ro f f′ → RelG Ri Rm g g′ → RelG Ri Ro (f ∘l g) (f′ M.∘ g′)
  rel-∘GG rf rg = mkRelG λ w → >>=-congR (relGOf rg w) (relGOf rf)

  -- a plain relation, as a general one
  asG : ∀ {A B : IRTy} {t : LTm L ⟪ A ⟫ ⟪ B ⟫} {t′ : M.IR A B} → Rel t t′ → RelG (W A) (W B) t t′
  asG r = mkRelG (relOf r)

  -- a rewrite on the IR's side
  rel-≈ʳG : ∀ {X Y : LTy} {A B : IRTy} {Ri : ⟦ X ⟧ → ⟦ A ⟧ᴰᴵ → Set} {Ro : ⟦ Y ⟧ → ⟦ B ⟧ᴰᴵ → Set}
              {t : LTm L X Y} {t′ t″ : M.IR A B}
          → RelG Ri Ro t t′ → (∀ x′ → evalᴰ fmt ρ t′ x′ ≈ evalᴰ fmt ρ t″ x′) → RelG Ri Ro t t″
  rel-≈ʳG r e = mkRelG λ {x} {x′} w → ≈R-≈ (relGOf r w) (e x′)

  -- the input dropped
  rel-dropG : ∀ {X : LTy} {A : IRTy} {Ri : ⟦ X ⟧ → ⟦ A ⟧ᴰᴵ → Set} → RelG Ri (W I.Unit) (drop {A = X}) (M.terminal {A})
  rel-dropG = mkRelG λ w → ret≈R tt

  -- the IR's usage relabelled along an equation (`elaborate`'s `subst` at an erased argument)
  rel-substU : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Φ Φ′ : Usage n} (e : Φ ≡ Φ′) {a : Agree P Φ} {B : IRTy}
                 {t : LTm L (Co⁺ Γ P) ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋ B}
             → RelU a t t′ → RelU (subst (Agree P) e a) t (subst (λ Ψ → M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B) e t′)
  rel-substU refl r = r

  -- the restricted context beside an argument
  WPA : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} (a : Agree P Ψ) (A : IRTy)
      → ⟦ Co⁺ Γ P ⊗t ⟪ A ⟫ ⟧ → ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ I.* A ⟧ᴰᴵ → Set
  WPA a A y y′ = WP a (fst y) (proj₁ y′) × W A (snd y) (proj₂ y′)

  -- ★ a closure over the restricted context, against `curry`
  rel-cloGU : ∀ (π : G.Purity) {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} {a : Agree P Ψ} {A B : IRTy}
                {b : LTm L (Co⁺ Γ P ⊗t ⟪ A ⟫) ⟪ B ⟫} {b′ : M.IR (⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ I.* A) B} (γ : Gd (grade π) b)
            → RelG (WPA a A) (W B) b b′ → RelU a (llamωᶜ b γ) (M.curry {π = π} b′)
  rel-cloGU (G.fin φ) {b = b} γ rb = mkRelG λ {x} {x′} w →
    ret≈R (λ {u} {u′} wu → ≈-≈R (≈-sym (blk-coh δ γ tt (x , u))) (relGOf rb (w , wu)))
  rel-cloGU G.eff {b = b} γ rb = mkRelG λ {x} {x′} w →
    ret≈R (λ {u} {u′} wu → relGOf rb (w , wu))

  -- ★ a closure that READS the restricted context (`llamω`)
  rel-cloLU : ∀ (π : G.Purity) {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} {a : Agree P Ψ} {A B : IRTy}
                {b : Tm L (Co⁺ Γ P) ⟪ A ⟫ ⟪ B ⟫} {b′ : M.IR (⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ I.* A) B} (γ : Gd (grade π) b)
            → (∀ {x x′} → WP a x x′ → ∀ {u u′} → W A u u′ → Lᶜ δ b x u ≈[ W B ] evalᴰ fmt ρ b′ (x′ , u′))
            → RelU a (llamω b γ) (M.curry {π = π} b′)
  rel-cloLU (G.fin φ) γ rb = mkRelG λ {x} {x′} w →
    ret≈R (λ {u} {u′} wu → ≈-≈R (≈-sym (blk-coh δ γ x u)) (rb w wu))
  rel-cloLU G.eff γ rb = mkRelG λ {x} {x′} w →
    ret≈R (λ {u} {u′} wu → rb w wu)

  -- a term after dropping a unit beside it, against `fst`
  rel-ρU : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} {a : Agree P Ψ} {B : IRTy}
             {t : LTm L (Co⁺ Γ P) ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B}
         → RelU a t t′ → RelG (WPA a I.Unit) (W B) (t ∘l ρl) (t′ M.∘ M.fst {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋} {I.Unit})
  rel-ρU r = mkRelG λ { {x , tt} {x′ , tt} (w , _) → ≈-≈R ret-bind (≈R-≈ (relGOf r w) (≈-sym ret-bind)) }

  -- ★ an erased binder: no slot, the body on the context as it is
  bind0-U : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (P : PUse (Γ SC.▸ A)) (h : hdP P ≡ nothing) (a : Agree P (G.Zero ∷ Ψ))
              {B : IRTy} {t : LTm L (Co⁺ (Γ SC.▸ A) P) ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B}
          → RelU a t t′ → RelU (PU.agree-tl a) (t ∘l bind0 rs {Γ = Γ} P h) t′
  bind0-U (nothing ∷ P) refl (ag-zero ∷ a) r = mkRelG λ w → ≈-≈R ret-bind (relGOf r w)


  -- ★ THE SPLIT (any results on each side): each side on its share of the parts
  rel-pairUR : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) {Σᵘ Ψ₁ Ψ₂ : Usage n}
                 (aS : Agree (P +ᵖ Q) Σᵘ) (aP : Agree P Ψ₁) (aQ : Agree Q Ψ₂) (p₁ : Ψ₁ ⊑ᵘ Σᵘ) (p₂ : Ψ₂ ⊑ᵘ Σᵘ)
                 {X Y : LTy} {A B : IRTy} {R₁ : ⟦ X ⟧ → ⟦ A ⟧ᴰᴵ → Set} {R₂ : ⟦ Y ⟧ → ⟦ B ⟧ᴰᴵ → Set}
                 {a : LTm L (Co⁺ Γ P) X} {a′ : M.IR ⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋ A} {b : LTm L (Co⁺ Γ Q) Y} {b′ : M.IR ⌊ ⟦ Γ ↾ Ψ₂ ⟧ᶜ ⌋ B}
             → RelG (WP aP) R₁ a a′ → RelG (WP aQ) R₂ b b′
             → RelG (WP aS) (λ y y′ → R₁ (fst y) (proj₁ y′) × R₂ (snd y) (proj₂ y′))
                    ((a ⊗l b) ∘l split⁺ Γ P Q) M.⟨ a′ M.∘ restrictEnv {Γ = Γ} am p₁ , b′ M.∘ restrictEnv {Γ = Γ} am p₂ ⟩
  rel-pairUR Γ P Q aS aP aQ p₁ p₂ ra rb = mkRelG λ {x} {x′} w → let sw = split⁺-W Γ P Q aS aP aQ p₁ p₂ w in
    ≈-≈R (bind-pure (split⁺-pure δ Γ P Q tt x))
      (≈R-≈ (>>=-congR (relGOf ra (proj₁ sw)) (λ r → >>=-congR (relGOf rb (proj₂ sw)) (λ r′ → ret≈R (r , r′))))
            (≈-sym (>>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} p₁ x′))
                             (λ _ → >>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} p₂ x′)) (λ _ → ≈-refl)))))

  -- the context itself, kept (a side of a split that passes it on)
  rel-ctxU : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} (a : Agree P Ψ)
           → RelG (WP a) (WP a) (lid {A = Co⁺ Γ P}) (M.id {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋})
  rel-ctxU a = mkRelG λ w → ret≈R w

  -- ★ A VARIABLE: its slot, against `projUsed`
  var-U : ∀ {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n)
        → RelU (PU.agree-pathAt {Γ = Γ} i whole) (vatP {Γ = Γ} i whole) (projUsed {Γ = Γ} i)
  var-U {Γ = Γ} i = mkRelG λ {x} {x′} w →
    ≈-≈R (vatP-pure δ {E = One} {Γ = Γ} i whole tt x)
      (≈R-≈ (ret≈R (slot-W {Γ = Γ} i whole (PU.agree-pathAt {Γ = Γ} i whole) w)) (≈-sym (projUsed-pure {Γ = Γ} i x′)))

  -- ★ A BINDER: the bound value cut to the parts the body reaches, against `bindEnv`
  bindArm-U : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {q : G.Quantity} (P : PUse (Γ SC.▸ A)) (a : Agree P (q ∷ Ψ))
            → RelG (WPA (PU.agree-tl a) ⌊ A ⌋) (WP a) (bindP {L} {One} {Γ = Γ} P) (bindEnv {Γ = Γ} {Ψ} {A} am q)
  bindArm-U P a = mkRelG λ { {x , b} {x′ , b′} (w , wb) → bind-W P a w wb }

  -- ★ AN ARM'S SHARE: the context restricted, the bound value beside it
  weakArm-U : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Ψ Ψ′ : Usage n} {A : IRTy}
                (s : P ⊑ᵖ Q) (aP : Agree P Ψ) (aQ : Agree Q Ψ′) (p : Ψ ⊑ᵘ Ψ′)
            → RelG (WPA aQ A) (WPA aP A) (weak⁺ {Γ = Γ} s ⊗l lid {A = ⟪ A ⟫})
                   M.⟨ restrictEnv {Γ = Γ} am p M.∘ M.fst {⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋} {A} , M.snd {⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋} {A} ⟩
  weakArm-U {Γ = Γ} s aP aQ p = mkRelG λ { {x , u} {x′ , u′} (w , wu) →
    ≈-≈R (≈-trans (bind-pure (weak⁺-pure δ {E = One} {Γ = Γ} s tt x)) ret-bind)
      (≈R-≈ (ret≈R (weak⁺-W {Γ = Γ} s aP aQ p w , wu))
            (≈-sym (≈-trans (bind-pure (≈-trans ret-bind (restrict-pure ρ am {Γ = Γ} p x′))) ret-bind))) }

  ------------------------------------------------------------------------
  -- ★ A LENT READ: run over a context that holds (at least) the parts it
  -- reaches, it means the read expression on the IR's restricted environment.
  ------------------------------------------------------------------------

  ReadU : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ : Usage n} (aΦ : Agree Φ Σᵘ) (p : Ψ ⊑ᵘ Σᵘ) {A : IRTy}
        → Tm L (Co⁺ Γ Φ) One ⟪ A ⟫ → M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ A → Set
  ReadU {Γ = Γ} aΦ p {A} r t′ = ∀ {x x′} → WP aΦ x x′ → Lᶜ δ r x tt ≈[ W A ] evalᴰ fmt ρ t′ (rv {Γ = Γ} p x′)

  -- ★ a path, read where it lies: its end copied out, against its elaboration
  read-path : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e)
                (q : pu e ⊑ᵖ Φ) (aΦ : Agree Φ Σᵘ) (p : Ψ ⊑ᵘ Σᵘ)
            → ReadU {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ = Ψ} aΦ p {⌊ A ⌋} (Rp {Γ = Γ} {Φ = Φ} {X = One} {C = ty A} d (pthS {L = L} {Φ = Φ} d q) bcopy) (elaborate am e)
  read-path {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ = Ψ} {A = A} {e = e} d q aΦ p {x} {x′} w =
    subst (λ z → z ≈[ W ⌊ A ⌋ ] evalᴰ fmt ρ (elaborate am e) (rv {Γ = Γ} p x′))
          (sym (lvNav-eq δ {Γ = Γ} {Φ = Φ} {B = A} {X = One} {C = ty A} (pvar d) (pcOf d) s bcopy x tt))
          (≈R-≈ (ret≈R (subst (λ v → W ⌊ A ⌋ (endv {Γ = Γ} {Φ = Φ} (pvar d) (pcOf d) s x) (projPC (pcOf d) v))
                              (sym (vvI-vvΦ {Γ = Γ} {Φ = Φ} {Ψ = Ψ} {Σᵘ = Σᵘ} (pvar d) (pcOf d) s aΦ (agree-path d) p x′))
                              (endv-W {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (pvar d) (pcOf d) s aΦ w)))
                (≈-sym (pthv-eq {Γ = Γ} {e = e} d (rv {Γ = Γ} p x′))))
    where s = pthS {L = L} {Φ = Φ} d q
  -- a result map after a read
  read-lift : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ : Usage n} {aΦ : Agree Φ Σᵘ} {p : Ψ ⊑ᵘ Σᵘ} {A B : IRTy}
                {f : LTm L ⟪ A ⟫ ⟪ B ⟫} {f′ : M.IR A B} {r : Tm L (Co⁺ Γ Φ) One ⟪ A ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ A}
            → Rel f f′ → ReadU aΦ p r t′ → ReadU aΦ p (blift f ∘l r) (f′ M.∘ t′)
  read-lift rf rr w = >>=-congR (rr w) (relOf rf)

  -- a read moved along equal result types, on both sides
  read-cast : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ : Usage n} {aΦ : Agree Φ Σᵘ} {p : Ψ ⊑ᵘ Σᵘ} {B B′ : IRTy} (e : B ≡ B′)
                {r : Tm L (Co⁺ Γ Φ) One ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B}
            → ReadU aΦ p r t′ → ReadU aΦ p (cast refl (cong ⟪_⟫ e) r) (subst (M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋) e t′)
  read-cast refl rr = rr

  -- ★ two reads over the same lent context, against the IR's pairing on two restrictions
  read-pair : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ₁ Ψ₂ : Usage n} {aΦ : Agree Φ Σᵘ} (p : (Ψ₁ +ᵘ Ψ₂) ⊑ᵘ Σᵘ) {A B : IRTy}
                {r₁ : Tm L (Co⁺ Γ Φ) One ⟪ A ⟫} {a′ : M.IR ⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋ A}
                {r₂ : Tm L (Co⁺ Γ Φ) One ⟪ B ⟫} {b′ : M.IR ⌊ ⟦ Γ ↾ Ψ₂ ⟧ᶜ ⌋ B}
            → ReadU aΦ (⊑ᵘ-trans (⊑ᵘ-+ˡ Ψ₁ Ψ₂) p) r₁ a′ → ReadU aΦ (⊑ᵘ-trans (⊑ᵘ-+ʳ Ψ₁ Ψ₂) p) r₂ b′
            → ReadU aΦ p ((r₁ ⊗l r₂) ∘l lul⁻) M.⟨ a′ M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ Ψ₂) , b′ M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ʳ Ψ₁ Ψ₂) ⟩
  read-pair {Γ = Γ} {Ψ₁ = Ψ₁} {Ψ₂} p {a′ = a′} {b′ = b′} r1 r2 {x} {x′} w =
    ≈-≈R ret-bind
      (≈R-≈ (>>=-congR (r1 w) (λ u → >>=-congR (r2 w) (λ v → ret≈R (u , v))))
            (≈-sym (>>=-cong (side (⊑ᵘ-+ˡ Ψ₁ Ψ₂) a′) (λ _ → >>=-cong (side (⊑ᵘ-+ʳ Ψ₁ Ψ₂) b′) (λ _ → ≈-refl)))))
    where
      side : ∀ {Ψ′ : Usage _} {C : IRTy} (q : Ψ′ ⊑ᵘ (Ψ₁ +ᵘ Ψ₂)) (t′ : M.IR ⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋ C)
           → evalᴰ fmt ρ (t′ M.∘ restrictEnv {Γ = Γ} am q) (rv {Γ = Γ} p x′) ≈ evalᴰ fmt ρ t′ (rv {Γ = Γ} (⊑ᵘ-trans q p) x′)
      side q t′ = ≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} q (rv {Γ = Γ} p x′)))
                          (subst (λ v → evalᴰ fmt ρ t′ (rv {Γ = Γ} q (rv {Γ = Γ} p x′)) ≈ evalᴰ fmt ρ t′ v) (sym (rv-trans {Γ = Γ} q p x′)) ≈-refl)

  -- (the whole restriction is none)
  rv-refl : ∀ {m n} {Γ : Ctx m n} (Ψ : Usage n) (x′ : ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ) → rv {Γ = Γ} (⊑ᵘ-refl Ψ) x′ ≡ x′
  rv-refl {Γ = SC.∅}       []           x′ = refl
  rv-refl {Γ = Γ SC.▸ A} (G.Zero ∷ Ψ) x′ = rv-refl {Γ = Γ} Ψ x′
  rv-refl {Γ = Γ SC.▸ A} (G.One  ∷ Ψ) x′ = cong (λ z → z , proj₂ x′) (rv-refl {Γ = Γ} Ψ (proj₁ x′))
  rv-refl {Γ = Γ SC.▸ A} (G.Many ∷ Ψ) x′ = cong (λ z → z , proj₂ x′) (rv-refl {Γ = Γ} Ψ (proj₁ x′))

  -- a value equation, under `return∞`
  ret≡ : ∀ {X : Set} {m : T∞ X} {v w : X} → m ≈ return∞ v → v ≡ w → m ≈ return∞ w
  ret≡ h refl = h

  -- ★ A FUNCTION THAT RETURNS AT ONCE: its value on the IR's side, and what the core runs of it over the lent
  -- context, which means that value applied
  FnAt : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ₁ : Usage n} {A B : Ty m} (aΦ : Agree Φ Σᵘ) (p₁ : Ψ₁ ⊑ᵘ Σᵘ)
       → Tm L (Co⁺ Γ Φ) (ty A) (ty B) → Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B) → Set
  FnAt {Γ = Γ} {A = A} {B = B} aΦ p₁ F f = ∀ {y y′} → WP aΦ y y′ →
    Σ (⟦ ⌊ A ⌋ I.⇛[ G.pure ] ⌊ B ⌋ ⟧ᴰᴵ) λ cv → (evalᴰ fmt ρ (elaborate am f) (rv {Γ = Γ} p₁ y′) ≈ return∞ cv)
      × (∀ {a a′} → W ⌊ A ⌋ a a′ → Lᶜ δ F y a ≈[ W ⌊ B ⌋ ] cv a′)

  -- ★ … APPLIED TO A READ: the core reads the argument first, the IR evaluates the function first; the function
  -- returning at once, the two orders mean the same (D250)
  read-appV : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
                (f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x : Expr Γ Ψ₂ A)
                (aΦ : Agree Φ Σᵘ) (p : (Ψ₁ +ᵘ (G.Many *ᵘ Ψ₂)) ⊑ᵘ Σᵘ) {F : Tm L (Co⁺ Γ Φ) (ty A) (ty B)} {r : Tm L (Co⁺ Γ Φ) One (ty A)}
            → FnAt {Γ = Γ} aΦ (⊑ᵘ-trans (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂)) p) F f
            → ReadU aΦ (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) r (elaborate am x)
            → ReadU aΦ p (F ∘l r) (elaborate am (app {q = G.Many} f x))
  read-appV {Γ = Γ} {Φ} {Σᵘ} {Ψ₁} {Ψ₂} {A} {B} f x aΦ p {F} {r} rf rx {y} {y′} w =
    ≈R-≈ (>>=-congR (rx w) (λ wa → proj₂ (snd (rf w)) wa)) (≈-sym irs)
    where
      q₁ = ⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂)
      q₂ = ⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))
      z = rv {Γ = Γ} p y′
      cv = fst (rf w)
      via : ∀ {Ψ′ : Usage _} {C : IRTy} (t : M.IR ⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋ C) (q : Ψ′ ⊑ᵘ (Ψ₁ +ᵘ (G.Many *ᵘ Ψ₂)))
          → evalᴰ fmt ρ (t M.∘ restrictEnv {Γ = Γ} am q) z ≈ evalᴰ fmt ρ t (rv {Γ = Γ} (⊑ᵘ-trans q p) y′)
      via t q = ≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} q z))
                        (subst (λ v → evalᴰ fmt ρ t (rv {Γ = Γ} q z) ≈ evalᴰ fmt ρ t v) (sym (rv-trans {Γ = Γ} q p y′)) ≈-refl)
      irs : evalᴰ fmt ρ (elaborate am (app {q = G.Many} f x)) z ≈ (evalᴰ fmt ρ (elaborate am x) (rv {Γ = Γ} (⊑ᵘ-trans q₂ p) y′) >>=∞ cv)
      irs = ≈-trans (>>=-cong (bind-pure (≈-trans (via (elaborate am f) q₁) (proj₁ (snd (rf w))))) (λ _ → ≈-refl))
                    (≈-trans (bind-assoc _ _ _) (>>=-cong (via (elaborate am x) q₂) (λ _ → ret-bind)))

  -- a function's term that means a value at once, called on an argument beside it
  callAt : ∀ {E : LTy} {A B : IRTy} (t : Tm L E One ⟪ A I.⇛[ G.pure ] B ⟫) {e : ⟦ E ⟧} {cv : ⟦ A I.⇛[ G.pure ] B ⟧ᴰᴵ}
         → Lᶜ δ t e tt ≈[ W (A I.⇛[ G.pure ] B) ] return∞ cv → ∀ {a a′} → W A a a′
         → Lᶜ δ (apω {g = grade G.pure} {⟪ A ⟫} {⟪ B ⟫} ∘l (t ⊗l lid) ∘l lul⁻) e a ≈[ W B ] cv a′
  callAt {A = A} {B} t {cv = cv} h {a} {a′} wa =
    ≈-≈R (>>=-cong ret-bind (λ _ → ≈-refl))
      (≈R-≈ (>>=-congR {R = λ u u′ → W (A I.⇛[ G.pure ] B) (fst u) (proj₁ u′) × W A (snd u) (proj₂ u′)}
                       (>>=-congR h (λ wk → ≈-≈R ret-bind (ret≈R (wk , wa)))) (λ { (wf , wb) → wf wb }))
            (≈-trans (>>=-cong ret-bind (λ _ → ≈-refl)) ret-bind))

  -- … the term over a path's end
  callPath : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {Φ : PUse Γ} {X : Ty m} {A B : IRTy} {x : Expr Γ Ψ X} (px : Pth x) (s : pathPU px ⊑ᵖ Φ)
             (t : Tm L (ty X) One ⟪ A I.⇛[ G.pure ] B ⟫) {y : ⟦ Co⁺ Γ Φ ⟧} {cv : ⟦ A I.⇛[ G.pure ] B ⟧ᴰᴵ}
           → Lᶜ δ (Rp {Γ = Γ} px s t) y tt ≈[ W (A I.⇛[ G.pure ] B) ] return∞ cv → ∀ {a a′} → W A a a′
           → Lᶜ δ (Rp {Γ = Γ} px s (apω {g = grade G.pure} {⟪ A ⟫} {⟪ B ⟫} ∘l (t ⊗l lid) ∘l lul⁻)) y a ≈[ W B ] cv a′
  callPath {Γ = Γ} {Φ = Φ} {B = B} px s t {y} h {a} wa =
    subst (λ z → z ≈[ W B ] _) (sym (lvNav-eq δ {Γ = Γ} {Φ = Φ} (pvar px) (pcOf px) s (apω {g = grade G.pure} {⟪ _ ⟫} {⟪ B ⟫} ∘l (t ⊗l lid) ∘l lul⁻) y a))
          (callAt t (subst (λ z → z ≈[ _ ] _) (lvNav-eq δ {Γ = Γ} {Φ = Φ} (pvar px) (pcOf px) s t y tt) h) wa)

  -- ★ A LENT CALL: a closure read off a path, applied to a read argument, against
  -- the application (the IR builds the closure first; its elaboration returns at once)
  read-app : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ₁ Ψ₂ : Usage n} {A B : Ty m}
               {f : Expr Γ Ψ₁ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (pf : Pth f) (x : Expr Γ Ψ₂ A)
               (sf : pathPU pf ⊑ᵖ Φ) (aΦ : Agree Φ Σᵘ) (p : (Ψ₁ +ᵘ (G.Many *ᵘ Ψ₂)) ⊑ᵘ Σᵘ) {r : Tm L (Co⁺ Γ Φ) One (ty A)}
           → ReadU aΦ (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) r (elaborate am x)
           → ReadU aΦ p (Rp {Γ = Γ} {Φ = Φ} {X = ty A} {C = ty B} pf sf (bev {g = grade G.pure}) ∘l r) (elaborate am (app {q = G.Many} f x))
  read-app {Γ = Γ} {Φ} {Σᵘ} {Ψ₁} {Ψ₂} {A} {B} {f} pf x sf aΦ p {r} rx =
    read-appV {Γ = Γ} f x aΦ p {F = Rp {Γ = Γ} {Φ = Φ} {X = ty A} {C = ty B} pf sf (bev {g = grade G.pure})} {r = r} at-path rx
    where
      p₁ = ⊑ᵘ-trans (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂)) p
      at-path : FnAt {Γ = Γ} aΦ p₁ (Rp {Γ = Γ} {Φ = Φ} {X = ty A} {C = ty B} pf sf (bev {g = grade G.pure})) f
      at-path {y} {y′} w =
        projPC (pcOf pf) (vvΦ {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (pvar pf) (pcOf pf) sf aΦ y′)
        , (ret≡ (pthv-eq {Γ = Γ} {e = f} pf (rv {Γ = Γ} p₁ y′))
                (cong (projPC (pcOf pf)) (vvI-vvΦ {Γ = Γ} {Φ = Φ} (pvar pf) (pcOf pf) sf aΦ (agree-path pf) p₁ y′))
          , λ {a} wa → subst (λ z → z ≈[ W ⌊ B ⌋ ] _) (sym (lvNav-eq δ {Γ = Γ} {Φ = Φ} (pvar pf) (pcOf pf) sf (bev {g = grade G.pure}) y a))
                             (endv-W {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (pvar pf) (pcOf pf) sf aΦ w wa))

  -- a read against another IR term that means the same on the environments the two restrictions give
  readU-≈ : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ Ψ′ : Usage n} {aΦ : Agree Φ Σᵘ} {p : Ψ ⊑ᵘ Σᵘ} {p′ : Ψ′ ⊑ᵘ Σᵘ} {A : IRTy}
              {r : Tm L (Co⁺ Γ Φ) One ⟪ A ⟫} {t : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ A} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋ A}
          → ReadU aΦ p r t → (∀ y′ → evalᴰ fmt ρ t (rv {Γ = Γ} p y′) ≈ evalᴰ fmt ρ t′ (rv {Γ = Γ} p′ y′)) → ReadU aΦ p′ r t′
  readU-≈ rr e {y} {y′} w = ≈R-≈ (rr w) (e y′)

  -- ★ plan 0.159 (rd-call): an application whose function returns at once a value meaning `c`, whatever
  -- the environment, is `c` after the argument
  irs-F : ∀ {m n} {Γ : Ctx m n} {Σᵘ Ψ₁ Ψ₂ : Usage n} {X Y : IRTy}
            (F : M.IR ⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋ (X I.⇛[ G.pure ] Y)) (Xe : M.IR ⌊ ⟦ Γ ↾ Ψ₂ ⟧ᶜ ⌋ X) (p : (Ψ₁ +ᵘ (G.Many *ᵘ Ψ₂)) ⊑ᵘ Σᵘ)
            (c : M.IR X Y) (fv : ⟦ X I.⇛[ G.pure ] Y ⟧ᴰᴵ)
        → (∀ z → evalᴰ fmt ρ (F M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))) z ≈ return∞ fv)
        → (∀ b → fv b ≈ evalᴰ fmt ρ c b)
        → ∀ y′ → evalᴰ fmt ρ (c M.∘ Xe) (rv {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) y′)
               ≈ evalᴰ fmt ρ (M.apply M.∘ M.⟨ F M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))
                                           , Xe M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) ⟩) (rv {Γ = Γ} p y′)
  irs-F {Γ = Γ} {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} F Xe p c fv hf hc y′ =
    let q₂ = ⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))
        z = rv {Γ = Γ} p y′
        xs = ≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} q₂ z))
                     (subst (λ v → evalᴰ fmt ρ Xe (rv {Γ = Γ} q₂ z) ≈ evalᴰ fmt ρ Xe v) (sym (rv-trans {Γ = Γ} q₂ p y′)) ≈-refl)
    in ≈-sym (≈-trans (≈-trans (>>=-cong (bind-pure (hf z)) (λ _ → ≈-refl)) (≈-trans (bind-assoc _ _ _) (>>=-cong xs (λ _ → ret-bind))))
                      (>>=-cong ≈-refl hc))

  -- ★ plan 0.159 (rd-call): a call applied to a read, against the application of a function that returns
  -- at once a value meaning the call (along the arrows' equation a reference's coercion erases to)
  read-callG : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ₁ Ψ₂ : Usage n} {aΦ : Agree Φ Σᵘ} {X Y X′ Y′ : IRTy}
                 (e : (X′ I.⇛[ G.pure ] Y′) ≡ (X I.⇛[ G.pure ] Y)) (p : (Ψ₁ +ᵘ (G.Many *ᵘ Ψ₂)) ⊑ᵘ Σᵘ)
                 {t : LTm L ⟪ X′ ⟫ ⟪ Y′ ⟫} {c : M.IR X′ Y′} (F : M.IR ⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋ (X′ I.⇛[ G.pure ] Y′)) (fv : ⟦ X′ I.⇛[ G.pure ] Y′ ⟧ᴰᴵ)
                 {r : Tm L (Co⁺ Γ Φ) One ⟪ X ⟫} {Xe : M.IR ⌊ ⟦ Γ ↾ Ψ₂ ⟧ᶜ ⌋ X}
             → Rel t c
             → (∀ z → evalᴰ fmt ρ (F M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))) z ≈ return∞ fv)
             → (∀ b → fv b ≈ evalᴰ fmt ρ c b)
             → ReadU aΦ (⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p) r Xe
             → ReadU aΦ p (blift (fnCast (cong ⟪_⟫ e) t) ∘l r)
                     (M.apply M.∘ M.⟨ subst (M.IR ⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋) e F M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))
                                   , Xe M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) ⟩)
  read-callG {Γ = Γ} {Φ} {Σᵘ} {Ψ₁} {Ψ₂} {aΦ} refl p {t} {c} F fv {r} {Xe} rt hf hc rr =
    readU-≈ {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {Ψ = Ψ₂} {Ψ′ = Ψ₁ +ᵘ (G.Many *ᵘ Ψ₂)} {aΦ = aΦ} {p = ⊑ᵘ-trans (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) p} {p′ = p}
            {r = blift t ∘l r} {t = c M.∘ Xe}
            {t′ = M.apply M.∘ M.⟨ F M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂)) , Xe M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂))) ⟩}
            (read-lift {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} {aΦ = aΦ} {f = t} {f′ = c} {r = r} {t′ = Xe} rt rr) (irs-F {Γ = Γ} F Xe p c fv hf hc)

  -- ★ D522 (c): A FUNCTION WITH NO SHARE APPLIED TO A PATH, READ IN PLACE: a core term over
  -- the path's end that means a closure `K` applied to it, `K` related to the function's
  -- elaboration; against the application (the IR builds the closure first, then reads the path)
  read-closed : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ Ψ₂ : Usage n} {A B : Ty m}
                  (f : Expr Γ zeroUsage (A ⇒[ G.mk-kind G.Many G.pure ] B)) (x x′ : Expr Γ Ψ₂ A) (px : Pth x′)
                  (hx : elaborate am x ≡ elaborate am x′)
                  (sx : pathPU px ⊑ᵖ Φ) (aΦ : Agree Φ Σᵘ) (p : (zeroUsage +ᵘ (G.Many *ᵘ Ψ₂)) ⊑ᵘ Σᵘ)
                  (t : Tm L (ty A) One (ty B)) {K : LTm L One (ty (A ⇒[ G.mk-kind G.Many G.pure ] B))}
              → (∀ z → Lᶜ δ K tt tt ≈[ W (⌊ A ⌋ I.⇛[ G.pure ] ⌊ B ⌋) ] evalᴰ fmt ρ (elaborate am f M.∘ restrictEnv {Γ = Γ} am (⊑ᵘ-+ˡ zeroUsage (G.Many *ᵘ Ψ₂))) z)
              → (∀ v → Lᶜ δ t v tt ≈ (Lᶜ δ K tt tt >>=∞ λ cl → Lᶜ δ (apω {E = One} {g = act} {ty A} {ty B}) tt (cl , v)))
              → ReadU aΦ p (Rp {Γ = Γ} {Φ = Φ} {X = One} {C = ty B} px sx t) (elaborate am (app {q = G.Many} f x))
  read-closed {Γ = Γ} {Φ} {Σᵘ} {Ψ₂} {A} {B} f x x′ px hx sx aΦ p t {K} hK ht {y} {y′} w =
    ≈-≈R (≈-trans (subst (λ z′ → Lᶜ δ (Rp {Γ = Γ} {Φ = Φ} {X = One} {C = ty B} px sx t) y tt ≈ z′)
                         (lvNav-eq δ {Γ = Γ} {Φ = Φ} (pvar px) (pcOf px) sx t y tt) ≈-refl)
                  (ht (endv {Γ = Γ} {Φ = Φ} (pvar px) (pcOf px) sx y)))
      (≈R-≈ (>>=-congR (hK z) (λ wc → relOf (rel-apω {π = G.pure} {⌊ A ⌋} {⌊ B ⌋}) (wc , wx))) (≈-sym irs))
    where
      q₁ = ⊑ᵘ-+ˡ zeroUsage (G.Many *ᵘ Ψ₂)
      q₂ = ⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ zeroUsage (G.Many *ᵘ Ψ₂))
      z = rv {Γ = Γ} p y′
      cv = projPC (pcOf px) (vvΦ {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (pvar px) (pcOf px) sx aΦ y′)
      wx = endv-W {Γ = Γ} {Φ = Φ} {Σᵘ = Σᵘ} (pvar px) (pcOf px) sx aΦ w
      xc′ : evalᴰ fmt ρ (elaborate am x′ M.∘ restrictEnv {Γ = Γ} am q₂) z ≈ return∞ cv
      xc′ = ≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} q₂ z))
             (ret≡ (pthv-eq {Γ = Γ} {e = x′} px (rv {Γ = Γ} q₂ z))
                   (cong (projPC (pcOf px))
                         (trans (cong (vvI {Γ = Γ} (pvar px) (agree-path px)) (sym (rv-trans {Γ = Γ} q₂ p y′)))
                                (vvI-vvΦ {Γ = Γ} {Φ = Φ} (pvar px) (pcOf px) sx aΦ (agree-path px) (⊑ᵘ-trans q₂ p) y′))))
      xc : evalᴰ fmt ρ (elaborate am x M.∘ restrictEnv {Γ = Γ} am q₂) z ≈ return∞ cv
      xc = subst (λ T′ → evalᴰ fmt ρ (T′ M.∘ restrictEnv {Γ = Γ} am q₂) z ≈ return∞ cv) (sym hx) xc′
      irs : evalᴰ fmt ρ (elaborate am (app {q = G.Many} f x)) z
            ≈ (evalᴰ fmt ρ (elaborate am f M.∘ restrictEnv {Γ = Γ} am q₁) z >>=∞ λ c′ → evalᴰ fmt ρ (M.apply {⌊ A ⌋} {⌊ B ⌋} {G.pure}) (c′ , cv))
      irs = ≈-trans (bind-assoc _ _ _) (>>=-cong ≈-refl (λ c′ → ≈-trans (>>=-cong (bind-pure xc) (λ _ → ≈-refl)) ret-bind))

  -- ★ A SCRUTINEE READ IN PLACE: the read over the lent context, the kept share beside it
  rel-lentG : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Φᵘ Σᵘ Ψs : Usage n} {S : IRTy}
                (s : P ⊑ᵖ Q) (aP : Agree P Φᵘ) (aQ : Agree Q Σᵘ) (pc : Φᵘ ⊑ᵘ Σᵘ) (pr : Ψs ⊑ᵘ Σᵘ)
                {r : Tm L (Co⁺ Γ Q) One ⟪ S ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψs ⟧ᶜ ⌋ S}
            → ReadU aQ pr r t′
            → RelG (WP aQ) (λ c c′ → WP aP (fst c) (proj₁ c′) × W S (snd c) (proj₂ c′))
                   ((weak⁺ {L} {One} {Γ = Γ} s ⊗l lid) ∘l lend (bsnd r) ∘l ρl⁻) M.⟨ restrictEnv {Γ = Γ} am pc , t′ M.∘ restrictEnv {Γ = Γ} am pr ⟩
  rel-lentG {Γ = Γ} s aP aQ pc pr {r} rd = mkRelG λ {x} {x′} w →
    ≈-≈R (≈-trans (>>=-cong ret-bind (λ _ → ≈-refl))
           (≈-trans (bind-assoc (Lᶜ δ r x tt) _ _)
             (>>=-cong ≈-refl (λ v → ≈-trans ret-bind (≈-trans (bind-pure (weak⁺-pure δ {E = One} {Γ = Γ} s tt x)) ret-bind)))))
      (≈R-≈ (>>=-congR (rd w) (λ u → ret≈R (weak⁺-W {Γ = Γ} s aP aQ pc w , u)))
            (≈-sym (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} pc x′))
                            (>>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} pr x′)) (λ _ → ≈-refl)))))

  -- ★ A SCRUTINEE SPLIT OFF: the scrutinee on its share, the arms' share beside it
  rel-swapSplitU : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) {Σᵘ Ψs Φᵘ : Usage n}
                     (aS : Agree (P +ᵖ Q) Σᵘ) (aP : Agree P Ψs) (aQ : Agree Q Φᵘ) (p₁ : Ψs ⊑ᵘ Σᵘ) (p₂ : Φᵘ ⊑ᵘ Σᵘ) {S : IRTy}
                     {t : LTm L (Co⁺ Γ P) ⟪ S ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψs ⟧ᶜ ⌋ S}
                 → RelU aP t t′
                 → RelG (WP aS) (λ c c′ → WP aQ (fst c) (proj₁ c′) × W S (snd c) (proj₂ c′))
                        ((lid ⊗l t) ∘l lswap ∘l split⁺ Γ P Q) M.⟨ restrictEnv {Γ = Γ} am p₂ , t′ M.∘ restrictEnv {Γ = Γ} am p₁ ⟩
  rel-swapSplitU Γ P Q aS aP aQ p₁ p₂ rt = mkRelG λ {x} {x′} w → let sw = split⁺-W Γ P Q aS aP aQ p₁ p₂ w in
    ≈-≈R (≈-trans (bind-pure (bind-pure (split⁺-pure δ Γ P Q tt x))) ret-bind)
      (≈R-≈ (>>=-congR (relGOf rt (proj₁ sw)) (λ u → ret≈R (proj₂ sw , u)))
            (≈-sym (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} p₂ x′))
                            (>>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} p₁ x′)) (λ _ → ≈-refl)))))

  -- the lent form's run: the read, then the kept share beside it
  private
    lent-≈ : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {S : LTy} (s : P ⊑ᵖ Q) (r : Tm L (Co⁺ Γ Q) One S) (x : ⟦ Co⁺ Γ Q ⟧)
           → Lᶜ δ ((weak⁺ {L} {One} {Γ = Γ} s ⊗l lid) ∘l lend (bsnd r) ∘l ρl⁻) tt x
             ≈ (Lᶜ δ r x tt >>=∞ λ v → return∞ (wv⁺ {Γ = Γ} s x , v))
    lent-≈ {Γ = Γ} s r x =
      ≈-trans (>>=-cong ret-bind (λ _ → ≈-refl))
        (≈-trans (bind-assoc (Lᶜ δ r x tt) _ _)
          (>>=-cong ≈-refl (λ v → ≈-trans ret-bind (≈-trans (bind-pure (weak⁺-pure δ {E = One} {Γ = Γ} s tt x)) ret-bind))))

  -- ★ A PAIR WHOSE FIRST COMPONENT IS READ IN PLACE: the read over the lent
  -- context, then the second component on its share
  -- ★ D522 (A1): a run related to a value is a value
  retInvB : ∀ {X Y : Set} {R : X → Y → Set} {y : Y} (b : Tr.T (X ⊎ T∞ X)) → BlR R b (Tr.ret (inj₁ y))
          → Σ X (λ x → (b ≡ Tr.ret (inj₁ x)) × R x y)
  retInvB _ (≈retR {x = x} r) = x , (refl , r)

  ≈-ofBlock : ∀ {X : Set} {m : T∞ X} {x : X} → block m ≡ Tr.ret (inj₁ x) → m ≈ return∞ x
  _≈_.block≈ (≈-ofBlock {x = x} e) = Relation.Binary.PropositionalEquality.subst (λ b → Bl b (Tr.ret (inj₁ x))) (Relation.Binary.PropositionalEquality.sym e) ≈ret

  ret-inv : ∀ {X Y : Set} {R : X → Y → Set} {m : T∞ X} {y : Y} → m ≈[ R ] return∞ y → Σ X (λ x → (m ≈ return∞ x) × R x y)
  ret-inv {m = m} h = fst q , (≈-ofBlock (proj₁ (snd q)) , proj₂ (snd q))
    where q = retInvB (block m) (_≈[_]_.blockR h)

  -- ★ D522 (A1): A PAIR, ITS SECOND COMPONENT READ IN PLACE FIRST. The read returns at once
  -- (its elaboration does: `hb`), so it commutes with the first component (D250): the IR's
  -- first-then-second meets the core's read-then-first
  rel-pairRU : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Σᵘ Ψ₁ Ψ₂ : Usage n} {A B : IRTy}
                 (s : P ⊑ᵖ Q) (aP : Agree P Ψ₁) (aQ : Agree Q Σᵘ) (p₁ : Ψ₁ ⊑ᵘ Σᵘ) (p₂ : Ψ₂ ⊑ᵘ Σᵘ)
                 {t : LTm L (Co⁺ Γ P) ⟪ A ⟫} {a′ : M.IR ⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋ A}
                 {r : Tm L (Co⁺ Γ Q) One ⟪ B ⟫} {b′ : M.IR ⌊ ⟦ Γ ↾ Ψ₂ ⟧ᶜ ⌋ B} {bv : ⟦ ⌊ ⟦ Γ ↾ Ψ₂ ⟧ᶜ ⌋ ⟧ᴰᴵ → ⟦ B ⟧ᴰᴵ}
             → RelU aP t a′ → ReadU aQ p₂ r b′ → (∀ z → evalᴰ fmt ρ b′ z ≈ return∞ (bv z))
             → RelU aQ ((t ⊗l lid) ∘l ((weak⁺ {L} {One} {Γ = Γ} s ⊗l lid) ∘l lend (bsnd r) ∘l ρl⁻))
                       M.⟨ a′ M.∘ restrictEnv {Γ = Γ} am p₁ , b′ M.∘ restrictEnv {Γ = Γ} am p₂ ⟩
  rel-pairRU {Γ = Γ} s aP aQ p₁ p₂ {t} {a′} {r} {b′} {bv} rt rd hb = mkRelG λ {x} {x′} w →
    let q = ret-inv (≈R-≈ (rd w) (hb (rv {Γ = Γ} p₂ x′))) in
    ≈-≈R (≈-trans (>>=-cong (≈-trans (lent-≈ {Γ = Γ} s r x) (≈-trans (>>=-cong (proj₁ (snd q)) (λ _ → ≈-refl)) ret-bind)) (λ _ → ≈-refl))
                  (≈-trans ret-bind (>>=-cong ≈-refl (λ _ → ret-bind))))
      (≈R-≈ (>>=-congR (relGOf rt (weak⁺-W {Γ = Γ} s aP aQ p₁ w)) (λ wa → ret≈R (wa , proj₂ (snd q))))
            (≈-sym (>>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} p₁ x′))
                             (λ _ → ≈-trans (>>=-cong (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} p₂ x′)) (hb _)) (λ _ → ≈-refl)) ret-bind))))

  rel-pairLU : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Σᵘ Ψ₁ Ψ₂ : Usage n} {A B : IRTy}
                 (s : P ⊑ᵖ Q) (aP : Agree P Ψ₂) (aQ : Agree Q Σᵘ) (p₁ : Ψ₁ ⊑ᵘ Σᵘ) (p₂ : Ψ₂ ⊑ᵘ Σᵘ)
                 {r : Tm L (Co⁺ Γ Q) One ⟪ A ⟫} {a′ : M.IR ⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋ A}
                 {t : LTm L (Co⁺ Γ P) ⟪ B ⟫} {b′ : M.IR ⌊ ⟦ Γ ↾ Ψ₂ ⟧ᶜ ⌋ B}
             → ReadU aQ p₁ r a′ → RelU aP t b′
             → RelU aQ ((lid ⊗l t) ∘l lswap ∘l ((weak⁺ {L} {One} {Γ = Γ} s ⊗l lid) ∘l lend (bsnd r) ∘l ρl⁻))
                       M.⟨ a′ M.∘ restrictEnv {Γ = Γ} am p₁ , b′ M.∘ restrictEnv {Γ = Γ} am p₂ ⟩
  rel-pairLU {Γ = Γ} s aP aQ p₁ p₂ {r} {t = t} rd rt = mkRelG λ {x} {x′} w →
    ≈-≈R (≈-trans (>>=-cong (>>=-cong (lent-≈ {Γ = Γ} s r x) (λ _ → ≈-refl)) (λ _ → ≈-refl))
           (≈-trans (bind-assoc _ _ _)
             (≈-trans (bind-assoc (Lᶜ δ r x tt) _ _)
               (>>=-cong ≈-refl (λ v → ≈-trans ret-bind (≈-trans ret-bind ret-bind))))))
      (≈R-≈ (>>=-congR (rd w) (λ u → >>=-congR (relGOf rt (weak⁺-W {Γ = Γ} s aP aQ p₂ w)) (λ u′ → ret≈R (u , u′))))
            (≈-sym (>>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} p₁ x′))
                             (λ _ → >>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} p₂ x′)) (λ _ → ≈-refl)))))

  -- the binder's whole argument, where the body uses it
  hdw-one : ∀ {m n} {Γ : Ctx m n} {A : Ty m} {Ψ : Usage n} (P : PUse (Γ SC.▸ A)) → Agree P (G.One ∷ Ψ) → Agree {Γ = Γ SC.▸ A} (just (whole {A = A}) ∷ tlP P) (G.One ∷ Ψ)
  hdw-one (just u ∷ P) (ag-one ∷ a) = ag-one ∷ a

  hdw-many : ∀ {m n} {Γ : Ctx m n} {A : Ty m} {Ψ : Usage n} (P : PUse (Γ SC.▸ A)) → Agree P (G.Many ∷ Ψ) → Agree {Γ = Γ SC.▸ A} (just (whole {A = A}) ∷ tlP P) (G.Many ∷ Ψ)
  hdw-many (just u ∷ P) (ag-many ∷ a) = ag-many ∷ a

  -- ★ A LAMBDA WHOSE BODY IS A READ: the closure reads its captures lent beside the
  -- argument, then frees the argument; against `curry` of what the read means
  rel-readCloU : ∀ {m n} {Γ : Ctx m n} {T : PUse Γ} {Ψ : Usage n} {A B : IRTy} (π : G.Purity) (aT : Agree T Ψ)
                   {r : Tm L (Co⁺ Γ T ⊗t ⟪ A ⟫) One ⟪ B ⟫} (ρr : Blk r) {b′ : M.IR (⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ I.* A) B}
               → (∀ {x x′ u u′} → WP aT x x′ → W A u u′ → Lᶜ δ r (x , u) tt ≈[ W B ] evalᴰ fmt ρ b′ (x′ , u′))
               → RelU aT (readClo rs π r ρr) (M.curry {π = π} b′)
  rel-readCloU {Γ = Γ} {T} {Ψ} {A} {B} π aT {r} ρr {b′} h = mkRelG (relGOf (rel-cloLU π {Γ = Γ} {P = T} {Ψ = Ψ} {a = aT} {A = A} {B = B} {b′ = b′} _ λ {x} {x′} w {u} {u′} wu →
    ≈-≈R (≈-blk refl (≈-trans (bind-assoc (Lᶜ δ r (x , u) tt) _ _)
                       (≈-trans (>>=-cong ≈-refl (λ v → ≈-blk refl ≈-refl)) bind-return)))
         (h w wu)))

  -- ★ A TERM ON A RESTRICTED SHARE, beside a value it passes on (a branch's arm)
  rel-sideWU : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Ψ Ψ′ : Usage n} {A B : IRTy}
                 (s : P ⊑ᵖ Q) (aP : Agree P Ψ) (aQ : Agree Q Ψ′) (p : Ψ ⊑ᵘ Ψ′)
                 {t : LTm L (Co⁺ Γ P) ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B}
             → RelU aP t t′
             → RelG (WPA aQ A) (λ y y′ → W B (fst y) (proj₁ y′) × W A (snd y) (proj₂ y′))
                    ((t ∘l weak⁺ {L} {One} {Γ = Γ} s) ⊗l lid {A = ⟪ A ⟫})
                    M.⟨ (t′ M.∘ restrictEnv {Γ = Γ} am p) M.∘ M.fst {⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋} {A} , M.snd {⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋} {A} ⟩
  rel-sideWU {Γ = Γ} s aP aQ p {t} rt = mkRelG λ { {x , u} {x′ , u′} (w , wu) →
    ≈-≈R (≈-trans (>>=-cong (bind-pure (weak⁺-pure δ {E = One} {Γ = Γ} s tt x)) (λ _ → ret-bind)) ≈-refl)
      (≈R-≈ (>>=-congR (relGOf rt (weak⁺-W {Γ = Γ} s aP aQ p w)) (λ r → ret≈R (r , wu)))
            (≈-sym (>>=-cong (≈-trans ret-bind (bind-pure (restrict-pure ρ am {Γ = Γ} p x′))) (λ _ → ret-bind)))) }

  -- ★ A TERM AFTER A RESTRICTION of the context, against the IR's restriction
  rel-weakU : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Ψ Ψ′ : Usage n} (s : P ⊑ᵖ Q) (aP : Agree P Ψ) (aQ : Agree Q Ψ′) (p : Ψ ⊑ᵘ Ψ′)
                {B : IRTy} {t : LTm L (Co⁺ Γ P) ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B}
            → RelU aP t t′ → RelU aQ (t ∘l weak⁺ {L} {One} {Γ = Γ} s) (t′ M.∘ restrictEnv {Γ = Γ} am p)
  rel-weakU {Γ = Γ} s aP aQ p rt = mkRelG λ {x} {x′} w →
    ≈-≈R (bind-pure (weak⁺-pure δ {E = One} {Γ = Γ} s tt x))
      (≈R-≈ (relGOf rt (weak⁺-W {Γ = Γ} s aP aQ p w)) (≈-sym (bind-pure (restrict-pure ρ am {Γ = Γ} p x′))))

  -- ★ AN ERASED BINDER: the context as it is, against no step at all
  bind0-G : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} (P : PUse (Γ SC.▸ A)) (h : hdP P ≡ nothing) (a : Agree P (G.Zero ∷ Ψ))
          → RelG (WP (PU.agree-tl a)) (WP a) (bind0 rs {Γ = Γ} P h) (M.id {⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋})
  bind0-G (nothing ∷ P) refl (ag-zero ∷ a) = mkRelG λ w → ret≈R w

  -- the whole argument beside the captures, related
  hdw-one-W : ∀ {m n} {Γ : Ctx m n} {A : Ty m} {Ψ : Usage n} (P : PUse (Γ SC.▸ A)) (a : Agree P (G.One ∷ Ψ))
            → ∀ {x x′ u u′} → WP (PU.agree-tl a) x x′ → W ⌊ A ⌋ u u′ → WP {Γ = Γ SC.▸ A} (hdw-one P a) (x , u) (x′ , u′)
  hdw-one-W (just u₀ ∷ P) (ag-one ∷ a) w wu = w , wu

  hdw-many-W : ∀ {m n} {Γ : Ctx m n} {A : Ty m} {Ψ : Usage n} (P : PUse (Γ SC.▸ A)) (a : Agree P (G.Many ∷ Ψ))
             → ∀ {x x′ u u′} → WP (PU.agree-tl a) x x′ → W ⌊ A ⌋ u u′ → WP {Γ = Γ SC.▸ A} (hdw-many P a) (x , u) (x′ , u′)
  hdw-many-W (just u₀ ∷ P) (ag-many ∷ a) w wu = w , wu

  ------------------------------------------------------------------------
  -- ★ A DEFINITION'S ENVIRONMENT: the whole context cut to the parts its body
  -- reaches, against the IR's erasure to the variables its usage keeps.
  ------------------------------------------------------------------------

  ev⁺ : ∀ {m n} (Γ : Ctx m n) (P : PUse Γ) → ⟦ ⟪ ⌊ ⟦ Γ ⟧ᶜ ⌋ ⟫ ⟧ → ⟦ Co⁺ Γ P ⟧
  ev⁺ Γ P = ⟦ eraseR {d = false} Γ P ⟧ᵛ

  ev⁺-pure : ∀ {m n} (Γ : Ctx m n) (P : PUse Γ) → Pure δ (eraseL⁺ {L} {One} Γ P) (ev⁺ Γ P)
  ev⁺-pure Γ P = rt-pure δ {d = false} {E = One} (eraseR Γ P)

  -- the IR's erasure, as a value
  rv-er : ∀ {m n} (Γ : Ctx m n) (Ψ : Usage n) → ⟦ ⌊ ⟦ Γ ⟧ᶜ ⌋ ⟧ᴰᴵ → ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ
  rv-er SC.∅          []           x = x
  rv-er (Γ SC.▸ A) (G.Zero ∷ Ψ) x = rv-er Γ Ψ (proj₁ x)
  rv-er (Γ SC.▸ A) (G.One  ∷ Ψ) x = rv-er Γ Ψ (proj₁ x) , proj₂ x
  rv-er (Γ SC.▸ A) (G.Many ∷ Ψ) x = rv-er Γ Ψ (proj₁ x) , proj₂ x

  eraseCtx-pure : ∀ {m n} (Γ : Ctx m n) (Ψ : Usage n) (x : ⟦ ⌊ ⟦ Γ ⟧ᶜ ⌋ ⟧ᴰᴵ) → evalᴰ fmt ρ (eraseCtx {Γ = Γ} am Ψ) x ≈ return∞ (rv-er Γ Ψ x)
  eraseCtx-pure SC.∅          []           x = ≈-refl
  eraseCtx-pure (Γ SC.▸ A) (G.Zero ∷ Ψ) x = ≈-trans ret-bind (eraseCtx-pure Γ Ψ (proj₁ x))
  eraseCtx-pure (Γ SC.▸ A) (G.One  ∷ Ψ) x =
    ≈-trans (bind-pure (≈-trans ret-bind (eraseCtx-pure Γ Ψ (proj₁ x)))) ret-bind
  eraseCtx-pure (Γ SC.▸ A) (G.Many ∷ Ψ) x =
    ≈-trans (bind-pure (≈-trans ret-bind (eraseCtx-pure Γ Ψ (proj₁ x)))) ret-bind

  er⁺-W : ∀ {m n} (Γ : Ctx m n) (P : PUse Γ) {Ψ : Usage n} (a : Agree P Ψ) {x x′}
        → W ⌊ ⟦ Γ ⟧ᶜ ⌋ x x′ → WP a (ev⁺ Γ P x) (rv-er Γ Ψ x′)
  er⁺-W SC.∅          []            []            w        = w
  er⁺-W (Γ SC.▸ A) (nothing ∷ P) (ag-zero ∷ a) (w , _)  = er⁺-W Γ P a w
  er⁺-W (Γ SC.▸ A) (just u ∷ P)  (ag-one ∷ a)  (w , wa) = er⁺-W Γ P a w , cut-W u wa
  er⁺-W (Γ SC.▸ A) (just u ∷ P)  (ag-many ∷ a) (w , wa) = er⁺-W Γ P a w , cut-W u wa

  -- ★ the law
  rel-eraseU : ∀ {m n} (Γ : Ctx m n) (P : PUse Γ) {Ψ : Usage n} (a : Agree P Ψ)
             → RelG (W ⌊ ⟦ Γ ⟧ᶜ ⌋) (WP a) (eraseL⁺ {L} {One} Γ P) (eraseCtx {Γ = Γ} am Ψ)
  rel-eraseU Γ P {Ψ} a = mkRelG λ {x} {x′} w →
    ≈-≈R (ev⁺-pure Γ P tt x) (≈R-≈ (ret≈R (er⁺-W Γ P a w)) (≈-sym (eraseCtx-pure Γ Ψ x′)))
