-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.Now.AtOnce — D481 (B1), D523 (A1): WHAT EVALUATES AT ONCE DOES SO IN THE IR — a
-- value, no event, whatever the environment: the evidence the bridge reads off an expression (`Translate.Im`,
-- `ImF`, `Pth`, `FA`, `PRd`) against its elaboration. So a case combinator's arms may be built in the branch,
-- and a pair's second component read first (`MeaningProof`). (`Now.Closed`: what uses nothing of the context.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.Now.AtOnce (fmt : TargetNum) (ans : FFIAnswers) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality.Core using (subst; sym)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Data.Product.Base using (proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty; Type; _⇒[_]_; _+_; μ; WFFun; KCtx; Fun)
import Once.Spec.Type as ST
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; []; _*ᵘ_; _⊑ᵘ_)
open import Once.Context using (⟦_⟧ᶜ; _↾_; ⊑ᵘ-+ˡ; ⊑ᵘ-+ʳ; ⊑ᵘ-trans; ⊑ᵘ-*One; ⊑ᵘ-*Many)
open import Once.IRTy using (⌊_⌋)
import Once.IR as M
open import Once.Surface.Elaborate using (restrictEnv; projUsed; elaborate; numIR; distribute; distribIR)
import Once.Spec.Theory as Th
open import Once.Surface.Syntax
open import Once.Spec.Sub using (_<:_; sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
open import Once.Surface.CoerceIR using (coeIR; runCoe-dec; voidFree?; erase-eq; VoidFree)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Spec.Theory using (Has; Sym)
open import Once.Spec.Name using (CanonicalName)
open import Data.String.Base using (String)
import Data.Fin
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (⟦_⟧F; int; float)
open import Once.IR.Semantics.Trace using (T)
open import Once.IR.Semantics.Iterative using (return∞)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Bridge.Expr.Translate fmt using (pu)
open import Once.LinCore.Bridge.Expr.Translate fmt using (Pth; p-var; p-fst; p-snd; p-mfst; p-msnd; mq; Rd; fdc; fdc-coe; fc; fa-path; fa-coe; FA; FDC; AlgIm; PRd; pr-path; pr-int; pr-float; pr-num; pr-pair; pr-coe; pr-fold)
open import Once.LinCore.Bridge.Expr.Translate fmt using (Im; im-var; im-lam; im-closed; im-coe; im-app1; im-appω; im-int; im-float; im-unit; im-num; im-pair; im-fst; im-snd; im-mfst; im-msnd; im-inl; im-inr; ImF; imf-lam; imf-closed; imf-coe; imf-copair; imf-cl; cl-def; cl-poly; cl-coe; cl-coeC)
open import Once.Surface.Elaborate using (copairIR)
open import Once.IRTy using (⌊⟧T-commute)
open import Once.IRTy.WF using (wf-⌊⌋)
open import Once.IR.Ref using (refIR)
open import Once.Spec.Name using (bare)
open import Once.Denotation.SurfaceRefs using (Refs)
import Once.LinCore.Bridge.Expr.Now fmt ans as Nw
import Once.LinCore.Bridge.Expr.Now.Total fmt ans as NwT
open import Once.LinCore.Bridge.Expr.Total using (Total)
open import Once.LinCore.Bridge.IR.FoldNow fmt ans using (cataE; algNow)
open import Once.Surface.Elaborate using (cataM)
open import Once.IRTy using (IRTy; _⇛[_]_)
import Once.IRTy as I
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-blk; ret-bind; ≈-refl; ≈-trans; >>=-cong; module _≈_)
open import Data.Sum using (inj₁; inj₂)
open import Once.LinCore.Bridge.Expr.Meaning fmt ans
open import Once.LinCore.Bridge.Expr.PathUse using ([])

module AtOnce (ρ : CallEnv) (am : M.AllocMode) {Ps : CanonicalName → Type → Set} {Pc : ∀ {m} → String → Ty m → Set}
  (refN : ∀ {m} (T : Ty m) x → Pc x T → Nw.NowT ρ tt (Nw.gr T) (refIR T (bare x))) where

  -- the sum's distribution over a context, its value
  dv′ : ∀ {X A B : IRTy} → ⟦ X I.* (A I.+ B) ⟧ᴰᴵ → ⟦ (X I.* A) I.+ (X I.* B) ⟧ᴰᴵ
  dv′ (x , inj₁ a) = inj₁ (x , a)
  dv′ (x , inj₂ b) = inj₂ (x , b)

  distribute-pure : ∀ {X A B : IRTy} → PureI ρ (distribute {X} {A} {B} am) (dv′ {X} {A} {B})
  distribute-pure (x , inj₁ a) =
    ≈-trans (bind-pure (≈-trans ret-bind ret-bind))
      (≈-trans (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (bind-pure (≈-trans ret-bind ret-bind)))
  distribute-pure (x , inj₂ b) =
    ≈-trans (bind-pure (≈-trans ret-bind ret-bind))
      (≈-trans (bind-pure (≈-trans (bind-pure ret-bind) ret-bind)) (bind-pure (≈-trans ret-bind ret-bind)))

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

  -- ★ D523 (A1): a numeric operation returns at once (a pure primitive, D055: `primV`)
  pi-num : ∀ {m A U k} (h : Has A U) (o : Sym U k) → PI (numIR {m} h o)
  pi-num {A = Th.int}   {k = Th.unary}   h o = pi _ (λ x → ≈-blk refl ≈-refl)
  pi-num {A = Th.int}   {k = Th.binary}  h o = pi _ (λ x → ≈-blk refl ≈-refl)
  pi-num {A = Th.int}   {k = Th.compare} h o = pi _ (λ x → ≈-blk refl ≈-refl)
  pi-num {A = Th.float} {k = Th.unary}   h o = pi _ (λ x → ≈-blk refl ≈-refl)
  pi-num {A = Th.float} {k = Th.binary}  h o = pi _ (λ x → ≈-blk refl ≈-refl)
  pi-num {A = Th.float} {k = Th.compare} h o = pi _ (λ x → ≈-blk refl ≈-refl)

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
  pf-ref {A = A} {B} ta n = pf-of {A = A} {B = B} ta (Nw.NowT.at n tt tt)


  im-I : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Im e → Refs Ps Pc Pc e → PI (elaborate am e)
  imf-I : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {T : Ty m} {e : Expr Γ Ψ T} → ImF e → Refs Ps Pc Pc e → PF (elaborate am e)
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
  imf-I (imf-cl {A = A} {B} (cl-def name) ta) r = pf-closed (pf-ref {A = A} {B = B} ta (refN _ _ r))
  imf-I (imf-cl {A = A} {B} (cl-poly name T) ta) r = pf-closed (pf-ref {A = A} {B = B} ta (refN _ _ r))
  imf-I (imf-cl (cl-coe name {A′} {B′} p@(sub-arr a b G.⊑-pure) vf h) ta) r =
    subst (λ d → PF (runCoe-dec p d _)) (sym h) (pf-subst (erase-eq p vf) (pf-closed (pf-ref {A = A′} {B = B′} ta (refN _ _ r))))
  imf-I (imf-cl (cl-coeC name {A′} {B′} p@(sub-arr a b G.⊑-pure) vf h) ta) r =
    subst (λ d → PF (runCoe-dec p d _)) (sym h) (pf-subst (erase-eq p vf) (pf-closed (pf-ref {A = A′} {B = B′} ta (refN _ _ r))))


  -- ★ D496: a path's elaboration returns at once
  pth-I : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} → Pth e → PI (elaborate am e)
  pth-I {Γ = Γ} (p-var i) = proj-pure {Γ = Γ} i
  pth-I (p-fst d) = pi-∘ pi-fst (pth-I d)
  pth-I (p-snd d) = pi-∘ pi-snd (pth-I d)
  pth-I {Γ = Γ} (p-mfst {Ψ = Ψ} d) = pi-∘ pi-fst (pi-∘ (pth-I d) (pi-restrict {Γ = Γ} (mq Ψ)))
  pth-I {Γ = Γ} (p-msnd {Ψ = Ψ} d) = pi-∘ pi-snd (pi-∘ (pth-I d) (pi-restrict {Γ = Γ} (mq Ψ)))

  -- ★ D523 (A1): a pure read's elaboration returns at once
  faPI : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {x : Expr Γ Ψ A} → FA x → PI (elaborate am x)
  faPI (fa-path px) = pth-I px
  faPI (fa-coe k vf h px) = coe-I k (voidFree? k) (pth-I px)

  foldPF : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A B : Ty m} {f : Expr Γ Ψ (A ⇒[ G.mk-kind G.Many G.pure ] B)} (c : FDC f)
         → AlgIm c → Refs Ps Pc Pc f → PF (elaborate am f)
  foldPF {m = m} {Γ = Γ} (fdc (fc wf alg n)) q r = pf-closed {A = ⌊ ⟦ Γ ↾ SC.zeroUsage ⟧ᶜ ⌋} (pf-cata wf (pf-∘ (imf-I q r) (pi-restrict {Γ = SC.∅ {m}} (⊑ᵘ-*Many []))))
  foldPF {Γ = Γ} (fdc-coe c vf h (fc {at = a} wf alg n)) q r =
    subst (λ d → PF (runCoe-dec c d (elaborate am (closed {Γ = Γ} (cata {at = a} wf alg))))) (sym h)
          (pf-subst (erase-eq c vf) (foldPF {Γ = Γ} (fdc (fc {at = a} wf alg n)) q r))

  rdPI : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Rd e) → PRd d → Refs Ps Pc Pc e → PI (elaborate am e)
  -- (split on the evidence, which gives the read: splitting the read first crosses the two)
  rdPI _ (pr-path {d = d}) r = pth-I d
  rdPI _ pr-int r = pi-∘ (pi _ (λ _ → ≈-refl)) pi-term
  rdPI _ pr-float r = pi-∘ (pi _ (λ _ → ≈-refl)) pi-term
  rdPI _ (pr-num {h = h} {o = o} {d = d} p) r = pi-∘ (pi-num h o) (rdPI d p r)
  rdPI {Γ = Γ} _ (pr-pair {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {da = da} {db = db} pa pb) (ra , rb) =
    pi-pair (pi-∘ (rdPI da pa ra) (pi-restrict {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ Ψ₂))) (pi-∘ (rdPI db pb rb) (pi-restrict {Γ = Γ} (⊑ᵘ-+ʳ Ψ₁ Ψ₂)))
  rdPI _ (pr-coe {c = c} {d = d} p) r = coe-I c (voidFree? c) (rdPI d p r)
  rdPI {Γ = Γ} _ (pr-fold {Ψ₁ = Ψ₁} {Ψ₂ = Ψ₂} {c = c} {a = a} q) (rf , rx) =
    app-I (pf-∘ (foldPF c q rf) (pi-restrict {Γ = Γ} (⊑ᵘ-+ˡ Ψ₁ (G.Many *ᵘ Ψ₂))))
          (pi-∘ (faPI a) (pi-restrict {Γ = Γ} (⊑ᵘ-trans (⊑ᵘ-*Many Ψ₂) (⊑ᵘ-+ʳ Ψ₁ (G.Many *ᵘ Ψ₂)))))

