-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.FromExprOk — plan 0.146 B1.7 step 2c (D461): THE BRIDGE'S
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

module Once.LinCore.FromExprOk (fmt : TargetNum) (ans : FFIAnswers) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym)
import Relation.Binary.PropositionalEquality
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.Sum.Relation.Binary.Pointwise
import Data.Empty

import Once.Spec.Grade as G
open import Once.Spec.Type using (Ty; Type; _⇒[_]_; _+_; μ; ν; WFFun; KCtx; Fun)
import Once.Spec.Type as ST
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; []; _∷_; _+ᵘ_; _*ᵘ_; _⊑ᵘ_; _⊑∷_; singleUse)
open import Once.Context using (⟦_⟧ᶜ; _↾_; ⊑ᵘ-+ˡ; ⊑ᵘ-+ʳ; ⊑ᵘ-trans; ⊑ᵘ-*One; ⊑ᵘ-*Many; z≤z; z≤o; z≤m; o≤o; o≤m; m≤m)
open import Once.IRTy using (⌊_⌋)
import Once.IR as M
open import Once.Surface.Elaborate using (restrictEnv; projUsed; bindEnv; elaborate; numIR; sigOpIR; distribute; distribIR)
open import Once.Arith.SigOp.Builders using (numInfo; value-info; arrow-info)
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo)
open import Once.Arith.SigOp.AsBlock using (as-block)
open import Once.Arith.SigOp.AsBlockSound using (as-block-ev)
import Once.Spec.Theory as Th
open import Once.IRTy using (⌊wk₀⌋)
open import Once.Type.Concrete using (con-base; con-fun)
open import Once.Surface.Syntax
open import Once.Surface.Map using (Map)
open import Once.Spec.Sub using (_<:_; sub-void; sub-var; sub-unit; sub-int; sub-float; sub-arr; sub-*; sub-+; sub-μ; sub-ν)
open import Once.Surface.CoerceIR using (coeIR; runCoe-dec; voidFree?; erase-eq; VoidFree)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Spec.Theory using (Has; Sym; symDom)
open import Once.Type.Concrete using (IsConcrete)
open import Once.Spec.Name using (CanonicalName)
open import Data.String using (String)
import Data.Fin
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv; callEnv)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)

open import Once.LinCore.Core fmt
open import Once.LinCore.Flat using (⟦_⟧F; int; float)
open import Once.IR.Semantics.Trace using (T; ret; call; halt)
open import Once.IR.Semantics.Iterative using (T∞; return∞; _>>=∞_; bindBlock)
open import Once.LinCore.NbEPLinCore fmt ans
open Sem using (Lᶜ; cataC; travC)
open import Once.LinCore.FromExpr fmt using (ty; carryL; mixL; apω; Rs; opL; numL; sigL; cast; clo; callM; refL; mapT; layerEq; dist; coeL; coeR)
open import Once.LinCore.Route fmt using (Rw; rid; _∘r_; _⊗r_; rρ; rρ⁻; rul; rul⁻; rassoc; rassoc⁻; rswap; rdup; rdrop; ⟦_⟧ʳ; ⟦_⟧ᵛ)
open import Once.LinCore.FromExpr fmt using (Pth; p-var; p-fst; p-snd; p-mfst; p-msnd; mq; Rd; rd-path; rd-int; rd-float; rd-num; rd-pair; rd-coe; rd-app; coeRd; rd?; rdw?; rdx?; pth?)
open import Once.LinCore.FromExpr fmt using (Im; im-var; im-lam; im-closed; im-coe; im-app1; im-appω; ImF; imf-lam; imf-closed; CP; cp; cp?; appL; appR; appS; scrutA; lamOr; rdl?)
open import Once.LinCore.FromExpr fmt using (IsPj; pj-id; pj-fst; pj-snd; PjL; pjl; Arm; arm-map; arm-comp; arm?; pjT; rdFst; rdSnd; splitP; ArmD; armOf; forkB; forkL)
open import Once.Surface.Elaborate using (copairIR)
open import Once.Context using (_⊔ᵘ_; ⊑ᵘ-⊔ˡ; ⊑ᵘ-⊔ʳ; ⊑ᵘ-refl)
open import Once.Surface.Map using (mp-id; mp-fst; mp-snd; mp-terminal; mp-inl; mp-inr; mp-initial; mp-apply; mp-In; mp-Out; mp-toFloat)
open import Once.TypeCheck.Table using (mapIR)
open import Once.IRTy using (⌊⟧T-commute; WellFormedFI; ⟦_⟧TI; μ-type; ν-type)
open import Once.IRTy.WF using (wf-⌊⌋)
open import Once.LinCore.FromIR fmt using (lf; ⟪⟫-TI)
open import Once.Arith.SigOp.Builders using (i2f-info)
open import Once.IR.Semantics.Trace using (unlinkedT)
open import Once.IR.Semantics.Iterative using (embed)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Once.IR.Ref using (refIR)
open import Once.Spec.Name using (bare)
open import Once.Denotation.SurfaceRefs using (Refs)
open import Once.LinCore.FromIR fmt using (⟪⌊⌋⟫-flat)
open import Once.LinCore.Pass fmt ans using (ev; evB)
import Once.LinCore.Casts
open import Once.LinCore.Casts fmt ans using (casts)
import Once.LinCore.BridgeProof
open import Relation.Binary.PropositionalEquality using (subst₂; trans)
open import Once.Surface.Properties using (erase-arg-usage)
open import Once.LinCore.FromIR fmt using (⟪_⟫; grade)
import Once.LinCore.PassTr
open import Once.LinCore.PassTr fmt using (copyIn)
open import Once.LinCore.Grade fmt ans using (blk-coh)
open import Once.IRTy using (IRTy; _⇛[_]_)
import Once.IRTy as I
open import Once.LinCore.Bridge fmt ans using (W)
open import Once.LinCore.Bisim fmt ans using (_≈_; Bl; Bl-refl; ≈-blk; ret-bind; bind-return; bind-assoc; assocB; ≈step; ≈call; ≈halt; ≈-refl; ≈-trans; ≈-sym; >>=-cong; _≈[_]_; ret≈R; >>=-congR; ≈-≈R; ≈R-≈; pair-drop; ≈haltR; iter-congR; module _≈_; module _≈[_]_)
open _≈[_]_ using (blockR)
open _≈_ using (block≈)
open import Data.Sum using (_⊎_; inj₁; inj₂)

------------------------------------------------------------------------
-- 1. THE MONAD: a bind of a return is its continuation, by `block`'s
-- definition.
------------------------------------------------------------------------

-- a computation that returns at once, bound
bind-pure : ∀ {X Y} {m : T∞ X} {x : X} {k : X → T∞ Y} → m ≈ return∞ x → (m >>=∞ k) ≈ k x
bind-pure p = ≈-trans (>>=-cong p (λ _ → ≈-refl)) ret-bind

------------------------------------------------------------------------
-- 2. PURE TERMS: a term whose meaning returns a value at once.
------------------------------------------------------------------------

-- ★ D494: a projection's value
pjv : ∀ {m} {A B : Ty m} {mp : Map A B} → IsPj mp → ⟦ ty A ⟧ → ⟦ ty B ⟧
pjv pj-id  x = x
pjv pj-fst x = fst x
pjv pj-snd x = snd x

module _ {L : Cx} (δ : Env L) where

  Pure : ∀ {E A B} → Tm L E A B → (⟦ A ⟧ → ⟦ B ⟧) → Set
  Pure t v = ∀ e x → Lᶜ δ t e x ≈ return∞ (v x)

  p-id : ∀ {E A} → Pure (lid {A = A} {E}) (λ x → x)
  p-id e x = ≈-refl

  p-∘ : ∀ {E A B C} {f : Tm L E B C} {g : Tm L E A B} {u v} → Pure f u → Pure g v → Pure (f ∘l g) (λ x → u (v x))
  p-∘ pf pg e x = ≈-trans (bind-pure (pg e x)) (pf e _)

  p-⊗ : ∀ {E A B C D} {f : Tm L E A B} {g : Tm L E C D} {u v} → Pure f u → Pure g v
      → Pure (f ⊗l g) (λ x → u (fst x) , v (snd x))
  p-⊗ pf pg e (a , b) = ≈-trans (bind-pure (pf e a)) (bind-pure (pg e b))

  p-ρ : ∀ {E A} → Pure (ρl {A = A} {E}) fst
  p-ρ e (a , tt) = ≈-refl

  p-ρ⁻ : ∀ {E A} → Pure (ρl⁻ {A = A} {E}) (λ a → a , tt)
  p-ρ⁻ e a = ≈-refl

  p-lul : ∀ {E A} → Pure (lul {A = A} {E}) snd
  p-lul e (tt , a) = ≈-refl

  p-assoc : ∀ {E A B C} → Pure (lassoc {A = A} {B} {C} {E}) (λ x → fst (fst x) , (snd (fst x) , snd x))
  p-assoc e ((a , b) , c) = ≈-refl

  p-assoc⁻ : ∀ {E A B C} → Pure (lassoc⁻ {A = A} {B} {C} {E}) (λ x → (fst x , fst (snd x)) , snd (snd x))
  p-assoc⁻ e (a , (b , c)) = ≈-refl

  p-swap : ∀ {E A B} → Pure (lswap {A = A} {B} {E}) (λ x → snd x , fst x)
  p-swap e (a , b) = ≈-refl

  p-dup : ∀ {E A} → Pure (dup {A = A} {E}) (λ a → a , a)
  p-dup e a = ≈-refl

  p-drop : ∀ {E A} → Pure (drop {A = A} {E}) (λ _ → tt)
  p-drop e a = ≈-refl

  -- ★ D521: a routing word returns its value
  rt-pure : ∀ {d E A B} (r : Rw d A B) → Pure (⟦_⟧ʳ {L = L} {E = E} r) ⟦ r ⟧ᵛ
  rt-pure {E = E} {A = A} rid = p-id {E = E} {A = A}
  rt-pure {E = E} (f ∘r g)    = p-∘ {E = E} {f = ⟦ f ⟧ʳ} {g = ⟦ g ⟧ʳ} (rt-pure f) (rt-pure g)
  rt-pure {E = E} (f ⊗r g)    = p-⊗ {E = E} {f = ⟦ f ⟧ʳ} {g = ⟦ g ⟧ʳ} (rt-pure f) (rt-pure g)
  rt-pure {E = E} (rρ {A = A})  = p-ρ {E = E} {A = A}
  rt-pure {E = E} (rρ⁻ {A = A}) = p-ρ⁻ {E = E} {A = A}
  rt-pure {E = E} (rul {A = A}) = p-lul {E = E} {A = A}
  rt-pure rul⁻                = λ e a → ≈-refl
  rt-pure {E = E} (rassoc {A = A} {B} {C})  = p-assoc {E = E} {A = A} {B} {C}
  rt-pure {E = E} (rassoc⁻ {A = A} {B} {C}) = p-assoc⁻ {E = E} {A = A} {B} {C}
  rt-pure {E = E} (rswap {A = A} {B})       = p-swap {E = E} {A = A} {B}
  rt-pure {E = E} (rdrop {A = A})           = p-drop {E = E} {A = A}
  rt-pure {E = E} (rdup {A = A} _)          = p-dup {E = E} {A = A}

  -- ★ D494: a projection, a half read beside the whole, and the fork's routing
  p-pjT : ∀ {m E} {A B : Ty m} {mp : Map A B} (p : IsPj mp) → Pure (pjT {L} {E = E} p) (pjv p)
  p-pjT pj-id  e x = ≈-refl
  p-pjT pj-fst e x = bind-pure (≈-trans ret-bind ret-bind)
  p-pjT pj-snd e x = bind-pure (≈-trans ret-bind ret-bind)

  -- (each case proved on its own term: a composite's value functions are not
  -- solved by unification once `Lᶜ` has run the term)
  p-splitP : ∀ {m E} {A Af Ag : Ty m} {pf : Map A Af} {pg : Map A Ag} (p : IsPj pf) (q : IsPj pg)
           → Pure (splitP {L} {E = E} p q) (λ x → pjv p x , pjv q x)
  p-splitP pj-id  pj-id  e x = ≈-refl
  p-splitP pj-id  pj-fst e x = ≈-trans (bind-pure ≈-refl) ret-bind
  p-splitP pj-id  pj-snd e x = ≈-trans (bind-pure ≈-refl) ret-bind
  p-splitP pj-fst pj-id  e x = bind-pure (≈-trans (bind-pure ≈-refl) ret-bind)
  p-splitP pj-fst pj-fst e x = bind-pure (bind-pure (≈-trans ret-bind ret-bind))
  p-splitP pj-fst pj-snd e x = ≈-refl
  p-splitP pj-snd pj-id  e x = bind-pure (≈-trans (bind-pure ≈-refl) ret-bind)
  p-splitP pj-snd pj-fst e x = ≈-refl
  p-splitP pj-snd pj-snd e x = bind-pure (bind-pure (≈-trans ret-bind ret-bind))

------------------------------------------------------------------------
-- 3. PURE IR: the same on master's side.
------------------------------------------------------------------------

module _ (ρ : CallEnv) where

  PureI : ∀ {A B} → M.IR A B → (⟦ A ⟧ᴰᴵ → ⟦ B ⟧ᴰᴵ) → Set
  PureI t v = ∀ x → evalᴰ fmt ρ t x ≈ return∞ (v x)

  q-id : ∀ {A} → PureI (M.id {A}) (λ x → x)
  q-id x = ≈-refl

  q-∘ : ∀ {A B C} {f : M.IR B C} {g : M.IR A B} {u v} → PureI f u → PureI g v → PureI (f M.∘ g) (λ x → u (v x))
  q-∘ pf pg x = ≈-trans (bind-pure (pg x)) (pf _)

  q-pair : ∀ {A B C} {f : M.IR A B} {g : M.IR A C} {u v} → PureI f u → PureI g v → PureI M.⟨ f , g ⟩ (λ x → u x , v x)
  q-pair pf pg x = ≈-trans (bind-pure (pf x)) (bind-pure (pg x))

  q-fst : ∀ {A B} → PureI (M.fst {A} {B}) proj₁
  q-fst x = ≈-refl

  q-snd : ∀ {A B} → PureI (M.snd {A} {B}) proj₂
  q-snd x = ≈-refl

------------------------------------------------------------------------
-- 4. RESTRICTION: the core's drops against the IR's projections.
------------------------------------------------------------------------

rv : ∀ {m n} {Γ : Ctx m n} {Ψ Ψ′ : Usage n} → Ψ ⊑ᵘ Ψ′ → ⟦ ⌊ ⟦ Γ ↾ Ψ′ ⟧ᶜ ⌋ ⟧ᴰᴵ → ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ
rv {Γ = SC.∅}       []         x = x
rv {Γ = Γ SC.▸ A} (z≤z ⊑∷ p) x = rv {Γ = Γ} p x
rv {Γ = Γ SC.▸ A} (z≤o ⊑∷ p) x = rv {Γ = Γ} p (proj₁ x)
rv {Γ = Γ SC.▸ A} (z≤m ⊑∷ p) x = rv {Γ = Γ} p (proj₁ x)
rv {Γ = Γ SC.▸ A} (o≤o ⊑∷ p) x = rv {Γ = Γ} p (proj₁ x) , proj₂ x
rv {Γ = Γ SC.▸ A} (o≤m ⊑∷ p) x = rv {Γ = Γ} p (proj₁ x) , proj₂ x
rv {Γ = Γ SC.▸ A} (m≤m ⊑∷ p) x = rv {Γ = Γ} p (proj₁ x) , proj₂ x

module _ (ρ : CallEnv) (am : M.AllocMode) where

  restrict-pure : ∀ {m n} {Γ : Ctx m n} {Ψ Ψ′ : Usage n} (p : Ψ ⊑ᵘ Ψ′) → PureI ρ (restrictEnv {Γ = Γ} am p) (rv {Γ = Γ} p)
  restrict-pure {Γ = SC.∅}       []         x = ≈-refl
  restrict-pure {Γ = Γ SC.▸ A} (z≤z ⊑∷ p) x = restrict-pure {Γ = Γ} p x
  restrict-pure {Γ = Γ SC.▸ A} (z≤o ⊑∷ p) x = ≈-trans ret-bind (restrict-pure {Γ = Γ} p (proj₁ x))
  restrict-pure {Γ = Γ SC.▸ A} (z≤m ⊑∷ p) x = ≈-trans ret-bind (restrict-pure {Γ = Γ} p (proj₁ x))
  restrict-pure {Γ = Γ SC.▸ A} (o≤o ⊑∷ p) x = ≈-trans (bind-pure (≈-trans ret-bind (restrict-pure {Γ = Γ} p (proj₁ x)))) ret-bind
  restrict-pure {Γ = Γ SC.▸ A} (o≤m ⊑∷ p) x = ≈-trans (bind-pure (≈-trans ret-bind (restrict-pure {Γ = Γ} p (proj₁ x)))) ret-bind
  restrict-pure {Γ = Γ SC.▸ A} (m≤m ⊑∷ p) x = ≈-trans (bind-pure (≈-trans ret-bind (restrict-pure {Γ = Γ} p (proj₁ x)))) ret-bind

------------------------------------------------------------------------
-- 5. THE ROUTING: `carryL` and `mixL` return at once.
------------------------------------------------------------------------

module _ {L : Cx} (δ : Env L) {E : LTy} where

  carry-pure : ∀ {X Y Z} (e : ⟦ E ⟧) (v : ⟦ (X ⊗t Y) ⊗t Z ⟧)
             → Lᶜ δ (carryL {L} {E} {X} {Y} {Z}) e v ≈ return∞ ((fst (fst v) , snd v) , snd (fst v))
  carry-pure e ((l , r) , a) = bind-pure (≈-trans ret-bind (≈-trans ret-bind ret-bind))

  mix-pure : ∀ {X Y Z U} (e : ⟦ E ⟧) (v : ⟦ (X ⊗t Y) ⊗t (Z ⊗t U) ⟧)
           → Lᶜ δ (mixL {L} {E} {X} {Y} {Z} {U}) e v ≈ return∞ ((fst (fst v) , fst (snd v)) , (snd (fst v) , snd (snd v)))
  mix-pure e ((x , y) , (z , w)) =
    bind-pure (≈-trans ret-bind (≈-trans ret-bind (bind-pure (bind-pure (≈-trans ret-bind (≈-trans ret-bind ret-bind))))))

------------------------------------------------------------------------
-- 6. ★ RELATED TERMS: a core term and an IR term mean related
-- computations on related inputs.
------------------------------------------------------------------------

module RelM {L : Cx} (δ : Env L) (ρ : CallEnv) where

  -- (a record, so that the two terms stay visible to unification)
  record Rel {A B : IRTy} (t : LTm L ⟪ A ⟫ ⟪ B ⟫) (t′ : M.IR A B) : Set where
    constructor mkRel
    field rel : ∀ {x x′} → W A x x′ → Lᶜ δ t tt x ≈[ W B ] evalᴰ fmt ρ t′ x′
  open Rel using (rel)

  -- the relation's content, as a plain function (for importers: no re-export)
  relOf : ∀ {A B : IRTy} {t : LTm L ⟪ A ⟫ ⟪ B ⟫} {t′ : M.IR A B} → Rel t t′ → ∀ {x x′} → W A x x′ → Lᶜ δ t tt x ≈[ W B ] evalᴰ fmt ρ t′ x′
  relOf r = rel r

  rel-∘ : ∀ {A B C} {f : LTm L ⟪ B ⟫ ⟪ C ⟫} {f′ : M.IR B C} {g : LTm L ⟪ A ⟫ ⟪ B ⟫} {g′ : M.IR A B}
        → Rel f f′ → Rel g g′ → Rel (f ∘l g) (f′ M.∘ g′)
  rel-∘ rf rg = mkRel λ w → >>=-congR (relOf rg w) (relOf rf)

  -- pure on both sides, with related values
  rel-pure : ∀ {A B} {t : LTm L ⟪ A ⟫ ⟪ B ⟫} {t′ : M.IR A B} {v v′}
           → Pure δ t v → PureI ρ t′ v′ → (∀ {x x′} → W A x x′ → W B (v x) (v′ x′)) → Rel t t′
  rel-pure p q r = mkRel λ {x} {x′} w → ≈-≈R (p tt x) (≈R-≈ (ret≈R (r w)) (≈-sym (q x′)))

  -- ★ the application: a closure applied owned, against `apply`
  rel-apω : ∀ {π A B} → Rel (apω {g = grade π} {⟪ A ⟫} {⟪ B ⟫}) (M.apply {A} {B} {π})
  rel-apω {π} {A} {B} = mkRel λ { {f , a} {f′ , a′} (wf , wa) → wf wa }

------------------------------------------------------------------------
-- 7. A RESTRICTION THROUGH ANOTHER.
------------------------------------------------------------------------

rv-trans : ∀ {m n} {Γ : Ctx m n} {Ψ₁ Ψ₂ Ψ₃ : Usage n} (p : Ψ₁ ⊑ᵘ Ψ₂) (q : Ψ₂ ⊑ᵘ Ψ₃) (x : ⟦ ⌊ ⟦ Γ ↾ Ψ₃ ⟧ᶜ ⌋ ⟧ᴰᴵ)
         → rv {Γ = Γ} (⊑ᵘ-trans p q) x ≡ rv {Γ = Γ} p (rv {Γ = Γ} q x)
rv-trans {Γ = SC.∅}       []         []         x = refl
rv-trans {Γ = Γ SC.▸ A} (z≤z ⊑∷ p) (z≤z ⊑∷ q) x = rv-trans {Γ = Γ} p q x
rv-trans {Γ = Γ SC.▸ A} (z≤z ⊑∷ p) (z≤o ⊑∷ q) x = rv-trans {Γ = Γ} p q (proj₁ x)
rv-trans {Γ = Γ SC.▸ A} (z≤z ⊑∷ p) (z≤m ⊑∷ q) x = rv-trans {Γ = Γ} p q (proj₁ x)
rv-trans {Γ = Γ SC.▸ A} (z≤o ⊑∷ p) (o≤o ⊑∷ q) x = rv-trans {Γ = Γ} p q (proj₁ x)
rv-trans {Γ = Γ SC.▸ A} (z≤o ⊑∷ p) (o≤m ⊑∷ q) x = rv-trans {Γ = Γ} p q (proj₁ x)
rv-trans {Γ = Γ SC.▸ A} (z≤m ⊑∷ p) (m≤m ⊑∷ q) x = rv-trans {Γ = Γ} p q (proj₁ x)
rv-trans {Γ = Γ SC.▸ A} (o≤o ⊑∷ p) (o≤o ⊑∷ q) x = cong (_, proj₂ x) (rv-trans {Γ = Γ} p q (proj₁ x))
rv-trans {Γ = Γ SC.▸ A} (o≤o ⊑∷ p) (o≤m ⊑∷ q) x = cong (_, proj₂ x) (rv-trans {Γ = Γ} p q (proj₁ x))
rv-trans {Γ = Γ SC.▸ A} (o≤m ⊑∷ p) (m≤m ⊑∷ q) x = cong (_, proj₂ x) (rv-trans {Γ = Γ} p q (proj₁ x))
rv-trans {Γ = Γ SC.▸ A} (m≤m ⊑∷ p) (m≤m ⊑∷ q) x = cong (_, proj₂ x) (rv-trans {Γ = Γ} p q (proj₁ x))

------------------------------------------------------------------------
-- 8. THE SMALL GENERATORS.
------------------------------------------------------------------------

module RelGen {L : Cx} (δ : Env L) (ρ : CallEnv) (am : M.AllocMode) where
  open RelM δ ρ

  private
    fst-pure : ∀ {E X Y} → Pure δ (ρl ∘l (lid {A = X} {E} ⊗l drop {A = Y})) fst
    fst-pure e (x , a) = bind-pure (≈-trans ret-bind ret-bind)

    snd-pure : ∀ {E X Y} → Pure δ (Once.LinCore.PassTr.dropl fmt {L} {E} {X} {Y}) snd
    snd-pure e (x , a) = bind-pure (≈-trans ret-bind ret-bind)

  rel-fst : ∀ {A B} → Rel (ρl ∘l (lid ⊗l drop)) (M.fst {A} {B})
  rel-fst {A} {B} = rel-pure (fst-pure {E = One} {X = ⟪ A ⟫} {Y = ⟪ B ⟫}) (q-fst ρ {A} {B}) proj₁

  rel-snd : ∀ {A B} → Rel (Once.LinCore.PassTr.dropl fmt) (M.snd {A} {B})
  rel-snd {A} {B} = rel-pure (snd-pure {E = One} {X = ⟪ A ⟫} {Y = ⟪ B ⟫}) (q-snd ρ {A} {B}) proj₂

  rel-inl : ∀ {A B} → Rel (linl {B = ⟪ B ⟫}) (M.inl {A} {B})
  rel-inl = mkRel λ w → ret≈R (Data.Sum.Relation.Binary.Pointwise.inj₁ w)

  rel-inr : ∀ {A B} → Rel (linr {A = ⟪ A ⟫}) (M.inr {A} {B})
  rel-inr = mkRel λ w → ret≈R (Data.Sum.Relation.Binary.Pointwise.inj₂ w)

  rel-zero : ∀ {B} → Rel (lzero {A = ⟪ B ⟫}) (M.initial {B})
  rel-zero = mkRel λ { {()} }

  rel-drop : ∀ {A} → Rel (drop {A = ⟪ A ⟫}) (M.terminal {A})
  rel-drop = mkRel λ w → ret≈R tt

  rel-id : ∀ {A} → Rel (lid {A = ⟪ A ⟫}) (M.id {A})
  rel-id = mkRel ret≈R

------------------------------------------------------------------------
-- 9. ★ CLOSURES: a many-use closure over a body, against `curry`.
------------------------------------------------------------------------

module RelClo {L : Cx} (δ : Env L) (ρ : CallEnv) where
  open RelM δ ρ

  -- ★ at either grade: a block's meaning is its computation's (`Grade.blk-coh`)
  rel-cloG : ∀ (π : G.Purity) {X A B : IRTy} {b : LTm L (⟪ X ⟫ ⊗t ⟪ A ⟫) ⟪ B ⟫} {b′ : M.IR (X I.* A) B}
               (γ : Gd (grade π) b)
           → Rel b b′ → Rel (llamωᶜ b γ) (M.curry {π = π} b′)
  rel-cloG (G.fin φ) {b = b} γ rb = mkRel λ {x} {x′} w →
    ret≈R (λ {a} {a′} wa → ≈-≈R (≈-sym (blk-coh δ γ tt (x , a))) (relOf rb (w , wa)))
  rel-cloG G.eff {b = b} γ rb = mkRel λ {x} {x′} w →
    ret≈R (λ {a} {a′} wa → relOf rb (w , wa))

  -- ★ plan 0.157 S2: a closure whose body READS its environment (`llamω`):
  -- related through its body's run on the lent environment
  rel-cloL : ∀ (π : G.Purity) {X A B : IRTy} {b : Tm L ⟪ X ⟫ ⟪ A ⟫ ⟪ B ⟫} {b′ : M.IR (X I.* A) B}
               (γ : Gd (grade π) b)
           → (∀ {x x′} → W X x x′ → ∀ {a a′} → W A a a′ → Lᶜ δ b x a ≈[ W B ] evalᴰ fmt ρ b′ (x′ , a′))
           → Rel (llamω b γ) (M.curry {π = π} b′)
  rel-cloL (G.fin φ) γ rb = mkRel λ {x} {x′} w →
    ret≈R (λ {a} {a′} wa → ≈-≈R (≈-sym (blk-coh δ γ x a)) (rb w wa))
  rel-cloL G.eff γ rb = mkRel λ {x} {x′} w →
    ret≈R (λ {a} {a′} wa → rb w wa)

