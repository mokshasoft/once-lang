-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.Parametric (was `CoreOptRel`, T4b) — plan 0.159, D745 item 2: THE CORE'S MEANING IS
-- PARAMETRIC. Two terms are related (`Rel`) at two related meanings of the
-- labels (`Bridge.IR.PassMeaning.VEnv`) when, at related environments and inputs, they compute
-- bisimilar computations with related results (`Bridge.IR.PassMeaning.V`: arrows pointwise,
-- ν's by bisimulation, first-order values by `≡`).
--
-- Here: every generator is related to itself, and every former respects
-- `Rel` (the congruences), so every term is related to itself (`fund`).
-- `CoreOpt.Sound` uses the congruences for the pass's rebuilt terms and `fund`
-- where the pass keeps an old body.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.Parametric (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Sum.Relation.Binary.Pointwise using (Pointwise)
import Data.Sum.Relation.Binary.Pointwise as PW
open import Data.Unit.Base using (tt)
import Data.Bool
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; subst)
open import Once.IR.Semantics.Iterative using (T∞)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ; Lg; bcataC; travS)
open import Once.LinCore.Events.Bisimilarity fmt ans
  using (_≈_; ≈-refl; ≈-sym; _≈[_]_; ret≈R; >>=-congR; fmap-congR; iter-congR; ≈-≈R; ≈R-≈; ≈→≈R; TR-emb; emb-TR; TR-bind; tret)
open import Once.LinCore.Bridge.IR.PassMeaning fmt ans using (V; VNu; module VNu; VEnv; lookupV; VL≡; VL-refl; Vf≡; Vf-refl; LR→V; ana-V; cata-congR)
open import Once.LinCore.CoreOpt.Laws fmt ans using (lg-coh)
open import Once.LinCore.CoreOpt.Rewrite fmt using (WalkV; walkV)
open import Once.LinCore.CoreOpt.WalkLaws fmt ans using (Same; s-L; s-N; s-no; same-refl; idx; walkL-congR; walkN-congR)

------------------------------------------------------------------------
-- A layer's environments, tagged (`lclo`), are related as they were
------------------------------------------------------------------------

clo-V : ∀ {l X} G {x x′} → V (LF∙ G X) x x′
      → V (LF∙ G (Ct l X)) (coh⁻¹ G (Ct l X) (coh G X x)) (coh⁻¹ G (Ct l X) (coh G X x′))
clo-V Idf      r          = r
clo-V Kone     r          = tt
clo-V Kzero    {()}
clo-V (Kb b)   r          = r
clo-V (Kμ G)   r          = r
clo-V (G ⊕f H) (PW.inj₁ r) = PW.inj₁ (clo-V G r)
clo-V (G ⊕f H) (PW.inj₂ r) = PW.inj₂ (clo-V H r)
clo-V (G ⊗f H) (r , r′)   = clo-V G r , clo-V H r′

module RelAt {Γ : Cx} {ρ ρ′ : Env Γ} (vρ : VEnv ρ ρ′) where

  -- ★ two terms related (a record, so a goal names its terms)
  record Rel {E A B} (t t′ : Tm Γ E A B) : Set where
    constructor rel
    field app : ∀ {e e′ x x′} → V E e e′ → V A x x′ → Lᶜ ρ t e x ≈[ V B ] Lᶜ ρ′ t′ e′ x′
  open Rel

  ----------------------------------------------------------------------
  -- the lent fold respects related algebras (`Bridge.IR.PassMeaning.cata-congR` for the owned one)
  ----------------------------------------------------------------------

  module _ {F : LF} {A : LTy} where
    RLS : ∀ G → FS (shapeF G) ⟦ A ⟧ → FS (shapeF G) ⟦ A ⟧ → Set
    RLS G y y′ = V (LF∙ (shapeF G) A) (coh⁻¹ (shapeF G) A y) (coh⁻¹ (shapeF G) A y′)

    mutual
      bcata-congR : {alg alg′ : FS F (Mu F) → FS (shapeF F) ⟦ A ⟧ → T∞ ⟦ A ⟧}
                  → (∀ w {y y′} → RLS F y y′ → alg w y ≈[ V A ] alg′ w y′)
                  → ∀ x → bcataC ρ F alg x ≈[ V A ] bcataC ρ′ F alg′ x
      bcata-congR aa (inμ w) = >>=-congR (travS-congR F aa w) (aa w)

      travS-congR : ∀ G {alg alg′ : FS F (Mu F) → FS (shapeF F) ⟦ A ⟧ → T∞ ⟦ A ⟧}
                  → (∀ w {y y′} → RLS F y y′ → alg w y ≈[ V A ] alg′ w y′)
                  → ∀ w → travS ρ F G alg w ≈[ RLS G ] travS ρ′ F G alg′ w
      travS-congR Idf      aa y        = bcata-congR aa y
      travS-congR Kone     aa y        = ret≈R tt
      travS-congR Kzero    aa ()
      travS-congR (Kb _)   aa y        = ret≈R refl
      travS-congR (Kμ _)   aa y        = ret≈R tt
      travS-congR (G ⊕f H) aa (inj₁ y) = fmap-congR (travS-congR G aa y) (λ r → PW.inj₁ r)
      travS-congR (G ⊕f H) aa (inj₂ z) = fmap-congR (travS-congR H aa z) (λ r → PW.inj₂ r)
      travS-congR (G ⊗f H) aa (y , z)  =
        >>=-congR (travS-congR G aa y) (λ r → fmap-congR (travS-congR H aa z) (λ r′ → r , r′))

  ----------------------------------------------------------------------
  -- ★ THE CONGRUENCES
  ----------------------------------------------------------------------

  comp-R : ∀ {E A B C} {f f′ : Tm Γ E B C} {g g′ : Tm Γ E A B} → Rel f f′ → Rel g g′ → Rel (f ∘l g) (f′ ∘l g′)
  comp-R rf rg = rel λ re rx → >>=-congR (app rg re rx) (app rf re)

  tens-R : ∀ {E A B C D} {f f′ : Tm Γ E A B} {g g′ : Tm Γ E C D} → Rel f f′ → Rel g g′ → Rel (f ⊗l g) (f′ ⊗l g′)
  tens-R rf rg = rel λ re rx → >>=-congR (app rf re (proj₁ rx)) (λ r → fmap-congR (app rg re (proj₂ rx)) (λ r′ → r , r′))

  private
    case-r : ∀ {E A B C} {f f′ : Tm Γ E A C} {g g′ : Tm Γ E B C} → Rel f f′ → Rel g g′
           → ∀ {e e′ x x′} → V E e e′ → V (A ⊕t B) x x′ → Lᶜ ρ (lcase f g) e x ≈[ V C ] Lᶜ ρ′ (lcase f′ g′) e′ x′
    case-r rf rg re (PW.inj₁ r) = app rf re r
    case-r rf rg re (PW.inj₂ r) = app rg re r

    bcaseE-r : ∀ {E₁ E₂ A B} {f f′ : Tm Γ E₁ A B} {g g′ : Tm Γ E₂ A B} → Rel f f′ → Rel g g′
             → ∀ {e e′ x x′} → V (E₁ ⊕t E₂) e e′ → V A x x′ → Lᶜ ρ (bcaseE f g) e x ≈[ V B ] Lᶜ ρ′ (bcaseE f′ g′) e′ x′
    bcaseE-r rf rg (PW.inj₁ r) rx = app rf r rx
    bcaseE-r rf rg (PW.inj₂ r) rx = app rg r rx

    cataO-r : ∀ {F A E a a′} {alg alg′ : Tm Γ E (LF∙ F A) A} → Rel alg alg′
            → ∀ {e e′ x x′} → V E e e′ → V (μt F) x x′ → Lᶜ ρ (lcata F {at = a} owns alg) e x ≈[ V A ] Lᶜ ρ′ (lcata F {at = a′} owns alg′) e′ x′
    cataO-r {F} {A} ra {x = x} re refl = cata-congR {ρ = ρ} {ρ′ = ρ′} {F = F} {A = A} (λ ry → app ra re ry) x

    cataB-r : ∀ {F A E a a′} {p : lentOn ≡ Data.Bool.true} {alg alg′ : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
            → Rel alg alg′ → ∀ {e e′ x x′} → V (μt F ⊗t E) e e′ → V One x x′
            → Lᶜ ρ (lcata F {at = a} (borrows p) alg) e x ≈[ V A ] Lᶜ ρ′ (lcata F {at = a′} (borrows p) alg′) e′ x′
    cataB-r {F} {A} ra {e = x , e} (refl , re) rx =
      bcata-congR {F = F} {A = A} (λ w ry → app ra (VL-refl {X = μt F} F (λ _ → refl) (coh⁻¹ F (μt F) w) , re) ry) x

    bout-r : ∀ {F A B} {f f′ : Tm Γ (LF∙ F (μt F)) A B} → Rel f f′
           → ∀ {e e′ x x′} → V (μt F) e e′ → V A x x′ → Lᶜ ρ (bout f) e x ≈[ V B ] Lᶜ ρ′ (bout f′) e′ x′
    bout-r {F} rf {e = e} refl rx = app rf (VL-refl {X = μt F} F (λ _ → refl) (coh⁻¹ F (μt F) (outμ e))) rx

  case-R : ∀ {E A B C} {f f′ : Tm Γ E A C} {g g′ : Tm Γ E B C} → Rel f f′ → Rel g g′ → Rel (lcase f g) (lcase f′ g′)
  case-R rf rg = rel (case-r rf rg)

  cataO-R : ∀ {F A E a a′} {alg alg′ : Tm Γ E (LF∙ F A) A} → Rel alg alg′ → Rel (lcata F {at = a} owns alg) (lcata F {at = a′} owns alg′)
  cataO-R {a = a} {a′ = a′} ra = rel (cataO-r {a = a} {a′ = a′} ra)

  cataB-R : ∀ {F A E a a′} {p : lentOn ≡ Data.Bool.true} {alg alg′ : Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) A) A}
          → Rel alg alg′ → Rel (lcata F {at = a} (borrows p) alg) (lcata F {at = a′} (borrows p) alg′)
  cataB-R {a = a} {a′ = a′} {p = p} ra = rel (cataB-r {a = a} {a′ = a′} {p = p} ra)

  lend-R : ∀ {E X A B} {b b′ : Tm Γ (E ⊗t X) A B} → Rel b b′ → Rel (lend b) (lend b′)
  lend-R rb = rel λ re rx → fmap-congR (app rb (re , proj₁ rx) (proj₂ rx)) (λ r → proj₁ rx , r)

  blift-R : ∀ {E A B} {f f′ : Tm Γ One A B} → Rel f f′ → Rel (blift {E = E} f) (blift f′)
  blift-R rf = rel λ re rx → app rf tt rx

  bfst-R : ∀ {E₁ E₂ A B} {f f′ : Tm Γ E₁ A B} → Rel f f′ → Rel (bfst {E₂ = E₂} f) (bfst f′)
  bfst-R rf = rel λ re rx → app rf (proj₁ re) rx

  bsnd-R : ∀ {E₁ E₂ A B} {f f′ : Tm Γ E₂ A B} → Rel f f′ → Rel (bsnd {E₁ = E₁} f) (bsnd f′)
  bsnd-R rf = rel λ re rx → app rf (proj₂ re) rx

  bcaseE-R : ∀ {E₁ E₂ A B} {f f′ : Tm Γ E₁ A B} {g g′ : Tm Γ E₂ A B} → Rel f f′ → Rel g g′ → Rel (bcaseE f g) (bcaseE f′ g′)
  bcaseE-R rf rg = rel (bcaseE-r rf rg)

  bout-R : ∀ {F A B} {f f′ : Tm Γ (LF∙ F (μt F)) A B} → Rel f f′ → Rel (bout f) (bout f′)
  bout-R rf = rel (bout-r rf)

  -- closures: their bodies related (each at its own evidence)
  lam-R : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) (γ′ : Gd g n)
        → Rel b n → Rel (llam {E = E} b γ) (llam n γ′)
  lam-R {g = g} b γ n γ′ rbn = rel λ {e} {e′} {x} {x′} re rx →
    ret≈R (λ {a} {a′} ra → ≈-≈R (lg-coh ρ g b γ tt (x , a)) (≈R-≈ (app rbn tt (rx , ra)) (≈-sym (lg-coh ρ′ g n γ′ tt (x′ , a′)))))

  lamω-R : ∀ {E g X A B} (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) (γ′ : Gd g n)
         → Rel b n → Rel (llamω {E = E} b γ) (llamω n γ′)
  lamω-R {g = g} b γ n γ′ rbn = rel λ {e} {e′} {x} {x′} re rx →
    ret≈R (λ {a} {a′} ra → ≈-≈R (lg-coh ρ g b γ x a) (≈R-≈ (app rbn rx ra) (≈-sym (lg-coh ρ′ g n γ′ x′ a′))))

  lamωᶜ-R : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) (γ′ : Gd g n)
          → Rel b n → Rel (llamωᶜ {E = E} b γ) (llamωᶜ n γ′)
  lamωᶜ-R {g = g} b γ n γ′ rbn = rel λ {e} {e′} {x} {x′} re rx →
    ret≈R (λ {a} {a′} ra → ≈-≈R (lg-coh ρ g b γ tt (x , a)) (≈R-≈ (app rbn tt (rx , ra)) (≈-sym (lg-coh ρ′ g n γ′ tt (x′ , a′)))))

  -- (a loop's meaning over related rounds, its two readings the same)
  loop-R : ∀ {E A B} {f f′ : Tm Γ E A (B ⊕t A)} {β : Blk f} {β′ : Blk f′} {v : WalkV β} {v′ : WalkV β′} → Same v v′
         → {r r′ : ⟦ A ⟧ → T∞ ⟦ B ⊕t A ⟧} → (∀ {a a′} → V A a a′ → r a ≈[ V (B ⊕t A) ] r′ a′)
         → ∀ {x x′} → V A x x′ → loopM v r x ≈[ V B ] loopM v′ r′ x′
  loop-R {A = A} {B} s-L  rr {l , a} {.l , a′} (refl , ra) = walkL-congR {RS = V A} {RB = V B} l rr (refl , ra)
  loop-R {A = A} {B} s-N  rr {l , a} {.l , a′} (refl , ra) = walkN-congR {RS = V A} {RB = V B} l rr (refl , ra)
  loop-R {A = A} {B} s-no rr rx = iter-congR {RA = V A} {RB = V B} rr (rr rx)

  -- loops read the same way (`WalkLaws.Same`: walks of one kind, by their list, or both `iter∞`) over related rounds
  iter-R : ∀ {E A B} {f f′ : Tm Γ E A (B ⊕t A)} (β : Blk f) (β′ : Blk f′) → Same (walkV β) (walkV β′) → Rel f f′
         → Rel (liter f β) (liter f′ β′)
  iter-R β β′ sm rf = rel λ re rx → loop-R sm (λ ra → app rf re ra) rx


  ----------------------------------------------------------------------
  -- ★ THE GENERATORS, each related to itself
  ----------------------------------------------------------------------

  private
    ldist-r : ∀ {E X A B} → ∀ {e e′ x x′} → V E e e′ → V (X ⊗t (A ⊕t B)) x x′
            → Lᶜ ρ (ldist {X = X} {A} {B} {E}) e x ≈[ V ((X ⊗t A) ⊕t (X ⊗t B)) ] Lᶜ ρ′ (ldist {X = X} {A} {B} {E}) e′ x′
    ldist-r re (r , PW.inj₁ r′) = ret≈R (PW.inj₁ (r , r′))
    ldist-r re (r , PW.inj₂ r′) = ret≈R (PW.inj₂ (r , r′))

    lzero-r : ∀ {E A} → ∀ {e e′ x x′} → V E e e′ → V Zero x x′ → Lᶜ ρ (lzero {A = A} {E}) e x ≈[ V A ] Lᶜ ρ′ (lzero {A = A} {E}) e′ x′
    lzero-r {x = ()} re

    lOutμ-r : ∀ {F E} → ∀ {e e′ x x′} → V E e e′ → V (μt F) x x′
            → Lᶜ ρ (lOutμ {F = F} {E = E}) e x ≈[ V (LF∙ F (μt F)) ] Lᶜ ρ′ (lOutμ {F = F} {E = E}) e′ x′
    lOutμ-r {F} re refl = ret≈R (VL-refl {X = μt F} F (λ _ → refl) _)

  lid-R : ∀ {E A} → Rel (lid {A = A} {E}) lid
  lid-R = rel λ re rx → ret≈R rx

  ρl-R : ∀ {E A} → Rel (ρl {A = A} {E}) ρl
  ρl-R = rel λ re rx → ret≈R (proj₁ rx)

  ρl⁻-R : ∀ {E A} → Rel (ρl⁻ {A = A} {E}) ρl⁻
  ρl⁻-R = rel λ re r → ret≈R (r , tt)

  lul-R : ∀ {E A} → Rel (lul {A = A} {E}) lul
  lul-R = rel λ re rx → ret≈R (proj₂ rx)

  lul⁻-R : ∀ {E A} → Rel (lul⁻ {A = A} {E}) lul⁻
  lul⁻-R = rel λ re r → ret≈R (tt , r)

  lassoc-R : ∀ {E A B C} → Rel (lassoc {A = A} {B} {C} {E}) lassoc
  lassoc-R = rel λ re rx → ret≈R (proj₁ (proj₁ rx) , (proj₂ (proj₁ rx) , proj₂ rx))

  lassoc⁻-R : ∀ {E A B C} → Rel (lassoc⁻ {A = A} {B} {C} {E}) lassoc⁻
  lassoc⁻-R = rel λ re rx → ret≈R ((proj₁ rx , proj₁ (proj₂ rx)) , proj₂ (proj₂ rx))

  lswap-R : ∀ {E A B} → Rel (lswap {A = A} {B} {E}) lswap
  lswap-R = rel λ re rx → ret≈R (proj₂ rx , proj₁ rx)

  dup-R : ∀ {E A} → Rel (dup {A = A} {E}) dup
  dup-R = rel λ re r → ret≈R (r , r)

  drop-R : ∀ {E A} → Rel (drop {A = A} {E}) drop
  drop-R = rel λ re r → ret≈R tt

  linl-R : ∀ {E A B} → Rel (linl {A = A} {B} {E}) linl
  linl-R = rel λ re r → ret≈R (PW.inj₁ r)

  linr-R : ∀ {E A B} → Rel (linr {A = A} {B} {E}) linr
  linr-R = rel λ re r → ret≈R (PW.inj₂ r)

  lzero-R : ∀ {E A} → Rel (lzero {A = A} {E}) lzero
  lzero-R {E} {A} = rel (lzero-r {E} {A})

  ldist-R : ∀ {E X A B} → Rel (ldist {X = X} {A} {B} {E}) ldist
  ldist-R {E} {X} {A} {B} = rel (ldist-r {E} {X} {A} {B})

  lIn-R : ∀ {F E} → Rel (lIn {F = F} {E = E}) lIn
  lIn-R {F} = rel λ re r → ret≈R (cong (λ z → inμ (coh F (μt F) z)) (VL≡ {X = μt F} F (λ e → e) r))

  lOutμ-R : ∀ {F E} → Rel (lOutμ {F = F} {E = E}) lOutμ
  lOutμ-R {F} {E} = rel (lOutμ-r {F} {E})

  lclo-R : ∀ {F l k g X A B E} (p : Γ ∋[ l ] sg k g X A B) → Rel (lclo F {E = E} p) (lclo F p)
  lclo-R {F} p = rel λ re r → ret≈R (clo-V F r)

  lapp-R : ∀ {l g X A B E} (p : Γ ∋[ l ] sg once g X A B) → Rel (lapp {E = E} p) (lapp p)
  lapp-R p = rel λ re rx → lookupV vρ p (proj₁ rx) (proj₂ rx)

  bcopy-R : ∀ {E} → Rel (bcopy {E = E}) bcopy
  bcopy-R = rel λ re r → ret≈R re

  bapp-R : ∀ {l g X A B} (p : Γ ∋[ l ] sg many g X A B) → Rel (bapp p) (bapp p)
  bapp-R p = rel λ re r → lookupV vρ p re r

  lev-R : ∀ {g A B E} → Rel (lev {g = g} {A = A} {B = B} {E = E}) lev
  lev-R = rel λ re rx → proj₁ rx (proj₂ rx)

  bev-R : ∀ {g A B} → Rel (bev {g = g} {A = A} {B = B}) bev
  bev-R = rel λ re r → re r

  levω-R : ∀ {g A B E} → Rel (levω {g = g} {A = A} {B = B} {E = E}) levω
  levω-R = rel λ re rx → proj₁ rx (proj₂ rx)

  lunf-R : ∀ {F S E} → Rel (lunf {F = F} {S = S} {E = E}) lunf
  lunf-R {F} {S} = rel λ {e} {e′} {x} {x′} re rx →
    ret≈R (ana-V F S (proj₁ x) (proj₁ x′) (λ {s₁} {s₁′} r → TR-emb (proj₁ x s₁) (proj₁ x′ s₁′) (proj₁ rx r)) (proj₂ rx))

  lout-R : ∀ {F E} → Rel (lout {F = F} {E = E}) lout
  lout-R {F} = rel λ re q → emb-TR (TR-bind (VNu.vout q) (λ r → tret (LR→V {F = F} F r)))

  lconst-R : ∀ {b E} (v : Lit b) → Rel (lconst {E = E} v) (lconst v)
  lconst-R v = rel λ re r → ret≈R refl

  lop-R : ∀ (s : Sig) {E} → Rel (lop s {E = E}) (lop s)
  lop-R s = rel λ {e} {e′} {x} {x′} re r →
    subst (λ z → emb (opB s x) ≈[ V ⌜ scod s ⌝ ] emb (opB s z)) (Vf≡ (sdom s) r) (≈→≈R (Vf-refl (scod s)) ≈-refl)

  -- a walk's round over related parts (its fixed structure, `Syntax.k-roundL`'s index, by the congruences)
  roundL-R : ∀ {E b A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E ((Bt b ⊗t One) ⊗t A) A}
             (βn : Blk nc) (βs : Blk st) (βn′ : Blk nc′) (βs′ : Blk st′)
           → Rel nc nc′ → Rel st st′ → Rel (idx (k-roundL βn βs)) (idx (k-roundL βn′ βs′))
  roundL-R βn βs βn′ βs′ rn rs =
    comp-R (case-R (comp-R linl-R (comp-R rn lswap-R))
                   (comp-R linr-R (comp-R (tens-R lid-R (comp-R rs lswap-R))
                     (comp-R lswap-R (comp-R lassoc⁻-R (tens-R lid-R (comp-R lassoc⁻-R (tens-R lid-R lul⁻-R))))))))
           (comp-R ldist-R (comp-R lswap-R (tens-R lOutμ-R lid-R)))

  roundN-R : ∀ {E A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E (One ⊗t A) A}
             (βn : Blk nc) (βs : Blk st) (βn′ : Blk nc′) (βs′ : Blk st′)
           → Rel nc nc′ → Rel st st′ → Rel (idx (k-roundN βn βs)) (idx (k-roundN βn′ βs′))
  roundN-R βn βs βn′ βs′ rn rs =
    comp-R (case-R (comp-R linl-R (comp-R rn lswap-R))
                   (comp-R linr-R (comp-R (tens-R lid-R (comp-R rs lswap-R))
                     (comp-R lswap-R (comp-R lassoc⁻-R (tens-R lid-R lul⁻-R))))))
           (comp-R ldist-R (comp-R lswap-R (tens-R lOutμ-R lid-R)))

  -- ★ two walks over related parts
  walkL-R : ∀ {E b A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E ((Bt b ⊗t One) ⊗t A) A}
            (βn : Blk nc) (βs : Blk st) (βn′ : Blk nc′) (βs′ : Blk st′)
          → Rel nc nc′ → Rel st st′ → Rel (liter _ (k-roundL βn βs)) (liter _ (k-roundL βn′ βs′))
  walkL-R βn βs βn′ βs′ rn rs = iter-R (k-roundL βn βs) (k-roundL βn′ βs′) s-L (roundL-R βn βs βn′ βs′ rn rs)

  walkN-R : ∀ {E A B} {nc nc′ : Tm Γ E (One ⊗t A) B} {st st′ : Tm Γ E (One ⊗t A) A}
            (βn : Blk nc) (βs : Blk st) (βn′ : Blk nc′) (βs′ : Blk st′)
          → Rel nc nc′ → Rel st st′ → Rel (liter _ (k-roundN βn βs)) (liter _ (k-roundN βn′ βs′))
  walkN-R βn βs βn′ βs′ rn rs = iter-R (k-roundN βn βs) (k-roundN βn′ βs′) s-N (roundN-R βn βs βn′ βs′ rn rs)

  ----------------------------------------------------------------------
  -- ★ EVERY TERM IS RELATED TO ITSELF
  ----------------------------------------------------------------------

  fund : ∀ {E A B} (t : Tm Γ E A B) → Rel t t
  fund lid             = lid-R
  fund (f ∘l g)        = comp-R (fund f) (fund g)
  fund (f ⊗l g)        = tens-R (fund f) (fund g)
  fund ρl              = ρl-R
  fund ρl⁻             = ρl⁻-R
  fund lul             = lul-R
  fund lul⁻            = lul⁻-R
  fund lassoc          = lassoc-R
  fund lassoc⁻         = lassoc⁻-R
  fund lswap           = lswap-R
  fund dup             = dup-R
  fund drop            = drop-R
  fund linl            = linl-R
  fund linr            = linr-R
  fund (lcase f g)     = case-R (fund f) (fund g)
  fund lzero           = lzero-R
  fund ldist           = ldist-R
  fund lIn             = lIn-R
  fund lOutμ           = lOutμ-R
  fund (lcata F owns alg)        = cataO-R (fund alg)
  fund (lcata F (borrows p) alg) = cataB-R (fund alg)
  fund (lclo F p)      = lclo-R p
  fund (lapp p)        = lapp-R p
  fund (lend b)        = lend-R (fund b)
  fund (blift f)       = blift-R (fund f)
  fund (bfst f)        = bfst-R (fund f)
  fund (bsnd f)        = bsnd-R (fund f)
  fund (bcaseE f g)    = bcaseE-R (fund f) (fund g)
  fund (bout f)        = bout-R (fund f)
  fund bcopy           = bcopy-R
  fund (bapp p)        = bapp-R p
  fund (llam b γ)      = lam-R b γ b γ (fund b)
  fund (llamω b γ)     = lamω-R b γ b γ (fund b)
  fund lev             = lev-R
  fund bev             = bev-R
  fund (llamωᶜ b γ)    = lamωᶜ-R b γ b γ (fund b)
  fund levω            = levω-R
  fund lunf            = lunf-R
  fund lout            = lout-R
  fund (lconst v)      = lconst-R v
  fund (lop s)         = lop-R s
  fund (liter f β)     = iter-R β β (same-refl (walkV β)) (fund f)
