{-# OPTIONS --guardedness #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.FromExprPath — plan 0.159 S1, D518: THE CONTEXT BY PARTS, its
-- meaning. The bridge (`FromExpr.Lq`) holds of each variable only the parts an
-- expression reaches (`PathUse`); the IR's environment holds the variables
-- whole. They are related through the PROJECTION of the IR's environment onto
-- the reached parts (`πP`): a core slot is `W`-related to its variable's
-- projection (`prU`). Each plumbing term of the bridge — cut, restriction,
-- split, variable, binder — returns at once (`Pure`), and its values are the
-- projections of the IR's (the `-W` lemmas): a part both halves of a split
-- reach is the same IR value's projection on each side.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.FromExprPath (fmt : TargetNum) (ans : FFIAnswers) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Data.Product using (_×_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Fin

open import Once.Spec.Type using (Ty)
import Once.Spec.Type
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; _⊑ᵘ_; _⊑∷_; []; _∷_)
import Once.Spec.Grade as G
open import Once.Context using (⟦_⟧ᶜ; _↾_; z≤z; z≤o; z≤m; o≤o; o≤m; m≤m)
open import Once.IRTy using (⌊_⌋)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)

open import Once.LinCore.Core fmt
open import Once.LinCore.PathUse
  using (LU; whole; onlyL; onlyR; bothLR; rt; _∪_; _⊑ₗ_; ⊑w; ⊑L; ⊑LB; ⊑R; ⊑RB; ⊑B; PC; here; inL; inR; snocL; snocR; plug; pathAt;
         PUse; []; _∷_; _⊑ₘ_; ⊑none; ⊑just; _⊑ᵖ_; _↾⁺_; Agree; ag-zero; ag-one; ag-many; _+ᵖ_; hdP; tlP)
open import Once.LinCore.FromExpr fmt
  using (ty; Co⁺; pfstT; psndT; cutS; wkS; weak⁺; spW; spS; split⁺; vatP; navO; bindP; bind0; Rs; pathRd; Pth; p-var; p-fst; p-snd; p-mfst; p-msnd; pvar; pcOf; agree-path; navC; lvNav; pu; agree)
import Once.LinCore.PathUse as PU
open import Once.Surface.Syntax using (Expr)
open import Once.Surface.Elaborate using (elaborate; projUsed; bindEnv)
open import Once.Context using (⊑ᵘ-trans; ⊑ᵘ-*Many; ⊑ᵘ-+ʳ)
open import Once.Spec.Context using (zeroUsage; singleUse; _*ᵘ_)
open import Once.IR.Semantics.Iterative using (T∞; return∞)
open import Relation.Binary.PropositionalEquality using (trans)
open import Once.LinCore.Bridge fmt ans using (W)
open import Once.LinCore.Bisim fmt ans using (_≈_; ≈-refl; ≈-trans; ≈-sym; ret-bind; >>=-cong; _≈[_]_; ret≈R; >>=-congR; ≈-≈R; ≈R-≈)
import Once.IR as M
open import Once.LinCore.NbEPLinCore fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.FromIR fmt using (⟪_⟫)
open import Once.Surface.Elaborate using (restrictEnv)
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv)
open import Once.IRTy using (IRTy)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym)
open import Once.LinCore.FromExprOk fmt ans using (Pure; bind-pure; p-id; p-∘; p-⊗; p-ρ; p-lul; p-drop; rv; carry-pure; mix-pure; restrict-pure; module RelM)
open import Once.LinCore.Grade fmt ans using (blk-coh)
open import Once.LinCore.FromIR fmt using (grade)
import Once.IRTy as I
open import Once.Surface.Properties using (erase-arg-usage)

------------------------------------------------------------------------
-- 1. A SLOT: the IR's projection of a value onto the parts a use reaches.
------------------------------------------------------------------------

prU : ∀ {m} {A : Ty m} (u : LU A) → ⟦ ⌊ A ⌋ ⟧ᴰᴵ → ⟦ ⌊ rt u ⌋ ⟧ᴰᴵ
prU whole        x = x
prU (onlyL u)    x = prU u (proj₁ x)
prU (onlyR v)    x = prU v (proj₂ x)
prU (bothLR u v) x = prU u (proj₁ x) , prU v (proj₂ x)

-- the core's cut, as a value
cutv : ∀ {m} {A : Ty m} (u : LU A) → ⟦ ty A ⟧ → ⟦ ty (rt u) ⟧
cutv whole        x = x
cutv (onlyL u)    x = cutv u (fst x)
cutv (onlyR v)    x = cutv v (snd x)
cutv (bothLR u v) x = cutv u (fst x) , cutv v (snd x)

-- ★ a cut value is the IR's projection
cut-W : ∀ {m} {A : Ty m} (u : LU A) {x x′} → W ⌊ A ⌋ x x′ → W ⌊ rt u ⌋ (cutv u x) (prU u x′)
cut-W whole        w        = w
cut-W (onlyL u)    (w , _)  = cut-W u w
cut-W (onlyR v)    (_ , w)  = cut-W v w
cut-W (bothLR u v) (w , w′) = cut-W u w , cut-W v w′

-- a restriction of a slot, as a value
wkv : ∀ {m} {A : Ty m} {u v : LU A} → u ⊑ₗ v → ⟦ ty (rt v) ⟧ → ⟦ ty (rt u) ⟧
wkv (⊑w {u = u}) x = cutv u x
wkv (⊑L s)       x = wkv s x
wkv (⊑LB s)      x = wkv s (fst x)
wkv (⊑R s)       x = wkv s x
wkv (⊑RB s)      x = wkv s (snd x)
wkv (⊑B s t)     x = wkv s (fst x) , wkv t (snd x)

-- ★ a restricted slot is the IR's projection onto the smaller use
wk-W : ∀ {m} {A : Ty m} {u v : LU A} (s : u ⊑ₗ v) {x x′} → W ⌊ rt v ⌋ x (prU v x′) → W ⌊ rt u ⌋ (wkv s x) (prU u x′)
wk-W (⊑w {u = u}) w        = cut-W u w
wk-W (⊑L s)       w        = wk-W s w
wk-W (⊑LB s)      (w , _)  = wk-W s w
wk-W (⊑R s)       w        = wk-W s w
wk-W (⊑RB s)      (_ , w)  = wk-W s w
wk-W (⊑B s t)     (w , w′) = wk-W s w , wk-W t w′

------------------------------------------------------------------------
-- 2. A CONTEXT: the IR's environment projected onto the parts reached.
------------------------------------------------------------------------

πP : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} → Agree P Ψ → ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ → ⟦ ⌊ ⟦ Γ ↾⁺ P ⟧ᶜ ⌋ ⟧ᴰᴵ
πP []                    x = x
πP (ag-zero ∷ a)         x = πP a x
πP (ag-one {u = u} ∷ a)  x = πP a (proj₁ x) , prU u (proj₂ x)
πP (ag-many {u = u} ∷ a) x = πP a (proj₁ x) , prU u (proj₂ x)

-- (agreement is a proposition: the projection does not depend on its proof)
agree-irr : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} (a b : Agree P Ψ) → a ≡ b
agree-irr []            []            = refl
agree-irr (ag-zero ∷ a) (ag-zero ∷ b) = Relation.Binary.PropositionalEquality.cong (ag-zero ∷_) (agree-irr a b)
  where import Relation.Binary.PropositionalEquality
agree-irr (ag-one ∷ a)  (ag-one ∷ b)  = Relation.Binary.PropositionalEquality.cong (ag-one ∷_) (agree-irr a b)
  where import Relation.Binary.PropositionalEquality
agree-irr (ag-many ∷ a) (ag-many ∷ b) = Relation.Binary.PropositionalEquality.cong (ag-many ∷_) (agree-irr a b)
  where import Relation.Binary.PropositionalEquality

-- the core's restriction of the context, as a value
wv⁺ : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} → P ⊑ᵖ Q → ⟦ Co⁺ Γ Q ⟧ → ⟦ Co⁺ Γ P ⟧
wv⁺ {Γ = SC.∅}       []                        x = x
wv⁺ {Γ = Γ SC.▸ A} (⊑none {y = nothing} ∷ s) x = wv⁺ {Γ = Γ} s x
wv⁺ {Γ = Γ SC.▸ A} (⊑none {y = just v} ∷ s)  x = wv⁺ {Γ = Γ} s (fst x)
wv⁺ {Γ = Γ SC.▸ A} (⊑just r ∷ s)            x = wv⁺ {Γ = Γ} s (fst x) , wkv r (snd x)

-- ★ the core's restriction against the IR's: each by its own usage
weak⁺-W : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} {Ψ Ψ′ : Usage n} (s : P ⊑ᵖ Q) (aP : Agree P Ψ) (aQ : Agree Q Ψ′) (p : Ψ ⊑ᵘ Ψ′)
        → ∀ {x x′} → W ⌊ ⟦ Γ ↾⁺ Q ⟧ᶜ ⌋ x (πP aQ x′) → W ⌊ ⟦ Γ ↾⁺ P ⟧ᶜ ⌋ (wv⁺ {Γ = Γ} s x) (πP aP (rv {Γ = Γ} p x′))
weak⁺-W {Γ = SC.∅}       []                        []            []            []         w        = w
weak⁺-W {Γ = Γ SC.▸ A} (⊑none {y = nothing} ∷ s) (ag-zero ∷ aP) (ag-zero ∷ aQ) (z≤z ⊑∷ p) w        = weak⁺-W {Γ = Γ} s aP aQ p w
weak⁺-W {Γ = Γ SC.▸ A} (⊑none {y = just v} ∷ s)  (ag-zero ∷ aP) (ag-one ∷ aQ)  (z≤o ⊑∷ p) (w , _)  = weak⁺-W {Γ = Γ} s aP aQ p w
weak⁺-W {Γ = Γ SC.▸ A} (⊑none {y = just v} ∷ s)  (ag-zero ∷ aP) (ag-many ∷ aQ) (z≤m ⊑∷ p) (w , _)  = weak⁺-W {Γ = Γ} s aP aQ p w
weak⁺-W {Γ = Γ SC.▸ A} (⊑just r ∷ s)            (ag-one ∷ aP)  (ag-one ∷ aQ)  (o≤o ⊑∷ p) (w , wa) = weak⁺-W {Γ = Γ} s aP aQ p w , wk-W r wa
weak⁺-W {Γ = Γ SC.▸ A} (⊑just r ∷ s)            (ag-one ∷ aP)  (ag-many ∷ aQ) (o≤m ⊑∷ p) (w , wa) = weak⁺-W {Γ = Γ} s aP aQ p w , wk-W r wa
weak⁺-W {Γ = Γ SC.▸ A} (⊑just r ∷ s)            (ag-many ∷ aP) (ag-many ∷ aQ) (m≤m ⊑∷ p) (w , wa) = weak⁺-W {Γ = Γ} s aP aQ p w , wk-W r wa

------------------------------------------------------------------------
-- 3. PURE: each plumbing term returns its value at once.
------------------------------------------------------------------------

module _ {L : Cx} (δ : Env L) {E : LTy} where

  p-pfst : ∀ {X Y} → Pure δ (pfstT {L} {E} {X} {Y}) fst
  p-pfst e (x , y) = bind-pure (≈-trans ret-bind ret-bind)

  p-psnd : ∀ {X Y} → Pure δ (psndT {L} {E} {X} {Y}) snd
  p-psnd e (x , y) = bind-pure (≈-trans ret-bind ret-bind)

  cut-pure : ∀ {m} {A : Ty m} (u : LU A) → Pure δ (cutS {L} {E} u) (cutv u)
  cut-pure whole        e x       = ≈-refl
  cut-pure (onlyL {A = X} {B = Y} u) e x = ≈-trans (bind-pure (p-pfst {X = ty X} {Y = ty Y} e x)) (cut-pure u e (fst x))
  cut-pure (onlyR {A = X} {B = Y} v) e x = ≈-trans (bind-pure (p-psnd {X = ty X} {Y = ty Y} e x)) (cut-pure v e (snd x))
  cut-pure (bothLR u v) e (x , y) = ≈-trans (bind-pure (cut-pure u e x)) (bind-pure (cut-pure v e y))

  wk-pure : ∀ {m} {A : Ty m} {u v : LU A} (s : u ⊑ₗ v) → Pure δ (wkS {L} {E} s) (wkv s)
  wk-pure (⊑w {u = u}) e x       = cut-pure u e x
  wk-pure (⊑L s)       e x       = wk-pure s e x
  wk-pure (⊑LB {u′ = u′} {v = v} s) e x = ≈-trans (bind-pure (p-pfst {X = ty (rt u′)} {Y = ty (rt v)} e x)) (wk-pure s e (fst x))
  wk-pure (⊑R s)       e x       = wk-pure s e x
  wk-pure (⊑RB {u = u} {v′ = v′} s) e x = ≈-trans (bind-pure (p-psnd {X = ty (rt u)} {Y = ty (rt v′)} e x)) (wk-pure s e (snd x))
  wk-pure (⊑B s t)     e (x , y) = ≈-trans (bind-pure (wk-pure s e x)) (bind-pure (wk-pure t e y))

  weak⁺-pure : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} (s : P ⊑ᵖ Q) → Pure δ (weak⁺ {L} {E} {Γ = Γ} s) (wv⁺ {Γ = Γ} s)
  weak⁺-pure {Γ = SC.∅}       []                        e x       = ≈-refl
  weak⁺-pure {Γ = Γ SC.▸ A} (⊑none {y = nothing} ∷ s) e x       = weak⁺-pure {Γ = Γ} s e x
  weak⁺-pure {Γ = Γ SC.▸ A} (⊑none {y = just v} ∷ s)  e (x , a) = bind-pure (≈-trans (bind-pure (weak⁺-pure {Γ = Γ} s e x)) ret-bind)
  weak⁺-pure {Γ = Γ SC.▸ A} (⊑just r ∷ s)            e (x , a) = ≈-trans (bind-pure (weak⁺-pure {Γ = Γ} s e x)) (bind-pure (wk-pure r e a))

------------------------------------------------------------------------
-- 4. ★ THE SPLIT BY PARTS: each half is the IR's projection of the same value.
------------------------------------------------------------------------

-- a use's parts beside the whole, as a value
swv : ∀ {m} {A : Ty m} (u : LU A) → ⟦ ty A ⟧ → ⟦ ty (rt u) ⟧ × ⟦ ty A ⟧
swv whole        x = x , x
swv (onlyL u)    x = fst (swv u (fst x)) , (snd (swv u (fst x)) , snd x)
swv (onlyR v)    x = fst (swv v (snd x)) , (fst x , snd (swv v (snd x)))
swv (bothLR u v) x = (fst (swv u (fst x)) , fst (swv v (snd x))) , (snd (swv u (fst x)) , snd (swv v (snd x)))

swv-W : ∀ {m} {A : Ty m} (u : LU A) {x x′} → W ⌊ A ⌋ x x′
      → W ⌊ rt u ⌋ (fst (swv u x)) (prU u x′) × W ⌊ A ⌋ (snd (swv u x)) x′
swv-W whole        w        = w , w
swv-W (onlyL u)    (w , w′) = proj₁ (swv-W u w) , (proj₂ (swv-W u w) , w′)
swv-W (onlyR v)    (w , w′) = proj₁ (swv-W v w′) , (w , proj₂ (swv-W v w′))
swv-W (bothLR u v) (w , w′) = (proj₁ (swv-W u w) , proj₁ (swv-W v w′)) , (proj₂ (swv-W u w) , proj₂ (swv-W v w′))

-- a slot routed to two uses, as a value
svS : ∀ {m} {A : Ty m} (u v : LU A) → ⟦ ty (rt (u ∪ v)) ⟧ → ⟦ ty (rt u) ⟧ × ⟦ ty (rt v) ⟧
svS {A = A} whole v x = snd (swv {A = A} v x) , fst (swv {A = A} v x)
svS {A = A} (onlyL u) whole x = swv {A = A} (onlyL u) x
svS (onlyL u)    (onlyL u′)     x = svS u u′ x
svS (onlyL u)    (onlyR v)      x = x
svS (onlyL u)    (bothLR u′ v)  x = fst (svS u u′ (fst x)) , (snd (svS u u′ (fst x)) , snd x)
svS {A = A} (onlyR v) whole x = swv {A = A} (onlyR v) x
svS (onlyR v)    (onlyL u)      x = snd x , fst x
svS (onlyR v)    (onlyR v′)     x = svS v v′ x
svS (onlyR v)    (bothLR u v′)  x = fst (svS v v′ (snd x)) , (fst x , snd (svS v v′ (snd x)))
svS {A = A} (bothLR u v) whole x = swv {A = A} (bothLR u v) x
svS (bothLR u v) (onlyL u′)     x = (fst (svS u u′ (fst x)) , snd x) , snd (svS u u′ (fst x))
svS (bothLR u v) (onlyR v′)     x = (fst x , fst (svS v v′ (snd x))) , snd (svS v v′ (snd x))
svS (bothLR u v) (bothLR u′ v′) x = (fst (svS u u′ (fst x)) , fst (svS v v′ (snd x))) , (snd (svS u u′ (fst x)) , snd (svS v v′ (snd x)))

-- ★ the two halves of a routed slot are the IR value's two projections
svS-W : ∀ {m} {A : Ty m} (u v : LU A) {x x′} → W ⌊ rt (u ∪ v) ⌋ x (prU (u ∪ v) x′)
      → W ⌊ rt u ⌋ (fst (svS u v x)) (prU u x′) × W ⌊ rt v ⌋ (snd (svS u v x)) (prU v x′)
svS-W {A = A} whole v w = proj₂ (swv-W {A = A} v w) , proj₁ (swv-W {A = A} v w)
svS-W {A = A} (onlyL u) whole w = swv-W {A = A} (onlyL u) w
svS-W (onlyL u)    (onlyL u′)     w        = svS-W u u′ w
svS-W (onlyL u)    (onlyR v)      (w , w′) = w , w′
svS-W (onlyL u)    (bothLR u′ v)  (w , w′) = proj₁ (svS-W u u′ w) , (proj₂ (svS-W u u′ w) , w′)
svS-W {A = A} (onlyR v) whole w = swv-W {A = A} (onlyR v) w
svS-W (onlyR v)    (onlyL u)      (w , w′) = w′ , w
svS-W (onlyR v)    (onlyR v′)     w        = svS-W v v′ w
svS-W (onlyR v)    (bothLR u v′)  (w , w′) = proj₁ (svS-W v v′ w′) , (w , proj₂ (svS-W v v′ w′))
svS-W {A = A} (bothLR u v) whole w = swv-W {A = A} (bothLR u v) w
svS-W (bothLR u v) (onlyL u′)     (w , w′) = (proj₁ (svS-W u u′ w) , w′) , proj₂ (svS-W u u′ w)
svS-W (bothLR u v) (onlyR v′)     (w , w′) = (w , proj₁ (svS-W v v′ w′)) , proj₂ (svS-W v v′ w′)
svS-W (bothLR u v) (bothLR u′ v′) (w , w′) = (proj₁ (svS-W u u′ w) , proj₁ (svS-W v v′ w′)) , (proj₂ (svS-W u u′ w) , proj₂ (svS-W v v′ w′))

module _ {L : Cx} (δ : Env L) {E : LTy} where

  -- (each case on its own term, as `FromExprOk.p-splitP`)
  spW-pure : ∀ {m} {A : Ty m} (u : LU A) → Pure δ (spW {L} {E} {A = A} u) (swv u)
  spW-pure whole        e x       = ≈-refl
  spW-pure (onlyL u)    e (a , b) = ≈-trans (bind-pure (≈-trans (bind-pure (spW-pure u e a)) (bind-pure ≈-refl))) ≈-refl
  spW-pure (onlyR v)    e (a , b) =
    ≈-trans (bind-pure (≈-trans (bind-pure (≈-trans (bind-pure (≈-trans (bind-pure ≈-refl) (bind-pure (spW-pure v e b)))) ≈-refl))
                                (≈-trans (bind-pure ≈-refl) (bind-pure ≈-refl))))
            ≈-refl
  spW-pure (bothLR {A = X′} {B = Y′} u v) e (a , b) =
    ≈-trans (bind-pure (≈-trans (bind-pure (spW-pure u e a)) (bind-pure (spW-pure v e b))))
            (mix-pure δ {E = E} {X = ty (rt u)} {Y = ty X′} {Z = ty (rt v)} {U = ty Y′} e ((fst (swv u a) , snd (swv u a)) , (fst (swv v b) , snd (swv v b))))

  spS-pure : ∀ {m} {A : Ty m} (u v : LU A) → Pure δ (spS {L} {E} {A = A} u v) (svS u v)
  spS-pure {A = A} whole v e x = ≈-trans (bind-pure (spW-pure {A = A} v e x)) ≈-refl
  spS-pure {A = A} (onlyL u) whole e x = spW-pure {A = A} (onlyL u) e x
  spS-pure (onlyL u)    (onlyL u′)     e x       = spS-pure u u′ e x
  spS-pure (onlyL u)    (onlyR v)      e x       = ≈-refl
  spS-pure (onlyL u)    (bothLR u′ v)  e (a , b) = ≈-trans (bind-pure (≈-trans (bind-pure (spS-pure u u′ e a)) (bind-pure ≈-refl))) ≈-refl
  spS-pure {A = A} (onlyR v) whole e x = spW-pure {A = A} (onlyR v) e x
  spS-pure (onlyR v)    (onlyL u)      e x       = ≈-refl
  spS-pure (onlyR v)    (onlyR v′)     e x       = spS-pure v v′ e x
  spS-pure (onlyR v)    (bothLR u v′)  e (a , b) =
    ≈-trans (bind-pure (≈-trans (bind-pure (≈-trans (bind-pure (≈-trans (bind-pure ≈-refl) (bind-pure (spS-pure v v′ e b)))) ≈-refl))
                                (≈-trans (bind-pure ≈-refl) (bind-pure ≈-refl))))
            ≈-refl
  spS-pure {A = A} (bothLR u v) whole e x = spW-pure {A = A} (bothLR u v) e x
  spS-pure (bothLR u v) (onlyL u′)     e (a , b) =
    ≈-trans (bind-pure (≈-trans (bind-pure (spS-pure u u′ e a)) (bind-pure ≈-refl)))
            (carry-pure δ {E = E} {X = ty (rt u)} {Y = ty (rt u′)} {Z = ty (rt v)} e ((fst (svS u u′ a) , snd (svS u u′ a)) , b))
  spS-pure (bothLR u v) (onlyR v′)     e (a , b) =
    ≈-trans (bind-pure (≈-trans (bind-pure ≈-refl) (bind-pure (spS-pure v v′ e b)))) ≈-refl
  spS-pure (bothLR u v) (bothLR u′ v′) e (a , b) =
    ≈-trans (bind-pure (≈-trans (bind-pure (spS-pure u u′ e a)) (bind-pure (spS-pure v v′ e b))))
            (mix-pure δ {E = E} {X = ty (rt u)} {Y = ty (rt u′)} {Z = ty (rt v)} {U = ty (rt v′)} e ((fst (svS u u′ a) , snd (svS u u′ a)) , (fst (svS v v′ b) , snd (svS v v′ b))))

------------------------------------------------------------------------
-- 5. ★ THE SPLIT OF THE CONTEXT: each half is the IR's environment,
-- restricted to that side's variables, projected onto that side's parts.
------------------------------------------------------------------------

sv⁺ : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) → ⟦ Co⁺ Γ (P +ᵖ Q) ⟧ → ⟦ Co⁺ Γ P ⟧ × ⟦ Co⁺ Γ Q ⟧
sv⁺ SC.∅          []            []            x = x , tt
sv⁺ (Γ SC.▸ A) (nothing ∷ P) (nothing ∷ Q) x = sv⁺ Γ P Q x
sv⁺ (Γ SC.▸ A) (nothing ∷ P) (just v ∷ Q)  x = fst (sv⁺ Γ P Q (fst x)) , (snd (sv⁺ Γ P Q (fst x)) , snd x)
sv⁺ (Γ SC.▸ A) (just u ∷ P)  (nothing ∷ Q) x = (fst (sv⁺ Γ P Q (fst x)) , snd x) , snd (sv⁺ Γ P Q (fst x))
sv⁺ (Γ SC.▸ A) (just u ∷ P)  (just v ∷ Q)  x =
  (fst (sv⁺ Γ P Q (fst x)) , fst (svS u v (snd x))) , (snd (sv⁺ Γ P Q (fst x)) , snd (svS u v (snd x)))

-- ★ (any agreement of the sum, any restriction to each side's usage)
split⁺-W : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) {Σᵘ Ψ₁ Ψ₂ : Usage n}
             (aS : Agree (P +ᵖ Q) Σᵘ) (aP : Agree P Ψ₁) (aQ : Agree Q Ψ₂) (p₁ : Ψ₁ ⊑ᵘ Σᵘ) (p₂ : Ψ₂ ⊑ᵘ Σᵘ)
         → ∀ {x x′} → W ⌊ ⟦ Γ ↾⁺ (P +ᵖ Q) ⟧ᶜ ⌋ x (πP aS x′)
         → W ⌊ ⟦ Γ ↾⁺ P ⟧ᶜ ⌋ (fst (sv⁺ Γ P Q x)) (πP aP (rv {Γ = Γ} p₁ x′))
           × W ⌊ ⟦ Γ ↾⁺ Q ⟧ᶜ ⌋ (snd (sv⁺ Γ P Q x)) (πP aQ (rv {Γ = Γ} p₂ x′))
split⁺-W SC.∅ [] [] [] [] [] [] [] w = tt , tt
split⁺-W (Γ SC.▸ A) (nothing ∷ P) (nothing ∷ Q) (ag-zero ∷ aS) (ag-zero ∷ aP) (ag-zero ∷ aQ) (z≤z ⊑∷ p₁) (z≤z ⊑∷ p₂) w =
  split⁺-W Γ P Q aS aP aQ p₁ p₂ w
split⁺-W (Γ SC.▸ A) (nothing ∷ P) (just v ∷ Q) (ag-one ∷ aS) (ag-zero ∷ aP) (ag-one ∷ aQ) (z≤o ⊑∷ p₁) (o≤o ⊑∷ p₂) (w , wa) =
  proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , (proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , wa)
split⁺-W (Γ SC.▸ A) (nothing ∷ P) (just v ∷ Q) (ag-many ∷ aS) (ag-zero ∷ aP) (ag-one ∷ aQ) (z≤m ⊑∷ p₁) (o≤m ⊑∷ p₂) (w , wa) =
  proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , (proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , wa)
split⁺-W (Γ SC.▸ A) (nothing ∷ P) (just v ∷ Q) (ag-many ∷ aS) (ag-zero ∷ aP) (ag-many ∷ aQ) (z≤m ⊑∷ p₁) (m≤m ⊑∷ p₂) (w , wa) =
  proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , (proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , wa)
split⁺-W (Γ SC.▸ A) (just u ∷ P) (nothing ∷ Q) (ag-one ∷ aS) (ag-one ∷ aP) (ag-zero ∷ aQ) (o≤o ⊑∷ p₁) (z≤o ⊑∷ p₂) (w , wa) =
  (proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , wa) , proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w)
split⁺-W (Γ SC.▸ A) (just u ∷ P) (nothing ∷ Q) (ag-many ∷ aS) (ag-one ∷ aP) (ag-zero ∷ aQ) (o≤m ⊑∷ p₁) (z≤m ⊑∷ p₂) (w , wa) =
  (proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , wa) , proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w)
split⁺-W (Γ SC.▸ A) (just u ∷ P) (nothing ∷ Q) (ag-many ∷ aS) (ag-many ∷ aP) (ag-zero ∷ aQ) (m≤m ⊑∷ p₁) (z≤m ⊑∷ p₂) (w , wa) =
  (proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , wa) , proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w)
split⁺-W (Γ SC.▸ A) (just u ∷ P) (just v ∷ Q) (ag-one ∷ aS) (ag-one ∷ aP) (ag-one ∷ aQ) (o≤o ⊑∷ p₁) (o≤o ⊑∷ p₂) (w , wa) =
  (proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₁ (svS-W u v wa)) , (proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₂ (svS-W u v wa))
split⁺-W (Γ SC.▸ A) (just u ∷ P) (just v ∷ Q) (ag-many ∷ aS) (ag-one ∷ aP) (ag-one ∷ aQ) (o≤m ⊑∷ p₁) (o≤m ⊑∷ p₂) (w , wa) =
  (proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₁ (svS-W u v wa)) , (proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₂ (svS-W u v wa))
split⁺-W (Γ SC.▸ A) (just u ∷ P) (just v ∷ Q) (ag-many ∷ aS) (ag-one ∷ aP) (ag-many ∷ aQ) (o≤m ⊑∷ p₁) (m≤m ⊑∷ p₂) (w , wa) =
  (proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₁ (svS-W u v wa)) , (proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₂ (svS-W u v wa))
split⁺-W (Γ SC.▸ A) (just u ∷ P) (just v ∷ Q) (ag-many ∷ aS) (ag-many ∷ aP) (ag-one ∷ aQ) (m≤m ⊑∷ p₁) (o≤m ⊑∷ p₂) (w , wa) =
  (proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₁ (svS-W u v wa)) , (proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₂ (svS-W u v wa))
split⁺-W (Γ SC.▸ A) (just u ∷ P) (just v ∷ Q) (ag-many ∷ aS) (ag-many ∷ aP) (ag-many ∷ aQ) (m≤m ⊑∷ p₁) (m≤m ⊑∷ p₂) (w , wa) =
  (proj₁ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₁ (svS-W u v wa)) , (proj₂ (split⁺-W Γ P Q aS aP aQ p₁ p₂ w) , proj₂ (svS-W u v wa))

module _ {L : Cx} (δ : Env L) {E : LTy} where

  split⁺-pure : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) → Pure δ (split⁺ {L} {E} Γ P Q) (sv⁺ Γ P Q)
  split⁺-pure SC.∅          []            []            e x       = ≈-refl
  split⁺-pure (Γ SC.▸ A) (nothing ∷ P) (nothing ∷ Q) e x       = split⁺-pure Γ P Q e x
  split⁺-pure (Γ SC.▸ A) (nothing ∷ P) (just v ∷ Q)  e (x , a) =
    ≈-trans (bind-pure (≈-trans (bind-pure (split⁺-pure Γ P Q e x)) (bind-pure ≈-refl))) ≈-refl
  split⁺-pure (Γ SC.▸ A) (just u ∷ P)  (nothing ∷ Q) e (x , a) =
    ≈-trans (bind-pure (≈-trans (bind-pure (split⁺-pure Γ P Q e x)) (bind-pure ≈-refl)))
            (carry-pure δ {E = E} {X = Co⁺ Γ P} {Y = Co⁺ Γ Q} {Z = ty (rt u)} e ((fst (sv⁺ Γ P Q x) , snd (sv⁺ Γ P Q x)) , a))
  split⁺-pure (Γ SC.▸ A) (just u ∷ P)  (just v ∷ Q)  e (x , a) =
    ≈-trans (bind-pure (≈-trans (bind-pure (split⁺-pure Γ P Q e x)) (bind-pure (spS-pure δ {E = E} u v e a))))
            (mix-pure δ {E = E} {X = Co⁺ Γ P} {Y = Co⁺ Γ Q} {Z = ty (rt u)} {U = ty (rt v)} e
                      ((fst (sv⁺ Γ P Q x) , snd (sv⁺ Γ P Q x)) , (fst (svS u v a) , snd (svS u v a))))

------------------------------------------------------------------------
-- 6. A RESTRICTION OF THE IR's environment keeps the parts the path usage
-- reaches (it drops only variables the path usage lacks).
------------------------------------------------------------------------

πP-rv : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ Φ : Usage n} (a : Agree P Ψ) (a′ : Agree P Φ) (p : Ψ ⊑ᵘ Φ)
        (x′ : ⟦ ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋ ⟧ᴰᴵ) → πP a (rv {Γ = Γ} p x′) ≡ πP a′ x′
πP-rv {Γ = SC.∅}       []            []             []         x′ = refl
πP-rv {Γ = Γ SC.▸ A} (ag-zero ∷ a) (ag-zero ∷ a′) (z≤z ⊑∷ p) x′ = πP-rv {Γ = Γ} a a′ p x′
πP-rv {Γ = Γ SC.▸ A} (ag-one {u = u} ∷ a) (ag-one ∷ a′) (o≤o ⊑∷ p) x′ =
  cong (λ z → z , prU u (proj₂ x′)) (πP-rv {Γ = Γ} a a′ p (proj₁ x′))
πP-rv {Γ = Γ SC.▸ A} (ag-one {u = u} ∷ a) (ag-many ∷ a′) (o≤m ⊑∷ p) x′ =
  cong (λ z → z , prU u (proj₂ x′)) (πP-rv {Γ = Γ} a a′ p (proj₁ x′))
πP-rv {Γ = Γ SC.▸ A} (ag-many {u = u} ∷ a) (ag-many ∷ a′) (m≤m ⊑∷ p) x′ =
  cong (λ z → z , prU u (proj₂ x′)) (πP-rv {Γ = Γ} a a′ p (proj₁ x′))

-- the context relation: the core's restricted context against the IR's environment, projected
WP : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} → Agree P Ψ → ⟦ Co⁺ Γ P ⟧ → ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ → Set
WP {Γ = Γ} {P} a x x′ = W ⌊ ⟦ Γ ↾⁺ P ⟧ᶜ ⌋ x (πP a x′)

------------------------------------------------------------------------
-- 7. ★ RELATED TERMS BY PARTS: on related inputs (any relation), related
-- computations (any relation); `RelU`: the input is a restricted context.
------------------------------------------------------------------------

module RelU {L : Cx} (δ : Env L) (ρ : CallEnv) (am : M.AllocMode) where
  open RelM δ ρ using (Rel; relOf)

  record RelG {X Y : LTy} {A B : IRTy} (Ri : ⟦ X ⟧ → ⟦ A ⟧ᴰᴵ → Set) (Ro : ⟦ Y ⟧ → ⟦ B ⟧ᴰᴵ → Set)
              (t : LTm L X Y) (t′ : M.IR A B) : Set where
    constructor mkRelG
    field relG : ∀ {x x′} → Ri x x′ → Lᶜ δ t tt x ≈[ Ro ] evalᴰ fmt ρ t′ x′

  relGOf : ∀ {X Y : LTy} {A B : IRTy} {Ri : ⟦ X ⟧ → ⟦ A ⟧ᴰᴵ → Set} {Ro : ⟦ Y ⟧ → ⟦ B ⟧ᴰᴵ → Set}
             {t : LTm L X Y} {t′ : M.IR A B} → RelG Ri Ro t t′ → ∀ {x x′} → Ri x x′ → Lᶜ δ t tt x ≈[ Ro ] evalᴰ fmt ρ t′ x′
  relGOf r = RelG.relG r

  -- ★ a term over the parts a usage reaches, against the IR's over the whole variables
  RelU : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} (a : Agree P Ψ) {B : IRTy}
       → LTm L (Co⁺ Γ P) ⟪ B ⟫ → M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B → Set
  RelU a {B} t t′ = RelG (WP a) (W B) t t′

  -- a related term after: the result side
  rel-∘G : ∀ {X : LTy} {A B C : IRTy} {Ri : ⟦ X ⟧ → ⟦ A ⟧ᴰᴵ → Set} {f : LTm L ⟪ B ⟫ ⟪ C ⟫} {f′ : M.IR B C}
             {g : LTm L X ⟪ B ⟫} {g′ : M.IR A B}
         → Rel f f′ → RelG Ri (W B) g g′ → RelG Ri (W C) (f ∘l g) (f′ M.∘ g′)
  rel-∘G rf rg = mkRelG λ w → >>=-congR (relGOf rg w) (relOf rf)

  -- ★ THE SPLIT BY PARTS against the IR's copy into two restrictions (any restrictions)
  rel-pairU : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) {Σᵘ Ψ₁ Ψ₂ : Usage n}
                (aS : Agree (P +ᵖ Q) Σᵘ) (aP : Agree P Ψ₁) (aQ : Agree Q Ψ₂) (p₁ : Ψ₁ ⊑ᵘ Σᵘ) (p₂ : Ψ₂ ⊑ᵘ Σᵘ) {A B : IRTy}
                {a : LTm L (Co⁺ Γ P) ⟪ A ⟫} {a′ : M.IR ⌊ ⟦ Γ ↾ Ψ₁ ⟧ᶜ ⌋ A}
                {b : LTm L (Co⁺ Γ Q) ⟪ B ⟫} {b′ : M.IR ⌊ ⟦ Γ ↾ Ψ₂ ⟧ᶜ ⌋ B}
            → RelU aP a a′ → RelU aQ b b′
            → RelU aS ((a ⊗l b) ∘l split⁺ Γ P Q) M.⟨ a′ M.∘ restrictEnv {Γ = Γ} am p₁ , b′ M.∘ restrictEnv {Γ = Γ} am p₂ ⟩
  rel-pairU Γ P Q aS aP aQ p₁ p₂ ra rb = mkRelG λ {x} {x′} w → let sw = split⁺-W Γ P Q aS aP aQ p₁ p₂ w in
    ≈-≈R (bind-pure (split⁺-pure δ Γ P Q tt x))
      (≈R-≈ (>>=-congR (relGOf ra (proj₁ sw)) (λ r → >>=-congR (relGOf rb (proj₂ sw)) (λ r′ → ret≈R (r , r′))))
            (≈-sym (>>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} p₁ x′))
                             (λ _ → >>=-cong (bind-pure (restrict-pure ρ am {Γ = Γ} p₂ x′)) (λ _ → ≈-refl)))))

  -- ★ a restriction on the IR's side alone: the parts reached are the same
  rel-restrictU : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ Φ : Usage n} (a : Agree P Ψ) (a′ : Agree P Φ) (p : Ψ ⊑ᵘ Φ)
                    {B : IRTy} {t : LTm L (Co⁺ Γ P) ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B}
                → RelU a t t′ → RelU a′ t (t′ M.∘ restrictEnv {Γ = Γ} am p)
  rel-restrictU {Γ = Γ} {P = P} a a′ p {t = t} r = mkRelG λ {x} {x′} w →
    ≈R-≈ (relGOf r (subst (λ z → W ⌊ ⟦ Γ ↾⁺ P ⟧ᶜ ⌋ x z) (sym (πP-rv {Γ = Γ} a a′ p x′)) w))
         (≈-sym (bind-pure (restrict-pure ρ am {Γ = Γ} p x′)))

  -- any proof of agreement will do
  rel-agreeU : ∀ {m n} {Γ : Ctx m n} {P : PUse Γ} {Ψ : Usage n} (a b : Agree P Ψ) {B : IRTy}
                 {t : LTm L (Co⁺ Γ P) ⟪ B ⟫} {t′ : M.IR ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ B} → RelU a t t′ → RelU b t t′
  rel-agreeU a b r = subst (λ c → RelU c _ _) (agree-irr a b) r

------------------------------------------------------------------------
-- 8. ★ A VARIABLE AND A PATH: the core moves the path's slot out (its end);
-- the IR reads the variable, then projects along the path.
------------------------------------------------------------------------

-- the IR's value of a variable present in its environment (by presence only)
vvI : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} (i : Data.Fin.Fin n) {u : LU (SC.lookup Γ i)}
    → Agree (pathAt {Γ = Γ} i u) Ψ → ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ → ⟦ ⌊ SC.lookup Γ i ⌋ ⟧ᴰᴵ
vvI {Γ = Γ SC.▸ A} Data.Fin.zero    (ag-one ∷ a)  x′ = proj₂ x′
vvI {Γ = Γ SC.▸ A} Data.Fin.zero    (ag-many ∷ a) x′ = proj₂ x′
vvI {Γ = Γ SC.▸ A} (Data.Fin.suc i) (ag-zero ∷ a) x′ = vvI {Γ = Γ} i a x′

-- the core's slot of a variable at a use of it
slotv : ∀ {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n) (u : LU (SC.lookup Γ i)) → ⟦ Co⁺ Γ (pathAt {Γ = Γ} i u) ⟧ → ⟦ ty (rt u) ⟧
slotv {Γ = Γ SC.▸ A} Data.Fin.zero    u x = snd x
slotv {Γ = Γ SC.▸ A} (Data.Fin.suc i) u x = slotv {Γ = Γ} i u x

slot-W : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} (i : Data.Fin.Fin n) (u : LU (SC.lookup Γ i)) (a : Agree (pathAt {Γ = Γ} i u) Ψ)
       → ∀ {x x′} → WP a x x′ → W ⌊ rt u ⌋ (slotv {Γ = Γ} i u x) (prU u (vvI {Γ = Γ} i a x′))
slot-W {Γ = Γ SC.▸ A} Data.Fin.zero    u (ag-one ∷ a)  (w , wa) = wa
slot-W {Γ = Γ SC.▸ A} Data.Fin.zero    u (ag-many ∷ a) (w , wa) = wa
slot-W {Γ = Γ SC.▸ A} (Data.Fin.suc i) u (ag-zero ∷ a) w        = slot-W {Γ = Γ} i u a w

-- the variable's value depends only on its presence
vvI-indep : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} (i : Data.Fin.Fin n) {u v : LU (SC.lookup Γ i)}
            (a : Agree (pathAt {Γ = Γ} i u) Ψ) (b : Agree (pathAt {Γ = Γ} i v) Ψ) (x′ : ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ)
          → vvI {Γ = Γ} i a x′ ≡ vvI {Γ = Γ} i b x′
vvI-indep {Γ = Γ SC.▸ A} Data.Fin.zero    (ag-one ∷ a)  (ag-one ∷ b)  x′ = refl
vvI-indep {Γ = Γ SC.▸ A} Data.Fin.zero    (ag-many ∷ a) (ag-many ∷ b) x′ = refl
vvI-indep {Γ = Γ SC.▸ A} (Data.Fin.suc i) (ag-zero ∷ a) (ag-zero ∷ b) x′ = vvI-indep {Γ = Γ} i a b x′

-- and is kept by a restriction that keeps the variable
vvI-rv : ∀ {m n} {Γ : Ctx m n} {Ψ Φ : Usage n} (i : Data.Fin.Fin n) {u : LU (SC.lookup Γ i)}
         (a : Agree (pathAt {Γ = Γ} i u) Ψ) (b : Agree (pathAt {Γ = Γ} i u) Φ) (p : Ψ ⊑ᵘ Φ) (x′ : ⟦ ⌊ ⟦ Γ ↾ Φ ⟧ᶜ ⌋ ⟧ᴰᴵ)
       → vvI {Γ = Γ} i a (rv {Γ = Γ} p x′) ≡ vvI {Γ = Γ} i b x′
vvI-rv {Γ = Γ SC.▸ A} Data.Fin.zero    (ag-one ∷ a)  (ag-one ∷ b)  (o≤o ⊑∷ p) x′ = refl
vvI-rv {Γ = Γ SC.▸ A} Data.Fin.zero    (ag-one ∷ a)  (ag-many ∷ b) (o≤m ⊑∷ p) x′ = refl
vvI-rv {Γ = Γ SC.▸ A} Data.Fin.zero    (ag-many ∷ a) (ag-many ∷ b) (m≤m ⊑∷ p) x′ = refl
vvI-rv {Γ = Γ SC.▸ A} (Data.Fin.suc i) (ag-zero ∷ a) (ag-zero ∷ b) (z≤z ⊑∷ p) x′ = vvI-rv {Γ = Γ} i a b p x′

-- the IR's projections along a path, root first
projPC : ∀ {m} {A B : Ty m} → PC A B → ⟦ ⌊ A ⌋ ⟧ᴰᴵ → ⟦ ⌊ B ⌋ ⟧ᴰᴵ
projPC here     a = a
projPC (inL pc) a = projPC pc (proj₁ a)
projPC (inR pc) a = projPC pc (proj₂ a)

projPC-snocL : ∀ {m} {A X Y : Ty m} (pc : PC A (X Once.Spec.Type.* Y)) (a : ⟦ ⌊ A ⌋ ⟧ᴰᴵ) → projPC (snocL pc) a ≡ proj₁ (projPC pc a)
projPC-snocL here     a = refl
projPC-snocL (inL pc) a = projPC-snocL pc (proj₁ a)
projPC-snocL (inR pc) a = projPC-snocL pc (proj₂ a)

projPC-snocR : ∀ {m} {A X Y : Ty m} (pc : PC A (X Once.Spec.Type.* Y)) (a : ⟦ ⌊ A ⌋ ⟧ᴰᴵ) → projPC (snocR pc) a ≡ proj₂ (projPC pc a)
projPC-snocR here     a = refl
projPC-snocR (inL pc) a = projPC-snocR pc (proj₁ a)
projPC-snocR (inR pc) a = projPC-snocR pc (proj₂ a)

-- the core moves the path's slot out unchanged: its end IS the IR's projection
navOv : ∀ {m} {A B : Ty m} (pc : PC A B) → ⟦ ty (rt (plug pc)) ⟧ → ⟦ ty B ⟧
navOv here     s = s
navOv (inL pc) s = navOv pc s
navOv (inR pc) s = navOv pc s

navO-W : ∀ {m} {A B : Ty m} (pc : PC A B) {s a′} → W ⌊ rt (plug pc) ⌋ s (prU (plug pc) a′) → W ⌊ B ⌋ (navOv pc s) (projPC pc a′)
navO-W here     w = w
navO-W (inL pc) w = navO-W pc w
navO-W (inR pc) w = navO-W pc w

module _ {L : Cx} (δ : Env L) {E : LTy} where

  vatP-pure : ∀ {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n) (u : LU (SC.lookup Γ i)) → Pure δ (vatP {L} {E} {Γ = Γ} i u) (slotv {Γ = Γ} i u)
  vatP-pure {Γ = Γ SC.▸ A} Data.Fin.zero    u e x = bind-pure (≈-trans ret-bind ret-bind)
  vatP-pure {Γ = Γ SC.▸ A} (Data.Fin.suc i) u e x = vatP-pure {Γ = Γ} i u e x

  navO-pure : ∀ {m} {A B : Ty m} (pc : PC A B) → Pure δ (navO {L} {E} pc) (navOv pc)
  navO-pure here     e s = ≈-refl
  navO-pure (inL pc) e s = navO-pure pc e s
  navO-pure (inR pc) e s = navO-pure pc e s

------------------------------------------------------------------------
-- 9. ★ A PATH, related: the IR's elaboration of a path returns the
-- variable's value projected along it; the core's slot is that.
------------------------------------------------------------------------

module PathOK {L : Cx} (rs : Rs L) (δ : Env L) (ρ : CallEnv) (am : M.AllocMode) where
  open RelU δ ρ am

  projUsed-pure : ∀ {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n) (x′ : ⟦ ⌊ ⟦ Γ ↾ singleUse i G.One ⟧ᶜ ⌋ ⟧ᴰᴵ)
                → evalᴰ fmt ρ (projUsed {Γ = Γ} i) x′ ≈ return∞ (vvI {Γ = Γ} i (PU.agree-pathAt {Γ = Γ} i whole) x′)
  projUsed-pure {Γ = Γ SC.▸ A} Data.Fin.zero    x′ = ≈-refl
  projUsed-pure {Γ = Γ SC.▸ A} (Data.Fin.suc i) x′ = projUsed-pure {Γ = Γ} i x′

  -- a value equation, under `return∞`
  ret-≡ : ∀ {X : Set} {m : T∞ X} {v w : X} → m ≈ return∞ v → v ≡ w → m ≈ return∞ w
  ret-≡ h refl = h

  pthv-eq : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e) (x′ : ⟦ ⌊ ⟦ Γ ↾ Ψ ⟧ᶜ ⌋ ⟧ᴰᴵ)
          → evalᴰ fmt ρ (elaborate am e) x′ ≈ return∞ (projPC (pcOf d) (vvI {Γ = Γ} (pvar d) (agree-path d) x′))
  pthv-eq {Γ = Γ} (p-var i) x′ = projUsed-pure {Γ = Γ} i x′
  pthv-eq {Γ = Γ} (p-fst d) x′ =
    ret-≡ (bind-pure (pthv-eq d x′))
          (trans (cong proj₁ (cong (projPC (pcOf d)) (vvI-indep {Γ = Γ} (pvar d) (agree-path d) (agree-path (p-fst d)) x′)))
                 (sym (projPC-snocL (pcOf d) (vvI {Γ = Γ} (pvar d) (agree-path (p-fst d)) x′))))
  pthv-eq {Γ = Γ} (p-snd d) x′ =
    ret-≡ (bind-pure (pthv-eq d x′))
          (trans (cong proj₂ (cong (projPC (pcOf d)) (vvI-indep {Γ = Γ} (pvar d) (agree-path d) (agree-path (p-snd d)) x′)))
                 (sym (projPC-snocR (pcOf d) (vvI {Γ = Γ} (pvar d) (agree-path (p-snd d)) x′))))
  pthv-eq {Γ = Γ} (p-mfst {Ψ = Ψ} d) x′ =
    ret-≡ (≈-trans (bind-pure (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} q x′)) (pthv-eq d (rv {Γ = Γ} q x′)))) ≈-refl)
          (trans (cong proj₁ (cong (projPC (pcOf d))
                    (trans (vvI-rv {Γ = Γ} (pvar d) (agree-path d) b q x′)
                           (vvI-indep {Γ = Γ} (pvar d) b (agree-path (p-mfst d)) x′))))
                 (sym (projPC-snocL (pcOf d) (vvI {Γ = Γ} (pvar d) (agree-path (p-mfst d)) x′))))
    where
      q = ⊑ᵘ-trans (⊑ᵘ-*Many Ψ) (⊑ᵘ-+ʳ zeroUsage (G.Many *ᵘ Ψ))
      b = PU.agree-pathAt′ {Γ = Γ} (pvar d) (plug (snocL (pcOf d))) (plug (pcOf d)) (agree-path (p-mfst d))
  pthv-eq {Γ = Γ} (p-msnd {Ψ = Ψ} d) x′ =
    ret-≡ (≈-trans (bind-pure (≈-trans (bind-pure (restrict-pure ρ am {Γ = Γ} q x′)) (pthv-eq d (rv {Γ = Γ} q x′)))) ≈-refl)
          (trans (cong proj₂ (cong (projPC (pcOf d))
                    (trans (vvI-rv {Γ = Γ} (pvar d) (agree-path d) b q x′)
                           (vvI-indep {Γ = Γ} (pvar d) b (agree-path (p-msnd d)) x′))))
                 (sym (projPC-snocR (pcOf d) (vvI {Γ = Γ} (pvar d) (agree-path (p-msnd d)) x′))))
    where
      q = ⊑ᵘ-trans (⊑ᵘ-*Many Ψ) (⊑ᵘ-+ʳ zeroUsage (G.Many *ᵘ Ψ))
      b = PU.agree-pathAt′ {Γ = Γ} (pvar d) (plug (snocR (pcOf d))) (plug (pcOf d)) (agree-path (p-msnd d))

  -- ★ the core's path read against the IR's
  path-ok : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {e : Expr Γ Ψ A} (d : Pth e)
          → RelU (agree-path d) (pathRd rs {Γ = Γ} d) (elaborate am e)
  path-ok {Γ = Γ} d = mkRelG λ {x} {x′} w →
    ≈-≈R (≈-trans (bind-pure (vatP-pure δ {E = One} {Γ = Γ} (pvar d) (plug (pcOf d)) tt x))
                  (navO-pure δ {E = One} (pcOf d) tt (slotv {Γ = Γ} (pvar d) (plug (pcOf d)) x)))
      (≈R-≈ (ret≈R (navO-W (pcOf d) (slot-W {Γ = Γ} (pvar d) (plug (pcOf d)) (agree-path d) w)))
            (≈-sym (pthv-eq d x′)))

------------------------------------------------------------------------
-- 10. ★ A LENT READ walks a slot that holds at least the path's parts.
------------------------------------------------------------------------

-- the value a path reaches inside a slot that holds more
navCv : ∀ {m} {A B : Ty m} (pc : PC A B) {u : LU A} → plug pc ⊑ₗ u → ⟦ ty (rt u) ⟧ → ⟦ ty B ⟧
navCv here     ⊑w      s = s
navCv (inL pc) ⊑w      s = navCv pc ⊑w (fst s)
navCv (inL pc) (⊑L r)  s = navCv pc r s
navCv (inL pc) (⊑LB r) s = navCv pc r (fst s)
navCv (inR pc) ⊑w      s = navCv pc ⊑w (snd s)
navCv (inR pc) (⊑R r)  s = navCv pc r s
navCv (inR pc) (⊑RB r) s = navCv pc r (snd s)

navC-W : ∀ {m} {A B : Ty m} (pc : PC A B) {u : LU A} (r : plug pc ⊑ₗ u) {s a′}
       → W ⌊ rt u ⌋ s (prU u a′) → W ⌊ B ⌋ (navCv pc r s) (projPC pc a′)
navC-W here     ⊑w      w        = w
navC-W (inL pc) ⊑w      (w , _)  = navC-W pc ⊑w w
navC-W (inL pc) (⊑L r)  w        = navC-W pc r w
navC-W (inL pc) (⊑LB r) (w , _)  = navC-W pc r w
navC-W (inR pc) ⊑w      (_ , w)  = navC-W pc ⊑w w
navC-W (inR pc) (⊑R r)  w        = navC-W pc r w
navC-W (inR pc) (⊑RB r) (_ , w)  = navC-W pc r w

-- the end a lent read reaches in the context
endv : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {B : Ty m} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
     → pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ → ⟦ Co⁺ Γ Φ ⟧ → ⟦ ty B ⟧
endv {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            x = navCv pc r (snd x)
endv {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) x = endv {Γ = Γ} i pc s x
endv {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  x = endv {Γ = Γ} i pc s (fst x)

-- the IR's value of the variable the read starts at
vvΦ : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ : Usage n} {B : Ty m} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
    → pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ → Agree Φ Σᵘ → ⟦ ⌊ ⟦ Γ ↾ Σᵘ ⟧ᶜ ⌋ ⟧ᴰᴵ → ⟦ ⌊ SC.lookup Γ i ⌋ ⟧ᴰᴵ
vvΦ {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            (ag-one ∷ a)  x′ = proj₂ x′
vvΦ {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            (ag-many ∷ a) x′ = proj₂ x′
vvΦ {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) (ag-zero ∷ a) x′ = vvΦ {Γ = Γ} i pc s a x′
vvΦ {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  (ag-one ∷ a)  x′ = vvΦ {Γ = Γ} i pc s a (proj₁ x′)
vvΦ {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  (ag-many ∷ a) x′ = vvΦ {Γ = Γ} i pc s a (proj₁ x′)

-- ★ the end reached is the IR's projection along the path
endv-W : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Σᵘ : Usage n} {B : Ty m} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
           (s : pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ) (a : Agree Φ Σᵘ)
       → ∀ {x x′} → WP a x x′ → W ⌊ B ⌋ (endv {Γ = Γ} i pc s x) (projPC pc (vvΦ {Γ = Γ} i pc s a x′))
endv-W {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            (ag-one ∷ a)  (w , wa) = navC-W pc r wa
endv-W {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            (ag-many ∷ a) (w , wa) = navC-W pc r wa
endv-W {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) (ag-zero ∷ a) w        = endv-W {Γ = Γ} i pc s a w
endv-W {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  (ag-one ∷ a)  (w , _)  = endv-W {Γ = Γ} i pc s a w
endv-W {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  (ag-many ∷ a) (w , _)  = endv-W {Γ = Γ} i pc s a w

-- the same variable, read from the whole environment restricted to the path's usage
vvI-vvΦ : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {Ψ Σᵘ : Usage n} {B : Ty m} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
            (s : pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ) (a : Agree Φ Σᵘ) (b : Agree (pathAt {Γ = Γ} i (plug pc)) Ψ) (p : Ψ ⊑ᵘ Σᵘ)
            (x′ : ⟦ ⌊ ⟦ Γ ↾ Σᵘ ⟧ᶜ ⌋ ⟧ᴰᴵ)
        → vvI {Γ = Γ} i b (rv {Γ = Γ} p x′) ≡ vvΦ {Γ = Γ} i pc s a x′
vvI-vvΦ {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s) (ag-one ∷ a)  (ag-one ∷ b)  (o≤o ⊑∷ p) x′ = refl
vvI-vvΦ {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s) (ag-many ∷ a) (ag-one ∷ b)  (o≤m ⊑∷ p) x′ = refl
vvI-vvΦ {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s) (ag-many ∷ a) (ag-many ∷ b) (m≤m ⊑∷ p) x′ = refl
vvI-vvΦ {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) (ag-zero ∷ a) (ag-zero ∷ b) (z≤z ⊑∷ p) x′ =
  vvI-vvΦ {Γ = Γ} i pc s a b p x′
vvI-vvΦ {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  (ag-one ∷ a)  (ag-zero ∷ b) (z≤o ⊑∷ p) x′ =
  vvI-vvΦ {Γ = Γ} i pc s a b p (proj₁ x′)
vvI-vvΦ {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  (ag-many ∷ a) (ag-zero ∷ b) (z≤m ⊑∷ p) x′ =
  vvI-vvΦ {Γ = Γ} i pc s a b p (proj₁ x′)

module _ {L : Cx} (δ : Env L) where

  -- the lent read runs its reader on the end it reaches
  navC-eq : ∀ {m} {A B : Ty m} {X C : LTy} (pc : PC A B) {u : LU A} (r : plug pc ⊑ₗ u) (t : Tm L (ty B) X C) e a
          → Lᶜ δ (navC pc r t) e a ≡ Lᶜ δ t (navCv pc r e) a
  navC-eq here     ⊑w      t e a = refl
  navC-eq (inL pc) ⊑w      t e a = navC-eq pc ⊑w t (fst e) a
  navC-eq (inL pc) (⊑L r)  t e a = navC-eq pc r t e a
  navC-eq (inL pc) (⊑LB r) t e a = navC-eq pc r t (fst e) a
  navC-eq (inR pc) ⊑w      t e a = navC-eq pc ⊑w t (snd e) a
  navC-eq (inR pc) (⊑R r)  t e a = navC-eq pc r t e a
  navC-eq (inR pc) (⊑RB r) t e a = navC-eq pc r t (snd e) a

  lvNav-eq : ∀ {m n} {Γ : Ctx m n} {Φ : PUse Γ} {B : Ty m} {X C : LTy} (i : Data.Fin.Fin n) (pc : PC (SC.lookup Γ i) B)
             (s : pathAt {Γ = Γ} i (plug pc) ⊑ᵖ Φ) (t : Tm L (ty B) X C) (x : ⟦ Co⁺ Γ Φ ⟧) (a : ⟦ X ⟧)
           → Lᶜ δ (lvNav {Γ = Γ} i pc s t) x a ≡ Lᶜ δ t (endv {Γ = Γ} i pc s x) a
  lvNav-eq {Γ = Γ SC.▸ A} Data.Fin.zero    pc (⊑just r ∷ s)            t x a = navC-eq pc r t (snd x) a
  lvNav-eq {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = nothing} ∷ s) t x a = lvNav-eq {Γ = Γ} i pc s t x a
  lvNav-eq {Γ = Γ SC.▸ A} (Data.Fin.suc i) pc (⊑none {y = just v} ∷ s)  t x a = lvNav-eq {Γ = Γ} i pc s t (fst x) a

------------------------------------------------------------------------
-- 11. A BINDER: the bound value cut to the parts the body reaches, against
-- `bindEnv` (which keeps it whole, or drops it at `Zero`).
------------------------------------------------------------------------

bindPv : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) → ⟦ Co⁺ Γ (PU.tlP P) ⊗t ty A ⟧ → ⟦ Co⁺ (Γ SC.▸ A) P ⟧
bindPv (nothing ∷ P) x = fst x
bindPv (just u ∷ P)  x = fst x , cutv u (snd x)

module RelBind {L : Cx} (δ : Env L) (ρ : CallEnv) (am : M.AllocMode) where
  open RelU δ ρ am

  bindP-pure : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) → Pure δ (bindP {L} {One} {Γ = Γ} P) (bindPv {Γ = Γ} P)
  bindP-pure {Γ = Γ} {A = A} (nothing ∷ P) e x = p-pfst δ {E = One} {X = Co⁺ Γ P} {Y = ty A} e x
  bindP-pure {Γ = Γ} {A = A} (just u ∷ P) e (x , a) = ≈-trans (bind-pure ≈-refl) (bind-pure (cut-pure δ {E = One} {A = A} u e a))

  -- ★ the binder's run against `bindEnv`'s, on the body's agreement
  bind-W : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {q : G.Quantity} (P : PUse (Γ SC.▸ A)) (a : Agree P (q ∷ Ψ))
         → ∀ {x x′ b b′} → WP (PU.agree-tl a) x x′ → W ⌊ A ⌋ b b′
         → Lᶜ δ (bindP {L} {One} {Γ = Γ} P) tt (x , b) ≈[ WP a ] evalᴰ fmt ρ (bindEnv {Γ = Γ} {Ψ} {A} am q) (x′ , b′)
  bind-W {Γ = Γ} {A = A} (nothing ∷ P) (ag-zero ∷ a) {x} {x′} {b} w wb = ≈-≈R (bindP-pure {Γ = Γ} {A = A} (nothing ∷ P) tt (x , b)) (ret≈R w)
  bind-W {Γ = Γ} {A = A} (just u ∷ P)  (ag-one ∷ a)  {x} {x′} {b} w wb = ≈-≈R (bindP-pure {Γ = Γ} {A = A} (just u ∷ P) tt (x , b)) (ret≈R (w , cut-W {A = A} u wb))
  bind-W {Γ = Γ} {A = A} (just u ∷ P)  (ag-many ∷ a) {x} {x′} {b} w wb = ≈-≈R (bindP-pure {Γ = Γ} {A = A} (just u ∷ P) tt (x , b)) (ret≈R (w , cut-W {A = A} u wb))

