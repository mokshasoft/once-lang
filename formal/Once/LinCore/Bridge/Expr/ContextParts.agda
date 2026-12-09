{-# OPTIONS --guardedness #-}
-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Bridge.Expr.ContextParts (was `FromExprPath`, T4b) — plan 0.159 S1, D518: THE CONTEXT BY PARTS, its
-- meaning. The bridge (`Bridge.Expr.Translate.Lq`) holds of each variable only the parts an
-- expression reaches (`Bridge.Expr.PathUse`); the IR's environment holds the variables
-- whole. They are related through the PROJECTION of the IR's environment onto
-- the reached parts (`πP`): a core slot is `W`-related to its variable's
-- projection (`prU`). Each plumbing term of the bridge — cut, restriction,
-- split, variable, binder — returns at once (`Pure`), and its values are the
-- projections of the IR's (the `-W` lemmas): a part both halves of a split
-- reach is the same IR value's projection on each side.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.Bridge.Expr.ContextParts (fmt : TargetNum) (ans : FFIAnswers) where

open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (_,_; fst; snd)
open import Data.Product.Base using (_×_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Maybe.Base using (just; nothing)
import Data.Fin

open import Once.Spec.Type using (Ty)
import Once.Spec.Type
import Once.Spec.Context as SC
open import Once.Spec.Context using (Ctx; Usage; _⊑ᵘ_; _⊑∷_; []; _∷_)
import Once.Spec.Grade as G
open import Once.Context using (⟦_⟧ᶜ; _↾_; z≤z; z≤o; z≤m; o≤o; o≤m; m≤m)
open import Once.IRTy using (⌊_⌋)
open import Once.Denotation.ValueDomain using (⟦_⟧ᴰᴵ)

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Bridge.Expr.PathUse
  using (LU; whole; onlyL; onlyR; bothLR; rt; _∪_; _⊑ₗ_; ⊑w; ⊑L; ⊑LB; ⊑R; ⊑RB; ⊑B; PC; here; inL; inR; snocL; snocR; plug; pathAt;
         PUse; []; _∷_; _⊑ₘ_; ⊑none; ⊑just; _⊑ᵖ_; _↾⁺_; Agree; ag-zero; ag-one; ag-many; _+ᵖ_; hdP; tlP)
open import Once.LinCore.Bridge.Expr.Translate fmt
  using (ty; Co⁺; pfstT; psndT; pfstR; psndR; cutR; wkR; weakR; spWR; spSR; splitR; vatR; navR; bindR; cutS; wkS; weak⁺; spW; spS; split⁺; vatP; navO; bindP; bind0; Rs; pathRd; Pth; p-var; p-fst; p-snd; p-mfst; p-msnd; pvar; pcOf; agree-path; navC; lvNav; pu; agree)
import Once.LinCore.Bridge.Expr.PathUse as PU
open import Once.Surface.Syntax using (Expr)
open import Once.Surface.Elaborate using (elaborate; projUsed; bindEnv)
open import Once.Context using (⊑ᵘ-trans; ⊑ᵘ-*Many; ⊑ᵘ-+ʳ)
open import Once.Spec.Context using (zeroUsage; singleUse; _*ᵘ_)
open import Once.IR.Semantics.Iterative using (T∞; return∞)
open import Relation.Binary.PropositionalEquality using (trans)
open import Once.LinCore.Bridge.IR.Relation fmt ans using (W)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈_; ≈-refl; ≈-trans; ≈-sym; >>=-cong; _≈[_]_; ret≈R; >>=-congR; ≈-≈R; ≈R-≈)
import Once.IR as M
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.Bridge.IR.Translate fmt using (⟪_⟫)
open import Once.LinCore.Bridge.Expr.Routing fmt using (⟦_⟧ᵛ)
open import Data.Bool.Base using (false)
open import Once.Surface.Elaborate using (restrictEnv)
open import Once.Denotation.DenotTrace using (evalᴰ; CallEnv)
open import Once.IRTy using (IRTy)
open import Relation.Binary.PropositionalEquality using (cong; subst; sym)
open import Once.LinCore.Bridge.Expr.Meaning fmt ans using (Pure; rt-pure; bind-pure; rv; restrict-pure; module RelM)
open import Once.LinCore.Core.GradeMeaning fmt ans using (blk-coh)
open import Once.LinCore.Bridge.IR.Translate fmt using (grade)

------------------------------------------------------------------------
-- 1. A SLOT: the IR's projection of a value onto the parts a use reaches.
------------------------------------------------------------------------

prU : ∀ {m} {A : Ty m} (u : LU A) → ⟦ ⌊ A ⌋ ⟧ᴰᴵ → ⟦ ⌊ rt u ⌋ ⟧ᴰᴵ
prU whole        x = x
prU (onlyL u)    x = prU u (proj₁ x)
prU (onlyR v)    x = prU v (proj₂ x)
prU (bothLR u v) x = prU u (proj₁ x) , prU v (proj₂ x)

-- the core's cut, as a value (D521: its word's)
cutv : ∀ {m} {A : Ty m} (u : LU A) → ⟦ ty A ⟧ → ⟦ ty (rt u) ⟧
cutv u = ⟦ cutR {d = false} u ⟧ᵛ

-- ★ a cut value is the IR's projection
cut-W : ∀ {m} {A : Ty m} (u : LU A) {x x′} → W ⌊ A ⌋ x x′ → W ⌊ rt u ⌋ (cutv u x) (prU u x′)
cut-W whole        w        = w
cut-W (onlyL u)    (w , _)  = cut-W u w
cut-W (onlyR v)    (_ , w)  = cut-W v w
cut-W (bothLR u v) (w , w′) = cut-W u w , cut-W v w′

-- a restriction of a slot, as a value
wkv : ∀ {m} {A : Ty m} {u v : LU A} → u ⊑ₗ v → ⟦ ty (rt v) ⟧ → ⟦ ty (rt u) ⟧
wkv s = ⟦ wkR {d = false} s ⟧ᵛ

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
wv⁺ {Γ = Γ} s = ⟦ weakR {d = false} {Γ = Γ} s ⟧ᵛ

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

  -- (D521: each is its word's `rt-pure`)
  p-pfst : ∀ {X Y} → Pure δ (pfstT {L} {E} {X} {Y}) fst
  p-pfst {X} {Y} = rt-pure δ {d = false} {E = E} (pfstR {X = X} {Y = Y})

  p-psnd : ∀ {X Y} → Pure δ (psndT {L} {E} {X} {Y}) snd
  p-psnd {X} {Y} = rt-pure δ {d = false} {E = E} (psndR {X = X} {Y = Y})

  cut-pure : ∀ {m} {A : Ty m} (u : LU A) → Pure δ (cutS {L} {E} u) (cutv u)
  cut-pure u = rt-pure δ {d = false} {E = E} (cutR u)

  wk-pure : ∀ {m} {A : Ty m} {u v : LU A} (s : u ⊑ₗ v) → Pure δ (wkS {L} {E} s) (wkv s)
  wk-pure s = rt-pure δ {d = false} {E = E} (wkR s)

  weak⁺-pure : ∀ {m n} {Γ : Ctx m n} {P Q : PUse Γ} (s : P ⊑ᵖ Q) → Pure δ (weak⁺ {L} {E} {Γ = Γ} s) (wv⁺ {Γ = Γ} s)
  weak⁺-pure {Γ = Γ} s = rt-pure δ {d = false} {E = E} (weakR {Γ = Γ} s)

------------------------------------------------------------------------
-- 4. ★ THE SPLIT BY PARTS: each half is the IR's projection of the same value.
------------------------------------------------------------------------

-- a use's parts beside the whole, as a value
swv : ∀ {m} {A : Ty m} (u : LU A) → ⟦ ty A ⟧ → ⟦ ty (rt u) ⟧ × ⟦ ty A ⟧
swv u = ⟦ spWR u ⟧ᵛ

swv-W : ∀ {m} {A : Ty m} (u : LU A) {x x′} → W ⌊ A ⌋ x x′
      → W ⌊ rt u ⌋ (fst (swv u x)) (prU u x′) × W ⌊ A ⌋ (snd (swv u x)) x′
swv-W whole        w        = w , w
swv-W (onlyL u)    (w , w′) = proj₁ (swv-W u w) , (proj₂ (swv-W u w) , w′)
swv-W (onlyR v)    (w , w′) = proj₁ (swv-W v w′) , (w , proj₂ (swv-W v w′))
swv-W (bothLR u v) (w , w′) = (proj₁ (swv-W u w) , proj₁ (swv-W v w′)) , (proj₂ (swv-W u w) , proj₂ (swv-W v w′))

-- a slot routed to two uses, as a value
svS : ∀ {m} {A : Ty m} (u v : LU A) → ⟦ ty (rt (u ∪ v)) ⟧ → ⟦ ty (rt u) ⟧ × ⟦ ty (rt v) ⟧
svS u v = ⟦ spSR u v ⟧ᵛ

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

  spW-pure : ∀ {m} {A : Ty m} (u : LU A) → Pure δ (spW {L} {E} {A = A} u) (swv u)
  spW-pure u = rt-pure δ {E = E} (spWR u)

  spS-pure : ∀ {m} {A : Ty m} (u v : LU A) → Pure δ (spS {L} {E} {A = A} u v) (svS u v)
  spS-pure u v = rt-pure δ {E = E} (spSR u v)

------------------------------------------------------------------------
-- 5. ★ THE SPLIT OF THE CONTEXT: each half is the IR's environment,
-- restricted to that side's variables, projected onto that side's parts.
------------------------------------------------------------------------

sv⁺ : ∀ {m n} (Γ : Ctx m n) (P Q : PUse Γ) → ⟦ Co⁺ Γ (P +ᵖ Q) ⟧ → ⟦ Co⁺ Γ P ⟧ × ⟦ Co⁺ Γ Q ⟧
sv⁺ Γ P Q = ⟦ splitR Γ P Q ⟧ᵛ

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
  split⁺-pure Γ P Q = rt-pure δ {E = E} (splitR Γ P Q)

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
slotv {Γ = Γ} i u = ⟦ vatR {d = false} {Γ = Γ} i u ⟧ᵛ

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
navOv pc = ⟦ navR {d = false} pc ⟧ᵛ

navO-W : ∀ {m} {A B : Ty m} (pc : PC A B) {s a′} → W ⌊ rt (plug pc) ⌋ s (prU (plug pc) a′) → W ⌊ B ⌋ (navOv pc s) (projPC pc a′)
navO-W here     w = w
navO-W (inL pc) w = navO-W pc w
navO-W (inR pc) w = navO-W pc w

module _ {L : Cx} (δ : Env L) {E : LTy} where

  vatP-pure : ∀ {m n} {Γ : Ctx m n} (i : Data.Fin.Fin n) (u : LU (SC.lookup Γ i)) → Pure δ (vatP {L} {E} {Γ = Γ} i u) (slotv {Γ = Γ} i u)
  vatP-pure {Γ = Γ} i u = rt-pure δ {d = false} {E = E} (vatR {Γ = Γ} i u)

  navO-pure : ∀ {m} {A B : Ty m} (pc : PC A B) → Pure δ (navO {L} {E} pc) (navOv pc)
  navO-pure pc = rt-pure δ {d = false} {E = E} (navR pc)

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
bindPv {Γ = Γ} P = ⟦ bindR {d = false} {Γ = Γ} P ⟧ᵛ

module RelBind {L : Cx} (δ : Env L) (ρ : CallEnv) (am : M.AllocMode) where
  open RelU δ ρ am

  bindP-pure : ∀ {m n} {Γ : Ctx m n} {A : Ty m} (P : PUse (Γ SC.▸ A)) → Pure δ (bindP {L} {One} {Γ = Γ} P) (bindPv {Γ = Γ} P)
  bindP-pure {Γ = Γ} P = rt-pure δ {d = false} {E = One} (bindR {Γ = Γ} P)

  -- ★ the binder's run against `bindEnv`'s, on the body's agreement
  bind-W : ∀ {m n} {Γ : Ctx m n} {Ψ : Usage n} {A : Ty m} {q : G.Quantity} (P : PUse (Γ SC.▸ A)) (a : Agree P (q ∷ Ψ))
         → ∀ {x x′ b b′} → WP (PU.agree-tl a) x x′ → W ⌊ A ⌋ b b′
         → Lᶜ δ (bindP {L} {One} {Γ = Γ} P) tt (x , b) ≈[ WP a ] evalᴰ fmt ρ (bindEnv {Γ = Γ} {Ψ} {A} am q) (x′ , b′)
  bind-W {Γ = Γ} {A = A} (nothing ∷ P) (ag-zero ∷ a) {x} {x′} {b} w wb = ≈-≈R (bindP-pure {Γ = Γ} {A = A} (nothing ∷ P) tt (x , b)) (ret≈R w)
  bind-W {Γ = Γ} {A = A} (just u ∷ P)  (ag-one ∷ a)  {x} {x′} {b} w wb = ≈-≈R (bindP-pure {Γ = Γ} {A = A} (just u ∷ P) tt (x , b)) (ret≈R (w , cut-W {A = A} u wb))
  bind-W {Γ = Γ} {A = A} (just u ∷ P)  (ag-many ∷ a) {x} {x′} {b} w wb = ≈-≈R (bindP-pure {Γ = Γ} {A = A} (just u ∷ P) tt (x , b)) (ret≈R (w , cut-W {A = A} u wb))

