-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.ExternalCodomain (plan 0.111 S4 (c))
--
-- An external SigOp's codomain, as a Spec type; and when its answer's
-- destination is passed (`SigOpCall.block-answer`).
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.FlatCore.ExternalCodomain where

open import Data.Bool.Base using (true)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂)
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Once.Spec.ABI using (place; by-ref)
import Once.Spec.Signature as S
open S using (BTy)
import Once.Spec.Type as T
open import Once.Spec.Type using (Base; ∅ₖ; b-var; b-Unit; b-Void; b-Int; b-Float; b-*; b-+)

-- a SigOp's codomain is a Spec type's
typed : ∀ {B} → Base ∅ₖ B → Σ BTy λ b → S.⌜_⌝ {0} b ≡ B
typed (b-var {i = ()} _)
typed b-Unit    = S.unit , refl
typed b-Void    = S.void , refl
typed b-Int     = S.int , refl
typed b-Float   = S.float , refl
typed (b-* a b) = proj₁ (typed a) S.* proj₁ (typed b) , cong₂ T._*_ (proj₂ (typed a)) (proj₂ (typed b))
typed (b-+ a b) = proj₁ (typed a) S.+ proj₁ (typed b) , cong₂ T._+_ (proj₂ (typed a)) (proj₂ (typed b))

-- an answer in memory has its destination passed
ref-block : ∀ b (cB : Base ∅ₖ (S.⌜_⌝ {0} b)) → place b ≡ by-ref → block-answer cB ≡ true
ref-block S.unit    _ ()
ref-block S.void    _ ()
ref-block S.int     _ ()
ref-block S.float   _ ()
ref-block (_ S.* _) (b-* _ _) _ = refl
ref-block (_ S.+ _) (b-+ _ _) _ = refl
