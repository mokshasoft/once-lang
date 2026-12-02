-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ THE NAMED OPERATIONS AGREE (PLAN-FAITHFUL F3).
--
-- Every operation a judgement row cites (`sub0`, `wk`, and `Knot/SubEnv`'s
-- `nrsK` … `wk2uK`) is a traversal under a named ENVIRONMENT.  Each
-- environment REPRESENTS the Spec substitution the kernel's rule uses, so
-- by F2 the operation at quoted arguments reduces to the quotation of the
-- Spec operation:
--
--   sub0 1 ⌜Γ⌝ ⌜t⌝ ⌜u⌝  ⟶*  ⌜ t[u] ⌝        nrsK ⌜Γ⌝ ⌜A⌝  ⟶*  ⌜ A[nrs] ⌝   …
--
-- The representations are the substitutions' own clauses read back
-- (`cons-z` at the fresh variable, `cons-s` elsewhere).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.OpAgree (𝒮 : Defs) (wf : WfK 𝒮) where



open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Spec.Variance using ( pwShift )
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( ⟶*-trans; ⟶*-con; ⟶*-pairˡ; ⟶*-pairʳ; ⟶*-appˡ; ⟶*-ielimᵗ )
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( wk-cancel-tm )
open import DirectedHoTT.Metatheory.Fundamental.Syntactic 𝒮 using ( ⟨_⟩ᵣ; subTm-var; subTy-var )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( conₗ; v₀; v₁; _,ₚ_ )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf
open import DirectedHoTT.Examples.Knot.Terms 𝒮 wf
open import DirectedHoTT.Examples.Knot.Sub 𝒮 wf
open import DirectedHoTT.Examples.Knot.SubEnv 𝒮 wf
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( quoteCtx; cext )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( DF; mc )
import DirectedHoTT.Examples.Knot.Ren 𝒮 wf as KR
open import DirectedHoTT.Examples.Knot.RenAgree 𝒮 wf using ( RepR; ren-agree-ty; ren-agree-tm )
open import DirectedHoTT.Examples.Knot.SubAgree 𝒮 wf using ( RepS; module ES; module TRR; repS-lift; repR-wk; sub-agree-ty; sub-agree-tm )

private
  variable
    Γ Δ Θ : Cx

------------------------------------------------------------------------
-- 1. THE ENVIRONMENTS REPRESENT the kernel's substitutions.
------------------------------------------------------------------------

-- `single u = (id , u)`
repS-single : {u : RTm Γ} {d : RTm Θ} → RepS (single u) (app (app SINGLE d) (quoteTm u {Θ}))
repS-single vz     = step (ξ-appˡ (ξ-appˡ (β _ _))) (step (ξ-appˡ (β _ _)) ES.cons-z)
repS-single (vs x) = step (ξ-appˡ (ξ-appˡ (β _ _))) (step (ξ-appˡ (β _ _)) (⟶*-trans ES.cons-s (step (β _ _) done)))

-- `nrs`: the fresh variable is `nsuc` of the previous one
repS-nrs : RepS {Γ ∙} {(Γ ∙) ∙} {Θ} nrs (ENRS (dep Γ))
repS-nrs vz     = ES.cons-z
repS-nrs (vs x) = ⟶*-trans ES.cons-s (step (β _ _) done)

-- `pairS`: the fresh variable is the pair of the two new ones
repS-pairS : RepS {Γ ∙} {(Γ ∙) ∙} {Θ} pairS (EPAIR (dep Γ))
repS-pairS vz     = ES.cons-z
repS-pairS (vs x) = ⟶*-trans ES.cons-s (step (β _ _) done)

-- `fsucS`: the fresh variable is `fsuc` of the new one
repS-fsucS : RepS {Γ ∙} {Γ ∙} {Θ} fsucS (EFSUC (dep Γ))
repS-fsucS vz     = ES.cons-z
repS-fsucS (vs x) = ⟶*-trans ES.cons-s (step (β _ _) done)

-- `methS`: the scrutinee is `con` of the payload
repS-methS : RepS {(Γ ∙) ∙} {((Γ ∙) ∙) ∙} {Θ} methS (EMETH (dep Γ))
repS-methS vz          = ES.cons-z
repS-methS (vs vz)     = ⟶*-trans ES.cons-s ES.cons-z
repS-methS (vs (vs x)) = ⟶*-trans ES.cons-s (⟶*-trans ES.cons-s (step (β _ _) done))

-- `single2 i t`: the two binders of a motive instantiated at once
repS-inst : {i t : RTm Γ} → RepS {(Γ ∙) ∙} {Γ} {Θ} (single2 i t) (EINST (dep Γ) (quoteTm i) (quoteTm t))
repS-inst vz          = ES.cons-z
repS-inst (vs vz)     = ⟶*-trans ES.cons-s ES.cons-z
repS-inst (vs (vs x)) = ⟶*-trans ES.cons-s (⟶*-trans ES.cons-s (step (β _ _) done))

-- renamings used as substitutions: `pwShift`, and the motive's lifts
repS-pwS : RepS {(Γ ∙) ∙} {(Γ ∙) ∙} {Θ} ⟨ pwShift ⟩ᵣ (EPWS (dep Γ))
repS-pwS vz     = ES.cons-z
repS-pwS (vs x) = ⟶*-trans ES.cons-s (step (β _ _) done)

repS-wk1 : RepS {Γ} {Γ ∙} {Θ} ⟨ vs ⟩ᵣ WK1
repS-wk1 x = step (β _ _) done

repS-wk2 : RepS {Γ} {(Γ ∙) ∙} {Θ} ⟨ (λ x → vs (vs x)) ⟩ᵣ WK2
repS-wk2 x = step (β _ _) done

------------------------------------------------------------------------
-- 2. ★★ THE OPERATIONS AGREE.
------------------------------------------------------------------------

-- a term's two binders instantiated one at a time ARE `single2`
inst-single2 : (i t : RTm Γ) (s : RTm ((Γ ∙) ∙)) → subTm (single t) (subTm (extS (single i)) s) ≡ subTm (single2 i t) s
inst-single2 i t s = trans (subTm-subTm s) (subTm-cong pt s)
  where
    pt : (x : Var (_ ∙ ∙)) → (single t ∘ₛ extS (single i)) x ≡ single2 i t x
    pt vz          = refl
    pt (vs vz)     = wk-cancel-tm t i
    pt (vs (vs x)) = refl

private
  -- a motive's two binders instantiated one at a time ARE `single2`
  iinst-single2 : (i t : RTm Γ) (M : RTy ((Γ ∙) ∙)) → iinst i t M ≡ subTy (single2 i t) M
  iinst-single2 i t M = trans (subTy-subTy M) (subTy-cong pt M)
    where
      pt : (x : Var (_ ∙ ∙)) → (single t ∘ₛ extS (single i)) x ≡ single2 i t x
      pt vz          = refl
      pt (vs vz)     = wk-cancel-tm t i
      pt (vs (vs x)) = refl


  -- two lifts of a renaming, as a substitution
  lift2-ren : (ρ : Ren Γ Δ) (M : RTy ((Γ ∙) ∙)) → subTy (extS (extS ⟨ ρ ⟩ᵣ)) M ≡ renTy (extR (extR ρ)) M
  lift2-ren ρ M = trans (subTy-cong pt M) (subTy-var (extR (extR ρ)) M)
    where
      pt : (x : Var (_ ∙ ∙)) → extS (extS ⟨ ρ ⟩ᵣ) x ≡ ⟨ extR (extR ρ) ⟩ᵣ x
      pt vz          = refl
      pt (vs vz)     = refl
      pt (vs (vs x)) = refl

  ⟶≡ : {t u u' : RTm Θ} → u ≡ u' → t ⟶* u → t ⟶* u'
  ⟶≡ refl r = r

opaque
  unfolding sub0 KR.wk nrsK pairSK fsucSK methSK lift2K iinstK iinstTmK pwShK wk2uK

  -- β's substitution
  sub0-agree-ty : (A : RTy (Γ ∙)) (u : RTm Γ) → sub0 0 (dep Γ) (quoteTy A {Θ}) (quoteTm u) ⟶* quoteTy (subTy (single u) A)
  sub0-agree-ty A u = sub-agree-ty A repS-single

  sub0-agree-tm : (t : RTm (Γ ∙)) (u : RTm Γ) → sub0 1 (dep Γ) (quoteTm t {Θ}) (quoteTm u) ⟶* quoteTm (subTm (single u) t)
  sub0-agree-tm t u = sub-agree-tm t repS-single

  -- weakening
  wk-agree-ty : (A : RTy Γ) → KR.wk 0 (dep Γ) (quoteTy A {Θ}) ⟶* quoteTy (renTy vs A)
  wk-agree-ty A = ren-agree-ty A repR-wk

  wk-agree-tm : (t : RTm Γ) → KR.wk 1 (dep Γ) (quoteTm t {Θ}) ⟶* quoteTm (renTm vs t)
  wk-agree-tm t = ren-agree-tm t repR-wk

  -- ★ a closed body, weakened to the depth (a definition's δ, `kref`)
  εwk-agree : (Γ : Cx) (b : RTm ε) → KR.εwkK 1 (dep Γ) (quoteTm b {Θ}) ⟶* quoteTm (εwkTm {Γ} b)
  εwk-agree ε b =
    step (natrec-zero _ _) (subst (λ z → quoteTm b ⟶* quoteTm z) (sym εwk-id) done)
    where εwk-id : εwkTm {ε} b ≡ b
          εwk-id = trans (subTm-cong {σ = εsub} {σ' = idₛ} (λ ()) b) (subTm-id b)
  εwk-agree {Θ = Θ} (Γ ∙) b =
    step (natrec-suc (quoteTm b) (KR.wk 1 v₁ v₀) d)
      (subst (_⟶* quoteTm (εwkTm {Γ ∙} b) {Θ}) (sym unfold)
        (⟶*-trans (⟶*-appˡ (⟶*-appˡ (⟶*-ielimᵗ (εwk-agree Γ b))))
          (subst (KR.wk 1 d (quoteTm (εwkTm {Γ} b)) ⟶*_) (cong (λ z → quoteTm z {Θ}) (εwkTm-ren vs b))
                 (wk-agree-tm (εwkTm {Γ} b)))))
    where
      d : RTm Θ
      d = dep Γ
      N : RTm Θ
      N = KR.εwkK 1 d (quoteTm b)
      unfold : subTm (single N) (subTm (extS (single d)) (KR.wk 1 v₁ v₀)) ≡ KR.wk 1 d N
      unfold = trans (cong (subTm (single N)) (KR.wk-sub (extS (single d)) 1 v₁ v₀))
                     (trans (KR.wk-sub (single N) 1 (renTm vs d) v₀)
                            (cong (λ e → KR.wk 1 e N) (wk-cancel-tm N d)))

  -- … and its type, the same tower at sort 0
  εwk-agree-ty : (Γ : Cx) (A : RTy ε) → KR.εwkK 0 (dep Γ) (quoteTy A {Θ}) ⟶* quoteTy (εwkTy {Γ} A)
  εwk-agree-ty ε A =
    step (natrec-zero _ _) (subst (λ z → quoteTy A ⟶* quoteTy z) (sym εwk-id) done)
    where εwk-id : εwkTy {ε} A ≡ A
          εwk-id = trans (subTy-cong {σ = εsub} {σ' = idₛ} (λ ()) A) (subTy-id A)
  εwk-agree-ty {Θ = Θ} (Γ ∙) A =
    step (natrec-suc (quoteTy A) (KR.wk 0 v₁ v₀) d)
      (subst (_⟶* quoteTy (εwkTy {Γ ∙} A) {Θ}) (sym unfold)
        (⟶*-trans (⟶*-appˡ (⟶*-appˡ (⟶*-ielimᵗ (εwk-agree-ty Γ A))))
          (subst (KR.wk 0 d (quoteTy (εwkTy {Γ} A)) ⟶*_) (cong (λ z → quoteTy z {Θ}) (εwk-ren vs A))
                 (wk-agree-ty (εwkTy {Γ} A)))))
    where
      d : RTm Θ
      d = dep Γ
      N : RTm Θ
      N = KR.εwkK 0 d (quoteTy A)
      unfold : subTm (single N) (subTm (extS (single d)) (KR.wk 0 v₁ v₀)) ≡ KR.wk 0 d N
      unfold = trans (cong (subTm (single N)) (KR.wk-sub (extS (single d)) 0 v₁ v₀))
                     (trans (KR.wk-sub (single N) 0 (renTm vs d) v₀)
                            (cong (λ e → KR.wk 0 e N) (wk-cancel-tm N d)))

  -- the eliminators' motive re-basings
  nrs-agree : (A : RTy (Γ ∙)) → nrsK (dep Γ) (quoteTy A {Θ}) ⟶* quoteTy (subTy nrs A)
  nrs-agree A = sub-agree-ty A repS-nrs

  pairS-agree : (A : RTy (Γ ∙)) → pairSK (dep Γ) (quoteTy A {Θ}) ⟶* quoteTy (subTy pairS A)
  pairS-agree A = sub-agree-ty A repS-pairS

  fsucS-agree : (A : RTy (Γ ∙)) → fsucSK (dep Γ) (quoteTy A {Θ}) ⟶* quoteTy (subTy fsucS A)
  fsucS-agree A = sub-agree-ty A repS-fsucS

  methS-agree : (M : RTy ((Γ ∙) ∙)) → methSK (dep Γ) (quoteTy M {Θ}) ⟶* quoteTy (subTy methS M)
  methS-agree M = sub-agree-ty M repS-methS

  -- the motive instantiated at an index and a scrutinee
  iinst-agree : (i t : RTm Γ) (M : RTy ((Γ ∙) ∙)) → iinstK (dep Γ) (quoteTm i {Θ}) (quoteTm t) (quoteTy M) ⟶* quoteTy (iinst i t M)
  iinst-agree i t M = ⟶≡ (cong (λ X → quoteTy X) (sym (iinst-single2 i t M))) (sub-agree-ty M repS-inst)

  -- …and a term's two binders at once (natrec-suc, psplit-β)
  inst-agree : (i t : RTm Γ) (s : RTm ((Γ ∙) ∙)) →
               iinstTmK (dep Γ) (quoteTm i {Θ}) (quoteTm t) (quoteTm s) ⟶* quoteTm (subTm (single t) (subTm (extS (single i)) s))
  inst-agree i t s = ⟶≡ (cong (λ X → quoteTm X) (sym (inst-single2 i t s))) (sub-agree-tm s repS-inst)

  -- `tr-pw`'s shift
  pwSh-agree : (t : RTm ((Γ ∙) ∙)) → pwShK (dep Γ) (quoteTm t {Θ}) ⟶* quoteTm (renTm pwShift t)
  pwSh-agree t = ⟶≡ (cong (λ X → quoteTm X) (subTm-var pwShift t)) (sub-agree-tm t repS-pwS)

  -- `DIh-ρ`'s double lift, and `MethTy`'s
  wk2u-agree : (M : RTy ((Γ ∙) ∙)) → wk2uK (dep Γ) (quoteTy M {Θ}) ⟶* quoteTy (renTy (extR (extR vs)) M)
  wk2u-agree M = ⟶≡ (cong (λ X → quoteTy X) (lift2-ren vs M)) (sub-agree-ty M (repS-lift (repS-lift repS-wk1)))

  lift2-agree : (M : RTy ((Γ ∙) ∙)) → lift2K (dep Γ) (quoteTy M {Θ}) ⟶* quoteTy (wk2M M)
  lift2-agree M = ⟶≡ (cong (λ X → quoteTy X) (lift2-ren (λ x → vs (vs x)) M)) (sub-agree-ty M (repS-lift (repS-lift repS-wk2)))

------------------------------------------------------------------------
-- 3. ★ THE COMPOSITE CODES a row's index cites.
------------------------------------------------------------------------

-- reduction in a node's i-th field.  Stated over the node's HEAD `h` (a
-- variable), not `conₗ k`: on the generic syntax `tag` does not invert, so a
-- `k` read off `tag k` stays unsolved — and the congruence never needed it.
node-1 : {h a a' r : RTm Θ} → a ⟶* a' → con (pair h (a ,ₚ r)) ⟶* con (pair h (a' ,ₚ r))
node-1 r = ⟶*-con (⟶*-pairʳ (⟶*-pairˡ r))

node-2 : {h a b b' r : RTm Θ} → b ⟶* b' → con (pair h (a ,ₚ b ,ₚ r)) ⟶* con (pair h (a ,ₚ b' ,ₚ r))
node-2 r = ⟶*-con (⟶*-pairʳ (⟶*-pairʳ (⟶*-pairˡ r)))

node-3 : {h a b c c' r : RTm Θ} → c ⟶* c' → con (pair h (a ,ₚ b ,ₚ c ,ₚ r)) ⟶* con (pair h (a ,ₚ b ,ₚ c' ,ₚ r))
node-3 r = ⟶*-con (⟶*-pairʳ (⟶*-pairʳ (⟶*-pairʳ (⟶*-pairˡ r))))

node-4 : {h a b c d d' r : RTm Θ} → d ⟶* d' → con (pair h (a ,ₚ b ,ₚ c ,ₚ d ,ₚ r)) ⟶* con (pair h (a ,ₚ b ,ₚ c ,ₚ d' ,ₚ r))
node-4 r = ⟶*-con (⟶*-pairʳ (⟶*-pairʳ (⟶*-pairʳ (⟶*-pairʳ (⟶*-pairˡ r)))))

opaque
  unfolding KR.wk methSK lift2K MethTyK

  -- a description's type: `Π (El I) (Desc I)`
  DF-agree : (I : RTm Γ) → DF (dep Γ) (quoteTm I {Θ}) ⟶* quoteTy (DescF I)
  DF-agree I = node-2 (node-1 (wk-agree-tm I))

  -- the motive's context `(Γ ▹ El I) ▹ IMu I D (var vz)`
  mc-agree : (G : Ctx) (I D : RTm ⌊ G ⌋) →
             mc (dep ⌊ G ⌋) (quoteCtx G {Θ}) (quoteTm I) (quoteTm D) ⟶* quoteCtx (motCtx G I D)
  mc-agree G I D = node-2 (⟶*-trans (node-1 (wk-agree-tm I)) (node-2 (wk-agree-tm D)))

  -- the eliminator's method type
  MethTy-agree : (I D : RTm Γ) (M : RTy ((Γ ∙) ∙)) →
                 MethTyK (dep Γ) (quoteTm I {Θ}) (quoteTm D) (quoteTy M) ⟶* quoteTy (MethTy I D M)
  MethTy-agree {Γ} {Θ} I D M =
    node-2 (⟶*-trans (node-1 A2r) (node-2 (⟶*-trans (node-1 A3r) (node-2 (methS-agree M)))))
    where
      j : RTm Θ
      j = dep Γ
      wD wwD' : RTm Θ
      wD = KR.wk 1 j (quoteTm D)
      wwD' = KR.wk 1 (nsuc j) wD
      wwD : wwD' ⟶* quoteTm (renTm vs (renTm vs D))
      wwD = ⟶*-trans (TRR.trav-t-mono {s = 1} (wk-agree-tm D)) (wk-agree-tm (renTm vs D))
      A2r : kEl (kdpay (KR.wk 1 j (quoteTm I)) wD (kapp wD v0))
            ⟶* quoteTy (El (dpay (renTm vs I) (renTm vs D) (app (renTm vs D) v₀)))
      A2r = node-1 (⟶*-trans (node-1 (wk-agree-tm I)) (⟶*-trans (node-2 (wk-agree-tm D)) (node-3 (node-1 (wk-agree-tm D)))))
      A3r : kDIh wwD' (lift2K j (quoteTy M)) (kapp wwD' v1) v0
            ⟶* quoteTy (DIh (renTm vs (renTm vs D)) (wk2M M) (app (renTm vs (renTm vs D)) v₁) v₀)
      A3r = ⟶*-trans (node-1 wwD) (⟶*-trans (node-2 (lift2-agree M)) (node-3 (node-1 wwD)))
