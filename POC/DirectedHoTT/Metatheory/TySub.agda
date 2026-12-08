-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- DirectedHoTT · METATHEORY — ★★★ THE **STRUCTURAL** TYPING LEMMAS, SPLIT
-- OUT OF `SubjectReduction`: WHAT CALLERS ACTUALLY USE.
--
-- ⚠⚠ THE SPLIT IS BY CONSUMPTION, NOT BY SUBJECT.  Of the ~100 modules
--   that import `SubjectReduction`, roughly NINETY use exactly ONE name
--   from it: `⊢wk`.  A handful more want `⊢-cast`, `ren-ty`, `Sub⊢`.
--   Only EIGHT want `sr`, `sr*`, or the indexed-ι lemmas — the things
--   the module is NAMED for.
--
-- ★★★ AND THE PRICE OF THAT MISMATCH IS MEASURED.  `SubjectReduction`
--   depends on `Confluence` (8.9 MB) and `Injectivity` (5.4 MB), so every
--   knot module was deserializing the whole confluence proof IN ORDER TO
--   WEAKEN A DERIVATION.  `--profile=all` puts ~70% of a knot module's
--   time in deserialization against ~0ms of TYPING (`Knot/Census`:
--   3,948ms of 5,811ms) — so what a module must READ is the cost, and
--   this is the only lever that touches it.
--
-- ★ WHY THE CUT IS EXACTLY HERE.  `SubjectReduction` lines 1–1644 are
--   closed under themselves except for ONE section — 565–913, the reduct
--   analyses for `sr`'s J and taut cases, which are the only place
--   `Π-reduct`/`ΠRed`/`church-rosserᵀ` are used.  That section defines 19
--   names and NOT ONE of them is used anywhere else in the head; it stays
--   behind.  What is left needs `RedCong` and nothing more.
--
-- ⚠ `SubjectReduction` re-exports this `public`, so nothing that already
--   imported it breaks; a module that wants only weakening imports THIS.
--
-- WHAT IS HERE: `∋-cast`, `⊢-cast`, the type-level commute/cancel lemmas,
-- conversion-survives-renaming, the eliminator naturality layer (plain
-- and indexed), monotonicity, `Ren⊢`/`ren-ty`/`ren-lemma`/`⊢wk`,
-- `Sub⊢`/`sub-ty`/`sub-lemma`/`⊢single`/`⊢[]`, `wk-cancel-tm`.
-- WHAT IS NOT: the reduct analyses, generation, the pw decode joins,
-- `sr`, `sr*`, and the ι/indexed-ι lemmas — all downstream of `sr`.
------------------------------------------------------------------------

------------------------------------------------------------------------
-- OCP-0009 · dHoTT step 28 — (B2, part 2) SUBJECT REDUCTION, completed
--
-- The mechanical closing of subject reduction, on the Π-injectivity of
-- `NbEPDirDBInj` (dHoTT-26). Everything here is confluence-free and reuses the
-- strict substitution laws of `NbEPDirDBPi`/`NbEPDirDBSR`/`NbEPDirDBConf`.
--
--   * Type-level commute/cancel lemmas (`wk-cancel`, `subTy-comm`,
--     `ren-wk-comm`, `ren-comm-ty`, `exts-wk-ty`) — all via the type fusion
--     lemmas + refl/`sub-comm` bridges.
--   * `⟶ᵀ-ren`/`≅ᵀ-ren` — conversion survives renaming; `subTy-monoˢ` — types
--     are monotone in the substitution.
--   * `ren-lemma` / `sub-lemma` — TYPED renaming and substitution preserve
--     typing (the `⊢ˢ`/`Ren⊢` judgments + the ext-lemmas), and `⊢[]` — single
--     substitution preserves typing (what β needs).
--   * `gen-lam` / `gen-app` — generation (inversion through `⊢conv`).
--   * **`sr`** — SUBJECT REDUCTION: `Γ ⊢ t ∷ A → t ⟶ u → Γ ⊢ u ∷ A`. The β case
--     converts the argument to the λ's domain and the result type (via
--     `Π-inj`), sidestepping context conversion entirely.
--
-- With this, dHoTT-24's scoped ceiling is fully lifted: the kernel enjoys
-- subject reduction. `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_; _<ˢ?_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Base using ( Ctx; DescF; MethTy; _∋_∷_; _▹_; fsucS; here; iinst; iinst-two; methS; nrs; pairS; single; single2; there; wk-single; wk2M; ⌊_⌋; ◇ )
module DirectedHoTT.Metatheory.TySub (𝒮 : Defs) (n : ℕ) where
open import DirectedHoTT.Prelude
  using ( _≡_; refl; sym; trans; subst; cong; cong₂; Σ; _,_; _×_ ; ⊥ )
open import Agda.Builtin.Nat using ( zero; suc; _+_ ) renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( Thin; keep; thinR; RTy; base; U; Π; Σ'; El; Hom; RTm; var; lam; app; pair; fst; snd; absurd; ordtr; ⌜base⌝; ⌜Π⌝; ⌜Σ⌝; ⌜Hom⌝; hrefl; tr; ap; Id; ⌜Id⌝; idrefl; jsub; Id-cong₃; ⌜Id⌝-cong₃; jsub-cong₃; Unit; Nat; unit; nzero; nsuc; natrec; ⌜Nat⌝; ⌜Unit⌝; Ren; extR; renTm; renTy; Sub; extS; subTm; subTy; idₛ; _∘ᵣ_; _ₛ∘ᵣ_; _ᵣ∘ₛ_; _∘ₛ_; subTy-renTy; renTy-subTy; subTy-subTy; renTy-renTy; subTy-cong; renTy-cong; subTy-id; subTm-renTm; subTm-id; subTm-cong; renTm-renTm; renTm-subTm; ⌜Hom⌝-cong₃; Hom-cong₃; ordtr-cong₅; Desc; con; dι; dρ; IMu; ielim; ⌜IMu⌝; εwkTy; εwk-ren; εwk-sub; εwkTm; εwkTm-ren; εwkTm-sub; subTm-subTm; DIh; Fin; ⌜Fin⌝; dσ; dpay; dih; fzero; fsuc; fcase; fcase0; psplit; cong₃; cong₄; renTm-cong; ref )
open import DirectedHoTT.Spec.Variance
  using ( 𝔹; true; false; _∨_; occTm; ∨-false; ∨-false₁; ∨-false₂; occ-ren-eq
        ; occ-sub; eqv; Avoids; occ-ren-tm; avoids-wk; PosC; posc-var
        ; posc-Hom; posc-ren; posc-sub; pw?; stkC?; pwDom; pwBody; pwShift
        ; pw?-sub; stkC?-sub; pwBody-sub; pwBody-ren; pw?-ren; pwDom-sub; pwBody-occ; ren-as-sub
        ; avoids-pwShift; subTm-occ; stkC?-ren; wk-ren-tm; wk-sub-tm; flat?
        ; flat→stk; flat?-ren; flat?-sub; NoNatC; nnc-base; nnc-Unit; nnc-Π
        ; nnc-Σ; nnc-Hom; nnc-Id; nonatc-ren; nonatc-sub; nonatc-pwBody; stkA?
        ; stkA?-ren; stkA?-sub; stkC?→stkA?; NoNatHd; nnh-base; nnh-Unit
        ; nnh-Σ; nnh-Id; nnh-Π; nnh-Hom; nnh-IMu; nonatc→hd; stkC?→hd
        ; occ-εwkTm )
open import DirectedHoTT.Spec.Typing 𝒮 n
  using ( _⟶ᵀ_; El-⌜base⌝; El-⌜Π⌝; El-⌜Σ⌝; El-⌜Hom⌝; ξ-El; ξ-Πˡ; ξ-Πʳ; ξ-Σˡ
        ; ξ-Σʳ; Hom-U; Hom-Π; ξ-Homᵀ; ξ-Homˡ; ξ-Homʳ; _⟶_; β; βfst; βsnd
        ; ξ-lam; ξ-appˡ; ξ-appʳ; ξ-pairˡ; ξ-pairʳ; ξ-absurdᶜ; ξ-absurdᵉ
        ; ordtr-z; ordtr-szz; ordtr-ssz; ordtr-szs; ordtr-sss; ξ-ordtrᵃ
        ; ξ-ordtrᵗ; ξ-ordtrᵘ; ξ-ordtrᵖ; ξ-ordtrq; ξ-fst; ξ-snd; ξ-⌜Π⌝ˡ; ξ-⌜Π⌝ʳ
        ; ξ-⌜Σ⌝ˡ; ξ-⌜Σ⌝ʳ; tr-J-base; tr-J-Σ; tr-J-Id; tr-J-Unit; tr-J-IMu
        ; tr-taut; hrefl-pw; hrefl-Nat-z; hrefl-Nat-s; tr-J-Hom; tr-pw
        ; El-⌜Nat⌝; El-⌜Unit⌝; El-⌜IMu⌝; ξ-⌜Hom⌝ᶜ; ξ-⌜Hom⌝ˡ; ξ-⌜Hom⌝ʳ
        ; ξ-hreflᶜ; ξ-hreflᵃ; ξ-trᵈ; ξ-trᵖ; ξ-trᵉ; ap-J; ξ-apᶜ; ξ-apᵇ; ξ-apᵖ
        ; jsub-refl; ξ-⌜Id⌝ᶜ; ξ-⌜Id⌝ˡ; ξ-⌜Id⌝ʳ; ξ-idreflᶜ; ξ-idreflᵃ; ξ-jsubᵈ
        ; ξ-jsubᵖ; ξ-jsubᵉ; El-⌜Id⌝; ξ-Idᵀ; ξ-Idˡ; ξ-Idʳ; natrec-zero
        ; natrec-suc; ξ-nsuc; ξ-natrecᶻ; ξ-natrecˢ; ξ-natrecⁿ; Hom-Nat-z
        ; Hom-Nat-sz; Hom-Nat-ss; _⟶*_; done; step; _≅ᵀ_; credᵀ; crflᵀ; csymᵀ
        ; ctrnᵀ; _⊢_∷_; ⊢var; ⊢lam; ⊢app; ⊢pair; ⊢fst; ⊢snd; ⊢absurd; ⊢ordtr
        ; ⊢trU; ⊢⌜base⌝; ⊢⌜Π⌝; ⊢⌜Σ⌝; ⊢⌜Hom⌝; ⊢hrefl; ⊢tr; ⊢ap; ⊢conv; ⊢⌜Id⌝
        ; ⊢idrefl; ⊢jsub; ⊢unit; ⊢nzero; ⊢nsuc; ⊢natrec; ⊢⌜Nat⌝; ⊢⌜Unit⌝
        ; _⊢ty_; ty-base; ty-U; ty-Π; ty-Σ; ty-El; ty-Hom; ty-Id; ty-Unit
        ; ty-Nat; ⊢ctx_; c-◇; c-▹; ξ-con; ξ-ielimⁱ; ξ-ielimᵗ; ⊢con; ty-IMu
        ; ⊢ielim; ⊢⌜IMu⌝; _≅_; csym; ctrn; cred; crfl; El-⌜Fin⌝; DIh-ι; DIh-σ
        ; DIh-ρ; ξ-IMuᴵ; ξ-IMuᴰ; ξ-IMuⁱ; ξ-Desc; ξ-Fin; ξ-⌜Fin⌝; ξ-DIhᴰ
        ; ξ-DIhᴹ; ξ-DIhᶜ; ξ-DIhᵖ; ι; dpay-ι; dpay-σ; dpay-ρ; dih-ι; dih-σ
        ; dih-ρ; fcase-z; fcase-s; psplit-β; tr-J-Fin; motCtx; ty-Desc; ty-DIh
        ; ty-Fin; ⊢⌜Fin⌝; ⊢dι; ⊢dσ; ⊢dρ; ⊢dpay; ⊢dih; ⊢fzero; ⊢fsuc; ⊢fcase
        ; ⊢fcase0; ⊢psplit; ξ-⌜IMu⌝ᴵ; ξ-⌜IMu⌝ᴰ; ξ-⌜IMu⌝ⁱ; ξ-ielimᴰ; ξ-ielimᵉ
        ; ξ-dσˢ; ξ-dσᶠ; ξ-dρʲ; ξ-dρᶜ; ξ-dpayᴵ; ξ-dpayᴰ; ξ-dpayᶜ; ξ-dihᴰ
        ; ξ-dihᵉ; ξ-dihᶜ; ξ-dihᵖ; ξ-fsuc; ξ-fcaseᵗ; ξ-fcaseᵃ; ξ-fcaseᵇ
        ; ξ-fcase0; ξ-psplitᵇ; ξ-psplitᵍ; δref; ⊢ref
        ; ty-Descᵛ; ty-Elᵛ; ty-Finᵛ; ty-IMuᵛ; ty-Natᵛ; ty-Uᵛ; ty-Unitᵛ; ty-baseᵛ; ty-Πᵛ; ty-Σᵛ; ⊢absurdᵛ; ⊢conᵛ; ⊢convᵛ; ⊢dpayᵛ; ⊢dιᵛ; ⊢dρᵛ; ⊢fstᵛ; ⊢fsucᵛ; ⊢fzeroᵛ; ⊢hreflᵛ; ⊢idreflᵛ; ⊢lamᵛ; ⊢nsucᵛ; ⊢nzeroᵛ; ⊢refᵛ; ⊢unitᵛ; ⊢varᵛ; ⊢⌜Fin⌝ᵛ; ⊢⌜IMu⌝ᵛ; ⊢⌜Nat⌝ᵛ; ⊢⌜Unit⌝ᵛ; ⊢⌜base⌝ᵛ; ⊢⌜Π⌝ᵛ; ⊢⌜Σ⌝ᵛ
        ; ty-DIhᵛ; ty-Homᵛ; ty-Idᵛ; ⊢appᵛ; ⊢dihᵛ; ⊢dσᵛ; ⊢fcaseᵛ; ⊢fcase0ᵛ; ⊢ielimᵛ; ⊢jsubᵛ; ⊢natrecᵛ; ⊢ordtrᵛ; ⊢pairᵛ; ⊢psplitᵛ; ⊢sndᵛ; ⊢trUᵛ; ⊢⌜Hom⌝ᵛ; ⊢⌜Id⌝ᵛ
        ; ⊢trᵛ
        ; ⊢apᵛ; Prim; pref; module Jdg; _≅ᴷ_ )
open import DirectedHoTT.Spec.Bind using ( Tm; _⋯_; module Trav )
open import DirectedHoTT.Spec.Syntax using ( KBSig; Srt; Defs )
private module TB = Trav KBSig
open import DirectedHoTT.Spec.Rules using ( KSide; no-Nat; flat; stkA; stkC; sideS; sideK; ⟦_⟧ˢ; KRel; pwBodyOf; relS; relK₁; relK₂; ⟦_⟧ʳ; kcls; RIx; rules )
import DirectedHoTT.Metatheory.RulePres as RulePres
import DirectedHoTT.Metatheory.SubjectReductionBase 𝒮 as ᴵSubjectReductionBase
open ᴵSubjectReductionBase using ( ≅ᵀ-sub; ⟶-sub )
open import DirectedHoTT.Metatheory.RedCong 𝒮
  using ( ⟶-ren; ⟶*-ren; ⟶*-appʳ; ren-comm; subTm-monoˢ; extS-mono
        ; single-mono; stkC?-red; stkA?-red; _⟶ᵀ*_; doneᵀ; stepᵀ; ⟶ᵀ*-trans
        ; ⟶ᵀ*-El; ⟶ᵀ*-Πˡ; ⟶ᵀ*-Πʳ; ⟶ᵀ*-Σˡ; ⟶ᵀ*-Σʳ; ⟶ᵀ*-Homᵀ; ⟶ᵀ*-Homˡ; ⟶ᵀ*-Homʳ
        ; red→≅ᵀ; ⟶ᵀ*-Idᵀ; ⟶ᵀ*-Idˡ; ⟶ᵀ*-Idʳ; ⟶ᵀ*-IMu; ⟶ᵀ*-IMuᴵ; ⟶ᵀ*-IMuᴰ
        ; ⟶ᵀ*-Desc; ⟶ᵀ*-Fin; ⟶*-⌜Fin⌝; ⟶ᵀ*-DIhᴰ; ⟶ᵀ*-DIhᴹ; ⟶ᵀ*-DIhᶜ; ⟶ᵀ*-DIhᵖ; ⟶*-trans; ⟶*-dpayᴰ
        ; ⟶*-dpayᶜ; ⟶*-appˡ )
open ᴵSubjectReductionBase using ( sub-comm; ⟶ᵀ-sub; subTy-comm; sub-comm-ty-ext; iinst-sub; wk-sub ; wk2-subTy )
open import DirectedHoTT.Metatheory.TySub.Red 𝒮 public


⊢-cast : {Γ : Ctx} {t : RTm ⌊ Γ ⌋} {A A' : RTy ⌊ Γ ⌋} →
         A ≡ A' → Γ ⊢ t ∷ A → Γ ⊢ t ∷ A'
⊢-cast refl d = d

------------------------------------------------------------------------
-- Typed renaming preserves typing.
------------------------------------------------------------------------

Ren⊢ : (Γ Δ : Ctx) → Ren ⌊ Γ ⌋ ⌊ Δ ⌋ → Set
Ren⊢ Γ Δ ρ = ∀ {x A} → Γ ∋ x ∷ A → Δ ∋ ρ x ∷ renTy ρ A

Ren⊢-ext : {Γ Δ : Ctx} {ρ : Ren ⌊ Γ ⌋ ⌊ Δ ⌋} {C : RTy ⌊ Γ ⌋} →
           Ren⊢ Γ Δ ρ → Ren⊢ (Γ ▹ C) (Δ ▹ renTy ρ C) (extR ρ)
Ren⊢-ext {ρ = ρ} {C = C} h here =
  ∋-cast (sym (ren-wk-comm ρ C)) here
Ren⊢-ext {ρ = ρ} h (there {A = A₀} v) =
  ∋-cast (sym (ren-wk-comm ρ A₀)) (there (h v))

-- ★ S10 C: typed renaming and substitution are INSTANCES of the one
--   preservation lemma (`Metatheory/RulePres`): four cases for every rule.
--   What the kernel owes per traversal: its side conditions and conversion
--   are stable, and `⊢ref`'s type is closed.

private
  KTm : Srt → Cx → Set
  KTm s Γ = Tm KBSig s Γ

  subst₂ : ∀ {A B : Set} (R : A → B → Set) {a a′ : A} {b b′ : B} → a ≡ a′ → b ≡ b′ → R a b → R a′ b′
  subst₂ R refl refl r = r

  ≅-ren : ∀ {Γ₀ Δ₀} (ρ : Ren Γ₀ Δ₀) {t u : RTm Γ₀} → t ≅ u → renTm ρ t ≅ renTm ρ u
  ≅-ren ρ (cred r)   = cred (⟶-ren ρ r)
  ≅-ren ρ crfl       = crfl
  ≅-ren ρ (csym c)   = csym (≅-ren ρ c)
  ≅-ren ρ (ctrn c d) = ctrn (≅-ren ρ c) (≅-ren ρ d)

  ≅-sub : ∀ {Γ₀ Δ₀} (σ : Sub Γ₀ Δ₀) {t u : RTm Γ₀} → t ≅ u → subTm σ t ≅ subTm σ u
  ≅-sub σ (cred r)   = cred (⟶-sub σ r)
  ≅-sub σ crfl       = crfl
  ≅-sub σ (csym c)   = csym (≅-sub σ c)
  ≅-sub σ (ctrn c d) = ctrn (≅-sub σ c) (≅-sub σ d)

  -- the newest variable stays free of a code under an extended traversal
  vzfree-ren : ∀ {Γ₀ Δ₀} (ρ : Ren Γ₀ Δ₀) (t : RTm (Γ₀ ∙)) → occTm vz t ≡ false → occTm vz (renTm (extR ρ) t) ≡ false
  vzfree-ren ρ t e = trans (cong (occTm vz) (ren-as-sub (extR ρ) t)) (occ-sub h t e)
    where
    h : ∀ y → eqv vz y ≡ false → occTm vz (var (extR ρ y)) ≡ false
    h vz     ()
    h (vs y) _ = refl

  vzfree-sub : ∀ {Γ₀ Δ₀} (σ : Sub Γ₀ Δ₀) (t : RTm (Γ₀ ∙)) → occTm vz t ≡ false → occTm vz (subTm (extS σ) t) ≡ false
  vzfree-sub σ t e = occ-sub h t e
    where
    h : ∀ y → eqv vz y ≡ false → occTm vz (extS σ y) ≡ false
    h vz     ()
    h (vs y) _ = occ-ren-tm avoids-wk (σ y)

module RP = RulePres KBSig Srt.ty kcls refl KSide sideS sideK ⟦_⟧ˢ KRel relS relK₁ relK₂ ⟦_⟧ʳ
module RPK = RP.Rules _≅ᴷ_ RIx rules Prim

renT : RPK.TKit TB.renK
renT = record
  { syn = TB.renS ; _⊢ᵛ_∷_ = _∋_∷_ ; toTm⊢ = Jdg.⊢var ; v0⊢ = here ; wkV⊢ = there
  ; side⊢ = side ; rel⊢ = rel ; conv⊢ = conv ; prim⊢ = prim }
  where
  side : (p : KSide) {Γ Δ : Cx} (ρ : Ren Γ Δ) {t : RTm (Γ ⋯ sideK p)}
       → ⟦ p ⟧ˢ t → ⟦ p ⟧ˢ (TB.trav TB.renK (TB.extN TB.renK (sideK p) ρ) t)
  side no-Nat  ρ {t} h = subst NoNatC (TB.ren≡ ρ t) (nonatc-ren ρ h)
  side flat    ρ {t} h = trans (cong flat? (sym (TB.ren≡ ρ t))) (trans (flat?-ren ρ t) h)
  side stkA    ρ {t} h = trans (cong stkA? (sym (TB.ren≡ ρ t))) (trans (stkA?-ren ρ t) h)
  side stkC    ρ {t} h = trans (cong stkC? (sym (TB.ren≡ ρ t))) (trans (stkC?-ren ρ t) h)
  rel : (r : KRel) {Γ Δ : Cx} (ρ : Ren Γ Δ) {t : RTm (Γ ⋯ relK₁ r)} {u : RTm (Γ ⋯ relK₂ r)}
      → ⟦ r ⟧ʳ t u → ⟦ r ⟧ʳ (TB.trav TB.renK (TB.extN TB.renK (relK₁ r) ρ) t) (TB.trav TB.renK (TB.extN TB.renK (relK₂ r) ρ) u)
  rel (pwBodyOf k) ρ {t} {u} (h , refl) =
    trans (cong pw? (sym (TB.ren≡ᵏ k ρ t))) (trans (pw?-ren (TB.extRN k ρ) t) h) ,
    trans (sym (TB.ren≡ᵏ (suc k) ρ (pwBody t)))
          (trans (sym (pwBody-ren (TB.extRN k ρ) t h)) (cong pwBody (TB.ren≡ᵏ k ρ t)))
  conv : ∀ {s} {Γ Δ : Cx} (ρ : Ren Γ Δ) {A B : KTm s Γ} → A ≅ᴷ B → TB.trav TB.renK ρ A ≅ᴷ TB.trav TB.renK ρ B
  conv {Srt.ty} ρ {A} {B} c = subst₂ _≅ᵀ_ (TB.ren≡ ρ A) (TB.ren≡ ρ B) (≅ᵀ-ren ρ c)
  conv {Srt.tm} ρ {A} {B} c = subst₂ _≅_ (TB.ren≡ ρ A) (TB.ren≡ ρ B) (≅-ren ρ c)
  prim : ∀ {G D s t C} (ρ : Ren ⌊ G ⌋ ⌊ D ⌋) → (∀ {x A} → G ∋ x ∷ A → D ∋ ρ x ∷ TB.trav TB.renK ρ A)
       → Prim G s t C → Jdg.J D {s} (TB.trav TB.renK ρ t) (RP.travCl TB.renK (kcls s) ρ C)
  prim ρ E (pref {d = d} p eq) =
    Jdg.⊢prim (pref p (trans (cong (TB.trav TB.renK ρ) eq)
                             (trans (sym (TB.ren≡ ρ (εwkTy (Defs.type 𝒮 d)))) (εwk-ren ρ (Defs.type 𝒮 d)))))

-- Typed renaming (and, the same lemma, renaming of TYPE FORMATION)
ren-lemma : {Γ Δ : Ctx} {ρ : Ren ⌊ Γ ⌋ ⌊ Δ ⌋} {t : RTm ⌊ Γ ⌋} {A : RTy ⌊ Γ ⌋} →
            Γ ⊢ t ∷ A → Ren⊢ Γ Δ ρ → Δ ⊢ renTm ρ t ∷ renTy ρ A
ren-lemma {ρ = ρ} {t = t} {A = A} d h =
  RPK.castJ (sym (TB.ren≡ ρ t)) (sym (TB.ren≡ ρ A))
    (RPK.Preserve.pres renT (λ {x} {B} v → ∋-cast (TB.ren≡ ρ B) (h v)) d)

ren-ty : {Γ Δ : Ctx} {ρ : Ren ⌊ Γ ⌋ ⌊ Δ ⌋} {A : RTy ⌊ Γ ⌋} →
         Γ ⊢ty A → Ren⊢ Γ Δ ρ → Δ ⊢ty renTy ρ A
ren-ty {ρ = ρ} {A = A} d h =
  RPK.castJ (sym (TB.ren≡ ρ A)) refl
    (RPK.Preserve.pres renT (λ {x} {B} v → ∋-cast (TB.ren≡ ρ B) (h v)) d)

⊢wk : {Γ : Ctx} {B : RTy ⌊ Γ ⌋} {t : RTm ⌊ Γ ⌋} {A : RTy ⌊ Γ ⌋} →
      Γ ⊢ t ∷ A → (Γ ▹ B) ⊢ renTm vs t ∷ renTy vs A
⊢wk d = ren-lemma d there

------------------------------------------------------------------------
-- Typed substitution preserves typing, and single substitution.
------------------------------------------------------------------------

Sub⊢ : (Γ Δ : Ctx) → Sub ⌊ Γ ⌋ ⌊ Δ ⌋ → Set
Sub⊢ Γ Δ σ = ∀ {x A} → Γ ∋ x ∷ A → Δ ⊢ subTm σ (var x) ∷ subTy σ A

Sub⊢-ext : {Γ Δ : Ctx} {σ : Sub ⌊ Γ ⌋ ⌊ Δ ⌋} {C : RTy ⌊ Γ ⌋} →
           Sub⊢ Γ Δ σ → Sub⊢ (Γ ▹ C) (Δ ▹ subTy σ C) (extS σ)
Sub⊢-ext {σ = σ} {C = C} h here =
  ⊢-cast (sym (exts-wk-ty σ C)) (⊢var here)
Sub⊢-ext {σ = σ} h (there {A = A₀} v) =
  ⊢-cast (sym (exts-wk-ty σ A₀)) (⊢wk (h v))

-- the same, landing at a CONVERTIBLE extension type.
Sub⊢-ext-conv : {Γ Δ : Ctx} {σ : Sub ⌊ Γ ⌋ ⌊ Δ ⌋} {C : RTy ⌊ Γ ⌋} {B : RTy ⌊ Δ ⌋} →
                Sub⊢ Γ Δ σ → subTy σ C ≅ᵀ B → Sub⊢ (Γ ▹ C) (Δ ▹ B) (extS σ)
Sub⊢-ext-conv {σ = σ} {C = C} h c here =
  ⊢-cast (sym (exts-wk-ty σ C)) (⊢conv (⊢var here) (≅ᵀ-ren vs (csymᵀ c)))
Sub⊢-ext-conv {σ = σ} h c (there {A = A₀} v) =
  ⊢-cast (sym (exts-wk-ty σ A₀)) (⊢wk (h v))

subT : RPK.TKit TB.subK
subT = record
  { syn = TB.subS ; _⊢ᵛ_∷_ = λ D v A → D ⊢ v ∷ A ; toTm⊢ = λ d → d
  ; v0⊢ = ⊢var here ; wkV⊢ = ⊢wk
  ; side⊢ = side ; rel⊢ = rel ; conv⊢ = conv ; prim⊢ = prim }
  where
  side : (p : KSide) {Γ Δ : Cx} (σ : Sub Γ Δ) {t : RTm (Γ ⋯ sideK p)}
       → ⟦ p ⟧ˢ t → ⟦ p ⟧ˢ (TB.trav TB.subK (TB.extN TB.subK (sideK p) σ) t)
  side no-Nat  σ {t} h = nonatc-sub σ h
  side flat    σ {t} h = flat?-sub σ t h
  side stkA    σ {t} h = stkA?-sub _ t h
  side stkC    σ {t} h = stkC?-sub _ t h
  rel : (r : KRel) {Γ Δ : Cx} (σ : Sub Γ Δ) {t : RTm (Γ ⋯ relK₁ r)} {u : RTm (Γ ⋯ relK₂ r)}
      → ⟦ r ⟧ʳ t u → ⟦ r ⟧ʳ (TB.trav TB.subK (TB.extN TB.subK (relK₁ r) σ) t) (TB.trav TB.subK (TB.extN TB.subK (relK₂ r) σ) u)
  rel (pwBodyOf k) σ {t} {u} (h , refl) = pw?-sub _ t h , sym (pwBody-sub _ t h)
  conv : ∀ {s} {Γ Δ : Cx} (σ : Sub Γ Δ) {A B : KTm s Γ} → A ≅ᴷ B → TB.trav TB.subK σ A ≅ᴷ TB.trav TB.subK σ B
  conv {Srt.ty} σ c = ≅ᵀ-sub σ c
  conv {Srt.tm} σ c = ≅-sub σ c
  prim : ∀ {G D s t C} (σ : Sub ⌊ G ⌋ ⌊ D ⌋) → (∀ {x A} → G ∋ x ∷ A → D ⊢ σ x ∷ TB.trav TB.subK σ A)
       → Prim G s t C → Jdg.J D {s} (TB.trav TB.subK σ t) (RP.travCl TB.subK (kcls s) σ C)
  prim σ E (pref {d = d} p eq) =
    Jdg.⊢prim (pref p (trans (cong (subTy σ) eq) (εwk-sub σ (Defs.type 𝒮 d))))

sub-lemma : {Γ Δ : Ctx} {σ : Sub ⌊ Γ ⌋ ⌊ Δ ⌋} {t : RTm ⌊ Γ ⌋} {A : RTy ⌊ Γ ⌋} →
            Γ ⊢ t ∷ A → Sub⊢ Γ Δ σ → Δ ⊢ subTm σ t ∷ subTy σ A
sub-lemma d h = RPK.Preserve.pres subT h d

sub-ty : {Γ Δ : Ctx} {σ : Sub ⌊ Γ ⌋ ⌊ Δ ⌋} {A : RTy ⌊ Γ ⌋} →
         Γ ⊢ty A → Sub⊢ Γ Δ σ → Δ ⊢ty subTy σ A
sub-ty d h = RPK.Preserve.pres subT h d


-- the single substitution AS a typed substitution — `⊢[]` is its
-- instantiation, and `sr`'s `natrec-suc` case needs it standalone (to
-- substitute the recursor's OUTER binder, under the IH binder).
⊢single : {Γ : Ctx} {A : RTy ⌊ Γ ⌋} {a : RTm ⌊ Γ ⌋} →
          Γ ⊢ a ∷ A → Sub⊢ (Γ ▹ A) Γ (single a)
⊢single {A = A} {a = a} da here = ⊢-cast (sym (wk-cancel a A)) da
⊢single {a = a} da (there {A = A₀} v) = ⊢-cast (sym (wk-cancel a A₀)) (⊢var v)

⊢[] : {Γ : Ctx} {A : RTy ⌊ Γ ⌋} {t : RTm (⌊ Γ ⌋ ∙)} {B : RTy (⌊ Γ ⌋ ∙)}
      {a : RTm ⌊ Γ ⌋} →
      (Γ ▹ A) ⊢ t ∷ B → Γ ⊢ a ∷ A → Γ ⊢ subTm (single a) t ∷ subTy (single a) B
⊢[] dt da = sub-lemma dt (⊢single da)

-- Context conversion: converting the LAST context entry along `≅ᵀ`. Derived
-- from the substitution lemma (identity substitution, with `⊢conv` at `vz`),
-- sidestepping the induction-on-derivation obstruction.
conv-ctx : {Γ : Ctx} {A A' : RTy ⌊ Γ ⌋} → A ≅ᵀ A' →
           {t : RTm (⌊ Γ ⌋ ∙)} {B : RTy (⌊ Γ ⌋ ∙)} →
           (Γ ▹ A) ⊢ t ∷ B → (Γ ▹ A') ⊢ t ∷ B
conv-ctx {Γ} {A} {A'} c {t} {B} d =
  ⊢-cast (subTy-id B)
    (subst (λ z → (Γ ▹ A') ⊢ z ∷ subTy idₛ B) (subTm-id t) (sub-lemma d idₛ⊢))
  where
  idₛ⊢ : Sub⊢ (Γ ▹ A) (Γ ▹ A') idₛ
  idₛ⊢ here =
    ⊢-cast (sym (subTy-id (renTy vs A))) (⊢conv (⊢var here) (csymᵀ (≅ᵀ-ren vs c)))
  idₛ⊢ (there {A = A₀} v) =
    ⊢-cast (sym (subTy-id (renTy vs A₀))) (⊢var (there v))

-- the same, for a TYPE under the converted entry (a motive whose
--   context mentions a description that stepped).
conv-ctxᵀ : {Γ : Ctx} {A A' : RTy ⌊ Γ ⌋} → A ≅ᵀ A' →
            {B : RTy (⌊ Γ ⌋ ∙)} → (Γ ▹ A) ⊢ty B → (Γ ▹ A') ⊢ty B
conv-ctxᵀ {Γ} {A} {A'} c {B} d =
  subst (λ z → (Γ ▹ A') ⊢ty z) (subTy-id B) (sub-ty d idₛ⊢)
  where
  idₛ⊢ : Sub⊢ (Γ ▹ A) (Γ ▹ A') idₛ
  idₛ⊢ here =
    ⊢-cast (sym (subTy-id (renTy vs A))) (⊢conv (⊢var here) (csymᵀ (≅ᵀ-ren vs c)))
  idₛ⊢ (there {A = A₀} v) =
    ⊢-cast (sym (subTy-id (renTy vs A₀))) (⊢var (there v))

------------------------------------------------------------------------
-- ★ LEVITATION: instantiating the TWO-SLOT motive at a well-typed index
--   and scrutinee yields a well-formed type.  Two `⊢single`s; the
--   scrutinee's slot mentions the weakened index code and description,
--   which the outer `single` cancels.
------------------------------------------------------------------------

iinst-wf : {Γ : Ctx} {I D : RTm ⌊ Γ ⌋} (M : RTy ((⌊ Γ ⌋ ∙) ∙)) (j t : RTm ⌊ Γ ⌋) →
           Γ ⊢ j ∷ El I → Γ ⊢ t ∷ IMu I D j → motCtx Γ I D ⊢ty M →
           Γ ⊢ty iinst j t M
iinst-wf {Γ} {I} {D} M j t dj dt dM =
  subst (Γ ⊢ty_) (sym (iinst-two j t M))
    (sub-ty (sub-ty dM (Sub⊢-ext (⊢single dj)))
            (⊢single (⊢-cast (cong₂ (λ a b → IMu a b j) (sym (wk-cancel-tm j I)) (sym (wk-cancel-tm j D))) dt)))

