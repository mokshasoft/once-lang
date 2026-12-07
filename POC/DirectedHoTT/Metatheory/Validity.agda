-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — ★ SUBJECT REDUCTION FOR TYPES, and VALIDITY.
--                      (PLAN-BIDI, route C to S4 — step 1)
--
-- ★ WHY.  Route C normalises TYPES because they are well-formed, and the
--   bidirectional checker needs the same facts: `infer` must return a
--   well-formed type (slice 1 re-checked every inferred domain because
--   this lemma did not exist), and completeness needs inversion.
--
-- ⚠⚠ VALIDITY IS "UP TO CONVERSION", AND THAT IS NOT A WEAKENING OF CHOICE.
--   `⊢conv : Γ ⊢ t ∷ A → A ≅ᵀ B → Γ ⊢ t ∷ B` has NO `Γ ⊢ty B` premise (the
--   logical relation is closed under conversion, so the kernel never needed
--   one — `Fundamental`, the `⊢conv` case).  Conversion runs BOTH ways, so a
--   term of type `base` also has type `El (fst (pair ⌜base⌝ junk))` for an
--   ill-typed `junk`: the plain statement "every derived type is
--   well-formed" is FALSE here.  What IS true, and all any consumer needs:
--       validity : ⊢ctx Γ → Γ ⊢ t ∷ A → A is CONVERTIBLE to a well-formed type
--   Adding the premise to `⊢conv` (the Abel–Öhman–Vezzosi presentation)
--   would buy the strong form at the cost of every `⊢conv` in Lib and the
--   Knot — a separate kernel decision, not taken here.
--
-- ★ `srᵀ` needs nothing new: term SR (`sr`) at `El`/`Hom`/`Id`/`IMu`
--   leaves, the code inversions (`gen-⌜Π⌝` …) at decode steps, and
--   weakening at `Hom-U`/`Hom-Π`.  Type formation has no conversion rule,
--   so inverting `⊢ty` is plain pattern matching.
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_; _<ˢ?_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
import DirectedHoTT.Spec.Typing as Ty
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Metatheory.Validity (𝒮 : Defs) (n : ℕ) (ok : Ty.EntriesOK 𝒮 n) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst; Σ; _,_; _×_ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
  using ( Defs; El; Fin; Nat; RTm; RTy; _<ˢ?_; _<ˢ_; `El; `Fin; app; extR; fst; idₛ; nsuc; pair; renTm; renTy; subTm; subTy; subTy-cong; subTy-id; subTy-renTy; var; Π; Σ'; εwkTy; ⌜base⌝ )
open import DirectedHoTT.Spec.Typing 𝒮 n
open import DirectedHoTT.Metatheory.SubjectReduction 𝒮 n ok
  using ( sr; gen-⌜Π⌝; gen-⌜Σ⌝; gen-⌜Hom⌝; gen-⌜Id⌝; gen-⌜IMu⌝; gen-⌜Fin⌝; gen-nsuc
        ; ren-ty; sub-ty; sub-lemma; ⊢wk; ⊢single; ⊢[]; ⊢-cast; Sub⊢
        ; wk-cancel; wk-cancel-tm; ⟶ᵀ*-sub'; iinst-wf; conv-ctxᵀ; dσ-step
        ; dρ-step; DescF-step )
open import DirectedHoTT.Metatheory.SubjectReductionBase 𝒮
  using ( ≅ᵀ-sub )
open import DirectedHoTT.Metatheory.RedCong 𝒮
  using ( _⟶ᵀ*_; doneᵀ; stepᵀ; red→≅ᵀ; ⟶-ren; ⟶ᵀ*-Fin; ⟶*-nsuc; ≅ᵀ-Πʳ; ≅ᵀ-Σˡ )
open import DirectedHoTT.Metatheory.Injectivity 𝒮
  using ( church-rosserᵀ; Π-reduct; Σ-reduct; ΠRed; ΣRed; mkΠRed; mkΣRed; Fin-reduct )
open import DirectedHoTT.Metatheory.TySub 𝒮 n

private
  variable
    Γ : Ctx

------------------------------------------------------------------------
-- 0. Small pieces.
------------------------------------------------------------------------

-- (`conv-ctxᵀ`, the `⊢ty` twin of `conv-ctx`, lives in `TySub`.)

-- applying a weakened term to the fresh variable undoes the weakening in
-- the codomain: `B[vz/vz]` after `extR vs`.
wk-app-vz : {Γ : Cx} (B : RTy (Γ ∙)) → subTy (single (var vz)) (renTy (extR vs) B) ≡ B
wk-app-vz B = trans (subTy-renTy B) (trans (subTy-cong h B) (subTy-id B))
  where
  h : ∀ x → single (var vz) (extR vs x) ≡ idₛ x
  h vz     = refl
  h (vs x) = refl

------------------------------------------------------------------------
-- 1. ★ SUBJECT REDUCTION FOR TYPES.
------------------------------------------------------------------------

srᵀ : {A B : RTy ⌊ Γ ⌋} → Γ ⊢ty A → A ⟶ᵀ B → Γ ⊢ty B
-- decode steps: invert the code
srᵀ (ty-Elᵛ dc) El-⌜base⌝ = ty-base
srᵀ (ty-Elᵛ dc) (El-⌜Π⌝ c d) with gen-⌜Π⌝ dc
... | dc' , (dd' , _) = ty-Π (ty-El dc') (ty-El dd')
srᵀ (ty-Elᵛ dc) (El-⌜Σ⌝ c d) with gen-⌜Σ⌝ dc
... | dc' , (dd' , _) = ty-Σ (ty-El dc') (ty-El dd')
srᵀ (ty-Elᵛ dc) (El-⌜Hom⌝ c a b) with gen-⌜Hom⌝ dc
... | dc' , (da , (db , _)) = ty-Hom (ty-El dc') da db
srᵀ (ty-Elᵛ dc) (El-⌜Id⌝ c a b) with gen-⌜Id⌝ dc
... | dc' , (da , (db , _)) = ty-Id (ty-El dc') da db
srᵀ (ty-Elᵛ dc) El-⌜Nat⌝  = ty-Nat
srᵀ (ty-Elᵛ dc) El-⌜Unit⌝ = ty-Unit
srᵀ (ty-Elᵛ dc) El-⌜IMu⌝ with gen-⌜IMu⌝ dc
... | dI , (dD , (di , _)) = ty-IMu dI dD di
srᵀ (ty-Elᵛ dc) El-⌜Fin⌝ = ty-Fin (Σ.fst (gen-⌜Fin⌝ dc))
srᵀ (ty-Elᵛ dc) (ξ-El r) = ty-El (sr dc r)
-- congruences
srᵀ (ty-Πᵛ dA dB) (ξ-Πˡ r) = ty-Π (srᵀ dA r) (conv-ctxᵀ (credᵀ r) dB)
srᵀ (ty-Πᵛ dA dB) (ξ-Πʳ r) = ty-Π dA (srᵀ dB r)
srᵀ (ty-Σᵛ dA dB) (ξ-Σˡ r) = ty-Σ (srᵀ dA r) (conv-ctxᵀ (credᵀ r) dB)
srᵀ (ty-Σᵛ dA dB) (ξ-Σʳ r) = ty-Σ dA (srᵀ dB r)
-- the computing order at `Nat`
srᵀ (ty-Homᵛ dA dt du) (Hom-Nat-z n)  = ty-Unit
srᵀ (ty-Homᵛ dA dt du) (Hom-Nat-sz m) = ty-base
srᵀ (ty-Homᵛ dA dt du) (Hom-Nat-ss m n) with gen-nsuc dt | gen-nsuc du
... | dm , _ | dn , _ = ty-Hom ty-Nat dm dn
-- directed univalence at `U`
srᵀ (ty-Homᵛ dA dt du) (Hom-U c d) = ty-Π (ty-El dt) (ty-El (⊢wk du))
-- ★ the pointwise family at `Π` — the one rule that CREATES terms
srᵀ (ty-Homᵛ (ty-Πᵛ dA dB) df dg) (Hom-Π A B f g) =
  ty-Π dA (ty-Hom dB (appvz df) (appvz dg))
  where
  appvz : {h : RTm ⌊ _ ⌋} → _ ⊢ h ∷ Π A B → (_ ▹ A) ⊢ app (renTm vs h) (var vz) ∷ B
  appvz dh = ⊢-cast (wk-app-vz B) (⊢app (⊢wk dh) (⊢var here))
srᵀ (ty-Homᵛ dA dt du) (ξ-Homᵀ r) =
  ty-Hom (srᵀ dA r) (⊢conv dt (credᵀ r)) (⊢conv du (credᵀ r))
srᵀ (ty-Homᵛ dA dt du) (ξ-Homˡ r) = ty-Hom dA (sr dt r) du
srᵀ (ty-Homᵛ dA dt du) (ξ-Homʳ r) = ty-Hom dA dt (sr du r)
srᵀ (ty-Idᵛ dA dt du) (ξ-Idᵀ r) =
  ty-Id (srᵀ dA r) (⊢conv dt (credᵀ r)) (⊢conv du (credᵀ r))
srᵀ (ty-Idᵛ dA dt du) (ξ-Idˡ r) = ty-Id dA (sr dt r) du
srᵀ (ty-Idᵛ dA dt du) (ξ-Idʳ r) = ty-Id dA dt (sr du r)
-- ★★ the levitated families: the hypotheses' type computes on the
--   telescope (the payload steps are `sr`'s), the slots step under
--   conversion.
srᵀ (ty-DIhᵛ dI dD dM dC dp) (DIh-ι D M p) = ty-Unit
srᵀ (ty-DIhᵛ dI dD dM dC dp) (DIh-σ D M S f p) with dσ-step dC dp
... | dC' , dsnd = ty-DIh dI dD dM dC' dsnd
srᵀ (ty-DIhᵛ dI dD dM dC dp) (DIh-ρ D M j C p) with dρ-step dC dp
... | dj , (dC' , (dfst , dsnd)) =
      ty-Σ (iinst-wf M j (fst p) dj dfst dM) (ren-ty (ty-DIh dI dD dM dC' dsnd) there)
srᵀ (ty-IMuᵛ dI dD di) (ξ-IMuᴵ r) =
  ty-IMu (sr dI r) (⊢conv dD (DescF-step r)) (⊢conv di (credᵀ (ξ-El r)))
srᵀ (ty-IMuᵛ dI dD di) (ξ-IMuᴰ r) = ty-IMu dI (sr dD r) di
srᵀ (ty-IMuᵛ dI dD di) (ξ-IMuⁱ r) = ty-IMu dI dD (sr di r)
srᵀ (ty-Descᵛ dI) (ξ-Desc r) = ty-Desc (sr dI r)
srᵀ (ty-Finᵛ dn) (ξ-Fin r) = ty-Fin (sr dn r)
srᵀ (ty-DIhᵛ dI dD dM dC dp) (ξ-DIhᴰ r) =
  ty-DIh dI (sr dD r) (conv-ctxᵀ (credᵀ (ξ-IMuᴰ (⟶-ren vs r))) dM) dC
         (⊢conv dp (credᵀ (ξ-El (ξ-dpayᴰ r))))
srᵀ (ty-DIhᵛ dI dD dM dC dp) (ξ-DIhᴹ r) = ty-DIh dI dD (srᵀ dM r) dC dp
srᵀ (ty-DIhᵛ dI dD dM dC dp) (ξ-DIhᶜ r) =
  ty-DIh dI dD dM (sr dC r) (⊢conv dp (credᵀ (ξ-El (ξ-dpayᶜ r))))
srᵀ (ty-DIhᵛ dI dD dM dC dp) (ξ-DIhᵖ r) = ty-DIh dI dD dM dC (sr dp r)

srᵀ* : {A B : RTy ⌊ Γ ⌋} → Γ ⊢ty A → A ⟶ᵀ* B → Γ ⊢ty B
srᵀ* d doneᵀ       = d
srᵀ* d (stepᵀ r p) = srᵀ* (srᵀ d r) p

------------------------------------------------------------------------
-- 2. ★ VALIDITY, up to conversion.
------------------------------------------------------------------------

-- "`A` is convertible to a well-formed type"
record WfUpTo (Γ : Ctx) (A : RTy ⌊ Γ ⌋) : Set where
  constructor wf
  field
    ty  : RTy ⌊ Γ ⌋
    cnv : A ≅ᵀ ty
    wft : Γ ⊢ty ty

exact : {A : RTy ⌊ Γ ⌋} → Γ ⊢ty A → WfUpTo Γ A
exact d = wf _ crflᵀ d

-- a variable's type is well-formed on the nose, in a well-formed context
lookup-wf : {x : Var ⌊ Γ ⌋} {A : RTy ⌊ Γ ⌋} → ⊢ctx Γ → Γ ∋ x ∷ A → Γ ⊢ty A
lookup-wf (c-▹ wΓ dA) here     = ren-ty dA there
lookup-wf (c-▹ wΓ dB) (there v) = ren-ty (lookup-wf wΓ v) there

-- ★ a type convertible to a well-formed type that is a Π: recover a
--   well-formed Π it REDUCES to, and the conversions of the pieces.
record ΠWf (Γ : Ctx) (A : RTy ⌊ Γ ⌋) (B : RTy (⌊ Γ ⌋ ∙)) : Set where
  constructor πwf
  field
    A'' : RTy ⌊ Γ ⌋
    B'' : RTy (⌊ Γ ⌋ ∙)
    rA  : A ⟶ᵀ* A''
    rB  : B ⟶ᵀ* B''
    dA  : Γ ⊢ty A''
    dB  : (Γ ▹ A'') ⊢ty B''

toΠWf : {A : RTy ⌊ Γ ⌋} {B : RTy (⌊ Γ ⌋ ∙)} → WfUpTo Γ (Π A B) → ΠWf Γ A B
toΠWf (wf T c dT) with church-rosserᵀ c
... | W , (ΠW , TW) with Π-reduct ΠW | srᵀ* dT TW
...   | mkΠRed A'' B'' refl rA rB | ty-Πᵛ dA dB = πwf A'' B'' rA rB dA dB

record ΣWf (Γ : Ctx) (A : RTy ⌊ Γ ⌋) (B : RTy (⌊ Γ ⌋ ∙)) : Set where
  constructor σwf
  field
    A'' : RTy ⌊ Γ ⌋
    B'' : RTy (⌊ Γ ⌋ ∙)
    rA  : A ⟶ᵀ* A''
    rB  : B ⟶ᵀ* B''
    dA  : Γ ⊢ty A''
    dB  : (Γ ▹ A'') ⊢ty B''

toΣWf : {A : RTy ⌊ Γ ⌋} {B : RTy (⌊ Γ ⌋ ∙)} → WfUpTo Γ (Σ' A B) → ΣWf Γ A B
toΣWf (wf T c dT) with church-rosserᵀ c
... | W , (ΣW , TW) with Σ-reduct ΣW | srᵀ* dT TW
...   | mkΣRed A'' B'' refl rA rB | ty-Σᵛ dA dB = σwf A'' B'' rA rB dA dB

-- conversion is a congruence under `Π`/`Σ` in each argument
-- `≅ᵀ-Πʳ`/`≅ᵀ-Σˡ` (conversion congruences): `Metatheory/RedCong`

-- ★ S7b step 2: a well-formed type convertible to `Fin n` reduces to
--   `Fin m` with `n ⟶* m`, and `m` is typed (subject reduction)
toFinWf : {n : RTm ⌊ Γ ⌋} → WfUpTo Γ (Fin n) → Σ (RTm ⌊ Γ ⌋) (λ m → (n ⟶* m) × (Γ ⊢ m ∷ Nat))
toFinWf (wf T c dT) with church-rosserᵀ c
... | W , (FW , TW) with Fin-reduct FW | srᵀ* dT TW
...   | m , (refl , rm) | ty-Finᵛ dm = m , (rm , dm)

validity : {t : RTm ⌊ Γ ⌋} {A : RTy ⌊ Γ ⌋} → ⊢ctx Γ → Γ ⊢ t ∷ A → WfUpTo Γ A
validity wΓ (⊢varᵛ v) = exact (lookup-wf wΓ v)
validity wΓ (⊢lamᵛ dA d) with validity (c-▹ wΓ dA) d
... | wf B' c dB' = wf (Π _ B') (≅ᵀ-Πʳ c) (ty-Π dA dB')
validity wΓ (⊢appᵛ {u = u} d₁ d₂) with toΠWf (validity wΓ d₁)
... | πwf A'' B'' rA rB dA dB =
      wf (subTy (single u) B'') (red→≅ᵀ (⟶ᵀ*-sub' (single u) rB))
         (sub-ty dB (⊢single (⊢conv d₂ (red→≅ᵀ rA))))
validity wΓ (⊢pairᵛ dB da db) with validity wΓ da
... | wf A' c dA' = wf (Σ' A' _) (≅ᵀ-Σˡ c) (ty-Σ dA' (conv-ctxᵀ c dB))
validity wΓ (⊢absurdᵛ dc de) = exact (ty-El dc)
validity wΓ (⊢ordtrᵛ da dt du dp dq) = exact (ty-Hom ty-Nat da du)
validity wΓ (⊢fstᵛ d) with toΣWf (validity wΓ d)
... | σwf A'' B'' rA rB dA dB = wf A'' (red→≅ᵀ rA) dA
validity wΓ (⊢sndᵛ {p = p} d) with toΣWf (validity wΓ d)
... | σwf A'' B'' rA rB dA dB =
      wf (subTy (single (fst p)) B'') (red→≅ᵀ (⟶ᵀ*-sub' (single (fst p)) rB))
         (sub-ty dB (⊢single (⊢conv (⊢fst d) (red→≅ᵀ rA))))
validity wΓ ⊢⌜base⌝ᵛ = exact ty-U
validity wΓ (⊢⌜Π⌝ᵛ dc dd) = exact ty-U
validity wΓ (⊢⌜Σ⌝ᵛ dc dd) = exact ty-U
validity wΓ (⊢⌜Hom⌝ᵛ dc da db) = exact ty-U
validity wΓ (⊢hreflᵛ dc dt) = exact (ty-Hom (ty-El dc) dt dt)
validity wΓ (⊢trUᵛ dt du dp de) = exact (ty-El du)
validity wΓ (⊢trᵛ dc da dvz nn dt du dp de) =
  exact (ty-El (sub-lemma (⊢⌜Hom⌝ (⊢wk dc) (⊢wk da) dvz) (⊢single du)))
validity wΓ (⊢apᵛ {cB = cB} {b = b} {t = t} {u = u} dcA fl dcB db dt du dp) =
  exact (ty-Hom (ty-El dcB) (at dt) (at du))
  where
  at : {s : RTm ⌊ _ ⌋} → _ ⊢ s ∷ El _ → _ ⊢ subTm (single s) b ∷ El cB
  at {s} ds = ⊢-cast (cong El (wk-cancel-tm s cB)) (⊢[] db ds)
validity wΓ (⊢⌜Id⌝ᵛ dc da db) = exact ty-U
validity wΓ ⊢⌜Nat⌝ᵛ = exact ty-U
validity wΓ (⊢⌜IMu⌝ᵛ dI dD di) = exact ty-U
validity wΓ (⊢⌜Fin⌝ᵛ _) = exact ty-U
validity wΓ ⊢⌜Unit⌝ᵛ = exact ty-U
validity wΓ (⊢idreflᵛ dc dt) = exact (ty-Id (ty-El dc) dt dt)
validity wΓ (⊢jsubᵛ dd dt du dp de) = exact (ty-El (⊢[] dd du))
validity wΓ ⊢unitᵛ = exact ty-Unit
validity wΓ ⊢nzeroᵛ = exact ty-Nat
validity wΓ (⊢nsucᵛ dn) = exact ty-Nat
validity wΓ (⊢natrecᵛ dM dz ds dn) = exact (sub-ty dM (⊢single dn))
-- ★★ the levitated families: every telescope former types its index code
validity wΓ (⊢dιᵛ dI) = exact (ty-Desc dI)
validity wΓ (⊢dσᵛ dI dS df) = exact (ty-Desc dI)
validity wΓ (⊢dρᵛ dI dj dC) = exact (ty-Desc dI)
validity wΓ (⊢dpayᵛ dI dD dC) = exact ty-U
validity wΓ (⊢conᵛ dI dD di dp) = exact (ty-IMu dI dD di)
validity wΓ (⊢dihᵛ dI dD dM de dC dp) = exact (ty-DIh dI dD dM dC dp)
validity wΓ (⊢ielimᵛ {M = M} {i = i} {t = t} dI dD dM de di dt) = exact (iinst-wf M i t di dt dM)
validity wΓ (⊢fzeroᵛ dn) = exact (ty-Fin (⊢nsuc dn))
validity wΓ (⊢fsucᵛ dt) with toFinWf (validity wΓ dt)
... | m , (rm , dm) = wf (Fin (nsuc m)) (red→≅ᵀ (⟶ᵀ*-Fin (⟶*-nsuc rm))) (ty-Fin (⊢nsuc dm))
validity wΓ (⊢fcaseᵛ dP dt da db) = exact (sub-ty dP (⊢single dt))
validity wΓ (⊢fcase0ᵛ dP dt) = exact (sub-ty dP (⊢single dt))
validity wΓ (⊢psplitᵛ dA dB dP dq db) = exact (sub-ty dP (⊢single dq))
-- a reference's declared type is well-formed in the empty context (the
--   signature's context formation, `ok`), weakened
validity wΓ (⊢refᵛ {d = d} p) = wf (εwkTy (Defs.type 𝒮 d)) crflᵀ (sub-ty (okTy (ok p)) (λ ()))
validity wΓ (⊢convᵛ d c) with validity wΓ d
... | wf A' c' dA' = wf A' (ctrnᵀ (csymᵀ c) c') dA'
