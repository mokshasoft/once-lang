-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT — ★ TYPES NORMALISE, and TYPE CONVERSION IS DECIDABLE.
--                      (PLAN-BIDI S4, route C — step 3)
--
-- ★ THE DELIVERABLE:
--       normTy    : ⊢ctx Γ → Γ ⊢ty A → WNᵀ A          -- a normal form
--       decConvᵀ  : ⊢ctx Γ → Γ ⊢ty A → Γ ⊢ty B → Dec (A ≅ᵀ B)
--   With `Algorithm/DecideConversionTyped` (terms) this closes conversion
--   for the whole declarative kernel.
--
-- ★★ WHY IT TERMINATES STRUCTURALLY, although `Hom-Π` makes types GROW.
--   `Hom (Π F G) f g ⟶ᵀ Π F (Hom G (app f↑ vz) (app g↑ vz))` creates new
--   terms, so a recursion on the formation DERIVATION cannot follow it.
--   But `homNF` recurses on the NORMAL AMBIENT, and `G` is a strict subterm
--   of the normal `Π F G`; the created applications are normalised by the
--   TYPED term normaliser `wnorm` — they are well-typed, so no "junk"
--   (a non-λ value applied) ever reaches it.  That is route C's point:
--   typing is what makes the created terms normalisable.
--   `elNF` likewise recurses on the NORMAL CODE; `Hom Nat` on the numerals.
--
-- ⚠ NO CATCH-ALLS in the head analyses: every `RTm`/`RTy` constructor has
--   its own clause (generated), so a new former is a coverage error here,
--   not a silently mis-classified row.  Normality of a stuck head is then
--   Agda's own index mismatch — `El-⌜base⌝` cannot target `El (app _ _)`.
--
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs; _<ˢ_; _<ˢ?_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
import DirectedHoTT.Spec.Typing as Ty
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
import DirectedHoTT.Metatheory.Fundamental.Semantic as Sem
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Metatheory.NormTy (𝒮 : Defs) (wf : WfK 𝒮) where

-- ★ PLAN-REF: at the whole signature, its entries typed and its
--   references reducible — both from its context formation
private
  n : ℕ
  n = Defs.size 𝒮
  ok : Ty.EntriesOK 𝒮 n
  ok = Entries.sigOK 𝒮 n wf
  refs : Sem.RefsOK 𝒮 n
  refs = Entries.refsOK 𝒮 n (λ p → p) wf

open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst; Σ; _,_; ¬_; ⊥
        ; ⊥-elim; tt )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import Agda.Builtin.Bool using ( Bool; true; false )
open import DirectedHoTT.Spec.Variance using () renaming ( true to trueᵇ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Typing 𝒮 n
open import DirectedHoTT.Metatheory.RedCong 𝒮
  using ( _⟶ᵀ*_; doneᵀ; stepᵀ; ⟶ᵀ*-trans; ⟶ᵀ*-El; ⟶ᵀ*-Πˡ; ⟶ᵀ*-Πʳ
        ; ⟶ᵀ*-Σˡ; ⟶ᵀ*-Σʳ; ⟶ᵀ*-Homᵀ; ⟶ᵀ*-Homˡ; ⟶ᵀ*-Homʳ
        ; ⟶ᵀ*-Idᵀ; ⟶ᵀ*-Idˡ; ⟶ᵀ*-Idʳ; ⟶ᵀ*-IMu; ⟶ᵀ*-IMuᴵ; ⟶ᵀ*-IMuᴰ; ⟶ᵀ*-Desc; ⟶ᵀ*-Fin
        ; ⟶ᵀ*-DIhᴰ; ⟶ᵀ*-DIhᴹ; ⟶ᵀ*-DIhᶜ; ⟶ᵀ*-DIhᵖ; red→≅ᵀ )
open import DirectedHoTT.Metatheory.TySub 𝒮 n
  using ( Sub⊢; Sub⊢-ext; ⊢single; sub-lemma; sub-ty; Ren⊢; Ren⊢-ext; ren-lemma; ren-ty
        ; ∋-cast; ⟶ᵀ-ren; iinst-wf; wk-cancel-tm; DescF-ren; DescF-sub; ⊢wk; ⊢-cast )
open import DirectedHoTT.Metatheory.SubjectReductionBase 𝒮 using ( wk-sub )
open import DirectedHoTT.Metatheory.Fundamental.Syntactic 𝒮 using ( ⟨_⟩ᵣ; subTy-var )
open import DirectedHoTT.Metatheory.Fundamental.Indexed 𝒮 using ( Walk; w-ne; w-exp; w-ι; w-σ; w-ρ )
open import DirectedHoTT.Metatheory.Validity 𝒮 n ok using ( srᵀ*; wk-app-vz )
import DirectedHoTT.Metatheory.LogicalRelation 𝒮 as ᴵLogicalRelation
open ᴵLogicalRelation using ( IsNormal; WN; mkWN; dstk?; dstk?-red*; dstk?-ren; sne→dstk; snr→⟶ )
open import DirectedHoTT.Metatheory.Fundamental 𝒮 n ok refs using ( wnorm; dih-walk )
open import DirectedHoTT.Metatheory.Injectivity 𝒮 using ( church-rosserᵀ )
open import DirectedHoTT.Algorithm.DecEq using ( Dec; yes; no; _≟Ty_ )
open ᴵLogicalRelation using ( IsNormalᵀ )
open import DirectedHoTT.Metatheory.SubjectReduction 𝒮 n ok

------------------------------------------------------------------------
-- 0. Normal types, and a type WITH its normal form.
------------------------------------------------------------------------

-- `IsNormalᵀ` is a property of REDUCTION: `Metatheory/LogicalRelation`, beside `IsNormal`

record WNᵀ {Γ : Cx} (A : RTy Γ) : Set where
  constructor mkWNᵀ
  field
    nfᵀ  : RTy Γ
    rdᵀ  : A ⟶ᵀ* nfᵀ
    nrmᵀ : IsNormalᵀ nfᵀ
open WNᵀ

infixr 5 _◁_
_◁_ : {Γ : Cx} {A B : RTy Γ} → A ⟶ᵀ* B → WNᵀ B → WNᵀ A
p ◁ mkWNᵀ C q n = mkWNᵀ C (⟶ᵀ*-trans p q) n

private
  nrmΠ : {Γ : Cx} {A : RTy Γ} {B : RTy (Γ ∙)} → IsNormalᵀ A → IsNormalᵀ B → IsNormalᵀ (Π A B)
  nrmΠ nA nB (ξ-Πˡ q) = nA q
  nrmΠ nA nB (ξ-Πʳ q) = nB q

  nrmΣ : {Γ : Cx} {A : RTy Γ} {B : RTy (Γ ∙)} → IsNormalᵀ A → IsNormalᵀ B → IsNormalᵀ (Σ' A B)
  nrmΣ nA nB (ξ-Σˡ q) = nA q
  nrmΣ nA nB (ξ-Σʳ q) = nB q

  -- a weakened term applied to the fresh variable, at the codomain
  appvz : {Γ : Ctx} {F : RTy ⌊ Γ ⌋} {G : RTy (⌊ Γ ⌋ ∙)} {h : RTm ⌊ Γ ⌋} →
          Γ ⊢ h ∷ Π F G → (Γ ▹ F) ⊢ app (renTm vs h) (var vz) ∷ G
  appvz {G = G} dh = ⊢-cast (wk-app-vz G) (⊢app (⊢wk dh) (⊢var here))

------------------------------------------------------------------------
-- 1. ★ Decoding a NORMAL code, and `Hom` at a NORMAL ambient.
--
-- ⚠ WHY TWO `homNF`s.  Decoding `⌜Hom⌝ c a b` needs `Hom` at the DECODED
--   `El c`, and `homNF` at `U` needs to decode its endpoints — a cycle
--   `elNF → homNF → elNF` that Agda cannot see is harmless.  It IS
--   harmless: there is no code for `U`, so a decoded type never has `U`
--   along its Π-codomain spine (`NoU`), and `Hom` at such an ambient never
--   decodes anything.  `elNF` RETURNS that fact and calls the `U`-free
--   `homNF⁰`; only the general `homNF` (reached from `normTy`) decodes.
--   ⇒ the call graph is acyclic and every recursion is structural.
------------------------------------------------------------------------

data NoU {Γ : Cx} : RTy Γ → Set where
  nu-base : NoU base
  nu-Π    : {F : RTy Γ} {G : RTy (Γ ∙)} → NoU G → NoU (Π F G)
  nu-Σ    : {F : RTy Γ} {G : RTy (Γ ∙)} → NoU (Σ' F G)
  nu-El   : {c : RTm Γ} → NoU (El c)
  nu-Hom  : {A : RTy Γ} {t u : RTm Γ} → NoU (Hom A t u)
  nu-Unit : NoU Unit
  nu-Nat  : NoU Nat
  nu-Id   : {A : RTy Γ} {t u : RTm Γ} → NoU (Id A t u)
  nu-IMu  : {I D i : RTm Γ} → NoU (IMu I D i)
  nu-Desc : {I : RTm Γ} → NoU (Desc I)
  nu-DIh  : {D C p : RTm Γ} {M : RTy ((Γ ∙) ∙)} → NoU (DIh D M C p)
  nu-Fin  : {n : RTm Γ} → NoU (Fin n)

-- a normal form that is moreover `U`-free
record WNᵁ {Γ : Cx} (A : RTy Γ) : Set where
  constructor mkWNᵁ
  field
    nfᵁ  : RTy Γ
    rdᵁ  : A ⟶ᵀ* nfᵁ
    nrmᵁ : IsNormalᵀ nfᵁ
    nou  : NoU nfᵁ

forgetU : {Γ : Cx} {A : RTy Γ} → WNᵁ A → WNᵀ A
forgetU (mkWNᵁ B r n _) = mkWNᵀ B r n

infixr 5 _◁ᵁ_
_◁ᵁ_ : {Γ : Cx} {A B : RTy Γ} → A ⟶ᵀ* B → WNᵁ B → WNᵁ A
p ◁ᵁ mkWNᵁ C q n u = mkWNᵁ C (⟶ᵀ*-trans p q) n u

-- ★ the NUMERAL VIEW: the only heads `Hom Nat` computes on.  Exclusive — the
--   stuck case carries the refutations the normality proof needs, so
--   `homNF`/`homNF⁰` dispatch ONCE instead of enumerating 36 stuck heads,
--   each with its own pattern lambda inside the recursive block.
data NumV {Γ : Cx} : RTm Γ → Set where
  numZ  : NumV nzero
  numS  : (k : RTm Γ) → NumV (nsuc k)
  numNe : {u : RTm Γ} → (u ≡ nzero → ⊥) → ((k : RTm Γ) → u ≡ nsuc k → ⊥) → NumV u

numV : {Γ : Cx} (u : RTm Γ) → NumV u
numV nzero = numZ
numV (nsuc k) = numS k
numV (var _) = numNe (λ ()) (λ _ ())
numV (lam _) = numNe (λ ()) (λ _ ())
numV (app _ _) = numNe (λ ()) (λ _ ())
numV (pair _ _) = numNe (λ ()) (λ _ ())
numV (absurd _ _) = numNe (λ ()) (λ _ ())
numV (ordtr _ _ _ _ _) = numNe (λ ()) (λ _ ())
numV (fst _) = numNe (λ ()) (λ _ ())
numV (snd _) = numNe (λ ()) (λ _ ())
numV ⌜base⌝ = numNe (λ ()) (λ _ ())
numV (⌜Π⌝ _ _) = numNe (λ ()) (λ _ ())
numV (⌜Σ⌝ _ _) = numNe (λ ()) (λ _ ())
numV (⌜Hom⌝ _ _ _) = numNe (λ ()) (λ _ ())
numV (hrefl _ _) = numNe (λ ()) (λ _ ())
numV (tr _ _ _) = numNe (λ ()) (λ _ ())
numV (ap _ _ _) = numNe (λ ()) (λ _ ())
numV (⌜Id⌝ _ _ _) = numNe (λ ()) (λ _ ())
numV (idrefl _ _) = numNe (λ ()) (λ _ ())
numV (jsub _ _ _) = numNe (λ ()) (λ _ ())
numV unit = numNe (λ ()) (λ _ ())
numV (natrec _ _ _) = numNe (λ ()) (λ _ ())
numV (con _) = numNe (λ ()) (λ _ ())
numV (ielim _ _ _ _) = numNe (λ ()) (λ _ ())
numV dι = numNe (λ ()) (λ _ ())
numV (dσ _ _) = numNe (λ ()) (λ _ ())
numV (dρ _ _) = numNe (λ ()) (λ _ ())
numV (dpay _ _ _) = numNe (λ ()) (λ _ ())
numV (dih _ _ _ _) = numNe (λ ()) (λ _ ())
numV fzero = numNe (λ ()) (λ _ ())
numV (fsuc _) = numNe (λ ()) (λ _ ())
numV (fcase _ _ _) = numNe (λ ()) (λ _ ())
numV (fcase0 _) = numNe (λ ()) (λ _ ())
numV (psplit _ _) = numNe (λ ()) (λ _ ())
numV ⌜Nat⌝ = numNe (λ ()) (λ _ ())
numV (⌜IMu⌝ _ _ _) = numNe (λ ()) (λ _ ())
numV (⌜Fin⌝ _) = numNe (λ ()) (λ _ ())
numV ⌜Unit⌝ = numNe (λ ()) (λ _ ())
numV (ref _) = numNe (λ ()) (λ _ ())

-- `Hom Nat t u` at a stuck `t`, and at `nsuc m` with a stuck `u`, is normal.
nf-t : {Γ : Cx} {t u : RTm Γ} → (t ≡ nzero → ⊥) → ((k : RTm Γ) → t ≡ nsuc k → ⊥) →
       IsNormal t → IsNormal u → IsNormalᵀ (Hom Nat t u)
nf-t z s nt nu = λ { (ξ-Homᵀ (⟶head ())) ; (ξ-Homᵀ (⟶cong ())) ; (ξ-Homˡ q) → nt q ; (ξ-Homʳ q) → nu q
                  ; (Hom-Nat-z _) → z refl ; (Hom-Nat-sz m) → s m refl ; (Hom-Nat-ss m _) → s m refl }

nf-su : {Γ : Cx} {m u : RTm Γ} → (u ≡ nzero → ⊥) → ((k : RTm Γ) → u ≡ nsuc k → ⊥) →
        IsNormal (nsuc m) → IsNormal u → IsNormalᵀ (Hom Nat (nsuc m) u)
nf-su z s nt nu = λ { (ξ-Homᵀ (⟶head ())) ; (ξ-Homᵀ (⟶cong ())) ; (ξ-Homˡ q) → nt q ; (ξ-Homʳ q) → nu q
                   ; (Hom-Nat-sz _) → z refl ; (Hom-Nat-ss _ k) → s k refl }

------------------------------------------------------------------------
-- ★ STUCK-HEAD NORMALITY, PROVED ONCE (SPIKE-GENERIC-SYNTAX S6(d)).
--   `El c` with `c` no code, and `Hom A t u` at an ambient where `Hom` does
--   not compute, are normal when their fields are.  On the generic syntax a
--   per-head pattern lambda `λ { (ξ-El q) → nc q }` makes Agda refute every
--   `_⊳_` contraction through computed field types AT EACH HEAD (profiled:
--   `elNF` 68 s, `homNF⁰`/`homNF` 33 s each, ~490 k unfoldings of `Syn.Tm`,
--   `⟦_⟧`, `kfields`).  Here the contractions are refuted ONCE, against a
--   Bool that each concrete head computes (`refl` at the use site).
------------------------------------------------------------------------

private
  t≢f : true ≡ false → ⊥
  t≢f ()

-- the codes `El` decodes
elCode? : {Γ : Cx} → RTm Γ → Bool
elCode? ⌜base⌝          = true
elCode? (⌜Π⌝ _ _)       = true
elCode? (⌜Σ⌝ _ _)       = true
elCode? (⌜Hom⌝ _ _ _)   = true
elCode? (⌜Id⌝ _ _ _)    = true
elCode? ⌜Nat⌝           = true
elCode? (⌜IMu⌝ _ _ _)   = true
elCode? (⌜Fin⌝ _)       = true
elCode? ⌜Unit⌝          = true
elCode? _               = false

El-nohead : {Γ : Cx} {c : RTm Γ} {v : RTy Γ} → elCode? c ≡ false → El c ⊳ v → ⊥
El-nohead h El-⌜base⌝ʳ        = t≢f h
El-nohead h (El-⌜Π⌝ʳ _ _)     = t≢f h
El-nohead h (El-⌜Σ⌝ʳ _ _)     = t≢f h
El-nohead h (El-⌜Hom⌝ʳ _ _ _) = t≢f h
El-nohead h (El-⌜Id⌝ʳ _ _ _)  = t≢f h
El-nohead h El-⌜Nat⌝ʳ         = t≢f h
El-nohead h El-⌜IMu⌝ʳ         = t≢f h
El-nohead h El-⌜Fin⌝ʳ         = t≢f h
El-nohead h El-⌜Unit⌝ʳ        = t≢f h

El-normal : {Γ : Cx} {c : RTm Γ} → elCode? c ≡ false → IsNormal c → IsNormalᵀ (El c)
El-normal h nc = RedK.node-normal (El-nohead h) (nc , tt)

-- the ambients at which `Hom` computes
homComp? : {Γ : Cx} → RTy Γ → Bool
homComp? U         = true
homComp? (Π _ _)   = true
homComp? Nat       = true
homComp? _         = false

Hom-nohead : {Γ : Cx} {A : RTy Γ} {t u : RTm Γ} {v : RTy Γ} → homComp? A ≡ false → Hom A t u ⊳ v → ⊥
Hom-nohead h (Hom-Nat-zʳ _)    = t≢f h
Hom-nohead h (Hom-Nat-szʳ _)   = t≢f h
Hom-nohead h (Hom-Nat-ssʳ _ _) = t≢f h
Hom-nohead h (Hom-Uʳ _ _)      = t≢f h
Hom-nohead h (Hom-Πʳ _ _ _ _)  = t≢f h

Hom-normal : {Γ : Cx} {A : RTy Γ} {t u : RTm Γ} → homComp? A ≡ false →
             IsNormalᵀ A → IsNormal t → IsNormal u → IsNormalᵀ (Hom A t u)
Hom-normal h nA nt nu = RedK.node-normal (Hom-nohead h) (nA , (nt , (nu , tt)))

homNF⁰ : {Γ : Ctx} → ⊢ctx Γ → (A : RTy ⌊ Γ ⌋) → Γ ⊢ty A → IsNormalᵀ A → NoU A →
         (t u : RTm ⌊ Γ ⌋) → Γ ⊢ t ∷ A → Γ ⊢ u ∷ A → IsNormal t → IsNormal u →
         WNᵁ (Hom A t u)
elNF : {Γ : Ctx} → ⊢ctx Γ → (c : RTm ⌊ Γ ⌋) → Γ ⊢ c ∷ U → IsNormal c → WNᵁ (El c)
homNF : {Γ : Ctx} → ⊢ctx Γ → (A : RTy ⌊ Γ ⌋) → Γ ⊢ty A → IsNormalᵀ A →
        (t u : RTm ⌊ Γ ⌋) → Γ ⊢ t ∷ A → Γ ⊢ u ∷ A → IsNormal t → IsNormal u →
        WNᵀ (Hom A t u)

-- a typed reference names an entry of the signature, so it δ-steps:
--   never normal
elNF wΓ (ref m) dc nc with gen-ref dc
... | p , _ = ⊥-elim (nc (δref m p))
elNF wΓ ⌜base⌝ dc nc = mkWNᵁ base (stepᵀ El-⌜base⌝ doneᵀ) (λ { (⟶head ()) ; (⟶cong ()) }) nu-base
elNF wΓ (⌜Π⌝ c d) dc nc =
  let (dc₁ , (dd₁ , _)) = gen-⌜Π⌝ dc
      mkWNᵁ A₁ r₁ n₁ _  = elNF wΓ c dc₁ (λ q → nc (ξ-⌜Π⌝ˡ q))
      mkWNᵁ B₁ r₂ n₂ u₂ = elNF (c-▹ wΓ (ty-El dc₁)) d dd₁ (λ q → nc (ξ-⌜Π⌝ʳ q))
  in  mkWNᵁ (Π A₁ B₁) (stepᵀ (El-⌜Π⌝ c d) (⟶ᵀ*-trans (⟶ᵀ*-Πˡ r₁) (⟶ᵀ*-Πʳ r₂))) (nrmΠ n₁ n₂) (nu-Π u₂)
elNF wΓ (⌜Σ⌝ c d) dc nc =
  let (dc₁ , (dd₁ , _)) = gen-⌜Σ⌝ dc
      mkWNᵁ A₁ r₁ n₁ _ = elNF wΓ c dc₁ (λ q → nc (ξ-⌜Σ⌝ˡ q))
      mkWNᵁ B₁ r₂ n₂ _ = elNF (c-▹ wΓ (ty-El dc₁)) d dd₁ (λ q → nc (ξ-⌜Σ⌝ʳ q))
  in  mkWNᵁ (Σ' A₁ B₁) (stepᵀ (El-⌜Σ⌝ c d) (⟶ᵀ*-trans (⟶ᵀ*-Σˡ r₁) (⟶ᵀ*-Σʳ r₂))) (nrmΣ n₁ n₂) nu-Σ
elNF wΓ (⌜Hom⌝ c a b) dc nc =
  let (dc₁ , (da , (db , _))) = gen-⌜Hom⌝ dc
      mkWNᵁ A₁ r₁ n₁ u₁ = elNF wΓ c dc₁ (λ q → nc (ξ-⌜Hom⌝ᶜ q))
      k = red→≅ᵀ r₁
  in  stepᵀ (El-⌜Hom⌝ c a b) (⟶ᵀ*-Homᵀ r₁)
        ◁ᵁ homNF⁰ wΓ A₁ (srᵀ* (ty-El dc₁) r₁) n₁ u₁ a b (⊢conv da k) (⊢conv db k)
                (λ q → nc (ξ-⌜Hom⌝ˡ q)) (λ q → nc (ξ-⌜Hom⌝ʳ q))
elNF wΓ (⌜Id⌝ c a b) dc nc =
  let (dc₁ , _) = gen-⌜Id⌝ dc
      mkWNᵁ A₁ r₁ n₁ _ = elNF wΓ c dc₁ (λ q → nc (ξ-⌜Id⌝ᶜ q))
  in  mkWNᵁ (Id A₁ a b) (stepᵀ (El-⌜Id⌝ c a b) (⟶ᵀ*-Idᵀ r₁))
        (λ { (ξ-Idᵀ q) → n₁ q ; (ξ-Idˡ q) → nc (ξ-⌜Id⌝ˡ q) ; (ξ-Idʳ q) → nc (ξ-⌜Id⌝ʳ q) }) nu-Id
elNF wΓ ⌜Nat⌝ dc nc  = mkWNᵁ Nat (stepᵀ El-⌜Nat⌝ doneᵀ) (λ { (⟶head ()) ; (⟶cong ()) }) nu-Nat
elNF wΓ ⌜Unit⌝ dc nc = mkWNᵁ Unit (stepᵀ El-⌜Unit⌝ doneᵀ) (λ { (⟶head ()) ; (⟶cong ()) }) nu-Unit
elNF wΓ (⌜IMu⌝ I D i) dc nc =
  mkWNᵁ (IMu I D i) (stepᵀ El-⌜IMu⌝ doneᵀ)
    (λ { (ξ-IMuᴵ q) → nc (ξ-⌜IMu⌝ᴵ q) ; (ξ-IMuᴰ q) → nc (ξ-⌜IMu⌝ᴰ q) ; (ξ-IMuⁱ q) → nc (ξ-⌜IMu⌝ⁱ q) })
    nu-IMu
elNF wΓ (⌜Fin⌝ n) dc nc = mkWNᵁ (Fin n) (stepᵀ El-⌜Fin⌝ doneᵀ) (λ { (ξ-Fin q) → nc (ξ-⌜Fin⌝ q) }) nu-Fin
-- every other head: `El c` is stuck, and Agda refutes each decode rule by
-- index mismatch.
elNF wΓ c@(var _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(lam _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(app _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(pair _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(absurd _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(ordtr _ _ _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(fst _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(snd _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(hrefl _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(tr _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(ap _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(idrefl _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(jsub _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@unit dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@nzero dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(nsuc _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(natrec _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(con _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(ielim _ _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@dι dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(dσ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(dρ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(dpay _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(dih _ _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@fzero dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(fsuc _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(fcase _ _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(fcase0 _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El
elNF wΓ c@(psplit _ _) dc nc = mkWNᵁ (El c) doneᵀ (El-normal refl nc) nu-El

-- the U-free twin: the same clauses with `NoU` threaded and NO `U` clause —
-- `NoU` has no `U` row, so Agda knows that case is impossible.
-- ★ the pointwise family: recurse into the codomain `G`, a strict subterm
--   of the NORMAL ambient; the created applications go through `wnorm`.
homNF⁰ wΓ (Π F G) (ty-Π dF dG) nA (nu-Π uG) t u dt du nt nu =
  let wΓ' = c-▹ wΓ dF
      mkWN t' rt nt' _ = wnorm wΓ' (appvz dt)
      mkWN u' ru nu' _ = wnorm wΓ' (appvz du)
      mkWNᵁ H r n uH = homNF⁰ wΓ' G dG (λ q → nA (ξ-Πʳ q)) uG t' u'
                      (sr* (appvz dt) rt) (sr* (appvz du) ru) nt' nu'
  in  mkWNᵁ (Π F H)
        (stepᵀ (Hom-Π F G t u)
          (⟶ᵀ*-Πʳ (⟶ᵀ*-trans (⟶ᵀ*-Homˡ rt) (⟶ᵀ*-trans (⟶ᵀ*-Homʳ ru) r))))
        (nrmΠ (λ q → nA (ξ-Πˡ q)) n) (nu-Π uH)
-- the computing order at `Nat`
homNF⁰ wΓ Nat dA nA uA t u dt du nt nu with numV t | numV u
... | numZ      | _         = mkWNᵁ Unit (stepᵀ (Hom-Nat-z u) doneᵀ) (λ { (⟶head ()) ; (⟶cong ()) }) nu-Unit
... | numS m    | numZ      = mkWNᵁ base (stepᵀ (Hom-Nat-sz m) doneᵀ) (λ { (⟶head ()) ; (⟶cong ()) }) nu-base
... | numS m    | numS k    =
  let (dm , _) = gen-nsuc dt
      (dk , _) = gen-nsuc du
  in  stepᵀ (Hom-Nat-ss m k) doneᵀ
        ◁ᵁ homNF⁰ wΓ Nat dA nA uA m k dm dk (λ q → nt (ξ-nsuc q)) (λ q → nu (ξ-nsuc q))
... | numS m    | numNe z s = mkWNᵁ (Hom Nat (nsuc m) u) doneᵀ (nf-su z s nt nu) nu-Hom
... | numNe z s | _         = mkWNᵁ (Hom Nat t u) doneᵀ (nf-t z s nt nu) nu-Hom
-- every other normal ambient: `Hom` is stuck
homNF⁰ wΓ A@base dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@(Σ' _ _) dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@(El _) dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@(Hom _ _ _) dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@Unit dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@(Id _ _ _) dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@(IMu _ _ _) dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@(Desc _) dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@(DIh _ _ _ _) dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom
homNF⁰ wΓ A@(Fin _) dA nA uA t u dt du nt nu = mkWNᵁ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu) nu-Hom


-- directed univalence: `Hom U c d ⟶ᵀ Π (El c) (El d↑)`
homNF wΓ U dA nA t u dt du nt nu =
  let mkWNᵀ A₁ r₁ n₁ = forgetU (elNF wΓ t dt nt)
      wΓ' = c-▹ wΓ (ty-El dt)
      mkWN u' ru nu' _ = wnorm wΓ' (⊢wk du)
      mkWNᵀ B₁ r₂ n₂ = forgetU (elNF wΓ' u' (sr* (⊢wk du) ru) nu')
  in  mkWNᵀ (Π A₁ B₁)
        (stepᵀ (Hom-U t u) (⟶ᵀ*-trans (⟶ᵀ*-Πˡ r₁) (⟶ᵀ*-Πʳ (⟶ᵀ*-trans (⟶ᵀ*-El ru) r₂))))
        (nrmΠ n₁ n₂)
-- ★ the pointwise family: recurse into the codomain `G`, a strict subterm
--   of the NORMAL ambient; the created applications go through `wnorm`.
homNF wΓ (Π F G) (ty-Π dF dG) nA t u dt du nt nu =
  let wΓ' = c-▹ wΓ dF
      mkWN t' rt nt' _ = wnorm wΓ' (appvz dt)
      mkWN u' ru nu' _ = wnorm wΓ' (appvz du)
      mkWNᵀ H r n = homNF wΓ' G dG (λ q → nA (ξ-Πʳ q)) t' u'
                      (sr* (appvz dt) rt) (sr* (appvz du) ru) nt' nu'
  in  mkWNᵀ (Π F H)
        (stepᵀ (Hom-Π F G t u)
          (⟶ᵀ*-Πʳ (⟶ᵀ*-trans (⟶ᵀ*-Homˡ rt) (⟶ᵀ*-trans (⟶ᵀ*-Homʳ ru) r))))
        (nrmΠ (λ q → nA (ξ-Πˡ q)) n)
-- the computing order at `Nat`
homNF wΓ Nat dA nA t u dt du nt nu with numV t | numV u
... | numZ      | _         = mkWNᵀ Unit (stepᵀ (Hom-Nat-z u) doneᵀ) (λ { (⟶head ()) ; (⟶cong ()) })
... | numS m    | numZ      = mkWNᵀ base (stepᵀ (Hom-Nat-sz m) doneᵀ) (λ { (⟶head ()) ; (⟶cong ()) })
... | numS m    | numS k    =
  let (dm , _) = gen-nsuc dt
      (dk , _) = gen-nsuc du
  in  stepᵀ (Hom-Nat-ss m k) doneᵀ
        ◁ homNF wΓ Nat dA nA m k dm dk (λ q → nt (ξ-nsuc q)) (λ q → nu (ξ-nsuc q))
... | numS m    | numNe z s = mkWNᵀ (Hom Nat (nsuc m) u) doneᵀ (nf-su z s nt nu)
... | numNe z s | _         = mkWNᵀ (Hom Nat t u) doneᵀ (nf-t z s nt nu)
-- every other normal ambient: `Hom` is stuck
homNF wΓ A@base dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@(Σ' _ _) dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@(El _) dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@(Hom _ _ _) dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@Unit dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@(Id _ _ _) dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@(IMu _ _ _) dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@(Desc _) dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@(DIh _ _ _ _) dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)
homNF wΓ A@(Fin _) dA nA t u dt du nt nu = mkWNᵀ (Hom A t u) doneᵀ (Hom-normal refl nA nt nu)

------------------------------------------------------------------------
-- 2. ★ EVERY WELL-FORMED TYPE HAS A NORMAL FORM — at every well-typed
--    SUBSTITUTION INSTANCE.
--
-- ★★ WHY SUBSTITUTION-PARAMETRIC.  `DIh-ρ` puts the motive's INSTANCE
--   `iinst j (fst p) M` into the type, so normalising `DIh` normalises
--   the motive at substitutions the recursion creates.  Stating the
--   theorem for `subTy σ A` keeps the recursion on the formation
--   DERIVATION structural: the motive's derivation is a strict premise
--   of `ty-DIh`, whatever substitution it is used at.
-- ★★ WHY A WALK.  `DIh-σ` creates `app f (fst p)`, which no syntactic
--   measure sees shrink; `dihNF` recurses on the telescope's `Walk`
--   (`Fundamental.dih-walk`), generalised over a RENAMING so `DIh-ρ`'s
--   second component — the rest of the walk under the Σ binder — is the
--   same walk at a weakened scope.
------------------------------------------------------------------------

private
  Sub⊢-ren : {Γ Δ : Ctx} {ρ : Ren ⌊ Γ ⌋ ⌊ Δ ⌋} → Ren⊢ Γ Δ ρ → Sub⊢ Γ Δ ⟨ ρ ⟩ᵣ
  Sub⊢-ren {ρ = ρ} h {A = A} v = ⊢-cast (sym (subTy-var ρ A)) (⊢var (h v))

  Sub⊢-∘ : {Γ Δ Θ : Ctx} {σ : Sub ⌊ Γ ⌋ ⌊ Δ ⌋} {τ : Sub ⌊ Δ ⌋ ⌊ Θ ⌋} →
           Sub⊢ Γ Δ σ → Sub⊢ Δ Θ τ → Sub⊢ Γ Θ (τ ∘ₛ σ)
  Sub⊢-∘ h₁ h₂ {A = A} v = ⊢-cast (subTy-subTy A) (sub-lemma (h₁ v) h₂)

  Sub⊢-id : {Γ : Ctx} → Sub⊢ Γ Γ idₛ
  Sub⊢-id {A = A} v = ⊢-cast (sym (subTy-id A)) (⊢var v)

  idR : {Γ : Cx} → Ren Γ Γ
  idR x = x

  renTy-idR : {Γ : Cx} (A : RTy Γ) → renTy idR A ≡ A
  renTy-idR A = trans (sym (subTy-var idR A)) (subTy-id A)

  Ren⊢-id : {Γ : Ctx} → Ren⊢ Γ Γ idR
  Ren⊢-id {A = A} v = ∋-cast (sym (renTy-idR A)) v

  -- a `DIh` whose telescope is stuck-keyed (and whose slots are normal) is
  --   normal: `dstk?` refutes the three head rules.
  dih-stuck : {Γ : Cx} {D C p : RTm Γ} {M : RTy ((Γ ∙) ∙)} {B : RTy Γ} →
              DIh D M C p ⟶ᵀ B → dstk? C ≡ trueᵇ →
              IsNormal D → IsNormalᵀ M → IsNormal C → IsNormal p → ⊥
  dih-stuck (ξ-DIhᴰ q) k nD nM nC np = nD q
  dih-stuck (ξ-DIhᴹ q) k nD nM nC np = nM q
  dih-stuck (ξ-DIhᶜ q) k nD nM nC np = nC q
  dih-stuck (ξ-DIhᵖ q) k nD nM nC np = np q
  dih-stuck (DIh-ι _ _ _)   () nD nM nC np
  dih-stuck (DIh-σ _ _ _ _ _) () nD nM nC np
  dih-stuck (DIh-ρ _ _ _ _ _) () nD nM nC np

------------------------------------------------------------------------
-- 2a. The hypotheses' type, by recursion on the walk.  `motNF` is the
--     motive's normaliser at any well-typed substitution (a closure over
--     `normTyS`'s recursive call on the motive's derivation).
------------------------------------------------------------------------

module _ {Θ : Ctx} {I D : RTm ⌊ Θ ⌋} {M : RTy ((⌊ Θ ⌋ ∙) ∙)}
         (dI : Θ ⊢ I ∷ U) (dD : Θ ⊢ D ∷ DescF I) (dM : motCtx Θ I D ⊢ty M)
         (motNF : {Ξ : Ctx} {τ : Sub ((⌊ Θ ⌋ ∙) ∙) ⌊ Ξ ⌋} →
                  ⊢ctx Ξ → Sub⊢ (motCtx Θ I D) Ξ τ → WNᵀ (subTy τ M))
         where

  dihNF : {C p : RTm ⌊ Θ ⌋} → Walk C p → Θ ⊢ C ∷ Desc I → Θ ⊢ p ∷ El (dpay I D C) →
          {Ξ : Ctx} {ρ : Ren ⌊ Θ ⌋ ⌊ Ξ ⌋} → ⊢ctx Ξ → Ren⊢ Θ Ξ ρ →
          WNᵀ (renTy ρ (DIh D M C p))
  -- a stuck telescope: normalise every slot; the motive at the renaming
  dihNF {C = C} (w-ne n) dC dp {ρ = ρ} wΞ hρ =
    let mkWN D' rD nD _ = wnorm wΞ (⊢-cast (DescF-ren ρ I) (ren-lemma dD hρ))
        mkWN C' rC nC _ = wnorm wΞ (ren-lemma dC hρ)
        mkWN p' rp np _ = wnorm wΞ (ren-lemma dp hρ)
        wmot = c-▹ (c-▹ wΞ (ren-ty (ty-El dI) hρ))
                   (ren-ty (ty-IMu (⊢wk {B = El I} dI) (⊢-cast (DescF-ren vs I) (⊢wk {B = El I} dD)) (⊢var here)) (Ren⊢-ext {C = El I} hρ))
        mkWNᵀ M' rM nM = subst WNᵀ (subTy-var (extR (extR ρ)) M)
                                (motNF wmot (Sub⊢-ren (Ren⊢-ext (Ren⊢-ext hρ))))
        key = dstk?-red* rC (trans (dstk?-ren ρ C) (sne→dstk n))
    in  mkWNᵀ (DIh D' M' C' p')
          (⟶ᵀ*-trans (⟶ᵀ*-DIhᴰ rD) (⟶ᵀ*-trans (⟶ᵀ*-DIhᴹ rM)
            (⟶ᵀ*-trans (⟶ᵀ*-DIhᶜ rC) (⟶ᵀ*-DIhᵖ rp))))
          (λ q → dih-stuck q key nD nM nC np)
  dihNF {C = C} {p = p} (w-exp r k) dC dp {ρ = ρ} wΞ hρ =
    stepᵀ (⟶ᵀ-ren ρ {A = DIh D M C p} (ξ-DIhᶜ (snr→⟶ r))) doneᵀ
      ◁ dihNF k (sr dC (snr→⟶ r)) (⊢conv dp (credᵀ (ξ-El (ξ-dpayᶜ (snr→⟶ r))))) wΞ hρ
  dihNF {p = p} w-ι dC dp {ρ = ρ} wΞ hρ =
    mkWNᵀ Unit (stepᵀ (⟶ᵀ-ren ρ (DIh-ι D M p)) doneᵀ) (λ { (⟶head ()) ; (⟶cong ()) })
  dihNF {C = C} {p = p} (w-σ k) dC dp {ρ = ρ} wΞ hρ with dσ-step dC dp
  ... | dC' , dsnd = stepᵀ (⟶ᵀ-ren ρ {A = DIh D M C p} (DIh-σ _ _ _ _ _)) doneᵀ ◁ dihNF k dC' dsnd wΞ hρ
  -- ★ the recursive field: the motive's instance, and the rest of the
  --   walk at the scope extended by it (a renaming, `vs ∘ᵣ ρ`).
  dihNF (w-ρ {j = j} {C = C₁} {p = p} k) dC dp {Ξ = Ξ} {ρ = ρ} wΞ hρ with dρ-step dC dp
  ... | dj , (dC₁ , (dfst , dsnd)) =
    stepᵀ (⟶ᵀ-ren ρ (DIh-ρ D M j C₁ p)) doneᵀ
      ◁ mkWNᵀ (Σ' F' B') (⟶ᵀ*-trans (⟶ᵀ*-Σˡ rF) (⟶ᵀ*-Σʳ rB)) (nrmΣ nF nB)
    where
      dfst' : Θ ⊢ fst p ∷ subTy (single j) (IMu (renTm vs I) (renTm vs D) (var vz))
      dfst' = ⊢-cast (cong₂ (λ a b → IMu a b j) (sym (wk-cancel-tm j I)) (sym (wk-cancel-tm j D))) dfst
      hτ : Sub⊢ (motCtx Θ I D) Ξ (⟨ ρ ⟩ᵣ ∘ₛ (single (fst p) ∘ₛ extS (single j)))
      hτ = Sub⊢-∘ (Sub⊢-∘ (Sub⊢-ext (⊢single dj)) (⊢single dfst')) (Sub⊢-ren hρ)
      eqF : subTy (⟨ ρ ⟩ᵣ ∘ₛ (single (fst p) ∘ₛ extS (single j))) M ≡ renTy ρ (iinst j (fst p) M)
      eqF = trans (sym (subTy-subTy {τ = ⟨ ρ ⟩ᵣ} {σ = single (fst p) ∘ₛ extS (single j)} M))
                  (trans (cong (subTy ⟨ ρ ⟩ᵣ)
                               (sym (subTy-subTy {τ = single (fst p)} {σ = extS (single j)} M)))
                         (subTy-var ρ (iinst j (fst p) M)))
      nfF = subst WNᵀ eqF (motNF wΞ hτ)
      F' = WNᵀ.nfᵀ nfF
      rF = WNᵀ.rdᵀ nfF
      nF = WNᵀ.nrmᵀ nfF
      wΞF : ⊢ctx (Ξ ▹ renTy ρ (iinst j (fst p) M))
      wΞF = c-▹ wΞ (ren-ty (iinst-wf M j (fst p) dj dfst dM) hρ)
      hρ' : Ren⊢ Θ (Ξ ▹ renTy ρ (iinst j (fst p) M)) (vs ∘ᵣ ρ)
      hρ' {A = A} v = ∋-cast (renTy-renTy A) (there (hρ v))
      nfB = subst WNᵀ (sym (renTy-renTy {ρ' = extR ρ} {ρ = vs} (DIh D M C₁ (snd p))))
                  (dihNF k dC₁ dsnd wΞF hρ')
      B' = WNᵀ.nfᵀ nfB
      rB = WNᵀ.rdᵀ nfB
      nB = WNᵀ.nrmᵀ nfB

normTyS : {Γ Δ : Ctx} {σ : Sub ⌊ Γ ⌋ ⌊ Δ ⌋} {A : RTy ⌊ Γ ⌋} →
          ⊢ctx Δ → Γ ⊢ty A → Sub⊢ Γ Δ σ → WNᵀ (subTy σ A)
normTyS wΔ ty-base h = mkWNᵀ base doneᵀ (λ { (⟶head ()) ; (⟶cong ()) })
normTyS wΔ ty-U    h = mkWNᵀ U doneᵀ (λ { (⟶head ()) ; (⟶cong ()) })
normTyS wΔ ty-Unit h = mkWNᵀ Unit doneᵀ (λ { (⟶head ()) ; (⟶cong ()) })
normTyS wΔ ty-Nat  h = mkWNᵀ Nat doneᵀ (λ { (⟶head ()) ; (⟶cong ()) })
normTyS wΔ (ty-Fin dn) h =
  let mkWN n' rn nn _ = wnorm wΔ (sub-lemma dn h)
  in  mkWNᵀ (Fin n') (⟶ᵀ*-Fin rn) (λ { (ξ-Fin q) → nn q })
normTyS {σ = σ} wΔ (ty-IMu {I = I} dI dD di) h =
  let mkWN I' rI nI _ = wnorm wΔ (sub-lemma dI h)
      mkWN D' rD nD _ = wnorm wΔ (⊢-cast (DescF-sub σ I) (sub-lemma dD h))
      mkWN i' ri ni _ = wnorm wΔ (sub-lemma di h)
  in  mkWNᵀ (IMu I' D' i') (⟶ᵀ*-trans (⟶ᵀ*-IMuᴵ rI) (⟶ᵀ*-trans (⟶ᵀ*-IMuᴰ rD) (⟶ᵀ*-IMu ri)))
        (λ { (ξ-IMuᴵ q) → nI q ; (ξ-IMuᴰ q) → nD q ; (ξ-IMuⁱ q) → ni q })
normTyS wΔ (ty-Desc dI) h =
  let mkWN I' rI nI _ = wnorm wΔ (sub-lemma dI h)
  in  mkWNᵀ (Desc I') (⟶ᵀ*-Desc rI) (λ { (ξ-Desc q) → nI q })
normTyS wΔ (ty-Π dA dB) h =
  let mkWNᵀ A' r₁ n₁ = normTyS wΔ dA h
      mkWNᵀ B' r₂ n₂ = normTyS (c-▹ wΔ (sub-ty dA h)) dB (Sub⊢-ext h)
  in  mkWNᵀ (Π A' B') (⟶ᵀ*-trans (⟶ᵀ*-Πˡ r₁) (⟶ᵀ*-Πʳ r₂)) (nrmΠ n₁ n₂)
normTyS wΔ (ty-Σ dA dB) h =
  let mkWNᵀ A' r₁ n₁ = normTyS wΔ dA h
      mkWNᵀ B' r₂ n₂ = normTyS (c-▹ wΔ (sub-ty dA h)) dB (Sub⊢-ext h)
  in  mkWNᵀ (Σ' A' B') (⟶ᵀ*-trans (⟶ᵀ*-Σˡ r₁) (⟶ᵀ*-Σʳ r₂)) (nrmΣ n₁ n₂)
normTyS wΔ (ty-El dc) h =
  let dc' = sub-lemma dc h
      mkWN c' r nc _ = wnorm wΔ dc'
  in  ⟶ᵀ*-El r ◁ forgetU (elNF wΔ c' (sr* dc' r) nc)
normTyS wΔ (ty-Id dA dt du) h =
  let mkWNᵀ A' rA nA = normTyS wΔ dA h
      mkWN t' rt nt _ = wnorm wΔ (sub-lemma dt h)
      mkWN u' ru nu _ = wnorm wΔ (sub-lemma du h)
  in  mkWNᵀ (Id A' t' u') (⟶ᵀ*-trans (⟶ᵀ*-Idᵀ rA) (⟶ᵀ*-trans (⟶ᵀ*-Idˡ rt) (⟶ᵀ*-Idʳ ru)))
        (λ { (ξ-Idᵀ q) → nA q ; (ξ-Idˡ q) → nt q ; (ξ-Idʳ q) → nu q })
normTyS wΔ (ty-Hom dA dt du) h =
  let dA' = sub-ty dA h
      mkWNᵀ A' rA nA = normTyS wΔ dA h
      k = red→≅ᵀ rA
      dt' = ⊢conv (sub-lemma dt h) k
      du' = ⊢conv (sub-lemma du h) k
      mkWN t' rt nt _ = wnorm wΔ dt'
      mkWN u' ru nu _ = wnorm wΔ du'
  in  ⟶ᵀ*-trans (⟶ᵀ*-Homᵀ rA) (⟶ᵀ*-trans (⟶ᵀ*-Homˡ rt) (⟶ᵀ*-Homʳ ru))
        ◁ homNF wΔ A' (srᵀ* dA' rA) nA t' u' (sr* dt' rt) (sr* du' ru) nt nu
-- ★ the hypotheses: the walk, at the identity renaming.
normTyS {Δ = Δ} {σ = σ} wΔ (ty-DIh {I = I} {D = D} {M = M} dI dD dM dC dp) h =
  subst WNᵀ (renTy-idR _)
    (dihNF dI' dD' dM' motNF (dih-walk wΔ dI' dD' dC' dp') dC' dp' wΔ Ren⊢-id)
  where
    dI' = sub-lemma dI h
    dD' = ⊢-cast (DescF-sub σ I) (sub-lemma dD h)
    dC' = sub-lemma dC h
    dp' = sub-lemma dp h
    ext-eq = cong₂ (λ a b → IMu a b (var vz)) (wk-sub σ I) (wk-sub σ D)
    hext : Sub⊢ (motCtx _ I D) (motCtx Δ (subTm σ I) (subTm σ D)) (extS (extS σ))
    hext = subst (λ A → Sub⊢ (motCtx _ I D) ((Δ ▹ El (subTm σ I)) ▹ A) (extS (extS σ)))
                 ext-eq (Sub⊢-ext (Sub⊢-ext h))
    dM' : motCtx Δ (subTm σ I) (subTm σ D) ⊢ty subTy (extS (extS σ)) M
    dM' = sub-ty dM hext
    motNF : {Ξ : Ctx} {τ : Sub ((⌊ Δ ⌋ ∙) ∙) ⌊ Ξ ⌋} →
            ⊢ctx Ξ → Sub⊢ (motCtx Δ (subTm σ I) (subTm σ D)) Ξ τ →
            WNᵀ (subTy τ (subTy (extS (extS σ)) M))
    motNF wΞ hτ = subst WNᵀ (sym (subTy-subTy M)) (normTyS wΞ dM (Sub⊢-∘ hext hτ))

normTy : {Γ : Ctx} {A : RTy ⌊ Γ ⌋} → ⊢ctx Γ → Γ ⊢ty A → WNᵀ A
normTy {A = A} wΓ dA = subst WNᵀ (subTy-id A) (normTyS wΓ dA Sub⊢-id)

------------------------------------------------------------------------
-- 3. ★ TYPE CONVERSION IS DECIDABLE (for well-formed types).
------------------------------------------------------------------------

normalᵀ-⟶* : {Γ : Cx} {A B : RTy Γ} → IsNormalᵀ A → A ⟶ᵀ* B → A ≡ B
normalᵀ-⟶* n doneᵀ       = refl
normalᵀ-⟶* n (stepᵀ r _) with n r
... | ()

-- convertible normal types are EQUAL — Church–Rosser for types
convNormal≡ : {Γ : Cx} {A B : RTy Γ} → A ≅ᵀ B → IsNormalᵀ A → IsNormalᵀ B → A ≡ B
convNormal≡ c nA nB with church-rosserᵀ c
... | W , (aw , bw) = trans (normalᵀ-⟶* nA aw) (sym (normalᵀ-⟶* nB bw))

decConvᵀ : {Γ : Ctx} {A B : RTy ⌊ Γ ⌋} → ⊢ctx Γ → Γ ⊢ty A → Γ ⊢ty B → Dec (A ≅ᵀ B)
decConvᵀ wΓ dA dB with normTy wΓ dA | normTy wΓ dB
... | mkWNᵀ A' rA nA | mkWNᵀ B' rB nB with A' ≟Ty B'
...   | yes refl = yes (ctrnᵀ (red→≅ᵀ rA) (csymᵀ (red→≅ᵀ rB)))
...   | no  ne   =
        no (λ c → ne (convNormal≡ (ctrnᵀ (csymᵀ (red→≅ᵀ rA)) (ctrnᵀ c (red→≅ᵀ rB))) nA nB))

------------------------------------------------------------------------
-- 4. NON-VACUITY — it RUNS, both ways, through decoding AND `Hom-Π`.
------------------------------------------------------------------------

private
  isYes : {P : Set} → Dec P → Bool
  isYes (yes _) = true
  isYes (no  _) = false

  NN : {Γ : Cx} → RTy Γ
  NN = Π Nat Nat

  -- a code decodes: El (⌜Π⌝ ⌜Nat⌝ ⌜Nat⌝) ≅ Π Nat Nat
  run-decode : isYes (decConvᵀ c-◇ (ty-El (⊢⌜Π⌝ ⊢⌜Nat⌝ ⊢⌜Nat⌝)) (ty-Π ty-Nat ty-Nat)) ≡ true
  run-decode = refl

  -- directed univalence: Hom U ⌜Nat⌝ ⌜Nat⌝ ≅ Π Nat Nat
  run-homU : isYes (decConvᵀ c-◇ (ty-Hom ty-U ⊢⌜Nat⌝ ⊢⌜Nat⌝) (ty-Π ty-Nat ty-Nat)) ≡ true
  run-homU = refl

  -- rejection
  run-no : isYes (decConvᵀ c-◇ ty-Nat ty-Unit) ≡ false
  run-no = refl

  -- ★ `Hom-Π`: a hom between functions IS the pointwise family
  Γf : Ctx
  Γf = ◇ ▹ NN

  wΓf : ⊢ctx Γf
  wΓf = c-▹ c-◇ (ty-Π ty-Nat ty-Nat)

  f : RTm ⌊ Γf ⌋
  f = var vz

  fx : RTm (⌊ Γf ⌋ ∙)
  fx = app (var (vs vz)) (var vz)

  run-homΠ : isYes (decConvᵀ wΓf
                      (ty-Hom (ty-Π ty-Nat ty-Nat) (⊢var here) (⊢var here))
                      (ty-Π ty-Nat (ty-Hom ty-Nat (⊢app (⊢var (there here)) (⊢var here))
                                                  (⊢app (⊢var (there here)) (⊢var here)))))
             ≡ true
  run-homΠ = refl
