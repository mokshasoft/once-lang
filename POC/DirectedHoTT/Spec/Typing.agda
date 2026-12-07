-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · dHoTT step 21 — INTRINSIC TYPING over a SIGNATURE.
--
-- Parameters (PLAN-REF, D501): the signature 𝒮 (the definition context;
-- reduction, re-exported from `Spec/Reduction 𝒮`) and `n`, the number of
-- its names a derivation may USE (`⊢ref`).  An entry d is typed at n = d,
-- its prefix, under the SAME reduction as every other entry.
--
--                            de Bruijn base: `Id = core(Hom)` as the conv rule
--
-- The next slice after the experiment (`NbEPDirDBPi`, dHoTT-20 — which settled
-- that dependent Π/Σ substitution is strictly stable). Here the RAW dependent
-- syntax becomes a CHECKED kernel: a typing judgment with the CONVERSION rule,
-- where the definitional equality IS the design's `core(Hom)` — the symmetric
-- completion of the directed reduction `Hom = ⟶*`.
--
--   * `_⟶_` / `_⟶ᵀ_` — β-reduction on terms and its congruence onto types
--     (through `El`/`Π`/`Σ`). `Hom = _⟶*_` is the directed identity type (as
--     in every prior rung); `Core t u = Hom t u × Hom u t` its groupoid core.
--   * `_≅_` / `_≅ᵀ_` — CONVERSION = the reflexive-symmetric-transitive closure
--     of reduction: the definitional equality a typechecker uses. `hom→≅` and
--     `core→≅` witness that it is exactly the symmetric completion of `Hom`,
--     i.e. `Id = core(Hom)` made operational (the relation NbE decides).
--   * `Ctx` / `_∋_∷_` / `_⊢_∷_` — typed contexts, variable typing, and the
--     TYPING JUDGMENT: `⊢var`, `⊢lam`, DEPENDENT `⊢app` (the codomain is
--     substituted, `app t u ∷ B[u]`), and the load-bearing `⊢conv`
--     (`Γ ⊢ t ∷ A → A ≅ᵀ B → Γ ⊢ t ∷ B`) — conversion entering typing.
--   * Concrete: `⊢id` (`◇ ⊢ λx.x ∷ Π base base`), a dependent-app derivation,
--     and `conv-El` — a term re-typed across a β-computation in its type, the
--     conversion rule doing real work.
--
-- Honest ceiling: this is a DECLARATIVE kernel — the typing/conversion rules,
-- with `Id = core(Hom)` as definitional equality, on the strict-substitution
-- dependent base. The metatheory (subject reduction, and DECIDING `≅ᵀ` by the
-- NbE engine — the "decided by NbE" half of the design) is the next slice; the
-- substitution machinery it needs is already proven in `NbEPDirDBPi`.
-- `--safe`, ZERO axioms.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.Base
module DirectedHoTT.Spec.Typing (𝒮 : Defs) (n : ℕ) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Scope using ( Cx; ε; _∙; Var; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTy; base; U; Π; Σ'; El; Hom; RTm; var; lam; app; pair; fst; snd; absurd; ordtr; ⌜base⌝; ⌜Π⌝; ⌜Σ⌝; ⌜Hom⌝; hrefl; tr; ap; Id; ⌜Id⌝; idrefl; jsub; Unit; Nat; unit; nzero; nsuc; natrec; extS; ⌜Nat⌝; ⌜Unit⌝; Ren; extR; Sub; subTy; subTm; renTy; renTm; subTy-subTy; subTy-cong; renTy-subTy; subTm-renTm; subTm-id; εwkTy; εwk-ren; εwk-sub; εwkTm; IMu; Desc; DIh; Fin; ⌜IMu⌝; ⌜Fin⌝; con; ielim; dι; dσ; dρ; dpay; dih; fzero; fsuc; fcase; fcase0; psplit; ref; Defs; _<ˢ_ )
open import DirectedHoTT.Spec.Variance
  using ( 𝔹; true; false; occTm; pw?; stkC?; stkA?; flat?; pwBody; pwShift
        ; NoNatC; nnc-base; nnc-Unit; nnc-Π; nnc-Σ; nnc-Hom; nnc-Id )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Bind using ( Tm )
open import DirectedHoTT.Spec.Syntax using ( KBSig; Srt; KCon; _,ᵃ_; ∎ᵃ )
open Srt
open KCon
open import DirectedHoTT.Spec.Rules
  using ( kcls; RIx; rules; tr-U; tr-Hom; module Judgment; ClM; Asg; []; _∷ᵃ_ )
open import DirectedHoTT.Spec.Reduction 𝒮 public

private
  variable
    Γ : Cx

------------------------------------------------------------------------
-- THE TYPING JUDGMENT — dependent `app`, and the conversion rule.
------------------------------------------------------------------------

-- TYPE FORMATION, mutual with term typing (2026-07-30, "option A").
--
-- WHY IT EXISTS. Without it the judgment derives terms at MEANINGLESS types:
-- `El (lam (var vz))` is a normal type whose code is neither a constructor nor
-- neutral, so it has no semantic counterpart, yet `⊢lam` would happily type
-- `λx.t ∷ Π (El (lam y)) B`. That makes a normalization theorem for `_⊢_∷_`
-- unprovable (`NbEPDirDBLR`; the counterexample is `SpikeSNK.¬⊩elLam`). Not an
-- inconsistency — a well-formedness defect, and this closes it.
--
-- ⚠ MINIMAL BY DESIGN: only `⊢lam` and `⊢pair` gain a premise. Everywhere else
-- the type is recovered from the subderivations by syntactic validity —
-- `⊢app`'s `Π A B` comes from the IH on the function and `⊢ty` is invertible at
-- `Π`, `⊢fst`/`⊢snd` likewise at `Σ'`, and `⊢⌜Π⌝`/`⊢⌜Σ⌝` conclude at `U`, which
-- is well-formed outright. Adding premises those rules do not need would cost
-- cascade for nothing.
-- ★ S10 (SPIKE-GENERIC-SYNTAX §7): the judgment IS the generic one, `J`,
--   over the kernel's rule signature (`Spec/Rules`).  Conversion is `_≅ᵀ_`
--   at terms (types have no classifier, so no conversion); `ref` is the one
--   PRIMITIVE rule, its classifier read from the definition signature.

-- `_≅ᴷ_` lives in `Spec/Reduction` (parameterised by `𝒮` alone): two
-- instances of this module at different bounds `n` share it, so a map
-- between their judgments is `JMap` (`Metatheory/SigMono`).

data Prim (G : Ctx) : (s : Srt) → Tm KBSig s ⌊ G ⌋ → ClM (kcls s) ⌊ G ⌋ → Set where
  -- the term index is CONSTRUCTOR-headed (`ref d`), so inversion at any
  -- other former refutes it by unification; the classifier, a computation,
  -- is an equation
  pref : ∀ {d A} → d <ˢ n → A ≡ εwkTy (Defs.type 𝒮 d) → Prim G tm (ref d) A

-- ONE application.  The term judgment IS `J`, under its notation: a
-- RENAMING, not a definition `Γ ⊢ t ∷ A = J Γ tm t A`, so every lemma's
-- target stays a datatype and Agda checks it against the expected type
-- first (`Spec/Rule`, at `J`).  The sort is read off `t`/`A`.
module Jdg = Judgment _≅ᴷ_ RIx rules Prim
open Jdg public hiding ( ⊢var; ⊢conv; J; []ᵖ; _∷ᵖ⁰_; _∷ᵖ¹_; _∷ᵖ²_; _∷ᵉ_; _∷ˢ_ )
-- the premise-list synonyms serve the views below only (they are `_,_`)
open Jdg using ( []ᵖ; _∷ᵖ⁰_; _∷ᵖ¹_; _∷ᵖ²_; _∷ᵉ_; _∷ˢ_ )
open Jdg public using () renaming ( J to infix 3 _⊢_∷_ )
open Jdg using ( J )

-- a type judgment has no classifier (`tt`).  `_⊢ty_` is notation for
-- reading; it is a FUNCTION, so not rigid (see `_⊢_∷_` above): the type
-- rules' intro forms below state their TARGETS with the datatype itself,
-- `Γ ⊢ T ∷ tt`, so their arguments are checked against the expected type.
-- (Dogfood's `⊢aAuxMot`, five rules deep: 24.3 GB through the alias,
-- 8.0 GB this way, against a 7.0 GB baseline.)
infix 3 _⊢ty_
_⊢ty_ : (Γ : Ctx) → RTy ⌊ Γ ⌋ → Set
Γ ⊢ty A = J Γ {ty} A tt

motCtx : (Γ : Ctx) → RTm ⌊ Γ ⌋ → RTm ⌊ Γ ⌋ → Ctx
motCtx Γ I D = (Γ ▹ El I) ▹ IMu (renTm vs I) (renTm vs D) (var vz)

------------------------------------------------------------------------
-- ★ THE RULES AS VIEWS (`ᵛ`), for INVERSION: each is `⊢node` at its rule,
--   its metavariables and premises in the rule's order (`Spec/Rules`), with
--   the intro form's implicits in the same order.
------------------------------------------------------------------------

pattern ⊢varᵛ {Γ} {x} {A} 𝒹0 = J.⊢var {G = Γ} {x = x} {A = A} 𝒹0
pattern ⊢convᵛ {Γ} {t} {A} {B} 𝒹0 𝒹1 = J.⊢conv {s = tm} {G = Γ} {t = t} {A = A} {B = B} 𝒹0 𝒹1
pattern ⊢refᵛ {Γ} {d} 𝒹0 = ⊢prim {G = Γ} (pref {d = d} 𝒹0 refl)
pattern ⊢lamᵛ {Γ} {A} {B} {t} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `lam} {xs = t ,ᵃ ∎ᵃ} (A ∷ᵃ B ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ¹ []ᵖ) refl
pattern ⊢appᵛ {Γ} {A} {B} {t} {u} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `app} {xs = t ,ᵃ u ,ᵃ ∎ᵃ} (A ∷ᵃ B ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢pairᵛ {Γ} {A} {B} {a} {b} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `pair} {xs = a ,ᵃ b ,ᵃ ∎ᵃ} (A ∷ᵃ B ∷ᵃ []) (𝒹0 ∷ᵖ¹ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢absurdᵛ {Γ} {c} {e} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `absurd} {xs = c ,ᵃ e ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢ordtrᵛ {Γ} {a} {t} {u} {p} {q} 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 =
  ⊢node {G = Γ} {c = `ordtr} {xs = a ,ᵃ t ,ᵃ u ,ᵃ p ,ᵃ q ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ 𝒹3 ∷ᵖ⁰ 𝒹4 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢fstᵛ {Γ} {A} {B} {p} 𝒹0 =
  ⊢node {G = Γ} {c = `fst} {xs = p ,ᵃ ∎ᵃ} (A ∷ᵃ B ∷ᵃ []) (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢sndᵛ {Γ} {A} {B} {p} 𝒹0 =
  ⊢node {G = Γ} {c = `snd} {xs = p ,ᵃ ∎ᵃ} (A ∷ᵃ B ∷ᵃ []) (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢⌜base⌝ᵛ {Γ}  =
  ⊢node {G = Γ} {c = `⌜base⌝} {xs = ∎ᵃ} [] []ᵖ refl
pattern ⊢⌜Π⌝ᵛ {Γ} {c} {d} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `⌜Π⌝} {xs = c ,ᵃ d ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ¹ []ᵖ) refl
pattern ⊢⌜Σ⌝ᵛ {Γ} {c} {d} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `⌜Σ⌝} {xs = c ,ᵃ d ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ¹ []ᵖ) refl
pattern ⊢⌜Hom⌝ᵛ {Γ} {c} {a} {b} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `⌜Hom⌝} {xs = c ,ᵃ a ,ᵃ b ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢hreflᵛ {Γ} {c} {t} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `hrefl} {xs = c ,ᵃ t ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢trUᵛ {Γ} {p} {e} {t} {u} 𝒹0 𝒹1 𝒹2 𝒹3 =
  ⊢node {G = Γ} {c = `tr} {xs = _ ,ᵃ p ,ᵃ e ,ᵃ ∎ᵃ} {r = tr-U} (t ∷ᵃ u ∷ᵃ []) (refl ∷ᵉ 𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ 𝒹3 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢trᵛ {Γ} {A} {c} {a} {p} {e} {t} {u} 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 𝒹6 𝒹7 𝒹8 𝒹9 =
  ⊢node {G = Γ} {c = `tr} {xs = _ ,ᵃ p ,ᵃ e ,ᵃ ∎ᵃ} {r = tr-Hom} (A ∷ᵃ c ∷ᵃ a ∷ᵃ t ∷ᵃ u ∷ᵃ []) (refl ∷ᵉ 𝒹0 ∷ᵖ¹ 𝒹1 ∷ᵖ¹ 𝒹2 ∷ᵖ¹ 𝒹3 ∷ˢ 𝒹4 ∷ˢ 𝒹5 ∷ˢ 𝒹6 ∷ᵖ⁰ 𝒹7 ∷ᵖ⁰ 𝒹8 ∷ᵖ⁰ 𝒹9 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢apᵛ {Γ} {cA} {cB} {b} {p} {t} {u} 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 𝒹6 =
  ⊢node {G = Γ} {c = `ap} {xs = cB ,ᵃ b ,ᵃ p ,ᵃ ∎ᵃ} (cA ∷ᵃ t ∷ᵃ u ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ˢ 𝒹2 ∷ᵖ⁰ 𝒹3 ∷ᵖ¹ 𝒹4 ∷ᵖ⁰ 𝒹5 ∷ᵖ⁰ 𝒹6 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢⌜Id⌝ᵛ {Γ} {c} {a} {b} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `⌜Id⌝} {xs = c ,ᵃ a ,ᵃ b ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢⌜Nat⌝ᵛ {Γ}  =
  ⊢node {G = Γ} {c = `⌜Nat⌝} {xs = ∎ᵃ} [] []ᵖ refl
pattern ⊢⌜IMu⌝ᵛ {Γ} {I} {D} {i} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `⌜IMu⌝} {xs = I ,ᵃ D ,ᵃ i ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢⌜Fin⌝ᵛ {Γ} {n} 𝒹0 =
  ⊢node {G = Γ} {c = `⌜Fin⌝} {xs = n ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢⌜Unit⌝ᵛ {Γ}  =
  ⊢node {G = Γ} {c = `⌜Unit⌝} {xs = ∎ᵃ} [] []ᵖ refl
pattern ⊢idreflᵛ {Γ} {c} {t} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `idrefl} {xs = c ,ᵃ t ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢jsubᵛ {Γ} {A} {d} {t} {u} {p} {e} 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 =
  ⊢node {G = Γ} {c = `jsub} {xs = d ,ᵃ p ,ᵃ e ,ᵃ ∎ᵃ} (A ∷ᵃ t ∷ᵃ u ∷ᵃ []) (𝒹0 ∷ᵖ¹ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ 𝒹3 ∷ᵖ⁰ 𝒹4 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢unitᵛ {Γ}  =
  ⊢node {G = Γ} {c = `unit} {xs = ∎ᵃ} [] []ᵖ refl
pattern ⊢nzeroᵛ {Γ}  =
  ⊢node {G = Γ} {c = `nzero} {xs = ∎ᵃ} [] []ᵖ refl
pattern ⊢nsucᵛ {Γ} {n} 𝒹0 =
  ⊢node {G = Γ} {c = `nsuc} {xs = n ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢natrecᵛ {Γ} {M} {z} {s} {n} 𝒹0 𝒹1 𝒹2 𝒹3 =
  ⊢node {G = Γ} {c = `natrec} {xs = z ,ᵃ s ,ᵃ n ,ᵃ ∎ᵃ} (M ∷ᵃ []) (𝒹0 ∷ᵖ¹ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ² 𝒹3 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢dιᵛ {Γ} {I} 𝒹0 =
  ⊢node {G = Γ} {c = `dι} {xs = ∎ᵃ} (I ∷ᵃ []) (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢dσᵛ {Γ} {I} {S} {f} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `dσ} {xs = S ,ᵃ f ,ᵃ ∎ᵃ} (I ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢dρᵛ {Γ} {I} {j} {C} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `dρ} {xs = j ,ᵃ C ,ᵃ ∎ᵃ} (I ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢dpayᵛ {Γ} {I} {D} {C} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `dpay} {xs = I ,ᵃ D ,ᵃ C ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢conᵛ {Γ} {I} {D} {i} {p} 𝒹0 𝒹1 𝒹2 𝒹3 =
  ⊢node {G = Γ} {c = `con} {xs = p ,ᵃ ∎ᵃ} (I ∷ᵃ D ∷ᵃ i ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ 𝒹3 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢dihᵛ {Γ} {I} {D} {M} {e} {C} {p} 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 =
  ⊢node {G = Γ} {c = `dih} {xs = D ,ᵃ e ,ᵃ C ,ᵃ p ,ᵃ ∎ᵃ} (I ∷ᵃ M ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ² 𝒹3 ∷ᵖ⁰ 𝒹4 ∷ᵖ⁰ 𝒹5 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢ielimᵛ {Γ} {I} {D} {M} {e} {i} {t} 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 =
  ⊢node {G = Γ} {c = `ielim} {xs = D ,ᵃ i ,ᵃ e ,ᵃ t ,ᵃ ∎ᵃ} (I ∷ᵃ M ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ² 𝒹3 ∷ᵖ⁰ 𝒹4 ∷ᵖ⁰ 𝒹5 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢fzeroᵛ {Γ} {n} 𝒹0 =
  ⊢node {G = Γ} {c = `fzero} {xs = ∎ᵃ} (n ∷ᵃ []) (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢fsucᵛ {Γ} {n} {t} 𝒹0 =
  ⊢node {G = Γ} {c = `fsuc} {xs = t ,ᵃ ∎ᵃ} (n ∷ᵃ []) (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢fcaseᵛ {Γ} {n} {P} {t} {a} {b} 𝒹0 𝒹1 𝒹2 𝒹3 =
  ⊢node {G = Γ} {c = `fcase} {xs = t ,ᵃ a ,ᵃ b ,ᵃ ∎ᵃ} (n ∷ᵃ P ∷ᵃ []) (𝒹0 ∷ᵖ¹ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ 𝒹3 ∷ᵖ¹ []ᵖ) refl
pattern ⊢fcase0ᵛ {Γ} {P} {t} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `fcase0} {xs = t ,ᵃ ∎ᵃ} (P ∷ᵃ []) (𝒹0 ∷ᵖ¹ 𝒹1 ∷ᵖ⁰ []ᵖ) refl
pattern ⊢psplitᵛ {Γ} {A} {B} {P} {q} {b} 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 =
  ⊢node {G = Γ} {c = `psplit} {xs = b ,ᵃ q ,ᵃ ∎ᵃ} (A ∷ᵃ B ∷ᵃ P ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ¹ 𝒹2 ∷ᵖ¹ 𝒹3 ∷ᵖ⁰ 𝒹4 ∷ᵖ² []ᵖ) refl
pattern ty-baseᵛ {Γ}  =
  ⊢node {G = Γ} {c = `base} {xs = ∎ᵃ} [] []ᵖ refl
pattern ty-Uᵛ {Γ}  =
  ⊢node {G = Γ} {c = `U} {xs = ∎ᵃ} [] []ᵖ refl
pattern ty-Πᵛ {Γ} {A} {B} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `Π} {xs = A ,ᵃ B ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ¹ []ᵖ) refl
pattern ty-Σᵛ {Γ} {A} {B} 𝒹0 𝒹1 =
  ⊢node {G = Γ} {c = `Σ'} {xs = A ,ᵃ B ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ¹ []ᵖ) refl
pattern ty-Elᵛ {Γ} {c} 𝒹0 =
  ⊢node {G = Γ} {c = `El} {xs = c ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ty-Idᵛ {Γ} {A} {t} {u} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `Id} {xs = A ,ᵃ t ,ᵃ u ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ty-Unitᵛ {Γ}  =
  ⊢node {G = Γ} {c = `Unit} {xs = ∎ᵃ} [] []ᵖ refl
pattern ty-Natᵛ {Γ}  =
  ⊢node {G = Γ} {c = `Nat} {xs = ∎ᵃ} [] []ᵖ refl
pattern ty-IMuᵛ {Γ} {I} {D} {i} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `IMu} {xs = I ,ᵃ D ,ᵃ i ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl
pattern ty-Descᵛ {Γ} {I} 𝒹0 =
  ⊢node {G = Γ} {c = `Desc} {xs = I ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ty-DIhᵛ {Γ} {I} {D} {M} {C} {p} 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 =
  ⊢node {G = Γ} {c = `DIh} {xs = D ,ᵃ M ,ᵃ C ,ᵃ p ,ᵃ ∎ᵃ} (I ∷ᵃ []) (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ² 𝒹3 ∷ᵖ⁰ 𝒹4 ∷ᵖ⁰ []ᵖ) refl
pattern ty-Finᵛ {Γ} {n} 𝒹0 =
  ⊢node {G = Γ} {c = `Fin} {xs = n ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ []ᵖ) refl
pattern ty-Homᵛ {Γ} {A} {t} {u} 𝒹0 𝒹1 𝒹2 =
  ⊢node {G = Γ} {c = `Hom} {xs = A ,ᵃ t ,ᵃ u ,ᵃ ∎ᵃ} [] (𝒹0 ∷ᵖ⁰ 𝒹1 ∷ᵖ⁰ 𝒹2 ∷ᵖ⁰ []ᵖ) refl

------------------------------------------------------------------------
-- ★ THE RULES, AS INTRODUCTION FORMS: each at the type the kernel states
--   it at, and each IS its rule (`⊢node`), by `refl` — the gate that keeps
--   this conventional statement and the rule data (`Spec/Rules`) in step.
--
--   Construction goes through these, never through a view: a view's
--   premises are checked in contexts that are the rule's READINGS, which
--   Agda does not reduce; a derivation built inline under them carries its
--   own term in its context (measured: `Lib/MonusLe` 37 GB → OOM).  Here the
--   premise types are literal.  `ᵛ` marks the VIEWS (above), for inversion.
------------------------------------------------------------------------
⊢var : ∀ {Γ x A} → Γ ∋ x ∷ A → Γ ⊢ var x ∷ A
⊢var 𝒹0 = ⊢varᵛ 𝒹0

⊢conv : ∀ {Γ t A B} → Γ ⊢ t ∷ A → A ≅ᵀ B → Γ ⊢ t ∷ B
⊢conv 𝒹0 𝒹1 = ⊢convᵛ 𝒹0 𝒹1

⊢ref : ∀ {Γ d} → d <ˢ n → Γ ⊢ ref d ∷ εwkTy (Defs.type 𝒮 d)
⊢ref 𝒹0 = ⊢refᵛ 𝒹0

⊢lam : ∀ {Γ A B t}   → Γ ⊢ty A → (Γ ▹ A) ⊢ t ∷ B → Γ ⊢ lam t ∷ Π A B
⊢lam 𝒹0 𝒹1 = ⊢lamᵛ 𝒹0 𝒹1

⊢app : ∀ {Γ A B t u} → Γ ⊢ t ∷ Π A B → Γ ⊢ u ∷ A →
                        Γ ⊢ app t u ∷ subTy (single u) B
⊢app 𝒹0 𝒹1 = ⊢appᵛ 𝒹0 𝒹1

⊢pair : ∀ {Γ A B a b} → (Γ ▹ A) ⊢ty B →
                        Γ ⊢ a ∷ A → Γ ⊢ b ∷ subTy (single a) B →
                        Γ ⊢ pair a b ∷ Σ' A B
⊢pair 𝒹0 𝒹1 𝒹2 = ⊢pairᵛ 𝒹0 𝒹1 𝒹2

⊢absurd : ∀ {Γ c e} → Γ ⊢ c ∷ U → Γ ⊢ e ∷ base → Γ ⊢ absurd c e ∷ El c
⊢absurd 𝒹0 𝒹1 = ⊢absurdᵛ 𝒹0 𝒹1

⊢ordtr : ∀ {Γ a t u p q} →
         Γ ⊢ a ∷ Nat → Γ ⊢ t ∷ Nat → Γ ⊢ u ∷ Nat →
         Γ ⊢ p ∷ Hom Nat a t → Γ ⊢ q ∷ Hom Nat t u →
         Γ ⊢ ordtr a t u p q ∷ Hom Nat a u
⊢ordtr 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 = ⊢ordtrᵛ 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4

⊢fst : ∀ {Γ A B p}   → Γ ⊢ p ∷ Σ' A B → Γ ⊢ fst p ∷ A
⊢fst 𝒹0 = ⊢fstᵛ 𝒹0

⊢snd : ∀ {Γ A B p}   → Γ ⊢ p ∷ Σ' A B →
                        Γ ⊢ snd p ∷ subTy (single (fst p)) B
⊢snd 𝒹0 = ⊢sndᵛ 𝒹0

⊢⌜base⌝ : ∀ {Γ}       → Γ ⊢ ⌜base⌝ ∷ U
⊢⌜base⌝ = ⊢⌜base⌝ᵛ

⊢⌜Π⌝ : ∀ {Γ c d}     → Γ ⊢ c ∷ U → (Γ ▹ El c) ⊢ d ∷ U → Γ ⊢ ⌜Π⌝ c d ∷ U
⊢⌜Π⌝ 𝒹0 𝒹1 = ⊢⌜Π⌝ᵛ 𝒹0 𝒹1

⊢⌜Σ⌝ : ∀ {Γ c d}     → Γ ⊢ c ∷ U → (Γ ▹ El c) ⊢ d ∷ U → Γ ⊢ ⌜Σ⌝ c d ∷ U
⊢⌜Σ⌝ 𝒹0 𝒹1 = ⊢⌜Σ⌝ᵛ 𝒹0 𝒹1

⊢⌜Hom⌝ : ∀ {Γ c a b}  → Γ ⊢ c ∷ U → Γ ⊢ a ∷ El c → Γ ⊢ b ∷ El c →
                        Γ ⊢ ⌜Hom⌝ c a b ∷ U
⊢⌜Hom⌝ 𝒹0 𝒹1 𝒹2 = ⊢⌜Hom⌝ᵛ 𝒹0 𝒹1 𝒹2

⊢hrefl : ∀ {Γ c t}    → Γ ⊢ c ∷ U → Γ ⊢ t ∷ El c →
                        Γ ⊢ hrefl c t ∷ Hom (El c) t t
⊢hrefl 𝒹0 𝒹1 = ⊢hreflᵛ 𝒹0 𝒹1

⊢trU : ∀ {Γ p e t u} →
        Γ ⊢ t ∷ U → Γ ⊢ u ∷ U →
        Γ ⊢ p ∷ Hom U t u → Γ ⊢ e ∷ El t →
        Γ ⊢ tr (var vz) p e ∷ El u
⊢trU 𝒹0 𝒹1 𝒹2 𝒹3 = ⊢trUᵛ 𝒹0 𝒹1 𝒹2 𝒹3

⊢tr : ∀ {Γ A c a p e t u} →
        (Γ ▹ A) ⊢ c ∷ U → (Γ ▹ A) ⊢ a ∷ El c →
        (Γ ▹ A) ⊢ var vz ∷ El c →
        NoNatC c →
        occTm vz c ≡ false → occTm vz a ≡ false →
        Γ ⊢ t ∷ A → Γ ⊢ u ∷ A →
        Γ ⊢ p ∷ Hom A t u →
        Γ ⊢ e ∷ El (subTm (single t) (⌜Hom⌝ c a (var vz))) →
        Γ ⊢ tr (⌜Hom⌝ c a (var vz)) p e
          ∷ El (subTm (single u) (⌜Hom⌝ c a (var vz)))
⊢tr 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 𝒹6 𝒹7 𝒹8 𝒹9 = ⊢trᵛ 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 𝒹6 𝒹7 𝒹8 𝒹9

⊢ap : ∀ {Γ cA cB b p t u} →
        Γ ⊢ cA ∷ U → flat? cA ≡ true →
        Γ ⊢ cB ∷ U →
        (Γ ▹ El cA) ⊢ b ∷ El (renTm vs cB) →
        Γ ⊢ t ∷ El cA → Γ ⊢ u ∷ El cA →
        Γ ⊢ p ∷ Hom (El cA) t u →
        Γ ⊢ ap cB b p ∷ Hom (El cB) (subTm (single t) b) (subTm (single u) b)
⊢ap 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 𝒹6 = ⊢apᵛ 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 𝒹6

⊢⌜Id⌝ : ∀ {Γ c a b}   → Γ ⊢ c ∷ U → Γ ⊢ a ∷ El c → Γ ⊢ b ∷ El c →
                        Γ ⊢ ⌜Id⌝ c a b ∷ U
⊢⌜Id⌝ 𝒹0 𝒹1 𝒹2 = ⊢⌜Id⌝ᵛ 𝒹0 𝒹1 𝒹2

⊢⌜Nat⌝ : ∀ {Γ} → Γ ⊢ ⌜Nat⌝ {⌊ Γ ⌋} ∷ U
⊢⌜Nat⌝ = ⊢⌜Nat⌝ᵛ

⊢⌜IMu⌝ : ∀ {Γ I D i} → Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → Γ ⊢ i ∷ El I → Γ ⊢ ⌜IMu⌝ I D i ∷ U
⊢⌜IMu⌝ 𝒹0 𝒹1 𝒹2 = ⊢⌜IMu⌝ᵛ 𝒹0 𝒹1 𝒹2

⊢⌜Fin⌝ : ∀ {Γ n} → Γ ⊢ n ∷ Nat → Γ ⊢ ⌜Fin⌝ n ∷ U
⊢⌜Fin⌝ 𝒹0 = ⊢⌜Fin⌝ᵛ 𝒹0

⊢⌜Unit⌝ : ∀ {Γ} → Γ ⊢ ⌜Unit⌝ {⌊ Γ ⌋} ∷ U
⊢⌜Unit⌝ = ⊢⌜Unit⌝ᵛ

⊢idrefl : ∀ {Γ c t}   → Γ ⊢ c ∷ U → Γ ⊢ t ∷ El c →
                        Γ ⊢ idrefl c t ∷ Id (El c) t t
⊢idrefl 𝒹0 𝒹1 = ⊢idreflᵛ 𝒹0 𝒹1

⊢jsub : ∀ {Γ A d t u p e} →
        (Γ ▹ A) ⊢ d ∷ U →
        Γ ⊢ t ∷ A → Γ ⊢ u ∷ A →
        Γ ⊢ p ∷ Id A t u →
        Γ ⊢ e ∷ El (subTm (single t) d) →
        Γ ⊢ jsub d p e ∷ El (subTm (single u) d)
⊢jsub 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 = ⊢jsubᵛ 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4

⊢unit : ∀ {Γ}     → Γ ⊢ unit ∷ Unit
⊢unit = ⊢unitᵛ

⊢nzero : ∀ {Γ}     → Γ ⊢ nzero ∷ Nat
⊢nzero = ⊢nzeroᵛ

⊢nsuc : ∀ {Γ n}   → Γ ⊢ n ∷ Nat → Γ ⊢ nsuc n ∷ Nat
⊢nsuc 𝒹0 = ⊢nsucᵛ 𝒹0

⊢natrec : ∀ {Γ M z s n} →
          (Γ ▹ Nat) ⊢ty M →
          Γ ⊢ z ∷ subTy (single nzero) M →
          ((Γ ▹ Nat) ▹ M) ⊢ s ∷ subTy nrs M →
          Γ ⊢ n ∷ Nat →
          Γ ⊢ natrec z s n ∷ subTy (single n) M
⊢natrec 𝒹0 𝒹1 𝒹2 𝒹3 = ⊢natrecᵛ 𝒹0 𝒹1 𝒹2 𝒹3

⊢dι : ∀ {Γ I} → Γ ⊢ I ∷ U → Γ ⊢ dι ∷ Desc I
⊢dι 𝒹0 = ⊢dιᵛ 𝒹0

⊢dσ : ∀ {Γ I S f} → Γ ⊢ I ∷ U → Γ ⊢ S ∷ U →
        Γ ⊢ f ∷ Π (El S) (Desc (renTm vs I)) → Γ ⊢ dσ S f ∷ Desc I
⊢dσ 𝒹0 𝒹1 𝒹2 = ⊢dσᵛ 𝒹0 𝒹1 𝒹2

⊢dρ : ∀ {Γ I j C} → Γ ⊢ I ∷ U → Γ ⊢ j ∷ El I → Γ ⊢ C ∷ Desc I → Γ ⊢ dρ j C ∷ Desc I
⊢dρ 𝒹0 𝒹1 𝒹2 = ⊢dρᵛ 𝒹0 𝒹1 𝒹2

⊢dpay : ∀ {Γ I D C} → Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → Γ ⊢ C ∷ Desc I →
        Γ ⊢ dpay I D C ∷ U
⊢dpay 𝒹0 𝒹1 𝒹2 = ⊢dpayᵛ 𝒹0 𝒹1 𝒹2

⊢con : ∀ {Γ I D i p} → Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → Γ ⊢ i ∷ El I →
        Γ ⊢ p ∷ El (dpay I D (app D i)) → Γ ⊢ con p ∷ IMu I D i
⊢con 𝒹0 𝒹1 𝒹2 𝒹3 = ⊢conᵛ 𝒹0 𝒹1 𝒹2 𝒹3

⊢dih : ∀ {Γ I D M e C p} →
        Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → motCtx Γ I D ⊢ty M → Γ ⊢ e ∷ MethTy I D M →
        Γ ⊢ C ∷ Desc I → Γ ⊢ p ∷ El (dpay I D C) →
        Γ ⊢ dih D e C p ∷ DIh D M C p
⊢dih 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 = ⊢dihᵛ 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5

⊢ielim : ∀ {Γ I D M e i t} →
         Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → motCtx Γ I D ⊢ty M → Γ ⊢ e ∷ MethTy I D M →
         Γ ⊢ i ∷ El I → Γ ⊢ t ∷ IMu I D i →
         Γ ⊢ ielim D i e t ∷ iinst i t M
⊢ielim 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5 = ⊢ielimᵛ 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 𝒹5

⊢fzero : ∀ {Γ n} → Γ ⊢ n ∷ Nat → Γ ⊢ fzero ∷ Fin (nsuc n)
⊢fzero 𝒹0 = ⊢fzeroᵛ 𝒹0

⊢fsuc : ∀ {Γ n t} → Γ ⊢ t ∷ Fin n → Γ ⊢ fsuc t ∷ Fin (nsuc n)
⊢fsuc 𝒹0 = ⊢fsucᵛ 𝒹0

⊢fcase : ∀ {Γ n P t a b} →
          (Γ ▹ Fin (nsuc n)) ⊢ty P → Γ ⊢ t ∷ Fin (nsuc n) →
          Γ ⊢ a ∷ subTy (single fzero) P → (Γ ▹ Fin n) ⊢ b ∷ subTy fsucS P →
          Γ ⊢ fcase t a b ∷ subTy (single t) P
⊢fcase 𝒹0 𝒹1 𝒹2 𝒹3 = ⊢fcaseᵛ 𝒹0 𝒹1 𝒹2 𝒹3

⊢fcase0 : ∀ {Γ P t} → (Γ ▹ Fin nzero) ⊢ty P → Γ ⊢ t ∷ Fin nzero →
          Γ ⊢ fcase0 t ∷ subTy (single t) P
⊢fcase0 𝒹0 𝒹1 = ⊢fcase0ᵛ 𝒹0 𝒹1

⊢psplit : ∀ {Γ A B P q b} →
          Γ ⊢ty A → (Γ ▹ A) ⊢ty B → (Γ ▹ Σ' A B) ⊢ty P → Γ ⊢ q ∷ Σ' A B →
          ((Γ ▹ A) ▹ B) ⊢ b ∷ subTy pairS P →
          Γ ⊢ psplit b q ∷ subTy (single q) P
⊢psplit 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 = ⊢psplitᵛ 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4

ty-base : ∀ {Γ}     → Γ ⊢ base ∷ tt
ty-base = ty-baseᵛ

ty-U : ∀ {Γ}     → Γ ⊢ U ∷ tt
ty-U = ty-Uᵛ

ty-Π : ∀ {Γ A B} → Γ ⊢ty A → (Γ ▹ A) ⊢ty B → Γ ⊢ Π A B ∷ tt
ty-Π 𝒹0 𝒹1 = ty-Πᵛ 𝒹0 𝒹1

ty-Σ : ∀ {Γ A B} → Γ ⊢ty A → (Γ ▹ A) ⊢ty B → Γ ⊢ Σ' A B ∷ tt
ty-Σ 𝒹0 𝒹1 = ty-Σᵛ 𝒹0 𝒹1

ty-El : ∀ {Γ c}   → Γ ⊢ c ∷ U → Γ ⊢ El c ∷ tt
ty-El 𝒹0 = ty-Elᵛ 𝒹0

ty-Id : ∀ {Γ A t u} → Γ ⊢ty A → Γ ⊢ t ∷ A → Γ ⊢ u ∷ A → Γ ⊢ Id A t u ∷ tt
ty-Id 𝒹0 𝒹1 𝒹2 = ty-Idᵛ 𝒹0 𝒹1 𝒹2

ty-Unit : ∀ {Γ}     → Γ ⊢ Unit ∷ tt
ty-Unit = ty-Unitᵛ

ty-Nat : ∀ {Γ}     → Γ ⊢ Nat ∷ tt
ty-Nat = ty-Natᵛ

ty-IMu : ∀ {Γ I D i} → Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → Γ ⊢ i ∷ El I → Γ ⊢ IMu I D i ∷ tt
ty-IMu 𝒹0 𝒹1 𝒹2 = ty-IMuᵛ 𝒹0 𝒹1 𝒹2

ty-Desc : ∀ {Γ I} → Γ ⊢ I ∷ U → Γ ⊢ Desc I ∷ tt
ty-Desc 𝒹0 = ty-Descᵛ 𝒹0

ty-DIh : ∀ {Γ I D M C p} →
          Γ ⊢ I ∷ U → Γ ⊢ D ∷ DescF I → motCtx Γ I D ⊢ty M → Γ ⊢ C ∷ Desc I →
          Γ ⊢ p ∷ El (dpay I D C) → Γ ⊢ DIh D M C p ∷ tt
ty-DIh 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4 = ty-DIhᵛ 𝒹0 𝒹1 𝒹2 𝒹3 𝒹4

ty-Fin : ∀ {Γ n} → Γ ⊢ n ∷ Nat → Γ ⊢ Fin n ∷ tt
ty-Fin 𝒹0 = ty-Finᵛ 𝒹0

ty-Hom : ∀ {Γ A t u} → Γ ⊢ty A → Γ ⊢ t ∷ A → Γ ⊢ u ∷ A → Γ ⊢ Hom A t u ∷ tt
ty-Hom 𝒹0 𝒹1 𝒹2 = ty-Homᵛ 𝒹0 𝒹1 𝒹2

-- CONTEXT well-formedness. Needed because `⊢var`'s type comes from a lookup:
-- syntactic validity at `⊢var` is exactly "a lookup in a well-formed context
-- yields a well-formed type", and `⊢lam` maintains it via its new premise.
infix 3 ⊢ctx_
data ⊢ctx_ : Ctx → Set where
  c-◇ : ⊢ctx ◇
  c-▹ : ∀ {Γ A} → ⊢ctx Γ → Γ ⊢ty A → ⊢ctx (Γ ▹ A)

------------------------------------------------------------------------
-- Concrete derivations — the kernel is non-vacuous.
------------------------------------------------------------------------

-- The identity function: `◇ ⊢ λx.x ∷ Π base base`.
⊢id : ◇ ⊢ lam (var vz) ∷ Π base base
⊢id = ⊢lam ty-base (⊢var here)

-- A dependent-`app` derivation: `(◇ ▹ base) ⊢ (λx.x) y ∷ base`.
⊢appex : (◇ ▹ base) ⊢ app (lam (var vz)) (var vz) ∷ base
⊢appex = ⊢app (⊢lam ty-base (⊢var here)) (⊢var here)

-- β-reduction is directed `Hom`, and reduction ⊆ conversion. The redex
-- `(λx.x) y` reduces to `y`, and the two are convertible.
βex : app (lam (var vz)) (var vz) ⟶ var (vz {ε})
βex = β (var vz) (var vz)

conv-βex : app (lam (var vz)) (var vz) ≅ var (vz {ε})
conv-βex = hom→≅ (step βex done)

-- THE CONVERSION RULE AT WORK: a term whose type contains a β-redex may be
-- re-typed at the reduct — definitional equality (core(Hom)) identifying types
-- that differ by a computation. This is exactly why dependent typing needs
-- `Id = core(Hom)` in the conversion rule.
conv-El : ∀ {Γ t u u'} → Γ ⊢ t ∷ El u → u ⟶ u' → Γ ⊢ t ∷ El u'
conv-El d r = ⊢conv d (credᵀ (ξ-El r))

------------------------------------------------------------------------
-- W2 non-vacuity: `Hom` COMPUTES, and has real inhabitants.
------------------------------------------------------------------------

-- The identity path at `⌜base⌝` in the universe: `Hom U ⌜base⌝ ⌜base⌝`
-- unfolds to `Π (El ⌜base⌝) (El ⌜base⌝)`, and the identity function inhabits
-- it — a directed path derived by COMPUTATION, not by a `refl` primitive.
⊢hom-id : ◇ ⊢ lam (var vz) ∷ Hom U ⌜base⌝ ⌜base⌝
⊢hom-id =
  ⊢conv (⊢lam (ty-El ⊢⌜base⌝) (⊢var here))
        (csymᵀ (credᵀ (Hom-U ⌜base⌝ ⌜base⌝)))

-- ★ A path between DEFINITIONALLY DISTINCT codes — `SpikeHom`'s fee-is-real
-- pair, internalized.  `⌜base⌝` and `⌜Π⌝ ⌜base⌝ ⌜base⌝` are not convertible,
-- yet `Hom U` between them is INHABITED: the constant-function map
-- `λx.λy.x`.  This is exactly what option (a) bought — `Hom` with
-- inhabitants where `⟶*` has none.
⊢hom-across : ◇ ⊢ lam (lam (var (vs vz)))
                ∷ Hom U ⌜base⌝ (⌜Π⌝ ⌜base⌝ ⌜base⌝)
⊢hom-across =
  ⊢conv (⊢lam (ty-El ⊢⌜base⌝)
              (⊢conv (⊢lam (ty-El ⊢⌜base⌝) (⊢var (there here)))
                     (csymᵀ (credᵀ (El-⌜Π⌝ ⌜base⌝ ⌜base⌝)))))
        (csymᵀ (credᵀ (Hom-U ⌜base⌝ (⌜Π⌝ ⌜base⌝ ⌜base⌝))))


------------------------------------------------------------------------
-- ★ THE SIGNATURE'S ENTRIES ARE TYPED (PLAN-REF, D501) — the hypothesis
--   δ needs: subject reduction unfolds `ref d` to its body, which must be
--   typed at the reference's declared type.  Stated at THIS judgement's
--   names; `Metatheory/Signature` derives it from the telescope's
--   context formation (each entry typed in its prefix).
------------------------------------------------------------------------

-- an entry: its declared type is well-formed (context formation, as
--   `c-▹`), and its body inhabits it
record EntryOK (d : ℕ) : Set where
  constructor entryOK
  field
    okTy   : ◇ ⊢ty Defs.type 𝒮 d
    okBody : ◇ ⊢ Defs.body 𝒮 d ∷ Defs.type 𝒮 d
open EntryOK public

EntriesOK : Set
EntriesOK = ∀ {d} → d <ˢ n → EntryOK d
