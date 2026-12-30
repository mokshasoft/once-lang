-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ THE TYPING JUDGEMENTS ARE FAITHFUL (PLAN-FAITHFUL
-- F5, `⊢ty`/`⊢`): every Spec derivation maps to a Knot inhabitant AT THE
-- QUOTED JUDGEMENT.
--
--     enTy : Γ ⊢tyᴺ A  → Θ ⊢ _ ∷ IMu JT (D⊢ (tN 𝓃)) (tyIx (dep Γ) ⌜Γ⌝ ⌜A⌝)
--     enTm : Γ ⊢ᴺ t ∷ A → Θ ⊢ _ ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx (dep Γ) ⌜Γ⌝ ⌜t⌝ ⌜A⌝)
--
-- ★ STAGE d4 (SPIKE-GENERIC-SYNTAX §7.4): ONCE, by the judgment's four
-- constructors and the premise kinds — no clause per rule.  A rule's
-- derivation `⊢node θ ps e` is `RuleEncode.conRule`: its metavariables'
-- quotations, then premise by premise (mirroring `RuleDecode`)
--
--   a judgment   the induction, its quoted index converted back to the
--                row's (`premConv`, by `read-agree'`)
--   an equation  `idrefl` at the quotation both sides reduce to
--   a side       the Knot predicate's encoder (`PredsAgree`)
--   (term) the conclusion, an equation at the classifier
--
-- Not rules: the variable (its lookup, `LookupAgree`), the reference
-- (`⊢ref`, by `εwk-agree-ty`) and conversion (per subject head:
-- `convAt`, by the table's view `rowAtV`).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Examples.Knot.CoreO using ( KcO; toKc )
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
module DirectedHoTT.Examples.Knot.TypingAgree (𝒮 : Defs) (wf : WfK 𝒮) (core : KcO ⊑ᴰ 𝒮) (𝓃 : ℕ) where

open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst; Σ; _,_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open G using ( _⋯_; ⟨⟩; _,ᶠ_ )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
-- ★ the ENCODED judgement is the one at the bound 𝓃 (PLAN-REF K4); the
--   ambient typing of Knot terms stays at the signature's size
import DirectedHoTT.Spec.Typing 𝒮 𝓃 as ᴺ
open ᴺ using () renaming ( _⊢_∷_ to _⊢ᴺ_∷_; _⊢ty_ to _⊢tyᴺ_ )
open ᴺ.Jdg using () renaming ( Prems to Premsᴺ; J to Jᴺ )
open import DirectedHoTT.Spec.Rules
  using ( Meta; mt; mn; _∋ᴹ_; here; there; Ex; Prem; prem; cond; Cond; Holds; _≐_; side; rel; no-Nat; flat; stkA; stkC; rules; metas; prems; concl
        ; ClE; ClM; kcls; Asg; []; _∷ᵃ_; _∷ₙ_; asgF; _++ᵃ_; ⟪_⟫; ⟪_⟫ᶜ; KSide; sideS; sideK; ⟦_⟧ˢ
        ; KRel; pwBodyOf; relS; relK₁; relK₂; ⟦_⟧ʳ )
  renaming ( _▸_ to _▸ʳ_; ◇ to ◇ʳ )
open import DirectedHoTT.Spec.Reduction 𝒮 using ( βfst; βsnd )
open import DirectedHoTT.Metatheory.RedCong 𝒮
  using ( red→≅ᵀ; stepᵀ; ⟶ᵀ*-trans; ⟶ᵀ*-Idˡ; ⟶ᵀ*-Idʳ; ⟶ᵀ*-IMu; ⟶*-trans; ⟶*-pairˡ; ⟶*-pairʳ; ⟶*-natrecᶻ; ⟶*-appˡ; ⟶*-appʳ; ⟶*-fst; ⟶*-snd )
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢-cast )
open import DirectedHoTT.Spec.Variance using ( pwBody )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( SI; SD; nsucs; ⊢nsucs; nthG-ok; nthSh-ok )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( PayV )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( tag; _,ₚ_ )
open import DirectedHoTT.Lib.NatNum 𝒮 (Defs.size 𝒮) using ( num )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( K; KSig; KOK )
open import DirectedHoTT.Examples.Knot.Terms 𝒮 wf
open import DirectedHoTT.Examples.Knot.Quote 𝒮 wf using ( quoteᴷᶠ; ⊢quoteᴷᶠ )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( quoteCtx; ⊢quoteCtx; ⌜Ty⌝; ⊢⌜Ty⌝ )
open import DirectedHoTT.Examples.Knot.Lookup 𝒮 wf using ( toTy )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( JT; tyIx; tmIx; ixJ; CTat; ⊢cTy; ⊢cTm; ⊢payK )
open import DirectedHoTT.Examples.Knot.Judge 𝒮 wf (toKc core) using ( D⊢ )
open import DirectedHoTT.Examples.Knot.Conv 𝒮 wf (toKc core) using ( El-⌜≅ᵀ⌝; module ≅ᵀF; ⌜≅ᵀ⌝ )
open import DirectedHoTT.Examples.Knot.QSig 𝒮 wf using ( sigT )
open import DirectedHoTT.Examples.Knot.QuoteSig 𝒮 wf using ( q𝒮; tN; ⊢tN; ⊢belowT; typesQ-at )
open import DirectedHoTT.Examples.Knot.Unquote 𝒮 wf using ( quoteℕ-num )
open import DirectedHoTT.Examples.Knot.Preds 𝒮 wf (toKc core) using ( El-⌜NNC⌝; El-⌜Flat⌝ )
open import DirectedHoTT.Examples.Knot.OpAgree 𝒮 wf using ( εwk-agree-ty )
open import DirectedHoTT.Examples.Knot.PredsAgree 𝒮 wf (toKc core) using ( ⊢nncC; ⊢flatC; ⊢stkAC; ⊢stkCC )
open import DirectedHoTT.Examples.Knot.Pw 𝒮 wf (toKc core) using ( KPw )
open import DirectedHoTT.Examples.Knot.PwAgree 𝒮 wf (toKc core) using ( ⊢pwC )
open import DirectedHoTT.Examples.Knot.LookupAgree 𝒮 wf using ( enLk )
open import DirectedHoTT.Examples.Knot.JudgeConv 𝒮 wf (toKc core) using ( El-⌜∋⌝ )
open import DirectedHoTT.Examples.Knot.ConvAgree 𝒮 wf (toKc core) using ( enConvT )
open import DirectedHoTT.Examples.Knot.RefCon 𝒮 wf (toKc core) using ( con⊢ref; conv⊢ref )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix; kshape; KPos; kpos; kg )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( OAsg; OAsg⊢; ⟪_⟫ᴷ; ltK )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf (toKc core) using ( ⌜S⌝; ⊢⌜S⌝; toS; condCode )
open import DirectedHoTT.Examples.Knot.RuleCon 𝒮 wf (toKc core) using ( PremsK )
open import DirectedHoTT.Examples.Knot.RuleAgree 𝒮 wf using ( QRed; read-agree' )
open import DirectedHoTT.Examples.Knot.RuleDecode 𝒮 wf (toKc core) 𝓃
  using ( ixS; quoteCl; qη; qη-red; fields-red; premAgree; KSideT; sideAgree; KRelT; relAgree )
open import DirectedHoTT.Examples.Knot.JudgeRows 𝒮 wf (toKc core) using ( RowAt; at-ref; at-rule; rowAtV )
open import DirectedHoTT.Examples.Knot.RuleEncode 𝒮 wf (toKc core) using ( conRule; convCon; con⊢var; conv⊢var )

------------------------------------------------------------------------
-- 1. Pieces, at any context
------------------------------------------------------------------------

private
  module _ {Θ : Ctx} where
    tmA : {j g t A A' : RTm ⌊ Θ ⌋} → A ⟶* A' → IMu JT (D⊢ (tN 𝓃)) (tmIx j g t A) ≅ᵀ IMu JT (D⊢ (tN 𝓃)) (tmIx j g t A')
    tmA R = red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-pairʳ (⟶*-pairʳ R))))

    -- `idrefl` at a common reduct
    idAgree : {c a b x : RTm ⌊ Θ ⌋} → Θ ⊢ c ∷ U → Θ ⊢ x ∷ El c → a ⟶* x → b ⟶* x → Θ ⊢ idrefl c x ∷ El (⌜Id⌝ c a b)
    idAgree dc dx ra rb =
      ⊢conv (⊢idrefl dc dx) (csymᵀ (red→≅ᵀ (stepᵀ (El-⌜Id⌝ _ _ _) (⟶ᵀ*-trans (⟶ᵀ*-Idˡ ra) (⟶ᵀ*-Idʳ rb)))))

    -- a quotation at depth `|Γ| + b`, as an object syntax code
    toSq : (s : Srt) {Γ : Cx} {b : ℕ} (t : G.Tm KBSig s (Γ ⋯ b)) → Θ ⊢ quoteᴷ t ∷ El (⌜S⌝ s (nsucs b (dep Γ)))
    toSq s {Γ} {b} t = toS s (⊢-cast (cong (K (srtK s)) (dep-⋯ Γ b)) (⊢quoteᴷ t))

    -- the metavariables' quotations are typed
    dqη : ∀ {Γ : Cx} {ms} (θ : Asg Γ ms) → OAsg⊢ Θ (dep Γ) (qη θ)
    dqη {Γ} (_∷ᵃ_ {b = b} t θ) here = ⊢-cast (cong (K (srtK _)) (dep-⋯ Γ b)) (⊢quoteᴷ t)
    dqη (n ∷ₙ θ) here      = ⊢quoteℕ n
    dqη (t ∷ᵃ θ) (there x) = dqη θ x
    dqη (n ∷ₙ θ) (there x) = dqη θ x

    -- the conclusion's convoy, and the node's payload
    dcl : (Γ : Ctx) (s : Srt) (Cl : ClM (kcls s) ⌊ Γ ⌋) →
          Θ ⊢ pair (quoteCtx Γ) (quoteCl (kcls s) Cl) ∷ El (CTat ((tag (srtK s)) ,ₚ dep ⌊ Γ ⌋))
    dcl Γ ty Cl = ⊢cTy (⊢dep' ⌊ Γ ⌋) (⊢quoteCtx Γ)
    dcl Γ tm Cl = ⊢cTm (⊢dep' ⌊ Γ ⌋) (⊢quoteCtx Γ) (⊢quoteᴷ Cl)

    dpQ : ∀ {s} (Γ : Cx) (c : KCon s) (xs : G.⟦_⟧ KBSig (kfields c) Γ) →
          Θ ⊢ quoteᴷᶠ (kfields c) xs ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ dep Γ) (SI 2) (SD KSig)
    dpQ {s} Γ c xs = ⊢payK (ltK s) (nthSh-ok (nthG-ok KOK (kg s)) (KPos.pos (kpos c))) (⊢dep' Γ) (⊢quoteᴷᶠ (kfields c) xs)

    -- the row's index IS the quoted judgement's
    ixQ : (s : Srt) {Γ : Cx} (Cl : ClM (kcls s) Γ) {j g t : RTm ⌊ Θ ⌋} →
          ixJ ((tag (srtK s)) ,ₚ j) t (pair g (quoteCl (kcls s) Cl)) ≡ ixS s j g t (quoteCl (kcls s) Cl)
    ixQ ty Cl = refl
    ixQ tm Cl = refl

    -- a side premise's witness, as the predicate's Knot term
    ⊢sideC : (p : KSide) {Γ : Cx} (c : G.Tm KBSig (sideS p) (Γ ⋯ sideK p)) → ⟦ p ⟧ˢ c →
             Σ (RTm ⌊ Θ ⌋) (λ k → Θ ⊢ k ∷ KSideT p (dep (Γ ⋯ sideK p)) (quoteᴷ c))
    ⊢sideC no-Nat c w = _ , ⊢nncC w
    ⊢sideC flat   c w = _ , ⊢flatC c w
    ⊢sideC stkA   c w = _ , ⊢stkAC c w
    ⊢sideC stkC   c w = _ , ⊢stkCC c w

    -- a relation premise's witness: the graph's Knot term (`u` is the
    -- function's value, matched, not transported)
    ⊢relC : (r : KRel) {Γ : Cx} (t : G.Tm KBSig (relS r) (Γ ⋯ relK₁ r)) (u : G.Tm KBSig (relS r) (Γ ⋯ relK₂ r)) →
            ⟦ r ⟧ʳ t u → Σ (RTm ⌊ Θ ⌋) (λ k → Θ ⊢ k ∷ KRelT r (dep Γ) (quoteᴷ t) (quoteᴷ u))
    ⊢relC (pwBodyOf k) {Γ} t _ (w , refl) =
      _ , ⊢-cast (cong (λ d → KPw d (quoteᴷ t) (quoteᴷ (pwBody t))) (dep-⋯ Γ k)) (⊢pwC t w)

    -- ★ a condition's witness, at its code (no recursion: kept out of
    --   the encoder's block)
    enCond : ∀ {Ψ} {Γ : Cx} (c : Cond Ψ) (θS : Asg Γ Ψ) {θK : OAsg Ψ ⌊ Θ ⌋} → QRed θK θS → Holds c θS →
             Σ (RTm ⌊ Θ ⌋) (λ w → Θ ⊢ w ∷ El (condCode c (dep Γ) θK))
    enCond {Γ = Γ} (_≐_ {s'} {k} e₁ e₂) θS {θK} h q =
      _ , idAgree (⊢⌜S⌝ s' (⊢nsucs k (⊢dep' Γ))) (toSq s' {Γ} {k} (⟪ e₁ ⟫ θS)) (read-agree' e₁ θS h)
                  (subst (λ z → ⟪ e₂ ⟫ᴷ (dep Γ) θK ⟶* quoteᴷ z) (sym q) (read-agree' e₂ θS h))
    enCond (side p e) θS h w = _ , ⊢conv (Σ.snd (⊢sideC p (⟪ e ⟫ θS) w)) (csymᵀ (sideAgree p e θS h))
    enCond (rel r e₁ e₂) θS h w =
      _ , ⊢conv (Σ.snd (⊢relC r (⟪ e₁ ⟫ θS) (⟪ e₂ ⟫ θS) w)) (csymᵀ (relAgree r e₁ e₂ θS h))

------------------------------------------------------------------------
-- 2. The maps
------------------------------------------------------------------------

KJ : (Γ : Ctx) (s : Srt) → G.Tm KBSig s ⌊ Γ ⌋ → ClM (kcls s) ⌊ Γ ⌋ → (Θ : Ctx) → Set
KJ Γ s t C Θ = Σ (RTm ⌊ Θ ⌋) (λ k → Θ ⊢ k ∷ IMu JT (D⊢ (tN 𝓃)) (ixS s (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteᴷ t) (quoteCl (kcls s) C)))

KTy : (Γ : Ctx) → RTy ⌊ Γ ⌋ → (Θ : Ctx) → Set
KTy Γ A Θ = KJ Γ ty A tt Θ

KTm : (Γ : Ctx) → RTm ⌊ Γ ⌋ → RTy ⌊ Γ ⌋ → (Θ : Ctx) → Set
KTm Γ t A Θ = KJ Γ tm t A Θ

-- conversion, per subject head (the table's view at a former)
convAt : (Γ : Ctx) (t : RTm ⌊ Γ ⌋) {Θ : Ctx} {A B d e : RTm ⌊ Θ ⌋} →
         Θ ⊢ A ∷ K 0 (dep ⌊ Γ ⌋) → Θ ⊢ B ∷ K 0 (dep ⌊ Γ ⌋) →
         Θ ⊢ d ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteTm t) A) →
         Θ ⊢ e ∷ El (⌜≅ᵀ⌝ (sigT (tN 𝓃)) (dep ⌊ Γ ⌋) A B) →
         Σ (RTm ⌊ Θ ⌋) (λ k → Θ ⊢ k ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteTm t) B))
convNode : (Γ : Ctx) (c : KCon tm) → RowAt c → (xs : G.⟦_⟧ KBSig (kfields c) ⌊ Γ ⌋) → {Θ : Ctx} {A B d e : RTm ⌊ Θ ⌋} →
           Θ ⊢ A ∷ K 0 (dep ⌊ Γ ⌋) → Θ ⊢ B ∷ K 0 (dep ⌊ Γ ⌋) →
           Θ ⊢ d ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteᴷ (G.node c xs)) A) →
           Θ ⊢ e ∷ El (⌜≅ᵀ⌝ (sigT (tN 𝓃)) (dep ⌊ Γ ⌋) A B) →
           Σ (RTm ⌊ Θ ⌋) (λ k → Θ ⊢ k ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteᴷ (G.node c xs)) B))

convAt Γ (G.var x)     dA dB dd de = _ , conv⊢var (⊢tN 𝓃) (⊢dep' ⌊ Γ ⌋) (⊢quoteCtx Γ) (⊢quoteVar x) dA dB dd de
convAt Γ (G.node c xs) dA dB dd de = convNode Γ c (rowAtV c) xs dA dB dd de

convNode Γ _ at-ref (n ,ᶠ ⟨⟩) dA dB dd de =
  _ , conv⊢ref (⊢tN 𝓃) (⊢dep' ⌊ Γ ⌋) (⊢quoteCtx Γ) (⊢quoteℕ n) dA dB dd de
convNode Γ c (at-rule e) xs dA dB dd de′ =
  _ , convCon (⊢tN 𝓃) (⊢dep' ⌊ Γ ⌋) c e (dpQ ⌊ Γ ⌋ c xs) (⊢quoteCtx Γ) (⊢quoteᴷ (G.node c xs)) dA dB dd de′

enJ : ∀ {Γ s t C} → Jᴺ Γ {s} t C → {Θ : Ctx} → KJ Γ s t C Θ
enP : ∀ {Γ Ψ} (qs : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) (Cl : ClM o ⌊ Γ ⌋) (θS : Asg ⌊ Γ ⌋ Ψ) →
      Premsᴺ Γ qs θS → Cl ≡ ⟪ o ⟫ᶜ C θS → {Θ : Ctx} {θK : OAsg Ψ ⌊ Θ ⌋} → QRed θK θS →
      PremsK (D⊢ (tN 𝓃)) qs o C (dep ⌊ Γ ⌋) (fst (pair (quoteCtx Γ) (quoteCl o Cl))) (snd (pair (quoteCtx Γ) (quoteCl o Cl))) θK

enJ {Γ} (ᴺ.⊢varᵛ {x = x} {A} d) =
  _ , con⊢var (⊢tN 𝓃) (⊢dep' ⌊ Γ ⌋) (⊢quoteCtx Γ) (⊢quoteTy A) (⊢quoteVar x) (⊢conv (Σ.snd (enLk d)) (csymᵀ (credᵀ El-⌜∋⌝)))
enJ {Γ} (ᴺ.⊢convᵛ {t = t} {A} {B} d c) =
  convAt Γ t (⊢quoteTy A) (⊢quoteTy B) (Σ.snd (enJ d))
         (⊢conv (Σ.snd (enConvT c)) (csymᵀ (ctrnᵀ El-⌜≅ᵀ⌝ (red→≅ᵀ (≅ᵀF.KF-⟶ᵀ* (step (βfst q𝒮 (num 𝓃)) done))))))
enJ (ᴺ.Jdg.⊢conv {s = ty} d ())
-- ★ PLAN-REF K4: the side condition computed (`⊢belowT`), the declared
--   type looked up in the quoted signature (`typesQ-at`)
enJ {Γ} (ᴺ.⊢refᵛ {d = n} lt) =
  _ , ⊢conv (con⊢ref (⊢tN 𝓃) (⊢dep' ⌊ Γ ⌋) (⊢quoteCtx Γ) (⊢quoteℕ n) (⊢belowT 𝓃 lt))
            (tmA (⟶*-trans (⟶*-natrecᶻ (⟶*-trans (⟶*-appˡ (⟶*-fst (⟶*-snd (step (βfst q𝒮 (num 𝓃)) done))))
                                         (⟶*-trans (⟶*-appʳ (subst (λ z → quoteℕ n ⟶* z) (quoteℕ-num n) done))
                                                   (typesQ-at 𝒮 n))))
                           (εwk-agree-ty ⌊ Γ ⌋ (Defs.type 𝒮 n))))
-- ★ every rule, once
enJ {Γ} {s} (ᴺ.Jdg.⊢node {c = c} {xs} {Cl} {r} θ ps eC) =
  _ , ⊢-cast (cong (IMu JT (D⊢ (tN 𝓃))) (ixQ s Cl))
        (conRule (⊢tN 𝓃) (⊢dep' ⌊ Γ ⌋) c r (dpQ ⌊ Γ ⌋ c xs) (dcl Γ s Cl) (⊢quoteᴷ (G.node c xs)) (qη θ) (dqη θ)
           (enP (prems (rules c r)) (kcls s) (concl (rules c r)) Cl (asgF (kfields c) xs ++ᵃ θ) ps eC
                (fields-red (kfields c) xs θ (qη-red θ) done)))

enP [] nothing  C Cl θS _ eC h = tt
enP {Γ} [] (just s) C _ θS _ refl {θK = θK} h =
  _ , idAgree (⊢⌜S⌝ s (⊢dep' ⌊ Γ ⌋)) (toS s (⊢quoteᴷ (⟪ C ⟫ θS))) (step (βsnd _ _) done) (read-agree' C θS h)
-- a judgment premise: the subderivation, at the index, which agrees
-- (`premAgree`); the tower is only in the patterns (the Spec's `Small`)
enP (prem 0 ◇ʳ s' e A ∷ qs) s C Cl θS (d , ps) eC h =
  (_ , ⊢conv (Σ.snd (enJ d)) (csymᵀ (premAgree 0 ◇ʳ s' e A θS h))) , enP qs s C Cl θS ps eC h
enP (prem 1 (◇ʳ ▸ʳ A₁) s' e A ∷ qs) s C Cl θS (d , ps) eC h =
  (_ , ⊢conv (Σ.snd (enJ d)) (csymᵀ (premAgree 1 (◇ʳ ▸ʳ A₁) s' e A θS h))) , enP qs s C Cl θS ps eC h
enP (prem 2 (◇ʳ ▸ʳ A₁ ▸ʳ B₁) s' e A ∷ qs) s C Cl θS (d , ps) eC h =
  (_ , ⊢conv (Σ.snd (enJ d)) (csymᵀ (premAgree 2 (◇ʳ ▸ʳ A₁ ▸ʳ B₁) s' e A θS h))) , enP qs s C Cl θS ps eC h
enP (prem (suc (suc (suc _))) {()} _ _ _ _ ∷ qs) s C Cl θS _ eC h
enP (cond c ∷ qs) s C Cl θS (w , ps) eC h = enCond c θS h w , enP qs s C Cl θS ps eC h

enTy : {Γ : Ctx} {A : RTy ⌊ Γ ⌋} → Γ ⊢tyᴺ A → {Θ : Ctx} → KTy Γ A Θ
enTy d = enJ d

enTm : {Γ : Ctx} {t : RTm ⌊ Γ ⌋} {A : RTy ⌊ Γ ⌋} → Γ ⊢ᴺ t ∷ A → {Θ : Ctx} → KTm Γ t A Θ
enTm d = enJ d
