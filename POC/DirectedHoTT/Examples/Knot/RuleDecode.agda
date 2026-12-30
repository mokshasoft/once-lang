-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ STAGE d3c (SPIKE-GENERIC-SYNTAX §7.4): a rule's
-- DECODER, once.  A closed normal payload of `rowOf (rules c r)` at the
-- quoted conclusion is a Spec derivation `⊢node`, for every rule:
--
--   the prefix      each σ is a metavariable's value: UNQUOTE it
--   a ρ premise     its index reduces to the quoted Spec premise's
--                   (`read-agree'`), so the induction hypothesis applies
--   an equation     `idrefl` gives a conversion; both sides reduce to
--                   quotations, which are normal and injective
--   a side          the Knot predicate's decoder (`PredsDecode`)
--   the conclusion  an equation at the classifier
--
-- The decoder is parametric in the description `D` and in the induction
-- hypothesis `IHS` (every inhabitant below the bound `N`); a dispatcher
-- (which row, by the constructor's tag) ties it to `D⊢`.  Not one clause
-- per rule: one per PREMISE KIND.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
module DirectedHoTT.Examples.Knot.RuleDecode (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) (𝓃 : ℕ) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst; Σ; _,_; _×_ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open G using ( _⋯_; ⟨⟩; _,ᶠ_ )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
import DirectedHoTT.Spec.Typing 𝒮 𝓃 as ᴺ
open import DirectedHoTT.Spec.Rules
  using ( Meta; mt; mn; _∋ᴹ_; here; there; Ex; _++_; fms; Rule; metas; prems; concl; Prem; prem; cond; Cond; Holds; HoldAll; _≐_; side
        ; rel; Tele; KSide; no-Nat; flat; stkA; stkC; sideS; sideK; KRel; pwBodyOf; relS; relK₁; relK₂; ⟦_⟧ʳ; rules; ClE; ClM; kcls; RIx; Asg; []; _∷ᵃ_; _∷ₙ_; look
        ; asgF; _++ᵃ_; ⟪_⟫; ⟪_⟫ᶜ; ⟦_⟧ˢ )
  renaming ( _▸_ to _▸ʳ_; ◇ to ◇ʳ )
open import DirectedHoTT.Spec.Reduction 𝒮 using ( β; βfst; βsnd )
open import DirectedHoTT.Metatheory.RedCong 𝒮
  using ( ⟶*-trans; ⟶*-pairˡ; ⟶*-pairʳ; ⟶*-fst; ⟶*-snd; ⟶*-con; ⟶*-dpayᶜ; ⟶ᵀ*-El; ⟶ᵀ*-IMu; red→≅ᵀ; csym; ctrn )
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢-cast )
open import DirectedHoTT.Metatheory.LogicalRelation 𝒮 using ( IsNormal )
open import DirectedHoTT.Metatheory.Canonicity 𝒮 wf using ( sz )
open import DirectedHoTT.Lib.Decode 𝒮 wf using ( pay-σ; pay-ρ; idrefl-decᶜ; nf-≅; ⟶*→≅; _▷_ )
open import DirectedHoTT.Lib.Size 𝒮 wf using ( _<_; <ˡ; <ʳ )
open import DirectedHoTT.Lib.SynUnq 𝒮 wf using ( nat-unq )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( ⌜_⌝ᵗ )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( nsucs )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( w1 )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( K )
open import DirectedHoTT.Examples.Knot.Quote 𝒮 wf using ( dep; dep-⋯; quoteᴷ; quoteᴷᶠ; quoteℕ )
open import DirectedHoTT.Examples.Knot.Terms 𝒮 wf using ( quoteTy )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( quoteCtx; cext; El-⌜Ty⌝ )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( JT; tyIx; tmIx; El-⌜Tm⌝ )
open import DirectedHoTT.Examples.Knot.Unquote 𝒮 wf using ( unqTy; unqTm; quoteTy-inj; quoteTm-inj; quoteTy-normal; quoteTm-normal )
open import DirectedHoTT.Examples.Knot.Preds 𝒮 wf core using ( El-⌜NNC⌝; El-⌜Flat⌝; KNNC; KFlat; El-⌜StkA⌝; KStkA; El-⌜StkC⌝; KStkC )
open import DirectedHoTT.Examples.Knot.Pw 𝒮 wf core using ( KPw )
open import DirectedHoTT.Examples.Knot.PwCore 𝒮 wf core using ( El-⌜Pw⌝ )
open import DirectedHoTT.Examples.Knot.PwDecode 𝒮 wf core using ( decPw )
open import DirectedHoTT.Examples.Knot.PredsDecode 𝒮 wf core using ( decNNC; decFlat; decStkA; decStkC )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( OAsg; ⟪_⟫ᴷ )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core
  using ( ⌜S⌝; prefix; premsT; conclT; premIx; ctxK; rowOf; fieldsᵒ; _++ᵒ_; dummies; inr; setᵒ; sideCode; relCode; condCode; asPrems )
open import DirectedHoTT.Examples.Knot.RuleCon 𝒮 wf core using ( fillᵒ; fill-row; βprefix; βprems )
open import DirectedHoTT.Examples.Knot.RuleAgree 𝒮 wf using ( QRed; read-agree'; num-q )

open ᴺ.Jdg using () renaming ( Prems to Premsᴺ; J to Jᴺ; ⊢node to ⊢nodeᴺ )

private
  ⟶≡ˡ : {t t' u : RTm ε} → t ≡ t' → t' ⟶* u → t ⟶* u
  ⟶≡ˡ refl r = r

------------------------------------------------------------------------
-- 1. Sort-generic pieces
------------------------------------------------------------------------

-- a judgment's index, at either sort (a type's classifier is ignored)
ixS : {Δ : Cx} → Srt → RTm Δ → RTm Δ → RTm Δ → RTm Δ → RTm Δ
ixS ty j g t X = tyIx j g t
ixS tm j g t X = tmIx j g t X

-- a classifier, quoted (a type has none)
quoteCl : (o : Maybe Srt) {Γ : Cx} → ClM o Γ → {Θ : Cx} → RTm Θ
quoteCl nothing  _ = unit
quoteCl (just s) A = quoteᴷ A

quoteᴷ-normal : (s : Srt) {Γ : Cx} (t : G.Tm KBSig s Γ) → IsNormal (quoteᴷ t {ε})
quoteᴷ-normal ty t = quoteTy-normal t
quoteᴷ-normal tm t = quoteTm-normal t

quoteᴷ-inj : (s : Srt) {Γ : Cx} (u v : G.Tm KBSig s Γ) → quoteᴷ u {ε} ≡ quoteᴷ v → u ≡ v
quoteᴷ-inj ty u v e = quoteTy-inj u v e
quoteᴷ-inj tm u v e = quoteTm-inj u v e

-- two convertible Knot terms that reduce to quotations quote EQUAL terms
agree-eq : (s : Srt) {Γ : Cx} {a b : RTm ε} (u v : G.Tm KBSig s Γ) → a ≅ b → a ⟶* quoteᴷ u → b ⟶* quoteᴷ v → u ≡ v
agree-eq s u v c ra rb =
  quoteᴷ-inj s u v (nf-≅ (quoteᴷ-normal s u) (quoteᴷ-normal s v) (ctrn (csym (⟶*→≅ ra)) (ctrn c (⟶*→≅ rb))))

-- a metavariable's value, unquoted
unqS : (s : Srt) (b : ℕ) (Γ : Cx) {a : RTm ε} → ◇ ⊢ a ∷ El (⌜S⌝ s (nsucs b (dep Γ))) → IsNormal a →
       Σ (G.Tm KBSig s (Γ ⋯ b)) (λ t → a ≡ quoteᴷ t)
unqS ty b Γ da na = unqTy {Γ = Γ ⋯ b} (⊢-cast (cong (K 0) (sym (dep-⋯ Γ b))) (⊢conv da (credᵀ El-⌜Ty⌝))) na
unqS tm b Γ da na = unqTm {Γ = Γ ⋯ b} (⊢-cast (cong (K 1) (sym (dep-⋯ Γ b))) (⊢conv da (credᵀ El-⌜Tm⌝))) na

-- a Spec assignment, quoted constructor-first (so `qη (t ∷ᵃ η) (there x)`
-- IS `qη η x`, which the prefix's filling needs definitionally)
qη : ∀ {Γ Ψ Θ} → Asg Γ Ψ → OAsg Ψ Θ
qη (t ∷ᵃ η) here      = quoteᴷ t
qη (n ∷ₙ η) here      = quoteℕ n
qη (t ∷ᵃ η) (there x) = qη η x
qη (n ∷ₙ η) (there x) = qη η x

qη-red : ∀ {Γ Ψ Θ} (η : Asg Γ Ψ) → QRed (qη {Θ = Θ} η) η
qη-red (t ∷ᵃ η) here      = done
qη-red (t ∷ᵃ η) (there x) = qη-red η x
qη-red (n ∷ₙ η) (there x) = qη-red η x

-- the node's fields, read off the quoted payload by projections
fields-red : ∀ {Γ Θ ms} (fs : List (G.Field Srt)) (xs : G.⟦_⟧ KBSig fs Γ) (η : Asg Γ ms) {θη : OAsg ms Θ} → QRed θη η →
             {P : RTm Θ} → P ⟶* quoteᴷᶠ fs xs → QRed (fieldsᵒ fs P ++ᵒ θη) (asgF fs xs ++ᵃ η)
fields-red [] ⟨⟩ η h rP x = h x
fields-red (G.fld s zero ∷ fs) (a ,ᶠ xs) η h rP here = ⟶*-trans (⟶*-fst rP) (step (βfst _ _) done)
fields-red (G.fld s zero ∷ fs) (a ,ᶠ xs) η h rP (there x) = fields-red fs xs η h (⟶*-trans (⟶*-snd rP) (step (βsnd _ _) done)) x
fields-red (G.fld s (suc zero) ∷ fs) (a ,ᶠ xs) η h rP here = ⟶*-trans (⟶*-fst rP) (step (βfst _ _) done)
fields-red (G.fld s (suc zero) ∷ fs) (a ,ᶠ xs) η h rP (there x) = fields-red fs xs η h (⟶*-trans (⟶*-snd rP) (step (βsnd _ _) done)) x
fields-red (G.fld s (suc (suc zero)) ∷ fs) (a ,ᶠ xs) η h rP here = ⟶*-trans (⟶*-fst rP) (step (βfst _ _) done)
fields-red (G.fld s (suc (suc zero)) ∷ fs) (a ,ᶠ xs) η h rP (there x) = fields-red fs xs η h (⟶*-trans (⟶*-snd rP) (step (βsnd _ _) done)) x
fields-red (G.fld s (suc (suc (suc b))) ∷ fs) (a ,ᶠ xs) η h rP here = ⟶*-trans (⟶*-fst rP) (step (βfst _ _) done)
fields-red (G.fld s (suc (suc (suc b))) ∷ fs) (a ,ᶠ xs) η h rP (there x) = fields-red fs xs η h (⟶*-trans (⟶*-snd rP) (step (βsnd _ _) done)) x
fields-red (G.fnat ∷ fs) (n ,ᶠ xs) η h rP (there x) = fields-red fs xs η h (⟶*-trans (⟶*-snd rP) (step (βsnd _ _) done)) x

-- a context extension, reduced componentwise
cext-red : {Θ : Cx} {g g' a a' : RTm Θ} → g ⟶* g' → a ⟶* a' → cext g a ⟶* cext g' a'
cext-red rg ra = ⟶*-con (⟶*-pairʳ (⟶*-trans (⟶*-pairˡ rg) (⟶*-pairʳ (⟶*-pairˡ ra))))

-- a judgment premise's Knot index converts to the quoted Spec one
ClRed : ∀ {Θ Ψ b} (s : Srt) → ClE (kcls s) Ψ b → RTm Θ → OAsg Ψ Θ → RTm Θ → Set
ClRed ty A J θ X' = ⊤
ClRed tm A J θ X' = ⟪ A ⟫ᴷ J θ ⟶* X'

premConv : ∀ {Θ Ψ} {D : RTm Θ} (b : ℕ) (T : Tele Ψ b) (s : Srt) (e : Ex Ψ s b) (A : ClE (kcls s) Ψ b) {J G' : RTm Θ} {θ : OAsg Ψ Θ}
           {g t X : RTm Θ} → ctxK T J G' θ ⟶* g → ⟪ e ⟫ᴷ J θ ⟶* t → ClRed s A J θ X →
           IMu JT D (premIx b T s e A J G' θ) ≅ᵀ IMu JT D (ixS s (nsucs b J) g t X)
premConv b T ty e A rg rt _  = red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-trans (⟶*-pairˡ rt) (⟶*-pairʳ (⟶*-pairˡ rg)))))
premConv b T tm e A rg rt rA = red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-trans (⟶*-pairˡ rt) (⟶*-pairʳ (⟶*-trans (⟶*-pairˡ rg) (⟶*-pairʳ rA))))))

------------------------------------------------------------------------
-- ★ THE PREMISE KINDS' INDICES AGREE: a premise's Knot index, read at a
--   Knot assignment that reduces to the quoted Spec one (`QRed`), converts
--   to the quotation of the premise's Spec reading.  The encoder and the
--   decoder both use these, one per premise kind.
------------------------------------------------------------------------

-- the conclusion's quoted context extended by a telescope's quoted types.
-- ONE recursion: object terms are untyped, so nothing is stuck (the Spec's
-- own reading needs the arity, `Small`).  At each concrete telescope it IS
-- `quoteCtx` of the extended context.
qext : ∀ {Γ Θ Ψ b} → RTm Θ → Tele Ψ b → Asg Γ Ψ → RTm Θ
qext g ◇ʳ       θ = g
qext g (T ▸ʳ A) θ = cext (qext g T θ) (quoteᴷ (⟪ A ⟫ θ))

-- a classifier agrees
clAgree : ∀ {Γ Θ Ψ b} (s : Srt) (A : ClE (kcls s) Ψ b) (θS : Asg Γ Ψ) {θK : OAsg Ψ Θ} → QRed θK θS →
          ClRed s A (dep Γ) θK (quoteCl (kcls s) (⟪ kcls s ⟫ᶜ A θS))
clAgree ty A θS h = tt
clAgree tm A θS h = read-agree' A θS h

-- a premise's context agrees
ctxAgree : ∀ {Γ Θ Ψ b} (T : Tele Ψ b) {g X : RTm Θ} (θS : Asg Γ Ψ) {θK : OAsg Ψ Θ} → QRed θK θS →
           ctxK T (dep Γ) (fst (pair g X)) θK ⟶* qext g T θS
ctxAgree ◇ʳ       θS h = step (βfst _ _) done
ctxAgree (T ▸ʳ A) θS h = cext-red (ctxAgree T θS h) (read-agree' A θS h)

-- a JUDGMENT premise's index agrees
premAgree : ∀ {Γ Θ Ψ} {D : RTm Θ} (b : ℕ) (T : Tele Ψ b) (s : Srt) (e : Ex Ψ s b) (A : ClE (kcls s) Ψ b) {g X : RTm Θ}
            (θS : Asg Γ Ψ) {θK : OAsg Ψ Θ} → QRed θK θS →
            IMu JT D (premIx b T s e A (dep Γ) (fst (pair g X)) θK)
              ≅ᵀ IMu JT D (ixS s (nsucs b (dep Γ)) (qext g T θS) (quoteᴷ (⟪ e ⟫ θS)) (quoteCl (kcls s) (⟪ kcls s ⟫ᶜ A θS)))
premAgree b T s e A θS h = premConv b T s e A (ctxAgree T θS h) (read-agree' e θS h) (clAgree s A θS h)

-- a SIDE premise's code is the predicate's Knot type at the quoted expression
KSideT : ∀ {Θ} → KSide → RTm Θ → RTm Θ → RTy Θ
KSideT no-Nat = KNNC
KSideT flat   = KFlat
KSideT stkA   = KStkA
KSideT stkC   = KStkC

sideAgree : ∀ {Γ Θ Ψ} (p : KSide) (e : Ex Ψ (sideS p) (sideK p)) (θS : Asg Γ Ψ) {θK : OAsg Ψ Θ} → QRed θK θS →
            El (sideCode p (dep Γ) (⟪ e ⟫ᴷ (dep Γ) θK)) ≅ᵀ KSideT p (dep (Γ ⋯ sideK p)) (quoteᴷ (⟪ e ⟫ θS))
sideAgree no-Nat e θS h = ctrnᵀ El-⌜NNC⌝ (red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-pairˡ (read-agree' e θS h)))))
sideAgree flat   e θS h = ctrnᵀ El-⌜Flat⌝ (red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-pairˡ (read-agree' e θS h)))))
sideAgree stkA   e θS h = ctrnᵀ El-⌜StkA⌝ (red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-pairˡ (read-agree' e θS h)))))
sideAgree stkC   e θS h = ctrnᵀ El-⌜StkC⌝ (red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-pairˡ (read-agree' e θS h)))))

-- a side premise decodes to its predicate
decSideT : (p : KSide) {Γ : Cx} (c : G.Tm KBSig (sideS p) (Γ ⋯ sideK p)) {x : RTm ε} →
           ◇ ⊢ x ∷ KSideT p (dep (Γ ⋯ sideK p)) (quoteᴷ c) → IsNormal x → ⟦ p ⟧ˢ c
decSideT no-Nat c dx nx = decNNC c dx nx
decSideT flat   c dx nx = decFlat c dx nx
decSideT stkA   c dx nx = decStkA c dx nx
decSideT stkC   c dx nx = decStkC c dx nx

-- a RELATION premise's code is the graph's Knot type at the two quoted
-- expressions; the depth is the first term's (`nsucs`), as the Spec's
-- `Γ ⋯ k` is the decoder's (`dep-⋯`, the one equation between them)
KRelT : ∀ {Θ} → KRel → RTm Θ → RTm Θ → RTm Θ → RTy Θ
KRelT (pwBodyOf k) d = KPw (nsucs k d)

relAgree : ∀ {Γ Θ Ψ} (r : KRel) (e₁ : Ex Ψ (relS r) (relK₁ r)) (e₂ : Ex Ψ (relS r) (relK₂ r))
           (θS : Asg Γ Ψ) {θK : OAsg Ψ Θ} → QRed θK θS →
           El (relCode r (dep Γ) (⟪ e₁ ⟫ᴷ (dep Γ) θK) (⟪ e₂ ⟫ᴷ (dep Γ) θK))
             ≅ᵀ KRelT r (dep Γ) (quoteᴷ (⟪ e₁ ⟫ θS)) (quoteᴷ (⟪ e₂ ⟫ θS))
relAgree (pwBodyOf k) e₁ e₂ θS h =
  ctrnᵀ El-⌜Pw⌝ (red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-trans (⟶*-pairˡ (read-agree' e₁ θS h)) (⟶*-pairʳ (read-agree' e₂ θS h))))))

-- a relation premise decodes to its graph
decRelT : (r : KRel) {Γ : Cx} (t : G.Tm KBSig (relS r) (Γ ⋯ relK₁ r)) (u : G.Tm KBSig (relS r) (Γ ⋯ relK₂ r)) {x : RTm ε} →
          ◇ ⊢ x ∷ KRelT r (dep Γ) (quoteᴷ t) (quoteᴷ u) → IsNormal x → ⟦ r ⟧ʳ t u
decRelT (pwBodyOf k) {Γ} t u dx nx = decPw t (⊢-cast (cong (λ d → KPw d (quoteᴷ t) (quoteᴷ u)) (sym (dep-⋯ Γ k))) dx) nx

-- ★ a condition's witness decodes to the condition (no recursion: kept
--   out of the decoder's block)
decCond : ∀ {Ψ} (Γ : Ctx) (c : Cond Ψ) (θS : Asg ⌊ Γ ⌋ Ψ) {θK : OAsg Ψ ε} → QRed θK θS →
          {a : RTm ε} → ◇ ⊢ a ∷ El (condCode c (dep ⌊ Γ ⌋) θK) → IsNormal a → Holds c θS
decCond Γ (_≐_ {s'} e₁ e₂) θS h da na =
  agree-eq s' (⟪ e₁ ⟫ θS) (⟪ e₂ ⟫ θS) (idrefl-decᶜ da na) (read-agree' e₁ θS h) (read-agree' e₂ θS h)
decCond Γ (side p e)    θS h da na = decSideT p (⟪ e ⟫ θS) (⊢conv da (sideAgree p e θS h)) na
decCond Γ (rel r e₁ e₂) θS h da na = decRelT r (⟪ e₁ ⟫ θS) (⟪ e₂ ⟫ θS) (⊢conv da (relAgree r e₁ e₂ θS h)) na

------------------------------------------------------------------------
-- ★ The parts of a row's decoding that do not recurse, at ANY closed
--   index `I` and for any context and output codes `G`, `X` (a typing
--   rule's, and a contraction's)
------------------------------------------------------------------------

module DecAt (I D : RTm ε) (Γ : Ctx) where

  private
    J : RTm ε
    J = dep ⌊ Γ ⌋

    castD : {w T T' : RTm ε} → T ≡ T' → ◇ ⊢ w ∷ El (dpay I D T) → ◇ ⊢ w ∷ El (dpay I D T')
    castD e d = ⊢-cast (cong (λ Z → El (dpay I D Z)) e) d

    βD : {w a : RTm ε} {f : RTm (ε ∙)} → ◇ ⊢ w ∷ El (dpay I D (app (lam f) a)) → ◇ ⊢ w ∷ El (dpay I D (subTm (single a) f))
    βD d = ⊢conv d (red→≅ᵀ (⟶ᵀ*-El (⟶*-dpayᶜ (step (β _ _) done))))

  -- the conclusion: an equation at the output, read back
  decConclAt : ∀ {Ψ} (o : Maybe Srt) (C : ClE o Ψ zero) (Cl : ClM o ⌊ Γ ⌋) {X : RTm ε} → X ⟶* quoteCl o Cl →
               (θS : Asg ⌊ Γ ⌋ Ψ) {θK : OAsg Ψ ε} → QRed θK θS →
               {w : RTm ε} → ◇ ⊢ w ∷ El (dpay I D ⌜ conclT o C J X θK ⌝ᵗ) → IsNormal w → Cl ≡ ⟪ o ⟫ᶜ C θS
  decConclAt nothing  C Cl rX θS h dw nw = refl
  decConclAt (just s) C Cl rX θS h dw nw =
    pay-σ dw done nw
    ▷ λ { (e , (_ , (_ , ((de , _) , (ne , _))))) →
    agree-eq s Cl (⟪ C ⟫ θS) (idrefl-decᶜ de ne) rX (read-agree' C θS h) }

  -- conditions alone, then the conclusion
  decConds : ∀ {Ψ} (cs : List (Cond Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) (Cl : ClM o ⌊ Γ ⌋) {G X : RTm ε} →
             X ⟶* quoteCl o Cl → (θS : Asg ⌊ Γ ⌋ Ψ) {θK : OAsg Ψ ε} → QRed θK θS →
             {w : RTm ε} → ◇ ⊢ w ∷ El (dpay I D ⌜ premsT (asPrems cs) o C J G X θK ⌝ᵗ) → IsNormal w →
             HoldAll cs θS × (Cl ≡ ⟪ o ⟫ᶜ C θS)
  decConds []       o C Cl rX θS h dw nw = tt , decConclAt o C Cl rX θS h dw nw
  decConds (c ∷ cs) o C Cl {G} {X} rX θS {θK} h dw nw =
    pay-σ dw done nw
    ▷ λ { (a , (b , (eq , ((da , db) , (na , nb))))) →
    decCond Γ c θS h da na
    ▷ λ d → decConds cs o C Cl rX θS h (castD (βprems (asPrems cs) o C J G X θK a) (βD db)) nb ▷ λ { (ps , eC) → (d , ps) , eC } }

  -- the prefix: each σ is a metavariable's value (continuation-passing,
  -- so the filled assignment is named, not existentially packed)
  decPreAt : ∀ {Ψ} {R : Set} {N : ℕ} (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (qs : List (Prem Ψ)) (o : Maybe Srt)
             (C : ClE o Ψ zero) (G X : RTm ε) (θ : OAsg Ψ ε) {w : RTm ε} → sz w < N →
             ◇ ⊢ w ∷ El (dpay I D ⌜ prefix ms ιᴹ qs o C J G X θ ⌝ᵗ) → IsNormal w →
             ((η : Asg ⌊ Γ ⌋ ms) {w' : RTm ε} → sz w' < N →
              ◇ ⊢ w' ∷ El (dpay I D ⌜ premsT qs o C J G X (fillᵒ ms ιᴹ (qη η) θ) ⌝ᵗ) → IsNormal w' → R) → R
  decPreAt [] ιᴹ qs s C G X θ hw dw nw k = k [] hw dw nw
  decPreAt (mt s' b ∷ ms) ιᴹ qs s C G X θ hw dw nw k =
    pay-σ dw done nw
    ▷ λ { (a , (b' , (eq , ((da , db) , (na , nb))))) →
    unqS s' b ⌊ Γ ⌋ da na
    ▷ λ { (t , ea) →
    decPreAt ms (λ x → ιᴹ (there x)) qs s C G X (setᵒ (ιᴹ here) (quoteᴷ t) θ) (<ʳ eq hw)
      (castD (trans (βprefix ms (λ x → ιᴹ (there x)) qs s C J G X θ (ιᴹ here) a)
                    (cong (λ z → ⌜ prefix ms (λ x → ιᴹ (there x)) qs s C J G X (setᵒ (ιᴹ here) z θ) ⌝ᵗ) ea))
             (βD db)) nb
      (λ η → k (t ∷ᵃ η)) } }
  decPreAt (mn ∷ ms) ιᴹ qs s C G X θ hw dw nw k =
    pay-σ dw done nw
    ▷ λ { (a , (b' , (eq , ((da , db) , (na , nb))))) →
    nat-unq da na
    ▷ λ { (n , ea) →
    decPreAt ms (λ x → ιᴹ (there x)) qs s C G X (setᵒ (ιᴹ here) (quoteℕ n) θ) (<ʳ eq hw)
      (castD (trans (βprefix ms (λ x → ιᴹ (there x)) qs s C J G X θ (ιᴹ here) a)
                    (cong (λ z → ⌜ prefix ms (λ x → ιᴹ (there x)) qs s C J G X (setᵒ (ιᴹ here) z θ) ⌝ᵗ) (trans ea (num-q n))))
             (βD db)) nb
      (λ η → k (n ∷ₙ η)) } }

------------------------------------------------------------------------
-- 2. ★ THE DECODER, parametric in the description and the hypothesis
------------------------------------------------------------------------

module _ (D : RTm ε) where

  IHS : ℕ → Set
  IHS N = (Γ : Ctx) (s : Srt) (t : G.Tm KBSig s ⌊ Γ ⌋) (C : ClM (kcls s) ⌊ Γ ⌋) {r : RTm ε} → sz r < N →
          ◇ ⊢ r ∷ IMu JT D (ixS s (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteᴷ t) (quoteCl (kcls s) C)) → IsNormal r → Jᴺ Γ {s} t C

  private
    castD : {w T T' : RTm ε} → T ≡ T' → ◇ ⊢ w ∷ El (dpay JT D T) → ◇ ⊢ w ∷ El (dpay JT D T')
    castD e d = ⊢-cast (cong (λ Z → El (dpay JT D Z)) e) d

    βD : {w a : RTm ε} {f : RTm (ε ∙)} → ◇ ⊢ w ∷ El (dpay JT D (app (lam f) a)) → ◇ ⊢ w ∷ El (dpay JT D (subTm (single a) f))
    βD d = ⊢conv d (red→≅ᵀ (⟶ᵀ*-El (⟶*-dpayᶜ (step (β _ _) done))))


  module Dec {N : ℕ} (ih : IHS N) (Γ : Ctx) where

    private
      J : RTm ε
      J = dep ⌊ Γ ⌋

    -- the conclusion: an equation at the classifier
    decConcl : ∀ {Ψ} (o : Maybe Srt) (C : ClE o Ψ zero) (Cl : ClM o ⌊ Γ ⌋) (θS : Asg ⌊ Γ ⌋ Ψ) {θK : OAsg Ψ ε} → QRed θK θS →
               {w : RTm ε} → ◇ ⊢ w ∷ El (dpay JT D ⌜ conclT o C J (snd (pair (quoteCtx Γ) (quoteCl o Cl))) θK ⌝ᵗ) → IsNormal w →
               Cl ≡ ⟪ o ⟫ᶜ C θS
    decConcl o C Cl = DecAt.decConclAt JT D Γ o C Cl (step (βsnd _ _) done)

    -- the premises, one clause per premise KIND
    decPrems : ∀ {Ψ} (qs : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) (Cl : ClM o ⌊ Γ ⌋)
               (θS : Asg ⌊ Γ ⌋ Ψ) {θK : OAsg Ψ ε} → QRed θK θS →
               {w : RTm ε} → sz w < N →
               ◇ ⊢ w ∷ El (dpay JT D ⌜ premsT qs o C J (fst (pair (quoteCtx Γ) (quoteCl o Cl))) (snd (pair (quoteCtx Γ) (quoteCl o Cl))) θK ⌝ᵗ) →
               IsNormal w → Premsᴺ Γ qs θS × (Cl ≡ ⟪ o ⟫ᶜ C θS)
    decPrems [] s C Cl θS h hw dw nw = tt , decConcl s C Cl θS h dw nw
    -- a judgment premise: induction at the index, which agrees (`premAgree`).
    -- Only the Spec context differs by arity: the Spec reads a telescope at
    -- 0, 1 or 2 entries (`Small`), the Knot's `qext` at any
    decPrems (prem zero ◇ʳ s' e A ∷ qs) s C Cl θS h hw dw nw =
      pay-ρ dw done nw ▷ λ { (r , (b , (eq , ((dr , db) , (nr , nb))))) →
      ih Γ s' (⟪ e ⟫ θS) (⟪ kcls s' ⟫ᶜ A θS) (<ˡ eq hw) (⊢conv dr (premAgree zero ◇ʳ s' e A {g = quoteCtx Γ} θS h)) nr
      ▷ λ d → decPrems qs s C Cl θS h (<ʳ eq hw) db nb ▷ λ { (ps , eC) → (d , ps) , eC } }
    decPrems (prem (suc zero) (◇ʳ ▸ʳ A₁) s' e A ∷ qs) s C Cl θS h hw dw nw =
      pay-ρ dw done nw ▷ λ { (r , (b , (eq , ((dr , db) , (nr , nb))))) →
      ih (Γ ▹ ⟪ A₁ ⟫ θS) s' (⟪ e ⟫ θS) (⟪ kcls s' ⟫ᶜ A θS) (<ˡ eq hw) (⊢conv dr (premAgree (suc zero) (◇ʳ ▸ʳ A₁) s' e A {g = quoteCtx Γ} θS h)) nr
      ▷ λ d → decPrems qs s C Cl θS h (<ʳ eq hw) db nb ▷ λ { (ps , eC) → (d , ps) , eC } }
    decPrems (prem (suc (suc zero)) (◇ʳ ▸ʳ A₁ ▸ʳ B₁) s' e A ∷ qs) s C Cl θS h hw dw nw =
      pay-ρ dw done nw ▷ λ { (r , (b , (eq , ((dr , db) , (nr , nb))))) →
      ih ((Γ ▹ ⟪ A₁ ⟫ θS) ▹ ⟪ B₁ ⟫ θS) s' (⟪ e ⟫ θS) (⟪ kcls s' ⟫ᶜ A θS) (<ˡ eq hw)
         (⊢conv dr (premAgree (suc (suc zero)) (◇ʳ ▸ʳ A₁ ▸ʳ B₁) s' e A {g = quoteCtx Γ} θS h)) nr
      ▷ λ d → decPrems qs s C Cl θS h (<ʳ eq hw) db nb ▷ λ { (ps , eC) → (d , ps) , eC } }
    decPrems (prem (suc (suc (suc _))) {()} _ _ _ _ ∷ qs) s C Cl θS h hw dw nw
    -- a condition: its witness decodes to it
    decPrems (cond c ∷ qs) s C Cl θS {θK} h hw dw nw =
      pay-σ dw done nw
      ▷ λ { (a , (b , (eq , ((da , db) , (na , nb))))) →
      decCond Γ c θS h da na
      ▷ λ d → decPrems qs s C Cl θS h (<ʳ eq hw) (castD (βprems qs s C J _ _ θK a) (βD db)) nb ▷ λ { (ps , eC) → (d , ps) , eC } }

    -- the prefix, at the typing rules' context and output codes
    decPre : ∀ {Ψ} {X : Set} (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (qs : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero)
             (Cl : ClM o ⌊ Γ ⌋) (θ : OAsg Ψ ε) {w : RTm ε} → sz w < N →
             ◇ ⊢ w ∷ El (dpay JT D ⌜ prefix ms ιᴹ qs o C J (fst (pair (quoteCtx Γ) (quoteCl o Cl))) (snd (pair (quoteCtx Γ) (quoteCl o Cl))) θ ⌝ᵗ) →
             IsNormal w →
             ((η : Asg ⌊ Γ ⌋ ms) {w' : RTm ε} → sz w' < N →
              ◇ ⊢ w' ∷ El (dpay JT D ⌜ premsT qs o C J (fst (pair (quoteCtx Γ) (quoteCl o Cl))) (snd (pair (quoteCtx Γ) (quoteCl o Cl)))
                                       (fillᵒ ms ιᴹ (qη η) θ) ⌝ᵗ) → IsNormal w' → X) → X
    decPre ms ιᴹ qs o C Cl = DecAt.decPreAt JT D Γ ms ιᴹ qs o C (fst (pair (quoteCtx Γ) (quoteCl o Cl))) (snd (pair (quoteCtx Γ) (quoteCl o Cl)))

    -- ★ a rule's row decodes to `⊢node`, for every rule
    decRow : ∀ {s} {c : KCon s} (r : RIx c) (xs : G.⟦_⟧ KBSig (kfields c) ⌊ Γ ⌋) (Cl : ClM (kcls s) ⌊ Γ ⌋) {q w : RTm ε} → sz w < N →
             ◇ ⊢ w ∷ El (dpay JT D ⌜ rowOf (rules c r) q J (quoteᴷᶠ (kfields c) xs) (pair (quoteCtx Γ) (quoteCl (kcls s) Cl)) ⌝ᵗ) → IsNormal w →
             Jᴺ Γ {s} (G.node c xs) Cl
    decRow {s} {c} r xs Cl hw dw nw =
      decPre (metas (rules c r)) (inr (fms (kfields c))) (prems (rules c r)) (kcls s) (concl (rules c r)) Cl
             (fieldsᵒ (kfields c) (quoteᴷᶠ (kfields c) xs) ++ᵒ dummies (metas (rules c r))) hw dw nw
        (λ η hw' dw' nw' →
          decPrems (prems (rules c r)) (kcls s) (concl (rules c r)) Cl (asgF (kfields c) xs ++ᵃ η) (fill-η η) hw' dw' nw'
          ▷ λ { (ps , eC) → ⊢nodeᴺ {r = r} η ps eC })
      where
        fill-η : (η : Asg ⌊ Γ ⌋ (metas (rules c r))) →
             QRed (fillᵒ (metas (rules c r)) (inr (fms (kfields c))) (qη η)
                         (fieldsᵒ (kfields c) (quoteᴷᶠ (kfields c) xs) ++ᵒ dummies (metas (rules c r))))
                  (asgF (kfields c) xs ++ᵃ η)
        fill-η η x = ⟶≡ˡ (fill-row (fms (kfields c)) (metas (rules c r)) (fieldsᵒ (kfields c) (quoteᴷᶠ (kfields c) xs)) (qη η) x)
                     (fields-red (kfields c) xs η (qη-red η) done x)
