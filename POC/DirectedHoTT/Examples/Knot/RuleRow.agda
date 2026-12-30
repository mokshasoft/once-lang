-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ STAGE d2 (SPIKE-GENERIC-SYNTAX §7.4): a rule's
-- Knot ROW, read off the rule data (`Spec/Rules`), once for every rule.
--
--   rowOf R q j p c =
--     σ (code of each metavariable)            -- the existentials
--     then, premise by premise:
--       ρ (tmIx/tyIx of a judgment premise)    -- under its context extension
--       σ (⌜Id⌝ … e₁ e₂)                        -- an equation premise
--       σ (⌜NNC⌝/⌜Flat⌝ … e)                    -- a side premise
--     then σ (⌜Id⌝ (⌜Ty⌝ j) X concl)            -- the conclusion, as a Ford
--
-- Expressions read through d1's `⟪_⟫ᴷ`; the field assignment is the
-- payload's components, the metavariables the prefix's variables.  The
-- law (`rowOf-law`) is one recursion on the premise list over d1's law.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
import DirectedHoTT.Spec.Base as Bᶜ
module DirectedHoTT.Examples.Knot.RuleRow (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂; subst; _×_; _,_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import Agda.Builtin.Maybe using ( Maybe; just; nothing )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Rules
  using ( Meta; mt; mn; _∋ᴹ_; here; there; Ex; _++_; fms; Rule; metas; prems; concl; Prem; prem; cond; Cond; _≐_; side
        ; rel; Tele; ◇; KSide; no-Nat; flat; stkA; stkC; sideS; sideK; KRel; pwBodyOf; relS; relK₁; relK₂; rules; ClE; kcls )
  renaming ( _▸_ to _▸ʳ_ )
import DirectedHoTT.Spec.Bind as G
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( nsucs; nsucs-sub )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( v₀ )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Tel; tι; tσ; tρ; ⌜_⌝ᵗ )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( ⌜Ty⌝; ⌜Ty⌝-sub; cext )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( ⌜Tm⌝; ⌜Tm⌝-sub; tmIx; tyIx; TelLaw )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( w1; w1-sub )
open import DirectedHoTT.Examples.Knot.Preds 𝒮 wf core using ( ⌜Flat⌝; ⌜Flat⌝-sub; ⌜NNC⌝; ⌜NNC⌝-sub; ⌜StkA⌝; ⌜StkA⌝-sub; ⌜StkC⌝; ⌜StkC⌝-sub )
open import DirectedHoTT.Examples.Knot.PwCore 𝒮 wf core using ( ⌜Pw⌝; ⌜Pw⌝-sub; ⊢⌜Pw⌝ )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf
  using ( OAsg; _^ᵒ_; _≗ᵒ_; ⟪_⟫ᴷ; ⟪⟫ᴷ-sub'; MTy; OAsg⊢; nsucs-ren; ⊢⟪⟫ᴷ )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( kU; knzero; K; KSig )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢wk; ⊢-cast )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( ⊢nsucs; SI; SD )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( tag; _,ₚ_ )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( TelOK; ok-ι; ok-ρ; ok-σ )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( PayV; ⊢recFst; ⊢recSnd; ⊢natFst; ⊢natSnd; ⊢atDepthSK )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( KCtx; ⊢⌜Ty⌝; ⊢cext )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( ⊢⌜Tm⌝; ⊢tmIx; ⊢tyIx; JT; JT-ren; CTat; ⊢ctxOf; ⊢tyOf )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( okσJ; wkN; wkK; wkG; toTm; hereTm )
open import DirectedHoTT.Examples.Knot.Lookup 𝒮 wf using ( toTy; hereTy )
open import DirectedHoTT.Examples.Knot.Preds 𝒮 wf core using ( ⊢⌜Flat⌝; ⊢⌜NNC⌝; ⊢⌜StkA⌝; ⊢⌜StkC⌝ )
open import DirectedHoTT.Examples.Knot.Ctors 𝒮 wf using ( ⊢kU; ⊢knzero )
open import DirectedHoTT.Lib.NatCode 𝒮 (Defs.size 𝒮) using ( toI )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( shOf; kshape )

private
  variable
    Δ Θ : Cx

------------------------------------------------------------------------
-- 1. Codes and assignments
------------------------------------------------------------------------

-- the code of a sort at a depth (`El` of it reduces to `K (srtK s) d`)
⌜S⌝ : Srt → RTm Δ → RTm Δ
⌜S⌝ ty d = ⌜Ty⌝ d
⌜S⌝ tm d = ⌜Tm⌝ d

⌜S⌝-sub : (σ : Sub Δ Θ) (s : Srt) (d : RTm Δ) → subTm σ (⌜S⌝ s d) ≡ ⌜S⌝ s (subTm σ d)
⌜S⌝-sub σ ty d = ⌜Ty⌝-sub σ d
⌜S⌝-sub σ tm d = ⌜Tm⌝-sub σ d

-- a metavariable's code: a term of its sort at its own depth
mcode : Meta → RTm Δ → RTm Δ
mcode (mt s b) J = ⌜S⌝ s (nsucs b J)
mcode mn       J = ⌜Nat⌝

mcode-sub : (σ : Sub Δ Θ) (m : Meta) (J : RTm Δ) → subTm σ (mcode m J) ≡ mcode m (subTm σ J)
mcode-sub σ (mt s b) J = trans (⌜S⌝-sub σ s (nsucs b J)) (cong (⌜S⌝ s) (nsucs-sub σ b J))
mcode-sub σ mn       J = refl

-- a side condition's code
sideCode : KSide → RTm Δ → RTm Δ → RTm Δ
sideCode no-Nat J c = ⌜NNC⌝ J c
sideCode flat   J c = ⌜Flat⌝ J c
sideCode stkA   J c = ⌜StkA⌝ J c
sideCode stkC   J c = ⌜StkC⌝ J c

sideCode-sub : (σ : Sub Δ Θ) (p : KSide) (J c : RTm Δ) → subTm σ (sideCode p J c) ≡ sideCode p (subTm σ J) (subTm σ c)
sideCode-sub σ no-Nat J c = ⌜NNC⌝-sub σ J c
sideCode-sub σ flat   J c = ⌜Flat⌝-sub σ J c
sideCode-sub σ stkA   J c = ⌜StkA⌝-sub σ J c
sideCode-sub σ stkC   J c = ⌜StkC⌝-sub σ J c

-- a relation's code, at the binder depth of its first term (`J`
-- already counts the second's extra binder through `⌜Pw⌝`'s index)
relCode : KRel → RTm Δ → RTm Δ → RTm Δ → RTm Δ
relCode (pwBodyOf k) J t u = ⌜Pw⌝ (nsucs k J) t u

relCode-sub : (σ : Sub Δ Θ) (r : KRel) (J t u : RTm Δ) →
              subTm σ (relCode r J t u) ≡ relCode r (subTm σ J) (subTm σ t) (subTm σ u)
relCode-sub σ (pwBodyOf k) J t u = trans (⌜Pw⌝-sub σ (nsucs k J) t u) (cong (λ d → ⌜Pw⌝ d _ _) (nsucs-sub σ k J))

-- the payload's components, as the field metavariables
fieldsᵒ : (fs : List (G.Field Srt)) → RTm Δ → OAsg (fms fs) Δ
fieldsᵒ (G.fld s b ∷ fs) p here      = fst p
fieldsᵒ (G.fld s b ∷ fs) p (there x) = fieldsᵒ fs (snd p) x
fieldsᵒ (G.fnat ∷ fs)    p here      = fst p
fieldsᵒ (G.fnat ∷ fs)    p (there x) = fieldsᵒ fs (snd p) x

-- two assignments, side by side
_++ᵒ_ : ∀ {Ψ₀ ms} → OAsg Ψ₀ Δ → OAsg ms Δ → OAsg (Ψ₀ ++ ms) Δ
_++ᵒ_ {Ψ₀ = []}     θ η x         = η x
_++ᵒ_ {Ψ₀ = _ ∷ Ψ₀} θ η here      = θ here
_++ᵒ_ {Ψ₀ = _ ∷ Ψ₀} θ η (there x) = ((λ y → θ (there y)) ++ᵒ η) x

++ᵒ-pt : ∀ {Ψ₀ ms} {σ : Sub Δ Θ} {θ : OAsg Ψ₀ Δ} {θ' : OAsg Ψ₀ Θ} {η : OAsg ms Δ} {η' : OAsg ms Θ} →
         (θ ^ᵒ σ) ≗ᵒ θ' → (η ^ᵒ σ) ≗ᵒ η' → ((θ ++ᵒ η) ^ᵒ σ) ≗ᵒ (θ' ++ᵒ η')
++ᵒ-pt {Ψ₀ = []}     hθ hη x         = hη x
++ᵒ-pt {Ψ₀ = _ ∷ Ψ₀} hθ hη here      = hθ here
++ᵒ-pt {Ψ₀ = _ ∷ Ψ₀} hθ hη (there x) = ++ᵒ-pt (λ y → hθ (there y)) hη x

------------------------------------------------------------------------
-- 2. The premises and the conclusion
------------------------------------------------------------------------

module _ {Ψ : List Meta} where

  _^ʷ : OAsg Ψ Δ → OAsg Ψ (Δ ∙)
  (θ ^ʷ) x = w1 (θ x)

  -- a premise's context extension, on the conclusion's context `G`
  ctxK : ∀ {b} → Tele Ψ b → RTm Δ → RTm Δ → OAsg Ψ Δ → RTm Δ
  ctxK ◇       J G θ = G
  ctxK (T ▸ʳ A) J G θ = cext (ctxK T J G θ) (⟪ A ⟫ᴷ J θ)

  -- a judgment premise's index
  premIx : ∀ b → Tele Ψ b → (s : Srt) → Ex Ψ s b → ClE (kcls s) Ψ b → RTm Δ → RTm Δ → OAsg Ψ Δ → RTm Δ
  premIx b T ty e _ J G θ = tyIx (nsucs b J) (ctxK T J G θ) (⟪ e ⟫ᴷ J θ)
  premIx b T tm e A J G θ = tmIx (nsucs b J) (ctxK T J G θ) (⟪ e ⟫ᴷ J θ) (⟪ A ⟫ᴷ J θ)

  conclT : (o : Maybe Srt) → ClE o Ψ zero → RTm Δ → RTm Δ → OAsg Ψ Δ → Tel Δ
  conclT nothing  _ J X θ = tι
  conclT (just s) A J X θ = tσ (⌜Id⌝ (⌜S⌝ s J) X (⟪ A ⟫ᴷ J θ)) tι

  -- a condition's code: a type whose element witnesses it
  condCode : Cond Ψ → RTm Δ → OAsg Ψ Δ → RTm Δ
  condCode (_≐_ {s'} {k} e₁ e₂) J θ = ⌜Id⌝ (⌜S⌝ s' (nsucs k J)) (⟪ e₁ ⟫ᴷ J θ) (⟪ e₂ ⟫ᴷ J θ)
  condCode (side p e)           J θ = sideCode p J (⟪ e ⟫ᴷ J θ)
  condCode (rel r e₁ e₂)        J θ = relCode r J (⟪ e₁ ⟫ᴷ J θ) (⟪ e₂ ⟫ᴷ J θ)

  -- a judgment premise is a RECURSIVE position, a condition a σ
  premsT : List (Prem Ψ) → (o : Maybe Srt) → ClE o Ψ zero → RTm Δ → RTm Δ → RTm Δ → OAsg Ψ Δ → Tel Δ
  premsT []                     s C J G X θ = conclT s C J X θ
  premsT (prem b T s' e A ∷ ps) s C J G X θ = tρ (premIx b T s' e A J G θ) (premsT ps s C J G X θ)
  premsT (cond c ∷ ps)          s C J G X θ = tσ (condCode c J θ) (premsT ps s C (w1 J) (w1 G) (w1 X) (θ ^ʷ))

  -- conditions alone (a contraction's)
  asPrems : List (Cond Ψ) → List (Prem Ψ)
  asPrems []       = []
  asPrems (c ∷ cs) = cond c ∷ asPrems cs

  ctxK-sub : (σ : Sub Δ Θ) {b : ℕ} (T : Tele Ψ b) (J G : RTm Δ) (θ : OAsg Ψ Δ) {θ' : OAsg Ψ Θ} → (θ ^ᵒ σ) ≗ᵒ θ' →
             subTm σ (ctxK T J G θ) ≡ ctxK T (subTm σ J) (subTm σ G) θ'
  ctxK-sub σ ◇       J G θ h = refl
  ctxK-sub σ (T ▸ʳ A) J G θ h = cong₂ cext (ctxK-sub σ T J G θ h) (⟪⟫ᴷ-sub' σ A J θ h)

  premIx-sub : (σ : Sub Δ Θ) (b : ℕ) (T : Tele Ψ b) (s : Srt) (e : Ex Ψ s b) (A : ClE (kcls s) Ψ b)
               (J G : RTm Δ) (θ : OAsg Ψ Δ) {θ' : OAsg Ψ Θ} → (θ ^ᵒ σ) ≗ᵒ θ' →
               subTm σ (premIx b T s e A J G θ) ≡ premIx b T s e A (subTm σ J) (subTm σ G) θ'
  premIx-sub σ b T ty e A J G θ h =
    cong₃ tyIx (nsucs-sub σ b J) (ctxK-sub σ T J G θ h) (⟪⟫ᴷ-sub' σ e J θ h)
  premIx-sub σ b T tm e A J G θ h =
    cong₄ tmIx (nsucs-sub σ b J) (ctxK-sub σ T J G θ h) (⟪⟫ᴷ-sub' σ e J θ h) (⟪⟫ᴷ-sub' σ A J θ h)

  ^ʷ-sub : (σ : Sub Δ Θ) {θ : OAsg Ψ Δ} {θ' : OAsg Ψ Θ} → (θ ^ᵒ σ) ≗ᵒ θ' → ((θ ^ʷ) ^ᵒ extS σ) ≗ᵒ (θ' ^ʷ)
  ^ʷ-sub σ {θ} h x = trans (w1-sub σ (θ x)) (cong w1 (h x))

  condCode-sub : (σ : Sub Δ Θ) (c : Cond Ψ) (J : RTm Δ) (θ : OAsg Ψ Δ) {θ' : OAsg Ψ Θ} → (θ ^ᵒ σ) ≗ᵒ θ' →
                 subTm σ (condCode c J θ) ≡ condCode c (subTm σ J) θ'
  condCode-sub σ (_≐_ {s'} {k} e₁ e₂) J θ h =
    cong₃ ⌜Id⌝ (trans (⌜S⌝-sub σ s' (nsucs k J)) (cong (⌜S⌝ s') (nsucs-sub σ k J)))
               (⟪⟫ᴷ-sub' σ e₁ J θ h) (⟪⟫ᴷ-sub' σ e₂ J θ h)
  condCode-sub σ (side p e) J θ h =
    trans (sideCode-sub σ p J (⟪ e ⟫ᴷ J θ)) (cong (sideCode p (subTm σ J)) (⟪⟫ᴷ-sub' σ e J θ h))
  condCode-sub σ (rel r e₁ e₂) J θ h =
    trans (relCode-sub σ r J (⟪ e₁ ⟫ᴷ J θ) (⟪ e₂ ⟫ᴷ J θ))
          (cong₂ (relCode r (subTm σ J)) (⟪⟫ᴷ-sub' σ e₁ J θ h) (⟪⟫ᴷ-sub' σ e₂ J θ h))

  premsT-sub : (σ : Sub Δ Θ) (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero)
               {J G X : RTm Δ} {θ : OAsg Ψ Δ} {J' G' X' : RTm Θ} {θ' : OAsg Ψ Θ} →
               subTm σ J ≡ J' → subTm σ G ≡ G' → subTm σ X ≡ X' → (θ ^ᵒ σ) ≗ᵒ θ' →
               subTm σ ⌜ premsT ps o C J G X θ ⌝ᵗ ≡ ⌜ premsT ps o C J' G' X' θ' ⌝ᵗ
  premsT-sub σ [] nothing  C refl refl refl h = refl
  premsT-sub σ [] (just s) C {J} {θ = θ} refl refl refl h =
    cong (λ S → dσ S (lam dι)) (cong₃ ⌜Id⌝ (⌜S⌝-sub σ s J) refl (⟪⟫ᴷ-sub' σ C J θ h))
  premsT-sub σ (prem b T s' e A ∷ ps) s C {J} {G} {θ = θ} refl refl refl h =
    cong₂ dρ (premIx-sub σ b T s' e A J G θ h) (premsT-sub σ ps s C refl refl refl h)
  premsT-sub σ (cond c ∷ ps) s C {J} {G} {X} {θ} refl refl refl h =
    cong₂ (λ S B → dσ S (lam B)) (condCode-sub σ c J θ h)
      (premsT-sub (extS σ) ps s C (w1-sub σ J) (w1-sub σ G) (w1-sub σ X) (^ʷ-sub σ {θ} h))

------------------------------------------------------------------------
-- 3. The existential prefix: one σ per metavariable, in order.  Each
--    binder weakens the environment and fills its metavariable's slot
--    (the slots not yet filled hold a placeholder of the right sort)
------------------------------------------------------------------------

setᵒ : ∀ {Ψ m} → Ψ ∋ᴹ m → RTm Δ → OAsg Ψ Δ → OAsg Ψ Δ
setᵒ here      t θ here      = t
setᵒ here      t θ (there y) = θ (there y)
setᵒ (there x) t θ here      = θ here
setᵒ (there x) t θ (there y) = setᵒ x t (λ z → θ (there z)) y

setᵒ-sub : ∀ {Ψ m} (σ : Sub Δ Θ) (x : Ψ ∋ᴹ m) {t : RTm Δ} {t' : RTm Θ} {θ : OAsg Ψ Δ} {θ' : OAsg Ψ Θ} →
           subTm σ t ≡ t' → (θ ^ᵒ σ) ≗ᵒ θ' → (setᵒ x t θ ^ᵒ σ) ≗ᵒ setᵒ x t' θ'
setᵒ-sub σ here      et h here      = et
setᵒ-sub σ here      et h (there y) = h (there y)
setᵒ-sub σ (there x) et h here      = h here
setᵒ-sub σ (there x) et h (there y) = setᵒ-sub σ x et (λ z → h (there z)) y

-- the rule's own metavariables sit after the fields
inr : ∀ Ψ₀ {ms m} → ms ∋ᴹ m → (Ψ₀ ++ ms) ∋ᴹ m
inr []       x = x
inr (_ ∷ Ψ₀) x = there (inr Ψ₀ x)

-- a placeholder of each sort
dummy : Meta → RTm Δ
dummy (mt ty b) = kU
dummy (mt tm b) = knzero
dummy mn        = nzero

dummies : (ms : List Meta) → OAsg ms Δ
dummies (m ∷ ms) here      = dummy m
dummies (m ∷ ms) (there x) = dummies ms x

dummies-sub : (σ : Sub Δ Θ) (ms : List Meta) → (dummies ms ^ᵒ σ) ≗ᵒ dummies ms
dummies-sub σ (mt ty b ∷ ms) here = refl
dummies-sub σ (mt tm b ∷ ms) here = refl
dummies-sub σ (mn ∷ ms)      here = refl
dummies-sub σ (m ∷ ms) (there x)  = dummies-sub σ ms x

module _ {Ψ : List Meta} where

  prefix : (ms : List Meta) → (∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) → List (Prem Ψ) → (o : Maybe Srt) → ClE o Ψ zero →
           RTm Δ → RTm Δ → RTm Δ → OAsg Ψ Δ → Tel Δ
  prefix []       ιᴹ ps s C J G X θ = premsT ps s C J G X θ
  prefix (m ∷ ms) ιᴹ ps s C J G X θ =
    tσ (mcode m J) (prefix ms (λ x → ιᴹ (there x)) ps s C (w1 J) (w1 G) (w1 X) (setᵒ (ιᴹ here) v₀ (θ ^ʷ)))

  prefix-sub : (σ : Sub Δ Θ) (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero)
               {J G X : RTm Δ} {θ : OAsg Ψ Δ} {J' G' X' : RTm Θ} {θ' : OAsg Ψ Θ} →
               subTm σ J ≡ J' → subTm σ G ≡ G' → subTm σ X ≡ X' → (θ ^ᵒ σ) ≗ᵒ θ' →
               subTm σ ⌜ prefix ms ιᴹ ps o C J G X θ ⌝ᵗ ≡ ⌜ prefix ms ιᴹ ps o C J' G' X' θ' ⌝ᵗ
  prefix-sub σ []       ιᴹ ps s C eJ eG eX h = premsT-sub σ ps s C eJ eG eX h
  prefix-sub σ (m ∷ ms) ιᴹ ps s C {J} {G} {X} {θ} refl refl refl h =
    cong₂ (λ S B → dσ S (lam B)) (mcode-sub σ m J)
      (prefix-sub (extS σ) ms (λ x → ιᴹ (there x)) ps s C (w1-sub σ J) (w1-sub σ G) (w1-sub σ X)
                  (setᵒ-sub (extS σ) (ιᴹ here) refl (^ʷ-sub σ {θ} h)))

------------------------------------------------------------------------
-- 4. ★ THE ROW of a rule, and its law, once
------------------------------------------------------------------------

rowOf : ∀ {s} {c : KCon s} → Rule c → RTm Δ → RTm Δ → RTm Δ → RTm Δ → Tel Δ
rowOf {s = s} {c} R q j p cl =
  prefix (metas R) (inr (fms (kfields c))) (prems R) (kcls s) (concl R) j (fst cl) (snd cl)
         (fieldsᵒ (kfields c) p ++ᵒ dummies (metas R))

fieldsᵒ-sub : (σ : Sub Δ Θ) (fs : List (G.Field Srt)) (p : RTm Δ) → (fieldsᵒ fs p ^ᵒ σ) ≗ᵒ fieldsᵒ fs (subTm σ p)
fieldsᵒ-sub σ (G.fld s b ∷ fs) p here      = refl
fieldsᵒ-sub σ (G.fld s b ∷ fs) p (there x) = fieldsᵒ-sub σ fs (snd p) x
fieldsᵒ-sub σ (G.fnat ∷ fs)    p here      = refl
fieldsᵒ-sub σ (G.fnat ∷ fs)    p (there x) = fieldsᵒ-sub σ fs (snd p) x

rowOf-law : ∀ {s} {c : KCon s} (R : Rule c) → TelLaw (rowOf R)
rowOf-law {s = s} {c} R σ q j p cl =
  prefix-sub σ (metas R) (inr (fms (kfields c))) (prems R) (kcls s) (concl R) refl refl refl
    (++ᵒ-pt {θ = fieldsᵒ (kfields c) p} {η = dummies (metas R)} (fieldsᵒ-sub σ (kfields c) p) (dummies-sub σ (metas R)))

------------------------------------------------------------------------
-- 5. ★ THE TYPING: every row is a well-formed telescope, once
------------------------------------------------------------------------

-- what the output must be: nothing without a class (a type rule), a
-- term of the class's sort with one
XOK : Maybe Srt → (Ξ : Ctx) → RTm ⌊ Ξ ⌋ → RTm ⌊ Ξ ⌋ → Set
XOK nothing  Ξ J X = ⊤
XOK (just s) Ξ J X = Ξ ⊢ X ∷ K (srtK s) J

⊢⌜S⌝ : {Ξ : Ctx} (s : Srt) {d : RTm ⌊ Ξ ⌋} → Ξ ⊢ d ∷ El ⌜Nat⌝ → Ξ ⊢ ⌜S⌝ s d ∷ U
⊢⌜S⌝ ty dd = ⊢⌜Ty⌝ dd
⊢⌜S⌝ tm dd = ⊢⌜Tm⌝ dd

toS : {Ξ : Ctx} (s : Srt) {d a : RTm ⌊ Ξ ⌋} → Ξ ⊢ a ∷ K (srtK s) d → Ξ ⊢ a ∷ El (⌜S⌝ s d)
toS ty da = toTy da
toS tm da = toTm da

⊢mcode : {Ξ : Ctx} (m : Meta) {J : RTm ⌊ Ξ ⌋} → Ξ ⊢ J ∷ El ⌜Nat⌝ → Ξ ⊢ mcode m J ∷ U
⊢mcode (mt s b) dJ = ⊢⌜S⌝ s (⊢nsucs b dJ)
⊢mcode mn       dJ = ⊢⌜Nat⌝

-- the variable a σ binds, at its metavariable's type
hereM : {Ξ : Ctx} (m : Meta) {J : RTm ⌊ Ξ ⌋} → (Ξ ▹ El (mcode m J)) ⊢ v₀ ∷ MTy m (w1 J)
hereM {Ξ} (mt ty b) {J} = ⊢-cast (cong (K 0) (nsucs-ren vs b J)) (hereTy {Ξ} {nsucs b J})
hereM {Ξ} (mt tm b) {J} = ⊢-cast (cong (K 1) (nsucs-ren vs b J)) (hereTm {Ξ} {nsucs b J})
hereM mn = ⊢var Bᶜ.here

⊢dummy : {Ξ : Ctx} (m : Meta) {J : RTm ⌊ Ξ ⌋} → Ξ ⊢ J ∷ El ⌜Nat⌝ → Ξ ⊢ dummy m ∷ MTy m J
⊢dummy (mt ty b) dJ = ⊢kU (⊢nsucs b dJ)
⊢dummy (mt tm b) dJ = ⊢knzero (⊢nsucs b dJ)
⊢dummy mn        dJ = toI ⊢nzero

module _ {Ξ : Ctx} {J : RTm ⌊ Ξ ⌋} (dJ : Ξ ⊢ J ∷ El ⌜Nat⌝) where

  ⊢dummies : (ms : List Meta) → OAsg⊢ Ξ J (dummies ms)
  ⊢dummies (m ∷ ms) here      = ⊢dummy m dJ
  ⊢dummies (m ∷ ms) (there x) = ⊢dummies ms x

  ⊢++ᵒ : ∀ {Ψ₀ ms} {θ : OAsg Ψ₀ ⌊ Ξ ⌋} {η : OAsg ms ⌊ Ξ ⌋} → OAsg⊢ Ξ J θ → OAsg⊢ Ξ J η → OAsg⊢ Ξ J (θ ++ᵒ η)
  ⊢++ᵒ {Ψ₀ = []}     dθ dη x         = dη x
  ⊢++ᵒ {Ψ₀ = _ ∷ Ψ₀} dθ dη here      = dθ here
  ⊢++ᵒ {Ψ₀ = _ ∷ Ψ₀} dθ dη (there x) = ⊢++ᵒ {Ψ₀ = Ψ₀} (λ y → dθ (there y)) dη x

  ⊢setᵒ : ∀ {Ψ m} (x : Ψ ∋ᴹ m) {t : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} → Ξ ⊢ t ∷ MTy m J → OAsg⊢ Ξ J θ → OAsg⊢ Ξ J (setᵒ x t θ)
  ⊢setᵒ here      dt dθ here      = dt
  ⊢setᵒ here      dt dθ (there y) = dθ (there y)
  ⊢setᵒ (there x) dt dθ here      = dθ here
  ⊢setᵒ (there x) dt dθ (there y) = ⊢setᵒ x dt (λ z → dθ (there z)) y

  -- the payload's components, at their fields' sorts and depths
  ⊢fieldsᵒ : (fs : List (G.Field Srt)) {a p : RTm ⌊ Ξ ⌋} →
             Ξ ⊢ p ∷ PayV (shOf fs) (a ,ₚ J) (SI 2) (SD KSig) → OAsg⊢ Ξ J (fieldsᵒ fs p)
  ⊢fieldsᵒ (G.fld s b ∷ fs) {a} dp here =
    ⊢atDepthSK {sg = KSig} {a = a} {j = J} {s = srtK s} {k = b} (⊢recFst {sh = shOf fs} dp)
  ⊢fieldsᵒ (G.fld s b ∷ fs) dp (there x) = ⊢fieldsᵒ fs (⊢recSnd {sh = shOf fs} dp) x
  ⊢fieldsᵒ (G.fnat ∷ fs)    dp here      = ⊢natFst {sh = shOf fs} dp
  ⊢fieldsᵒ (G.fnat ∷ fs)    dp (there x) = ⊢fieldsᵒ fs (⊢natSnd {sh = shOf fs} dp) x

-- the environment, one binder deeper
⊢^ʷ : ∀ {Ψ} {Ξ : Ctx} {B : RTy ⌊ Ξ ⌋} {J : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} → OAsg⊢ Ξ J θ → OAsg⊢ (Ξ ▹ B) (w1 J) (θ ^ʷ)
⊢^ʷ {J = J} dθ {mt s b} x = ⊢-cast (cong (K (srtK s)) (nsucs-ren vs b J)) (wkK (dθ x))
⊢^ʷ dθ {mn} x = wkN (dθ x)

⊢X^ʷ : (o : Maybe Srt) {Ξ : Ctx} {B : RTy ⌊ Ξ ⌋} {J X : RTm ⌊ Ξ ⌋} → XOK o Ξ J X → XOK o (Ξ ▹ B) (w1 J) (w1 X)
⊢X^ʷ nothing  _  = tt
⊢X^ʷ (just s) dX = wkK dX

module _ {Ψ : List Meta} where

  module _ {Ξ : Ctx} {J : RTm ⌊ Ξ ⌋} (dJ : Ξ ⊢ J ∷ El ⌜Nat⌝) {θ : OAsg Ψ ⌊ Ξ ⌋} (dθ : OAsg⊢ Ξ J θ) where

    ⊢ctxK : ∀ {b} (T : Tele Ψ b) {G : RTm ⌊ Ξ ⌋} → Ξ ⊢ G ∷ KCtx J → Ξ ⊢ ctxK T J G θ ∷ KCtx (nsucs b J)
    ⊢ctxK ◇                    dG = dG
    ⊢ctxK (_▸ʳ_ {k = k} T A)   dG = ⊢cext (⊢nsucs k dJ) (⊢ctxK T dG) (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ A)

    ⊢premIx : (b : ℕ) (T : Tele Ψ b) (s : Srt) (e : Ex Ψ s b) (A : ClE (kcls s) Ψ b) {G : RTm ⌊ Ξ ⌋} →
              Ξ ⊢ G ∷ KCtx J → Ξ ⊢ premIx b T s e A J G θ ∷ El JT
    ⊢premIx b T ty e A dG = ⊢tyIx (⊢nsucs b dJ) (⊢ctxK T dG) (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e)
    ⊢premIx b T tm e A dG = ⊢tmIx (⊢nsucs b dJ) (⊢ctxK T dG) (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e) (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ A)

    -- (any index: no recursive position)
    okConcl : (o : Maybe Srt) (C : ClE o Ψ zero) {I X : RTm ⌊ Ξ ⌋} → XOK o Ξ J X → TelOK Ξ I (conclT o C J X θ)
    okConcl nothing  C dX = ok-ι
    okConcl (just s) C dX = ok-σ (⊢⌜Id⌝ (⊢⌜S⌝ s dJ) (toS s dX) (toS s (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ C))) ok-ι

    ⊢side : (p : KSide) (e : Ex Ψ (sideS p) (sideK p)) → Ξ ⊢ sideCode p J (⟪ e ⟫ᴷ J θ) ∷ U
    ⊢side no-Nat e = ⊢⌜NNC⌝ dJ (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e)
    ⊢side flat   e = ⊢⌜Flat⌝ dJ (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e)
    ⊢side stkA   e = ⊢⌜StkA⌝ dJ (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e)
    ⊢side stkC   e = ⊢⌜StkC⌝ dJ (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e)

    ⊢rel : (r : KRel) (e₁ : Ex Ψ (relS r) (relK₁ r)) (e₂ : Ex Ψ (relS r) (relK₂ r)) →
           Ξ ⊢ relCode r J (⟪ e₁ ⟫ᴷ J θ) (⟪ e₂ ⟫ᴷ J θ) ∷ U
    ⊢rel (pwBodyOf k) e₁ e₂ = ⊢⌜Pw⌝ (⊢nsucs k dJ) (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e₁) (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e₂)

    ⊢cond : (c : Cond Ψ) → Ξ ⊢ condCode c J θ ∷ U
    ⊢cond (_≐_ {s'} {k} e₁ e₂) =
      ⊢⌜Id⌝ (⊢⌜S⌝ s' (⊢nsucs k dJ)) (toS s' (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e₁)) (toS s' (⊢⟪⟫ᴷ {J = J} dJ {θ = θ} dθ e₂))
    ⊢cond (side p e)    = ⊢side p e
    ⊢cond (rel r e₁ e₂) = ⊢rel r e₁ e₂

  okPrems : (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero)
            {Ξ : Ctx} {J G X : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} →
            Ξ ⊢ J ∷ El ⌜Nat⌝ → Ξ ⊢ G ∷ KCtx J → XOK o Ξ J X → OAsg⊢ Ξ J θ →
            TelOK Ξ JT (premsT ps o C J G X θ)
  okPrems [] s C {J = J} {θ = θ} dJ dG dX dθ = okConcl dJ {θ = θ} dθ s C dX
  okPrems (prem b T s' e A ∷ ps) s C {J = J} {θ = θ} dJ dG dX dθ =
    ok-ρ (⊢premIx dJ {θ = θ} dθ b T s' e A dG) (okPrems ps s C dJ dG dX dθ)
  okPrems (cond c ∷ ps) s C {J = J} {θ = θ} dJ dG dX dθ =
    okσJ (⊢cond dJ {θ = θ} dθ c) (okPrems ps s C (wkN dJ) (wkG dG) (⊢X^ʷ s dX) (⊢^ʷ {θ = θ} dθ))

  -- conditions alone: at ANY index, in no context
  okConds : (cs : List (Cond Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero)
            {Ξ : Ctx} {I J G X : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} →
            Ξ ⊢ J ∷ El ⌜Nat⌝ → XOK o Ξ J X → OAsg⊢ Ξ J θ → TelOK Ξ I (premsT (asPrems cs) o C J G X θ)
  okConds []       o C {θ = θ} dJ dX dθ = okConcl dJ {θ = θ} dθ o C dX
  okConds (c ∷ cs) o C {θ = θ} dJ dX dθ =
    ok-σ (⊢cond dJ {θ = θ} dθ c) (okConds cs o C (wkN dJ) (⊢X^ʷ o dX) (⊢^ʷ {θ = θ} dθ))

  -- ★ the existential prefix, at a CLOSED index, for any invariant of
  --   (J, G, X) that weakening keeps, given its tail
  module _ {I : ∀ {Δ} → RTm Δ} (I-ren : ∀ {Δ Θ} (ρ : Ren Δ Θ) → renTm ρ (I {Δ}) ≡ I)
           (Inv : (Ξ : Ctx) → RTm ⌊ Ξ ⌋ → RTm ⌊ Ξ ⌋ → RTm ⌊ Ξ ⌋ → Set)
           (wkInv : ∀ {Ξ B J G X} → Inv Ξ J G X → Inv (Ξ ▹ B) (w1 J) (w1 G) (w1 X)) where

    okPrefixAt : (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero) →
                 (∀ {Ξ J G X} {θ : OAsg Ψ ⌊ Ξ ⌋} → Ξ ⊢ J ∷ El ⌜Nat⌝ → Inv Ξ J G X → OAsg⊢ Ξ J θ → TelOK Ξ I (premsT ps o C J G X θ)) →
                 {Ξ : Ctx} {J G X : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} →
                 Ξ ⊢ J ∷ El ⌜Nat⌝ → Inv Ξ J G X → OAsg⊢ Ξ J θ → TelOK Ξ I (prefix ms ιᴹ ps o C J G X θ)
    okPrefixAt []       ιᴹ ps o C tl dJ dI dθ = tl dJ dI dθ
    okPrefixAt (m ∷ ms) ιᴹ ps o C tl {Ξ} {J = J} {θ = θ} dJ dI dθ =
      ok-σ (⊢mcode m dJ)
        (subst (λ Y → TelOK (Ξ ▹ El (mcode m J)) Y _) (sym (I-ren vs))
          (okPrefixAt ms (λ x → ιᴹ (there x)) ps o C tl (wkN dJ) (wkInv dI)
                      (⊢setᵒ (wkN dJ) (ιᴹ here) {θ = θ ^ʷ} (hereM m {J}) (⊢^ʷ {θ = θ} dθ))))

  -- a typing rule's: the context and the output are well-formed
  okPrefix : (ms : List Meta) (ιᴹ : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (ps : List (Prem Ψ)) (o : Maybe Srt) (C : ClE o Ψ zero)
             {Ξ : Ctx} {J G X : RTm ⌊ Ξ ⌋} {θ : OAsg Ψ ⌊ Ξ ⌋} →
             Ξ ⊢ J ∷ El ⌜Nat⌝ → Ξ ⊢ G ∷ KCtx J → XOK o Ξ J X → OAsg⊢ Ξ J θ →
             TelOK Ξ JT (prefix ms ιᴹ ps o C J G X θ)
  okPrefix ms ιᴹ ps o C dJ dG dX dθ =
    okPrefixAt JT-ren (λ Ξ J G X → (Ξ ⊢ G ∷ KCtx J) × XOK o Ξ J X) (λ { (dG , dX) → wkG dG , ⊢X^ʷ o dX })
               ms ιᴹ ps o C (λ { dJ (dG , dX) dθ → okPrems ps o C dJ dG dX dθ }) dJ (dG , dX) dθ

-- ★ every rule's row is a well-formed telescope
xok : (s : Srt) {Ξ : Ctx} {j cl : RTm ⌊ Ξ ⌋} → Ξ ⊢ cl ∷ El (CTat ((tag (srtK s)) ,ₚ j)) → XOK (kcls s) Ξ j (snd cl)
xok ty dc = tt
xok tm dc = ⊢tyOf dc

okRow : ∀ {s} {c : KCon s} (R : Rule c) {Ξ : Ctx} {q j p cl : RTm ⌊ Ξ ⌋} →
        Ξ ⊢ j ∷ El ⌜Nat⌝ → Ξ ⊢ p ∷ PayV (kshape c) ((tag (srtK s)) ,ₚ j) (SI 2) (SD KSig) →
        Ξ ⊢ cl ∷ El (CTat ((tag (srtK s)) ,ₚ j)) → TelOK Ξ JT (rowOf R q j p cl)
okRow {s} {c} R {j = j} {p} dj dp dc =
  okPrefix (metas R) (inr (fms (kfields c))) (prems R) (kcls s) (concl R) dj (⊢ctxOf dc) (xok s dc)
    (⊢++ᵒ dj {θ = fieldsᵒ (kfields c) p} (⊢fieldsᵒ dj (kfields c) dp) (⊢dummies dj (metas R)))
