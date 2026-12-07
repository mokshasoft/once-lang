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
module DirectedHoTT.Examples.Knot.RuleRow (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Rules
  using ( Meta; mt; mn; _∋ᴹ_; here; there; Ex; _++_; fms; Rule; metas; prems; concl; Prem; prem; _≐_; side
        ; Tele; ◇; KSide; no-Nat; flat; rules; ClE; kcls )
  renaming ( _▸_ to _▸ʳ_ )
import DirectedHoTT.Spec.Bind as G
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( nsucs; nsucs-sub )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( v₀ )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Tel; tι; tσ; tρ; ⌜_⌝ᵗ )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( ⌜Ty⌝; ⌜Ty⌝-sub; cext )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( ⌜Tm⌝; ⌜Tm⌝-sub; tmIx; tyIx; TelLaw )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( w1; w1-sub )
open import DirectedHoTT.Examples.Knot.Preds 𝒮 wf core using ( ⌜Flat⌝; ⌜Flat⌝-sub; ⌜NNC⌝; ⌜NNC⌝-sub )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf
  using ( OAsg; _^ᵒ_; _≗ᵒ_; ⟪_⟫ᴷ; ⟪⟫ᴷ-sub'; CONSᵒ; WKN )
open import DirectedHoTT.Examples.Knot.Sub 𝒮 wf using ( trav )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( kU; knzero )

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

sideCode-sub : (σ : Sub Δ Θ) (p : KSide) (J c : RTm Δ) → subTm σ (sideCode p J c) ≡ sideCode p (subTm σ J) (subTm σ c)
sideCode-sub σ no-Nat J c = ⌜NNC⌝-sub σ J c
sideCode-sub σ flat   J c = ⌜Flat⌝-sub σ J c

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

  conclT : (s : Srt) → ClE (kcls s) Ψ zero → RTm Δ → RTm Δ → OAsg Ψ Δ → Tel Δ
  conclT ty _ J X θ = tι
  conclT tm A J X θ = tσ (⌜Id⌝ (⌜Ty⌝ J) X (⟪ A ⟫ᴷ J θ)) tι

  premsT : List (Prem Ψ) → (s : Srt) → ClE (kcls s) Ψ zero → RTm Δ → RTm Δ → RTm Δ → OAsg Ψ Δ → Tel Δ
  premsT []                         s C J G X θ = conclT s C J X θ
  premsT (prem b T s' e A ∷ ps)     s C J G X θ = tρ (premIx b T s' e A J G θ) (premsT ps s C J G X θ)
  premsT (_≐_ {s'} {k} e₁ e₂ ∷ ps)  s C J G X θ =
    tσ (⌜Id⌝ (⌜S⌝ s' (nsucs k J)) (⟪ e₁ ⟫ᴷ J θ) (⟪ e₂ ⟫ᴷ J θ)) (premsT ps s C (w1 J) (w1 G) (w1 X) (θ ^ʷ))
  premsT (side p e ∷ ps)            s C J G X θ =
    tσ (sideCode p J (⟪ e ⟫ᴷ J θ)) (premsT ps s C (w1 J) (w1 G) (w1 X) (θ ^ʷ))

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

  premsT-sub : (σ : Sub Δ Θ) (ps : List (Prem Ψ)) (s : Srt) (C : ClE (kcls s) Ψ zero)
               {J G X : RTm Δ} {θ : OAsg Ψ Δ} {J' G' X' : RTm Θ} {θ' : OAsg Ψ Θ} →
               subTm σ J ≡ J' → subTm σ G ≡ G' → subTm σ X ≡ X' → (θ ^ᵒ σ) ≗ᵒ θ' →
               subTm σ ⌜ premsT ps s C J G X θ ⌝ᵗ ≡ ⌜ premsT ps s C J' G' X' θ' ⌝ᵗ
  premsT-sub σ [] ty C refl refl refl h = refl
  premsT-sub σ [] tm C {J} {θ = θ} refl refl refl h =
    cong (λ S → dσ S (lam dι)) (cong₃ ⌜Id⌝ (⌜Ty⌝-sub σ J) refl (⟪⟫ᴷ-sub' σ C J θ h))
  premsT-sub σ (prem b T s' e A ∷ ps) s C {J} {G} {θ = θ} refl refl refl h =
    cong₂ dρ (premIx-sub σ b T s' e A J G θ h) (premsT-sub σ ps s C refl refl refl h)
  premsT-sub σ (_≐_ {s'} {k} e₁ e₂ ∷ ps) s C {J} {G} {X} {θ} refl refl refl h =
    cong₂ (λ S B → dσ S (lam B))
      (cong₃ ⌜Id⌝ (trans (⌜S⌝-sub σ s' (nsucs k J)) (cong (⌜S⌝ s') (nsucs-sub σ k J)))
                  (⟪⟫ᴷ-sub' σ e₁ J θ h) (⟪⟫ᴷ-sub' σ e₂ J θ h))
      (premsT-sub (extS σ) ps s C (w1-sub σ J) (w1-sub σ G) (w1-sub σ X) (^ʷ-sub σ {θ} h))
  premsT-sub σ (side p e ∷ ps) s C {J} {G} {X} {θ} refl refl refl h =
    cong₂ (λ S B → dσ S (lam B))
      (trans (sideCode-sub σ p J (⟪ e ⟫ᴷ J θ)) (cong (sideCode p (subTm σ J)) (⟪⟫ᴷ-sub' σ e J θ h)))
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

  prefix : (ms : List Meta) → (∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) → List (Prem Ψ) → (s : Srt) → ClE (kcls s) Ψ zero →
           RTm Δ → RTm Δ → RTm Δ → OAsg Ψ Δ → Tel Δ
  prefix []       ι ps s C J G X θ = premsT ps s C J G X θ
  prefix (m ∷ ms) ι ps s C J G X θ =
    tσ (mcode m J) (prefix ms (λ x → ι (there x)) ps s C (w1 J) (w1 G) (w1 X) (setᵒ (ι here) v₀ (θ ^ʷ)))

  prefix-sub : (σ : Sub Δ Θ) (ms : List Meta) (ι : ∀ {m} → ms ∋ᴹ m → Ψ ∋ᴹ m) (ps : List (Prem Ψ)) (s : Srt) (C : ClE (kcls s) Ψ zero)
               {J G X : RTm Δ} {θ : OAsg Ψ Δ} {J' G' X' : RTm Θ} {θ' : OAsg Ψ Θ} →
               subTm σ J ≡ J' → subTm σ G ≡ G' → subTm σ X ≡ X' → (θ ^ᵒ σ) ≗ᵒ θ' →
               subTm σ ⌜ prefix ms ι ps s C J G X θ ⌝ᵗ ≡ ⌜ prefix ms ι ps s C J' G' X' θ' ⌝ᵗ
  prefix-sub σ []       ι ps s C eJ eG eX h = premsT-sub σ ps s C eJ eG eX h
  prefix-sub σ (m ∷ ms) ι ps s C {J} {G} {X} {θ} refl refl refl h =
    cong₂ (λ S B → dσ S (lam B)) (mcode-sub σ m J)
      (prefix-sub (extS σ) ms (λ x → ι (there x)) ps s C (w1-sub σ J) (w1-sub σ G) (w1-sub σ X)
                  (setᵒ-sub (extS σ) (ι here) refl (^ʷ-sub σ {θ} h)))

------------------------------------------------------------------------
-- 4. ★ THE ROW of a rule, and its law, once
------------------------------------------------------------------------

rowOf : ∀ {s} {c : KCon s} → Rule c → RTm Δ → RTm Δ → RTm Δ → RTm Δ → Tel Δ
rowOf {s = s} {c} R q j p cl =
  prefix (metas R) (inr (fms (kfields c))) (prems R) s (concl R) j (fst cl) (snd cl)
         (fieldsᵒ (kfields c) p ++ᵒ dummies (metas R))

fieldsᵒ-sub : (σ : Sub Δ Θ) (fs : List (G.Field Srt)) (p : RTm Δ) → (fieldsᵒ fs p ^ᵒ σ) ≗ᵒ fieldsᵒ fs (subTm σ p)
fieldsᵒ-sub σ (G.fld s b ∷ fs) p here      = refl
fieldsᵒ-sub σ (G.fld s b ∷ fs) p (there x) = fieldsᵒ-sub σ fs (snd p) x
fieldsᵒ-sub σ (G.fnat ∷ fs)    p here      = refl
fieldsᵒ-sub σ (G.fnat ∷ fs)    p (there x) = fieldsᵒ-sub σ fs (snd p) x

rowOf-law : ∀ {s} {c : KCon s} (R : Rule c) → TelLaw (rowOf R)
rowOf-law {s = s} {c} R σ q j p cl =
  prefix-sub σ (metas R) (inr (fms (kfields c))) (prems R) s (concl R) refl refl refl
    (++ᵒ-pt {θ = fieldsᵒ (kfields c) p} {η = dummies (metas R)} (fieldsᵒ-sub σ (kfields c) p) (dummies-sub σ (metas R)))

------------------------------------------------------------------------
-- 5. ★ THE GATE: `⊢app`'s row is the generated one, up to the
--    conclusion's instantiation (the generator's opaque `sub0`, which is
--    `trav … (SINGLE J u)`; the reading's is `trav … (CONS J J u (WKN 0))`,
--    the same environment after one β)
------------------------------------------------------------------------

module Gate where
  open import DirectedHoTT.Examples.Knot.JudgeRowsGen 𝒮 wf core using ( T⊢appA )

  gate-app : (q j p cl : RTm Δ) →
    let J = w1 (w1 j) ; F1 = w1 (w1 (fst (snd p))) in
    rowOf (rules `app tt) q j p cl
      ≡ tσ (⌜Ty⌝ j) (tσ (⌜Ty⌝ (nsuc (w1 j)))
          (T⊢appA J (w1 (w1 (fst cl))) (w1 (w1 (snd cl))) (w1 (w1 (fst p))) F1 (w1 v₀) v₀
                  (trav 0 (nsuc J) v₀ J (CONSᵒ J J F1 (WKN 0))) (⌜Ty⌝ J)))
  gate-app q j p cl = refl
