-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · KNOT — ★★ STAGE d3b (SPIKE-GENERIC-SYNTAX §7.4): the object
-- reading of a rule expression AGREES with the quotation of its Spec
-- reading, once:
--
--   ⟪ e ⟫ᴷ (dep Γ) (quote ∘ θ)  ⟶*  quote (⟪ e ⟫ θ)
--
-- one recursion on expressions (the former case is ONE clause, because
-- the quotation is generic, `Knot/Quote`).  The metavariable cases are the
-- operations' agreements: weakening (`wk-agree`), a lift of `wkN k`
-- (`sub-agree` at `repS-lift`), an instantiation (`sub-agree` at the
-- `CONS` chain, which represents `msub`).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.RuleAgree (𝒮 : Defs) (wf : WfK 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
import DirectedHoTT.Spec.Bind as G
open G using ( _⋯_ )
open import DirectedHoTT.Spec.Rules
  using ( Meta; mt; mn; _∋ᴹ_; here; there; Ex; ExF; MArgs; lv; mvi; mvw⁰; mvw¹; mvw²; mv; node; op; ⟨⟩; _,ᶠ_; _∷ⁿᶠ_
        ; []ᵐ; _,ᵐ_; Asg; _∷ᵃ_; _∷ₙ_; look; ⟪_⟫; ⟪_⟫ᶠ; msub; wkⁿ; lift; wkN; consS )
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( ⟶*-trans; ⟶*-con; ⟶*-pairˡ; ⟶*-pairʳ; ⟶*-appˡ; ⟶*-ielimᵗ )
open import DirectedHoTT.Metatheory.Fundamental.Syntactic 𝒮 using ( ⟨_⟩ᵣ; subTm-var; subTy-var )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( nsucs )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( v₀ )
open import DirectedHoTT.Lib.NatNum 𝒮 (Defs.size 𝒮) using ( num )
open import DirectedHoTT.Examples.Knot.Quote 𝒮 wf using ( quoteᴷ; quoteᴷᶠ; dep; dep-⋯; quoteVar; quoteℕ )
open import DirectedHoTT.Examples.Knot.Sub 𝒮 wf using ( trav; vnode )
import DirectedHoTT.Examples.Knot.Ren 𝒮 wf as KR
open import DirectedHoTT.Examples.Knot.SubAgree 𝒮 wf using ( RepS; module ES; repS-lift; sub-agree-ty; sub-agree-tm )
open import DirectedHoTT.Examples.Knot.OpAgree 𝒮 wf using ( wk-agree-ty; wk-agree-tm )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf
  using ( OAsg; ⟪_⟫ᴷ; ⟪_⟫ᴷᶠ; envK; finK; fsucs; fsucs-sub; WKN; wks; LIFTᵒ; CONSᵒ )

private
  variable
    Γ Δ Θ : Cx

  ⟶≡ : {t u u' : RTm Θ} → u ≡ u' → t ⟶* u → t ⟶* u'
  ⟶≡ refl r = r

  qcong : ∀ {s} {t t' : G.Tm KBSig s Γ} → t ≡ t' → quoteᴷ t {Θ} ≡ quoteᴷ t'
  qcong refl = refl

------------------------------------------------------------------------
-- 1. The quoted assignment, and the pieces that are equal on the nose
------------------------------------------------------------------------

lookₙ : ∀ {Ψ} → Ψ ∋ᴹ mn → Asg Γ Ψ → ℕ
lookₙ here      (n ∷ₙ θ) = n
lookₙ (there x) (_ ∷ᵃ θ) = lookₙ x θ
lookₙ (there x) (_ ∷ₙ θ) = lookₙ x θ

qθ : ∀ {Ψ} → Asg Γ Ψ → OAsg Ψ Θ
qθ θ {mt s b} x = quoteᴷ (look x θ)
qθ θ {mn}     x = quoteℕ (lookₙ x θ)

finK-q : ∀ {k} (x : Var (ε ⋯ k)) → finK {Θ} x ≡ quoteVar (lift {Γ} k x)
finK-q {k = suc k} vz     = refl
finK-q {k = suc k} (vs x) = cong fsuc (finK-q x)

fsucs-q : (k : ℕ) (x : Var Γ) → fsucs k (quoteVar x {Θ}) ≡ quoteVar (wkN k x)
fsucs-q zero    x = refl
fsucs-q (suc k) x = cong fsuc (fsucs-q k x)

num-q : (n : ℕ) → num n ≡ quoteℕ n {Θ}
num-q zero    = refl
num-q (suc n) = cong nsuc (num-q n)

------------------------------------------------------------------------
-- 2. The operations, at both sorts
------------------------------------------------------------------------

trav-congᵗ : {s : ℕ} {d e f t t' : RTm Θ} → t ⟶* t' → trav s d t e f ⟶* trav s d t' e f
trav-congᵗ r = ⟶*-appˡ (⟶*-appˡ (⟶*-ielimᵗ r))

opaque
  unfolding KR.wk
  wk-congᵗ : {s : ℕ} {d t t' : RTm Θ} → t ⟶* t' → KR.wk s d t ⟶* KR.wk s d t'
  wk-congᵗ r = ⟶*-appˡ (⟶*-appˡ (⟶*-ielimᵗ r))

wk-agree-s : (s : Srt) (t : G.Tm KBSig s Γ) → KR.wk (srtK s) (dep Γ) (quoteᴷ t {Θ}) ⟶* quoteᴷ (KT.ren vs t)
wk-agree-s ty t = wk-agree-ty t
wk-agree-s tm t = wk-agree-tm t

sub-agree-s : (s : Srt) (t : G.Tm KBSig s Γ) {σ : Sub Γ Δ} {f : RTm Θ} → RepS σ f →
              trav (srtK s) (dep Γ) (quoteᴷ t) (dep Δ) f ⟶* quoteᴷ (KT.sub σ t)
sub-agree-s ty t r = sub-agree-ty t r
sub-agree-s tm t r = sub-agree-tm t r

ren-as-sub : (s : Srt) (ρ : Ren Γ Δ) (t : G.Tm KBSig s Γ) → KT.sub ⟨ ρ ⟩ᵣ t ≡ KT.ren ρ t
ren-as-sub ty ρ t = subTy-var ρ t
ren-as-sub tm ρ t = subTm-var ρ t

-- `k` weakenings, one at a time
wks-agree : (s : Srt) (k : ℕ) (t : G.Tm KBSig s Γ) → wks k (srtK s) (dep Γ) (quoteᴷ t {Θ}) ⟶* quoteᴷ (wkⁿ k t)
wks-agree s zero    t = done
wks-agree {Γ = Γ} s (suc k) t =
  ⟶*-trans (wk-congᵗ (wks-agree s k t))
    (subst (λ d → KR.wk (srtK s) d (quoteᴷ (wkⁿ k t)) ⟶* quoteᴷ (KT.ren vs (wkⁿ k t))) (dep-⋯ Γ k) (wk-agree-s s (wkⁿ k t)))

-- `WKN k` represents `wkN k`
repS-WKN : (k : ℕ) → RepS {Γ} {Γ ⋯ k} {Θ} ⟨ wkN k ⟩ᵣ (WKN k)
repS-WKN k x = step (β _ _) (⟶≡ (cong vnode (trans (fsucs-sub (single (quoteVar x)) k v₀) (fsucs-q k x))) done)

-- a lift of a renaming, as the substitution's lift
lift-pt : (ρ : Ren Γ Δ) (x : Var (Γ ∙)) → extS ⟨ ρ ⟩ᵣ x ≡ ⟨ extR ρ ⟩ᵣ x
lift-pt ρ vz     = refl
lift-pt ρ (vs x) = refl

lift2-pt : (ρ : Ren Γ Δ) (x : Var ((Γ ∙) ∙)) → extS (extS ⟨ ρ ⟩ᵣ) x ≡ ⟨ extR (extR ρ) ⟩ᵣ x
lift2-pt ρ vz          = refl
lift2-pt ρ (vs vz)     = refl
lift2-pt ρ (vs (vs x)) = refl

sub-cong-s : (s : Srt) {σ σ' : Sub Γ Δ} → (∀ x → σ x ≡ σ' x) → (t : G.Tm KBSig s Γ) → KT.sub σ t ≡ KT.sub σ' t
sub-cong-s ty h t = subTy-cong h t
sub-cong-s tm h t = subTm-cong h t

------------------------------------------------------------------------
-- 3. ★ THE AGREEMENT, once
------------------------------------------------------------------------

-- a Knot assignment that REDUCES to the quoted one (the row reads its
-- fields through projections of the payload, `fst`/`snd`)
QRed : ∀ {Ψ} → OAsg Ψ Θ → Asg Γ Ψ → Set
QRed {Ψ = Ψ} θK θ = ∀ {s b} (x : Ψ ∋ᴹ mt s b) → θK x ⟶* quoteᴷ (look x θ)

wks-congᵗ : (k s : ℕ) {d t t' : RTm Θ} → t ⟶* t' → wks k s d t ⟶* wks k s d t'
wks-congᵗ zero    s r = r
wks-congᵗ (suc k) s r = wk-congᵗ (wks-congᵗ k s r)

read-agree'  : ∀ {Ψ s k} (e : Ex Ψ s k) (θ : Asg Γ Ψ) {θK : OAsg Ψ Θ} → QRed θK θ → ⟪ e ⟫ᴷ (dep Γ) θK ⟶* quoteᴷ (⟪ e ⟫ θ)
read-agreeᶠ' : ∀ {Ψ k fs} (es : ExF Ψ k fs) (θ : Asg Γ Ψ) {θK : OAsg Ψ Θ} → QRed θK θ → ⟪ es ⟫ᴷᶠ (dep Γ) θK ⟶* quoteᴷᶠ fs (⟪ es ⟫ᶠ θ)
repS-env'    : ∀ {Ψ k j} (as : MArgs Ψ k j) (θ : Asg Γ Ψ) {θK : OAsg Ψ Θ} → QRed θK θ → RepS (msub as θ) (envK as (dep Γ) θK)

read-agree' {Γ = Γ} (lv {k = k} x) θ h = ⟶≡ (cong vnode (finK-q {Γ = Γ} x)) done
read-agree' (mvi m) θ h = h m
read-agree' (mvw⁰ {s} k m) θ h = ⟶*-trans (wks-congᵗ k (srtK s) (h m)) (wks-agree s k (look m θ))
read-agree' {Γ = Γ} (mvw¹ {s} k m) θ h =
  ⟶*-trans (trav-congᵗ (h m))
  (subst (λ d → trav (srtK s) (nsuc (dep Γ)) (quoteᴷ (look m θ)) (nsuc d) (LIFTᵒ d (dep Γ) (WKN k)) ⟶* quoteᴷ (KT.ren (extR (wkN k)) (look m θ)))
        (dep-⋯ Γ k)
        (⟶≡ (qcong (trans (sub-cong-s s (lift-pt (wkN k)) (look m θ)) (ren-as-sub s (extR (wkN k)) (look m θ))))
             (sub-agree-s s (look m θ) (repS-lift (repS-WKN k)))))
read-agree' {Γ = Γ} (mvw² {s} k m) θ h =
  ⟶*-trans (trav-congᵗ (h m))
  (subst (λ d → trav (srtK s) (nsuc (nsuc (dep Γ))) (quoteᴷ (look m θ)) (nsuc (nsuc d))
                    (LIFTᵒ (nsuc d) (nsuc (dep Γ)) (LIFTᵒ d (dep Γ) (WKN k)))
               ⟶* quoteᴷ (KT.ren (extR (extR (wkN k))) (look m θ)))
        (dep-⋯ Γ k)
        (⟶≡ (qcong (trans (sub-cong-s s (lift2-pt (wkN k)) (look m θ)) (ren-as-sub s (extR (extR (wkN k))) (look m θ))))
             (sub-agree-s s (look m θ) (repS-lift (repS-lift (repS-WKN k))))))
read-agree' {Γ = Γ} (mv {s} {k} {j} m as) θ {θK} h =
  ⟶*-trans (trav-congᵗ (h m))
  (subst₂ (λ d e → trav (srtK s) d (quoteᴷ (look m θ)) e (envK as (dep Γ) θK) ⟶* quoteᴷ (KT.sub (msub as θ) (look m θ)))
         (dep-⋯ Γ j) (dep-⋯ Γ k)
         (sub-agree-s s (look m θ) (repS-env' as θ h)))
  where
    subst₂ : {A B : Set} (P : A → B → Set) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → P a b → P a' b'
    subst₂ P refl refl x = x
read-agree' (node c es) θ h = ⟶*-con (⟶*-pairʳ (read-agreeᶠ' es θ h))
read-agree' (op () e) θ h

read-agreeᶠ' ⟨⟩ θ h = done
read-agreeᶠ' (_,ᶠ_ {b = zero} e es) θ h =
  ⟶*-trans (⟶*-pairˡ (read-agree' e θ h)) (⟶*-pairʳ (read-agreeᶠ' es θ h))
read-agreeᶠ' (_,ᶠ_ {b = suc zero} e es) θ h =
  ⟶*-trans (⟶*-pairˡ (read-agree' e θ h)) (⟶*-pairʳ (read-agreeᶠ' es θ h))
read-agreeᶠ' (_,ᶠ_ {b = suc (suc zero)} e es) θ h =
  ⟶*-trans (⟶*-pairˡ (read-agree' e θ h)) (⟶*-pairʳ (read-agreeᶠ' es θ h))
read-agreeᶠ' (_,ᶠ_ {b = suc (suc (suc b))} {sm = ()} e es) θ h
read-agreeᶠ' (n ∷ⁿᶠ es) θ h = ⟶≡ (cong (λ z → pair z _) (num-q n)) (⟶*-pairʳ (read-agreeᶠ' es θ h))

repS-env' {k = k} []ᵐ θ h = repS-WKN k
repS-env' (as ,ᵐ a) θ h vz     = ⟶*-trans ES.cons-z (read-agree' a θ h)
repS-env' (as ,ᵐ a) θ h (vs x) = ⟶*-trans ES.cons-s (repS-env' as θ h x)

-- ★ at the quoted assignment itself
read-agree : ∀ {Ψ s k} (e : Ex Ψ s k) (θ : Asg Γ Ψ) → ⟪ e ⟫ᴷ (dep Γ) (qθ θ) ⟶* quoteᴷ (⟪ e ⟫ θ) {Θ}
read-agree e θ = read-agree' e θ (λ x → done)
