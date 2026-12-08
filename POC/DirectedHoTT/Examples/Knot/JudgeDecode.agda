-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import Agda.Builtin.Nat using () renaming ( Nat to ℕ )
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.JudgeDecode (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) (𝓃 : ℕ) where

------------------------------------------------------------------------
-- ★ PLAN-FAITHFUL F6 — THE TYPING JUDGEMENTS ARE EXACT: the converse of
-- `TypingAgree`.  A closed normal inhabitant of the Knot's typing family
-- at a quoted judgement decodes to a Spec derivation.
--
-- ★ STAGE d4 (SPIKE-GENERIC-SYNTAX §7.4): ONE dispatcher.  The subject's
-- head selects the row (`rows-dec`); at a former with rules the row is
-- its rules' (`rowAtV`), each decoded by `RuleDecode.decRow`, then — at a
-- term — conversion (`dconvAt`).  The variable and `ref` rows are
-- `JudgeDecodeHand`'s.  Well-founded on the inhabitant's size.
------------------------------------------------------------------------

open import DirectedHoTT.Prelude using ( _≡_; refl; sym; subst; Σ; _,_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open G using ( ⟨⟩; _,ᶠ_ )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
import DirectedHoTT.Spec.Typing 𝒮 𝓃 as ᴺ
open ᴺ using () renaming ( _⊢_∷_ to _⊢ᴺ_∷_; _⊢ty_ to _⊢tyᴺ_ )
open ᴺ.Jdg using () renaming ( J to Jᴺ )
open import DirectedHoTT.Spec.Rules using ( RIx; ClM; kcls )
open import DirectedHoTT.Metatheory.RedCong 𝒮 using ( red→≅ᵀ; ⟶ᵀ*-El )
open import DirectedHoTT.Metatheory.LogicalRelation 𝒮 using ( IsNormal )
open import DirectedHoTT.Metatheory.Canonicity 𝒮 wf using ( sz; _≤_; ≤-refl )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( conₗ; tag; _,ₚ_ ) renaming ( [] to []ᶜ; _∷_ to _∷ᶜ_ )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( ⌜_⌝ᵗ )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( atᵍ; atʰ )
open import DirectedHoTT.Lib.Decode 𝒮 wf using ( rows-dec; pay-σ; _▷_ )
open import DirectedHoTT.Lib.Size 𝒮 wf using ( Acc; acc; <-wf )
open import DirectedHoTT.Lib.RowsElim 𝒮 wf using ( Handlers<; rows-elim< )
open import DirectedHoTT.Examples.Knot.Terms 𝒮 wf using ( quoteTy; quoteTm )
open import DirectedHoTT.Examples.Knot.Quote 𝒮 wf using ( dep; quoteᴷ; quoteᴷᶠ; quoteℕ; quoteVar )
open import DirectedHoTT.Examples.Knot.Ctx 𝒮 wf using ( quoteCtx )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( JT; tyIx; tmIx; ixJ )
open import DirectedHoTT.Examples.Knot.Judge 𝒮 wf core using ( D⊢; fibK )
open import DirectedHoTT.Examples.Knot.JudgeConv 𝒮 wf core using ( TCVat; El-⌜∋⌝ )
open import DirectedHoTT.Examples.Knot.RefJudge 𝒮 wf core using ( T⊢ref )
open import DirectedHoTT.Examples.Knot.LookupDecode 𝒮 wf using ( decLk )
open import DirectedHoTT.Examples.Knot.QuoteSig 𝒮 wf using ( tN )
open import DirectedHoTT.Examples.Knot.Lookup 𝒮 wf using ( rows )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix )
open import DirectedHoTT.Examples.Knot.JudgeRows 𝒮 wf core
  using ( T⊢var; varCs; RowAt; at-ref; at-rule; rowAtV; ruleCs; tailC; allR )
open import DirectedHoTT.Examples.Knot.RuleEncode 𝒮 wf core using ( fibC; ∋R )
open import DirectedHoTT.Examples.Knot.RuleDecode 𝒮 wf core 𝓃 using ( ixS; quoteCl; IHS; module Dec )
open import DirectedHoTT.Examples.Knot.JudgeDecodeBase 𝒮 wf core 𝓃 using ( IHTy; IHTm; dconvAt )
open import DirectedHoTT.Examples.Knot.JudgeDecodeHand 𝒮 wf core 𝓃 using ( jdref )

private
  D : RTm ε
  D = D⊢ (tN 𝓃)

  -- a judgement's index IS the fibre's at its subject
  ixQ : (s : Srt) {Γ : Cx} (Cl : ClM (kcls s) Γ) {j g t : RTm ε} →
        ixS s j g t (quoteCl (kcls s) Cl) ≡ ixJ ((tag (srtK s)) ,ₚ j) t (pair g (quoteCl (kcls s) Cl))
  ixQ ty Cl = refl
  ixQ tm Cl = refl

  -- the variable's row: its lookup premise
  jdvar : (Γ : Ctx) (x : Var ⌊ Γ ⌋) (A : RTy ⌊ Γ ⌋) {w : RTm ε} →
          ◇ ⊢ w ∷ El (dpay JT D ⌜ T⊢var (tN 𝓃) (dep ⌊ Γ ⌋) (quoteVar x ,ₚ unit) (quoteCtx Γ ,ₚ quoteTy A) ⌝ᵗ) → IsNormal w →
          Γ ⊢ᴺ var x ∷ A
  jdvar Γ x A dw nw =
    pay-σ dw done nw
    ▷ λ { (e , (_ , (_ , ((de , _) , (ne , _))))) →
    ᴺ.Jdg.⊢var (decLk {Γ = Γ} x {A = A} (⊢conv (⊢conv de (red→≅ᵀ (⟶ᵀ*-El ∋R))) (credᵀ El-⌜∋⌝)) ne) }

module _ {N : ℕ} (ih : IHS D N) where

  private
    ihTy : IHTy N
    ihTy Γ A lt dr nr = ih Γ ty A tt lt dr nr
    ihTm : IHTm N
    ihTm Γ t A lt dr nr = ih Γ tm t A lt dr nr

    -- a former's row: its rules, then (at a term) conversion
    tailH : (Γ : Ctx) (s : Srt) (c : KCon s) (xs : G.⟦_⟧ KBSig (kfields c) ⌊ Γ ⌋) (Cl : ClM (kcls s) ⌊ Γ ⌋) →
            Handlers< N JT D (tailC s c (tN 𝓃) (dep ⌊ Γ ⌋) (quoteᴷᶠ (kfields c) xs) (pair (quoteCtx Γ) (quoteCl (kcls s) Cl)))
                      (Jᴺ Γ {s} (G.node c xs) Cl)
    tailH Γ ty c xs Cl = tt
    tailH Γ tm c xs Cl = (λ h dq nq → dconvAt ihTm Γ (G.node c xs) Cl (kix c) (quoteᴷᶠ (kfields c) xs) refl h dq nq) , tt

    ruleH : (Γ : Ctx) (s : Srt) (c : KCon s) (xs : G.⟦_⟧ KBSig (kfields c) ⌊ Γ ⌋) (Cl : ClM (kcls s) ⌊ Γ ⌋) (rs : List (RIx c)) →
            Handlers< N JT D (ruleCs c rs (tN 𝓃) (dep ⌊ Γ ⌋) (quoteᴷᶠ (kfields c) xs) (pair (quoteCtx Γ) (quoteCl (kcls s) Cl)))
                      (Jᴺ Γ {s} (G.node c xs) Cl)
    ruleH Γ s c xs Cl []       = tailH Γ s c xs Cl
    ruleH Γ s c xs Cl (r ∷ rs) = (λ {w} h dq nq → Dec.decRow D ih Γ {s} {c} r xs Cl {tN 𝓃} {w} h dq nq) , ruleH Γ s c xs Cl rs

  decNode : (Γ : Ctx) (s : Srt) (c : KCon s) → RowAt c → (xs : G.⟦_⟧ KBSig (kfields c) ⌊ Γ ⌋) (Cl : ClM (kcls s) ⌊ Γ ⌋) →
            {k : RTm ε} → sz k ≤ N →
            ◇ ⊢ k ∷ IMu JT D (ixS s (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteᴷ (G.node c xs)) (quoteCl (kcls s) Cl)) → IsNormal k →
            Jᴺ Γ {s} (G.node c xs) Cl
  decNode Γ .tm _ at-ref (n ,ᶠ ⟨⟩) Cl hk dk nk =
    rows-elim< (rows-dec {I = JT} {D = D}
                  {Cs = ⌜ T⊢ref (tN 𝓃) (dep ⌊ Γ ⌋) (quoteℕ n ,ₚ unit) (quoteCtx Γ ,ₚ quoteTy Cl) ⌝ᵗ
                        ∷ᶜ ⌜ TCVat 38 (tN 𝓃) (dep ⌊ Γ ⌋) (quoteℕ n ,ₚ unit) (quoteCtx Γ ,ₚ quoteTy Cl) ⌝ᵗ ∷ᶜ []ᶜ}
                  (fibK {s = 1} {k = 38} {q = tN 𝓃} {j = dep ⌊ Γ ⌋} {p = quoteℕ n ,ₚ unit} {c = quoteCtx Γ ,ₚ quoteTy Cl} (atᵍ 1) (atʰ 38))
                  dk nk)
      hk (jdref ihTy ihTm Γ n Cl , (dconvAt ihTm Γ (ref n) Cl 38 (quoteℕ n ,ₚ unit) refl , tt))
  decNode Γ s c (at-rule e) xs Cl hk dk nk =
    rows-elim< (rows-dec {I = JT} {D = D} {Cs = Cs}
                  (subst (λ i → app D i ⟶* rows Cs) (sym (ixQ s Cl)) (fibC c e)) dk nk)
      hk (ruleH Γ s c xs Cl (allR c))
    where
      Cs = ruleCs c (allR c) (tN 𝓃) (dep ⌊ Γ ⌋) (quoteᴷᶠ (kfields c) xs) (pair (quoteCtx Γ) (quoteCl (kcls s) Cl))

  decVar : (Γ : Ctx) (x : Var ⌊ Γ ⌋) (A : RTy ⌊ Γ ⌋) {k : RTm ε} → sz k ≤ N →
           ◇ ⊢ k ∷ IMu JT D (tmIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteTm (var x)) (quoteTy A)) → IsNormal k → Γ ⊢ᴺ var x ∷ A
  decVar Γ x A hk dk nk =
    rows-elim< (rows-dec {I = JT} {D = D} {Cs = varCs (tN 𝓃) (dep ⌊ Γ ⌋) (quoteVar x ,ₚ unit) (quoteCtx Γ ,ₚ quoteTy A)}
                  (fibK {s = 1} {k = 0} {q = tN 𝓃} {j = dep ⌊ Γ ⌋} {p = quoteVar x ,ₚ unit} {c = quoteCtx Γ ,ₚ quoteTy A} (atᵍ 1) (atʰ 0))
                  dk nk)
      hk ((λ _ dq nq → jdvar Γ x A dq nq) , (dconvAt ihTm Γ (var x) A 0 (quoteVar x ,ₚ unit) refl , tt))

decW : {N : ℕ} → Acc N → (Γ : Ctx) (s : Srt) (t : G.Tm KBSig s ⌊ Γ ⌋) (C : ClM (kcls s) ⌊ Γ ⌋) {k : RTm ε} → sz k ≤ N →
       ◇ ⊢ k ∷ IMu JT D (ixS s (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteᴷ t) (quoteCl (kcls s) C)) → IsNormal k → Jᴺ Γ {s} t C
decW (acc rs) Γ .tm (G.var x)     C hk dk nk = decVar ih Γ x C hk dk nk
  where
    ih : IHS D _
    ih Γ' s' t' C' {r} lt dr nr = decW (rs (sz r) lt) Γ' s' t' C' ≤-refl dr nr
decW (acc rs) Γ s   (G.node c xs) C hk dk nk = decNode ih Γ s c (rowAtV c) xs C hk dk nk
  where
    ih : IHS D _
    ih Γ' s' t' C' {r} lt dr nr = decW (rs (sz r) lt) Γ' s' t' C' ≤-refl dr nr

-- ★ the theorems
decTy : (Γ : Ctx) (A : RTy ⌊ Γ ⌋) {k : RTm ε} →
        ◇ ⊢ k ∷ IMu JT (D⊢ (tN 𝓃)) (tyIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteTy A)) → IsNormal k → Γ ⊢tyᴺ A
decTy Γ A {k} dk nk = decW (<-wf (sz k)) Γ ty A tt ≤-refl dk nk

decTm : (Γ : Ctx) (t : RTm ⌊ Γ ⌋) (A : RTy ⌊ Γ ⌋) {k : RTm ε} →
        ◇ ⊢ k ∷ IMu JT (D⊢ (tN 𝓃)) (tmIx (dep ⌊ Γ ⌋) (quoteCtx Γ) (quoteTm t) (quoteTy A)) → IsNormal k → Γ ⊢ᴺ t ∷ A
decTm Γ t A {k} dk nk = decW (<-wf (sz k)) Γ tm t A ≤-refl dk nk
