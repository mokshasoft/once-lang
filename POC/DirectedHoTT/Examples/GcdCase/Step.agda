-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- OCP-0009 · EXAMPLES — gcd's STEP WRITTEN WITH `caseNat` (PLAN-CASE C4).
--
--   gcd (x , ih) = case snd x of
--                    0        → fst x
--                    suc b'   → case fst x of
--                                 0      → suc b'
--                                 suc a' → case suc a' ∸ suc b' of
--                                            0     → ih (suc a', suc b' ∸ suc a') certLe
--                                            suc _ → ih (suc a' ∸ suc b', suc b') certGt
--
-- ★ AGAINST `Gcd/Step`'s `gcdStp` (three nested non-dependent `natrec`s
--   whose MOTIVES carry the shrinking bound): here `ih` keeps its ORIGINAL
--   type `gcdIH (msr x)` in every branch — no motive tricks — and the
--   branches are CALLS (`leCall`/`gtCall`) typed ONCE over variables.
--
-- ★ THE CERTIFICATE (user's option (a), 2026-12-02).  `desc-right` /
--   `desc-left` bound the call at the SPLIT carrier `suc a' + suc b'`; the
--   IH wants the bound `fst x + snd x`.  The branch's EVIDENCE
--   (`snd x = suc b'`, `fst x = suc a'`) closes the gap by ONE transport of
--   the Hom's right end (`trHomʳ`).  Certificates are usage-0 data; that
--   they now depend on the evidence is why gcd's equations take the IH's
--   certificate irrelevance (PLAN-CASE C3).
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Base using ( Ctx; _▹_; here; there; ⌊_⌋ )
module DirectedHoTT.Examples.GcdCase.Step where
import DirectedHoTT.Examples.Lib0 as Lib0
open import DirectedHoTT.Spec.Scope using ( Cx; _∙; vz; vs )
open import DirectedHoTT.Spec.Syntax
  using ( RTm; El; Nat; Hom; var; lam; app; pair; fst; snd; nzero; nsuc; ⌜Nat⌝ )
open Lib0.Spec-Typing
  using ( _⊢_∷_; ⊢var; ⊢lam; ⊢pair; ⊢fst; ⊢snd; ⊢nsuc; ⊢conv; csymᵀ; ty-Nat; ty-El; ⊢⌜Nat⌝ )
open Lib0.Lib-Pair using ( PairT; ⊢PairT; msrPair )
open Lib0.Lib-Strong using ( natAsEl )
open Lib0.Lib-Nat using ( plusTm; ⊢plus )
open Lib0.Lib-Monus using ( monusTm; ⊢monus )
open Lib0.Lib-Arith using ( plusMonoTm )
open Lib0.Lib-ArithComm using ( IdN; symN; ⊢symN; transN; ⊢transN; trHomʳ; ⊢trHomʳ; plusMonoLTm )
open Lib0.Lib-ArithMonus using ( monusLtTm; ⊢desc-right; ⊢desc-left )
open Lib0.Lib-DvdArith using ( congPL; ⊢congPL; congPR; ⊢congPR )
open Lib0.Lib-Amrec using ( aStepT )
open Lib0.Lib-Case using ( caseNat; ⊢caseNat )
open import DirectedHoTT.Examples.Gcd.Step using ( msr; ⊢msr; gcdIH; ⊢gcdIH )
open import DirectedHoTT.Examples.Gcd.StepExt using ( appGcdIH )

------------------------------------------------------------------------
-- ★ THE CERTIFICATES' COMMON TRANSPORT: the split carrier's sum to
--   `fst x + snd x`, from the two evidences.
------------------------------------------------------------------------

-- `suc a + suc b = fst x + snd x`, given `e₂ : fst x = suc a`, `e₁ : snd x = suc b`
eqSum : {Γ : Cx} (x a b e₁ e₂ : RTm Γ) → RTm Γ
eqSum x a b e₁ e₂ =
  transN (plusTm (nsuc a) (nsuc b))
         (congPL (nsuc b) (nsuc a) (symN (fst x) e₂))
         (congPR (fst x) (nsuc b) (symN (snd x) e₁))

⊢eqSum : {Γ : Ctx} {x a b e₁ e₂ : RTm ⌊ Γ ⌋} →
         Γ ⊢ x ∷ PairT → Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat →
         Γ ⊢ e₁ ∷ IdN (snd x) (nsuc b) → Γ ⊢ e₂ ∷ IdN (fst x) (nsuc a) →
         Γ ⊢ eqSum x a b e₁ e₂ ∷ IdN (plusTm (nsuc a) (nsuc b)) (plusTm (fst x) (snd x))
⊢eqSum dx da db de₁ de₂ =
  ⊢transN (⊢plus (⊢nsuc da) (⊢nsuc db)) (⊢plus (⊢fst dx) (⊢nsuc db)) (⊢plus (⊢fst dx) (⊢snd dx))
          (⊢congPL (⊢nsuc db) (⊢nsuc da) (⊢fst dx) (⊢symN (⊢fst dx) (⊢nsuc da) de₂))
          (⊢congPR (⊢fst dx) (⊢nsuc db) (⊢snd dx) (⊢symN (⊢snd dx) (⊢nsuc db) de₁))

------------------------------------------------------------------------
-- ★ THE TWO RECURSIVE CALLS, typed ONCE over variables.
------------------------------------------------------------------------

-- `a ≤ b` : recurse on `(suc a , suc b ∸ suc a)`
leY : {Γ : Cx} (a b : RTm Γ) → RTm Γ
leY a b = pair (nsuc a) (monusTm (nsuc b) (nsuc a))

certLe : {Γ : Cx} (x a b e₁ e₂ : RTm Γ) → RTm Γ
certLe x a b e₁ e₂ =
  trHomʳ (nsuc (plusTm (nsuc a) (monusTm (nsuc b) (nsuc a))))
         (eqSum x a b e₁ e₂) (plusMonoTm (monusLtTm b a) (nsuc a))

⊢leY : {Γ : Ctx} {a b : RTm ⌊ Γ ⌋} → Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat → Γ ⊢ leY a b ∷ PairT
⊢leY da db = ⊢pair ty-Nat (⊢nsuc da) (⊢monus (⊢nsuc db) (⊢nsuc da))

-- the certificate, at the IH's bound `fst x + snd x`
⊢certLe : {Γ : Ctx} {x a b e₁ e₂ : RTm ⌊ Γ ⌋} →
          Γ ⊢ x ∷ PairT → Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat →
          Γ ⊢ e₁ ∷ IdN (snd x) (nsuc b) → Γ ⊢ e₂ ∷ IdN (fst x) (nsuc a) →
          Γ ⊢ certLe x a b e₁ e₂
            ∷ Hom Nat (nsuc (plusTm (fst (leY a b)) (snd (leY a b)))) (plusTm (fst x) (snd x))
⊢certLe {a = a} {b = b} dx da db de₁ de₂ =
  ⊢conv (⊢trHomʳ (⊢plus (⊢nsuc da) (⊢nsuc db)) (⊢plus (⊢fst dx) (⊢snd dx))
                 (⊢nsuc (⊢plus (⊢nsuc da) (⊢monus (⊢nsuc db) (⊢nsuc da))))
                 (⊢eqSum dx da db de₁ de₂) (⊢desc-right da db))
        (csymᵀ (msrPair (nsuc a) (monusTm (nsuc b) (nsuc a)) _))

leCall : {Γ : Cx} (x a b ih e₁ e₂ : RTm Γ) → RTm Γ
leCall x a b ih e₁ e₂ = app (app ih (leY a b)) (certLe x a b e₁ e₂)

⊢leCall : {Γ : Ctx} {x a b ih e₁ e₂ : RTm ⌊ Γ ⌋} →
          Γ ⊢ x ∷ PairT → Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat →
          Γ ⊢ ih ∷ gcdIH (plusTm (fst x) (snd x)) →
          Γ ⊢ e₁ ∷ IdN (snd x) (nsuc b) → Γ ⊢ e₂ ∷ IdN (fst x) (nsuc a) →
          Γ ⊢ leCall x a b ih e₁ e₂ ∷ El ⌜Nat⌝
⊢leCall dx da db dih de₁ de₂ =
  appGcdIH dih (⊢leY da db) (⊢certLe dx da db de₁ de₂)

-- `a > b` : recurse on `(suc a ∸ suc b , suc b)`
gtY : {Γ : Cx} (a b : RTm Γ) → RTm Γ
gtY a b = pair (monusTm (nsuc a) (nsuc b)) (nsuc b)

certGt : {Γ : Cx} (x a b e₁ e₂ : RTm Γ) → RTm Γ
certGt x a b e₁ e₂ =
  trHomʳ (nsuc (plusTm (monusTm (nsuc a) (nsuc b)) (nsuc b)))
         (eqSum x a b e₁ e₂)
         (plusMonoLTm (monusTm (nsuc a) (nsuc b)) (nsuc a) (nsuc b) (monusLtTm a b))

⊢gtY : {Γ : Ctx} {a b : RTm ⌊ Γ ⌋} → Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat → Γ ⊢ gtY a b ∷ PairT
⊢gtY da db = ⊢pair ty-Nat (⊢monus (⊢nsuc da) (⊢nsuc db)) (⊢nsuc db)

⊢certGt : {Γ : Ctx} {x a b e₁ e₂ : RTm ⌊ Γ ⌋} →
          Γ ⊢ x ∷ PairT → Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat →
          Γ ⊢ e₁ ∷ IdN (snd x) (nsuc b) → Γ ⊢ e₂ ∷ IdN (fst x) (nsuc a) →
          Γ ⊢ certGt x a b e₁ e₂
            ∷ Hom Nat (nsuc (plusTm (fst (gtY a b)) (snd (gtY a b)))) (plusTm (fst x) (snd x))
⊢certGt {a = a} {b = b} dx da db de₁ de₂ =
  ⊢conv (⊢trHomʳ (⊢plus (⊢nsuc da) (⊢nsuc db)) (⊢plus (⊢fst dx) (⊢snd dx))
                 (⊢nsuc (⊢plus (⊢monus (⊢nsuc da) (⊢nsuc db)) (⊢nsuc db)))
                 (⊢eqSum dx da db de₁ de₂) (⊢desc-left da db))
        (csymᵀ (msrPair (monusTm (nsuc a) (nsuc b)) (nsuc b) _))

gtCall : {Γ : Cx} (x a b ih e₁ e₂ : RTm Γ) → RTm Γ
gtCall x a b ih e₁ e₂ = app (app ih (gtY a b)) (certGt x a b e₁ e₂)

⊢gtCall : {Γ : Ctx} {x a b ih e₁ e₂ : RTm ⌊ Γ ⌋} →
          Γ ⊢ x ∷ PairT → Γ ⊢ a ∷ Nat → Γ ⊢ b ∷ Nat →
          Γ ⊢ ih ∷ gcdIH (plusTm (fst x) (snd x)) →
          Γ ⊢ e₁ ∷ IdN (snd x) (nsuc b) → Γ ⊢ e₂ ∷ IdN (fst x) (nsuc a) →
          Γ ⊢ gtCall x a b ih e₁ e₂ ∷ El ⌜Nat⌝
⊢gtCall dx da db dih de₁ de₂ =
  appGcdIH dih (⊢gtY da db) (⊢certGt dx da db de₁ de₂)

------------------------------------------------------------------------
-- ★★ THE STEP.  ctx of the body: [0]=ih [1]=x.  Every branch is a
--   `caseNat` branch: one evidence binder (and the predecessor for `suc`).
------------------------------------------------------------------------

-- the three levels' branches, NAMED (proofs state intermediate terms with them)

-- suc a' ∸ suc b' = 0            [0]=e₃ [1]=e₂ [2]=a' [3]=e₁ [4]=b' [5]=ih [6]=x
Z3 : {Γ : Cx} → RTm (Γ ∙ ∙ ∙ ∙ ∙ ∙ ∙)
Z3 = leCall (var (vs (vs (vs (vs (vs (vs vz)))))))   -- x
            (var (vs (vs vz)))                        -- a'
            (var (vs (vs (vs (vs vz)))))              -- b'
            (var (vs (vs (vs (vs (vs vz))))))         -- ih
            (var (vs (vs (vs vz))))                   -- e₁
            (var (vs vz))                             -- e₂

-- suc a' ∸ suc b' = suc _        [0]=e₃ [1]=p [2]=e₂ [3]=a' [4]=e₁ [5]=b' [6]=ih [7]=x
S3 : {Γ : Cx} → RTm (Γ ∙ ∙ ∙ ∙ ∙ ∙ ∙ ∙)
S3 = gtCall (var (vs (vs (vs (vs (vs (vs (vs vz))))))))
            (var (vs (vs (vs vz))))
            (var (vs (vs (vs (vs (vs vz))))))
            (var (vs (vs (vs (vs (vs (vs vz)))))))
            (var (vs (vs (vs (vs vz)))))
            (var (vs (vs vz)))

-- fst x = 0                        [0]=e₂ [1]=e₁ [2]=b' [3]=ih [4]=x
Z2 : {Γ : Cx} → RTm (Γ ∙ ∙ ∙ ∙ ∙)
Z2 = nsuc (var (vs (vs vz)))

-- fst x = suc a'                   [0]=e₂ [1]=a' [2]=e₁ [3]=b' [4]=ih [5]=x
S2 : {Γ : Cx} → RTm (Γ ∙ ∙ ∙ ∙ ∙ ∙)
S2 = caseNat (monusTm (nsuc (var (vs vz))) (nsuc (var (vs (vs (vs vz)))))) Z3 S3

-- snd x = 0                        [0]=e₁ [1]=ih [2]=x
Z1 : {Γ : Cx} → RTm (Γ ∙ ∙ ∙)
Z1 = fst (var (vs (vs vz)))

-- snd x = suc b'                   [0]=e₁ [1]=b' [2]=ih [3]=x
S1 : {Γ : Cx} → RTm (Γ ∙ ∙ ∙ ∙)
S1 = caseNat (fst (var (vs (vs (vs vz))))) Z2 S2

gcdBodyC : {Γ : Cx} → RTm ((Γ ∙) ∙)
gcdBodyC = caseNat (snd (var (vs vz))) Z1 S1

gcdStpC : {Γ : Cx} → RTm Γ
gcdStpC = lam (lam gcdBodyC)

⊢gcdStpC : {Γ : Ctx} → Γ ⊢ gcdStpC ∷ aStepT PairT ⌜Nat⌝ msr
⊢gcdStpC =
  ⊢lam ⊢PairT
    (⊢lam ⊢ih
      (⊢caseNat (ty-El ⊢⌜Nat⌝) (⊢snd x₁)
        (natAsEl (⊢fst (⊢var (there (there here)))))
        (⊢caseNat (ty-El ⊢⌜Nat⌝) (⊢fst (⊢var (there (there (there here)))))
          (natAsEl (⊢nsuc (⊢var (there (there here)))))
          (⊢caseNat (ty-El ⊢⌜Nat⌝)
            (⊢monus (⊢nsuc (⊢var (there here))) (⊢nsuc (⊢var (there (there (there here))))))
            (⊢leCall (⊢var (there (there (there (there (there (there here)))))))
                     (⊢var (there (there here)))
                     (⊢var (there (there (there (there here)))))
                     (⊢var (there (there (there (there (there here))))))
                     (⊢var (there (there (there here))))
                     (⊢var (there here)))
            (⊢gtCall (⊢var (there (there (there (there (there (there (there here))))))))
                     (⊢var (there (there (there here))))
                     (⊢var (there (there (there (there (there here))))))
                     (⊢var (there (there (there (there (there (there here)))))))
                     (⊢var (there (there (there (there here)))))
                     (⊢var (there (there here))))))))
  where
    x₁ = ⊢var (there here)
    ⊢ih = ⊢gcdIH ⊢msr
