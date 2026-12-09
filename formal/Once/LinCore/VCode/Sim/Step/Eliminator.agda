-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Step.Eliminator (was `VStepElim`, T4b) — plan 0.159 R2b (D710): ★ THE ONE SPLIT OF AN
-- IMAGE STEP for the VCode simulation, as an eliminator. A split of
-- `StepI` unifies its indices for each constructor and costs tens of
-- seconds in a large module (`StepKinds`); here it is made once, in a
-- module with a small signature, its cases one record (`StepCases`, by
-- constructor; the shuffles as one case). `VCode.Sim.Base.Assembly`'s `step₀` is this split
-- at the base simulation's motive.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc)
open import Level using (Level)
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Sum.Base using (inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Sim.Step.Eliminator
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; OpPath; er; halted)
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_; Stk; Slots; see; Cfg)
open import Once.LinCore.Image.Machine fmt bw
open BSig using (top; dom; cod)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; Shuffle; Xchg; StepI; i-shuffle; i-xchg; i-prim; i-opend; i-case₁; i-case₂; i-ecase₁; i-ecase₂; i-call; i-ret; i-reti; i-loop; i-icall; i-oncify; i-icallω; i-iobs; i-ccopy; i-ncopy; i-lcopy; i-cfree; i-nfree; i-open1; i-nopen; i-reclose; i-recloseν; i-fopen; i-fopenν)

module _ {ℓ : Level} {Tr : Sh} where

  Motive : Set (Level.suc ℓ)
  Motive = ∀ {sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U Tr} {m : Cfg sh} {n : ℕ} {t}
             {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ Tr} {m′ : Cfg sh′} {n′ : ℕ} → StepI c r m n t c′ r′ m′ n′ → Set ℓ

  -- ★ a step, by its constructor
  record StepCases : Set (Level.suc ℓ) where
    field
      P : Motive
      s-shuffle : ∀ {sh sh′ U} {ins : Insᴵ sh sh′} {k : Codeᴵ sh′ U} {r : Ret U Tr} {m m′ n t₀}
              → (s : Shuffle ins m m′ t₀) → P (i-shuffle {k = k} {r = r} {n = n} s)
      s-xchg : ∀ {Es F L S U} {e : LF∙ F (μt F) ≡ L} {k : Codeᴵ (Es ∣ μt F ∷ L ∷ S) U} {r : Ret U Tr} {es}
               {x x′ : MV (μt F)} {a a′ : MV L} {os n}
           → (g : Xchg e x a x′ a′) → P (i-xchg {k = k} {r = r} {es = es} {os = os} {n = n} g)
      s-prim : ∀ {Γ} {ds : Defs Γ} {Es A B S U} {g : LTm Γ A B} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U Tr} {es v w os n n′ t}
           → (run : Run ds g mone v n (gives w n′) t) → P (i-prim {k = k} {r = r} {es = es} {os = os} run)
      s-opend : ∀ {Γ} {ds : Defs Γ} {Es} {s : Sig} {S U} {k : Codeᴵ (Es ∣ ⌜ scod s ⌝ ∷ S) U} {r : Ret U Tr} {es}
                {x : MV ⌜ sdom s ⌝} {os n t}
            → (p : OpPath (opF s (toF (sdom s) (er x))) t (inj₂ halted)) → P (i-opend {ds = ds} {s = s} {k = k} {r = r} {es = es} {x = x} {os = os} {n = n} p)
      s-case₁ : ∀ {Es A B S U} {c₁ : Codeᴵ (Es ∣ A ∷ S) U} {c₂ : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U Tr} {es : Slots Es} {a : MV A} {os : Stk S} {n}
            → P (i-case₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {a = a} {os = os} {n = n})
      s-case₂ : ∀ {Es A B S U} {c₁ : Codeᴵ (Es ∣ A ∷ S) U} {c₂ : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U Tr} {es : Slots Es} {b : MV B} {os : Stk S} {n}
            → P (i-case₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {b = b} {os = os} {n = n})
      s-ecase₁ : ∀ {E₁ E₂ Es S U} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U}
                 {r : Ret U Tr} {e es} {os : Stk S} {n}
             → (q : see es ≡ minl e) → P (i-ecase₁ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {os = os} {n = n} q)
      s-ecase₂ : ∀ {E₁ E₂ Es S U} {c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U} {c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) U}
                 {r : Ret U Tr} {e es} {os : Stk S} {n}
             → (q : see es ≡ minr e) → P (i-ecase₂ {c₁ = c₁} {c₂ = c₂} {r = r} {es = es} {os = os} {n = n} q)
      s-call : ∀ {σ Es S U} {κ : Key σ} {k : Codeᴵ (top σ ⊳ Es ∣ cod σ ∷ S) U} {r : Ret U Tr}
               {es : Slots (top σ ⊳ Es)} {a : MV (dom σ)} {os : Stk S} {n}
           → P (i-call {κ = κ} {k = k} {r = r} {es = es} {a = a} {os = os} {n = n})
      s-ret : ∀ {t Es B S U} {k : Codeᴵ (t ⊳ Es ∣ B ∷ S) U} {r : Ret U Tr} {es : Slots (t ⊳ Es)} {os : Stk S}
              {e′ : Slots (t ⊳ [])} {b : MV B} {n}
          → P (i-ret {k = k} {r = r} {es = es} {os = os} {e′ = e′} {b = b} {n = n})
      s-reti : ∀ {sh U} {k : Codeᴵ sh U} {r : Ret U Tr} {m n} → P (i-reti {k = k} {r = r} {m = m} {n = n})
      s-loop : ∀ {E Es A B S U} {cnt} {body : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)}
               {k : Codeᴵ (E ∷ Es ∣ B ∷ S) U} {r : Ret U Tr} {m n}
           → P (i-loop {cnt = cnt} {body = body} {k = k} {r = r} {m = m} {n = n})
      s-icall : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ B ∷ S) U} {r : Ret U Tr} {es : Slots Es} {i}
                {lam : Lam once g X A B} {x a} {os : Stk S} {n}
            → P (i-icall {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n})
      s-oncify : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ (Fn once g A B ⊗t A) ∷ S) U} {r : Ret U Tr} {es : Slots Es} {i}
                 {lam : Lam many g X A B} {x a} {os : Stk S} {n}
             → P (i-oncify {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n})
      s-icallω : ∀ {Es g X A B S U} {k : Codeᴵ (Fn many g A B ∷ Es ∣ B ∷ S) U} {r : Ret U Tr}
                 {lam : Lam many g X A B} {i x} {es : Slots (Fn many g A B ∷ Es)} {a} {os : Stk S} {n}
             → (q : see es ≡ mfn i lam x) → P (i-icallω {k = k} {r = r} {es = es} {a = a} {os = os} {n = n} q)
      s-iobs : ∀ {Γ} {ds : Defs Γ} {Es F S S′ U} {k : Codeᴵ (Es ∣ LF∙ F (Nu F) ∷ S′) U} {r : Ret U Tr} {es : Slots Es} {i}
               {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
           → P (i-iobs {ds = ds} {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})
      s-ccopy : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U Tr}
                {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {os : Stk S} {n}
            → (q : see es ≡ mfn i lam x) → P (i-ccopy {k = k} {r = r} {es = es} {os = os} {n = n} q)
      s-ncopy : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U Tr} {i} {p : MV (Coalg F S ⊗t S)}
                {es : Slots (Nu F ∷ Es)} {os : Stk S′} {n}
            → (q : see es ≡ mnu i p) → P (i-ncopy {k = k} {r = r} {es = es} {os = os} {n = n} q)
      s-lcopy : ∀ {Es F S U} {l : LoopL F} {k : Codeᴵ (μt F ∷ Es ∣ μt F ∷ S) U} {r : Ret U Tr}
                {es : Slots (μt F ∷ Es)} {os : Stk S} {n}
            → (q : copyPick F ≡ just l) → P (i-lcopy {k = k} {r = r} {es = es} {os = os} {n = n} q)
      s-cfree : ∀ {Es kd g X A B S U} {c : Codeᴵ (Es ∣ One ∷ S) U} {r : Ret U Tr} {es : Slots Es} {i}
                {lam : Lam kd g X A B} {x : MV X} {os : Stk S} {n}
            → P (i-cfree {c = c} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n})
      s-nfree : ∀ {Es F S S′ U} {c : Codeᴵ (Es ∣ One ∷ S′) U} {r : Ret U Tr} {es : Slots Es} {i}
                {p : MV (Coalg F S ⊗t S)} {os : Stk S′} {n}
            → P (i-nfree {c = c} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})
      s-open1 : ∀ {Es g X A B S U} {k : Codeᴵ (Es ∣ (X ⊗t A) ∷ S) U} {r : Ret U Tr} {es i}
                {lam : Lam once g X A B} {x a os n}
            → P (i-open1 {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {a = a} {os = os} {n = n})
      s-nopen : ∀ {Es F S S′ U} {k : Codeᴵ (Es ∣ (Coalg F S ⊗t S) ∷ S′) U} {r : Ret U Tr} {es i}
                {p : MV (Coalg F S ⊗t S)} {os n}
            → P (i-nopen {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})
      s-reclose : ∀ {Es kd g X A B S U} {k : Codeᴵ (Fn kd g A B ∷ Es ∣ Fn kd g A B ∷ S) U} {r : Ret U Tr}
                  {lam : Lam kd g X A B} {i x} {es : Slots (Fn kd g A B ∷ Es)} {x′ : MV X} {os n}
              → (q : see es ≡ mfn i lam x) → P (i-reclose {k = k} {r = r} {es = es} {x′ = x′} {os = os} {n = n} q)
      s-recloseν : ∀ {Es F S S′ U} {k : Codeᴵ (Nu F ∷ Es ∣ Nu F ∷ S′) U} {r : Ret U Tr}
                   {i} {p : MV (Coalg F S ⊗t S)} {es : Slots (Nu F ∷ Es)} {p′ : MV (Coalg F S ⊗t S)} {os n}
               → (q : see es ≡ mnu i p) → P (i-recloseν {k = k} {r = r} {es = es} {p′ = p′} {os = os} {n = n} q)
      s-fopen : ∀ {Es kd g X A B S U} {k : Codeᴵ (Es ∣ X ∷ S) U} {r : Ret U Tr} {es i} {lam : Lam kd g X A B} {x : MV X} {os n}
            → P (i-fopen {k = k} {r = r} {es = es} {i = i} {lam = lam} {x = x} {os = os} {n = n})
      s-fopenν : ∀ {Es F S S′ U} {k : Codeᴵ (Es ∣ (Coalg F S ⊗t S) ∷ S′) U} {r : Ret U Tr} {es i} {p : MV (Coalg F S ⊗t S)} {os n}
             → P (i-fopenν {k = k} {r = r} {es = es} {i = i} {p = p} {os = os} {n = n})

  -- ★ the split
  step-elim : (C : StepCases) → ∀ {sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U Tr} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ Tr} {m′ n′}
            → (st : StepI c r m n t c′ r′ m′ n′) → StepCases.P C st
  step-elim C (i-shuffle s)  = StepCases.s-shuffle C s
  step-elim C (i-xchg g)     = StepCases.s-xchg C g
  step-elim C (i-prim run)   = StepCases.s-prim C run
  step-elim C (i-opend p)    = StepCases.s-opend C p
  step-elim C i-case₁        = StepCases.s-case₁ C
  step-elim C i-case₂        = StepCases.s-case₂ C
  step-elim C (i-ecase₁ q)   = StepCases.s-ecase₁ C q
  step-elim C (i-ecase₂ q)   = StepCases.s-ecase₂ C q
  step-elim C i-call         = StepCases.s-call C
  step-elim C i-ret          = StepCases.s-ret C
  step-elim C i-reti         = StepCases.s-reti C
  step-elim C i-loop         = StepCases.s-loop C
  step-elim C i-icall        = StepCases.s-icall C
  step-elim C i-oncify       = StepCases.s-oncify C
  step-elim C (i-icallω q)   = StepCases.s-icallω C q
  step-elim C i-iobs         = StepCases.s-iobs C
  step-elim C (i-ccopy q)    = StepCases.s-ccopy C q
  step-elim C (i-ncopy q)    = StepCases.s-ncopy C q
  step-elim C (i-lcopy q)    = StepCases.s-lcopy C q
  step-elim C i-cfree        = StepCases.s-cfree C
  step-elim C i-nfree        = StepCases.s-nfree C
  step-elim C i-open1        = StepCases.s-open1 C
  step-elim C i-nopen        = StepCases.s-nopen C
  step-elim C (i-reclose q)  = StepCases.s-reclose C q
  step-elim C (i-recloseν q) = StepCases.s-recloseν C q
  step-elim C i-fopen        = StepCases.s-fopen C
  step-elim C i-fopenν       = StepCases.s-fopenν C
