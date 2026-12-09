-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Table — plan 0.146 B1.3: the table's two meanings.
--
-- ★ `env-ok`: the translated table (`Bridge.IR.Translate.trTable`), its labels meaning
-- `Bridge.IR.PassMeaning.⟦_⟧P`, against master's `tableCalls`: a resolved call is related to
-- master's (the entry's body by `Bridge.IR.Proof.bridge`, over the entries before
-- it), and an unresolved one is master's `unlinkedT`. By induction on the
-- table, each entry deciding a name and its two objects as both lookups do.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Agda.Builtin.Equality using (_≡_; refl)
open import Data.Unit using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product using (Σ; _,_; _×_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing; _>>=_)
import Data.Maybe
open import Data.Maybe.Properties using (just-injective)
open import Relation.Binary.PropositionalEquality using (subst)
open import Relation.Nullary using (Dec; yes; no)
open import Once.Denotation.Program using (tableEnv-at)
open import Once.IR.Semantics.Trace using (unlinkedT)
open import Once.IR.Semantics.Iterative using (embed)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.IRTy using (IRTy; _≟IRTy_)
open import Once.CanonicalName using (_≟ᶜ_)
open import Once.Denotation.Program using (IRFun; module IRFun; tableCalls)
open import Once.Denotation.DenotTrace using (evalᴰ; callEnv)
open IRFun using (fname; fdom; fcod; fbody)
import Once.LinCore.Bridge.IR.Translate
import Once.LinCore.Bridge.IR.Relation
import Once.LinCore.Bridge.IR.Proof
import Once.LinCore.Bridge.IR.Casts
import Once.LinCore.Events.Bisimilarity

module Once.LinCore.Table (fmt : TargetNum) (ans : FFIAnswers) where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open Once.LinCore.Bridge.IR.Translate fmt
open import Once.LinCore.Bridge.IR.PassMeaning fmt ans using (ev-coh; ⟦_⟧P; evG; pass-ok; pass-okP)
open Once.LinCore.Bridge.IR.Relation fmt ans using (W)
module BP = Once.LinCore.Bridge.IR.Proof fmt ans
open Once.LinCore.Bridge.IR.Casts fmt ans using (casts)
open Once.LinCore.Events.Bisimilarity fmt ans using (_≈[_]_; ≈-≈R; ≈-sym; ≈R-∘)
import Once.IR as M
open import Once.IRTy using (Unit)
open TrProg using (prog; rs)

private
  bind-just : ∀ {X Y : Set} {m : Maybe X} {k : X → Maybe Y} {y} → (m >>= k) ≡ just y
            → Σ X (λ x → m ≡ just x × k x ≡ just y)
  bind-just {m = just x} e = x , refl , e

  map-nothing : ∀ {X Y : Set} {f : X → Y} (m : Maybe X) → Data.Maybe.map f m ≡ nothing → m ≡ nothing
  map-nothing nothing refl = refl

-- the entry's body, at its grade, against master's
body≈ : ∀ {Γ} (P : P.Prog Γ) (rs : Resolver Γ) (es : List IRFun)
        (ok : BP.EnvOK ⟦ P ⟧P (tableCalls fmt ans es) rs)
        (e : IRFun) {b : P.IR Γ ⟪ fdom e ⟫ ⟪ fcod e ⟫} → Tr rs (fbody e) b
      → ∀ g (γ : P.GdIR Γ g b) {a a′} → W (fdom e) a a′
      → up g (evG ⟦ P ⟧P g b γ a) ≈[ W (fcod e) ] evalᴰ fmt (callEnv (tableCalls fmt ans es) ans) (fbody e) a′
body≈ P rs es ok e t act γ {a} w =
  ≈-≈R (≈-sym (ev-coh ⟦ P ⟧P γ a)) (BP.bridge ⟦ P ⟧P (tableCalls fmt ans es) (casts ⟦ P ⟧P (tableCalls fmt ans es)) ok t w)
body≈ P rs es ok e t eff γ w = BP.bridge ⟦ P ⟧P (tableCalls fmt ans es) (casts ⟦ P ⟧P (tableCalls fmt ans es)) ok t w

-- ★ one more entry: its label against master's lookup at it
module _ {Γ} (P : P.Prog Γ) (rs : Resolver Γ) (es : List IRFun)
         (ok : BP.EnvOK ⟦ P ⟧P (tableCalls fmt ans es) rs)
         (e : IRFun) {b : P.IR Γ ⟪ fdom e ⟫ ⟪ fcod e ⟫} (t : Tr rs (fbody e) b) (g : Gr) (γ : P.GdIR Γ g b) where

  private
    δ′ : Env (Γ ▸ sg once g One ⟪ fdom e ⟫ ⟪ fcod e ⟫)
    δ′ = ⟦ P P.▹ b ∣ γ ⟧P

    weak-hit : ∀ {f A B g′ l} {p′ : (Γ ▸ sg once g One ⟪ fdom e ⟫ ⟪ fcod e ⟫) ∋[ l ] sg once g′ One ⟪ A ⟫ ⟪ B ⟫}
             → Data.Maybe.map weaken (rs f A B) ≡ just (hit g′ p′) → ∀ {a a′} → W A a a′
             → up g′ (lookup δ′ p′ tt a) ≈[ W B ] tableCalls fmt ans es f A B a′
    weak-hit {f} {A} {B} eq w = go (rs f A B) refl eq w
      where
        go : ∀ m {g′ l} {p′ : (Γ ▸ sg once g One ⟪ fdom e ⟫ ⟪ fcod e ⟫) ∋[ l ] sg once g′ One ⟪ A ⟫ ⟪ B ⟫}
           → rs f A B ≡ m → Data.Maybe.map weaken m ≡ just (hit g′ p′) → ∀ {a a′} → W A a a′
           → up g′ (lookup δ′ p′ tt a) ≈[ W B ] tableCalls fmt ans es f A B a′
        go (just (hit g₀ p₀)) eq₀ refl w = BP.EnvOK.hit≈ ok eq₀ w
        go nothing            _   ()   w

    hit-yes : ∀ {f A B g′ l} {p′ : (Γ ▸ sg once g One ⟪ fdom e ⟫ ⟪ fcod e ⟫) ∋[ l ] sg once g′ One ⟪ A ⟫ ⟪ B ⟫}
              (n : fname e ≡ f) (p : fdom e ≡ A) (q : fcod e ≡ B)
            → extend-at g rs e f A B (yes n) (yes p) (yes q) ≡ just (hit g′ p′) → ∀ {a a′} → W A a a′
            → up g′ (lookup δ′ p′ tt a) ≈[ W B ] tableEnv-at fmt ans e es f A B (yes n) (yes p) (yes q) a′
    hit-yes n refl refl refl w = body≈ P rs es ok e t g γ w

    miss-yes : ∀ {f A B} (n : fname e ≡ f) (p : fdom e ≡ A) (q : fcod e ≡ B)
             → extend-at g rs e f A B (yes n) (yes p) (yes q) ≡ nothing → ⊥
    miss-yes n refl refl ()

    hit-at : ∀ {f A B g′ l} {p′ : (Γ ▸ sg once g One ⟪ fdom e ⟫ ⟪ fcod e ⟫) ∋[ l ] sg once g′ One ⟪ A ⟫ ⟪ B ⟫}
             (d₁ : Dec (fname e ≡ f)) (d₂ : Dec (fdom e ≡ A)) (d₃ : Dec (fcod e ≡ B))
           → extend-at g rs e f A B d₁ d₂ d₃ ≡ just (hit g′ p′) → ∀ {a a′} → W A a a′
           → up g′ (lookup δ′ p′ tt a) ≈[ W B ] tableEnv-at fmt ans e es f A B d₁ d₂ d₃ a′
    hit-at (yes n) (yes p)    (yes q)    eq   w = hit-yes n p q eq w
    hit-at (yes _) (yes _)    (no _)     eq   w = weak-hit eq w
    hit-at (yes _) (no _)     _          eq   w = weak-hit eq w
    hit-at (no _)  _          _          eq   w = weak-hit eq w

    miss-at : ∀ {f A B} (d₁ : Dec (fname e ≡ f)) (d₂ : Dec (fdom e ≡ A)) (d₃ : Dec (fcod e ≡ B))
            → extend-at g rs e f A B d₁ d₂ d₃ ≡ nothing → ∀ a′ → tableEnv-at fmt ans e es f A B d₁ d₂ d₃ a′ ≡ embed unlinkedT
    miss-at (yes n) (yes p) (yes q) eq a′ = ⊥-elim (miss-yes n p q eq)
    miss-at {f} {A} {B} (yes _) (yes _) (no _) eq a′ = BP.EnvOK.miss≡ ok (map-nothing (rs f A B) eq) a′
    miss-at {f} {A} {B} (yes _) (no _)  _      eq a′ = BP.EnvOK.miss≡ ok (map-nothing (rs f A B) eq) a′
    miss-at {f} {A} {B} (no _)  _       _      eq a′ = BP.EnvOK.miss≡ ok (map-nothing (rs f A B) eq) a′

  entry-ok : BP.EnvOK δ′ (tableCalls fmt ans (e ∷ es)) (extend g rs e)
  entry-ok = record
    { hit≈  = λ {f} {A} {B} eq w → hit-at (fname e ≟ᶜ f) (fdom e ≟IRTy A) (fcod e ≟IRTy B) eq w
    ; miss≡ = λ {f} {A} {B} eq a′ → miss-at (fname e ≟ᶜ f) (fdom e ≟IRTy A) (fcod e ≟IRTy B) eq a′
    }

-- ★ THE TABLE: its translation's labels against master's lookup
EnvOKT : TrProg → List IRFun → Set
EnvOKT t tbl = BP.EnvOK ⟦ prog t ⟧P (tableCalls fmt ans tbl) (rs t)

private
  -- an entry's labels, by its grade judgment
  env-at : ∀ (t : TrProg) (es : List IRFun) → EnvOKT t es → (e : IRFun) {b : P.IR _ ⟪ fdom e ⟫ ⟪ fcod e ⟫}
         → Tr (rs t) (fbody e) b → (m : Maybe (P.BlkIR _ b)) → EnvOKT (entry-at (prog t) (rs t) e b m) (e ∷ es)
  env-at t es ok e tr (just φ) = entry-ok (prog t) (rs t) es ok e tr act φ
  env-at t es ok e tr nothing  = entry-ok (prog t) (rs t) es ok e tr eff tt

env-ok : ∀ (tbl : List IRFun) {t} → trTable tbl ≡ just t → EnvOKT t tbl
env-ok [] refl = record { hit≈ = λ () ; miss≡ = λ _ _ → refl }
env-ok (e ∷ es) eq =
  let (t , et , e₁) = bind-just {m = trTable es} eq
      (b , eb , e₂) = bind-just {m = trI (rs t) (fbody e)} e₁
  in subst (λ t′ → EnvOKT t′ (e ∷ es)) (just-injective e₂)
       (env-at t es (env-ok es et) e (trI-Tr (rs t) (fbody e) eb) (blk? b))

-- ★ B1.3: master's program, compiled into the core (`Bridge.IR.PassMeaning.tr` of its
-- translation, over the translated table's labels), means what master's
-- `evalᴰ` says: the core against the resolved IR (`Bridge.IR.PassMeaning.pass-ok`), that
-- against master's (`Bridge.IR.Proof.bridge`)
compile-ok : ∀ (tbl : List IRFun) (main : M.IR Unit Unit) {t c} → trTable tbl ≡ just t → trI (rs t) main ≡ just c
           → Lᶜ ⟦ P.trP (prog t) ⟧D (P.tr c) tt tt ≈[ _ ] evalᴰ fmt (callEnv (tableCalls fmt ans tbl) ans) main tt
compile-ok tbl main {t} {c} et ec =
  ≈R-∘ (pass-ok (pass-okP (prog t)) c {tt} {tt} tt)
       (BP.bridge ⟦ prog t ⟧P (tableCalls fmt ans tbl) (casts ⟦ prog t ⟧P (tableCalls fmt ans tbl))
                  (env-ok tbl et) (trI-Tr (rs t) main ec) tt)
