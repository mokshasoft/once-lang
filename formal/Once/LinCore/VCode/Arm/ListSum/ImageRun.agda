-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListSum.ImageRun (was `SumFoldRun`, T4b) — plan 0.159 R2b (D673 (a)): ★ A RECOGNISED SUM
-- FOLD RUNS. When `CoreOpt.Rewrite.sumFold?` accepts a fold's algebra (`SumAlg`: the
-- normal form is the constant `c` on nil and the add `s` of the head and
-- the folded tail on cons), the core runs the fold (`r-cata late`, the loop's
-- free schedule) on any `Int` list, to the value `FoldR` names layer by
-- layer, showing the world nothing, and plain (`Plain`). What the image's
-- fold block is predicted to do (D673 (b)) and what the VCode loop must
-- match (O2).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Bool.Base using (Bool; true; false; _∧_)
open import Data.Integer.Base using (ℤ)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int; float; ⟦_⟧b)

module Once.LinCore.VCode.Arm.ListSum.ImageRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-lit; sv-op; sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; envOf; normal)
open import Once.LinCore.CoreOpt.Rewrite fmt using (sumFold?; whenB; isIntList; isInt; constOf; addOf; addIf; isAdd; m2)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; Mt; m-unit; m-pair; m-inl; m-inr; m-var; m-lit; Out; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; go-on; fm-gives; er; ios; ios-late; late;
  r-cata; m-id; m-b; m-one; m-inl; m-inr; m-pair)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)

------------------------------------------------------------------------
-- 1. The recognised algebra, inverted
------------------------------------------------------------------------

LIST : LF
LIST = Kone ⊕f (Kb int ⊗f Idf)

-- the add's operand: the head first, or the folded tail first
addArg : Bool → SV
addArg true  = sv-pair (sv-var 0) (sv-var 1)
addArg false = sv-pair (sv-var 1) (sv-var 0)

-- ★ what `sumFold?` read off the algebra
record SumAlg {Γ E} (ds : Defs Γ) (alg : Tm Γ E (LF∙ LIST (Bt int)) (Bt int)) (c : ℤ) (s : Sig) (hf : Bool) : Set where
  field
    nilS  : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just (sv-lit {int} c)
    consS : normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1))) ≡ just (sv-op s (addArg hf))
    addS  : isAdd s ≡ true

data SumInv {Γ E} (ds : Defs Γ) : ∀ F {A} → Tm Γ E (LF∙ F A) A → ℤ → Sig → Bool → Set where
  sum-inv : ∀ {alg c s hf} → SumAlg ds alg c s hf → SumInv ds LIST {Bt int} alg c s hf

private
  whenB-inv : ∀ {X : Set} b {m : Maybe X} {x} → whenB b m ≡ just x → b ≡ true × m ≡ just x
  whenB-inv true q = refl , q
  whenB-inv false ()

  ∧-inv : ∀ a {b} → (a ∧ b) ≡ true → a ≡ true × b ≡ true
  ∧-inv true q = refl , q
  ∧-inv false ()

  isIntList-true : ∀ F → isIntList F ≡ true → F ≡ LIST
  isIntList-true (Kone ⊕f (Kb int ⊗f Idf)) q = refl
  isIntList-true Idf ()
  isIntList-true Kone ()
  isIntList-true Kzero ()
  isIntList-true (Kb b) ()
  isIntList-true (Kμ F) ()
  isIntList-true (F ⊗f G) ()
  isIntList-true (Idf ⊕f G) ()
  isIntList-true (Kzero ⊕f G) ()
  isIntList-true (Kb b ⊕f G) ()
  isIntList-true (Kμ F ⊕f G) ()
  isIntList-true ((F ⊕f H) ⊕f G) ()
  isIntList-true ((F ⊗f H) ⊕f G) ()
  isIntList-true (Kone ⊕f Idf) ()
  isIntList-true (Kone ⊕f Kone) ()
  isIntList-true (Kone ⊕f Kzero) ()
  isIntList-true (Kone ⊕f Kb b) ()
  isIntList-true (Kone ⊕f Kμ G) ()
  isIntList-true (Kone ⊕f (G ⊕f H)) ()
  isIntList-true (Kone ⊕f (Idf ⊗f H)) ()
  isIntList-true (Kone ⊕f (Kone ⊗f H)) ()
  isIntList-true (Kone ⊕f (Kzero ⊗f H)) ()
  isIntList-true (Kone ⊕f (Kb float ⊗f H)) ()
  isIntList-true (Kone ⊕f (Kμ G ⊗f H)) ()
  isIntList-true (Kone ⊕f ((G ⊕f K) ⊗f H)) ()
  isIntList-true (Kone ⊕f ((G ⊗f K) ⊗f H)) ()
  isIntList-true (Kone ⊕f (Kb int ⊗f Kone)) ()
  isIntList-true (Kone ⊕f (Kb int ⊗f Kzero)) ()
  isIntList-true (Kone ⊕f (Kb int ⊗f Kb b)) ()
  isIntList-true (Kone ⊕f (Kb int ⊗f Kμ G)) ()
  isIntList-true (Kone ⊕f (Kb int ⊗f (G ⊕f H))) ()
  isIntList-true (Kone ⊕f (Kb int ⊗f (G ⊗f H))) ()

  isInt-true : ∀ A → isInt A ≡ true → A ≡ Bt int
  isInt-true (Bt int) q = refl
  isInt-true (Bt float) ()
  isInt-true One ()
  isInt-true Zero ()
  isInt-true (A ⊗t B) ()
  isInt-true (A ⊕t B) ()
  isInt-true (Ct l X) ()
  isInt-true (Fn k g A B) ()
  isInt-true (Nu F) ()
  isInt-true (μt F) ()

  constOf-inv : ∀ m {c} → constOf m ≡ just c → m ≡ just (sv-lit {int} c)
  constOf-inv (just (sv-lit {int} z)) refl = refl
  constOf-inv (just (sv-lit {float} z)) ()
  constOf-inv nothing ()
  constOf-inv (just sv-unit) ()
  constOf-inv (just (sv-pair a b)) ()
  constOf-inv (just (sv-inl a)) ()
  constOf-inv (just (sv-inr b)) ()
  constOf-inv (just (sv-var k)) ()
  constOf-inv (just (sv-op s x)) ()
  constOf-inv (just (sv-lam1 _ _ _)) ()
  constOf-inv (just (sv-lamω _ _ _)) ()
  constOf-inv (just (sv-lamωᶜ _ _ _)) ()
  constOf-inv (just (sv-ct _)) ()

  -- the add's order, read with its check
  addT : ∀ s a {s′ hf} → isAdd s ≡ a → addIf s true a ≡ just (s′ , hf)
       → just (sv-op s (sv-pair (sv-var 0) (sv-var 1))) ≡ just (sv-op s′ (addArg hf)) × isAdd s′ ≡ true
  addT s true ia refl = refl , ia
  addT s false ia ()

  addF : ∀ s a {s′ hf} → isAdd s ≡ a → addIf s false a ≡ just (s′ , hf)
       → just (sv-op s (sv-pair (sv-var 1) (sv-var 0))) ≡ just (sv-op s′ (addArg hf)) × isAdd s′ ≡ true
  addF s true ia refl = refl , ia
  addF s false ia ()

  addOf-inv : ∀ m {s hf} → addOf m ≡ just (s , hf) → m ≡ just (sv-op s (addArg hf)) × isAdd s ≡ true
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-var 1)))) q = addT s (isAdd s) refl q
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-var 0)))) q = addF s (isAdd s) refl q
  addOf-inv nothing ()
  addOf-inv (just sv-unit) ()
  addOf-inv (just (sv-pair a b)) ()
  addOf-inv (just (sv-inl a)) ()
  addOf-inv (just (sv-inr b)) ()
  addOf-inv (just (sv-var k)) ()
  addOf-inv (just (sv-lit z)) ()
  addOf-inv (just (sv-lam1 _ _ _)) ()
  addOf-inv (just (sv-lamω _ _ _)) ()
  addOf-inv (just (sv-lamωᶜ _ _ _)) ()
  addOf-inv (just (sv-ct _)) ()
  addOf-inv (just (sv-op s sv-unit)) ()
  addOf-inv (just (sv-op s (sv-inl a))) ()
  addOf-inv (just (sv-op s (sv-inr b))) ()
  addOf-inv (just (sv-op s (sv-var k))) ()
  addOf-inv (just (sv-op s (sv-lit z))) ()
  addOf-inv (just (sv-op s (sv-lam1 _ _ _))) ()
  addOf-inv (just (sv-op s (sv-lamω _ _ _))) ()
  addOf-inv (just (sv-op s (sv-lamωᶜ _ _ _))) ()
  addOf-inv (just (sv-op s (sv-ct _))) ()
  addOf-inv (just (sv-op s (sv-op s′ x))) ()
  addOf-inv (just (sv-op s (sv-pair sv-unit b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-pair a a′) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-inl a) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-inr a) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-lit z) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-lam1 _ _ _) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-lamω _ _ _) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-lamωᶜ _ _ _) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-ct _) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-op s′ a) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var (suc (suc k))) b))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) sv-unit))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-pair a b)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-inl b)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-inr b)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-lit z)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-lam1 _ _ _)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-lamω _ _ _)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-lamωᶜ _ _ _)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-ct _)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-op s′ b)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-var 0)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 0) (sv-var (suc (suc k)))))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) sv-unit))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-pair a b)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-inl b)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-inr b)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-lit z)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-lam1 _ _ _)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-lamω _ _ _)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-lamωᶜ _ _ _)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-ct _)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-op s′ b)))) ()
  addOf-inv (just (sv-op s (sv-pair (sv-var 1) (sv-var (suc k))))) ()

  m2-inv : ∀ {X Y Z : Set} {h : X → Y → Z} (a : Maybe X) (b : Maybe Y) {z}
         → m2 h a b ≡ just z → Σ X λ x → Σ Y λ y → a ≡ just x × b ≡ just y × h x y ≡ z
  m2-inv (just x) (just y) refl = x , y , refl , refl , refl
  m2-inv (just x) nothing ()
  m2-inv nothing b ()

  inv3 : ∀ {Γ E} {ds : Defs Γ} {alg : Tm Γ E (LF∙ LIST (Bt int)) (Bt int)} {c s hf}
       → Σ ℤ (λ x → Σ (Sig × Bool) λ y → constOf (normal ds alg (envOf E) (sv-inl sv-unit)) ≡ just x
           × addOf (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))) ≡ just y × (x , y) ≡ (c , s , hf))
       → SumInv ds LIST alg c s hf
  inv3 {E = E} {ds = ds} {alg = alg} (c , (s , hf) , qc , qa , refl) =
    let ad = addOf-inv (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))) qa
    in sum-inv (record { nilS = constOf-inv _ qc ; consS = proj₁ ad ; addS = proj₂ ad })

  inv2 : ∀ {Γ E A} {ds : Defs Γ} F (alg : Tm Γ E (LF∙ F A) A) {c s hf} → F ≡ LIST → A ≡ Bt int
       → m2 _,_ (constOf (normal ds alg (envOf E) (sv-inl sv-unit))) (addOf (normal ds alg (envOf E) (sv-inr (sv-pair (sv-var 0) (sv-var 1)))))
         ≡ just (c , s , hf)
       → SumInv ds F alg c s hf
  inv2 F alg refl refl m = inv3 (m2-inv _ _ m)

-- ★ what `sumFold?` accepts: a list of `Int`s folded into an `Int`, by a recognised algebra
sumFold-inv : ∀ {Γ E A} (ds : Defs Γ) F (alg : Tm Γ E (LF∙ F A) A) {c s hf} → sumFold? ds F alg ≡ just (c , s , hf) → SumInv ds F alg c s hf
sumFold-inv {A = A} ds F alg q =
  let (b , m) = whenB-inv (isIntList F ∧ isInt A) q
      (bF , bA) = ∧-inv (isIntList F) b
  in inv2 F alg (isIntList-true F bF) (isInt-true A bA) m

------------------------------------------------------------------------
-- 2. The fold's run
------------------------------------------------------------------------

-- the list a value holds
elems : MV (μt LIST) → List ⟦ int ⟧b
elems (mmu i (minl x))                      = []
elems (mmu i (minr (mpair (mbase h) tl)))   = h ∷ elems tl

-- a layer's variables: the head (`v0`), the folded tail (`v1`); the lent environment's opaque leaves anything
at : ⟦ int ⟧b → (A : LTy) → ⟦ A ⟧ → Set
at h (Bt int) d = d ≡ h
{-# CATCHALL #-}
at h _ _ = ⊤

σL : ⟦ int ⟧b → ⟦ int ⟧b → Asg
σL h a zero          = at h
σL h a (suc zero)    = at a
σL h a (suc (suc k)) = λ _ _ → ⊤

σT : Asg
σT _ _ _ = ⊤

-- ★ the lent environment stands for itself, when its opaque leaves stand for anything
env-mt : ∀ {σ : Asg} → (∀ A d → σ 1000 A d) → ∀ {E} (e : MV E) → Mt σ (envOf E) E e
env-mt h {One} mone          = m-unit
env-mt h {A ⊗t B} (mpair a b) = m-pair (env-mt h a) (env-mt h b)
env-mt h {Zero} e            = m-var (h _ _)
env-mt h {A ⊕t B} e          = m-var (h _ _)
env-mt h {Ct l X} e          = m-var (h _ _)
env-mt h {Fn k g A B} e      = m-var (h _ _)
env-mt h {Nu F} e            = m-var (h _ _)
env-mt h {μt F} e            = m-var (h _ _)
env-mt h {Bt b} e            = m-var (h _ _)

-- ★ the fold's value, layer by layer: `c` on nil; on cons, what the add of the head and the folded
-- tail stands for
data FoldR (s : Sig) (hf : Bool) (c : ℤ) : List ⟦ int ⟧b → ⟦ int ⟧b → Set where
  f-nil  : FoldR s hf c [] (lit c)
  f-cons : ∀ {h xs a} {w : MV (Bt int)} → FoldR s hf c xs a → Mt (σL h a) (sv-op s (addArg hf)) (Bt int) w
         → FoldR s hf c (h ∷ xs) (er w)

private
  nilR : ∀ {σ s hf c} {w : MV (Bt int)} → Mt σ (sv-lit {int} c) (Bt int) w → FoldR s hf c [] (er w)
  nilR m-lit = f-nil

-- the fold's run on a list, its value, nothing shown, plain
record FOut {Γ} (ds : Defs Γ) {E} (at : SrcPath) (alg : Tm Γ E (LF∙ LIST (Bt int)) (Bt int)) (s : Sig) (hf : Bool) (c : ℤ)
            (e : MV E) (v : MV (μt LIST)) (n : ℕ) : Set where
  constructor fout
  field
    {w}  : MV (Bt int)
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds (lcata LIST {at = at} owns alg) e v n (gives w n′) t
    fr   : FoldR s hf c (elems v) (er w)
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0     -- ★ D704: it enters no loop

-- ★ the recognised fold runs on any list
sumRun : ∀ {Γ} {ds : Defs Γ} {E} {at} {alg : Tm Γ E (LF∙ LIST (Bt int)) (Bt int)} {c s hf}
       → SumAlg ds alg c s hf → (e : MV E) (v : MV (μt LIST)) (n : ℕ) → FOut ds at alg s hf c e v n
sumRun {ds = ds} {alg = alg} sa e (mmu i (minl mone)) n =
  let o = normal-sound {σ = σT} {ds = ds} alg {e = e} {v = minl mone} n (SumAlg.nilS sa) (env-mt (λ _ _ → tt) e) (m-inl m-unit)
  in fout (r-cata late (m-inl (fm-gives m-one)) (go-on (Out.run o))) (nilR (Out.mt o))
          (trans (ios-late (Out.t o) i (gives (Out.w o) (Out.n′ o))) (Out.nio o)) ((_ , refl) , (tt , Out.pl o)) (Out.r0 o)
sumRun {ds = ds} {at = a₀} {alg = alg} sa e (mmu i (minr (mpair (mbase h) tl))) n =
  let r = sumRun {at = a₀} sa e tl n
      o = normal-sound {σ = σL h (er (FOut.w r))} {ds = ds} alg {e = e} {v = minr (mpair (mbase h) (FOut.w r))} (FOut.n′ r) (SumAlg.consS sa) (env-mt (λ _ _ → tt) e)
                (m-inr (m-pair (m-var refl) (m-var refl)))
  in fout (r-cata late (m-inr (fm-gives (m-pair m-b (go-on (fm-gives (m-id (FOut.run r))))))) (go-on (Out.run o)))
          (f-cons (FOut.fr r) (Out.mt o))
          (trans (ios-late (FOut.t r ++ Out.t o) i (gives (Out.w o) (Out.n′ o))) (nio-++ (FOut.t r) (Out.t o) (FOut.nio r) (Out.nio o)))
          ((_ , refl) , ((tt , FOut.pl r) , Out.pl o)) (cong₂ _+_ (FOut.r0 r) (Out.r0 o))
