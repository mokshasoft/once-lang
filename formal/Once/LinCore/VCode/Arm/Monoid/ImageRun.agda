-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.ImageRun (was `SumFoldRun`, T4b) — plan 0.159 R2b (D673 (a)): ★ A RECOGNISED
-- FOLD RUNS. When `CoreOpt.Recognise.Monoid.monoidFold?` accepts a fold's algebra (`MonoidAlg`: the
-- normal form is the constant `c` on nil and the op `s` of the head or a literal (`Gen`) and
-- the folded tail on cons), the core runs the fold (`r-cata late`, the loop's
-- free schedule) on any list of its words, to the value `FoldR` names layer by
-- layer, showing the world nothing, and plain (`Plain`). What the image's
-- fold block is predicted to do (D673 (b)) and what the VCode loop must
-- match (O2).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Bool.Base using (Bool)
open import Data.Integer.Base using (ℤ)
open import Data.Empty using (⊥)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _,_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int; ⟦_⟧b)

module Once.LinCore.VCode.Arm.Monoid.ImageRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-lit; sv-op; envOf)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-lit)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; NAT; GenAt; at-head; at-lit; opArg; MonoidAlg; module MonoidAlg; NatAlg; module NatAlg)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg₀; erAsg; Asg; NoFn; Mt; m-hidden; m-unit; m-pair; m-inl; m-inr; m-var; m-lit; Out; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; go-on; fm-gives; er; ios; ios-late; late;
  r-cata; m-id; m-b; m-one; m-inl; m-inr; m-pair)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)

------------------------------------------------------------------------
-- The fold's run
------------------------------------------------------------------------

-- the list a value holds
elems : ∀ {b} → MV (μt (LIST b)) → List ⟦ b ⟧b
elems (mmu i (minl x))                      = []
elems (mmu i (minr (mpair (mbase h) tl)))   = h ∷ elems tl

-- ★ (D798) a counter as the list of its operands: the literal `k` once per successor
nels : ℤ → MV (μt NAT) → List ⟦ int ⟧b
nels k (mmu i (minl mone)) = []
nels k (mmu i (minr t))    = lit {int} k ∷ nels k t

-- an element's operand: itself, or the literal
genV : ∀ {g b} → GenAt g b → ⟦ b ⟧b → ⟦ int ⟧b
genV at-head      h = h
genV (at-lit {k}) h = lit {int} k

-- a layer's variables: the head (`v0`), the folded tail (`v1`), each a base's; the lent environment's
-- opaque leaves anything
at : ∀ {b} → ⟦ b ⟧b → (A : LTy) → ⟦ A ⟧ → Set
at {b} h (Bt b′) d = _≡_ {A = Σ Base ⟦_⟧b} (b′ , d) (b , h)
{-# CATCHALL #-}
at h _ _ = ⊥

σL₀ : ∀ {b} → ⟦ b ⟧b → ⟦ int ⟧b → Asg₀
σL₀ h a zero             = at h
σL₀ h a (suc zero)       = at {int} a
σL₀ h a (suc (suc k))    = λ _ _ → ⊥

σL : ∀ {b} → ⟦ b ⟧b → ⟦ int ⟧b → Asg
σL h a = erAsg (σL₀ h a)

noL : ∀ {b} (h : ⟦ b ⟧b) a → NoFn (σL h a)
noL h a zero          f = f
noL h a (suc zero)    f = f
noL h a (suc (suc k)) f = f

σT : Asg
σT = erAsg (λ _ _ _ → ⊥)

noT : NoFn σT
noT _ f = f

-- ★ the lent environment stands for itself, its opaque leaves for anything
env-mt : ∀ {σ : Asg} {E} (e : MV E) → Mt σ (envOf E) E e
env-mt {E = One} mone          = m-unit
env-mt {E = A ⊗t B} (mpair a b) = m-pair (env-mt a) (env-mt b)
env-mt {E = Zero} e            = m-hidden
env-mt {E = A ⊕t B} e          = m-hidden
env-mt {E = Ct l X} e          = m-hidden
env-mt {E = Fn k g A B} e      = m-hidden
env-mt {E = Nu F} e            = m-hidden
env-mt {E = μt F} e            = m-hidden
env-mt {E = Bt b} e            = m-hidden

-- ★ the fold's value, layer by layer: `c` on nil; on cons, what the op of the generated operand and
-- the folded tail stands for
data FoldR {b} (g : Gen) (s : Sig) (hf : Bool) (c : ℤ) : List ⟦ b ⟧b → ⟦ int ⟧b → Set where
  f-nil  : FoldR g s hf c [] (lit c)
  f-cons : ∀ {h xs a} {w : MV (Bt int)} → FoldR g s hf c xs a → Mt (σL h a) (sv-op s (opArg g hf)) (Bt int) w
         → FoldR g s hf c (h ∷ xs) (er w)

private
  nilR : ∀ {σ b g s hf c} {w : MV (Bt int)} → Mt σ (sv-lit {int} c) (Bt int) w → FoldR {b} g s hf c [] (er w)
  nilR m-lit = f-nil

-- the fold's run on a value of the layer `F`, its value `FoldR`'s over the elements `xs`, nothing shown,
-- plain (D798: a list's elements are its heads, a counter's its operands)
record FOut {Γ} (ds : Defs Γ) {E F} (at : SrcPath) (alg : Tm Γ E (LF∙ F (Bt int)) (Bt int)) (g : Gen) (s : Sig) (hf : Bool) (c : ℤ)
            {b} (xs : List ⟦ b ⟧b) (e : MV E) (v : MV (μt F)) (n : ℕ) : Set where
  constructor fout
  field
    {w}  : MV (Bt int)
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds (lcata F {at = at} owns alg) e v n (gives w n′) t
    fr   : FoldR g s hf c xs (er w)
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0     -- ★ D704: it enters no loop

-- ★ the recognised fold runs on any list
foldRun : ∀ {Γ} {ds : Defs Γ} {E b} {at} {alg : Tm Γ E (LF∙ (LIST b) (Bt int)) (Bt int)} {c g s hf}
       → MonoidAlg ds alg c g s hf → (e : MV E) (v : MV (μt (LIST b))) (n : ℕ) → FOut ds at alg g s hf c {b} (elems v) e v n
foldRun {ds = ds} {alg = alg} sa e (mmu i (minl mone)) n =
  let o = normal-sound {σ = σT} {ds = ds} noT alg {e = e} {v = minl mone} n (MonoidAlg.nilS sa) (env-mt e) (m-inl m-unit)
  in fout (r-cata late (m-inl (fm-gives m-one)) (go-on (Out.run o))) (nilR (Out.mt o))
          (trans (ios-late (Out.t o) i (gives (Out.w o) (Out.n′ o))) (Out.nio o)) ((_ , refl) , (tt , Out.pl o)) (Out.r0 o)
foldRun {ds = ds} {at = a₀} {alg = alg} sa e (mmu i (minr (mpair (mbase h) tl))) n =
  let r = foldRun {at = a₀} sa e tl n
      o = normal-sound {σ = σL h (er (FOut.w r))} {ds = ds} (noL h (er (FOut.w r))) alg {e = e} {v = minr (mpair (mbase h) (FOut.w r))} (FOut.n′ r) (MonoidAlg.consS sa) (env-mt e)
                (m-inr (m-pair (m-var refl) (m-var refl)))
  in fout (r-cata late (m-inr (fm-gives (m-pair m-b (go-on (fm-gives (m-id (FOut.run r))))))) (go-on (Out.run o)))
          (f-cons (FOut.fr r) (Out.mt o))
          (trans (ios-late (FOut.t r ++ Out.t o) i (gives (Out.w o) (Out.n′ o))) (nio-++ (FOut.t r) (Out.t o) (FOut.nio r) (Out.nio o)))
          ((_ , refl) , ((tt , FOut.pl r) , Out.pl o)) (cong₂ _+_ (FOut.r0 r) (Out.r0 o))

-- ★ (D798) the counter's op-form fold runs on any counter, its value the fold over the counter's operands
foldNatRun : ∀ {Γ} {ds : Defs Γ} {E} {at} {alg : Tm Γ E (LF∙ NAT (Bt int)) (Bt int)} {c k s hf}
           → NatAlg ds alg c k s hf → (e : MV E) (v : MV (μt NAT)) (n : ℕ) → FOut ds at alg (g-lit k) s hf c {int} (nels k v) e v n
foldNatRun {ds = ds} {alg = alg} na e (mmu i (minl mone)) n =
  let o = normal-sound {σ = σT} {ds = ds} noT alg {e = e} {v = minl mone} n (NatAlg.nilS na) (env-mt e) (m-inl m-unit)
  in fout (r-cata late (m-inl (fm-gives m-one)) (go-on (Out.run o))) (nilR (Out.mt o))
          (trans (ios-late (Out.t o) i (gives (Out.w o) (Out.n′ o))) (Out.nio o)) ((_ , refl) , (tt , Out.pl o)) (Out.r0 o)
foldNatRun {ds = ds} {at = a₀} {alg = alg} {k = k} na e (mmu i (minr tl)) n =
  let r = foldNatRun {at = a₀} na e tl n
      o = normal-sound {σ = σL (lit {int} k) (er (FOut.w r))} {ds = ds} (noL (lit {int} k) (er (FOut.w r))) alg {e = e} {v = minr (FOut.w r)} (FOut.n′ r) (NatAlg.consS na) (env-mt e)
                (m-inr (m-var refl))
  in fout (r-cata late (m-inr (fm-gives (m-id (FOut.run r)))) (go-on (Out.run o)))
          (f-cons (FOut.fr r) (Out.mt o))
          (trans (ios-late (FOut.t r ++ Out.t o) i (gives (Out.w o) (Out.n′ o))) (nio-++ (FOut.t r) (Out.t o) (FOut.nio r) (Out.nio o)))
          ((_ , refl) , (FOut.pl r , Out.pl o)) (cong₂ _+_ (FOut.r0 r) (Out.r0 o))
