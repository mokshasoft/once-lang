-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.CaseForm — plan 0.159 T3b S6a (D768; docs/design/t3b/design.md §4.2,
-- §4.4): ★ A CASE-FORM FOLD RUNS, AND ITS VALUE IS A FOLD OF STDLIB'S `∧`/`∨`.
--
-- When `CoreOpt.Recognise.Monoid.caseFold?` reads a fold's algebra (`CaseAlg`: the nil's normal
-- form the tag `c`; with the head the zero `z`, the zero's tag; with the other tag, the folded
-- tail), the core runs the fold (`r-cata now`) on any list of `Unit + Unit`, showing the world
-- nothing, plain, entering no loop, to the value `foldr (caseOp z) c` of its heads' tags.
-- `caseOp z` is stdlib's `_∧_` at `z = false` (`and`) and `_∨_` at `z = true` (`or`): the monoid
-- `x ∙ y = if x ≡ z then z else y` on the two tags (`false` is `inl`, `true` is `inr`), with the
-- left zero `z` (`Data.Bool.Properties.∧-zeroˡ`/`∨-zeroˡ`, `zero-op`) and the unit `not z`
-- (`∧-identityˡ`/`∨-identityˡ`, `unit-op`). What the drain arm's answer is matched against
-- (`VCode.Arm.Monoid.Drain`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_; foldr)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Monoid.CaseForm
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-unit; sv-inl; sv-inr; sv-var; sv-pair)
open import Once.LinCore.CoreOpt.Recognise.Monoid fmt using (tagSV)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (BLIST; BOOL; CaseAlg; module CaseAlg)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; Mt; m-unit; m-pair; m-inl; m-inr; m-var; Out; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; RunMap; gives; go-on; fm-gives; er; ios; ios-weave; now;
  r-cata; m-id; m-one; m-inl; m-inr; m-pair)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain; PlainM)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
import Once.LinCore.Events.RunEliminator
import Once.LinCore.Events.Spends
open import Once.LinCore.Image.Configurations fmt bw using (_∥_; _∷ˢ_)
open import Once.LinCore.Image.Machine fmt bw using (compᴵ)
open import Once.LinCore.Image.Simulation fmt ans bw using (OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (Ctx)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (simI; ios-erase)

------------------------------------------------------------------------
-- 1. ★ THE MONOID: stdlib's `∧` (zero `false`) or `∨` (zero `true`)
------------------------------------------------------------------------

caseOp : Bool → Bool → Bool → Bool
caseOp false = _∧_
caseOp true  = _∨_

-- the zero is a left zero (`∧-zeroˡ`, `∨-zeroˡ`), the other tag a left unit (`∧-identityˡ`, `∨-identityˡ`)
zero-op : ∀ z y → caseOp z z y ≡ z
zero-op false y = refl
zero-op true  y = refl

unit-op : ∀ z y → caseOp z (not z) y ≡ y
unit-op false y = refl
unit-op true  y = refl

------------------------------------------------------------------------
-- 2. Tags
------------------------------------------------------------------------

-- a `Unit + Unit` value's tag, and the value of a tag
tag : MV BOOL → Bool
tag (minl mone) = false
tag (minr mone) = true

tagMV : Bool → MV BOOL
tagMV false = minl mone
tagMV true  = minr mone

tag-mv : ∀ (v : MV BOOL) → tagMV (tag v) ≡ v
tag-mv (minl mone) = refl
tag-mv (minr mone) = refl

-- the list's heads' tags
tags : MV (μt BLIST) → List Bool
tags (mmu i (minl x))             = []
tags (mmu i (minr (mpair h tl)))  = tag h ∷ tags tl

-- a tag's normal form stands for its value
tag-mt : ∀ {σ : Asg} t → Mt σ (tagSV t) BOOL (tagMV t)
tag-mt false = m-inl m-unit
tag-mt true  = m-inr m-unit

-- and only for it
mt-tag : ∀ {σ : Asg} t {w : MV BOOL} → Mt σ (tagSV t) BOOL w → tag w ≡ t
mt-tag false (m-inl m-unit) = refl
mt-tag true  (m-inr m-unit) = refl

-- the cons layer's variables: the folded tail (`v1`); the head is a tag, not a variable
σC : MV BOOL → Asg
σC a (suc zero) A d = _≡_ {A = Σ LTy ⟦_⟧} (A , d) (BOOL , er a)
{-# CATCHALL #-}
σC a k A d = ⊤

σT : Asg
σT _ _ _ = ⊤

private
  er-tag : ∀ (w a : MV BOOL) → er w ≡ er a → tag w ≡ tag a
  er-tag (minl mone) (minl mone) e = refl
  er-tag (minr mone) (minr mone) e = refl
  er-tag (minl mone) (minr mone) ()
  er-tag (minr mone) (minl mone) ()

  snd-Σ : ∀ {A : LTy} {d d′ : ⟦ A ⟧} → _≡_ {A = Σ LTy ⟦_⟧} (A , d) (A , d′) → d ≡ d′
  snd-Σ refl = refl

  -- the tail's normal form stands for the folded tail
  mt-tail : ∀ {a : MV BOOL} {w : MV BOOL} → Mt (σC a) (sv-var 1) BOOL w → tag w ≡ tag a
  mt-tail {a} {w} (m-var p) = er-tag w a (snd-Σ p)

------------------------------------------------------------------------
-- 3. ★ THE FOLD'S RUN
------------------------------------------------------------------------

-- the fold's run on a list, its value the fold of `caseOp z`, nothing shown, plain, no loop
record COut {Γ} (ds : Defs Γ) {E} (at : SrcPath) (alg : Tm Γ E (LF∙ BLIST BOOL) BOOL) (c z : Bool)
            (e : MV E) (v : MV (μt BLIST)) (n : ℕ) : Set where
  constructor cout
  field
    {w}  : MV BOOL
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds (lcata BLIST {at = at} owns alg) e v n (gives w n′) t
    val  : tag w ≡ foldr (caseOp z) c (tags v)
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0     -- ★ D704: it enters no loop

private
  -- the head is the zero: its own tag
  at-zero : ∀ {Γ} {ds : Defs Γ} {E} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {c z} → CaseAlg ds alg c z
          → ∀ (e : MV E) (a : MV BOOL) n → Out (σC a) ds alg e (minr (mpair (tagMV z) a)) n (tagSV z)
  at-zero {alg = alg} {z = z} ca e a n =
    normal-sound alg {e = e} {v = minr (mpair (tagMV z) a)} n (CaseAlg.zeroS ca) (env-mt (λ _ _ → tt) e)
      (m-inr (m-pair (tag-mt z) (m-var refl)))

  -- the head is the unit: the folded tail
  at-unit : ∀ {Γ} {ds : Defs Γ} {E} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {c z} → CaseAlg ds alg c z
          → ∀ (e : MV E) (a : MV BOOL) n → Out (σC a) ds alg e (minr (mpair (tagMV (not z)) a)) n (sv-var 1)
  at-unit {alg = alg} {z = z} ca e a n =
    normal-sound alg {e = e} {v = minr (mpair (tagMV (not z)) a)} n (CaseAlg.unitS ca) (env-mt (λ _ _ → tt) e)
      (m-inr (m-pair (tag-mt (not z)) (m-var refl)))

  layer : ∀ {Γ} {ds : Defs Γ} {E} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {c z} → CaseAlg ds alg c z
        → ∀ (e : MV E) (h a : MV BOOL) n → Σ _ λ sy → Σ (Out (σC a) ds alg e (minr (mpair h a)) n sy) λ o → tag (Out.w o) ≡ caseOp z (tag h) (tag a)
  layer {z = false} ca e (minl mone) a n = let o = at-zero ca e a n in _ , o , mt-tag false (Out.mt o)
  layer {z = false} ca e (minr mone) a n = let o = at-unit ca e a n in _ , o , mt-tail (Out.mt o)
  layer {z = true}  ca e (minl mone) a n = let o = at-unit ca e a n in _ , o , mt-tail (Out.mt o)
  layer {z = true}  ca e (minr mone) a n = let o = at-zero ca e a n in _ , o , mt-tag true (Out.mt o)

  -- the head's map: a tag is its own (`m-one` under the tag)
  headM : ∀ {Γ} {ds : Defs Γ} {E} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {e : MV E} (h : MV BOOL) {n′}
        → RunMap ds BLIST alg e (Kone ⊕f Kone) h n′ (gives h n′) []
  headM (minl mone) = m-inl (fm-gives m-one)
  headM (minr mone) = m-inr (fm-gives m-one)

  headP : ∀ {Γ} {ds : Defs Γ} {E} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {e : MV E} (h : MV BOOL) {n′}
        → PlainM (headM {ds = ds} {alg = alg} {e = e} h {n′})
  headP (minl mone) = tt
  headP (minr mone) = tt

  headR : ∀ {Γ} {ds : Defs Γ} {E} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {e : MV E} (h : MV BOOL) {n′}
        → Once.LinCore.Events.RunEliminator.foldMap fmt ans bw (Once.LinCore.Events.Spends.roundsAlg fmt ans bw) (headM {ds = ds} {alg = alg} {e = e} h {n′}) ≡ 0
  headR (minl mone) = refl
  headR (minr mone) = refl

-- (T3b S6b) a layer's run, for the lent fold's (`Arm.Monoid.LentCaseForm`): its algebra's environment any
caseLayer : ∀ {Γ} {ds : Defs Γ} {E} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {c z} → CaseAlg ds alg c z
          → ∀ (e : MV E) (h a : MV BOOL) n → Σ _ λ sy → Σ (Out (σC a) ds alg e (minr (mpair h a)) n sy) λ o → tag (Out.w o) ≡ caseOp z (tag h) (tag a)
caseLayer = layer

-- ★ the case-form fold runs on any list
caseFoldRun : ∀ {Γ} {ds : Defs Γ} {E} {at} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {c z}
            → CaseAlg ds alg c z → (e : MV E) (v : MV (μt BLIST)) (n : ℕ) → COut ds at alg c z e v n
caseFoldRun {ds = ds} {alg = alg} {c = c} ca e (mmu i (minl mone)) n =
  let o = normal-sound {σ = σT} {ds = ds} alg {e = e} {v = minl mone} n (CaseAlg.nilS ca) (env-mt (λ _ _ → tt) e) (m-inl m-unit)
  in cout (r-cata now (m-inl (fm-gives m-one)) (go-on (Out.run o))) (mt-tag c (Out.mt o))
          (Out.nio o) (refl , (tt , Out.pl o)) (Out.r0 o)
caseFoldRun {ds = ds} {at = a₀} {alg = alg} {c = c} {z = z} ca e (mmu i (minr (mpair h tl))) n =
  let r = caseFoldRun {at = a₀} ca e tl n
      L = layer ca e h (COut.w r) (COut.n′ r)
      o = proj₁ (proj₂ L)
  in cout (r-cata now (m-inr (fm-gives (m-pair (headM h) (go-on (fm-gives (m-id (COut.run r))))))) (go-on (Out.run o)))
          (trans (proj₂ (proj₂ L)) (cong (caseOp z (tag h)) (COut.val r)))
          (nio-++ (COut.t r) (Out.t o) (COut.nio r) (Out.nio o))
          (refl , ((headP h , COut.pl r) , Out.pl o)) (cong₂ _+_ (cong₂ _+_ (headR h) (COut.r0 r)) (Out.r0 o))

------------------------------------------------------------------------
-- 4. ★ THE IMAGE'S PATH through the fold (as `ImagePath.foldPath`): from any context, the image of
-- the fold steps to the context's code with the fold's value pushed, showing the world nothing
------------------------------------------------------------------------

record CasePath {Γ} (ds : Defs Γ) {E} (at : SrcPath) (alg : Tm Γ E (LF∙ BLIST BOOL) BOOL) (c z : Bool)
                (e : MV E) (v : MV (μt BLIST)) (n : ℕ) (κ : Ctx e BOOL) : Set where
  constructor cpath
  field
    co   : COut ds at alg c z e v n
    path : OutI (compᴵ ds (lcata BLIST {at = at} owns alg) (Ctx.k κ)) (Ctx.ρ κ) (Ctx.es κ ∥ v ∷ˢ Ctx.os κ) n (COut.t co)
                (Ctx.k κ) (Ctx.ρ κ) (Ctx.es κ ∥ COut.w co ∷ˢ Ctx.os κ) (COut.n′ co) (rounds (COut.run co))
    nio  : ios (OutI.mt path) ≡ []

casePath : ∀ {Γ} {ds : Defs Γ} {E} {at} {alg : Tm Γ E (LF∙ BLIST BOOL) BOOL} {c z}
         → CaseAlg ds alg c z → (e : MV E) (v : MV (μt BLIST)) (n : ℕ) (κ : Ctx e BOOL) → CasePath ds at alg c z e v n κ
casePath ca e v n κ =
  let co = caseFoldRun ca e v n
      p  = simI (COut.run co) (COut.pl co) κ
  in cpath co p (trans (ios-weave (OutI.woven p)) (trans (ios-erase (COut.t co)) (COut.nio co)))
