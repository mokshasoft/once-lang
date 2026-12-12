-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.LentCaseForm — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §5):
-- ★ A BORROWED CASE-FORM FOLD RUNS, AND ITS VALUE IS `CaseForm`'S FOLD OF STDLIB'S `∧`/`∨`.
--
-- `Arm.Monoid.CaseForm` for the lent fold (`lcata BLIST (borrows p) alg`, D520's `r-bcata`): when
-- `monoidFold?` reads the lent algebra as the case form (`CaseAlg`, its environment the layer beside the
-- lent `E`, which the normaliser leaves opaque), the core runs the fold on any lent pair (a list of
-- `Unit + Unit`, an environment), showing the world nothing, plain, entering no loop, to the value
-- `foldr (caseOp z) c` of the list's heads' tags. The layer's run is `CaseForm.caseLayer` at the lent
-- environment; the head's map is the lent one's (`b-inl`/`b-inr` of `b-one`). And the image's path
-- through the fold's call, from any context (`Image.SimulationRun.simI`, its lent case `simBFold`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (Σ; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_; foldr)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.Monoid.LentCaseForm
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (BLIST; BOOL; CaseAlg; module CaseAlg)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (m-unit; m-inl; Out; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; RunMapB; gives; go-on; fm-gives; ios; ios-weave; r-bcata; b-id; b-one; b-inl; b-inr; b-pair)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain; PlainMB)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (caseOp; tag; tags; mt-tag; σT; caseLayer)
import Once.LinCore.Events.RunEliminator
import Once.LinCore.Events.Spends
open import Once.LinCore.Image.Configurations fmt bw using (_∥_; _∷ˢ_)
open import Once.LinCore.Image.Machine fmt bw using (compᴵ)
open import Once.LinCore.Image.Simulation fmt ans bw using (OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (Ctx)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (simI; ios-erase)

-- the lent pair's list
lst : ∀ {E} → MV (μt BLIST ⊗t E) → MV (μt BLIST)
lst (mpair v e) = v

-- the lent fold's algebra
LAlgB : ∀ {Γ} → LTy → Set
LAlgB {Γ} E = Tm Γ (LF∙ BLIST (μt BLIST) ⊗t E) (LF∙ BLIST BOOL) BOOL

-- ★ the lent fold's run on a pair, its value the fold of `caseOp z`, nothing shown, plain, no loop
record LOut {Γ} (ds : Defs Γ) {E} (at : SrcPath) (p : lentOn ≡ true) (alg : LAlgB {Γ} E) (c z : Bool)
            (e : MV (μt BLIST ⊗t E)) (n : ℕ) : Set where
  constructor lout
  field
    {w}  : MV BOOL
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds (lcata BLIST {at = at} (borrows p) alg) e mone n (gives w n′) t
    val  : tag w ≡ foldr (caseOp z) c (tags (lst e))
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0

private
  -- the head's lent map: a tag is its own
  headB : ∀ {Γ} {ds : Defs Γ} {E} {p} {alg : LAlgB {Γ} E} {e : MV E} (h : MV BOOL) {n′}
        → RunMapB ds BLIST p alg e (Kone ⊕f Kone) h n′ (gives h n′) []
  headB (minl mone) = b-inl (fm-gives b-one)
  headB (minr mone) = b-inr (fm-gives b-one)

  headBP : ∀ {Γ} {ds : Defs Γ} {E} {p} {alg : LAlgB {Γ} E} {e : MV E} (h : MV BOOL) {n′}
         → PlainMB (headB {ds = ds} {p = p} {alg = alg} {e = e} h {n′})
  headBP (minl mone) = tt
  headBP (minr mone) = tt

  headBR : ∀ {Γ} {ds : Defs Γ} {E} {p} {alg : LAlgB {Γ} E} {e : MV E} (h : MV BOOL) {n′}
         → Once.LinCore.Events.RunEliminator.foldMapB fmt ans bw (Once.LinCore.Events.Spends.roundsAlg fmt ans bw) (headB {ds = ds} {p = p} {alg = alg} {e = e} h {n′}) ≡ 0
  headBR (minl mone) = refl
  headBR (minr mone) = refl

-- ★ the borrowed case-form fold runs on any lent pair
-- (by the list, the environment beside it: the recursion on the list)
lentListRun : ∀ {Γ} {ds : Defs Γ} {E} {at} {p} {alg : LAlgB {Γ} E} {c z}
            → CaseAlg ds alg c z → (v : MV (μt BLIST)) (e : MV E) (n : ℕ) → LOut ds at p alg c z (mpair v e) n
lentListRun {ds = ds} {alg = alg} {c = c} ca (mmu i (minl mone)) e n =
  let o = normal-sound {σ = σT} {ds = ds} alg {e = mpair (minl mone) e} {v = minl mone} n (CaseAlg.nilS ca)
            (env-mt (λ _ _ → tt) (mpair (minl mone) e)) (m-inl m-unit)
  in lout (r-bcata (b-inl (fm-gives b-one)) (go-on (Out.run o))) (mt-tag c (Out.mt o)) (Out.nio o) (tt , Out.pl o) (Out.r0 o)
lentListRun {ds = ds} {at = a₀} {p = p} {alg = alg} {c = c} {z = z} ca (mmu i (minr (mpair h tl))) e n =
  let r = lentListRun {at = a₀} {p = p} ca tl e n
      L = caseLayer ca (mpair (minr (mpair h tl)) e) h (LOut.w r) (LOut.n′ r)
      o = proj₁ (proj₂ L)
  in lout (r-bcata (b-inr (fm-gives (b-pair (headB h) (go-on (fm-gives (b-id (LOut.run r))))))) (go-on (Out.run o)))
          (trans (proj₂ (proj₂ L)) (cong (caseOp z (tag h)) (LOut.val r)))
          (nio-++ (LOut.t r) (Out.t o) (LOut.nio r) (Out.nio o))
          ((headBP h , LOut.pl r) , Out.pl o) (cong₂ _+_ (cong₂ _+_ (headBR h) (LOut.r0 r)) (Out.r0 o))

lentCaseRun : ∀ {Γ} {ds : Defs Γ} {E} {at} {p} {alg : LAlgB {Γ} E} {c z}
            → CaseAlg ds alg c z → (e : MV (μt BLIST ⊗t E)) (n : ℕ) → LOut ds at p alg c z e n
lentCaseRun {at = a₀} {p = p} ca (mpair v e) n = lentListRun {at = a₀} {p = p} ca v e n

------------------------------------------------------------------------
-- ★ THE IMAGE'S PATH through the lent fold's call (as `CaseForm.casePath`): from any context, the image
-- of the fold steps to the context's code with the fold's value pushed, showing the world nothing
------------------------------------------------------------------------

record LentPath {Γ} (ds : Defs Γ) {E} (at : SrcPath) (p : lentOn ≡ true) (alg : LAlgB {Γ} E) (c z : Bool)
                (e : MV (μt BLIST ⊗t E)) (n : ℕ) (κ : Ctx e BOOL) : Set where
  constructor lpath
  field
    lo   : LOut ds at p alg c z e n
    path : OutI (compᴵ ds (lcata BLIST {at = at} (borrows p) alg) (Ctx.k κ)) (Ctx.ρ κ) (Ctx.es κ ∥ mone ∷ˢ Ctx.os κ) n (LOut.t lo)
                (Ctx.k κ) (Ctx.ρ κ) (Ctx.es κ ∥ LOut.w lo ∷ˢ Ctx.os κ) (LOut.n′ lo) (rounds (LOut.run lo))
    nio  : ios (OutI.mt path) ≡ []

lentPath : ∀ {Γ} {ds : Defs Γ} {E} {at} {p} {alg : LAlgB {Γ} E} {c z}
         → CaseAlg ds alg c z → (e : MV (μt BLIST ⊗t E)) (n : ℕ) (κ : Ctx e BOOL) → LentPath ds at p alg c z e n κ
lentPath {at = a₀} {p = p} ca e n κ =
  let lo = lentCaseRun {at = a₀} {p = p} ca e n
      q  = simI (LOut.run lo) (LOut.pl lo) κ
  in lpath lo q (trans (ios-weave (OutI.woven q)) (trans (ios-erase (LOut.t lo)) (LOut.nio lo)))
