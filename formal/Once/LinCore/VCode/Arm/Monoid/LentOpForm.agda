-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.LentOpForm — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §5):
-- ★ A BORROWED OP-FORM FOLD RUNS, AND ITS VALUE IS `ImageRun.FoldR`'S.
--
-- `Arm.Monoid.ImageRun` for the lent fold (`lcata (LIST b) (borrows p) alg`, D520's `r-bcata`): when
-- `monoidFold?` reads the lent algebra as the op form (`MonoidAlg`, its environment the layer beside the
-- lent `E`, which the normaliser leaves opaque), the core runs the fold on any lent pair (a list of a base,
-- an environment), showing the world nothing, plain, entering no loop, to the value `FoldR` names over
-- the list's elements, the owned fold's. The head's lent map is the base's (`b-b`); the tail's the fold
-- again (`b-id`). And the image's path through the fold's call, from any context (`Image.SimulationRun.simI`,
-- its lent case `simBFold`).
--
-- (D798) The run and the path are stated at any layer, over the elements `FoldR` reads (`LOOut`'s `xs`):
-- a list's are its heads (`elems`); a counter is the list of its operands, the literal once per successor
-- (`nels`), and its op-form fold (`NatAlg`) runs to that list's `FoldR` (`lentNatRun`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Integer.Base using (ℤ)
open import Data.Unit.Base using (⊤; tt)
open import Data.Product.Base using (_,_)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int; ⟦_⟧b)

module Once.LinCore.VCode.Arm.Monoid.LentOpForm
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-lit)
open import Once.LinCore.CoreOpt.Recognise.Entry using (Gen; g-lit)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST; NAT; MonoidAlg; module MonoidAlg; NatAlg; module NatAlg)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-unit; m-pair; m-inl; m-inr; m-var; m-lit; Out; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; go-on; fm-gives; er; ios; ios-weave; r-bcata; b-id; b-one; b-b; b-inl; b-inr; b-pair)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (Plain)
open import Once.LinCore.Events.Spends fmt ans bw using (rounds)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (FoldR; f-nil; f-cons; elems; nels; σL; noL; σT; noT; env-mt)
open import Once.LinCore.Image.Configurations fmt bw using (_∥_; _∷ˢ_)
open import Once.LinCore.Image.Machine fmt bw using (compᴵ)
open import Once.LinCore.Image.Simulation fmt ans bw using (OutI)
open import Once.LinCore.Image.SimulationLoop fmt ans bw using (Ctx)
open import Once.LinCore.Image.SimulationRun fmt ans bw using (simI; ios-erase)

-- the lent pair's list, and (D798) its counter
lstL : ∀ {b E} → MV (μt (LIST b) ⊗t E) → MV (μt (LIST b))
lstL (mpair v e) = v

natL : ∀ {E} → MV (μt NAT ⊗t E) → MV (μt NAT)
natL (mpair v e) = v

-- the lent fold's algebra at its layer (for a list and a counter, `shapeF F` is `F`)
LAlg : ∀ {Γ} → LF → LTy → Set
LAlg {Γ} F E = Tm Γ (LF∙ F (μt F) ⊗t E) (LF∙ (shapeF F) (Bt int)) (Bt int)

LAlgL : ∀ {Γ} → Base → LTy → Set
LAlgL {Γ} b E = LAlg {Γ} (LIST b) E

-- ★ the lent fold's run on a pair, its value `FoldR`'s over the elements `xs`, nothing shown, plain, no loop
record LOOut {Γ} (ds : Defs Γ) {F E} (at : SrcPath) (p : lentOn ≡ true) (alg : LAlg {Γ} F E) (g : Gen) (s : Sig) (hf : Bool) (c : ℤ)
             {b} (xs : List ⟦ b ⟧b) (e : MV (μt F ⊗t E)) (n : ℕ) : Set where
  constructor loout
  field
    {w}  : MV (Bt int)
    {n′} : ℕ
    {t}  : Trace
    run  : Run ds (lcata F {at = at} (borrows p) alg) e mone n (gives w n′) t
    fr   : FoldR g s hf c xs (er w)
    nio  : ios t ≡ []
    pl   : Plain run
    r0   : rounds run ≡ 0

private
  nilR : ∀ {σ b g s hf c} {w : MV (Bt int)} → Mt σ (sv-lit {int} c) (Bt int) w → FoldR {b} g s hf c [] (er w)
  nilR m-lit = f-nil

-- ★ the borrowed op-form fold runs on any lent pair
-- (by the list, the environment beside it: the recursion on the list)
lentOpListRun : ∀ {Γ} {ds : Defs Γ} {b E} {at} {p} {alg : LAlgL {Γ} b E} {c g s hf}
              → MonoidAlg ds alg c g s hf → (v : MV (μt (LIST b))) (e : MV E) (n : ℕ) → LOOut ds at p alg g s hf c {b} (elems v) (mpair v e) n
lentOpListRun {ds = ds} {alg = alg} sa (mmu i (minl mone)) e n =
  let o = normal-sound {σ = σT} {ds = ds} noT alg {e = mpair (minl mone) e} {v = minl mone} n (MonoidAlg.nilS sa)
            (env-mt (mpair (minl mone) e)) (m-inl m-unit)
  in loout (r-bcata (b-inl (fm-gives b-one)) (go-on (Out.run o))) (nilR (Out.mt o)) (Out.nio o) (tt , Out.pl o) (Out.r0 o)
lentOpListRun {ds = ds} {at = a₀} {p = p} {alg = alg} sa (mmu i (minr (mpair (mbase h) tl))) e n =
  let r = lentOpListRun {at = a₀} {p = p} sa tl e n
      o = normal-sound {σ = σL h (er (LOOut.w r))} {ds = ds} (noL h (er (LOOut.w r))) alg {e = mpair (minr (mpair (mbase h) tl)) e} {v = minr (mpair (mbase h) (LOOut.w r))}
            (LOOut.n′ r) (MonoidAlg.consS sa) (env-mt (mpair (minr (mpair (mbase h) tl)) e))
            (m-inr (m-pair (m-var refl) (m-var refl)))
  in loout (r-bcata (b-inr (fm-gives (b-pair b-b (go-on (fm-gives (b-id (LOOut.run r))))))) (go-on (Out.run o)))
           (f-cons (LOOut.fr r) (Out.mt o))
           (nio-++ (LOOut.t r) (Out.t o) (LOOut.nio r) (Out.nio o))
           ((tt , LOOut.pl r) , Out.pl o) (cong₂ _+_ (cong₂ _+_ refl (LOOut.r0 r)) (Out.r0 o))

lentOpRun : ∀ {Γ} {ds : Defs Γ} {b E} {at} {p} {alg : LAlgL {Γ} b E} {c g s hf}
          → MonoidAlg ds alg c g s hf → (e : MV (μt (LIST b) ⊗t E)) (n : ℕ) → LOOut ds at p alg g s hf c {b} (elems (lstL e)) e n
lentOpRun {at = a₀} {p = p} sa (mpair v e) n = lentOpListRun {at = a₀} {p = p} sa v e n

-- ★ (D798) the counter's op-form fold runs on any lent pair, its value the fold over the counter's operands
lentNatCounterRun : ∀ {Γ} {ds : Defs Γ} {E} {at} {p} {alg : LAlg {Γ} NAT E} {c k s hf}
                  → NatAlg ds alg c k s hf → (v : MV (μt NAT)) (e : MV E) (n : ℕ) → LOOut ds at p alg (g-lit k) s hf c {int} (nels k v) (mpair v e) n
lentNatCounterRun {ds = ds} {alg = alg} na (mmu i (minl mone)) e n =
  let o = normal-sound {σ = σT} {ds = ds} noT alg {e = mpair (minl mone) e} {v = minl mone} n (NatAlg.nilS na)
            (env-mt (mpair (minl mone) e)) (m-inl m-unit)
  in loout (r-bcata (b-inl (fm-gives b-one)) (go-on (Out.run o))) (nilR (Out.mt o)) (Out.nio o) (tt , Out.pl o) (Out.r0 o)
lentNatCounterRun {ds = ds} {at = a₀} {p = p} {alg = alg} {k = k} na (mmu i (minr tl)) e n =
  let r = lentNatCounterRun {at = a₀} {p = p} na tl e n
      o = normal-sound {σ = σL (lit {int} k) (er (LOOut.w r))} {ds = ds} (noL (lit {int} k) (er (LOOut.w r))) alg {e = mpair (minr tl) e} {v = minr (LOOut.w r)}
            (LOOut.n′ r) (NatAlg.consS na) (env-mt (mpair (minr tl) e))
            (m-inr (m-var refl))
  in loout (r-bcata (b-inr (fm-gives (b-id (LOOut.run r)))) (go-on (Out.run o)))
           (f-cons (LOOut.fr r) (Out.mt o))
           (nio-++ (LOOut.t r) (Out.t o) (LOOut.nio r) (Out.nio o))
           (LOOut.pl r , Out.pl o) (cong₂ _+_ (LOOut.r0 r) (Out.r0 o))

lentNatRun : ∀ {Γ} {ds : Defs Γ} {E} {at} {p} {alg : LAlg {Γ} NAT E} {c k s hf}
           → NatAlg ds alg c k s hf → (e : MV (μt NAT ⊗t E)) (n : ℕ) → LOOut ds at p alg (g-lit k) s hf c {int} (nels k (natL e)) e n
lentNatRun {at = a₀} {p = p} na (mpair v e) n = lentNatCounterRun {at = a₀} {p = p} na v e n

------------------------------------------------------------------------
-- ★ THE IMAGE'S PATH through the lent fold's call: from any context, the image of the fold steps to the
-- context's code with the fold's value pushed, showing the world nothing
------------------------------------------------------------------------

record LentOpPath {Γ} (ds : Defs Γ) {F E} (at : SrcPath) (p : lentOn ≡ true) (alg : LAlg {Γ} F E) (g : Gen) (s : Sig) (hf : Bool) (c : ℤ)
                  {b} (xs : List ⟦ b ⟧b) (e : MV (μt F ⊗t E)) (n : ℕ) (κ : Ctx e (Bt int)) : Set where
  constructor lopath
  field
    lo   : LOOut ds at p alg g s hf c xs e n
    path : OutI (compᴵ ds (lcata F {at = at} (borrows p) alg) (Ctx.k κ)) (Ctx.ρ κ) (Ctx.es κ ∥ mone ∷ˢ Ctx.os κ) n (LOOut.t lo)
                (Ctx.k κ) (Ctx.ρ κ) (Ctx.es κ ∥ LOOut.w lo ∷ˢ Ctx.os κ) (LOOut.n′ lo) (rounds (LOOut.run lo))
    nio  : ios (OutI.mt path) ≡ []

-- any such run, from any context
lentPath : ∀ {Γ} {ds : Defs Γ} {F E} {at} {p} {alg : LAlg {Γ} F E} {g s hf c b} {xs : List ⟦ b ⟧b} {e : MV (μt F ⊗t E)} {n}
         → LOOut ds at p alg g s hf c xs e n → (κ : Ctx e (Bt int)) → LentOpPath ds at p alg g s hf c xs e n κ
lentPath lo κ =
  let q = simI (LOOut.run lo) (LOOut.pl lo) κ
  in lopath lo q (trans (ios-weave (OutI.woven q)) (trans (ios-erase (LOOut.t lo)) (LOOut.nio lo)))

lentOpPath : ∀ {Γ} {ds : Defs Γ} {b E} {at} {p} {alg : LAlgL {Γ} b E} {c g s hf}
           → MonoidAlg ds alg c g s hf → (e : MV (μt (LIST b) ⊗t E)) (n : ℕ) (κ : Ctx e (Bt int)) → LentOpPath ds at p alg g s hf c {b} (elems (lstL e)) e n κ
lentOpPath {at = a₀} {p = p} sa e n κ = lentPath (lentOpRun {at = a₀} {p = p} sa e n) κ

-- (D798) the counter's
lentNatPath : ∀ {Γ} {ds : Defs Γ} {E} {at} {p} {alg : LAlg {Γ} NAT E} {c k s hf}
            → NatAlg ds alg c k s hf → (e : MV (μt NAT ⊗t E)) (n : ℕ) (κ : Ctx e (Bt int)) → LentOpPath ds at p alg (g-lit k) s hf c {int} (nels k (natL e)) e n κ
lentNatPath {at = a₀} {p = p} na e n κ = lentPath (lentNatRun {at = a₀} {p = p} na e n) κ
