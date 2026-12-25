-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CoreRunB — plan 0.159, the other tree walks, map B22: ★★ A TREE WRITTEN NODE BY
-- NODE, LENT, RUNS IN THE CORE, on any tree. `Recursion.CoreRun.InductionBG` generic in the symbols' assignment (as
-- `InductionA` is `InductionG`'s): a lent written tree's children's answers are trees, so a layer's symbols are typed
-- values (`CoreRun.TSyms`) at the lent layer's shape (`layInTS`); the run `map-runB`, as `CoreRun.MapRun.map-run` for
-- the owned map and `TreeWalk.CoreRun.walk-runB` for the lent sum.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _+_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe.Base using (just)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.CoreRunB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; Bt; LF; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn; borrows)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-inl; sv-inr; envOf; normal)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Asg; NoFn; Mt; m-unit; m-pair; m-inl; m-inr; m-var;
  Out; module Out; normal-sound; nio-++)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; mbase; mmu; Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (er; ios; gives; go-on; fm-gives; RunMapB; r-bcata; b-id; b-one; b-b;
  b-inl; b-inr; b-pair)
open import Once.LinCore.Image.PlainRuns fmt ans bw using (PlainMB)
open import Once.LinCore.Events.Spends fmt ans bw using (roundsMB)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (rout; RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (TSyms; σT; noT)

-- ★ (`InductionBG`, its assignment `σ` at the layer's value)
module InductionBA {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) {p : lentOn ≡ true}
                   (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) A) A)
                   (fG : Flat G) {z c : SV}
                   (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
                   (nodeX : SV) (σ : MV (LF∙ (shapeF G) A) → Asg) (noσ : ∀ y → NoFn (σ y))
                   (mtX : ∀ y → Mt (σ y) nodeX (LF∙ (shapeF G) A) y)
                   (nodeS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr nodeX) ≡ just c)
                   (e : MV E) where
  F : LF
  F = Kone ⊕f G

  record MapOutB (H : LF) (x : MV (LF∙ H (μt F))) (n : ℕ) : Set where
    constructor moutB
    field
      {y}  : MV (LF∙ (shapeF H) A)
      {n′} : ℕ
      {t}  : Trace
      rm   : RunMapB ds F p alg e H x n (gives y n′) t
      nio  : ios t ≡ []
      pl   : PlainMB rm
      r0   : roundsMB rm ≡ 0

  mutual
    foldB : ∀ (v : MV (μt F)) n → RecOutW ds pa (borrows p) alg (mpair v e) mone n
    foldB (mmu i (minl mone)) n =
      let o = normal-sound {σT []} (noT []) alg n nilS (env-mt (mpair (minl mone) e)) (m-inl m-unit)
      in rout (r-bcata (b-inl (fm-gives b-one)) (go-on (Out.run o))) (Out.nio o) (tt , Out.pl o) (Out.r0 o)
    foldB (mmu i (minr x)) n =
      let mo = mapLB fG x n
          o  = normal-sound {σ (MapOutB.y mo)} (noσ (MapOutB.y mo)) alg (MapOutB.n′ mo) nodeS (env-mt (mpair (minr x) e)) (m-inr (mtX (MapOutB.y mo)))
      in rout (r-bcata (b-inr (fm-gives (MapOutB.rm mo))) (go-on (Out.run o)))
              (nio-++ (MapOutB.t mo) (Out.t o) (MapOutB.nio mo) (Out.nio o)) (MapOutB.pl mo , Out.pl o)
              (cong₂ _+_ (MapOutB.r0 mo) (Out.r0 o))

    mapLB : ∀ {H} → Flat H → (x : MV (LF∙ H (μt F))) (n : ℕ) → MapOutB H x n
    mapLB f-id x n = let r = foldB x n in moutB (b-id (RecOutW.run r)) (RecOutW.nio r) (RecOutW.pl r) (RecOutW.r0 r)
    mapLB f-one x n = moutB b-one refl tt refl
    mapLB f-b x n = moutB b-b refl tt refl
    mapLB (f-pair fg fh) (mpair x x′) n =
      let m₁ = mapLB fg x n
          m₂ = mapLB fh x′ (MapOutB.n′ m₁)
      in moutB (b-pair (MapOutB.rm m₁) (go-on (fm-gives (MapOutB.rm m₂))))
               (nio-++ (MapOutB.t m₁) (MapOutB.t m₂) (MapOutB.nio m₁) (MapOutB.nio m₂)) (MapOutB.pl m₁ , MapOutB.pl m₂)
               (cong₂ _+_ (MapOutB.r0 m₁) (MapOutB.r0 m₂))

-- ★ a lent layer's typed symbols, its shape the layer's own (`CoreRun.layInT` at `shapeF`)
layInTS : ∀ {A G} → Flat G → ℕ → MV (LF∙ (shapeF G) A) → TSyms
layInTS {A} f-id i y = (i , (A , er y)) ∷ []
layInTS f-one i y = []
layInTS (f-b {b}) i (mbase h) = (i , (Bt b , h)) ∷ []
layInTS {A} (f-pair {G} fg fh) i (mpair x y) = layInTS fg i x ++ layInTS fh (proj₂ (layIn G i)) y

mt-layInTS : ∀ {A G} → NotFn A → (fG : Flat G) (i : ℕ) (y : MV (LF∙ (shapeF G) A)) (ts : TSyms) → (∀ {e} → e ∈ layInTS fG i y → e ∈ ts)
           → Mt (σT ts) (proj₁ (layIn G i)) (LF∙ (shapeF G) A) y
mt-layInTS nA f-id i y ts s = m-var (nA , s (here refl))
mt-layInTS nA f-one i mone ts s = m-unit
mt-layInTS nA (f-b {b}) i (mbase h) ts s = m-var (tt , s (here refl))
mt-layInTS nA (f-pair {G} fg fh) i (mpair x y) ts s =
  m-pair (mt-layInTS nA fg i x ts (λ m → s (∈-++⁺ˡ m))) (mt-layInTS nA fh (proj₂ (layIn G i)) y ts (λ m → s (∈-++⁺ʳ (layInTS fg i x) m)))

-- ★★ the lent written tree's run, on any tree: `InductionBA` at the walk reader's node input
module MapRunB {Γ} (ds : Defs Γ) {E G A} (pa : SrcPath) {p : lentOn ≡ true}
               (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) A) A) (nA : NotFn A)
               (fG : Flat G) {z c : SV}
               (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
               (nodeT : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
               (e : MV E) where
  module I = InductionBA ds pa {p} alg fG nilS (proj₁ (layIn G 0)) (λ y → σT (layInTS fG 0 y)) (λ y → noT (layInTS fG 0 y))
                         (λ y → mt-layInTS nA fG 0 y (layInTS fG 0 y) (λ m → m)) nodeT e

  map-runB : ∀ v n → RecOutW ds pa (borrows p) alg (mpair v e) mone n
  map-runB = I.foldB
