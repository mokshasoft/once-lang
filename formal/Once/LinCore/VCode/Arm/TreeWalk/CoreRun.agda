-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWalk.CoreRun — plan 0.159, the other tree walks W6: ★ A TREE WALK'S FOLD RUNS IN THE
-- CORE, at the walk reader's own normal form. `CoreOpt.Recognise.Tree.treeFold?` reads the algebra at the layer of
-- symbols `layIn G 0`, a field's symbol its number, a recursive field's standing for the child's answer; the
-- recursion's run (`Arm.Recursion.CoreRun.Induction`) numbers the answers apart (`nodeIn`). Both are
-- `CoreRun.InductionG`'s: here at `layIn`, its symbols `layInSyms` (`mt-layIn`), so the walk's value is read off the
-- very normal form whose terms the walk's code computes (no renaming of the two forms).
------------------------------------------------------------------------

open import Data.Nat.Base using (ℕ; _<ᵇ_)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.List.Base using ([]; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Maybe.Base using (just)
open import Data.Bool.Base using (true)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; int)

module Once.LinCore.VCode.Arm.TreeWalk.CoreRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF∙; μt; Bt; Kone; _⊕f_; _⊗t_; shapeF; lentOn; borrows)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-inl; sv-inr; envOf; normal)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-unit; m-pair; m-var; m-inr; Out; module Out; normal-sound)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; mbase; mmu; minr)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut; RecOutW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; Syms; σS; noS; module InductionG; module InductionBG)

-- ★ the layer's symbols at the walk reader's numbering: field `i` on, each a word or a child's answer
layInSyms : ∀ {G} → Flat G → ℕ → MV (LF∙ G (Bt int)) → Syms
layInSyms f-id i (mbase h) = (i , (int , h)) ∷ []
layInSyms f-one i y = []
layInSyms (f-b {b}) i (mbase h) = (i , (b , h)) ∷ []
layInSyms (f-pair {G} fg fh) i (mpair x y) = layInSyms fg i x ++ layInSyms fh (proj₂ (layIn G i)) y

-- ★ …they stand for the layer's words and its children's answers
mt-layIn : ∀ {G} (fG : Flat G) i (y : MV (LF∙ G (Bt int))) (ss : Syms) → (∀ {e} → e ∈ layInSyms fG i y → e ∈ ss)
         → Mt (σS ss) (proj₁ (layIn G i)) (LF∙ G (Bt int)) y
mt-layIn f-id i (mbase h) ss s = m-var (0 , (int , h) , s (here refl) , refl)
mt-layIn f-one i mone ss s = m-unit
mt-layIn (f-b {b}) i (mbase h) ss s = m-var (0 , (b , h) , s (here refl) , refl)
mt-layIn (f-pair {G} fg fh) i (mpair x y) ss s =
  m-pair (mt-layIn fg i x ss (λ m → s (∈-++⁺ˡ m))) (mt-layIn fh (proj₂ (layIn G i)) y ss (λ m → s (∈-++⁺ʳ (layInSyms fg i x) m)))

-- (a lent layer's, its shape the layer's own)
layInSymsS : ∀ {G} → Flat G → ℕ → MV (LF∙ (shapeF G) (Bt int)) → Syms
layInSymsS f-id i (mbase h) = (i , (int , h)) ∷ []
layInSymsS f-one i y = []
layInSymsS (f-b {b}) i (mbase h) = (i , (b , h)) ∷ []
layInSymsS (f-pair {G} fg fh) i (mpair x y) = layInSymsS fg i x ++ layInSymsS fh (proj₂ (layIn G i)) y

mt-layInS : ∀ {G} (fG : Flat G) i (y : MV (LF∙ (shapeF G) (Bt int))) (ss : Syms) → (∀ {e} → e ∈ layInSymsS fG i y → e ∈ ss)
          → Mt (σS ss) (proj₁ (layIn G i)) (LF∙ (shapeF G) (Bt int)) y
mt-layInS f-id i (mbase h) ss s = m-var (0 , (int , h) , s (here refl) , refl)
mt-layInS f-one i mone ss s = m-unit
mt-layInS (f-b {b}) i (mbase h) ss s = m-var (0 , (b , h) , s (here refl) , refl)
mt-layInS (f-pair {G} fg fh) i (mpair x y) ss s =
  m-pair (mt-layInS fg i x ss (λ m → s (∈-++⁺ˡ m))) (mt-layInS fh (proj₂ (layIn G i)) y ss (λ m → s (∈-++⁺ʳ (layInSymsS fg i x) m)))

-- ★★ the walk's run in the core, on any tree: `InductionG` at the walk reader's node form `c`
walk-run : ∀ {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
             (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
         → normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z
         → normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c
         → ∀ e v n → RecOut ds pa alg e v n
walk-run ds {G = G} pa alg fG kids nilS nodeT e =
  InductionG.fold ds pa alg fG kids nilS (proj₁ (layIn G 0)) (layInSyms fG 0) (λ y → mt-layIn fG 0 y (layInSyms fG 0 y) (λ m → m)) nodeT e

-- ★★ …and the lent walk's (`InductionBG`)
walk-runB : ∀ {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) {p : lentOn ≡ true}
              (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (Bt int)) (Bt int))
              (fG : Flat G) {z c : SV}
          → normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z
          → normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))) ≡ just c
          → ∀ e v n → RecOutW ds pa (borrows p) alg (mpair v e) mone n
walk-runB ds {G = G} pa {p} alg fG nilS nodeT e =
  InductionBG.foldB ds pa {p} alg fG nilS (proj₁ (layIn G 0)) (layInSymsS fG 0) (λ y → mt-layInS fG 0 y (layInSymsS fG 0 y) (λ m → m)) nodeT e

-- ★ a node's normal form (the walk reader's) stands for the walk's run's value at it, at the layer's symbols
walk-node-mt : ∀ {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
                 (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
                 (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
                 (nodeT : normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
             → ∀ e i p n → let mo = InductionG.mapL ds pa alg fG kids nilS (proj₁ (layIn G 0)) (layInSyms fG 0) (λ y → mt-layIn fG 0 y (layInSyms fG 0 y) (λ m → m)) nodeT e fG p n
                           in Mt (σS (layInSyms fG 0 (InductionG.MapOut.y mo))) c (Bt int) (RecOut.w (walk-run ds pa alg fG kids nilS nodeT e (mmu i (minr p)) n))
walk-node-mt ds {G = G} pa alg fG kids nilS nodeT e i p n =
  let mo = InductionG.mapL ds pa alg fG kids nilS (proj₁ (layIn G 0)) (layInSyms fG 0) (λ y → mt-layIn fG 0 y (layInSyms fG 0 y) (λ m → m)) nodeT e fG p n
      ss = layInSyms fG 0 (InductionG.MapOut.y mo)
  in Out.mt (normal-sound {σS ss} (noS ss) alg (InductionG.MapOut.n′ mo) nodeT (env-mt e) (m-inr (mt-layIn fG 0 (InductionG.MapOut.y mo) ss (λ m → m))))
