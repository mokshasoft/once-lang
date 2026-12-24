-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts — plan 0.159, the other tree walks, map B14d: ★ THE MAP'S RUN AT A
-- NODE, AS THE NODE BLOCK READS IT. The core's layer of a node's children's answers (`CoreRun.MapRun`'s `mapL`) has
-- the node's words (`same-y`, against the machine's layer `NodeVal.NVG.mapY`) and, child by child, the run's answer
-- at each child and the counter the machine's walk reaches it at (`kids-y`, `cntM` the run's own counter): what a
-- written node's child field and word fields stand for, as `MapMeaning` reads them.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _<ᵇ_; _+_; zero; suc)
open import Data.List using (List; []; _∷_; _++_; map; length)
import Data.List.Membership.Propositional.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Sum.Base using (inj₁; inj₂)
open import Once.LinCore.Core.FlatTypes using (⟦_⟧b)
import Data.List.Properties
import Data.List
import Data.Bool.Base
import Once.LinCore.VCode.Arm.Recursion.NodeVal
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.MapRunFacts (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; LF; LF∙; μt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-inl; sv-inr; envOf; normal)
open import Once.LinCore.Core.Values fmt bw using (MV; mpair; mbase)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (module MapRun)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns)
open import Once.LinCore.VCode.Arm.TreeWrite.MapFields fmt ans bw using (module MF)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ; nth-++⁻)

module MRF {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G))) (μt (Kone ⊕f G)))
           (nA : NotFn (μt (Kone ⊕f G))) (fG : Flat G) (kids : (1 <ᵇ Data.List.length (kidsOf G 0)) ≡ Data.Bool.Base.true) {z c : SV}
           (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
           (nodeT : normal ds alg (envOf E) (sv-inr (proj₁ (layIn G 0))) ≡ just c) (e : MV E) where
  open MapRun ds pa alg nA fG kids nilS nodeT e using (map-run; module I)
  open MF {G} using (SameB)

  T : LTy
  T = μt (Kone ⊕f G)

  -- the run's own counter: where it leaves a tree
  cntM : MV E → MV T → ℕ → ℕ
  cntM _ v n = RecOutW.n′ (map-run v n)

  open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG noAns cntM e using (mapY; mapN; kidsN)

  -- the core's layer of answers
  yOf : ∀ {H} (fH : Flat H) → MV (LF∙ H T) → ℕ → MV (LF∙ H T)
  yOf fH x n = I.MapOut.y (I.mapL fH x n)

  -- ★ its counters are the machine's
  n′-mapN : ∀ {H} (fH : Flat H) x n → I.MapOut.n′ (I.mapL fH x n) ≡ mapN fH x n
  n′-mapN f-id x n = refl
  n′-mapN f-one x n = refl
  n′-mapN f-b x n = refl
  n′-mapN (f-pair fa fb) (mpair x y) n =
    trans (cong (λ k → I.MapOut.n′ (I.mapL fb y k)) (n′-mapN fa x n)) (n′-mapN fb y (mapN fa x n))

  -- ★ its words are the node's
  same-y : ∀ {H} (fH : Flat H) x n n″ → SameB fH (yOf fH x n) (mapY fH x n″)
  same-y f-id x n n″ = tt
  same-y f-one x n n″ = tt
  same-y f-b (mbase h) n n″ = refl
  same-y (f-pair fa fb) (mpair x y) n n″ = same-y fa x n n″ , same-y fb y (I.MapOut.n′ (I.mapL fa x n)) (mapN fa x n″)

  -- ★ its children are the run's answers at the machine's children, each at the counter the walk reaches it at
  kids-y : ∀ {H} (fH : Flat H) x n n″ → map proj₁ (kidsN fH (yOf fH x n) n″) ≡ map (λ vn → RecOutW.w (map-run (proj₁ vn) (proj₂ vn))) (kidsN fH x n)
  kids-y f-id x n n″ = refl
  kids-y f-one x n n″ = refl
  kids-y f-b x n n″ = refl
  kids-y (f-pair fa fb) (mpair x y) n n″ =
    trans (Data.List.Properties.map-++ proj₁ (kidsN fa (yOf fa x n) n″) _)
      (trans (cong₂ _++_ (kids-y fa x n n″)
                (trans (kids-y fb y (I.MapOut.n′ (I.mapL fa x n)) (mapN fa (yOf fa x n) n″))
                       (cong (λ k → map (λ vn → RecOutW.w (map-run (proj₁ vn) (proj₂ vn))) (kidsN fb y k)) (n′-mapN fa x n))))
             (sym (Data.List.Properties.map-++ (λ vn → RecOutW.w (map-run (proj₁ vn) (proj₂ vn))) (kidsN fa x n) _)))

  open SlotsOf {G} using (sb; sk; slots)

  -- the core's layer: as many slots as the machine's
  len-y : ∀ {H} (fH : Flat H) x n → length (slots fH (yOf fH x n)) ≡ length (slots fH x)
  len-y f-id x n = refl
  len-y f-one x n = refl
  len-y f-b (mbase h) n = refl
  len-y (f-pair fa fb) (mpair x y) n =
    trans (Data.List.Properties.length-++ (slots fa (yOf fa x n)))
      (trans (cong₂ _+_ (len-y fa x n) (len-y fb y (I.MapOut.n′ (I.mapL fa x n)))) (sym (Data.List.Properties.length-++ (slots fa x))))

  -- ★ a word's slot: the same word in the core's layer
  word-y : ∀ {H} (fH : Flat H) x n {j b} {h : ⟦ b ⟧b} → nth (slots fH x) j ≡ just (sb {b} h) → nth (slots fH (yOf fH x n)) j ≡ just (sb {b} h)
  word-y f-id x n {zero} ()
  word-y f-id x n {suc j} ()
  word-y f-one x n ()
  word-y f-b (mbase h) n {zero} refl = refl
  word-y f-b (mbase h) n {suc j} ()
  word-y (f-pair fa fb) (mpair x y) n {j} q = by (nth-++⁻ (slots fa x) (slots fb y) j q)
    where
      by : _ → _
      by (inj₁ a) = nth-++ˡ (slots fa (yOf fa x n)) _ (word-y fa x n a)
      by (inj₂ (j′ , refl , b)) =
        trans (cong (λ l → nth (slots fa (yOf fa x n) ++ slots fb (yOf fb y (I.MapOut.n′ (I.mapL fa x n)))) (l + j′)) (sym (len-y fa x n)))
          (trans (nth-++ʳ (slots fa (yOf fa x n)) _ j′) (word-y fb y (I.MapOut.n′ (I.mapL fa x n)) b))

  -- ★ a child's slot: in the core's layer the run's answer at that child, a child the walk meets
  slot-y : ∀ {H} (fH : Flat H) x n {j v} → nth (slots fH x) j ≡ just (sk v)
         → Σ ℕ λ n′ → (nth (slots fH (yOf fH x n)) j ≡ just (sk (RecOutW.w (map-run v n′)))) × ((v , n′) ∈ kidsN fH x n)
  slot-y f-id x n {zero} refl = n , refl , here refl
  slot-y f-id x n {suc j} ()
  slot-y f-one x n ()
  slot-y f-b (mbase h) n {zero} ()
  slot-y f-b (mbase h) n {suc j} ()
  slot-y (f-pair fa fb) (mpair x y) n {j} q = by (nth-++⁻ (slots fa x) (slots fb y) j q)
    where
      by : _ → _
      by (inj₁ a) =
        let (n′ , e , m) = slot-y fa x n a
        in n′ , nth-++ˡ (slots fa (yOf fa x n)) _ e , Data.List.Membership.Propositional.Properties.∈-++⁺ˡ m
      by (inj₂ (j′ , refl , b)) =
        let (n′ , e , m) = slot-y fb y (I.MapOut.n′ (I.mapL fa x n)) b
        in n′
         , trans (cong (λ l → nth (slots fa (yOf fa x n) ++ slots fb (yOf fb y (I.MapOut.n′ (I.mapL fa x n)))) (l + j′)) (sym (len-y fa x n)))
             (trans (nth-++ʳ (slots fa (yOf fa x n)) _ j′) e)
         , Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (kidsN fa x n) (subst (λ k → (_ , n′) ∈ kidsN fb y k) (n′-mapN fa x n) m)
