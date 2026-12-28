-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyRun — plan 0.159, the other tree walks, drop D2: ★ A TREE'S COPY AS A CORE
-- RUN (`CopyCore.MapCore`): the image's copy (`Core.Values.copy`: a node's children copied first, then its own cell,
-- post-order) is the run whose answer at a node is the layer of its children's copies under a fresh id, as the lent
-- map's core (`MapRunFactsB.MRFB.core`) at the identity fields: its counters the machine's (`n′-mapN`), its words the
-- node's (`same-y`, `word-y`), a child's slot its copy (`slot-y`), the node's form `sv-in (sv-inr y)` at the layer's
-- own fields (`node-mt`: the copy's id any id, `m-in`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; zero; suc)
open import Data.List using (List; []; _∷_; _++_; length)
import Data.List.Membership.Propositional.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Sum.Base using (inj₁; inj₂)
open import Once.LinCore.Core.FlatTypes using (⟦_⟧b)
import Data.List.Properties
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.CopyRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inr; sv-in)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-in; m-inr)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mone; mpair; mbase; mmu; minr; copy)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (module NVG)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ; nth-++⁻)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (σT; layInT; mt-layInT)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns)
open import Once.LinCore.VCode.Arm.TreeWrite.MapFields fmt ans bw using (module MF)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore)

module CPR {G : LF} (nA : NotFn (μt (Kone ⊕f G))) (fG : Flat G) where
  T = μt (Kone ⊕f G)
  open MF {G} using (SameB)
  open SlotsOf {G} using (sb; sk; slots)

  -- ★ the run at a tree: its copy
  run : MV T → ℕ → MV T
  run u n = proj₁ (copy u n)

  cntC : MV One → MV T → ℕ → ℕ
  cntC _ u n = proj₁ (proj₂ (copy u n))

  open NVG fG noAns cntC mone using (mapY; mapN; kidsN)

  -- the core's layer of answers: the layer's copy
  yOf : ∀ {H} (fH : Flat H) → MV (LF∙ H T) → ℕ → MV (LF∙ H T)
  yOf fH x n = proj₁ (copy x n)

  nOf : ∀ {H} (fH : Flat H) → MV (LF∙ H T) → ℕ → ℕ
  nOf fH x n = proj₁ (proj₂ (copy x n))

  -- ★ its counters are the machine's
  n′-mapN : ∀ {H} (fH : Flat H) x n → nOf fH x n ≡ mapN fH x n
  n′-mapN f-id x n = refl
  n′-mapN f-one mone n = refl
  n′-mapN f-b (mbase h) n = refl
  n′-mapN (f-pair fa fb) (mpair x y) n =
    trans (cong (λ k → nOf fb y k) (n′-mapN fa x n)) (n′-mapN fb y (mapN fa x n))

  -- ★ its words are the node's
  same-y : ∀ {H} (fH : Flat H) x n n″ → SameB fH (yOf fH x n) (mapY fH x n″)
  same-y f-id x n n″ = tt
  same-y f-one x n n″ = tt
  same-y f-b (mbase h) n n″ = refl
  same-y (f-pair fa fb) (mpair x y) n n″ = same-y fa x n n″ , same-y fb y (nOf fa x n) (mapN fa x n″)

  -- the core's layer: as many slots as the machine's
  len-y : ∀ {H} (fH : Flat H) x n → length (slots fH (yOf fH x n)) ≡ length (slots fH x)
  len-y f-id x n = refl
  len-y f-one mone n = refl
  len-y f-b (mbase h) n = refl
  len-y (f-pair fa fb) (mpair x y) n =
    trans (Data.List.Properties.length-++ (slots fa (yOf fa x n)))
      (trans (cong₂ _+_ (len-y fa x n) (len-y fb y (nOf fa x n))) (sym (Data.List.Properties.length-++ (slots fa x))))

  -- ★ a word's slot: the same word in the core's layer
  word-y : ∀ {H} (fH : Flat H) x n {j b} {h : ⟦ b ⟧b} → nth (slots fH x) j ≡ just (sb {b} h) → nth (slots fH (yOf fH x n)) j ≡ just (sb {b} h)
  word-y f-id x n {zero} ()
  word-y f-id x n {suc j} ()
  word-y f-one mone n ()
  word-y f-b (mbase h) n {zero} refl = refl
  word-y f-b (mbase h) n {suc j} ()
  word-y (f-pair fa fb) (mpair x y) n {j} q = by (nth-++⁻ (slots fa x) (slots fb y) j q)
    where
      by : _ → _
      by (inj₁ a) = nth-++ˡ (slots fa (yOf fa x n)) _ (word-y fa x n a)
      by (inj₂ (j′ , refl , b)) =
        trans (cong (λ l → nth (slots fa (yOf fa x n) ++ slots fb (yOf fb y (nOf fa x n))) (l + j′)) (sym (len-y fa x n)))
          (trans (nth-++ʳ (slots fa (yOf fa x n)) _ j′) (word-y fb y (nOf fa x n) b))

  -- ★ a child's slot: in the core's layer the child's copy, a child the walk meets
  slot-y : ∀ {H} (fH : Flat H) x n {j v} → nth (slots fH x) j ≡ just (sk v)
         → Σ ℕ λ n′ → (nth (slots fH (yOf fH x n)) j ≡ just (sk (run v n′))) × ((v , n′) ∈ kidsN fH x n)
  slot-y f-id x n {zero} refl = n , refl , here refl
  slot-y f-id x n {suc j} ()
  slot-y f-one mone n ()
  slot-y f-b (mbase h) n {zero} ()
  slot-y f-b (mbase h) n {suc j} ()
  slot-y (f-pair fa fb) (mpair x y) n {j} q = by (nth-++⁻ (slots fa x) (slots fb y) j q)
    where
      by : _ → _
      by (inj₁ a) =
        let (n′ , e′ , m) = slot-y fa x n a
        in n′ , nth-++ˡ (slots fa (yOf fa x n)) _ e′ , Data.List.Membership.Propositional.Properties.∈-++⁺ˡ m
      by (inj₂ (j′ , refl , b)) =
        let (n′ , e′ , m) = slot-y fb y (nOf fa x n) b
        in n′
         , trans (cong (λ l → nth (slots fa (yOf fa x n) ++ slots fb (yOf fb y (nOf fa x n))) (l + j′)) (sym (len-y fa x n)))
             (trans (nth-++ʳ (slots fa (yOf fa x n)) _ j′) e′)
         , Data.List.Membership.Propositional.Properties.∈-++⁺ʳ (kidsN fa x n) (subst (λ k → (_ , n′) ∈ kidsN fb y k) (n′-mapN fa x n) m)

  -- ★ a node's form, the layer's own fields under a node, stands for its copy
  node-mt : ∀ (i : Id) pv nv → Mt (σT (layInT fG 0 (yOf fG pv nv))) (sv-in (sv-inr (proj₁ (layIn G 0)))) T (run (mmu i (minr pv)) nv)
  node-mt i pv nv = m-in (m-inr (mt-layInT nA fG 0 (yOf fG pv nv) (layInT fG 0 (yOf fG pv nv)) (λ m → m)))

  -- ★★ the copy as a core run, at a node
  core : MapCore fG mone (sv-in (sv-inr (proj₁ (layIn G 0))))
  core = record
    { run = run ; cnt = cntC ; yOf = yOf fG
    ; same-y = λ pv nv n″ → same-y fG pv nv n″
    ; word-y = λ pv nv → word-y fG pv nv
    ; slot-y = λ pv nv → slot-y fG pv nv
    ; node-mt = node-mt }
