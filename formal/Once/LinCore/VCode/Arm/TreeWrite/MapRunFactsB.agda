-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.MapRunFactsB — plan 0.159, the other tree walks, map B44: ★ THE LENT MAP'S CORE
-- RUN, AT A NODE (`CopyCore.MapCore`), as `MapRunFacts.MRF` for the owned map's. The run is `CoreRunB.map-runB` at the
-- tree renamed by ρ (`RenTree.RN.ren`: the lent copy walks the view at its answer's names, the core runs the view
-- itself); the layer of answers the lent fold's (`InductionBA.mapLB`) at the layer's own shape (`unshape`: `shapeF` of a
-- flat layer is the layer); its counters the machine's (`n′-mapN`), its words the node's (`same-y`, `word-y`), each
-- child its answer at the counter the walk meets it at (`slot-y`), the node's normal form its answer (`node-mt`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; _+_; zero; suc)
open import Data.List using (List; []; _∷_; _++_; map; length)
import Data.List.Membership.Propositional.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here)
open import Data.Sum.Base using (inj₁; inj₂)
open import Once.LinCore.Core.FlatTypes using (⟦_⟧b)
import Data.List.Properties
import Data.Bool.Base
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong; cong₂; trans; sym; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Arm.TreeWrite.MapRunFactsB (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LTy; One; LF; LF∙; μt; Kone; _⊕f_; _⊗t_; shapeF; lentOn)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-inl; sv-inr; envOf; normal)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-inr; m-inl; m-unit; module Out; normal-sound)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mpair; mbase; mmu; minr; minl; mone)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; isNil)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (env-mt)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (module NVG)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOutW; module RecOutW)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (NotFn)
open import Once.LinCore.VCode.Arm.TreeWalk.Fields fmt ans bw using (nth-++ˡ; nth-++ʳ; nth-++⁻)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRun fmt ans bw using (TSyms; σT; noT; layInT)
open import Once.LinCore.VCode.Arm.TreeWrite.CoreRunB fmt ans bw using (layInTS; mt-layInTS; module MapRunB)
open import Once.LinCore.VCode.Arm.TreeWrite.MapSem fmt ans bw using (noAns)
open import Once.LinCore.VCode.Arm.TreeWrite.MapFields fmt ans bw using (module MF)
open import Once.LinCore.VCode.Arm.TreeWrite.RenTree fmt ans bw using (module RN)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyCore fmt ans bw using (MapCore)
open import Once.LinCore.VCode.Arm.TreeWrite.MapRen fmt ans bw using (mt-isnil)

-- ★ a flat layer at its own shape
unshape : ∀ {H A} → Flat H → MV (LF∙ (shapeF H) A) → MV (LF∙ H A)
unshape f-id y                     = y
unshape f-one y                    = y
unshape f-b y                      = y
unshape (f-pair fa fb) (mpair x y) = mpair (unshape fa x) (unshape fb y)

-- (the lent layer's typed symbols: the layer's own)
ls-eq : ∀ {H A} (fH : Flat H) i (y : MV (LF∙ (shapeF H) A)) → layInTS fH i y ≡ layInT fH i (unshape fH y)
ls-eq f-id i y = refl
ls-eq f-one i y = refl
ls-eq f-b i (mbase h) = refl
ls-eq {H} (f-pair {H₁} fa fb) i (mpair x y) = cong₂ _++_ (ls-eq fa i x) (ls-eq fb (proj₂ (layIn H₁ i)) y)

module MRFB {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) {p : lentOn ≡ Data.Bool.Base.true}
            (alg : Tm Γ (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E) (LF∙ (shapeF (Kone ⊕f G)) (μt (Kone ⊕f G))) (μt (Kone ⊕f G)))
            (nA : NotFn (μt (Kone ⊕f G))) (fG : Flat G) {z c : SV}
            (nilS : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inl sv-unit) ≡ just z)
            (nodeT : normal ds alg (envOf (LF∙ (Kone ⊕f G) (μt (Kone ⊕f G)) ⊗t E)) (sv-inr (proj₁ (layIn G 0))) ≡ just c)
            (e : MV E) (ρ : Id → Id) where
  open MapRunB ds pa {p} alg nA fG nilS nodeT e using (map-runB; module I)
  open RN fG using (T; ren; renL)
  open MF {G} using (SameB)
  open SlotsOf {G} using (sb; sk; slots)

  -- ★ the run at a subtree: the core's at the view's subtree
  run : MV T → ℕ → MV T
  run u n = RecOutW.w (map-runB (ren ρ u) n)

  cntB : MV E → MV T → ℕ → ℕ
  cntB _ u n = RecOutW.n′ (map-runB (ren ρ u) n)

  open NVG fG noAns cntB e using (mapY; mapN; kidsN)

  -- the core's layer of answers
  yOf : ∀ {H} (fH : Flat H) → MV (LF∙ H T) → ℕ → MV (LF∙ H T)
  yOf fH x n = unshape fH (I.MapOutB.y (I.mapLB fH (renL ρ fH x) n))

  nOf : ∀ {H} (fH : Flat H) → MV (LF∙ H T) → ℕ → ℕ
  nOf fH x n = I.MapOutB.n′ (I.mapLB fH (renL ρ fH x) n)

  -- ★ its counters are the machine's
  n′-mapN : ∀ {H} (fH : Flat H) x n → nOf fH x n ≡ mapN fH x n
  n′-mapN f-id x n = refl
  n′-mapN f-one x n = refl
  n′-mapN f-b x n = refl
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
  len-y f-one x n = refl
  len-y f-b (mbase h) n = refl
  len-y (f-pair fa fb) (mpair x y) n =
    trans (Data.List.Properties.length-++ (slots fa (yOf fa x n)))
      (trans (cong₂ _+_ (len-y fa x n) (len-y fb y (nOf fa x n))) (sym (Data.List.Properties.length-++ (slots fa x))))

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
        trans (cong (λ l → nth (slots fa (yOf fa x n) ++ slots fb (yOf fb y (nOf fa x n))) (l + j′)) (sym (len-y fa x n)))
          (trans (nth-++ʳ (slots fa (yOf fa x n)) _ j′) (word-y fb y (nOf fa x n) b))

  -- ★ a child's slot: in the core's layer the run's answer at that child, a child the walk meets
  slot-y : ∀ {H} (fH : Flat H) x n {j v} → nth (slots fH x) j ≡ just (sk v)
         → Σ ℕ λ n′ → (nth (slots fH (yOf fH x n)) j ≡ just (sk (run v n′))) × ((v , n′) ∈ kidsN fH x n)
  slot-y f-id x n {zero} refl = n , refl , here refl
  slot-y f-id x n {suc j} ()
  slot-y f-one x n ()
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

  -- ★ a node's normal form stands for the run's answer at it, at the layer of its children's answers
  node-mt : ∀ (i : Id) pv nv → Mt (σT (layInT fG 0 (yOf fG pv nv))) c T (run (mmu i (minr pv)) nv)
  node-mt i pv nv =
    let mo = I.mapLB fG (renL ρ fG pv) nv
        y  = I.MapOutB.y mo
        ts = layInTS fG 0 y
    in subst (λ ts′ → Mt (σT ts′) c T (run (mmu i (minr pv)) nv)) (ls-eq fG 0 y)
         (Out.mt (normal-sound {σT ts} (noT ts) alg (I.MapOutB.n′ mo) nodeT (env-mt (mpair (minr (renL ρ fG pv)) e))
                    (m-inr (mt-layInTS nA fG 0 y ts (λ m → m)))))

  -- ★ a nil's answer: a nil
  run-nil : isNil z ≡ Data.Bool.Base.true → ∀ i n → Σ Id λ i′ → Σ (MV One) λ a → run (mmu i (minl mone)) n ≡ mmu i′ (minl a)
  run-nil nz i n = mt-isnil nz (Out.mt (normal-sound {σT []} (noT []) alg n nilS (env-mt (mpair (minl mone) e)) (m-inl m-unit)))

  -- ★★ the lent map's core run, at a node (read at any node form: a prune's kept one)
  coreAt : ∀ c′ → MapCore fG e c′
  coreAt c′ = record
    { run = run ; cnt = cntB ; yOf = yOf fG
    ; same-y = λ pv nv n″ → same-y fG pv nv n″
    ; word-y = λ pv nv → word-y fG pv nv
    ; slot-y = λ pv nv → slot-y fG pv nv }

  core : MapCore fG e c
  core = coreAt c
