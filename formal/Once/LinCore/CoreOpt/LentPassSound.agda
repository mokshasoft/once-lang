-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.LentPassSound — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §3.3): ★ THE LENT
-- PASS MEANS WHAT THE PROGRAM MEANS. `CoreOpt.Sound`'s shape over `CoreOpt.LentPass`: every term is
-- related to its rewritten form (`lent-ok`), every label's body to its rewritten body
-- (`defs-LV`), so the rewritten program's computation is bisimilar to the original's
-- (`lent-sound`) and runs the same against any interpretation, at every budget, from every
-- history (`lent-run`). The one step that is not a congruence is the composite of a lent fold
-- (`comp-L`), by `LentArmLaws.lentAt-sound` at the rewritten side's labels.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.CoreOpt.LentPassSound (fmt : TargetNum) (ans : FFIAnswers) where

open import Data.Maybe.Base using (just; nothing)
open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (Interp; run)
open import Once.Denotation.Approx using (approx)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈[_]_; ≈-sym; ≈R-≈)
open import Once.LinCore.Events.RunBisimilar fmt ans using (run-≈)
open import Once.LinCore.Bridge.IR.PassMeaning fmt ans using (V; VEnv; ε; _▸_)
open import Once.LinCore.CoreOpt.Rewrite fmt using (gd?; blk?)
open import Once.LinCore.CoreOpt.Lifted fmt using (lamP; lamωP; lamωᶜP; iterP)
open import Once.LinCore.CoreOpt.LentPass fmt using (LentV; lv-at; lv-other; lentV; lentComp; lentTm; lentBody; lentDefs)
open import Once.LinCore.CoreOpt.LentArmLaws fmt ans using (lentAt-sound)
open import Once.LinCore.CoreOpt.Parametric fmt ans using (module RelAt)
import Once.LinCore.CoreOpt.Sound

module LentAt {Γ : Cx} {ρ ρ′ : Env Γ} (vρ : VEnv ρ ρ′) (ds : Defs Γ) where
  open RelAt vρ

  -- ★ a composite at its view: the lent fold's, by its law at the rewritten side's labels
  comp-L : ∀ {E A B C} {f₀ : Tm Γ E B C} {g₀ : Tm Γ E A B} (f : Tm Γ E B C) (g : Tm Γ E A B) (v : LentV f g)
         → Rel f₀ f → Rel g₀ g → Rel (f₀ ∘l g₀) (lentComp ds f g v)
  comp-L _ _ (lv-at a p alg q) rf rg =
    rel λ {e} {e′} {x} {x′} re rx → ≈R-≈ (Rel.app (comp-R rf rg) re rx) (≈-sym (lentAt-sound ρ′ ds a p alg q e′ x′))
  comp-L f g lv-other rf rg = comp-R rf rg

  private
    lamP-R : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m
           → Rel b n → Rel (llam {E = E} b γ) (lamP b γ n m)
    lamP-R b γ n (just γ′) rn = lam-R b γ n γ′ rn
    lamP-R b γ n nothing   rn = lam-R b γ b γ (fund b)

    lamωP-R : ∀ {E g X A B} (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m
            → Rel b n → Rel (llamω {E = E} b γ) (lamωP b γ n m)
    lamωP-R b γ n (just γ′) rn = lamω-R b γ n γ′ rn
    lamωP-R b γ n nothing   rn = lamω-R b γ b γ (fund b)

    lamωᶜP-R : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m
             → Rel b n → Rel (llamωᶜ {E = E} b γ) (lamωᶜP b γ n m)
    lamωᶜP-R b γ n (just γ′) rn = lamωᶜ-R b γ n γ′ rn
    lamωᶜP-R b γ n nothing   rn = lamωᶜ-R b γ b γ (fund b)

    iterP-R : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (n : Tm Γ E A (B ⊕t A)) m
            → Rel f n → Rel (liter f β) (iterP f β n m)
    iterP-R f β n (just β′) rn = iter-R β β′ rn
    iterP-R f β n nothing   rn = iter-R β β (fund f)

  -- ★ every term is related to its rewritten form
  lent-ok : ∀ {E A B} (t : Tm Γ E A B) → Rel t (lentTm ds t)
  lent-ok (f ∘l g)        = comp-L (lentTm ds f) (lentTm ds g) (lentV (lentTm ds f) (lentTm ds g)) (lent-ok f) (lent-ok g)
  lent-ok (f ⊗l g)        = tens-R (lent-ok f) (lent-ok g)
  lent-ok (lcase f g)     = case-R (lent-ok f) (lent-ok g)
  lent-ok (lcata F owns alg)        = cataO-R (lent-ok alg)
  lent-ok (lcata F (borrows p) alg) = cataB-R (lent-ok alg)
  lent-ok (lend b)        = lend-R (lent-ok b)
  lent-ok (blift f)       = blift-R (lent-ok f)
  lent-ok (bfst f)        = bfst-R (lent-ok f)
  lent-ok (bsnd f)        = bsnd-R (lent-ok f)
  lent-ok (bcaseE f g)    = bcaseE-R (lent-ok f) (lent-ok g)
  lent-ok (bout f)        = bout-R (lent-ok f)
  lent-ok (llam {g = g} b γ)    = lamP-R b γ (lentTm ds b) (gd? g (lentTm ds b)) (lent-ok b)
  lent-ok (llamω {g = g} b γ)   = lamωP-R b γ (lentTm ds b) (gd? g (lentTm ds b)) (lent-ok b)
  lent-ok (llamωᶜ {g = g} b γ)  = lamωᶜP-R b γ (lentTm ds b) (gd? g (lentTm ds b)) (lent-ok b)
  lent-ok (liter f β)     = iterP-R f β (lentTm ds f) (blk? (lentTm ds f)) (lent-ok f)
  lent-ok lid             = fund lid
  lent-ok ρl              = fund ρl
  lent-ok ρl⁻             = fund ρl⁻
  lent-ok lul             = fund lul
  lent-ok lul⁻            = fund lul⁻
  lent-ok lassoc          = fund lassoc
  lent-ok lassoc⁻         = fund lassoc⁻
  lent-ok lswap           = fund lswap
  lent-ok dup             = fund dup
  lent-ok drop            = fund drop
  lent-ok linl            = fund linl
  lent-ok linr            = fund linr
  lent-ok lzero           = fund lzero
  lent-ok ldist           = fund ldist
  lent-ok lIn             = fund lIn
  lent-ok lOutμ           = fund lOutμ
  lent-ok (lclo F p)      = fund (lclo F p)
  lent-ok (lapp p)        = fund (lapp p)
  lent-ok bcopy           = fund bcopy
  lent-ok (bapp p)        = fund (bapp p)
  lent-ok lev             = fund lev
  lent-ok bev             = fund bev
  lent-ok levω            = fund levω
  lent-ok lunf            = fund lunf
  lent-ok lout            = fund lout
  lent-ok (lconst v)      = fund (lconst v)
  lent-ok (lop s)         = fund (lop s)

------------------------------------------------------------------------
-- ★ THE PROGRAM
------------------------------------------------------------------------

-- each label's rewritten body means what its body means, at the labels before it
defs-LV : ∀ {Γ} (ds : Defs Γ) → VEnv ⟦ ds ⟧D ⟦ lentDefs ds ⟧D
defs-LV ε = ε
defs-LV (ds ▸ b1 {g = g} b γ) =
  defs-LV ds ▸ Once.LinCore.CoreOpt.Sound.OptAt.body1-V fmt ans (defs-LV ds) b γ (lentTm (lentDefs ds) b) (gd? g (lentTm (lentDefs ds) b))
                 (LentAt.lent-ok (defs-LV ds) (lentDefs ds) b)
defs-LV (ds ▸ bω {g = g} b γ) =
  defs-LV ds ▸ Once.LinCore.CoreOpt.Sound.OptAt.bodyω-V fmt ans (defs-LV ds) b γ (lentTm (lentDefs ds) b) (gd? g (lentTm (lentDefs ds) b))
                 (LentAt.lent-ok (defs-LV ds) (lentDefs ds) b)

-- ★ the rewritten program's computation is the original's, up to bisimilarity
lent-sound : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One)
           → Lᶜ ⟦ ds ⟧D f₀ tt tt ≈[ V One ] Lᶜ ⟦ lentDefs ds ⟧D (lentTm (lentDefs ds) f₀) tt tt
lent-sound ds f₀ = RelAt.Rel.app (LentAt.lent-ok (defs-LV ds) (lentDefs ds) f₀) tt tt

-- ★ so it runs the same: against any interpretation, at every budget, from every history
lent-run : ∀ {Γ} (ds : Defs Γ) (f₀ : LTm Γ One One) (ι : Interp) (k : ℕ) (h : List SigOpEvent)
         → run ι h (approx k (Lᶜ ⟦ lentDefs ds ⟧D (lentTm (lentDefs ds) f₀) tt tt)) ≡ run ι h (approx k (Lᶜ ⟦ ds ⟧D f₀ tt tt))
lent-run ds f₀ ι k h = sym (run-≈ ι k (lent-sound ds f₀) h)
