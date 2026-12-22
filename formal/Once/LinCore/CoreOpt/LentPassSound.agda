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
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym)
open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Trace using (Interp; run)
open import Once.Denotation.Approx using (approx)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Meaning fmt ans
open Sem using (Lᶜ)
open import Once.LinCore.Events.Bisimilarity fmt ans using (_≈[_]_; ≈-sym; ≈R-≈)
open import Once.LinCore.Events.RunBisimilar fmt ans using (run-≈)
open import Once.LinCore.Bridge.IR.PassMeaning fmt ans using (V; VEnv; ε; _▸_)
open import Once.LinCore.CoreOpt.Rewrite fmt using (gd?; blk?; WalkV; wv-L; wv-N; wv-no; walkV)
open import Once.LinCore.CoreOpt.WalkLaws fmt ans using (blkNo)
open import Once.LinCore.CoreOpt.LentPass fmt using (LentV; lv-at; lv-other; lentV; lentComp; lentIt; lentTm; lentBody; lentDefs; accL)
open import Data.Maybe.Base using (Maybe)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Ev; lv-id)
open import Once.LinCore.CoreOpt.KnownClosureLaws fmt ans using (ev-sound; module Found)
open import Once.LinCore.CoreOpt.AccLoop fmt using (lentLeaf; accLentAt)
open import Once.LinCore.CoreOpt.AccLoopLaws fmt ans using (lentLeaf-s)
open import Once.LinCore.CoreOpt.LentArmLaws fmt ans using (lentAt-sound)
open import Once.LinCore.CoreOpt.Parametric fmt ans using (module RelAt)
import Once.LinCore.CoreOpt.Sound

module LentAt {Γ : Cx} {ρ ρ′ : Env Γ} (vρ : VEnv ρ ρ′) (ds : Defs Γ) where
  open RelAt vρ
  open Once.LinCore.CoreOpt.Sound.OptAt fmt ans vρ using (lamP-R; lamωP-R; lamωᶜP-R; iterP-R; keepL-R; keepN-R)

  -- (plan 0.159 arm 3, foldl) a lent list's fold applied at once, its call beside it: the call rule's law
  accL-R : ∀ {E A B C} {f₀ : Tm Γ E B C} {g₀ : Tm Γ E A B} (f : Tm Γ E B C) (g : Tm Γ E A B) (m : Maybe (Ev lv-id f g))
         → OkM (Found.EOk ρ′) m → Rel f₀ f → Rel g₀ g → Rel (f₀ ∘l g₀) (accL f g m)
  accL-R f g (just v) h rf rg = rel λ {e} {e′} {x} {x′} re rx → ≈R-≈ (Rel.app (comp-R rf rg) re rx) (ev-sound ρ′ v h e′ x′)
  accL-R f g nothing  h rf rg = comp-R rf rg

  -- ★ a composite at its view: the lent fold's, by its law at the rewritten side's labels
  comp-L : ∀ {E A B C} {f₀ : Tm Γ E B C} {g₀ : Tm Γ E A B} (f : Tm Γ E B C) (g : Tm Γ E A B) (v : LentV f g)
         → Rel f₀ f → Rel g₀ g → Rel (f₀ ∘l g₀) (lentComp ds f g v)
  comp-L _ _ (lv-at a p alg q) rf rg =
    rel λ {e} {e′} {x} {x′} re rx → ≈R-≈ (Rel.app (comp-R rf rg) re rx) (≈-sym (lentAt-sound ρ′ ds a p alg q e′ x′))
  comp-L f g lv-other rf rg = accL-R f g (accLentAt lv-id f g) (Found.evW-ok ρ′ lentLeaf (lentLeaf-s ρ′) lv-id f g) rf rg

  -- ★ every term is related to its rewritten form
  lent-ok : ∀ {E A B} (t : Tm Γ E A B) → Rel t (lentTm ds t)
  lentIt-ok : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (v : WalkV β) → walkV β ≡ v → Rel (liter f β) (lentIt ds f β v)
  lentIt-ok _ _ (wv-L {nc = nc} {st = st} βn βs) w = keepL-R βn βs (blk? (lentTm ds nc)) (blk? (lentTm ds st)) (lent-ok nc) (lent-ok st)
  lentIt-ok _ _ (wv-N {nc = nc} {st = st} βn βs) w = keepN-R βn βs (blk? (lentTm ds nc)) (blk? (lentTm ds st)) (lent-ok nc) (lent-ok st)
  lentIt-ok f β wv-no w                            = iterP-R f β (lentTm ds f) (blk? (lentTm ds f)) w (blkNo (lentTm ds f)) (lent-ok f)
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
  lent-ok (liter f β)     = lentIt-ok f β (walkV β) refl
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
