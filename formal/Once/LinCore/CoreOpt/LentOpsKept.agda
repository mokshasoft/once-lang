-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.CoreOpt.LentOpsKept — plan 0.159 T3b S6b (D768): THE LENT PASS CALLS NO OP THE PROGRAM
-- DOES NOT. `CoreOpt.OpsKept`'s form over `CoreOpt.LentPass`: a candidate's algebra is the old one with
-- known closures' bodies substituted (`OpsKept.go-ok`), the bodies and the new producer coming from
-- the old producer (`OpsKept.known-ok`), whose ops the composite already counts; so every candidate,
-- the one the gate keeps included, calls only the composite's ops (`lentAt-ops`), and so does the
-- pass over a program (`ops-lent`, `lent-transfer`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.CoreOpt.LentOpsKept (fmt : TargetNum) (bw : Base → ℕ) where

open import Data.List.Base using (List; []; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
import Data.Bool
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.CoreOpt.Rewrite fmt using (gd?; blk?; KEnv; kid; k⊗; sub; WalkV; wv-L; wv-N; wv-no; walkV; reroundL; reroundN)
open import Once.LinCore.CoreOpt.Lifted fmt using (Known; known?; opt; optDefs; lamP; lamωP; lamωᶜP; iterP; body1P; bodyωP)
open import Once.LinCore.CoreOpt.MaybeLaws fmt using (OkM)
open import Once.LinCore.CoreOpt.OpsKept fmt bw using (P; ps-ds; KP; go-ok; KnownOps; known-ok; l⊆; r⊆; ⊆++; ⊆[]; ops-opt; ops-tab; walkL-nc; walkL-st; walkN-nc; walkN-st; evL-ok; evN-ok; keepL-ok; keepN-ok)
open import Once.LinCore.CoreOpt.Pipeline fmt using (coreDefs; coreTm)
open import Once.LinCore.CoreOpt.Recognise.Verdict fmt using (Verdict; forward-monoid; general; store-map)
open import Once.LinCore.CoreOpt.LentArm fmt
  using (LAlg; lentC; Cand; cand; stepS; stepK; step; steps; again; candC; pickL; candVerdict; lentAt)
open import Once.LinCore.CoreOpt.Normalise fmt using (cap)
open import Once.LinCore.CoreOpt.LentPass fmt using (LentV; lv-at; lv-other; lentV; lentComp; lentTm; lentIt; lentDefs; accL)
open import Once.LinCore.CoreOpt.OpsKept fmt bw using (KOk; ev-ok; lentLeaf-ok)
open import Once.LinCore.CoreOpt.KnownClosure fmt using (Ev; lv-id)
open import Once.LinCore.CoreOpt.AccLoop fmt using (lentLeaf; accLentAt)
import Once.LinCore.CoreOpt.LeafInvariant
open import Once.LinCore.Image.Universe fmt bw using (ps; defsGot; tabOps; univ⊆tab; module Program; module Univ)

module _ {Γ} (ds : Defs Γ) {Z : List Sig} where

  -- a candidate's algebra and producer call only ops in `Z`
  CandOk : ∀ {F S R} → Cand Γ F S R → Set
  CandOk (cand alg q) = (P ds alg ⊆ Z) × (P ds q ⊆ Z)

  stepS-ops : ∀ {F S X′ R} (p′ : Tm Γ One S X′) → P ds p′ ⊆ Z
            → (n : Maybe (LAlg Γ F X′ R)) → OkM (λ alg′ → P ds alg′ ⊆ Z) n → OkM CandOk (stepS p′ n)
  stepS-ops p′ hp (just alg′) ha = ha , hp
  stepS-ops p′ hp nothing     ha = tt

  stepK-ops : ∀ {F S X R} (alg : LAlg Γ F X R) (q : Tm Γ One S X) → P ds alg ⊆ Z → P ds q ⊆ Z
            → (m : Maybe (Known Γ One S X)) → KnownOps ds q m → OkM CandOk (stepK alg m)
  stepK-ops alg q ha hq (just (X′ , k , p′)) (hk , hp) =
    stepS-ops p′ (λ m → hq (hp m)) (sub (k⊗ kid k) alg) (go-ok ds alg (k⊗ kid k) ha (λ m → hq (hk m)))
  stepK-ops alg q ha hq nothing              _        = tt

  step-ops : ∀ {F S R} (c : Cand Γ F S R) → CandOk c → OkM CandOk (step c)
  step-ops (cand alg q) (ha , hq) = stepK-ops alg q ha hq (known? q) (known-ok ds q)

  mutual
    steps-ops : ∀ {F S R} (n : ℕ) (c : Cand Γ F S R) → CandOk c → CandOk (steps n c)
    steps-ops ℕ.zero    c h = h
    steps-ops (ℕ.suc n) c h = again-ops n c h (step c) (step-ops c h)

    again-ops : ∀ {F S R} (n : ℕ) (c : Cand Γ F S R) → CandOk c → (m : Maybe (Cand Γ F S R)) → OkM CandOk m
              → CandOk (again n c m)
    again-ops n c h (just c′) h′ = steps-ops n c′ h′
    again-ops n c h nothing   _  = h

  candC-ops : ∀ {F S R} (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (c : Cand Γ F S R) → CandOk c → P ds (candC a p c) ⊆ Z
  candC-ops a p (cand alg q) (ha , hq) = ⊆++ ha hq

  pickL-ops : ∀ {E A B} (v : Verdict) (old new : Tm Γ E A B) → P ds old ⊆ Z → P ds new ⊆ Z → P ds (pickL v old new) ⊆ Z
  pickL-ops (forward-monoid m) old new ho hn = hn
  pickL-ops (general r)        old new ho hn = hn
  pickL-ops (store-map m)      old new ho hn = hn

  -- ★ the rewrite at one composite calls only the composite's ops
  lentAt-ops : ∀ {F S X R} (D : Defs Γ) (a : SrcPath) (p : lentOn ≡ Data.Bool.true) (alg : LAlg Γ F X R) (q : Tm Γ One S X)
             → P ds (lentC a p alg q) ⊆ Z → P ds (lentAt D a p alg q) ⊆ Z
  lentAt-ops D a p alg q h =
    pickL-ops (candVerdict D p (steps cap (cand alg q))) (lentC a p alg q) (candC a p (steps cap (cand alg q))) h
              (candC-ops a p (steps cap (cand alg q)) (steps-ops cap (cand alg q) (l⊆ {xs = P ds alg} h , r⊆ {xs = P ds alg} h)))

  -- (plan 0.159 arm 3, foldl) a lent list's fold applied at once, its call beside it: the call rule keeps the ops
  module LK = Once.LinCore.CoreOpt.LeafInvariant.Leaves fmt {Γ} (KOk ds {Z}) (λ _ _ → tt) (λ _ _ → tt)

  accL-ops : ∀ {E A B C} (f : Tm Γ E B C) (g : Tm Γ E A B) (m : Maybe (Ev lv-id f g)) → OkM LK.EOk m
           → P ds f ⊆ Z → P ds g ⊆ Z → P ds (accL f g m) ⊆ Z
  accL-ops f g (just v) eo hf hg = ev-ok ds v eo hf hg
  accL-ops f g nothing  eo hf hg = ⊆++ hf hg

  lentComp-ops : ∀ {E A B C} (D : Defs Γ) (f : Tm Γ E B C) (g : Tm Γ E A B) (v : LentV f g)
               → P ds f ⊆ Z → P ds g ⊆ Z → P ds (lentComp D f g v) ⊆ Z
  lentComp-ops D _ _ (lv-at a p alg q) hf hg = lentAt-ops D a p alg q (⊆++ hf hg)
  lentComp-ops D f g lv-other          hf hg =
    accL-ops f g (accLentAt lv-id f g) (LK.evW-ok lentLeaf (lentLeaf-ok ds) lv-id f g) hf hg

module _ {Γ} (ds ds′ : Defs Γ) where
  private
    lamP-ok : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
            → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamP {E = E} b γ n m) ⊆ Z
    lamP-ok b γ n (just γ′) hb hn = hn
    lamP-ok b γ n nothing   hb hn = hb

    lamωP-ok : ∀ {E g X A B} (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m {Z}
             → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamωP {E = E} b γ n m) ⊆ Z
    lamωP-ok b γ n (just γ′) hb hn = ⊆++ hn ⊆[]
    lamωP-ok b γ n nothing   hb hn = ⊆++ hb ⊆[]

    lamωᶜP-ok : ∀ {E g X A B} (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
              → P ds′ b ⊆ Z → P ds′ n ⊆ Z → P ds′ (lamωᶜP {E = E} b γ n m) ⊆ Z
    lamωᶜP-ok b γ n (just γ′) hb hn = ⊆++ hn ⊆[]
    lamωᶜP-ok b γ n nothing   hb hn = ⊆++ hb ⊆[]

    iterP-ok : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (n : Tm Γ E A (B ⊕t A)) m {Z}
             → P ds′ f ⊆ Z → P ds′ n ⊆ Z → P ds′ (iterP f β n m) ⊆ Z
    iterP-ok f β n (just β′) hf hn = hn
    iterP-ok f β n nothing   hf hn = hf

  -- ★ the pass over a term calls only the term's ops
  lent-ops : ∀ {E A B} (t : Tm Γ E A B) {Z} → P ds t ⊆ Z → P ds′ (lentTm ds′ t) ⊆ Z
  lentIt-ops : ∀ {E A B} (f : Tm Γ E A (B ⊕t A)) (β : Blk f) (v : WalkV β) {Z} → P ds f ⊆ Z → P ds′ (lentIt ds′ f β v) ⊆ Z
  lent-ops (f ∘l g) h     = lentComp-ops ds′ ds′ (lentTm ds′ f) (lentTm ds′ g) (lentV (lentTm ds′ f) (lentTm ds′ g))
                              (lent-ops f (l⊆ h)) (lent-ops g (r⊆ h))
  lent-ops (f ⊗l g) h     = ⊆++ (lent-ops f (l⊆ h)) (lent-ops g (r⊆ h))
  lent-ops (lcase f g) h  = ⊆++ (lent-ops f (l⊆ h)) (lent-ops g (r⊆ h))
  lent-ops (bcaseE f g) h = ⊆++ (lent-ops f (l⊆ h)) (lent-ops g (r⊆ h))
  lent-ops (lcata F owns alg) h        = lent-ops alg h
  lent-ops (lcata F (borrows p) alg) h = lent-ops alg h
  lent-ops (lend b) h     = lent-ops b h
  lent-ops (blift f) h    = lent-ops f h
  lent-ops (bfst f) h     = lent-ops f h
  lent-ops (bsnd f) h     = lent-ops f h
  lent-ops (bout f) h     = lent-ops f h
  lent-ops {E = E} (llam {g = g} b γ) h = lamP-ok {E = E} b γ (lentTm ds′ b) (gd? g (lentTm ds′ b)) (ps-ds ds ds′ b h) (lent-ops b h)
  lent-ops {E = E} (llamω {g = g} b γ) h = lamωP-ok {E = E} b γ (lentTm ds′ b) (gd? g (lentTm ds′ b)) (ps-ds ds ds′ b (l⊆ h)) (lent-ops b (l⊆ h))
  lent-ops {E = E} (llamωᶜ {g = g} b γ) h = lamωᶜP-ok {E = E} b γ (lentTm ds′ b) (gd? g (lentTm ds′ b)) (ps-ds ds ds′ b (l⊆ h)) (lent-ops b (l⊆ h))
  lent-ops (liter f β) h  = lentIt-ops f β (walkV β) h
  lent-ops lid h          = h
  lent-ops ρl h           = h
  lent-ops ρl⁻ h          = h
  lent-ops lul h          = h
  lent-ops lul⁻ h         = h
  lent-ops lassoc h       = h
  lent-ops lassoc⁻ h      = h
  lent-ops lswap h        = h
  lent-ops dup h          = h
  lent-ops drop h         = h
  lent-ops linl h         = h
  lent-ops linr h         = h
  lent-ops lzero h        = h
  lent-ops ldist h        = h
  lent-ops lIn h          = h
  lent-ops lOutμ h        = h
  lent-ops (lclo F p) h   = h
  lent-ops (lapp p) h     = h
  lent-ops bcopy h        = h
  lent-ops (bapp p) h     = h
  lent-ops lev h          = h
  lent-ops bev h          = h
  lent-ops levω h         = h
  lent-ops lunf h         = h
  lent-ops lout h         = h
  lent-ops (lconst v) h   = h
  lent-ops (lop s) h      = h

  lentIt-ops _ _ (wv-L {nc = nc} {st = st} βn βs) h =
    keepL-ok ds′ βn βs (reroundL (lentTm ds′ nc) (lentTm ds′ st)) (ps-ds ds ds′ (liter _ (k-roundL βn βs)) h)
      (evL-ok ds′ (blk? (lentTm ds′ nc)) (blk? (lentTm ds′ st)) (lent-ops nc (walkL-nc ds βn βs h)) (lent-ops st (walkL-st ds βn βs h)))
  lentIt-ops _ _ (wv-N {nc = nc} {st = st} βn βs) h =
    keepN-ok ds′ βn βs (reroundN (lentTm ds′ nc) (lentTm ds′ st)) (ps-ds ds ds′ (liter _ (k-roundN βn βs)) h)
      (evN-ok ds′ (blk? (lentTm ds′ nc)) (blk? (lentTm ds′ st)) (lent-ops nc (walkN-nc ds βn βs h)) (lent-ops st (walkN-st ds βn βs h)))
  lentIt-ops f β wv-no h = iterP-ok f β (lentTm ds′ f) (blk? (lentTm ds′ f)) (ps-ds ds ds′ f h) (lent-ops f h)

------------------------------------------------------------------------
-- The table and the program
------------------------------------------------------------------------

private
  body1P-ok : ∀ {Γ g X A B} (D : Defs Γ) (b : LTm Γ (X ⊗t A) B) (γ : Gd g b) (n : LTm Γ (X ⊗t A) B) m {Z}
            → ps (defsGot D) ⊆ Z → P D b ⊆ Z → P D n ⊆ Z → ps (defsGot (D ▸ body1P b γ n m)) ⊆ Z
  body1P-ok D b γ n (just γ′) hD hb hn = ⊆++ hD hn
  body1P-ok D b γ n nothing   hD hb hn = ⊆++ hD hb

  bodyωP-ok : ∀ {Γ g X A B} (D : Defs Γ) (b : Tm Γ X A B) (γ : Gd g b) (n : Tm Γ X A B) m {Z}
            → ps (defsGot D) ⊆ Z → P D b ⊆ Z → P D n ⊆ Z → ps (defsGot (D ▸ bodyωP b γ n m)) ⊆ Z
  bodyωP-ok D b γ n (just γ′) hD hb hn = ⊆++ hD hn
  bodyωP-ok D b γ n nothing   hD hb hn = ⊆++ hD hb

defs-lent : ∀ {Γ} (ds : Defs Γ) {Z} → ps (defsGot ds) ⊆ Z → ps (defsGot (lentDefs ds)) ⊆ Z
defs-lent ε h = h
defs-lent (ds ▸ b1 {g = g} b γ) h =
  body1P-ok (lentDefs ds) b γ (lentTm (lentDefs ds) b) (gd? g (lentTm (lentDefs ds) b)) (defs-lent ds (l⊆ h))
            (ps-ds ds (lentDefs ds) b (r⊆ {xs = ps (defsGot ds)} h)) (lent-ops ds (lentDefs ds) b (r⊆ {xs = ps (defsGot ds)} h))
defs-lent (ds ▸ bω {g = g} b γ) h =
  bodyωP-ok (lentDefs ds) b γ (lentTm (lentDefs ds) b) (gd? g (lentTm (lentDefs ds) b)) (defs-lent ds (l⊆ h))
            (ps-ds ds (lentDefs ds) b (r⊆ {xs = ps (defsGot ds)} h)) (lent-ops ds (lentDefs ds) b (r⊆ {xs = ps (defsGot ds)} h))

-- ★ the rewritten program's table's ops are among the original's (D809: of the tables, `OpsKept.ops-tab`)
ops-lent : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One) → tabOps (lentDefs ds) (lentTm (lentDefs ds) f) ⊆ tabOps ds f
ops-lent ds f = ⊆++ (defs-lent ds (l⊆ (λ m → m))) (lent-ops ds (lentDefs ds) f (r⊆ {xs = ps (defsGot ds)} (λ m → m)))

-- ★ so whatever holds of every op of the original's table holds of every op of the rewritten program
lent-transfer : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One) {D : Sig → Set}
              → (∀ {s} → s ∈ tabOps ds f → D s)
              → ∀ {s} → s ∈ Univ.ops (Program.U (lentDefs ds) (lentTm (lentDefs ds) f)) → D s
lent-transfer ds f d m = d (ops-lent ds f (univ⊆tab (lentDefs ds) (lentTm (lentDefs ds) f) m))

opaque
  unfolding coreDefs coreTm

  -- ★ both core passes (`CoreOpt.Pipeline`): the program's ops after them are among the original's table's
  ops-core : ∀ {Γ} (ds : Defs Γ) (f : LTm Γ One One)
           → Univ.ops (Program.U (coreDefs ds) (coreTm ds f)) ⊆ tabOps ds f
  ops-core ds f m = ops-tab ds f (ops-lent (optDefs ds) (opt f) (univ⊆tab (lentDefs (optDefs ds)) (lentTm (lentDefs (optDefs ds)) (opt f)) m))
