-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.OpsKept — plan 0.159 (the narrowing of `Passes.Owed.ops-kept`): ★ WHERE NO PASS ACTS AND
-- EVERY ARM KEY IS A REC KEY, THE EMITTED PROGRAM'S OPS ARE THE UNIVERSE'S: it is the lowering's
-- (`Passes.Compiled.compiled-vp-eq`, `-main-eq`), whose ops are (`Image.ProgramOps.P.ops-at`); a rec key's functions
-- hold only the universe's ops (`Arm.Recursion.Ops.RO.Src.rec-arm`: tree-general's, plan 0.159 arm 2 B), and so do a
-- covered key's entries (`Arm.Walk.Ops.WO.acc-ops`: foldl's, plan 0.159 arm 3 B), and a covered map's function
-- (`Arm.ListMap.Ops.LO.map-arm`: list-map's, plan 0.159 arm 5 B; `MapArms`, every arm key a rec key or a covered map's),
-- and a covered tree sum's function, owned or lent (`Arm.TreeWalk.Ops.TO.walk-arm`, `walk-armB`: the other tree walks W7;
-- `MapArms`' third case), a covered tree prune's, owned or lent (`Arm.TreeWrite.OpsPrune.TWP.prune-arm`, `prune-armB`), and a
-- tree's free and copy (`Arm.TreeWalk.FreeOps.FO.free-arm`, `Arm.TreeWrite.OpsCopy.TWC.copy-arm`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Relation.Binary.PropositionalEquality.Core using (refl)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw; ldConst)

module Once.LinCore.VCode.Passes.OpsKept (FS : FrameSemantics) where

import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Image.Ops
import Once.LinCore.VCode.Image.EveryInstruction
import Once.LinCore.VCode.Image.ProgramOps
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Passes.SinkFn
import Once.LinCore.VCode.Shape.NoArm
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.Image.Machine
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Walk.Ops
import Once.LinCore.VCode.Arm.ListMap.Ops
import Once.LinCore.VCode.Arm.ListMap.Cover
import Once.LinCore.VCode.Arm.ListMap.CoverB
import Once.LinCore.VCode.Arm.TreeWalk.CoverSum
import Once.LinCore.VCode.Arm.TreeWalk.Ops
import Once.LinCore.VCode.Arm.Recursion.CoreRun
import Once.LinCore.CoreOpt.Recognise.Tree
import Once.LinCore.Core.Values
import Once.LinCore.Core.FlatTypes
import Data.Nat.Base
import Data.List.Base
import Once.LinCore.VCode.Sim.Base.WhichCall
import Once.LinCore.CoreOpt.Recognise.MonoidInversion
import Data.Bool.Properties
open import Relation.Nullary using (yes; no)
import Once.LinCore.VCode.Compile.Lower
import Data.Maybe.Base
import Once.LinCore.VCode.Arm.TreeWrite.Cover
import Once.LinCore.VCode.Arm.TreeWrite.Ops
import Once.LinCore.VCode.Arm.TreeWrite.OpsB
import Once.LinCore.VCode.Arm.TreeWrite.CoverB
import Once.LinCore.VCode.Arm.TreeWrite.CoverPrune
import Once.LinCore.VCode.Arm.TreeWrite.OpsPrune
import Once.LinCore.VCode.Arm.TreeWrite.OpsCopy
import Once.LinCore.VCode.Arm.TreeWalk.FreeOps
import Once.LinCore.VCode.Arm.TreeWrite.SameLayer
import Once.LinCore.VCode.Lowering.BlockChoice
import Data.Unit.Base
import Relation.Binary.PropositionalEquality.Core
open import Relation.Binary.PropositionalEquality.Core using (_≡_)
open import Data.Bool.Base using (false)
open import Data.Empty using (⊥-elim)
open import Data.List.Base using ([]; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (_,_; proj₂; _×_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

-- ★ an arm key of a universe whose arm keys are rec keys owes its ops to the tree recursion's proof (`Arm.Recursion.Ops`)
module _ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
         (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) where
  private
    V = Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f
    module W  = Once.LinCore.Image.Universe.ProgramW (fs-numerics FS) bw ds f V refl
    module PO = Once.LinCore.VCode.Image.ProgramOps.P (fs-numerics FS) (fs-ffi FS) bw {FS} ds f V refl using (AccOps; ArmOps; low-ops)
    module S  = Once.LinCore.VCode.Arm.Recursion.Ops.RO.Src (fs-numerics FS) bw {FS} V W.ncty W.blocks-in using (rec-arm)
    module I  = Once.LinCore.Image.Universe.In (fs-numerics FS) bw V
    module CSm = Once.LinCore.VCode.Arm.TreeWalk.CoverSum.CS (fs-numerics FS) (fs-ffi FS) bw V W.ncty using (CovT; covT?)
    module CNm = Once.LinCore.VCode.Arm.TreeWrite.Cover.CN (fs-numerics FS) (fs-ffi FS) bw V W.ncty using (CovN; covN?)
    module TOm = Once.LinCore.VCode.Arm.TreeWalk.Ops.TO (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty W.blocks-in ldConst using (walk-arm; walk-armB)
    module TWOm = Once.LinCore.VCode.Arm.TreeWrite.Ops.TWO (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty W.blocks-in using (map-arm)
    module TWOBm = Once.LinCore.VCode.Arm.TreeWrite.OpsB.TWOB (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty W.blocks-in using (map-armB)
    module CNBm = Once.LinCore.VCode.Arm.TreeWrite.CoverB.CNB (fs-numerics FS) (fs-ffi FS) bw V W.ncty using (CovNB; covNB?)
    module CPm = Once.LinCore.VCode.Arm.TreeWrite.CoverPrune.CP (fs-numerics FS) (fs-ffi FS) bw V W.ncty using (CovP; covP?)
    module TWPm = Once.LinCore.VCode.Arm.TreeWrite.OpsPrune.TWP (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty W.blocks-in using (prune-arm; prune-armB)
    module TWCm = Once.LinCore.VCode.Arm.TreeWrite.OpsCopy.TWC (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty W.blocks-in using (copy-arm)
    module FOm = Once.LinCore.VCode.Arm.TreeWalk.FreeOps.FO (fs-numerics FS) bw {FS} V W.ncty using (free-arm)

    one : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics FS) (fs-ffi FS) bw κ
        → I.BAIn (σ , κ) → PO.ArmOps (σ , κ)
    one κ (inj₁ na) ba a      = ⊥-elim (na a)
    one κ (inj₂ (inj₁ ro)) ba a j ev = S.rec-arm κ ro (proj₂ ba) (PO.low-ops κ) j ev
    -- (the drop of an owned list) a list's free: no op at all
    one _ (inj₂ (inj₂ (Once.LinCore.VCode.Sim.Base.WhichCall.lf {F} q r))) ba a j ev =
      Relation.Binary.PropositionalEquality.Core.subst (Once.LinCore.VCode.Image.EveryInstruction.AllF (fs-numerics FS) {FS} (Once.LinCore.VCode.Image.Ops.OpIn (fs-numerics FS) bw {FS} V))
        (Relation.Binary.PropositionalEquality.Core.sym (Once.LinCore.VCode.Lowering.BlockChoice.Choice.block-list (fs-numerics FS) (fs-ffi FS) bw V W.ncty j F ev q r))
        (Data.Unit.Base.tt , ((Data.Unit.Base.tt , Data.Unit.Base.tt , Data.Unit.Base.tt) ∷ (Data.Unit.Base.tt , Data.Unit.Base.tt) ∷ Data.Unit.Base.tt ∷ []))
      , []

    go : ∀ {xs} → All (λ x → Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics FS) (fs-ffi FS) bw (proj₂ x)) xs → All I.BAIn xs → All PO.ArmOps xs
    go {[]}            []       []       = []
    go {(σ , κ) ∷ xs} (r ∷ rs) (b ∷ bs) = one κ r b ∷ go rs bs

  -- ★ (plan 0.159 arm 5 B) a key the map's cover reads (`Arm.ListMap.Cover.CM.covM?`)
  data CovK : ∀ {σ} → Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ → Set where
    covk : ∀ {Γ′} {ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′} {E b₁ b₂} {pa}
             {alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′ E
                      (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₁) (Once.LinCore.Core.Syntax.μt (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₂)))
                      (Once.LinCore.Core.Syntax.μt (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₂))}
         → Once.LinCore.VCode.Arm.ListMap.Cover.CM.CovM (fs-numerics FS) bw V W.ncty ds′ alg
         → CovK (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₁) alg)
    -- (plan 0.159 arm 6) …and a key the lent map's cover reads (`Arm.ListMap.CoverB.CMB.covMB?`)
    covkB : ∀ {Γ′} {ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′} {E b₁ b₂} {pa} {p}
              {alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′
                       (Once.LinCore.Core.Syntax._⊗t_ (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₁) (Once.LinCore.Core.Syntax.μt (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₁))) E)
                       (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₁) (Once.LinCore.Core.Syntax.μt (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₂)))
                       (Once.LinCore.Core.Syntax.μt (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₂))}
          → Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.CovMB (fs-numerics FS) bw V W.ncty ds′ alg
          → CovK (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.CoreOpt.Recognise.MonoidInversion.LIST (fs-numerics FS) b₁) p alg)

  covK? : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → Data.Maybe.Base.Maybe (CovK κ)
  covK? (Once.LinCore.Image.Machine.kfold ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone (Once.LinCore.Core.Syntax._⊗f_ (Once.LinCore.Core.Syntax.Kb b₁) Once.LinCore.Core.Syntax.Idf))
                {A = Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone (Once.LinCore.Core.Syntax._⊗f_ (Once.LinCore.Core.Syntax.Kb b₂) Once.LinCore.Core.Syntax.Idf))} alg) =
    Data.Maybe.Base.map covk (Once.LinCore.VCode.Arm.ListMap.Cover.CM.covM? (fs-numerics FS) bw V W.ncty ds′ alg)
  covK? (Once.LinCore.Image.Machine.kbfold ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone (Once.LinCore.Core.Syntax._⊗f_ (Once.LinCore.Core.Syntax.Kb b₁) Once.LinCore.Core.Syntax.Idf))
                {A = Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone (Once.LinCore.Core.Syntax._⊗f_ (Once.LinCore.Core.Syntax.Kb b₂) Once.LinCore.Core.Syntax.Idf))} p alg) =
    Data.Maybe.Base.map covkB (Once.LinCore.VCode.Arm.ListMap.CoverB.CMB.covMB? (fs-numerics FS) bw V W.ncty ds′ alg)
  {-# CATCHALL #-}
  covK? κ = Data.Maybe.Base.nothing

  -- ★ (the other tree walks W7) a walk key the tree sum's cover reads (`Arm.TreeWalk.CoverSum.CS.covT?`), owned or lent,
  -- its walk on
  data CovW : ∀ {σ} → Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ → Set where
    covw : ∀ {Γ′} {ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′} {E G} {pa}
             {alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′ E
                      (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.Bt Once.LinCore.Core.FlatTypes.int))
                      (Once.LinCore.Core.Syntax.Bt Once.LinCore.Core.FlatTypes.int)}
         → Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg) ≡ Data.Bool.Base.true
         → CSm.CovT ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) Data.Bool.Base.true
         → CovW (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg)
    covwB : ∀ {Γ′} {ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′} {E G} {pa} {p}
              {alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′
                       (Once.LinCore.Core.Syntax._⊗t_ (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))) E)
                       (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax.shapeF (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)) (Once.LinCore.Core.Syntax.Bt Once.LinCore.Core.FlatTypes.int))
                       (Once.LinCore.Core.Syntax.Bt Once.LinCore.Core.FlatTypes.int)}
          → Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg) ≡ Data.Bool.Base.true
          → CSm.CovT ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) Data.Bool.Base.false
          → CovW (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg)
    -- (map B20) …and an owned walk key the tree map's cover reads (`Arm.TreeWrite.Cover.CN.covN?`)
    covwM : ∀ {Γ′} {ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′} {E G} {pa}
              {alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′ E
                       (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)))
                       (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))}
          → Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg) ≡ Data.Bool.Base.true
          → CNm.CovN ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E)
          → CovW (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg)
    -- (map B51) …and a lent walk key the lent tree map's cover reads (`Arm.TreeWrite.CoverB.CNB.covNB?`)
    covwMB : ∀ {Γ′} {ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′} {E G} {pa} {p}
               {alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′
                       (Once.LinCore.Core.Syntax._⊗t_ (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))) E)
                       (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax.shapeF (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)))
                       (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))}
           → Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg) ≡ Data.Bool.Base.true
           → CNBm.CovNB ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E)
           → CovW (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg)
    -- …and a walk key the tree prune's cover reads (`Arm.TreeWrite.CoverPrune.CP.covP?`), owned or lent
    covwP : ∀ {Γ′} {ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′} {E G} {pa}
              {alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′ E
                       (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)))
                       (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))}
          → Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg) ≡ Data.Bool.Base.true
          → CPm.CovP ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) Data.Bool.Base.true
          → CovW (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg)
    covwPB : ∀ {Γ′} {ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′} {E G} {pa} {p}
               {alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′
                       (Once.LinCore.Core.Syntax._⊗t_ (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))) E)
                       (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax.shapeF (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)))
                       (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))}
           → Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg) ≡ Data.Bool.Base.true
           → CPm.CovP ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) Data.Bool.Base.false
           → CovW (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg)
    -- …and a tree's free (`Lowering.treeFreeOr`)
    covwF : ∀ {F q} → Once.LinCore.VCode.Compile.Lower.treeOf (fs-numerics FS) bw F ≡ Data.Maybe.Base.just q
          → CovW (Once.LinCore.Image.Machine.kfree (Once.LinCore.Core.Syntax.μt F))
    -- …and a tree's copy (`Lowering.treeCopyOr`)
    covwC : ∀ {F q} → Once.LinCore.VCode.Compile.Lower.treeOf (fs-numerics FS) bw F ≡ Data.Maybe.Base.just q
          → CovW (Once.LinCore.Image.Machine.kcopy (Once.LinCore.Core.Syntax.μt F))

  private
    -- the cover at a layer flat with two or more children, decided
    covL? : ∀ {Γ′} (ds′ : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ′) {E X} (G : Once.LinCore.Core.Syntax.LF (fs-numerics FS))
              (alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) Γ′ E X (Once.LinCore.Core.Syntax.Bt Once.LinCore.Core.FlatTypes.int)) (x : ℕ) (own : Data.Bool.Base.Bool)
          → Data.Maybe.Base.Maybe (CSm.CovT ds′ G alg x own)
    covL? ds′ G alg x own =
      byF (Once.LinCore.CoreOpt.Recognise.Tree.flatL (fs-numerics FS) G Data.Bool.Properties.≟ Data.Bool.Base.true)
          ((1 Data.Nat.Base.<ᵇ Data.List.Base.length (Once.LinCore.CoreOpt.Recognise.Tree.kidsOf (fs-numerics FS) G 0)) Data.Bool.Properties.≟ Data.Bool.Base.true)
      where
        byF : Relation.Nullary.Dec (Once.LinCore.CoreOpt.Recognise.Tree.flatL (fs-numerics FS) G ≡ Data.Bool.Base.true)
            → Relation.Nullary.Dec ((1 Data.Nat.Base.<ᵇ Data.List.Base.length (Once.LinCore.CoreOpt.Recognise.Tree.kidsOf (fs-numerics FS) G 0)) ≡ Data.Bool.Base.true)
            → Data.Maybe.Base.Maybe (CSm.CovT ds′ G alg x own)
        byF (yes fq) (yes kq) = CSm.covT? ds′ G alg x own (Once.LinCore.VCode.Arm.Recursion.CoreRun.flat-of (fs-numerics FS) (fs-ffi FS) bw G fq) kq
        byF (yes _)  (no _)   = Data.Maybe.Base.nothing
        byF (no _)   _        = Data.Maybe.Base.nothing

  covW? : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → Data.Maybe.Base.Maybe (CovW κ)
  covW? (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) {E} {Once.LinCore.Core.Syntax.Bt Once.LinCore.Core.FlatTypes.int} alg) =
    byW (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg) Data.Bool.Properties.≟ Data.Bool.Base.true)
    where
      byW : Relation.Nullary.Dec (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg) ≡ Data.Bool.Base.true)
          → Data.Maybe.Base.Maybe (CovW (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg))
      byW (yes w) = Data.Maybe.Base.map (covw w) (covL? ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) Data.Bool.Base.true)
      byW (no _)  = Data.Maybe.Base.nothing
  covW? (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) {E} {Once.LinCore.Core.Syntax.Bt Once.LinCore.Core.FlatTypes.int} p alg) =
    byW (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg) Data.Bool.Properties.≟ Data.Bool.Base.true)
    where
      byW : Relation.Nullary.Dec (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg) ≡ Data.Bool.Base.true)
          → Data.Maybe.Base.Maybe (CovW (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg))
      byW (yes w) = Data.Maybe.Base.map (covwB w) (covL? ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) Data.Bool.Base.false)
      byW (no _)  = Data.Maybe.Base.nothing
  covW? (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) {E} {Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G′)} alg) =
    mapE (Once.LinCore.VCode.Arm.TreeWrite.SameLayer.eqF? (fs-numerics FS) G G′) alg
    where
      mapF : ∀ {E G} (alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) _ E (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)))
           → Relation.Nullary.Dec (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg) ≡ Data.Bool.Base.true)
           → Relation.Nullary.Dec (Once.LinCore.CoreOpt.Recognise.Tree.flatL (fs-numerics FS) G ≡ Data.Bool.Base.true)
           → Relation.Nullary.Dec ((1 Data.Nat.Base.<ᵇ Data.List.Base.length (Once.LinCore.CoreOpt.Recognise.Tree.kidsOf (fs-numerics FS) G 0)) ≡ Data.Bool.Base.true)
           → Data.Maybe.Base.Maybe (CovW (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg))
      mapF {E} {G} alg (yes w) (yes fq) (yes kq) =
        Data.Maybe.Base.map (covwM w) (CNm.covN? ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) (Once.LinCore.VCode.Arm.Recursion.CoreRun.flat-of (fs-numerics FS) (fs-ffi FS) bw G fq) kq)
        Data.Maybe.Base.<∣> Data.Maybe.Base.map (covwP w) (CPm.covP? ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) Data.Bool.Base.true (Once.LinCore.VCode.Arm.Recursion.CoreRun.flat-of (fs-numerics FS) (fs-ffi FS) bw G fq) kq)
      {-# CATCHALL #-}
      mapF alg _ _ _ = Data.Maybe.Base.nothing
      mapE : ∀ {G G′} → Data.Maybe.Base.Maybe (G ≡ G′)
           → (alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) _ E (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G′))) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G′)))
           → Data.Maybe.Base.Maybe (CovW (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg))
      mapE {G} (Data.Maybe.Base.just refl) alg =
        mapF alg (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) alg) Data.Bool.Properties.≟ Data.Bool.Base.true)
                 (Once.LinCore.CoreOpt.Recognise.Tree.flatL (fs-numerics FS) G Data.Bool.Properties.≟ Data.Bool.Base.true)
                 ((1 Data.Nat.Base.<ᵇ Data.List.Base.length (Once.LinCore.CoreOpt.Recognise.Tree.kidsOf (fs-numerics FS) G 0)) Data.Bool.Properties.≟ Data.Bool.Base.true)
      mapE Data.Maybe.Base.nothing alg = Data.Maybe.Base.nothing
  covW? (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) {E} {Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G′)} p alg) =
    mapEB (Once.LinCore.VCode.Arm.TreeWrite.SameLayer.eqF? (fs-numerics FS) G G′) alg
    where
      mapFB : ∀ {G} (alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) _
                       (Once.LinCore.Core.Syntax._⊗t_ (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))) E)
                       (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax.shapeF (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)))
                       (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)))
            → Relation.Nullary.Dec (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg) ≡ Data.Bool.Base.true)
            → Relation.Nullary.Dec (Once.LinCore.CoreOpt.Recognise.Tree.flatL (fs-numerics FS) G ≡ Data.Bool.Base.true)
            → Relation.Nullary.Dec ((1 Data.Nat.Base.<ᵇ Data.List.Base.length (Once.LinCore.CoreOpt.Recognise.Tree.kidsOf (fs-numerics FS) G 0)) ≡ Data.Bool.Base.true)
            → Data.Maybe.Base.Maybe (CovW (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg))
      mapFB {G} alg (yes w) (yes fq) (yes kq) =
        Data.Maybe.Base.map (covwMB w) (CNBm.covNB? ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) (Once.LinCore.VCode.Arm.Recursion.CoreRun.flat-of (fs-numerics FS) (fs-ffi FS) bw G fq) kq)
        Data.Maybe.Base.<∣> Data.Maybe.Base.map (covwPB w) (CPm.covP? ds′ G alg (Once.LinCore.Core.Values.wsz (fs-numerics FS) bw E) Data.Bool.Base.false (Once.LinCore.VCode.Arm.Recursion.CoreRun.flat-of (fs-numerics FS) (fs-ffi FS) bw G fq) kq)
      {-# CATCHALL #-}
      mapFB alg _ _ _ = Data.Maybe.Base.nothing
      mapEB : ∀ {G G′} → Data.Maybe.Base.Maybe (G ≡ G′)
            → (alg : Once.LinCore.Core.Syntax.Tm (fs-numerics FS) _ (Once.LinCore.Core.Syntax._⊗t_ (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G))) E) (Once.LinCore.Core.Syntax.LF∙ (fs-numerics FS) (Once.LinCore.Core.Syntax.shapeF (fs-numerics FS) (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G)) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G′))) (Once.LinCore.Core.Syntax.μt (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G′)))
            → Data.Maybe.Base.Maybe (CovW (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg))
      mapEB {G} (Data.Maybe.Base.just refl) alg =
        mapFB alg (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw (Once.LinCore.Image.Machine.kbfold {at = pa} ds′ (Once.LinCore.Core.Syntax._⊕f_ Once.LinCore.Core.Syntax.Kone G) p alg) Data.Bool.Properties.≟ Data.Bool.Base.true)
                  (Once.LinCore.CoreOpt.Recognise.Tree.flatL (fs-numerics FS) G Data.Bool.Properties.≟ Data.Bool.Base.true)
                  ((1 Data.Nat.Base.<ᵇ Data.List.Base.length (Once.LinCore.CoreOpt.Recognise.Tree.kidsOf (fs-numerics FS) G 0)) Data.Bool.Properties.≟ Data.Bool.Base.true)
      mapEB Data.Maybe.Base.nothing alg = Data.Maybe.Base.nothing
  covW? (Once.LinCore.Image.Machine.kfree (Once.LinCore.Core.Syntax.μt F)) = at (Once.LinCore.VCode.Compile.Lower.treeOf (fs-numerics FS) bw F) refl
    where
      at : ∀ m → Once.LinCore.VCode.Compile.Lower.treeOf (fs-numerics FS) bw F ≡ m → Data.Maybe.Base.Maybe (CovW (Once.LinCore.Image.Machine.kfree (Once.LinCore.Core.Syntax.μt F)))
      at (Data.Maybe.Base.just q) e = Data.Maybe.Base.just (covwF e)
      at Data.Maybe.Base.nothing  e = Data.Maybe.Base.nothing
  covW? (Once.LinCore.Image.Machine.kcopy (Once.LinCore.Core.Syntax.μt F)) = at (Once.LinCore.VCode.Compile.Lower.treeOf (fs-numerics FS) bw F) refl
    where
      at : ∀ m → Once.LinCore.VCode.Compile.Lower.treeOf (fs-numerics FS) bw F ≡ m → Data.Maybe.Base.Maybe (CovW (Once.LinCore.Image.Machine.kcopy (Once.LinCore.Core.Syntax.μt F)))
      at (Data.Maybe.Base.just q) e = Data.Maybe.Base.just (covwC e)
      at Data.Maybe.Base.nothing  e = Data.Maybe.Base.nothing
  {-# CATCHALL #-}
  covW? κ = Data.Maybe.Base.nothing

  -- ★ every arm key a rec key or a covered map's (whose list write is on)
  MapArm : ∀ {σ} → Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ → Set
  MapArm κ = Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics FS) (fs-ffi FS) bw κ
           ⊎ ((Once.LinCore.VCode.Compile.Lower.listOn (fs-numerics FS) bw κ ≡ Data.Bool.Base.true × CovK κ) ⊎ CovW κ)

  MapArms : Set
  MapArms = All (λ x → MapArm (proj₂ x)) (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)

  -- (decided at a key; `Passes.Decided` names the keys it refuses)
  mapArm? : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → Data.Maybe.Base.Maybe (MapArm κ)
  mapArm? κ = byA (Once.LinCore.VCode.Sim.Base.WhichCall.arm? (fs-numerics FS) (fs-ffi FS) bw κ)
    where
      byC : Relation.Nullary.Dec (Once.LinCore.VCode.Compile.Lower.listOn (fs-numerics FS) bw κ ≡ Data.Bool.Base.true) → Data.Maybe.Base.Maybe (MapArm κ)
      byC (yes l) = Data.Maybe.Base.map (λ c → inj₂ (inj₁ (l , c))) (covK? κ)
      byC (no _)  = Data.Maybe.Base.map (λ c → inj₂ (inj₂ c)) (covW? κ)
      byA : Once.LinCore.VCode.Sim.Base.WhichCall.ArmKey (fs-numerics FS) (fs-ffi FS) bw κ ⊎ Once.LinCore.VCode.Sim.Base.WhichCall.NotArm (fs-numerics FS) (fs-ffi FS) bw κ
          → Data.Maybe.Base.Maybe (MapArm κ)
      byA (inj₂ na) = Data.Maybe.Base.just (inj₁ (inj₁ na))
      byA (inj₁ a)  = byR (Once.LinCore.VCode.Compile.Lower.recOn (fs-numerics FS) bw κ Data.Bool.Properties.≟ Data.Bool.Base.true)
        where
          byR : Relation.Nullary.Dec (Once.LinCore.VCode.Compile.Lower.recOn (fs-numerics FS) bw κ ≡ Data.Bool.Base.true) → Data.Maybe.Base.Maybe (MapArm κ)
          byR (yes r) = Data.Maybe.Base.just (inj₁ (inj₂ (inj₁ r)))
          byR (no _)  = byF (Once.LinCore.VCode.Sim.Base.WhichCall.lfree? (fs-numerics FS) (fs-ffi FS) bw κ)
            where
              byF : Relation.Nullary.Dec (Once.LinCore.VCode.Sim.Base.WhichCall.LFree (fs-numerics FS) (fs-ffi FS) bw κ) → Data.Maybe.Base.Maybe (MapArm κ)
              byF (yes l) = Data.Maybe.Base.just (inj₁ (inj₂ (inj₂ l)))
              byF (no _)  = byC (Once.LinCore.VCode.Compile.Lower.listOn (fs-numerics FS) bw κ Data.Bool.Properties.≟ Data.Bool.Base.true)

  private
    allM : ∀ {X : Set} {P : X → Set} → (∀ x → Data.Maybe.Base.Maybe (P x)) → ∀ xs → Data.Maybe.Base.Maybe (All P xs)
    allM d []       = Data.Maybe.Base.just []
    allM d (x ∷ xs) = d x Data.Maybe.Base.>>= λ p → Data.Maybe.Base.map (p ∷_) (allM d xs)

  mapArms? : Data.Maybe.Base.Maybe MapArms
  mapArms? = allM (λ x → mapArm? (proj₂ x)) (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)

  private
    module LO = Once.LinCore.VCode.Arm.ListMap.Ops.LO (fs-numerics FS) bw {FS} V W.ncty W.blocks-in using (map-arm; map-armB)

    oneM : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → MapArm κ → I.BAIn (σ , κ) → PO.ArmOps (σ , κ)
    oneM κ (inj₁ r)              ba = one κ r ba
    oneM κ (inj₂ (inj₁ (l , covk {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} C))) ba a j ev = LO.map-arm {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} l C (proj₂ ba) j ev
    oneM κ (inj₂ (inj₁ (l , covkB {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} C))) ba a j ev = LO.map-armB {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} l C (proj₂ ba) j ev
    oneM κ (inj₂ (inj₂ (covw {ds′ = ds′} {E} {G} {pa} {alg} w C))) ba a j ev = TOm.walk-arm {ds′ = ds′} {E} {G} {pa} {alg} w C (proj₂ ba) j ev
    oneM κ (inj₂ (inj₂ (covwB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C))) ba a j ev = TOm.walk-armB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C (proj₂ ba) j ev
    oneM κ (inj₂ (inj₂ (covwM {ds′ = ds′} {E} {G} {pa} {alg} w C))) ba a j ev = TWOm.map-arm {ds′ = ds′} {E} {G} {pa} {alg} w C (proj₂ ba) j ev
    oneM κ (inj₂ (inj₂ (covwMB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C))) ba a j ev = TWOBm.map-armB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C (proj₂ ba) j ev
    oneM κ (inj₂ (inj₂ (covwP {ds′ = ds′} {E} {G} {pa} {alg} w C))) ba a j ev = TWPm.prune-arm {ds′ = ds′} {E} {G} {pa} {alg} w C (proj₂ ba) j ev
    oneM κ (inj₂ (inj₂ (covwPB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C))) ba a j ev = TWPm.prune-armB {ds′ = ds′} {E} {G} {pa} {p} {alg} w C (proj₂ ba) j ev
    oneM _ (inj₂ (inj₂ (covwF {F = F} {p , qs} q))) ba a j ev = FOm.free-arm {F = F} {p} {qs} q j ev
    oneM κ (inj₂ (inj₂ (covwC {F = F} {p , qs} q))) ba a j ev = TWCm.copy-arm {F = F} {p} {qs} q (PO.low-ops κ) j ev

    goM : ∀ {xs} → All (λ x → MapArm (proj₂ x)) xs → All I.BAIn xs → All PO.ArmOps xs
    goM {[]}            []       []       = []
    goM {(σ , κ) ∷ xs} (r ∷ rs) (b ∷ bs) = oneM κ r b ∷ goM rs bs

  map-ops : MapArms → All PO.ArmOps (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)
  map-ops ma = goM ma W.algs-all

  -- ★ (plan 0.159 arm 3 B) every key covered (no entry, or a covered list walk, `Arm.Walk.CoverFacts`): each key's entry
  -- writes only the universe's ops (`Arm.Walk.Ops.WO.acc-ops`)
  AccC : Set
  AccC = All (Once.LinCore.VCode.Arm.Walk.CoverFacts.CF.Cov (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty ldConst) (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)

  accC? : Data.Maybe.Base.Maybe AccC
  accC? = Once.LinCore.VCode.Arm.Walk.CoverFacts.CF.allM (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty ldConst
            (Once.LinCore.VCode.Arm.Walk.CoverFacts.CF.cov? (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty ldConst)
            (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)

  acc-ops : AccC → All PO.AccOps (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)
  acc-ops cv = Data.List.Relation.Unary.All.tabulate (λ {a} p →
    Once.LinCore.VCode.Arm.Walk.Ops.WO.acc-ops (fs-numerics FS) (fs-ffi FS) bw {FS} V W.ncty W.blocks-in ldConst a p
      (Data.List.Relation.Unary.All.lookup cv p))

-- ★★ where no loop form is taken and every arm key is a rec key, the program is the lowering's, sunk, whose ops are the
-- universe's
ops-narrow : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
               (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps)
           → Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro
           → MapArms ds f
           → AccC ds f
           → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
               (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
               (Once.LinCore.VCode.Passes.Compiled.Compiled.VP (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
ops-narrow ds f k ro np ra na =
  Relation.Binary.PropositionalEquality.Core.subst₂ (Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
    (Relation.Binary.PropositionalEquality.Core.sym (Once.LinCore.VCode.Passes.Compiled.compiled-main-eq FS ds f k ro))
    (Relation.Binary.PropositionalEquality.Core.sym (Once.LinCore.VCode.Passes.Compiled.compiled-vp-eq FS ds f k ro np))
    (sunk (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
          (Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
          (Once.LinCore.VCode.Image.ProgramOps.P.ops-at (fs-numerics FS) (fs-ffi FS) bw {FS} ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl (map-ops ds f ra) (acc-ops ds f na)
             (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
             (Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
             Relation.Binary.PropositionalEquality.Core.refl Relation.Binary.PropositionalEquality.Core.refl))
  where
    -- (B4) an emitted function's instructions are the function's, and checks
    sunk : ∀ mF fs → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) mF fs
         → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
             (Once.LinCore.VCode.Passes.SinkFn.passFn (fs-numerics FS) bw ldConst k ro mF) (Data.List.Base.map (Once.LinCore.VCode.Passes.SinkFn.passFn (fs-numerics FS) bw ldConst k ro) fs)
    sunk mF fs (m , a) = Once.LinCore.VCode.Passes.SinkFn.all-pass (fs-numerics FS) bw ldConst k ro (λ _ → Data.Unit.Base.tt) mF m , Once.LinCore.VCode.Passes.SinkFn.all-passes (fs-numerics FS) bw ldConst k ro (λ _ → Data.Unit.Base.tt) fs a
