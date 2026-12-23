-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.OpsKept — plan 0.159 (the narrowing of `Passes.Owed.ops-kept`): ★ WHERE NO PASS ACTS AND
-- EVERY ARM KEY IS A REC KEY, THE EMITTED PROGRAM'S OPS ARE THE UNIVERSE'S: it is the lowering's
-- (`Passes.Compiled.compiled-vp-eq`, `-main-eq`), whose ops are (`Image.ProgramOps.P.ops-at`); a rec key's functions
-- hold only the universe's ops (`Arm.Recursion.Ops.RO.Src.rec-arm`: tree-general's, plan 0.159 arm 2 B), and so do a
-- covered key's entries (`Arm.Walk.Ops.WO.acc-ops`: foldl's, plan 0.159 arm 3 B), and a covered map's function
-- (`Arm.ListMap.Ops.LO.map-arm`: list-map's, plan 0.159 arm 5 B; `MapArms`, every arm key a rec key or a covered map's).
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
import Once.LinCore.VCode.Shape.NoArm
import Once.LinCore.VCode.Arm.Recursion.Ops
import Once.LinCore.Image.Machine
import Once.LinCore.VCode.Arm.Walk.CoverFacts
import Once.LinCore.VCode.Arm.Walk.Ops
import Once.LinCore.VCode.Arm.ListMap.Ops
import Once.LinCore.VCode.Arm.ListMap.Cover
import Once.LinCore.VCode.Arm.ListMap.CoverB
import Once.LinCore.VCode.Sim.Base.WhichCall
import Once.LinCore.CoreOpt.Recognise.MonoidInversion
import Data.Bool.Properties
open import Relation.Nullary using (yes; no)
import Once.LinCore.VCode.Compile.Lower
import Data.Maybe.Base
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
    module PO = Once.LinCore.VCode.Image.ProgramOps.P (fs-numerics FS) (fs-ffi FS) bw {FS} ds f V refl
    module S  = Once.LinCore.VCode.Arm.Recursion.Ops.RO.Src (fs-numerics FS) bw {FS} V W.ncty W.blocks-in
    module I  = Once.LinCore.Image.Universe.In (fs-numerics FS) bw V

    one : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics FS) (fs-ffi FS) bw κ
        → I.BAIn (σ , κ) → PO.ArmOps (σ , κ)
    one κ (inj₁ na) ba a      = ⊥-elim (na a)
    one κ (inj₂ ro) ba a j ev = S.rec-arm κ ro (proj₂ ba) (PO.low-ops κ) j ev

    go : ∀ {xs} → All (λ x → Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics FS) (fs-ffi FS) bw (proj₂ x)) xs → All I.BAIn xs → All PO.ArmOps xs
    go {[]}            []       []       = []
    go {(σ , κ) ∷ xs} (r ∷ rs) (b ∷ bs) = one κ r b ∷ go rs bs

  arm-ops : Once.LinCore.VCode.Shape.NoArm.RecArms (fs-numerics FS) (fs-ffi FS) bw V → All PO.ArmOps (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)
  arm-ops ra = go ra W.algs-all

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

  -- ★ every arm key a rec key or a covered map's (whose list write is on)
  MapArm : ∀ {σ} → Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ → Set
  MapArm κ = Once.LinCore.VCode.Shape.NoArm.RecArm (fs-numerics FS) (fs-ffi FS) bw κ
           ⊎ (Once.LinCore.VCode.Compile.Lower.listOn (fs-numerics FS) bw κ ≡ Data.Bool.Base.true × CovK κ)

  MapArms : Set
  MapArms = All (λ x → MapArm (proj₂ x)) (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)

  private
    mapArm? : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → Data.Maybe.Base.Maybe (MapArm κ)
    mapArm? κ = byA (Once.LinCore.VCode.Sim.Base.WhichCall.arm? (fs-numerics FS) (fs-ffi FS) bw κ)
      where
        byC : Relation.Nullary.Dec (Once.LinCore.VCode.Compile.Lower.listOn (fs-numerics FS) bw κ ≡ Data.Bool.Base.true) → Data.Maybe.Base.Maybe (MapArm κ)
        byC (yes l) = Data.Maybe.Base.map (λ c → inj₂ (l , c)) (covK? κ)
        byC (no _)  = Data.Maybe.Base.nothing
        byA : Once.LinCore.VCode.Sim.Base.WhichCall.ArmKey (fs-numerics FS) (fs-ffi FS) bw κ ⊎ Once.LinCore.VCode.Sim.Base.WhichCall.NotArm (fs-numerics FS) (fs-ffi FS) bw κ
            → Data.Maybe.Base.Maybe (MapArm κ)
        byA (inj₂ na) = Data.Maybe.Base.just (inj₁ (inj₁ na))
        byA (inj₁ a)  = byR (Once.LinCore.VCode.Compile.Lower.recOn (fs-numerics FS) bw κ Data.Bool.Properties.≟ Data.Bool.Base.true)
          where
            byR : Relation.Nullary.Dec (Once.LinCore.VCode.Compile.Lower.recOn (fs-numerics FS) bw κ ≡ Data.Bool.Base.true) → Data.Maybe.Base.Maybe (MapArm κ)
            byR (yes r) = Data.Maybe.Base.just (inj₁ (inj₂ r))
            byR (no _)  = byC (Once.LinCore.VCode.Compile.Lower.listOn (fs-numerics FS) bw κ Data.Bool.Properties.≟ Data.Bool.Base.true)

    allM : ∀ {X : Set} {P : X → Set} → (∀ x → Data.Maybe.Base.Maybe (P x)) → ∀ xs → Data.Maybe.Base.Maybe (All P xs)
    allM d []       = Data.Maybe.Base.just []
    allM d (x ∷ xs) = d x Data.Maybe.Base.>>= λ p → Data.Maybe.Base.map (p ∷_) (allM d xs)

  mapArms? : Data.Maybe.Base.Maybe MapArms
  mapArms? = allM (λ x → mapArm? (proj₂ x)) (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw V)

  private
    module LO = Once.LinCore.VCode.Arm.ListMap.Ops.LO (fs-numerics FS) bw {FS} V W.ncty W.blocks-in

    oneM : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → MapArm κ → I.BAIn (σ , κ) → PO.ArmOps (σ , κ)
    oneM κ (inj₁ r)              ba = one κ r ba
    oneM κ (inj₂ (l , covk {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} C)) ba a j ev = LO.map-arm {ds′ = ds′} {E} {b₁} {b₂} {pa} {alg} l C (proj₂ ba) j ev
    oneM κ (inj₂ (l , covkB {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} C)) ba a j ev = LO.map-armB {ds′ = ds′} {E} {b₁} {b₂} {pa} {p} {alg} l C (proj₂ ba) j ev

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

-- ★★ where no pass acts and every arm key is a rec key, the program is the lowering's, whose ops are the universe's
ops-narrow : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
               (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps)
           → Once.LinCore.VCode.Passes.Compiled.NoPass FS ds f k ro
           → MapArms ds f
           → AccC ds f
           → Once.LinCore.VCode.Image.Ops.OpsIn (fs-numerics FS) bw {FS} (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
               (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
               (Once.LinCore.VCode.Passes.Compiled.Compiled.VP (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
ops-narrow ds f k ro np ra na =
  Once.LinCore.VCode.Image.ProgramOps.P.ops-at (fs-numerics FS) (fs-ffi FS) bw {FS} ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl (map-ops ds f ra) (acc-ops ds f na)
    (Once.LinCore.VCode.Passes.Compiled.Compiled.mainF (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
    (Once.LinCore.VCode.Passes.Compiled.Compiled.VP (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
    (Once.LinCore.VCode.Passes.Compiled.compiled-main-eq FS ds f k ro np)
    (Once.LinCore.VCode.Passes.Compiled.compiled-vp-eq FS ds f k ro np)
