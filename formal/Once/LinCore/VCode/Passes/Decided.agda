-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Decided — plan 0.159 arm 1 (list-sum) B (arm 3: and the accumulator cover): the decisions that take a program's root
-- off every postulate (D820), at the program the compiler is given, as text (`--report`, D822).
--
-- `noPass?` (`Passes.Owed.pass-sim`, `ops-kept`), `noArm?` (`ops-kept`, `Shape.OwedArmLands.arm-lands`) and `covered?`
-- (`Top.Uncovered`) are the root's own `Dec`s, applied here to the same terms the root applies them to
-- (`Top.FlatFacts.emits`: the core defs and main of `exprTable tl`, the register ops `opsAt inl al`), for each `inl`
-- and allocator, so the line printed is what the root decides: `yes` on all three is a root with no postulate on its
-- path. Nothing here is proved: it only runs the decisions.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Passes.Decided (FS : FrameSemantics) where

open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List)
open import Data.Nat.Base using (ℕ)
open import Data.String.Base using (String; _++_)
open import Relation.Nullary using (Dec; yes; no; does)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Source using (CompiledSrc)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.RegisterOpsAt
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Core.Syntax
import Once.LinCore.CoreOpt.Pipeline
import Once.LinCore.Image.Universe
import Once.LinCore.Image.Machine
import Once.LinCore.VCode.Compile.Lower
import Data.Product.Base
import Once.LinCore.VCode.Passes.Compiled
import Once.LinCore.VCode.Shape.NoArm
import Once.LinCore.VCode.Passes.NodeDecided
import Once.LinCore.VCode.Passes.WalkDecided
import Once.LinCore.VCode.Passes.OpsKept
import Once.LinCore.VCode.Arm.ListMap.CoverDec
open import Relation.Binary.PropositionalEquality.Core using (refl)
import Data.Maybe.Base
open import Data.Bool.Base using (if_then_else_)
import Once.CCC.Codegen.PushCheck
import Once.LinCore.VCode.Check.Program
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Check.Segmented
import Once.CanonicalName
import Data.Bool.ListAction
import Once.SigOp.Info
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.FramedForms
import Once.LinCore.VCode.Compile.FreeFunctions
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Syntax
import Data.Nat.Show
import Once.CCC.Label
import Once.LinCore.Lower
import Relation.Nullary.Decidable.Core
import Data.Bool
import Data.Nat
open import Data.List.Base using ([]; _∷_)
open import Data.Maybe.Base using (nothing)
import Once.CCC.Codegen.RoomChecks
import Once.CCC.Machine.SMCore
import Once.CCC.Machine.ClosureMoves
import Once.Target.Backend
import Once.Spec.Name

private
  yn : ∀ {P : Set} → Dec P → String
  yn (yes _) = "yes"
  yn (no _)  = "no"

private
  pushWhyB : ∀ {P : Set} → Dec P → ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
               (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
           → ℕ → RegOps → String

private
  -- (D924) the arm keys `Passes.OpsKept.mapArm?` refuses, by kind: the gaps `ops-kept-owed` covers
  refused : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
              (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) → String
  refused ds f = go (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
    where
      on : Bool → String
      on true  = " walk"
      on false = ""
      kind : ∀ {σ} → Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ → String
      kind κ@(Once.LinCore.Image.Machine.kfold _ _ _)    = "fold" ++ on (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw κ)
      kind κ@(Once.LinCore.Image.Machine.kbfold _ _ _ _) = "lent fold" ++ on (Once.LinCore.VCode.Compile.Lower.walkOn (fs-numerics FS) bw κ)
      kind (Once.LinCore.Image.Machine.kcopy _)          = "copy"
      kind (Once.LinCore.Image.Machine.kfree _)          = "free"
      {-# CATCHALL #-}
      kind _                                             = "other"
      one : ∀ {σ} (κ : Once.LinCore.Image.Machine.Key (fs-numerics FS) bw σ) → Bool → String
      one κ true  = ""
      one κ false = kind κ ++ ";"
      go : List (Data.Product.Base.Σ (Once.LinCore.Image.Machine.BSig (fs-numerics FS) bw) (Once.LinCore.Image.Machine.Key (fs-numerics FS) bw)) → String
      go []             = ""
      go (x ∷ ks) = one (Data.Product.Base.proj₂ x) (Data.Maybe.Base.is-just (Once.LinCore.VCode.Passes.OpsKept.mapArm? FS ds f (Data.Product.Base.proj₂ x))) ++ go ks

private
  opNames : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
              (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) → ℕ → RegOps → Bool
  opNames ds f k ro = at (Data.List.Base.foldr (λ s ns → nm s ∷ nm (Once.LinCore.Lower.opSig (fs-numerics FS) bw s (Once.LinCore.Lower.cmpOf (fs-numerics FS) bw s)) ∷ ns) []
                           (Once.LinCore.Image.Universe.Univ.ops (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)))
                         (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro)
    where
      open Once.LinCore.VCode.Passes.Compiled FS using (Compiled; module Compiled)
      nm : Once.LinCore.Core.Syntax.Sig (fs-numerics FS) → Once.Spec.Name.CanonicalName
      nm s = Once.SigOp.Info.SigOpInfo.name (Once.LinCore.Core.Syntax.Sig.info s)
      -- (the universe's names, computed once)
      known : List Once.Spec.Name.CanonicalName → Once.LinCore.VCode.Syntax.VIns (fs-numerics FS) ℕ → Bool
      known ns (Once.LinCore.VCode.Syntax.vop s _ _) = Data.Bool.ListAction.any (λ n → does (nm s Once.CanonicalName.≟ᶜ n)) ns
      {-# CATCHALL #-}
      known ns _ = true
      at : List Once.Spec.Name.CanonicalName → ∀ {im} → Compiled k ro im → Bool
      at ns c = Data.Bool.ListAction.all (Once.LinCore.VCode.Check.Soundness.allIF (fs-numerics FS) (known ns)) (Compiled.mainF c ∷ Compiled.VP c)

-- ★ the decisions at a program (plan 0.159 arm 2: and the push mode's check) (`ds`, `f`), its register count `k` and ops `ro`
decisions : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
              (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
              (k : ℕ) (ro : RegOps) → String
decisions ds f k ro =
  "noPass " ++ yn (Once.LinCore.VCode.Passes.Compiled.noPass? FS ds f k ro)
  ++ " noArm " ++ yn (Once.LinCore.VCode.Shape.NoArm.noArm? (fs-numerics FS) (fs-ffi FS) bw
                        (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
  -- (plan 0.159 arm 2 L2: every arm key a rec key, `Passes.Owed.ops-kept`'s narrowing)
  ++ " recArms " ++ yn (Once.LinCore.VCode.Shape.NoArm.recArms? (fs-numerics FS) (fs-ffi FS) bw
                          (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
  -- (plan 0.159 arm 5 B2: every arm key a rec key or a list write's, `Shape.OwedArmLands.byList`'s narrowing)
  ++ " listArms " ++ yn (Once.LinCore.VCode.Shape.NoArm.listArms? (fs-numerics FS) (fs-ffi FS) bw
                           (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
  -- (the other tree walks W7: every arm key a list arm or a walk's, `Shape.OwedArmLands.byWalk`'s narrowing)
  ++ " walkArms " ++ yn (Once.LinCore.VCode.Shape.NoArm.walkArms? (fs-numerics FS) (fs-ffi FS) bw
                           (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
  -- (plan 0.159 arm 5 B2: every arm key a rec key or a covered map's, `Passes.Owed.ops-kept`'s narrowing; every list
  -- write's key read by the map's cover, `Shape.OwedArmLands.list-owed`'s)
  ++ " mapArms " ++ (if Data.Maybe.Base.is-just (Once.LinCore.VCode.Passes.OpsKept.mapArms? FS ds f) then "yes" else "no (" ++ refused ds f ++ ")")
  ++ " listCov " ++ (if Once.LinCore.VCode.Arm.ListMap.CoverDec.CD.allCov (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst
                          (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f)
                          (Once.LinCore.Image.Universe.ProgramW.ncty (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
                          (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))
                     then "yes" else "no")
  ++ " covered " ++ yn (Once.LinCore.VCode.Passes.Compiled.covered? FS (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
  -- (plan 0.159 arm 2 A1: the tree recursion's node facts, `Passes.NodeDecided`)
  ++ " nodes " ++ (if Once.LinCore.VCode.Passes.NodeDecided.nodesOK? FS ds f then "yes" else "no")
  ++ " lentRec " ++ (if Once.LinCore.VCode.Passes.NodeDecided.lentRec? FS ds f then "yes" else "no")
  -- (plan 0.159 arm 3 B: every key covered, `Passes.OpsKept.accC?`, the decision `ops-kept` and
  -- `Shape.OwedAccLands.owes` narrow by)
  ++ " accCov " ++ (if Data.Maybe.Base.is-just (Once.LinCore.VCode.Passes.OpsKept.accC? FS ds f) then "yes" else "no")
  -- (the other tree walks W7: every walk key on the proved landing, `Passes.WalkDecided`, `Shape.WalkLands`)
  ++ " walkCov " ++ (if Once.LinCore.VCode.Passes.WalkDecided.walkCov? FS ds f then "yes" else "no")
  -- (D931: what the stack's segments read, `Check.Segmented`; a push-covered program is always one)
  ++ " segmented " ++ yn (Once.LinCore.VCode.Check.Segmented.segmented? FS (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
  -- (a PROBE, no decision: every op the program runs has the name of an op of its universe, what
  -- `Passes.Owed.ops-kept-owed` claims up to the op's functions, which are not compared)
  ++ " opNames " ++ (if opNames ds f k ro then "yes" else "no")
  ++ " pushCovered " ++ yn (Once.LinCore.VCode.Passes.Compiled.pushCovered? FS (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro))
  ++ pushWhyB (Once.LinCore.VCode.Passes.Compiled.pushCovered? FS (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro)) ds f k ro

private
  atET : Once.LinCore.Bridge.Program.Build.ETProg (fs-numerics FS) → ∀ {T : Type} → T <: EffUU → ℕ → RegOps → String
  atET et pm k ro =
    decisions (Once.LinCore.CoreOpt.Pipeline.coreDefs (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.defs et))
              (Once.LinCore.CoreOpt.Pipeline.coreTm (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.defs et)
                 (Once.LinCore.Bridge.Program.Build.mainCore (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.ETProg.rs et) pm))
              k ro

  line : Once.LinCore.Bridge.Program.Build.ETProg (fs-numerics FS) → ∀ {T : Type} → T <: EffUU → ℕ → RegOps
       → Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → String → String
  line et pm k bro inl al s =
    "decided " ++ s ++ ": " ++ atET et pm k (Once.LinCore.Compile.RegisterOpsAt.opsAt inl al bro) ++ "\n"

  linesET : Once.LinCore.Bridge.Program.Build.ETProg (fs-numerics FS) → ∀ {T : Type} → T <: EffUU → ℕ → RegOps → String
  linesET et pm k bro =
    line et pm k bro false Once.CCC.Codegen.AllocExpandClasses.alloc-slab "slab"
    ++ line et pm k bro false Once.CCC.Codegen.AllocExpandClasses.alloc-pool "pool"
    ++ line et pm k bro true Once.CCC.Codegen.AllocExpandClasses.alloc-slab "slab.ia"
    ++ line et pm k bro true Once.CCC.Codegen.AllocExpandClasses.alloc-pool "pool.ia"

-- ★ the report's lines: the decisions at the compiler's program (`tl`, its main `pm`), for each setting the root
-- quantifies over (`Top.File.file-tr`/`file-wf`: every allocator, inlined or called), at the backend's ops `bro`
decidedText : List CompiledSrc → ∀ {T : Type} → T <: EffUU → ℕ → RegOps → String
decidedText tl pm k bro = linesET (Once.LinCore.Bridge.Program.Build.exprTable (fs-numerics FS) tl) pm k bro

-- ★ (plan 0.159 arm 2 B) the push tables' decision (`CCC.Codegen.PushCheck.pushOK?`, what `FlatCore.RunLow.low-push`
-- reads) on the image the file is printed from (`tl` in the file's order, `srcOrder`) (`Compile.ImageAndFile.fileAtᵛ`'s: room checks over the cells expanded
-- over the joined image), at each setting the root quantifies over, at the backend `B` and rooms; on a refusal, why
private
  pushIm : Once.Target.Backend.Backend → (Once.Spec.Name.CanonicalName → ℕ) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU
         → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → Once.CCC.Machine.SMCore.AbstractTrace
  pushIm B rooms k tl pm a inl =
    Once.CCC.Codegen.RoomChecks.Rooms.room-checks rooms
      (Once.LinCore.Compile.ImageAndFile.expandV (fs-numerics FS) inl a
        (Once.LinCore.Compile.ImageAndFile.joinV (fs-numerics FS) B
          (Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics FS)
             (Once.LinCore.Compile.RegisterOpsAt.opsAt inl a (Once.Target.Backend.Backend.reg-ops B)) k tl pm)))

  pushYN : Bool → String → String
  pushYN true  _ = "yes"
  pushYN false w = "no (" ++ w ++ ")"

  pushLn : Once.Target.Backend.Backend → (Once.Spec.Name.CanonicalName → ℕ) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU
         → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → String → String
  pushLn B rooms k tl pm a inl s =
    "decided push " ++ s ++ ": "
    ++ pushYN (Once.CCC.Codegen.PushCheck.pushOK? {FS} (pushIm B rooms k tl pm a inl))
              (Once.CCC.Codegen.PushCheck.pushWhy {FS} (pushIm B rooms k tl pm a inl))
    -- (D925) the saved closure still in its register at every closure call: what `FlatCore.ZfArrive.low-clos` reads
    ++ " clos " ++ pushYN (Once.CCC.Machine.ClosureMoves.closOK? (pushIm B rooms k tl pm a inl)) "a call past the save's moves" ++ "\n"

pushText : Once.Target.Backend.Backend → (Once.Spec.Name.CanonicalName → ℕ) → ℕ → List CompiledSrc → ∀ {T : Type} → T <: EffUU → String
pushText B rooms k tl pm =
  pushLn B rooms k tl pm Once.CCC.Codegen.AllocExpandClasses.alloc-slab false "slab"
  ++ pushLn B rooms k tl pm Once.CCC.Codegen.AllocExpandClasses.alloc-pool false "pool"
  ++ pushLn B rooms k tl pm Once.CCC.Codegen.AllocExpandClasses.alloc-slab true "slab.ia"
  ++ pushLn B rooms k tl pm Once.CCC.Codegen.AllocExpandClasses.alloc-pool true "pool.ia"

-- ★ (plan 0.159 arm 2 B) WHY `pushCovered?` refuses: per function (main, then `VP` by index) the conjuncts of
-- `Check.Program.P.FunIs` at `cvP` that fail (the cover's parts: `cv₀`, then the push mode's free / bare / vopP /
-- pushOK), and the program's Bool fields; `named`, `apart` and `mades` are not reported (decided, not Bool)
private
  flag : Bool → String → String
  flag true  _ = ""
  flag false s = " " ++ s

  whyOf : ∀ {k ro im} → Once.LinCore.VCode.Passes.Compiled.Compiled FS k ro im → String
  whyOf {k} {ro} c = "main{" ++ fw mainF ++ flag (Once.LinCore.VCode.Syntax.VFun.retw mainF Data.Nat.≡ᵇ 0) "retw" ++ flag (nil (Once.LinCore.VCode.Syntax.VFun.params mainF)) "params"
                     ++ flag (namedB (Once.LinCore.VCode.Syntax.VFun.name mainF)) "named" ++ " }" ++ funs 0 VP ++ prog
    where
      open Once.LinCore.VCode.Passes.Compiled.Compiled {FS} c
      nil : List ℕ → Bool
      nil []      = true
      nil (_ ∷ _) = false
      anyN : (ℕ → Bool) → ℕ → Bool
      anyN p Data.Nat.zero = false
      anyN p (Data.Nat.suc n) = p n Data.Bool.∨ anyN p n
      namedB namedT : Once.CCC.Label.EntryId → Bool
      namedB e = anyN (λ i → Relation.Nullary.Decidable.Core.does (e Once.CCC.Label.≟ᴱ Once.CCC.Label.e-fn (Once.LinCore.Lower.nameOf (fs-numerics FS) bw i))) N
      namedT e = anyN (λ i → Relation.Nullary.Decidable.Core.does (e Once.CCC.Label.≟ᴱ Once.CCC.Label.e-thunk (Once.LinCore.Lower.tl (fs-numerics FS) bw i))) N
      allB : (Once.LinCore.VCode.Syntax.VFun (fs-numerics FS) ℕ → Bool) → List (Once.LinCore.VCode.Syntax.VFun (fs-numerics FS) ℕ) → Bool
      allB p []       = true
      allB p (h ∷ hs) = p h Data.Bool.∧ allB p hs
      apartB : List (Once.LinCore.VCode.Syntax.VFun (fs-numerics FS) ℕ) → Bool
      apartB []       = true
      apartB (g ∷ gs) = allB (λ h → Data.Bool.not (Relation.Nullary.Decidable.Core.does (Once.LinCore.VCode.Syntax.VFun.name g Once.CCC.Label.≟ᴱ Once.LinCore.VCode.Syntax.VFun.name h))) gs Data.Bool.∧ apartB gs
      vopP pOK : _
      vopP = Once.LinCore.VCode.Emit.Vop.VopShape.vopP (fs-numerics FS) {FS} ldConst
      pOK  = Once.LinCore.VCode.Emit.Vop.VopShape.pushOK (fs-numerics FS) {FS} ldConst
      fw : Once.LinCore.VCode.Syntax.VFun (fs-numerics FS) ℕ → String
      fw g =
        flag (Once.LinCore.VCode.Check.Soundness.Valid.validF (fs-numerics FS) ldConst k ro H g) "valid"
        ++ flag (Once.LinCore.VCode.Check.Soundness.callsF (fs-numerics FS) VP g) "calls"
        ++ flag (Once.LinCore.VCode.Check.Soundness.targetsF (fs-numerics FS) g) "targets"
        ++ flag (Once.LinCore.VCode.Check.Program.P.cvP (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP g)
             ("cover(cv0" ++ flag (Once.LinCore.VCode.Check.Program.P.cv₀ (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP g) "no"
              ++ " push:" ++ flag (free (Once.LinCore.VCode.Syntax.VFun.name g)) "free"
              ++ flag (Once.LinCore.VCode.Compile.Emit.EmitAt.bareAt (fs-numerics FS) ldConst k ro H g) "bare"
              ++ flag (Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed (fs-numerics FS) ldConst k ro H g) "regFramed"
              ++ flag (Once.LinCore.VCode.Compile.FramedForms.framedB (fs-numerics FS) {FS} ldConst g) "framedB"
              ++ flag (Once.LinCore.VCode.Check.Program.P.framedOK (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP g) "framedOK"
              ++ flag (Once.LinCore.VCode.Check.Soundness.allIF (fs-numerics FS) vopP g) "vopP"
              ++ flag (Once.LinCore.VCode.Check.Soundness.allIF (fs-numerics FS) (pOK (Once.LinCore.VCode.Syntax.VFun.name g)) g) "pushOK" ++ ")")
      funs : ℕ → List (Once.LinCore.VCode.Syntax.VFun (fs-numerics FS) ℕ) → String
      funs n []       = ""
      funs n (g ∷ gs) = " f" ++ Data.Nat.Show.show n ++ "{" ++ fw g ++ flag (Once.LinCore.VCode.Syntax.VFun.retw g Data.Nat.≡ᵇ 1) "retw"
                        ++ flag (namedB (Once.LinCore.VCode.Syntax.VFun.name g) Data.Bool.∨ namedT (Once.LinCore.VCode.Syntax.VFun.name g)) "named" ++ " }" ++ funs (Data.Nat.suc n) gs
      prog : String
      prog = " prog{"
        ++ flag (Once.LinCore.VCode.Check.Soundness.retF (fs-numerics FS) nothing mainF) "main-stays"
        ++ flag (Data.Bool.not (Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed (fs-numerics FS) ldConst k ro H mainF)) "main-plain"
        ++ flag (apartB (mainF ∷ VP)) "apart"
        ++ flag (Once.LinCore.VCode.Compile.FreeFunctions.valid (fs-numerics FS) free mainF VP) "free-ok"
        ++ flag (Once.LinCore.VCode.Compile.High.Search.heldP (fs-numerics FS) ldConst k ro H mainF VP
                   (Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics FS) ldConst k ro H free mainF VP)) "held"
        ++ " }"

pushWhyText : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
                (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One)
                (k : ℕ) (ro : RegOps) → String
pushWhyText ds f k ro = whyOf (Once.LinCore.VCode.Passes.Compiled.compiled FS ds f k ro)

pushWhyB (yes _) ds f k ro = ""
pushWhyB (no _)  ds f k ro = " (" ++ pushWhyText ds f k ro ++ ")"
