-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Passes.Compiled — plan 0.159 P1: ★★ THE PROGRAM AN IMAGE IS EMITTED FROM (`Compiled`): its main and
-- functions, its free set, the register bounds it is emitted at; and the compiler's image has one (`compiled`): what the
-- lowering emits (D806: no VCode pass).
--
-- Every fact past here takes a VARIABLE `c : Compiled k ro im` and the program's own facts (`Covered c`, decided by
-- `covered?`); `compiled` is opaque and the one place that names the compiler, so no type runs a pass or the lowering
-- (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi)

module Once.LinCore.VCode.Passes.Compiled (FS : FrameSemantics) where

open import Data.Bool.Base using (Bool)
open import Data.List.Base using (List; []; _∷_; length; map)
open import Data.Nat.Base using (ℕ; suc; _+_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst; trans; cong₂)
open import Relation.Nullary using (Dec; yes; no)
open import Relation.Nullary.Decidable.Core using (_×-dec_)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore using (AbstractTrace; RegOps; StoredValue)
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.Compile.Loader using (bw; ldConst)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun)
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Core.Syntax
import Once.LinCore.Image.Universe
import Once.LinCore.VCode.Check.Program
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.FreeFunctions
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Emit.BoundsChosen
import Once.LinCore.VCode.Emit.NoPush
import Once.LinCore.VCode.Passes.AccId
import Data.Maybe
import Once.LinCore.VCode.Sim.Owed.Function
import Once.LinCore.Core.FlatTypes
import Data.List.Relation.Unary.All

-- ★ a program `im` is the emission of, at bounds it keeps (`N`: past its names' numbers)
record Compiled (k : ℕ) (ro : RegOps) (im : AbstractTrace) : Set where
  constructor compiled-of
  field
    mainF  : VFun ℕ
    VP     : List (VFun ℕ)
    free   : EntryId → Bool
    N      : ℕ
    H      : CanonicalName → ℕ
    -- (D809: the program emitted, `progR`: a function that pushes and reaches its frame through the frame register)
    imageR : Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progR (fs-numerics FS) ldConst k ro H free mainF VP ≡ im

module _ {k : ℕ} {ro : RegOps} {im : AbstractTrace} (c : Compiled k ro im) where
  open Compiled c

  -- ★★ it has what the emission's proofs read, and that is decided
  Covered : Set
  Covered = Once.LinCore.VCode.Check.Program.P.ProgOK (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP
              (Once.LinCore.VCode.Check.Program.P.cv₀ (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP)

  covered? : Dec Covered
  covered? = Once.LinCore.VCode.Check.Program.P.progOK? (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP
               (Once.LinCore.VCode.Check.Program.P.cv₀ (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP)

  -- ★ (plan 0.159 arm 2) …or with functions in the push mode besides (`Check.Program.P.cvP`): the flat theorem's cover
  -- (`Apex.Lowered`); its push steps proved (`Emit.AssemblePush`, a return over a pushed frame
  -- `Emit.Return.JointRet.joint-ret-pushed`), the events' push step owed in `EventDispatch.PushOwed`
  PushCovered : Set
  PushCovered = Once.LinCore.VCode.Check.Program.P.ProgOK (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP
                  (Once.LinCore.VCode.Check.Program.P.cvP (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP)

  pushCovered? : Dec PushCovered
  pushCovered? = Once.LinCore.VCode.Check.Program.P.progOK? (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP
                   (Once.LinCore.VCode.Check.Program.P.cvP (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP)

  -- a covered program is push-covered (the image's facts are proved once, at the push mode: `Image.OfProgram`)
  widen : Covered → PushCovered
  widen = Once.LinCore.VCode.Check.Program.P.widen (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst k ro H free N mainF VP

  -- ★ D809: a covered program's image is the program the proofs are of: none of its functions has a frame register
  -- (`VCode.Emit.NoPush.Covered.progR≡`; plan 0.159 arm 2: nor one in the push mode, `regFramed-cvP`)
  -- (opaque: its users read the equation, never its proof — unfolded, checking `Apex.FlatImage` exhausted the heap)
  opaque
    image≡ : Covered → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics FS) ldConst k ro H free mainF VP ≡ im
    image≡ ok = trans (sym (Once.LinCore.VCode.Emit.NoPush.Covered.progR≡ (fs-numerics FS) {FS} ldConst k ro H free mainF VP
                             (Data.List.Relation.Unary.All.map
                               (λ {g} i → Once.LinCore.VCode.Emit.NoPush.Covered.regFramed-no (fs-numerics FS) {FS} ldConst k ro H g
                                        (Once.LinCore.VCode.Check.Program.P.FunIs.covered i))
                               (Once.LinCore.VCode.Check.Program.P.ProgOK.funs-are ok))))
                      imageR

    imageP≡ : PushCovered → Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC (fs-numerics FS) ldConst k ro H free mainF VP ≡ im
    imageP≡ ok = trans (sym (Once.LinCore.VCode.Emit.NoPush.Covered.progR≡ (fs-numerics FS) {FS} ldConst k ro H free mainF VP
                              (Data.List.Relation.Unary.All.map
                                (λ {g} i → Once.LinCore.VCode.Emit.NoPush.Covered.regFramed-cvP (fs-numerics FS) {FS} ldConst k ro H free g
                                         (Once.LinCore.VCode.Check.Program.P.FunIs.covered i))
                                (Once.LinCore.VCode.Check.Program.P.ProgOK.funs-are ok))))
                       imageR

-- ★ what the bounds' search gives has one
searched : ∀ k ro free N mainF VP → Compiled k ro (Once.LinCore.VCode.Compile.High.Search.progH (fs-numerics FS) ldConst k ro free mainF VP)
searched k ro free N mainF VP =
  let (H , e , _) = Once.LinCore.VCode.Emit.BoundsChosen.C.chosen (fs-numerics FS) ldConst k ro free mainF VP
  in compiled-of mainF VP free N H (sym e)

opaque
  unfolding Once.LinCore.Compile.ImageAndFile.passB

  -- the passes hand their program on, whatever reads it (a variable `K`, so nothing is compared by running the reader)
  handed : ∀ {A : Set} pick (K : VFun ℕ → List (VFun ℕ) → A) gs m fs
         → Σ (VFun ℕ × List (VFun ℕ)) λ q → Once.LinCore.Compile.ImageAndFile.passB (fs-numerics FS) pick K gs m fs ≡ K (proj₁ q) (proj₂ q)
  handed pick K gs m fs = Once.LinCore.Compile.ImageAndFile.passB (fs-numerics FS) pick _,_ gs m fs , refl

-- ★ so the emission of what they leave has one (at a variable program), at the free functions of the program emitted
-- (D820: `FreeFunctions.freeSet` over it)
passed : ∀ k ro pick N gs m fs
       → Compiled k ro (Once.LinCore.Compile.ImageAndFile.passB (fs-numerics FS) pick
                          (λ m′ fs′ → Once.LinCore.VCode.Compile.High.Search.progH (fs-numerics FS) ldConst k ro
                                        (Once.LinCore.VCode.Compile.FreeFunctions.freeSet (fs-numerics FS) m′ fs′) m′ fs′) gs m fs)
passed k ro pick N gs m fs =
  let (q , e) = handed pick (λ m′ fs′ → Once.LinCore.VCode.Compile.High.Search.progH (fs-numerics FS) ldConst k ro
                                          (Once.LinCore.VCode.Compile.FreeFunctions.freeSet (fs-numerics FS) m′ fs′) m′ fs′) gs m fs
  in subst (Compiled k ro) (sym e)
       (searched k ro (Once.LinCore.VCode.Compile.FreeFunctions.freeSet (fs-numerics FS) (proj₁ q) (proj₂ q)) N (proj₁ q) (proj₂ q))

opaque
  -- ★★ the compiler's image has one. Names: the keys' blocks, main, the entries the accumulating loops add (one a key)
  compiled : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
               (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) k ro
           → Compiled k ro (Once.LinCore.Compile.ImageAndFile.imageV (fs-numerics FS) ro k ds f)
  compiled ds f k ro = passed k ro _ (2 + (n + n)) _ _ _
    where
      n : ℕ
      n = length (Once.LinCore.Image.Universe.allK (fs-numerics FS) bw (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f))

-- ★ (plan 0.159 B4) no arm block sunk: the lowering's functions, main among them, as the simulation runs them
NoArms : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) → Set
NoArms ds f = Data.List.Relation.Unary.All.All (λ g → VFun.arms g ≡ []) (Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
            × VFun.arms (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) ≡ []

noArms? : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) → Dec (NoArms ds f)
noArms? ds f = Data.List.Relation.Unary.All.all? (λ g → nil? (VFun.arms g)) (Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) ×-dec nil? (VFun.arms (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl))
  where
    nil? : (ls : List ℕ) → Dec (ls ≡ [])
    nil? []      = yes refl
    nil? (_ ∷ _) = no (λ ())

-- ★ (plan 0.159 route 1) NO PASS ACTS: no loop form (`Emit.pickLoops`) — decided per program; where it holds the emitted
-- program is the lowering's (`compiled-vp-eq`), and `Passes.Owed.pass-sim` is `Passes.Follow.pass-eq`. (Plan 0.159 arm 3:
-- an accumulating loop's entry is the lowering's own, `Lowering.AccWalkCode`, so no pass adds one.)
NoPass : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps) → Set
NoPass ds f k ro = Once.LinCore.VCode.Passes.AccId.NoForms FS k ro (Once.LinCore.VCode.Compile.Lower.ProgramV.vloopsₛ (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) × NoArms ds f

noPass? : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps) → Dec (NoPass ds f k ro)
noPass? ds f k ro = Once.LinCore.VCode.Passes.AccId.noForms? FS k ro (Once.LinCore.VCode.Compile.Lower.ProgramV.vloopsₛ (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) ×-dec noArms? ds f

-- ★ (plan 0.159 route 1) what the compiler's image is the emission of: the loops taken over the accumulated program
-- (`ImageAndFile.imageU`), its main the accumulated main — what `Passes.Owed` narrows `pass-sim` by
opaque
  unfolding compiled handed

  compiled-VP : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
                  (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) k ro
              → Compiled.VP (compiled ds f k ro)
                ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.pickLoops (fs-numerics FS) ldConst k ro (λ _ → k)
                    (Once.LinCore.VCode.Compile.Lower.ProgramV.vprogₛ (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
                    (Once.LinCore.VCode.Compile.Lower.ProgramV.vloopsₛ (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
  compiled-VP ds f k ro = refl

  compiled-main : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ)
                    (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) k ro
                → Compiled.mainF (compiled ds f k ro)
                  ≡ Once.LinCore.VCode.Compile.Lower.ProgramV.mainVₛ (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl
  compiled-main ds f k ro = refl

  -- ★ where no pass acts (no loop form: `NoPass`), the emitted program is
  -- the lowering's (stated here, in the block that unfolds `compiled`: D700, no spelling compared from outside)
  compiled-vp-eq : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps)
                 → NoPass ds f k ro
                 → Compiled.VP (compiled ds f k ro) ≡ (Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
  compiled-vp-eq ds f k ro (nf , na) =
    trans (Once.LinCore.VCode.Passes.AccId.pick-id FS k ro (Once.LinCore.VCode.Compile.Lower.ProgramV.vprogₛ (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) (Once.LinCore.VCode.Compile.Lower.ProgramV.vloopsₛ (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) nf)
          (Once.LinCore.VCode.Compile.Lower.sinkFns-id (fs-numerics FS) bw (Once.LinCore.VCode.Compile.Lower.ProgramV.vprog (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) (proj₁ na))

  compiled-main-eq : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps)
                   → NoPass ds f k ro → Compiled.mainF (compiled ds f k ro) ≡ (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
  compiled-main-eq ds f k ro (nf , na) =
    Once.LinCore.VCode.Compile.Lower.sinkFn-id (fs-numerics FS) bw (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV (fs-numerics FS) bw ds f (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl) (proj₂ na)

-- ★ the lowering's program as the simulation runs it (`Sim.Owed.Function.F.Prog`, `Apex.Instance.I.Pv`), where no pass
-- acts, is the emitted one (stated here: its `vprog` met by `compiled-vp-eq`'s, D700)
prog-vp : ∀ {Γ} (ds : Once.LinCore.Core.Syntax.Defs (fs-numerics FS) Γ) (f : Once.LinCore.Core.Syntax.LTm (fs-numerics FS) Γ Once.LinCore.Core.Syntax.One Once.LinCore.Core.Syntax.One) (k : ℕ) (ro : RegOps) (fr : VFun ℕ → ℕ) (wordOf : ∀ {b} → Once.LinCore.Core.FlatTypes.⟦ b ⟧b → StoredValue FS)
        → NoPass ds f k ro
        → Once.LinCore.VCode.Sim.Owed.Function.F.Prog (fs-numerics FS) (fs-ffi FS) bw {FS} ds f ldConst fr wordOf ≡ Compiled.VP (compiled ds f k ro)
prog-vp ds f k ro fr wordOf np =
  trans (Once.LinCore.VCode.Sim.Owed.Function.F.Prog-at (fs-numerics FS) (fs-ffi FS) bw {FS} ds f ldConst fr wordOf
           (Once.LinCore.Image.Universe.univ (fs-numerics FS) bw ds f) refl)
        (sym (compiled-vp-eq ds f k ro np))
