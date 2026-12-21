-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.ProgramOps — plan 0.159 (`Passes.Owed.ops-kept`, the narrowing): ★ THE LOWERING'S PROGRAM
-- WRITES ONLY THE UNIVERSE'S OPS (`Image.Ops.OpsIn`).
--
-- Every instruction the lowering writes refers into the universe (`Image.Refers.R.RI`; a sigop is an op of it,
-- lowered: `OpK`, which is `OpIn`'s); so does every function of `ProgramV.vprog` (the walk of `funsOf` beside the
-- keys' indices, as `Shape.Program.all-shape′`) and main (`Refers.R.main-ok`). A key's function that is another
-- arm's (`ArmKey`) is owed to that arm; a universe with none (`Shape.NoArm`, list-sum's) owes nothing. Over a VARIABLE
-- universe equation (D700): the user instantiates `V`/`eV` with its own spelling.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat.Properties
open import Data.Empty using (⊥-elim)
open import Data.Unit.Base using (tt)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Image.ProgramOps (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw using (Key; compᴵ; end)
open import Once.LinCore.Image.Universe fmt bw using (Univ; univ; allK; AKey; module In; module ProgramW)
open import Once.LinCore.Lower fmt bw using (idx; nameOf)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module ProgramV; module Lowering)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (AllC; AllF)
open import Once.LinCore.VCode.Image.Ops fmt bw {FS} using (OpIn; OpsIn)
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Image.Refers
import Once.LinCore.VCode.Shape.NoArm
import Once.LinCore.VCode.Sim.Base.WhichCall
import Relation.Binary.PropositionalEquality.Core

module P {Γ} (ds : Defs Γ) (f : LTm Γ One One) (V : Univ) (eV : univ ds f ≡ V) where
  open ProgramW ds f V eV using (U; ncty; blocks-in; blocks-all; start-in)
  open ProgramV ds f V eV using (funsOf)
  open Lowering U ncty using (blockFun; tramp; recMore; recFns; recFns-off)
  open In U using (BIn)
  open Once.LinCore.VCode.Image.Refers.R fmt ans bw {FS} U ncty blocks-in using (RI; blockFun-ok; tramp-ok; main-ok)

  -- a reference into the universe holds its op there
  ri-op : ∀ i → RI i → OpIn U i
  ri-op (valloc d j)       r = tt
  ri-op (vfree p j)        r = tt
  ri-op (vfreec f l j)     r = tt
  ri-op (vcode d ℓ)        r = tt
  ri-op (vop s as rs)      r = r
  ri-op (vcall f as rs)    r = tt
  ri-op (vmov d s)         r = tt
  ri-op (vld d p j)        r = tt
  ri-op (vst p j s)        r = tt
  ri-op (vaddr d p j)      r = tt
  ri-op (vlit d v)         r = tt
  ri-op (vtag d t)         r = tt
  ri-op (vnz d s)          r = tt
  ri-op (vz d s)           r = tt
  ri-op (vcallc c w as rs) r = tt
  ri-op (vcallt f as rs)   r = tt
  ri-op (vtake d j)        r = tt
  ri-op (vgive s j)        r = tt
  ri-op (vbump d j)        r = tt
  ri-op (vbumpt d j)       r = tt
  ri-op (vpush s)          r = tt
  ri-op (vpop d)           r = tt
  ri-op (vpushz p j)       r = tt
  ri-op (vkeep s)          r = tt
  ri-op vfits              r = tt
  ri-op (vroom n)          r = tt

  allC-op : ∀ c → AllC RI c → AllC (OpIn U) c
  allC-op (i ⨾ c)             (r , rc) = ri-op i r , allC-op c rc
  allC-op (jmp l as)          _        = tt
  allC-op (brt t l₀ a₀ l₁ a₁) _        = tt
  allC-op (ret xs)            _        = tt
  allC-op leave               _        = tt

  allF-op : ∀ g → AllF RI g → AllF (OpIn U) g
  allF-op g (re , rb) = allC-op (VFun.entry g) re , Data.List.Relation.Unary.All.map (λ {b} → allC-op (VBlock.body b)) rb

  private
    allF-ops : ∀ {gs} → All (AllF RI) gs → All (AllF (OpIn U)) gs
    allF-ops = Data.List.Relation.Unary.All.map (λ {g} → allF-op g)

  -- ★ every function of the program, its keys in the universe none an arm
  funs-ops : Once.LinCore.VCode.Shape.NoArm.NoArm fmt ans bw U → All (AllF (OpIn U)) (funsOf (allK U) blocks-all 0)
  funs-ops na = go (allK U) blocks-all 0 (λ q → q , refl)
    where
      go : ∀ (ks : List AKey) (es : All BIn ks) j → (∀ {a} (q : a ∈ ks) → Σ (a ∈ allK U) λ p → idx p ≡ j + idx q)
         → All (AllF (OpIn U)) (funsOf ks es j)
      go []             []       j at = []
      go ((σ , κ) ∷ ks) (e ∷ es) j at =
        allF-op (blockFun j κ e) (blockFun-ok j κ e (λ a → ⊥-elim (Once.LinCore.VCode.Shape.NoArm.no-arm fmt ans bw {U} na p a)))
        ∷ subst (λ m → All (AllF (OpIn U)) (recMore j m ++ tramp j κ ++ funsOf ks es (suc j)))
                (Relation.Binary.PropositionalEquality.Core.sym
                  (recFns-off j κ (Once.LinCore.VCode.Sim.Base.WhichCall.rec-off fmt ans bw (Once.LinCore.VCode.Shape.NoArm.no-arm fmt ans bw {U} na p))))
                (++⁺ (allF-ops (subst (λ i → All (AllF RI) (tramp i κ)) ep (tramp-ok p))) (go ks es (suc j) at′))
        where
          p = proj₁ (at (here refl))
          ep : idx p ≡ j
          ep = trans (proj₂ (at (here refl))) (Data.Nat.Properties.+-identityʳ j)
          at′ : ∀ {a} (q : a ∈ ks) → Σ (a ∈ allK U) λ p → idx p ≡ suc j + idx q
          at′ q = proj₁ (at (there q)) , trans (proj₂ (at (there q))) (Data.Nat.Properties.+-suc j (idx q))

  -- ★★ the program's ops are the universe's: main's and every function's (`ProgramV.mainV`, `ProgramV.vprog`, the
  -- originals: a user at another spelling of the universe instantiates `V`, `eV`)
  ops-prog : Once.LinCore.VCode.Shape.NoArm.NoArm fmt ans bw U
           → OpsIn U (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV fmt bw ds f V eV) (Once.LinCore.VCode.Compile.Lower.ProgramV.vprog fmt bw ds f V eV)
  ops-prog na =
    allF-op (Once.LinCore.VCode.Compile.Lower.ProgramV.mainV fmt bw ds f V eV)
            (main-ok (e-fn (nameOf (length (allK U)))) (compᴵ ds f {[]} {[]} end) (start-in {[]} {[]} tt))
    , funs-ops na

  -- ★ the same of any main and program equal to the lowering's (a user transports nothing: no comparison of the
  -- program's ops at two spellings, D700)
  ops-at : Once.LinCore.VCode.Shape.NoArm.NoArm fmt ans bw U → ∀ mF VP
         → mF ≡ Once.LinCore.VCode.Compile.Lower.ProgramV.mainV fmt bw ds f V eV
         → VP ≡ Once.LinCore.VCode.Compile.Lower.ProgramV.vprog fmt bw ds f V eV
         → OpsIn U mF VP
  ops-at na .(Once.LinCore.VCode.Compile.Lower.ProgramV.mainV fmt bw ds f V eV) .(Once.LinCore.VCode.Compile.Lower.ProgramV.vprog fmt bw ds f V eV) refl refl =
    ops-prog na
