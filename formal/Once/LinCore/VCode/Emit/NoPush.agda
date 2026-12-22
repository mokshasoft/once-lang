-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.NoPush — plan 0.159 C9: a function the simulation covers (`Vop.VopShape.vopI` on each of its
-- instructions) pushes no word, so it has its frame (`Compile.Emit.Prog.bare` takes one only from a function that pushes)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.LinCore.VCode.Emit.NoPush (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ)
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_)
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; trans; cong; cong₂)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps; instr-ctrl; c-start; start-stack-words)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.VCode.Syntax fmt
import Data.Bool.ListAction
import Data.Bool.Properties
import Data.List
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Vop

module Covered (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Check.Soundness fmt using (allI; allIF)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (pushesV; pushesF)
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FS} ldConst using (vopI; vopP; pushOK)

  private
    ∧-l : ∀ a {b} → (a ∧ b) ≡ true → a ≡ true
    ∧-l true e = refl

    ∧-r : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
    ∧-r true e = e

    ∨-f : ∀ {a b} → a ≡ false → b ≡ false → (a ∨ b) ≡ false
    ∨-f refl q = q

  code : ∀ c → allI vopI c ≡ true → pushesV c ≡ false
  code (vmov _ _ ⨾ c)       q = code c q
  code (vld _ _ _ ⨾ c)      q = code c q
  code (vst _ _ _ ⨾ c)      q = code c q
  code (vaddr _ _ _ ⨾ c)    q = code c q
  code (valloc _ _ ⨾ c)     q = code c q
  code (vfree _ _ ⨾ c)      q = code c q
  code (vfreec _ _ _ ⨾ c)   q = code c q
  code (vlit _ _ ⨾ c)       q = code c q
  code (vtag _ _ ⨾ c)       q = code c q
  code (vcode _ _ ⨾ c)      q = code c q
  code (vop s as rs ⨾ c)    q = code c (∧-r (vopI (vop s as rs)) q)
  code (vnz _ _ ⨾ c)        q = code c q
  code (vz _ _ ⨾ c)         q = code c q
  code (vcall _ _ _ ⨾ c)    q = code c q
  code (vcallc _ _ _ _ ⨾ c) q = code c q
  code (jmp _ _)            q = refl
  code (brt _ _ _ _ _)      q = refl
  code (ret _)              q = refl
  code leave                q = refl

  fun : ∀ f → allIF vopI f ≡ true → pushesF f ≡ false
  fun f q = ∨-f (code (VFun.entry f) (∧-l (allI vopI (VFun.entry f)) q)) (blocks (VFun.blocks f) (∧-r (allI vopI (VFun.entry f)) q))
    where
      blocks : ∀ bs → Data.Bool.ListAction.all (λ b → allI vopI (VBlock.body b)) bs ≡ true
             → Data.Bool.ListAction.any pushesV (Data.List.map VBlock.body bs) ≡ false
      blocks []       q = refl
      blocks (b ∷ bs) q = ∨-f (code (VBlock.body b) (∧-l (allI vopI (VBlock.body b)) q)) (blocks bs (∧-r (allI vopI (VBlock.body b)) q))

  -- ★ D809: …and no frame register (`Compile.Emit.EmitAt.regFramed`), so on a program whose functions are all covered
  -- the program emitted (`Prog.progR`) is the one the proofs are of (`Prog.progC`)
  regFramed-no : ∀ H f → allIF vopI f ≡ true → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false
  regFramed-no H f q = go (fun f q)
    where
      go : ∀ {b r} → b ≡ false → (b ∧ r) ≡ false
      go refl = refl

  -- (plan 0.159 arm 2) a function in the push mode is bare (`bareAt`), so it has no frame register either
  not-bare : ∀ {p b r} → (b ∧ r) ≡ true → (p ∧ Data.Bool.not b) ≡ false
  not-bare {p} {true} {true} refl = Data.Bool.Properties.∧-zeroʳ p

  ∧-tail : ∀ {a x} → (a ∧ x) ≡ true → x ≡ true
  ∧-tail {true} q = q

  regFramed-or : ∀ H (free : EntryId → Bool) f x → allIF vopI f ≡ x
               → (x ∨ (free (VFun.name f) ∧ Once.LinCore.VCode.Compile.Emit.EmitAt.bareAt fmt ldConst k ro H f ∧ allIF vopP f ∧ allIF (pushOK (VFun.name f)) f)) ≡ true
               → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false
  regFramed-or H free f true  e _ = regFramed-no H f e
  regFramed-or H free f false e r = not-bare {Once.LinCore.VCode.Compile.Emit.Emit.pushesF fmt ldConst k ro f} (∧-tail {free (VFun.name f)} r)

  regFramed-cvP : ∀ H (free : EntryId → Bool) f
                → (allIF vopI f ∨ (free (VFun.name f) ∧ Once.LinCore.VCode.Compile.Emit.EmitAt.bareAt fmt ldConst k ro H f ∧ allIF vopP f ∧ allIF (pushOK (VFun.name f)) f)) ≡ true
                → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false
  regFramed-cvP H free f q = regFramed-or H free f (allIF vopI f) refl q

  module _ (H : CanonicalName → ℕ) (free : EntryId → Bool) where
    open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; framedC; funR; funsC; funsR; progC; progR; frOf)
    open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf)
    open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; usesF)

    -- (plan 0.159 arm 2: of a function with no frame register, covered or in the push mode, `regFramed-cvP`)
    funR≡ : ∀ f → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false → funR f ≡ funC f
    funR≡ f q = cong (λ b → if b then framedC f else funC f) q

    funsR≡ : ∀ fs → All (λ f → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false) fs → funsR fs ≡ funsC fs
    funsR≡ []       []       = refl
    funsR≡ (f ∷ fs) (q ∷ qs) = cong₂ _++_ (funR≡ f q) (funsR≡ fs qs)

    progR≡ : ∀ mainF fs → All (λ f → Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H f ≡ false) fs → progR mainF fs ≡ progC mainF fs
    progR≡ mainF fs qs =
      cong (λ t → instr-ctrl (c-start (frOf mainF) start-stack-words)
                  ∷ InFun.bodyC (VFun.name mainF) (bufOf mainF) (frOf mainF) (colOf mainF) (usesF mainF) mainF ++ t)
           (funsR≡ fs qs)
