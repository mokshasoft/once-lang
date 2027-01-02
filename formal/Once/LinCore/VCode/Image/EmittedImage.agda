-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.EmittedImage — plan 0.159 step 4a (3g): THE IMAGE EMITTED (`progR`), its facts the plain one's (`progC`) read
-- through the frame's register (`Image.ThroughRegister.Via`): each instruction of the emission's forms (`progFR`), what the
-- arch layer reads of it (`emittedR`), its labels, entries and jumps (`labs-eq`, `ents-eq`, `jmps-eq`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ; suc)
open import Relation.Binary.PropositionalEquality.Core using (_≡_)

module Once.LinCore.VCode.Image.EmittedImage (o : CanonicalName) (FS : FrameSemantics) (slot-size : ℕ)
                                             (word-eq : FrameSemantics.frame-word FS ≡ slot-size) (bw : Base → ℕ) where

open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Product.Base using (_,_)
open import Relation.Binary.PropositionalEquality.Core using (refl; trans; cong; cong₂)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.ZeroFlag using (NoZf; guard-none)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Jumps (fs-numerics FS) (fs-ffi FS) bw using (Jmps; jmp)
open import Once.LinCore.LabelsC (fs-numerics FS) (fs-ffi FS) bw using (module LabsC)
open import Once.LinCore.VCode.Compile.Emit (fs-numerics FS) using (module EmitAt)
open import Once.LinCore.VCode.Syntax (fs-numerics FS) using (VFun; VIns)
open import Once.LinCore.VCode.Check.Soundness (fs-numerics FS) using (targetsF)
open import Once.LinCore.VCode.Emit.ImageFacts (fs-numerics FS) {FS} using (NamesU)
open import Once.LinCore.VCode.Emit.Mates {FS} using (Mates; []; _∷_; entry-eq)
open import Once.LinCore.VCode.Image.EveryInstruction (fs-numerics FS) {FS}
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.LinCore.Machine.JumpOf
import Once.LinCore.VCode.Image.FramedProgram
import Once.LinCore.VCode.Image.ProgramVia
import Once.LinCore.VCode.Image.ThroughRegister
import Once.LinCore.VCode.Image.ThroughRegisterTags
open LabsC {FS} using (Labs; lab; Ents; ent)

module Image (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (free : EntryId → Bool) where
  open EmitAt ldConst k ro H using (rF)
  open EmitAt.Prog ldConst k ro H free using (progC; progR)
  open Once.LinCore.VCode.Image.FramedProgram.FramedProgram (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst ld k ro H free using (Checked)
  open Once.LinCore.VCode.Image.ProgramVia.Image (fs-numerics FS) (fs-ffi FS) bw {FS} ldConst ld k ro H free using (tailR; via)
  open Forms ldConst ld k ro H free using (tailOf; progF)
  open Once.LinCore.VCode.Image.ThroughRegister {FS} rF
  open Once.LinCore.VCode.Image.ThroughRegisterTags {FS} rF using (guards)
  private
    module RC = Once.Adequacy.ArchCorrectness.FlatCore.RunContext o FS slot-size word-eq using (module Emitted; Emitted)

  -- ★ an instruction's form, through the register
  form : ∀ {Q : VIns ℕ → Set} {i i′} → Sw i i′ → PForm ro Q i → PForm ro Q i′
  form same       p = p
  form (sw-ld s r)   p = x-b (x-s (x-plain (p-lat rF s r)))
  form (sw-st r s)   p = x-b (x-s (x-plain (p-sat r rF s)))
  form (sw-ad₀ r)    p = x-b (x-s (x-plain (p-lreg rF r)))
  form (sw-ad s r)   p = x-b (x-s (x-plain (p-lada rF (suc s) r)))

  module _ (mainF : VFun ℕ) (VP : List (VFun ℕ)) (nu : NamesU (mainF ∷ VP)) (tm : targetsF mainF ≡ true)
           (ts : All (λ f → targetsF f ≡ true) VP) (cs : All Checked VP) where

    private
      v₀ : Via (progC mainF VP) (progR mainF VP)
      v₀ = via mainF VP nu tm ts cs

    viaT : Via (tailOf mainF VP) (tailR mainF VP)
    viaT = past v₀
      where
        past : ∀ {x y C R} → Via (x ∷ C) (y ∷ R) → Via C R
        past (_ ∷ v) = v

    progFR : ∀ {Q} → AllF Q mainF → All (AllF Q) VP → All (PForm ro Q) (tailR mainF VP)
    progFR am afs = via-all form viaT (progF mainF VP am afs)

  -- ★ its labels, entries and jumps
  labs-eq : ∀ {C R} → Via C R → Labs R ≡ Labs C
  labs-eq v = go (mates v)
    where
      go : ∀ {C R} → Mates C R → Labs R ≡ Labs C
      go []            = refl
      go ((q , _) ∷ m) = cong₂ lab q (go m)

  ents-eq : ∀ {C R} → Via C R → Ents R ≡ Ents C
  ents-eq v = go (mates v)
    where
      go : ∀ {C R} → Mates C R → Ents R ≡ Ents C
      go []            = refl
      go ((_ , q) ∷ m) = cong₂ ent q (go m)

  jmps-eq : ∀ {C R} → Via C R → Jmps R ≡ Jmps C
  jmps-eq []      = refl
  jmps-eq (_∷_ {C = C} {R} s v) = one {C = C} {R} s (jmps-eq v)
    where
      one : ∀ {i i′ C R} → Sw i i′ → Jmps R ≡ Jmps C → Jmps (i′ ∷ R) ≡ Jmps (i ∷ C)
      one (same {i}) e = cong (λ js → jmp (Once.LinCore.Machine.JumpOf.jump-of i) js) e
      one (sw-ld _ _)   e = e
      one (sw-st _ _)   e = e
      one (sw-ad₀ _)    e = e
      one (sw-ad _ _)   e = e

  -- ★★ what the arch layer reads of an image, the other's (no branch of either is on the flags alone: `ZfJoin` writes those
  -- in the file's image)
  emittedR : ∀ {C R} → Via C R → All NoZf C → RC.Emitted C → RC.Emitted R
  emittedR {C} {R} v nz E = record
    { em-budget  = E.em-budget
    ; em-zero    = fore-own v 0 (ctrl-fore _) E.em-zero
    ; em-start   = λ p b r e → E.em-start p b r (back-own v p (ctrl-own _) e)
    ; em-image   = via-all (λ { same q → q ; (sw-ld _ _) q → tt ; (sw-st _ _) q → tt ; (sw-ad₀ _) q → tt ; (sw-ad _ _) q → tt }) v E.em-image
    ; em-covered = via-all (λ { same q → q ; (sw-ld _ _) q → tt ; (sw-st _ _) q → tt ; (sw-ad₀ _) q → tt ; (sw-ad _ _) q → tt }) v E.em-covered
    ; em-alloc   = via-all (λ { same q → q ; (sw-ld _ _) q → tt ; (sw-st _ _) q → tt ; (sw-ad₀ _) q → tt ; (sw-ad _ _) q → tt }) v E.em-alloc
    ; em-tags    = via-all (λ { same q → q ; (sw-ld _ _) q → tt ; (sw-st _ _) q → tt ; (sw-ad₀ _) q → tt ; (sw-ad _ _) q → tt }) v E.em-tags
    ; em-calls   = λ p i f e c → let (x , s , h) = back v p e ; (j , q) = E.em-calls p x f h (call-back s c) in j , trans (entry-eq m _) q
    ; em-code    = λ p ℓ r e → let (j , q) = E.em-code p ℓ r (back-own v p (λ { same → refl }) e) in j , trans (entry-eq m _) q
    ; em-guard   = guards v E.em-guard
    ; em-leaves  = leaves v E.em-leaves
    ; em-zf      = guard-none _ R (via-all (λ { same q → q ; (sw-ld _ _) q → refl ; (sw-st _ _) q → refl ; (sw-ad₀ _) q → refl ; (sw-ad _ _) q → refl }) v nz) }
    where
      module E = RC.Emitted E
      m = mates v
