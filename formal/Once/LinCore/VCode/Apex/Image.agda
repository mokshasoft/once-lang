-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Apex.Image (was `ApexImageV`, T4b) — plan 0.159 (D743 item 7): ★ THE APEX'S IMAGE
-- FOR `--vcode`. `Apex.ImageInterface` but its image equation: the image is the
-- compiler's `--vcode` one, `Compile.ImageAndFile.imageAtV (Backend.reg-ops B) k tl pm`
-- (`Emit.fileOfᵛ`: the backend's register SigOps, `k = arch-gp`), not the
-- slot lowering's `imageAt (fs-gp)`. The image's facts (`ImgFactsV`, every
-- field of `Apex.ImageInterface` but the flat theorem's) are one record, so a user
-- (`ApexOfV`) names them without opening the arch layer's context.
--
-- The file (`file-route`): the compiler writes `Compile.ImageAndFile.fileAtᵛ … imageAtV …`
-- (with `image-externs` of it), which is `Compile.ImageAndFile.fileOfImage` of the same
-- image's rewrite (`joinV`, decision B; `VCode.Apex.FileWrapper.file-eqᵛ`, `refl` at both allocator modes); so any fact of
-- `fileOfImage` at the rewrite of the record's `image` (what `Apex.Arch.Expansion.file-trˣ`/`file-wfˣ`,
-- `Apex.Arch.CallMode`'s before their last `subst`, prove of `L.image`) is one of the
-- compiler's `--vcode` file. That last `subst` is the same, along `image-eq`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.CCC.Machine.FrameFree
open import Once.Spec.Name using (CanonicalName)
open import Once.Adequacy.ArchCorrectness.Interface using (ArchSim; module ArchSim; FlatShows)
open import Once.Target.Backend using (Backend; module Backend)
open import Data.Nat.Base using (ℕ)
open import Data.Bool.Base using (Bool)
open import Data.String.Base using (String)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (just)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; subst; sym)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.FrameSemantics using (FrameSemantics; fs-numerics; fs-ffi; module FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractTrace; instr-load; instr-store; s-word; p-rec; instr-sigop; instr-list; CmpFit)
open import Once.CCC.Machine.AllocTo using (AllocTo)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.IR.Semantics.Trace using (module Interp)
open import Once.Denotation.Program using (IRFun; irProgram)
open import Once.SigOp.Info using (SigOpInfo)
open import Once.Arith.Machine.IR using (ArithBlock)
open import Once.Adequacy.RewriteOwned using (Named)
open import Once.LinCore.Compile.Loader using (bw)
open import Once.LinCore.Apex.ImageInterface using (shaped)
import Once.LinCore.VCode.Compile.ZfJoin
import Once.LinCore.VCode.Compile.LitFuse
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext
import Once.CCC.Machine.LeafPoints
import Once.CCC.Codegen.AllocExpandClasses
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.ImageSyms
import Once.LinCore.VCode.Apex.FileWrapper
import Data.List.Relation.Unary.All
import Once.IR
import Once.IRTy

module Once.LinCore.VCode.Apex.Image where

module _ {o : CanonicalName} {B : Backend} (A : ArchSim o B) (tbl : List IRFun) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
         (bf : Once.LinCore.Bridge.Program.Build.Bridged (fs-numerics (ArchSim.FS A)) (Interp.sig (FrameSemantics.fs-interp (ArchSim.FS A))) tbl ir) where
  private
    FS = ArchSim.FS A
    module BF = Once.LinCore.Bridge.Program.Build.Bridged bf
  open FlatMachine {FS} using (fetch)

  -- (`RunContext.Emitted` applied, not the module opened: its copy is large)
  Emitted : AbstractTrace → Set
  Emitted = Once.Adequacy.ArchCorrectness.FlatCore.RunContext.Emitted o FS (ArchSim.slot-size A) (ArchSim.word-eq A)

  -- ★ the compiler's `--vcode` image (`Emit.fileOfᵛ`), at `k` registers and the allocator
  -- mode `inl` (`ImageAndFile.opsAt`: what the emission reads of it; `Target.Arch.arch-gp`; per arch
  -- `fs-gp`, `Target/<arch>/VArchFacts`)
  imageV : ℕ → Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → AbstractTrace
  -- (spelled without the private names, so `imageAtV` at the bridge's fields in public spelling meets it by
  -- unfolding alone: D700)
  imageV k inl al = Once.LinCore.Compile.ImageAndFile.imageAtV (fs-numerics (ArchSim.FS A)) (Once.LinCore.Compile.ImageAndFile.opsAt (fs-numerics (ArchSim.FS A)) inl al (Backend.reg-ops B)) k
               (Once.LinCore.Bridge.Program.Build.Bridged.tl bf) (Once.LinCore.Bridge.Program.Build.Bridged.mpm bf)

  -- its file's arith table (`fileAtᵛ`'s: the sources' blocks, as the default path's)
  bsV : List ArithBlock
  bsV = Once.LinCore.Compile.ImageAndFile.blocksAt (fs-numerics FS) BF.tl BF.mpm

  -- ★ the image's facts (`Apex.ImageInterface`'s but the flat theorem), at the image `shaped budget tail`; `cim` the
  -- compiler's image (`imageV k`: a parameter, so the record's checks never unfold the compiler, measured:
  -- the field `≡ imageV` exhausts the heap)
  record ImgFactsV (inl : Bool) (cim : AbstractTrace) (budget : ℕ) (tail : AbstractTrace) : Set where
    field
      -- ★ the compiler's `--vcode` image is it
      image-eq : shaped budget tail ≡ cim
      -- ★ what the arch layer reads of it
      emitted  : Emitted (shaped budget tail)
      -- ★ every op call, room-checked, names one of the file's blocks
      named-op : ∀ {X Y} (si : SigOpInfo X Y) → instr-sigop si ∈ Rooms.room-checks (FrameSemantics.fs-rooms FS) (shaped budget tail) → Named bsV si
      -- ★ no record word moves (`ExpandSim`)
      no-lrec  : ∀ p w r → fetch (shaped budget tail) p ≡ just (instr-load (s-word (p-rec w)) r) → ⊥
      no-srec  : ∀ p w r → fetch (shaped budget tail) p ≡ just (instr-store r (p-rec w)) → ⊥
      no-list  : ∀ p l → fetch (shaped budget tail) p ≡ just (instr-list l) → Once.CCC.Machine.FrameFree.RoomL l
      -- ★ the symbol invariants (D535)
      sym-inv  : Once.LinCore.ImageSyms.Inv.SymInv (fs-numerics FS) (fs-ffi FS) bw {FS} bsV budget tail
      -- ★ (plan 0.159) by call every allocation writes Output; each compare's operand is one the target reads
      alloc-to : Data.List.Relation.Unary.All.All (AllocTo inl) (shaped budget tail)
      core-fit : Data.List.Relation.Unary.All.All (CmpFit (FrameSemantics.fs-memop FS) (FrameSemantics.fs-immop FS)) (shaped budget tail)

  -- ★★ the apex's image record for `--vcode`
  record ApexImageV (inl : Bool) (cim : AbstractTrace) : Set where
    field
      budget : ℕ
      tail   : AbstractTrace
      -- ★ the flat theorem, at the arch's start, at master's meaning of the program
      flat-sound : FlatStepsAPI.Sound {FS} (shaped budget tail) (ArchSim.start A)
      flat-ir    : FlatShows FS (shaped budget tail) (ArchSim.start A) (irProgram tbl ir)
      facts      : ImgFactsV inl cim budget tail

    image : AbstractTrace
    image = shaped budget tail

  -- ★★ THE FILE: a fact of the default path's file of the rewrite of the record's image (`VCode.Compile.LitFuse`, then
  -- `VCode.Compile.ZfJoin`, at the machine's memop flag: the backend's, `ArchSim.memop-eq`) is one of the compiler's
  -- `--vcode` file
  file-route : (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) (L : ApexImageV inl (imageV k inl al)) (a : Once.CCC.Codegen.AllocExpandClasses.Alloc) (ex : List String)
               (Q : Backend.File B → Set)
             → Q (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl
                    (Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop FS) (Once.LinCore.VCode.Compile.LitFuse.Pass.fuse (FrameSemantics.fs-memop FS) (Backend.reg-ops B) (Backend.code-size B) (ApexImageV.image L))) bsV ex)
             → Q (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl BF.tl BF.mpm (imageV k inl al) ex)
  file-route k inl al L a ex Q q =
    subst Q (sym (Once.LinCore.VCode.Apex.FileWrapper.file-eqᵛ (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl BF.tl BF.mpm (imageV k inl al) ex))
      (subst (λ im → Q (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl (Once.LinCore.Compile.ImageAndFile.joinV (fs-numerics FS) B im) bsV ex))
             {ApexImageV.image L} {imageV k inl al} (ImgFactsV.image-eq (ApexImageV.facts L))
        (subst (λ m → Q (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl (Once.LinCore.VCode.Compile.ZfJoin.zfJoin m (Once.LinCore.VCode.Compile.LitFuse.Pass.fuse m (Backend.reg-ops B) (Backend.code-size B) (ApexImageV.image L))) bsV ex))
               (sym (ArchSim.memop-eq A)) q))

  -- (the externs a function of the image: the compiler's, `image-externs` of the image it writes)
  file-route-ex : (k : ℕ) (inl : Bool) (al : Once.CCC.Codegen.AllocExpandClasses.Alloc) (L : ApexImageV inl (imageV k inl al)) (a : Once.CCC.Codegen.AllocExpandClasses.Alloc)
                  (ex : AbstractTrace → List String) (Q : Backend.File B → Set)
                → Q (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl
                       (Once.LinCore.VCode.Compile.ZfJoin.zfJoin (FrameSemantics.fs-memop FS) (Once.LinCore.VCode.Compile.LitFuse.Pass.fuse (FrameSemantics.fs-memop FS) (Backend.reg-ops B) (Backend.code-size B) (ApexImageV.image L))) bsV (ex (ApexImageV.image L)))
                → Q (Once.LinCore.Compile.ImageAndFile.fileAtᵛ (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl BF.tl BF.mpm (imageV k inl al) (ex (imageV k inl al)))
  file-route-ex k inl al L a ex Q q =
    subst Q (sym (Once.LinCore.VCode.Apex.FileWrapper.file-eqᵛ (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl BF.tl BF.mpm (imageV k inl al) (ex (imageV k inl al))))
      (subst (λ im → Q (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl (Once.LinCore.Compile.ImageAndFile.joinV (fs-numerics FS) B im) bsV (ex im)))
             {ApexImageV.image L} {imageV k inl al} (ImgFactsV.image-eq (ApexImageV.facts L))
        (subst (λ m → Q (Once.LinCore.Compile.ImageAndFile.fileOfImage (fs-numerics FS) (FrameSemantics.fs-rooms FS) B a inl (Once.LinCore.VCode.Compile.ZfJoin.zfJoin m (Once.LinCore.VCode.Compile.LitFuse.Pass.fuse m (Backend.reg-ops B) (Backend.code-size B) (ApexImageV.image L))) bsV (ex (ApexImageV.image L))))
               (sym (ArchSim.memop-eq A)) q))
