-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.Adequacy.CoreFileWF.RiscV64 — plan 0.146 B1.7 step 3 (D466): ★ RiscV64'S
-- FILE OF AN IMAGE IS WELL-FORMED when the image's symbols are
-- (`Adequacy.CoreFileWF`: the generic facts). One module per arch, so an
-- arch's simulation loads its own file and lowering only (plan 0.159 T4b).
------------------------------------------------------------------------

module Once.Adequacy.CoreFileWF.RiscV64 where

import Data.Nat
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Binary.Subset.Propositional using (_⊆_)
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe.Base using (just; nothing)
open import Data.List.Relation.Unary.AllPairs using ([])
open import Data.Nat using (s≤s; z≤n)
open import Data.Product.Base using (_,_; proj₂)
open import Data.String.Base using (String)
open import Data.Sum.Base using (_⊎_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (true; false)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; sym; trans; cong; cong₂; subst)
open import Once.CCC.Codegen.ImageSymbols using (arefs)
open import Once.CCC.Codegen.ImageExterns using (Defs; ImageWF)
open import Once.Target.AsmSymbol using (AsmSym)
open import Once.Target.Backend using (file-table)
open import Once.Arith.Machine.IR using (ArithBlock)
open import Once.CCC.Machine.SMCore
import Once.Compile.Emit as C
open import Once.Adequacy.CoreFileWF using (map-fst; defs-asm)

import Once.CCC.Target.RiscV64.File as F
import Once.CCC.Target.RiscV64.AbstractToRiscV as L
import Once.Arith.Backend.RiscV64.Emit as A
open import Once.CCC.Target.RiscV64.FileSymbols using (defs-lower; refs-lower)

-- a library's file: no code, no entry, nothing to define or resolve (D467)
empty-wf : F.AsmWF (F.mkImage [] nothing [] [])
empty-wf = record { defined-once = [] ; resolved = [] ; entry-in = tt ; defs-valid = [] ; externs-valid = [] }

core-wf : ∀ b rsv (t″ : AbstractTrace) (bs : List ArithBlock) (ex : List String)
        → ImageWF (instr-ctrl (c-start b rsv) ∷ t″) bs ex
        → All (CmpFit false true) (instr-ctrl (c-start b rsv) ∷ t″)
        → F.AsmWF (F.mkImage (proj₂ (L.compile-trace-cnt C.entry-owner 0 (instr-ctrl (c-start b rsv) ∷ t″))) (just 0) (file-table A.block-payload bs) ex)
core-wf b rsv t″ bs ex (u , r , ev) fit = record
  { defined-once  = subst Unique (sym defs≡) u
  ; resolved      = subst₂′ r
  ; entry-in      = ent (L.room-fits? (rsv Data.Nat.+ b))
  ; defs-valid    = subst (All AsmSym) (sym defs≡) (defs-asm t bs)
  ; externs-valid = ev
  }
  where
    t = instr-ctrl (c-start b rsv) ∷ t″
    -- D488: the image starts with its start, whose code (its check or its call) makes the file's entry
    ent : ∀ c → 1 Data.Nat.≤ Data.List.length ((L.fits-or-out c (L.room-code (rsv Data.Nat.+ b)) ++ L.start-tail b rsv)
                                                 ++ proj₂ (L.compile-trace-cnt C.entry-owner 0 t″))
    ent true  = s≤s z≤n
    ent false = s≤s z≤n
    G = F.mkImage (proj₂ (L.compile-trace-cnt C.entry-owner 0 t)) (just 0) (file-table A.block-payload bs) ex
    code≡ : F.Image.code G ≡ L.compile-trace t
    code≡ = cong proj₂ (L.compile-trace-cnt-agrees C.entry-owner 0 t)
    defs≡ : F.defs G ≡ Defs t bs
    defs≡ = cong (λ z → "once_main" ∷ "once_alloc_record" ∷ z) (cong₂ _++_ (trans (cong F.label-defs code≡) (defs-lower t)) (map-fst _ _))
    -- (D814: the code's names a sublist of the image's, `FileSymbols.refs-lower`)
    refs⊆ : F.refs (F.Image.code G) ⊆ arefs t
    refs⊆ {x} m = refs-lower t fit (subst (λ c → x ∈ F.refs c) code≡ m)
    subst₂′ : All (λ s → s ∈ Defs t bs ⊎ s ∈ ex) (arefs t) → All (λ s → s ∈ F.defs G ⊎ s ∈ ex) (F.refs (F.Image.code G))
    subst₂′ a = Data.List.Relation.Unary.All.Properties.anti-mono refs⊆
                  (subst (λ ds → All (λ s → s ∈ ds ⊎ s ∈ ex) (arefs t)) (sym defs≡) a)
