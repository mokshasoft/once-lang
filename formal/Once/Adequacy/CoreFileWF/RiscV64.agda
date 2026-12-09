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
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
open import Data.Maybe using (just; nothing)
open import Data.List.Relation.Unary.AllPairs using ([])
open import Data.Nat using (ℕ; s≤s; z≤n)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Data.String using (String)
open import Data.Sum using (_⊎_)
open import Data.Unit using (tt)
open import Data.Bool using (true; false)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Codegen.ImageSymbols using (adefs; arefs; entry-symbol)
open import Once.CCC.Label using (e-thunk; e-fn)
open import Once.CCC.Codegen.ImageExterns using (image-externs; ext-syms; ext-sym; ext-at; Defs; ImageWF)
open import Once.Target.AsmSymbol using (AsmSym)
open import Once.Target.SymbolValid using (once-symbol-path-asm)
open import Once.Target.Backend using (file-table)
open import Once.Arith.Machine.IR using (ArithBlock)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; blockV; primV; ffiV; callsV; emitsV; haltsV; module SigOpInfo)
open import Once.CCC.Machine.SMCore
import Once.Compile.Emit as C
open import Once.Adequacy.ImageValid using (adefs-asm; block-syms-asm; entry-asm)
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
        → F.AsmWF (F.mkImage (proj₂ (L.compile-trace-cnt C.entry-owner 0 (instr-ctrl (c-start b rsv) ∷ t″))) (just 0) (file-table A.block-payload bs) ex)
core-wf b rsv t″ bs ex (u , r , ev) = record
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
    refs≡ : F.refs (F.Image.code G) ≡ arefs t
    refs≡ = trans (cong F.refs code≡) (refs-lower t)
    subst₂′ : All (λ s → s ∈ Defs t bs ⊎ s ∈ ex) (arefs t) → All (λ s → s ∈ F.defs G ⊎ s ∈ ex) (F.refs (F.Image.code G))
    subst₂′ a = subst (λ rs → All (λ s → s ∈ F.defs G ⊎ s ∈ ex) rs) (sym refs≡)
                  (subst (λ ds → All (λ s → s ∈ ds ⊎ s ∈ ex) (arefs t)) (sym defs≡) a)
