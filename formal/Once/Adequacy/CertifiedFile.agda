-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.CertifiedFile — THE FILE THE THEOREM IS ABOUT, one
-- definition for the trace theorem (`Adequacy.Compile`), the inspector's
-- (`Inspect.Proof`) and the `--vcode` proof (`Adequacy.VCodeCorrect`):
-- the setting certified, and what the `--vcode` driver writes of a module.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

module Once.Adequacy.CertifiedFile where

open import Data.Bool.Base using (Bool; false)
open import Data.List.Base using (List)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _,_)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Sum.Properties using (inj₂-injective)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.IR using (Heap)
open import Once.Parser.Module.Core using (Resolved; module Resolved)
open import Once.Target.Arch using (Arch; arch-numerics; arch-gp)
open import Once.Target.Backend using (module Backend)
open import Once.Target.Backends using (backend)
open import Once.Compile using (checkModule; moduleToIR; CompiledFun)
open import Once.Compile.Emit using (FileOf)
open import Once.CCC.Codegen.AllocExpandClasses using (Alloc; alloc-slab)
open import Once.Denotation.Admissible using (AdmissibleM)
open import Once.Adequacy.MainBuilds using (main⇒built)
open import Once.Adequacy.ImageUnique using (table-names-distinct)
open import Once.LinCore.Compile.Driver
  using (Setting; setting; vcode; coreFileAt; coreAfterᵛ; coreAtᵛ; srcsAtᵛ; mainAtᵛ; fileOfᵛ; toFileOf)
open import Once.LinCore.Inline.Defs using (inlineDefs)
open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Once.Target.ABI.Window using (rooms-of)
open import Once.CompileSrc using (srcModule)
open import Once.Compile.Source using (CompiledSrc)
import Once.IR
import Once.IRTy
import Once.LinCore.Bridge.Program.Linked

-- THE CERTIFIED SETTING (the user, 2026-12-11): the theorem is about the `--vcode` file (single uses
-- inlined, the slab allocator, called), at what the driver writes for it (`Driver.coreFileAt`). Was the
-- slot lowering's (`coreFileOf`), which stays in the tree until plan 0.159 T5 and is no longer certified.
certified : Setting
certified = setting (vcode false) alloc-slab false

------------------------------------------------------------------------
-- WHAT THE `--vcode` DRIVER WRITES
------------------------------------------------------------------------

-- the compiler's file comes after master's gates passed
gatedᵛ : ∀ (arch : Arch) (needs : CanonicalName → ℕ) (doOpt all : Bool) (a : Alloc) (inl : Bool) (m : Resolved) {F}
       → coreAfterᵛ arch needs a inl all m (checkModule Heap doOpt arch m) ≡ inj₂ F
       → Σ (List CompiledFun) λ c → checkModule Heap doOpt arch m ≡ inj₂ c
gatedᵛ arch needs doOpt all a inl m {F} e = go (checkModule Heap doOpt arch m) refl
  where
    go : ∀ X → checkModule Heap doOpt arch m ≡ X → Σ (List CompiledFun) λ c → checkModule Heap doOpt arch m ≡ inj₂ c
    go (inj₁ e′) x = case trans (sym e) (cong (coreAfterᵛ arch needs a inl all m) x) of λ ()
    go (inj₂ c)  x = c , x

-- ★ a library's file is the empty one (D467)
libᵛ : ∀ (arch : Arch) (needs : CanonicalName → ℕ) (a : Alloc) (inl all : Bool) (m : Resolved) → moduleToIR m ≡ nothing → ∀ c
     → coreAfterᵛ arch needs a inl all m (inj₂ c) ≡ inj₂ (toFileOf arch (Backend.empty (backend arch)))
libᵛ arch needs a inl all m mi c = subst (λ r → coreAtᵛ arch needs a inl all m r ≡ inj₂ (toFileOf arch (Backend.empty (backend arch)))) (sym mi) refl

-- ★ a program's file: the register lowering's of its inlined sources, at their main
module ProgV (arch : Arch) (needs : CanonicalName → ℕ) (a : Alloc) (inl all : Bool) (m : Resolved) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
             (mi : moduleToIR m ≡ just ir) where
  module EPm = Once.LinCore.Bridge.Program.Linked.ExprProgram
                 (Once.LinCore.Bridge.Program.Linked.expr-program (arch-numerics arch) m ir mi (table-names-distinct m))

  newF : FileOf arch
  newF = toFileOf arch (fileOfᵛ (rooms-of arch needs) (backend arch) a inl (arch-numerics arch) (arch-gp arch) (inlineDefs all EPm.srcs) EPm.mpm)

  prog : ∀ c → coreAfterᵛ arch needs a inl all m (inj₂ c) ≡ inj₂ newF
  prog c =
    subst (λ r → coreAtᵛ arch needs a inl all m r ≡ inj₂ newF) (sym mi)
      (subst (λ r → srcsAtᵛ arch needs a inl all r ≡ inj₂ newF) (sym EPm.src-eq)
        (subst (λ r → mainAtᵛ arch needs a inl (inlineDefs all EPm.srcs) r ≡ inj₂ newF) (sym EPm.main-eq) refl))

  -- ★ the compiler's `--vcode` file of a program is it
  core-is : ∀ doOpt F → coreAfterᵛ arch needs a inl all m (checkModule Heap doOpt arch m) ≡ inj₂ F → F ≡ newF
  core-is doOpt F e =
    let (c , x) = gatedᵛ arch needs doOpt all a inl m e
    in inj₂-injective (trans (sym e) (trans (cong (coreAfterᵛ arch needs a inl all m) x) (prog c)))

-- ★ what the driver writes of a program is what it writes of the program's sources (stated through the
-- driver, `srcsAtᵛ`: naming the image itself would have Agda unfold it, > 2.7 GB, D700)
WrittenFrom : (arch : Arch) → (CanonicalName → ℕ) → List CompiledSrc → FileOf arch → Set
WrittenFrom arch needs srcs F = srcsAtᵛ arch needs alloc-slab false false (inj₂ srcs) ≡ inj₂ F

certified-from : ∀ (arch : Arch) (needs : CanonicalName → ℕ) (doOpt : Bool) (m : Resolved) (F : FileOf arch) → coreFileAt certified doOpt arch needs m ≡ inj₂ F
               → ∀ (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit) → moduleToIR m ≡ just ir
               → Σ (List CompiledSrc) λ srcs → Σ (srcModule Heap false m ≡ inj₂ srcs) λ _ → WrittenFrom arch needs srcs F
certified-from arch needs doOpt m F e ir mi = go (srcModule Heap false m) refl
  where
    written : srcsAtᵛ arch needs alloc-slab false false (srcModule Heap false m) ≡ inj₂ F
    written =
      let (c , x) = gatedᵛ arch needs doOpt false alloc-slab false m e
      in trans (sym (trans (cong (coreAfterᵛ arch needs alloc-slab false false m) x)
                           (cong (coreAtᵛ arch needs alloc-slab false false m) mi))) e
    go : ∀ X → srcModule Heap false m ≡ X
       → Σ (List CompiledSrc) λ srcs → Σ (srcModule Heap false m ≡ inj₂ srcs) λ _ → WrittenFrom arch needs srcs F
    go (inj₁ er)   x = case trans (sym (cong (srcsAtᵛ arch needs alloc-slab false false) x)) written of λ ()
    go (inj₂ srcs) x = srcs , x , trans (sym (cong (srcsAtᵛ arch needs alloc-slab false false) x)) written

-- ★ a module with a compilable `main` Builds: master's gates pass it (`main⇒built`)
certified-built : ∀ (arch : Arch) (needs : CanonicalName → ℕ) (doOpt : Bool) (m : Resolved) (ir : Once.IR.IR Once.IRTy.Unit Once.IRTy.Unit)
                → AdmissibleM arch (Resolved.rmodule m) → moduleToIR m ≡ just ir
                → Σ (FileOf arch) λ F → coreFileAt certified doOpt arch needs m ≡ inj₂ F
certified-built arch needs doOpt m ir adm mi =
  let (c , e) = main⇒built arch doOpt m ir adm mi
  in ProgV.newF arch needs alloc-slab false false m ir mi
     , trans (cong (coreAfterᵛ arch needs alloc-slab false false m) e) (ProgV.prog arch needs alloc-slab false false m ir mi c)
