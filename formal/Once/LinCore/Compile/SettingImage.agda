-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Compile.SettingImage — plan 0.159 T4e: THE FILE THE CLI WRITES AT A CHECKED
-- SETTING IS BUILT FROM THE IMAGE THE RESOURCE CLAIMS ARE ABOUT.
--
-- The CLI writes `Driver.assemblyAt s` (through `Driver.assemblyFlags`, `Extract.Root.assembly`),
-- the print of `Driver.coreFileAt s`. Of a program whose gates pass, that file is the backend's file
-- of `Driver.settingImage s` (its cells by `--alloc`/`--inline-alloc`, its room checks, its blocks'
-- table and externs: `Compile.ImageAndFile.fileOfImage`), the image `Implementation.NoLeak`,
-- `BoundedStack` and `NoCopy` are stated over at `s`. One case per `Driver.Path`: a new path adds a
-- case here, or this module does not check.
------------------------------------------------------------------------

module Once.LinCore.Compile.SettingImage where

open import Data.Bool using (Bool; true; false)
open import Data.List using (List)
open import Data.Maybe using (Maybe; just)
open import Data.Product using (Σ; _,_)
open import Data.String using (String)
open import Data.Sum using (_⊎_; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)

open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Target.Arch using (Arch; arch-numerics; arch-gp)
open import Once.Target.Backend using (module Backend)
open import Once.Target.Backends using (backend)
open import Once.IR using (Heap)
open import Once.Parser.Module.Core using (Resolved)
open import Once.Compile using (checkModule; moduleToIR; CompiledFun)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Emit using (FileOf)
open import Once.Compile.Source using (CompiledSrc)
open import Once.CompileSrc using (srcModule; mainOf)
open import Once.CCC.Codegen.ImageExterns using (image-externs)
open import Once.LinCore.Compile.Driver
  using (Setting; module Setting; setting; vcode; coreFileAt; settingImage; settingOrder; toFileOf
        ; coreAfterᵛ; coreAtᵛ; srcsAtᵛ; mainAtᵛ)
open import Once.LinCore.Inline.Defs using (inlineDefs)
import Once.LinCore.Compile.ImageAndFile
open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Once.Target.ABI.Window using (rooms-of)

-- a function's value at an equal argument
private
  via : ∀ {A B : Set} (f : A → B) {x x′ : A} {y : B} → x ≡ x′ → f x′ ≡ y → f x ≡ y
  via f refl p = p

-- the backend's file of a setting's image, for an arch: through the file's passes (`joinV`: LitFuse, ZfJoin, proved at
-- `Apex.Arch.LitFuse`/`ZfJoin`), as `VCode.Apex.FileWrapper.file-eqᵛ` (D809: missing since they entered the file,
-- `4a676bcaa`; the externs are the image's before them)
FileFrom : (s : Setting) (arch : Arch) → (CanonicalName → ℕ) → List CompiledSrc → ∀ {T : Type} → T <: EffUU → FileOf arch
FileFrom s arch needs srcs pm =
  toFileOf arch (Once.LinCore.Compile.ImageAndFile.fileOfImage (arch-numerics arch) (rooms-of arch needs) (backend arch) (Setting.alloc s) (Setting.inlineAlloc s)
    (Once.LinCore.Compile.ImageAndFile.joinV (arch-numerics arch) (backend arch) (settingImage s (arch-numerics arch) (Backend.reg-ops (backend arch)) (arch-gp arch) srcs pm))
    (Once.LinCore.Compile.ImageAndFile.blocksAt (arch-numerics arch) (settingOrder s (arch-numerics arch) srcs) pm)
    (image-externs (settingImage s (arch-numerics arch) (Backend.reg-ops (backend arch)) (arch-gp arch) srcs pm)))

-- ★ the claim: at every checked setting, a program's file is the one built from `settingImage`
FileAtSetting : Set
FileAtSetting =
  ∀ (s : Setting) (doOpt : Bool) (arch : Arch) (needs : CanonicalName → ℕ) (m : Resolved) (c : List CompiledFun) ir (srcs : List CompiledSrc) {T : Type} (pm : T <: EffUU)
  → checkModule Heap doOpt arch m ≡ inj₂ c → moduleToIR m ≡ just ir → srcModule Heap false m ≡ inj₂ srcs → mainOf srcs ≡ just (T , pm)
  → coreFileAt s doOpt arch needs m ≡ inj₂ (FileFrom s arch needs srcs pm)

-- ★ proved, a case per path (and per allocator mode on `--vcode`, whose expansion is spelled apart;
-- D775: the slot lowering is no checked path)
file-at : FileAtSetting
file-at (setting (vcode all) a true) doOpt arch needs m c ir srcs pm ec mi es em =
  via (coreAfterᵛ arch needs a true all m) ec (via (coreAtᵛ arch needs a true all m) mi
    (via (srcsAtᵛ arch needs a true all) es (via (mainAtᵛ arch needs a true (inlineDefs all srcs)) em refl)))
file-at (setting (vcode all) a false) doOpt arch needs m c ir srcs pm ec mi es em =
  via (coreAfterᵛ arch needs a false all m) ec (via (coreAtᵛ arch needs a false all m) mi
    (via (srcsAtᵛ arch needs a false all) es (via (mainAtᵛ arch needs a false (inlineDefs all srcs)) em refl)))
