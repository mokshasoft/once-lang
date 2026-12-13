-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Extract.Root — what the CLI runs, and nothing else: the root of the
-- MAlonzo extraction (`make malonzo`).
--
-- The CLI calls exactly the fields of `runs` (below): the front end, the
-- compiler, and the tools beside it — `Once.Inspect` (parse, check, elaborate,
-- optimize), `Once.Measure` (stats), `Once.Format` (fmt) — each through its own
-- Haskell bridge. The correctness theorem about these functions
-- (`Once.Certified`) and its proofs are not extracted: they are not run.
------------------------------------------------------------------------

module Once.Extract.Root where

open import Data.Bool using (Bool)
open import Data.List using (List)
open import Data.Maybe using (Maybe)
open import Data.Product using (_×_)
open import Data.String using (String)
open import Data.Sum using (_⊎_)
open import Data.Unit using (⊤)

open import Once.Target.Arch using (Arch)
open import Once.IR using (IR)
open import Once.IRTy using (⌊_⌋)
open import Once.Spec.Type using (Unit)
open import Once.Spec.Surface.Syntax using (Module)
open import Once.Parser.Module.Core using (Resolved)
open import Once.Parser.Module.Resolve using (ModuleMap)
import Once.CCC.Codegen.AllocExpandClasses
import Once.Target.ABI.Window
open import Data.Nat.Base using (ℕ)
import Once.Compile as Compile
import Once.Parser as Parser
import Once.Parser.Module.Resolve as Resolve
import Once.Warnings as Warnings
import Once.Extract.Names as Names
import Once.Format as Format
import Once.Inspect as Inspect
import Once.Measure as Measure
import Once.LinCore.Compile.Driver as Emit

-- The datatypes the Haskell side builds or reads directly (the arith IR the
-- test evaluator walks, the IR and type modules' constructors).
import Once.IR
import Once.Type
import Once.Arith.IR
import Once.Arith.Type

------------------------------------------------------------------------
-- WHAT RUNS (D353): every function the Haskell side calls, and nothing
-- else. The bridges (`Once.Compile.Bridge`, `Once.Inspect.Bridge`,
-- `Once.Measure.Bridge`, `Once.Format.Bridge`) call through these fields, so a
-- function the CLI runs is a field here; `run-ast-dumps.sh` dumps from `runs`
-- beside `Once.Certified.once-certified` and reports what runs unproved.
------------------------------------------------------------------------

record Runs : Set₁ where
  field
    -- the front end the tools share
    parse-source    : String → String ⊎ Module
    module-imports  : Module → List (List String × Maybe String)
    import-path     : (List String × Maybe String) → List String
    import-alias    : (List String × Maybe String) → Maybe String
    -- a program's `main`, or `nothing` for a library: the case the apex's
    -- `compile` splits on (`Adequacy.Compile.compile-mir`), so `build` links an
    -- executable exactly when the theorem says there are bytes to run
    main-ir         : Resolved → Maybe (IR ⌊ Unit {0} ⌋ ⌊ Unit {0} ⌋)
    resolve-imports : ModuleMap → Module → String ⊎ Resolved
    warnings        : Arch → String → Resolved → List String
    -- the compiler (`once build`)
    -- (T4e: the driver's dispatch from the flags `--vcode`, `--unchecked`, `--inline`, `--alloc`,
    -- `--inline-alloc` and the optimizer's, `Driver.assemblyFlags`: the only assembly the CLI runs, so
    -- every file it writes is a checked setting's, which the resource claims cover, or `--unchecked`'s)
    -- (plan 0.111 W3, D797: at the callees' declared words, the linked stub files' `#once stack` lines, read by the CLI)
    assembly        : Bool → Bool → Bool → Once.CCC.Codegen.AllocExpandClasses.Alloc → Bool → Bool → Arch → List (List String × ℕ) → Resolved → String ⊎ String
    -- the tools beside it (D352)
    signatures      : Resolved → String ⊎ String
    check           : Resolved → String ⊎ ⊤
    dump-ir         : Bool → Resolved → String ⊎ String
    stats           : Bool → Arch → Resolved → String ⊎ String
    format          : String → String ⊎ String
    -- plan 0.159 T1: the `--vcode` path's linear core printed (`--dump-core`; a debug print)
    dump-core-vcode : Bool → Bool → Arch → Resolved → String ⊎ String
    -- plan 0.159 T3b S2 (D768): the `--vcode` image's decided fold blocks (`--report`, `Driver.reportᵛ`)
    report-vcode    : Bool → Bool → Arch → Resolved → String ⊎ String
    -- plan 0.146 B1.7 (D463): the linear core's image, beside master's until its apex is the top

runs : Runs
runs = record
  { parse-source    = Parser.parseStrict
  ; module-imports  = Names.module-imports
  ; import-path     = Names.import-path
  ; import-alias    = Names.import-alias
  ; main-ir         = Compile.moduleToIR
  ; resolve-imports = Resolve.resolveImports
  ; warnings        = Warnings.warningsFor
  ; assembly        = λ sl u all a inl doOpt arch ls → Emit.assemblyFlags sl u all a inl doOpt arch (Once.Target.ABI.Window.needs-of ls)
  ; signatures      = Inspect.signatures
  ; check           = Inspect.check
  ; dump-ir         = Inspect.dumpIR
  ; stats           = Measure.statsOf
  ; format          = Format.formatSource
  ; dump-core-vcode = Emit.dumpCoreᵛ
  ; report-vcode    = Emit.reportᵛ
  }
