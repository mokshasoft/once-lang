-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Certified — THE SHIPPED ARTEFACT: correctness ∧ well-behavedness.
--
-- `Once.Adequacy.CorrectCompiler` is the MINIMAL, do-not-edit correctness
-- spec (soundness ⟺ completeness against the independent meaning). It is
-- intentionally kept free of "nice" engineering properties (determinism,
-- totality, error-message shape, algebraic identities): those are not part
-- of the mathematical notion of correctness and must never be smuggled into
-- `correct` (see the mandate in `Once.Adequacy`).
--
-- But we still want those properties GUARANTEED and drift-proof. This module
-- conjoins the two concerns as a single product whose inhabitant cannot be
-- constructed unless BOTH hold:
--   • `correctness` — the apex `CorrectCompiler`, on the Spec (`once-compiler`);
--   • `typechecker` — the `VerifiedTypeChecker` bundle (determinism ∧ totality
--     ∧ error-preservation ∧ frontend identities, stated over the REAL
--     `inferElab`/`checkElab`, so it cannot drift from the live elaborator).
--   • `nonvacuous` — a model of each assumption whose type is not obviously
--     inhabited (`Once.Certified.Models`, D302): the claim is not vacuous.
--   • `language` — the core's metatheory (plan 0.102 B, D276): its term model
--     is a graded category and ⟦_⟧ a functor out of it — typed substitution,
--     and `let x = u in t` ≡ `t[u/x]` for pure `u` (referential transparency).
--   • `formatter` — `once fmt` keeps the module and what it means, and is
--     canonical (D343); a tool beside the compiler, not a stage of it.
--   • `inspector` — `once elaborate`/`optimize` print the functions every
--     built file is emitted from (D352); also beside the compiler.
--   • `loader` — the imports the CLI loads are the module's `import`
--     declarations (D354).
--   • `checker` — `once check` accepts exactly the sources the Spec types as
--     a module (`_⊢ᴹ_`), libraries included (D355).
--
-- Because both fields are stated over the actual entry points, a regression in
-- either makes `once-certified` fail to type-check — the drift that let
-- `ErrorProofs` rot silently (it had lost its only consumer in the Plan 0.49
-- relational-spec pivot) can no longer happen once the build gates this module.
--
-- Room for future per-layer bundles (parser well-formedness, optimizer
-- preservation, backend refinement) as additional fields — each its own record
-- in its own layer, conjoined here, never folded into `correct`.
------------------------------------------------------------------------

-- Plan 0.63 (D089): parameterised by the DEFINITION'S identity, which keys its
-- labels. `o` is constant for a whole definition, so it belongs on the module
-- rather than on every lemma — which is what keeps the statements below
-- UNCHANGED: the emitter is imported APPLIED, so each call site reads as before.

-- D766 (plan 0.159, "Certified has no unproved parameters"): the premises left.
-- `AddrNoWrap` (each arch) and `LitFits.lit-fits` are discharged (a frame base is a
-- stack address inside the platform's address space, `RuntimeContract.in-space`: a
-- clause ADDED to the postulated platform records `<arch>-runtime`, so the trusted
-- platform contract grew by it — for the user's approval at merge;
-- a literal ends in `fromℤ`'s `norm`); `RegRange` is gone (D774: the flat machine's
-- `out-nz` checks its word).
-- D766 continued: `LitFits.tag-fits` (×3) is discharged — `Emitted` bounds a tag
-- (`em-tags`: a coproduct injection's, 0 or 1, `CCC.Machine.TagBound`), proved at
-- every image the compiler writes (through the
-- VCode's own tag fact) — and riscv64's `SlotAddrNoWrap` too: a slot
-- of a frame lies below the frame's end, which is the next frame's base or, for
-- the outermost frame, the frame base it was reserved below (a run invariant
-- of the flat machine, `FlatCore.OuterFrame`; the floor case is excluded by the
-- stack pointer sitting above the heap frontier): `InSpace.slot-range`. No
-- platform clause was added for it.
-- Nothing is owed: no parameter is left (plan 0.111).
module Once.Certified where

-- The correctness criterion and the metatheory are the Spec's (`Once/Spec`).
open import Once.Spec.Correct using (CorrectCompiler)
open import Once.Spec.Metatheory using (Metatheory)
open import Once.Compiler
       using (module ArchCorrectness)
open ArchCorrectness using (arch-correctness; core-built)
import Once.Adequacy.SpecApex as SpecApex
open import Once.Target.Arch using (Arch)
open import Once.Spec.Name using (CanonicalName)
open import Data.Nat.Base using (ℕ)
open import Once.TypeCheck.Verified using (VerifiedTypeChecker; verifiedTypeChecker)
-- Plan 0.102 phase B (D276, D304): the language's own metatheory, stated in the
-- Spec (`Once.Spec.Metatheory`), proved under `Once.Metatheory`.
open import Once.Metatheory using (metatheory)
open import Once.Certified.Models using (NonVacuous; models)
open import Once.Format.Proof using (VerifiedFormatter; verifiedFormatter)
open import Once.Inspect.Proof using (VerifiedInspector; verifiedInspector)
open import Once.Extract.Names.Proof using (VerifiedLoader; verifiedLoader)
open import Once.Adequacy.SpecCheck using (VerifiedChecker; verifiedChecker)
open import Once.Implementation
  using (NoLeak; NoCopy; BoundedStack; NoLeakAt; BoundedStackAt; NoCopyAt; Cases; module Cases)
open import Once.LinCore.Compile.Driver using (Setting; setting; vcode)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Compile.SettingImage using (FileAtSetting; file-at)
import Once.LinCore.Resources.StackBound
import Once.LinCore.VCode.Image.StackCompiled
open import Data.Product using (_,_; proj₁; proj₂)

-- The correctness theorem, on the Spec (plan 0.121, D332): the compiler's own
-- (`Compile.correctᵈ`, over its working language) carried to the Spec's source,
-- typing and behaviour by the two bridges, both proved (`SpecApex.bridges`).
-- (plan 0.111 W3, D798: at every declaration of the callees' stack words, `needs`: the compiler's room
-- checks run at them, and the claim is over the implementations whose callees keep within them)
once-compiler : (needs : Arch → CanonicalName → ℕ) → CorrectCompiler
once-compiler needs = SA.spec-compiler SA.bridges
  where
    module SA = SpecApex needs arch-correctness (core-built needs)

-- ★★ Plan 0.159 T4e (the user, 2026-12-09: "NoLeak should be stated over the entire compiler")
-- — THE RESOURCE CLAIMS OVER THE WHOLE COMPILER, TOP-DOWN. Each claim is stated at every checked
-- setting (`Implementation.NoLeak`, `BoundedStack`, `NoCopy`), so a claim is its `Cases`, one per
-- path of the driver. WHAT IS STILL OWED is this record: each field a case not yet proved. It is
-- data, not a postulate and not a premise (nothing assumes it); `resources` below gives the three
-- claims at every setting from an inhabitant, the proved claim (`bounded-stack`, every setting) discharged.
-- (The records are over the claims as parameters, instantiated below: a record whose fields are the
-- `--vcode` claims at concrete settings exhausts the heap checking its declaration, > 4.9 GB.)
-- (D776: the slot lowering is no checked path, so nothing is owed or claimed of it.)
record Owed (NL NC : Setting → Set₁) : Set₁ where
  field
    -- `--vcode` (every inlining choice and allocator setting): owed. (D762: `Frees` states each
    -- free instruction, so the chain free `--vcode` emits, D634, counts; route 2′, a plan item)
    no-leak-vcode       : ∀ all a inl → NL (setting (vcode all) a inl)
    no-copy-vcode       : ∀ all a inl → NC (setting (vcode all) a inl)

ResourceObligations : Set₁
ResourceObligations = Owed NoLeakAt NoCopyAt

-- the full target: the three claims at every setting
record Claims (NL BS NC : Set₁) : Set₁ where
  field
    no-leak       : NL
    bounded-stack : BS
    no-copy       : NC

ResourceClaims : Set₁
ResourceClaims = Claims NoLeak BoundedStack NoCopy

-- a claim at every setting from its cases (the driver's paths)
from-cases : ∀ {C : Setting → Set₁} → Cases C → ∀ s → C s
from-cases c (setting (vcode all) a inl) = Cases.vcode-cases c all a inl

record CertifiedBuild : Set₁ where
  field
    correctness : (needs : Arch → CanonicalName → ℕ) → CorrectCompiler   -- soundness + completeness (the minimal claim), at the callees' declared stack words
    typechecker : ∀ {m} → VerifiedTypeChecker {m}   -- determinism ∧ totality ∧ errors ∧ identities, at every kind context
    -- what the language promises about itself (the Spec's metatheory): the term
    -- model is a graded category, ⟦_⟧ a functor out of it — substitution of terms
    -- and of types is typed, a pure term may replace its `let`; subtyping is a
    -- partial order with unique derivations, and usage does not depend on mode
    language    : Metatheory
    -- the assumptions are satisfiable: the claim is not about an empty set (D302)
    nonvacuous  : NonVacuous
    -- `once fmt` keeps the module and what it means (D343); out of the compile path
    formatter   : VerifiedFormatter
    -- the IR `once elaborate`/`optimize` print is the IR a built file comes from (D352)
    inspector   : VerifiedInspector
    -- the imports the CLI loads are the module's `import` declarations (D354)
    loader      : VerifiedLoader
    -- `once check` accepts exactly the sources the Spec types as a module,
    -- libraries included (`Spec.Source._⊢ᴹ_`, D355)
    checker     : VerifiedChecker
    -- T4e: the file the CLI writes at every checked setting is built from the
    -- image the resource claims are about (`LinCore.Compile.SettingImage`)
    driver-image  : FileAtSetting
    -- the stack never slowly grows: at every step of every run of the emitted
    -- image the frames in use are a static function of where the run is
    -- (`Implementation.BoundedStack`, plan 0.157 D503, D515), at every checked
    -- setting of the compiler (T4e; D776: the `--vcode` settings)
    bounded-stack : BoundedStack
    -- T4e: the three resource claims at EVERY setting follow from what they still owe
    resources     : ResourceObligations → ResourceClaims

-- Plan 0.157 D503 (the user's) — THE STACK NEVER SLOWLY GROWS, PROVED (D515):
-- at every step the stack in use is exactly the active calls' frames, each a
-- static size of the point it is at. `F` is the budget of the segment the pc is
-- in (0 at an entry, which reserves), and every flat instruction keeps the frames
-- at `F` or halts (`LinCore.Resources.StackBound`); the emitted image has segments: jumps
-- stay in their block, nothing falls into an entry, no frame moves
-- PROVED by D515's route (plan 0.159 T4e): the image is the
-- start and main's body, then each function under its entry, one static frame per function
-- (`VCode.Compile.Emit.frOf`); nothing inside a function opens a frame, and whatever a function's code
-- names is its own label (its names apart from every other function's, its targets checked), so the
-- room-checked image has segments (`LinCore.VCode.Image.StackSegments`, for any main and functions)
-- and every flat instruction keeps the frames (`LinCore.Resources.StackBound`, unchanged). At the
-- image the compiler emits (`LinCore.VCode.Image.StackCompiled`: the image equation, O1–O3 and the
-- names apart of the `--vcode` proof). The image depends on neither allocator flag (they act below
-- the claim's events), so one proof per inlining choice covers each of its settings.
-- (D916) the proof's frames are the claim's: drop the proof's "a pushed word is never at an opener"
frames-claim : ∀ {FS : FrameSemantics} {prog p rs ns ms} → Once.LinCore.Resources.StackBound.Frames {FS} prog p rs ns ms
             → Once.Implementation.Run.CallStack FS prog (Once.LinCore.Resources.StackBound.F {FS} prog) p rs ns ms
frames-claim (Once.LinCore.Resources.StackBound.fr-outer e)      = Once.Implementation.Run.st-outer e
frames-claim (Once.LinCore.Resources.StackBound.fr-pushed _ o f) = Once.Implementation.Run.st-pushed o (frames-claim f)
frames-claim (Once.LinCore.Resources.StackBound.fr-called e f)   = Once.Implementation.Run.st-called e (frames-claim f)

once-bounded-stack-vcode : ∀ all a inl → BoundedStackAt (setting (vcode all) a inl)
once-bounded-stack-vcode all a inl FS io m srcs _ pm _ =
  Once.LinCore.Resources.StackBound.F {FS} SV.P ,
  λ fs₀ el z k h →
    frames-claim (SV.bounded fs₀ (proj₁ el) z (proj₁ (proj₂ (proj₂ (proj₂ el)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ el))))) k h)
  where module SV = Once.LinCore.VCode.Image.StackCompiled.At FS io all a inl srcs pm

-- ★ BOUNDED STACK AT EVERY SETTING: its cases, one per path of the driver
once-bounded-stack : BoundedStack
once-bounded-stack = from-cases {C = BoundedStackAt} (record { vcode-cases = once-bounded-stack-vcode })

-- T4e: the target from the obligations, the bounded stack discharged by its proof
once-resources : ResourceObligations → ResourceClaims
once-resources o = record
  { no-leak       = from-cases {C = NoLeakAt} (record { vcode-cases = Owed.no-leak-vcode o })
  ; bounded-stack = once-bounded-stack
  ; no-copy       = from-cases {C = NoCopyAt} (record { vcode-cases = Owed.no-copy-vcode o })
  }

-- plan 0.135 S5 — UNCONDITIONAL AGAIN, AND NOT VACUOUS ON THIS ACCOUNT.
--
-- From plan 0.91 to here it took the three block-table coherence hypotheses
-- (one per target), and D360 showed their type EMPTY: the apex was vacuous a
-- second way. Plan 0.135 made the value relation say what a closure or a ν
-- DOES (`ValidAtWF` as a function on the type), so `apply`/`Out` read a
-- callee's run off the value and `curry`/`Ana`/`in-ν` prove it; and the
-- program's functions are discharged along the table (`FlatFromObs.block-runs`).
-- What the machine-correctness layer still assumes is listed in
-- `Once.Postulates`; `cata-correct` is proved for every cata (plan 0.135
-- cata M1/M4: `strat-const` by `CataConst`, the loop strategy `strat-branching`
-- by `CataBr.Branching`; `IRObsCorrect.Cata`).
once-certified : CertifiedBuild
once-certified = record
  { correctness = once-compiler
  ; typechecker = verifiedTypeChecker
  ; language    = metatheory
  ; nonvacuous  = models
  ; formatter   = verifiedFormatter
  ; inspector   = verifiedInspector
  ; loader      = verifiedLoader
  ; checker     = verifiedChecker
  ; driver-image  = file-at
  ; bounded-stack = once-bounded-stack
  ; resources     = once-resources
  }

-- Plan 0.123 B.0 — THE SECOND CLAIM, STATED AND OWED: the compiler emits no
-- code that leaks (`Once.Implementation.NoLeak`: every allocation of every run of
-- every linked program image is freed exactly once; a run that stops in an
-- operation into `Void` is exempt).
--
-- It is a named statement here, not a hypothesis of `once-certified`, and not
-- yet a field of `CertifiedBuild`: as a premise it would make `once-certified`
-- vacuous, the D213 lesson, and `nonvacuous` could not model it. T4e: it is
-- stated at every checked setting, its cases owed (`ResourceObligations.no-leak-vcode`;
-- D776: no slot case). When they are proved, its proof becomes a field of
-- `CertifiedBuild` beside `correctness`.
once-no-leak : Set₁
once-no-leak = NoLeak

-- `NoCopy`, STATED AND OWED (D502): in a program `once check` gives no "not linear (a copy here)" warning, no step of
-- the run enters the code that copies a value with cells. NOT PROVED: no theorem says that no warning means no copy. The
-- earlier lowering's proof went with it (plan 0.159 T4b). A named statement, not a premise, as `once-no-leak`, at every
-- checked setting (`ResourceObligations.no-copy-vcode`); its proof comes after plan 0.159 is merged.
once-no-copy : Set₁
once-no-copy = NoCopy
