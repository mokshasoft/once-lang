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


import Once.Adequacy.ArchCorrectness.X86-64.ResourceBounds as RB
import Once.Adequacy.ArchCorrectness.RiscV64.ResourceBounds as RBr
import Once.Adequacy.ArchCorrectness.X86-32.ResourceBounds as RB32

-- Plan 0.107: the entry unit's owner is the EMITTER's (`Once.Compile.entry-owner`),
-- not a parameter — the theorem is about the program actually emitted.
open import Once.Compile.Emit using (entry-owner)

-- D765 (plan 0.159, "Certified has no unproved parameters"): the premises left.
-- `AddrNoWrap` (each arch) and `LitFits.lit-fits` are discharged (a frame base is a
-- stack address inside the platform's address space, `RuntimeContract.in-space`: a
-- clause ADDED to the postulated platform records `<arch>-runtime`, so the trusted
-- platform contract grew by it — for the user's approval at merge;
-- a literal ends in `fromℤ`'s `norm`); `RegRange` was REFUTABLE as stated (every
-- register of every related state, `…RegRangeRefuted`, imported below) and is
-- restated as the one value fact the engine reads, the `out-nz` word at its site
-- (its proof: the flat run's word invariant, the external step plan 0.111 S3's).
-- D765 continued: `LitFits.tag-fits` (×3) is discharged — `Emitted` bounds a tag
-- (`em-tags`: a coproduct injection's, 0 or 1, `CCC.Machine.TagBound`), proved at
-- every image the compiler writes (slot path, outlined, expanded, `--vcode`
-- through the VCode's own tag fact) — and riscv64's `SlotAddrNoWrap` too: a slot
-- of a frame lies below the frame's end, which is the next frame's base or, for
-- the outermost frame, the frame base it was reserved below (a run invariant
-- of the flat machine, `FlatCore.OuterFrame`; the floor case is excluded by the
-- stack pointer sitting above the heap frontier): `InSpace.slot-range`. No
-- platform clause was added for it.
-- Still owed: `RegRange` (×3), the `out-nz` word (plan 0.111 S3).
module Once.Certified
  (x86-64-reg-range : ∀ ι → RB.RegRange entry-owner ι)
  -- Plan 0.65: riscv64's, threaded the same way (D087). They could not
  -- be stated until riscv64 had a correspondence to condition them on; now
  -- they are, the apex constrains their shape instead of G2 inventing it.
  (riscv64-reg-range : ∀ ι → RBr.RegRange entry-owner ι)
  -- …and x86-32's (plan 0.66 X3): the arch had none while its simulation
  -- was a whole-cloth postulate, which is precisely what a deleted apex
  -- postulate makes visible — the resources a running program needs.
  (x86-32-reg-range : ∀ ι → RB32.RegRange entry-owner ι) where

-- D765: why the old `RegRange` (every register) went — its refutation, per arch
import Once.Adequacy.ArchCorrectness.X86-64.RegRangeRefuted
import Once.Adequacy.ArchCorrectness.X86-32.RegRangeRefuted
import Once.Adequacy.ArchCorrectness.RiscV64.RegRangeRefuted

-- The correctness criterion and the metatheory are the Spec's (`Once/Spec`).
open import Once.Spec.Correct using (CorrectCompiler)
open import Once.Spec.Metatheory using (Metatheory)
open import Once.Compiler
       x86-64-reg-range riscv64-reg-range x86-32-reg-range
       using (module ArchCorrectness)
open ArchCorrectness using (arch-correctness; core-built)
import Once.Adequacy.SpecApex as SpecApex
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
open import Once.LinCore.Compile.Driver using (Setting; setting; slot; vcode)
open import Once.LinCore.Compile.SettingImage using (FileAtSetting; file-at)
import Once.LinCore.StackApex
import Once.LinCore.Resources.StackBound
import Once.LinCore.VCode.Image.StackCompiled
open import Data.Product using (_,_; proj₁; proj₂)

-- The correctness theorem, on the Spec (plan 0.121, D332): the compiler's own
-- (`Compile.correctᵈ`, over its working language) carried to the Spec's source,
-- typing and behaviour by the two bridges, both proved (`SpecApex.bridges`).
once-compiler : CorrectCompiler
once-compiler = SA.spec-compiler SA.bridges
  where
    module SA = SpecApex arch-correctness core-built

-- ★★ Plan 0.159 T4e (the user, 2026-12-09: "NoLeak should be stated over the entire compiler")
-- — THE RESOURCE CLAIMS OVER THE WHOLE COMPILER, TOP-DOWN. Each claim is stated at every checked
-- setting (`Implementation.NoLeak`, `BoundedStack`, `NoCopy`), so a claim is its `Cases`, one per
-- path of the driver. WHAT IS STILL OWED is this record: each field a case not yet proved. It is
-- data, not a postulate and not a premise (nothing assumes it); `resources` below gives the three
-- claims at every setting from an inhabitant, the proved claim (`bounded-stack`, every setting) discharged.
-- (The records are over the claims as parameters, instantiated below: a record whose fields are the
-- `--vcode` claims at concrete settings exhausts the heap checking its declaration, > 4.9 GB.)
record Owed (NL NC : Setting → Set₁) : Set₁ where
  field
    -- the slot path: stated, owed (plan 0.123 B.0; the image level of `NoCopy` is proved, D501)
    no-leak-slot        : ∀ a inl → NL (setting slot a inl)
    no-copy-slot        : ∀ a inl → NC (setting slot a inl)
    -- `--vcode` (every inlining choice and allocator setting): owed. (D761: `Frees` states each
    -- free instruction, so the chain free `--vcode` emits, D633, counts; route 2′, a plan item)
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
from-cases c (setting slot a inl)      = Cases.slot-cases c a inl
from-cases c (setting (vcode all) a inl) = Cases.vcode-cases c all a inl

record CertifiedBuild : Set₁ where
  field
    correctness : CorrectCompiler       -- soundness + completeness (the minimal claim)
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
    -- (`Implementation.BoundedStack`, plan 0.157 D502, D514), at every setting of
    -- the compiler (T4e: the slot path's and `--vcode`'s)
    bounded-stack : BoundedStack
    -- T4e: the three resource claims at EVERY setting follow from what they still owe
    resources     : ResourceObligations → ResourceClaims

-- Plan 0.157 D502 (the user's) — THE STACK NEVER SLOWLY GROWS, PROVED (D514):
-- at every step the stack in use is exactly the active calls' frames, each a
-- static size of the point it is at. `F` is the budget of the segment the pc is
-- in (0 at an entry, which reserves), and every flat instruction keeps the frames
-- at `F` or halts (`LinCore.Resources.StackBound`); the emitted image has segments: jumps
-- stay in their block, nothing falls into an entry, no frame moves
-- (`LinCore.StackImage`, across the room checks: `LinCore.StackTag`).
-- T4e: on the slot path the image does not depend on the allocator's flags (they act below
-- the claim's events), so one proof covers each of its settings.
once-bounded-stack-slot : ∀ a inl → BoundedStackAt (setting slot a inl)
once-bounded-stack-slot a inl FS io m srcs _ pm _ =
  Once.LinCore.Resources.StackBound.F {FS} SA.P ,
  λ fs₀ el z k h →
    let I = SA.bounded fs₀ (proj₁ el) z (proj₁ (proj₂ (proj₂ (proj₂ el)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ el))))) k h
    in record { current = Once.LinCore.Resources.StackBound.Inv.cur I ; saved = Once.LinCore.Resources.StackBound.Inv.svd I }
  where module SA = Once.LinCore.StackApex.At FS srcs pm

-- Plan 0.159 T4e — THE SAME ON `--vcode`, PROVED by D514's route: the register path's image is the
-- start and main's body, then each function under its entry, one static frame per function
-- (`VCode.Compile.Emit.frOf`); nothing inside a function opens a frame, and whatever a function's code
-- names is its own label (its names apart from every other function's, its targets checked), so the
-- room-checked image has segments (`LinCore.VCode.Image.StackSegments`, for any main and functions)
-- and every flat instruction keeps the frames (`LinCore.Resources.StackBound`, unchanged). At the
-- image the compiler emits (`LinCore.VCode.Image.StackCompiled`: the image equation, O1–O3 and the
-- names apart of the `--vcode` proof). The image depends on neither allocator flag (they act below
-- the claim's events), so one proof per inlining choice covers each of its settings.
once-bounded-stack-vcode : ∀ all a inl → BoundedStackAt (setting (vcode all) a inl)
once-bounded-stack-vcode all a inl FS io m srcs _ pm _ =
  Once.LinCore.Resources.StackBound.F {FS} SV.P ,
  λ fs₀ el z k h →
    let I = SV.bounded fs₀ (proj₁ el) z (proj₁ (proj₂ (proj₂ (proj₂ el)))) (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ el))))) k h
    in record { current = Once.LinCore.Resources.StackBound.Inv.cur I ; saved = Once.LinCore.Resources.StackBound.Inv.svd I }
  where module SV = Once.LinCore.VCode.Image.StackCompiled.At FS io all a inl srcs pm

-- ★ BOUNDED STACK AT EVERY SETTING: its cases, one per path of the driver
once-bounded-stack : BoundedStack
once-bounded-stack = from-cases {C = BoundedStackAt} (record { slot-cases = once-bounded-stack-slot ; vcode-cases = once-bounded-stack-vcode })

-- T4e: the target from the obligations, the bounded stack discharged by its proof
once-resources : ResourceObligations → ResourceClaims
once-resources o = record
  { no-leak       = from-cases {C = NoLeakAt} (record { slot-cases = Owed.no-leak-slot o ; vcode-cases = Owed.no-leak-vcode o })
  ; bounded-stack = once-bounded-stack
  ; no-copy       = from-cases {C = NoCopyAt} (record { slot-cases = Owed.no-copy-slot o ; vcode-cases = Owed.no-copy-vcode o })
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
-- stated at every setting, its cases owed (`ResourceObligations.no-leak-slot`,
-- `no-leak-vcode`). When they are proved, its proof becomes a field of
-- `CertifiedBuild` beside `correctness`.
once-no-leak : Set₁
once-no-leak = NoLeak

-- Plan 0.157 S2 steps 3–4 (D6, D500, D501) — `NoCopy` UP TO THE WORD LAYER,
-- PROVED: a program `once check` gives no "not linear (a copy here)" warning has
-- a core table and a `main` that name no copy of cells (`LinCore.NoCopyCore`,
-- by `LinCore.LinearCF.linear-cf` clause for clause the bridge), and along any
-- run of its image no step calls a copy at a type with cells or copies a closure
-- or a ν (`LinCore.NoCopyImage`, by `LinCore.CopyRun`'s invariant). Owed: the
-- flat run's form, `Implementation.NoCopy` beside `NoLeak` (D501 route (3),
-- plan 0.157 S2 step 8): a named statement, not a premise, as `once-no-leak`;
-- T4e: at every setting, its cases owed (`ResourceObligations.no-copy-slot`,
-- `no-copy-vcode`).
import Once.LinCore.NoCopyImage

once-no-copy : Set₁
once-no-copy = NoCopy

-- Plan 0.159 R1–R4 (D524) — THE REGISTER LOWERING, UNDER CONSTRUCTION: its layers
-- are checked with the artefact on every run until R5 gives `LinCore.Apex.Lowered`
-- from them and the apex switches to it (code over named words: `LinCore.VCode.Syntax`;
-- the image to it, plumbing as renaming: `LinCore.VCode.Compile.Lower`).
import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Compile.Lower
import Once.LinCore.VCode.Compile.Alloc
-- RT (D536): the layers' contracts (`VLowered`, `EmitSim`) and their joint into `Lowered`
import Once.LinCore.VCode.Layers
-- R4 (D540): the emission's simulation from a step simulation (`EmitStep.emitSim`)
import Once.LinCore.VCode.Emit.StepSimulation
-- R4 (f) (D542): the flat reader and the sigop step are local
import Once.LinCore.Machine.ReadLocal
-- R4 (d) (D543): the names in their locations, a definition's step on the walk
import Once.LinCore.VCode.Emit.Names
-- R4 (g) (D544): a straight-line stretch of the image runs as its instructions say
import Once.LinCore.VCode.Emit.Straight
-- R4 (a)+(g) spike (D545): the memory relation, and `vlit`'s step against its code
import Once.LinCore.VCode.Emit.Lit
-- R4 (g) (D546): `vmov`'s step against its code (four copies, or none at one location)
-- R4 (g) (D547): what a straight-line step leaves (shared), and the constants' steps
import Once.LinCore.VCode.Emit.StraightPost
import Once.LinCore.VCode.Emit.Mov
import Once.LinCore.VCode.Emit.Into
-- R4 (g) (D548): an `Output` instruction then `put d` (`valloc`)
import Once.LinCore.VCode.Emit.Output
-- R4 (D549): the straight-line step's joint — the relation in one frame, the VCode step against its code's flat run
import Once.LinCore.VCode.Emit.Joint
-- R4 (e)+(g) (D551): no name holds a stack pointer; a fault stops both alike; `vld`'s step
import Once.LinCore.VCode.Emit.Stop
import Once.LinCore.VCode.Emit.Load
-- R4 (g) (D553): `vst`'s step — the same heap write, or both stopped
import Once.LinCore.VCode.Emit.Store
-- R4 (g) (D554): `into d` of a load both machines see alike; `vaddr`'s step
import Once.LinCore.VCode.Emit.LoadSameWord
import Once.LinCore.VCode.Emit.Addr
-- R4 (g) (D555): `vfree` and `vnz` steps
import Once.LinCore.VCode.Emit.Free
import Once.LinCore.VCode.Emit.Nz
-- R4 (g) (D560): the buffer — `toSlot`/`toBuf` against `bufIn`, related and agreeing on its window
import Once.LinCore.VCode.Emit.Buffer
-- R4 (g) (D562): vop's middle — the arguments, the sigop on both machines, a structured answer's window
import Once.LinCore.VCode.Emit.Op
-- Plan 0.159 R4 (g) D565: a vop step end to end (`vop-step`), and in the joint (`joint-vop`).
import Once.LinCore.VCode.Emit.Vop
-- Plan 0.159 R4 (g) D566: a jump — the parallel move through the buffer (`par`), and in the joint (`joint-jmp`).
import Once.LinCore.VCode.Emit.Jump
-- Plan 0.159 R4 (g) D567: a branch on a tag word — the tag read where the flat branch reads it (`tag-in`), in the joint (`joint-brt`).
import Once.LinCore.VCode.Emit.Branch
-- Plan 0.159 R4 (g) D569: a straight flat step keeps every frame but the current one, its pointer store or sigop answer in it or off the stack.
import Once.LinCore.VCode.Emit.Frames
-- Plan 0.159 R4 (g) D572: the suspended callers (SavedAt, Chain, Frames), kept by a body's straight run.
import Once.LinCore.VCode.Emit.SuspendedCallers
-- Plan 0.159 R4 (g) D573: ret in the joint — the results through the caller's area, the frame left, the caller's Run and its frames.
import Once.LinCore.VCode.Emit.Return
-- Plan 0.159 R4 (g) D574: vcall in the joint — the arguments out, the call, the callee's entry and parameters in; the callee's Run and the caller suspended (SavedAt, Frames one deeper). D575: vcallc (a closure's call) too, over the shared call-tail/enter-core.
import Once.LinCore.VCode.Emit.Enter
-- Plan 0.159 R4 (g) D576: the joints assembled, part 1 — a straight trace keeps the suspended frames (frames-run); most instructions' code by its forms (SynI, syn-free, syn-freeB).
-- Plan 0.159 R4 (g) D577: the relation (Live: FunP, Run, Frames, frame; Rel = Live ⊎ Stop) and a straight step of the forms related through its joint (step-syn, gets-total, def-use).
-- Plan 0.159 R4 (g) D578: vnz (frames-nz: out-nz keeps the frames, faulting or not; step-vnz) and vst (StoreOk.vst-both: a store through a name's word keeps the other frames and slot B; AssembleSt.step-vst) in the relation.
-- Plan 0.159 R4 (g) D579: vop in the relation (EmitFrames: a sigop's Ok/OkB only when its answer is in memory; VopOk.core: arguments below B, the answer at the buffer's slot a, a + tsize ≤ B; AssembleOp.step-vop) — every straight step related.
-- Plan 0.159 R4 (g) D580: jmp and brt in the relation (AssembleJmp.step-jmp; EmitBranch.Kept: joint-brt returns any property a straight free run, a pc move and a fault keep; AssembleBrt.step-brt with the frames as that property).
-- Plan 0.159 R4 (g) D581: leave, ret and the calls in the relation (FunP.fbfr; step-leave, AssembleRet.step-ret, AssembleCall.step-vcall/step-vcallc) — every VCode step related.
import Once.LinCore.VCode.Emit.Assemble
-- Plan 0.159 R4 (g) D582: the step assembled — every related state (Live ⊎ Stop) steps, each case's assumptions one type over the running state (Hyp); stepRel.
import Once.LinCore.VCode.Emit.Step
import Once.LinCore.VCode.Emit.StepImageFacts
-- Plan 0.159 R4 (g) D586: where the VCode machine is — every state's code inside one function, and every caller's; kept by every step.
import Once.LinCore.VCode.Emit.Placed
-- Plan 0.159 R3b D588: the checker's soundness — the entry's conflicts apart, parameters distinct, names defined; Cross at every call.
import Once.LinCore.VCode.Check.Soundness
-- Plan 0.159 R4 (g) D591–D593: the image's facts — no entry inside a body, the call's scan finds a function where findFn does, a code's labels only its stubs.
import Once.LinCore.VCode.Emit.ImageFacts
-- Plan 0.159 R4 (g) D601/D602: labels counted (a label once is where the scan lands).
import Once.LinCore.Machine.LabelCount
import Once.LinCore.VCode.Sim.Contract
