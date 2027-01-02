-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Implementation — the implementation Spec (plan 0.138 §5, plan 0.123
-- B.0.9): the claims that constrain the compiler but not the meaning, stated
-- beside `correct`. STATEMENTS ONLY: nothing here is proved or postulated
-- (but `Run.frees-heap`, a definitional check of `Frees`' statement, D762),
-- and nothing but `Once.Certified` imports it (`make implementation-gate`).
-- A claim's proof lives elsewhere and becomes a field of `CertifiedBuild`.
--
-- The claims: `NoLeak`, `BoundedStack` and `NoCopy` (below). Next: plan 0.138's layout claim.
-- Each is stated at every checked setting of the compiler (plan 0.159 T4e), as its
-- `Cases`: one field per path of the driver.
------------------------------------------------------------------------

------------------------------------------------------------------------
-- NoLeak — the compiler emits no code that leaks (plan 0.123 B.0, D6).
--
-- A claim about the compiler beside `correct`, not in `Once.Spec`: the Spec's
-- model has unlimited memory, so leaking is invisible to it. It is stated on
-- the flat machine's runs of the program image the compiler emits, the last
-- level where an allocation and a free are instructions (in the bytes a
-- pop-heap free is the frontier register moving down, like any arithmetic).
-- Plan 0.146 (D467): the image is the linear core's, of the module's sources
-- at their `main`, room-checked; it was master's (`ProgramImage.program-image`).
-- Plan 0.159 T4e: at EVERY checked setting of the compiler (`Driver.Setting`: the
-- path, slot or `--vcode`, and the allocator's flags), the image that setting's
-- file is built from (`Driver.settingImage`, the driver's own dispatch, the one
-- the CLI runs: `LinCore.Compile.SettingImage.file-at`), so no path of the
-- compiler is outside the claim. `--unchecked` is outside the proof, so outside
-- the settings (D490); `--target` acts below the flat level. The allocator's
-- flags act below the claim's events too (an allocation and a free are the
-- abstract allocator's instructions, which `--alloc`/`--inline-alloc` expand):
-- the image is the one before that expansion, as before the arch's lowering.
--
-- A BLOCK IS AN ALLOCATION EVENT. The abstract allocator is a counter
-- (`next-heap-ref`), so the block step k allocates is named by the counter at
-- k: the n-th allocation of the run, unique and never reused.
--
-- A FREE IS STATED PER INSTRUCTION (D762, the user, 2026-12-10). `FreedBy i fs r`
-- says which blocks executing `i` in state `fs` frees, by one clause per
-- `AbstractInstr` constructor and no catch-all: a new instruction breaks this
-- definition's coverage until its free behaviour is stated, so no free form
-- can slip past the claim (as `Cases` does for the driver's paths, T4e). Two
-- instructions free: `instr-free-heap` (the block `Input1` points into) and
-- `instr-free-chain` (D634/D641, `--vcode`'s batched free of a consumed list:
-- every block on the walk from `Output`'s block along word `free-link` to
-- `Input1`'s, `InChain`, the walk `AbstractExec.chainFree` makes). The user kept
-- the batched chain free (it saves memory bandwidth and code size) and chose
-- this structural statement over a semantic one (a `freed` mark flipping),
-- which would hide a double free from `frees-live`. Each case names concrete
-- blocks, whether or not the machine's gate then accepts the free, so a free of
-- a dead block is still a `Frees` of a non-live one.
--
-- THE CLAIM, for every run from an entry state of every program image the
-- compiler emits (D429 amended, D474: a safety claim, at every step):
--   * every free hits a live block (allocated, not freed since), so a block
--     is never freed twice;
--   * at every step every live block is reachable from what the state holds
--     (its registers, its live frames' slots, through heap cells): nothing
--     allocated is garbage; a server holds its state and nothing of the
--     rounds before. (A stale pointer, a register or dead slot still naming a
--     block, only adds reachability: the claim is the leak half of D429's
--     "exactly", the other half being memory safety, which the machine's
--     gates give.)
--
-- Ownership (D6) is how the compiler meets the claim, not part of it.
------------------------------------------------------------------------

module Once.Implementation where

open import Data.Bool using (true; false)
open import Data.Empty using (⊥)
open import Data.Unit using (⊤)
open import Data.List using (List)
open import Data.Maybe using (just)
open import Data.Nat using (ℕ; _<_; _≤_)
open import Data.Product using (Σ; ∃-syntax; _×_)
open import Data.Sum using (_⊎_)
open import Relation.Binary.PropositionalEquality using (_≡_; refl)
open import Relation.Nullary using (¬_)

open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open FrameSemantics using (frame-word)
open import Once.CCC.Machine.SMCore
open AllocState using (next-heap-ref; frame-slots; saved-frames)
open LocState using (halted; left; regs)
open import Once.CCC.Machine.Locations using (AtDynamic)
open import Once.CCC.Machine.Flat
open import Once.Memory.HeapAddress using (HeapLocation; HeapRef; module HeapRef; hl-ref; heap-loc; mkHeapRef)
open HeapRef using (ref-id)
open import Data.List using ([]; _∷_)
import Data.List
open import Data.Bool using (Bool)
open import Data.Product using (_,_)
open import Data.Sum using (inj₂)
open import Once.IR using (Heap)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.CCC.FrameSemantics using (fs-numerics)
open import Once.CCC.Codegen.RoomChecks using (module Rooms)
open import Once.Parser.Module.Core using (Resolved)
open import Once.CompileSrc using (srcModule; mainOf)
open import Once.LinCore.Compile.Driver using (Setting; setting; vcode; settingImage; settingCellCopies)
open import Once.Compile.Source using (CompiledSrc)
open import Once.Compile.Main using (EffUU)
open import Once.Compile.Emit using (entry-owner)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.LinCore.Lower
import Once.LinCore.Compile.Loader
open import Once.CCC.Label using (e-fn; e-thunk)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (proj₂)
import Once.Adequacy.ArchCorrectness.FlatCore.RunContext as RunContext

------------------------------------------------------------------------
-- One run: the events, and the claim about them
------------------------------------------------------------------------

module Run (FS : FrameSemantics) (prog : AbstractTrace) where
  open FlatMachine {FS}
  open FlatState using (floc; fpc; falloc)

  -- The state after k steps of the run from fs₀.
  at : FlatState → ℕ → FlatState
  at fs₀ k = exec-flat k prog fs₀

  -- Step k executes i: the run has not halted at k, and fetches i there.
  Executes : FlatState → ℕ → AbstractInstr → Set
  Executes fs₀ k i = halted (floc (at fs₀ k)) ≡ false × fetch prog (fpc (at fs₀ k)) ≡ just i

  -- A value that points into block r.
  data PointsTo : StoredValue FS → ℕ → Set where
    points : ∀ (hl : HeapLocation) → PointsTo (SV-Ptr (AtDynamic hl)) (ref-id (hl-ref hl))

  -- the instructions that allocate a block (by `alloc-impl` at the counter): `instr-alloc-heap` into the
  -- register it names (plan 0.159's build loop), and a loop's bump on its own free list (`instr-list`'s
  -- `l-bump`/`l-bumpt`, plan 0.159 C3/C4). One clause per instruction, as `FreedBy`.
  AllocInstr : AbstractInstr → Set
  AllocInstr (instr-load _ _)          = ⊥
  AllocInstr (instr-store _ _)         = ⊥
  AllocInstr instr-call-closure        = ⊥
  AllocInstr (instr-sigop _)           = ⊥
  AllocInstr instr-save-closure-reg    = ⊥
  AllocInstr (instr-alloc-heap _ _)    = ⊤
  AllocInstr (instr-reg-op _)          = ⊥
  AllocInstr (instr-ctrl _)            = ⊥
  AllocInstr (instr-free-heap _)       = ⊥
  AllocInstr (instr-room _)            = ⊥
  AllocInstr (instr-free-chain _ _ _)  = ⊥
  AllocInstr (instr-list (l-take _ _))  = ⊥
  AllocInstr (instr-list (l-give _ _))  = ⊥
  AllocInstr (instr-list (l-bump _ _))  = ⊤
  AllocInstr (instr-list (l-bumpt _ _)) = ⊤
  AllocInstr (instr-list l-fits)        = ⊥
  AllocInstr (instr-list (l-room _))    = ⊥
  AllocInstr (instr-list (l-link _ _))  = ⊥
  AllocInstr (instr-list (l-next _ _))  = ⊥

  -- Step k allocates block r: it executes an allocating instruction, and the counter at k names it
  Allocates : FlatState → ℕ → ℕ → Set
  Allocates fs₀ k r = Σ AbstractInstr (λ i → AllocInstr i × Executes fs₀ k i)
                    × next-heap-ref (falloc (at fs₀ k)) ≡ r

  -- D762: block r is on the chain `instr-free-chain` frees in state s: from `v`'s block (`Output`'s)
  -- along each block's word `free-link` (`linkOf`, read as `chainFree` reads it) to `l`'s block
  -- (`Input1`'s), inclusive. The walk is read in s, before the free: `chainFree` reads each block's
  -- link before it clears that block and faults on a block it already freed (D641's gate), so up to
  -- a fault the two walks agree.
  data InChain (s : LocState FS) (l : StoredValue FS) : StoredValue FS → ℕ → Set where
    c-here : ∀ {v r} → PointsTo v r → InChain s l v r
    c-next : ∀ {v nx r} → AbstractExec.sameBlock {FS} (AbstractExec.heapRefOf {FS} v) (AbstractExec.heapRefOf {FS} l) ≡ false
           → AbstractExec.linkOf {FS} v s ≡ just nx → InChain s l nx r → InChain s l v r

  -- ★ D762: executing i in state fs frees block r. One clause per instruction, no catch-all: a new
  -- instruction breaks coverage here until its free behaviour is stated.
  FreedBy : AbstractInstr → FlatState → ℕ → Set
  FreedBy (instr-load _ _)       fs r = ⊥
  FreedBy (instr-store _ _)      fs r = ⊥
  FreedBy instr-call-closure     fs r = ⊥
  FreedBy (instr-sigop _)        fs r = ⊥
  FreedBy instr-save-closure-reg fs r = ⊥
  FreedBy (instr-alloc-heap ar _)   fs r = ⊥
  FreedBy (instr-reg-op _)       fs r = ⊥
  FreedBy (instr-ctrl _)         fs r = ⊥
  FreedBy (instr-free-heap _)    fs r = PointsTo (readReg (regs (floc fs)) Input1) r
  FreedBy (instr-room _)         fs r = ⊥
  FreedBy (instr-free-chain _ f l) fs r = InChain (floc fs) (readReg (regs (floc fs)) l) (readReg (regs (floc fs)) f) r
  -- a loop's hold on its free list frees nothing: `l-link` stores the head into a block's link (the chain free's
  -- splice, whose free is `instr-free-chain`'s at the image's level, expanded below the claim)
  FreedBy (instr-list _)         fs r = ⊥

  -- Step k frees block r: the instruction it executes frees r.
  Frees : FlatState → ℕ → ℕ → Set
  Frees fs₀ k r = Σ AbstractInstr (λ i → Executes fs₀ k i × FreedBy i (at fs₀ k) r)

  -- (the statement's sanity check, definitional: a free of the block `Input1` points into, the form
  -- before D762, is a `Frees`)
  frees-heap : ∀ fs₀ k r → Σ ℕ (λ n → Executes fs₀ k (instr-free-heap n))
             → PointsTo (readReg (regs (floc (at fs₀ k))) Input1) r → Frees fs₀ k r
  frees-heap fs₀ k r (n , ex) p = instr-free-heap n , ex , p

  -- Block r is live at k: allocated by an earlier step, freed by none since.
  Live : FlatState → ℕ → ℕ → Set
  Live fs₀ k r = ∃[ j ] (j < k × Allocates fs₀ j r × (∀ i → j < i → i < k → ¬ Frees fs₀ i r))

  -- The run has stopped at k other than by returning: halted, not `left`
  -- (an operation into `Void`; also a machine fault, which `correct` rules
  -- out).
  StoppedAt : FlatState → ℕ → Set
  StoppedAt fs₀ k = halted (floc (at fs₀ k)) ≡ true × left (floc (at fs₀ k)) ≡ false

  -- D429 amended, D474: what the state still holds — a block a root points into
  -- (a register, the closure register, a slot inside a live frame's window), or
  -- one a held block's cell points into
  data Reach (fs : FlatState) : ℕ → Set where
    r-reg  : ∀ (x : AbstractReg) r → PointsTo (readReg (regs (floc fs)) x) r → Reach fs r
    r-clo  : ∀ r → PointsTo (FlatState.fclosure fs) r → Reach fs r
    r-slot : ∀ f k r {v} → ExecFinal.in-window {FS} (ExecFinal.live-frames {FS} (falloc fs)) f k ≡ true
           → LocState.stackMem (floc fs) f k ≡ just v → PointsTo v r → Reach fs r
    r-heap : ∀ r′ o r {v} → Reach fs r′ → LocState.heapMem (floc fs) (heap-loc (mkHeapRef r′) o) ≡ just v
           → PointsTo v r → Reach fs r

  record LeakFree (fs₀ : FlatState) : Set where
    field
      -- every free hits a live block: no double free, no free of a stranger
      frees-live : ∀ k r → Frees fs₀ k r → Live fs₀ k r
      -- D429 amended (a safety claim, at every step), D474: every live block is
      -- one the state still holds — nothing allocated is garbage
      reachable  : ∀ k r → Live fs₀ k r → Reach (at fs₀ k) r

  -- D503, restated (D916; the user, 2026-12-17: what BoundedStack is for is that everything put on the stack is
  -- taken off, `NoLeak`'s property for the stack, not a constant bound): the stack the state holds, its frames top
  -- first with what entered each (`AllocState.marks`: a call, or a push), is its active calls' frames, each the size
  -- a static `F` gives the point it is at (the current call's `F` of the pc, every caller's `F` of its pending
  -- return), each with the words that call has pushed above it, a frame of one slot each. A return leaves only a
  -- call's frame (the machine's gate, `Flat.do-ret`), so nothing a call pushes outlives it; with no push, the stack is
  -- the calls' frames alone (D503's first statement).
  data CallStack (F : ℕ → ℕ) : ℕ → List ℕ → List ℕ → List Bool → Set where
    -- the outermost call's frame (nothing saved: the marks are not read)
    st-outer  : ∀ {p n ms} → n ≡ F p → CallStack F p [] (n ∷ []) ms
    -- a word the call at `p` pushed, above what it had
    st-pushed : ∀ {p rs n ns ms} → n ≡ 1 → CallStack F p rs ns ms → CallStack F p rs (n ∷ ns) (false ∷ ms)
    -- a call's frame at `p`, its caller's below, at the return `r` it is owed
    st-called : ∀ {p r rs n ns ms} → n ≡ F p → CallStack F r rs ns ms → CallStack F p (r ∷ rs) (n ∷ ns) (true ∷ ms)

  FramesAt : (ℕ → ℕ) → FlatState → Set
  FramesAt F fs = CallStack F (fpc fs) (FlatState.fret fs)
                        (frame-slots (falloc fs) ∷ Data.List.map proj₂ (saved-frames (falloc fs))) (AllocState.marks (falloc fs))

  -- D502: the run enters none of the blocks `js` (by their index in the image's
  -- universe: a block's entry `e-fn (nameOf j)`, its trampoline's `e-thunk (tl j)`).
  -- A block is entered only by its entry instruction (calls target entry labels,
  -- a block ends in a return): entering none, the run is never inside one.
  record CopyFree (js : List ℕ) (fs₀ : FlatState) : Set where
    field
      no-entry : ∀ k j b → j ∈ js → ¬ Executes fs₀ k (instr-ctrl (c-entry (e-fn (Once.LinCore.Lower.nameOf (fs-numerics FS) Once.LinCore.Compile.Loader.bw j)) b))
      no-tramp : ∀ k j b → j ∈ js → ¬ Executes fs₀ k (instr-ctrl (c-entry (e-thunk (Once.LinCore.Lower.tl (fs-numerics FS) Once.LinCore.Compile.Loader.bw j)) b))

------------------------------------------------------------------------
-- The claim: every run of every program image the compiler emits
------------------------------------------------------------------------

-- the image the compiler emits at a checked setting `s` for a module whose sources compile, at
-- their `main` (`Driver.settingImage`: the one `s`'s file is built from, before the arch lowers
-- it), room-checked, at FS's numerics and registers and an arch's register SigOps `io`
-- (`Backend.reg-ops`; the slot path reads none)
EmittedImage : FrameSemantics → RegOps → Setting → (srcs : List CompiledSrc) → ∀ {T : Type} → T <: EffUU → AbstractTrace
EmittedImage FS io s srcs pm =
  Rooms.room-checks (FrameSemantics.fs-rooms FS) (settingImage s (fs-numerics FS) io (FrameSemantics.fs-gp FS) srcs pm)

-- ★ T4e: a claim over every setting is its cases, one field per path (a new path, a new field).
-- D776: the slot lowering is no checked path (outside the proof, `Driver.assemblyFlags`), so no case
record Cases (C : Setting → Set₁) : Set₁ where
  field
    vcode-cases : ∀ all a inl → C (setting (vcode all) a inl)

-- the claim at one setting
NoLeakAt : Setting → Set₁
NoLeakAt s =
  ∀ (FS : FrameSemantics) (io : RegOps) (m : Resolved) (srcs : List CompiledSrc) → srcModule Heap false m ≡ inj₂ srcs
  → ∀ {T : Type} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
  → let module RC = RunContext entry-owner FS (frame-word FS) refl
    in ∀ (fs₀ : FlatMachine.FlatState {FS})
  → RC.EntryLike fs₀ → frame-slots (FlatMachine.FlatState.falloc {FS} fs₀) ≡ 0
  → Run.LeakFree FS (EmittedImage FS io s srcs pm) fs₀

NoLeak : Set₁
NoLeak = ∀ (s : Setting) → NoLeakAt s

------------------------------------------------------------------------
-- BoundedStack — the stack never slowly grows (plan 0.157 D503, the user's).
--
-- `NoLeak` says nothing about the stack (frames are only its roots), and static
-- per-function depths (D491) do not rule out slow growth: a loop round leaving a
-- word, a return not restoring the stack exactly, a trampoline path leaving one.
-- The claim: for each program there is ONE static map `F` from program points to
-- frame sizes such that at every step of every run the stack in use is exactly
-- the active calls' frames, the current one `F` of the pc, each saved one `F` of
-- its pending return. The depth is then a function of where the run is (its pc
-- and its pending returns), never of how long it has run: a loop's rounds hold
-- the same frames; without recursion the bound is one constant (the image is
-- finite, so `F` takes finitely many values on it). A stop the Spec allows (room
-- exhausted) is still a failure for a controller; this rules out reaching it by
-- growth.
------------------------------------------------------------------------

BoundedStackAt : Setting → Set₁
BoundedStackAt s =
  ∀ (FS : FrameSemantics) (io : RegOps) (m : Resolved) (srcs : List CompiledSrc) → srcModule Heap false m ≡ inj₂ srcs
  → ∀ {T : Type} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
  → ∃[ F ] (let module RC = RunContext entry-owner FS (frame-word FS) refl
            in ∀ (fs₀ : FlatMachine.FlatState {FS})
            → RC.EntryLike fs₀ → frame-slots (FlatMachine.FlatState.falloc {FS} fs₀) ≡ 0
            → ∀ k → halted (FlatMachine.FlatState.floc {FS} (Run.at FS (EmittedImage FS io s srcs pm) fs₀ k)) ≡ false
            → Run.FramesAt FS (EmittedImage FS io s srcs pm) F (Run.at FS (EmittedImage FS io s srcs pm) fs₀ k))

BoundedStack : Set₁
BoundedStack = ∀ (s : Setting) → BoundedStackAt s

------------------------------------------------------------------------
-- NoCopy — a linear program runs without a copy (plan 0.157 D6, D501, D502).
--
-- Linearity is not enforced; it is GUARANTEED to pay: a program the compiler
-- gives no "not linear (a copy here)" warning (`LinCore.Compile.ImageAndFile.linearSites`
-- empty: what `--require-linear` refuses otherwise) never copies a value with
-- cells. A copy at a type without cells is words (D6's exemption by type), so
-- the claim is about the copy blocks at types with cells (`ExprImage.cellCopies`):
-- no run of the image, from an entry state as `NoLeak`'s, enters one.
-- (The slot image's level was proved, deleted with the slot path in plan 0.159 T4b; the flat run's, owed.)
-- T4e: the warning is the CLI's, of the sources (one per module, every setting);
-- the copy blocks are the setting's image's (`Driver.settingCellCopies`: on
-- `--vcode`, its table's after the inlining and the core passes).
------------------------------------------------------------------------

NoCopyAt : Setting → Set₁
NoCopyAt s =
  ∀ (FS : FrameSemantics) (io : RegOps) (m : Resolved) (srcs : List CompiledSrc) → srcModule Heap false m ≡ inj₂ srcs
  → ∀ {T : Type} (pm : T <: EffUU) → mainOf srcs ≡ just (T , pm)
  → Once.LinCore.Compile.ImageAndFile.linearSites (fs-numerics FS) (Once.LinCore.Bridge.Program.Build.srcOrder (fs-numerics FS) srcs []) pm ≡ []
  → let module RC = RunContext entry-owner FS (frame-word FS) refl
    in ∀ (fs₀ : FlatMachine.FlatState {FS})
  → RC.EntryLike fs₀ → frame-slots (FlatMachine.FlatState.falloc {FS} fs₀) ≡ 0
  → Run.CopyFree FS (EmittedImage FS io s srcs pm) (settingCellCopies s (fs-numerics FS) srcs pm) fs₀

NoCopy : Set₁
NoCopy = ∀ (s : Setting) → NoCopyAt s
