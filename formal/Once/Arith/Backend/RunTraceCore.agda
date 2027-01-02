-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Arith.Backend.RunTraceCore  (Plan 0.54 Phase B / Option 2)
--
-- The ARCH-GENERIC emit-and-continue SigOp-event trace, factored out of the
-- per-arch `Arith.Backend.{X86-64,RiscV64}.RunTrace` modules (which now become
-- thin instances). Mirrors the existing 5 arith-generic cores (PreserveCore,
-- MemPreserveCore, …): the machine logic lives HERE, once; each arch supplies
-- only its concrete machine telescope + arith `Payload`.
--
-- The trace loop:
--   * `matchCall i ≡ just lbl` AND `env lbl ≡ just pl` (an arith block): DISPATCH
--     the arith subroutine and continue, emitting NO event (arith is Pure);
--   * `matchCall i ≡ just lbl` AND `env lbl ≡ nothing` (an external SigOp): emit
--     its event `ev lbl s` and continue past the call (emit-and-continue);
--   * any other instruction executes via `execInstr` and emits nothing.
--
-- D320: what a fuelled run shows is its calls and how it ended (`Once.IR.Semantics.Out`);
-- the binary's TRACE is read off the same steps by corecursion, with no fuel
-- (`RunTraceMachine`).
------------------------------------------------------------------------

module Once.Arith.Backend.RunTraceCore where

open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.String.Base using (String)
open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.List.Base using (List; []; _++_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Product.Base using (Σ; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; cong)

open import Once.IR.Semantics.Event using (SigOpEvent)
open import Once.IR.Semantics.Out using (Out; cut; stop; ended; _▹_)
open import Once.Spec.Trace using (returned; exhausted)
open import Once.Target.SymbolFresh using (host-leave-symbol; host-exhausted-symbol)
open import Data.String using (_≟_)
open import Relation.Nullary using (Dec; yes; no; ¬_)
open import Relation.Nullary.Decidable using (dec-no)
open import Data.Unit.Base using (tt)
open import Data.Product.Base using (proj₁)

------------------------------------------------------------------------
-- The generic machine telescope. `Payload` is the arch-specific arith
-- dispatch datum (x86-64: `List XInstr`; riscv64: `List XInstr × ℕ`), with
-- `val` already baked into `dispatchArith`.
------------------------------------------------------------------------

module RunTrace
  (State   : Set)
  (Program : Set)
  (Instr   : Set)
  (Payload : Set)
  (halted        : State → Bool)
  (pc            : State → ℕ)
  (fetch         : Program → ℕ → Maybe Instr)
  (execInstr     : Program → State → Instr → Maybe State)
  -- `just lbl` iff `i`, run from the state, calls `lbl`: a `call-sym lbl`, or (plan 0.159) a conditional jump to the
  -- Host's symbol whose condition holds there — the room check's failure, `ja once_exhausted`
  (matchCall     : State → Instr → Maybe String)
  -- Plan 0.105: the state after an EXTERNAL call to `lbl` returns, given the
  -- binary's log `h` of the calls before it. This is the ABI's half of a
  -- call: the callee (the world) leaves its answer where the calling
  -- convention says, and control returns past the `call`.
  -- Plan 0.111 S3b: or the callee RUNS OUT of memory (`nothing`), and the run ends
  -- `exhausted` (`Spec.ABI.Call.Outcome`); a callee that halts leaves a halted state.
  (ret-call      : List SigOpEvent → String → State → Maybe State)
  (dispatchArith : Payload → State → State)   -- arith-block dispatch (val baked in)
  where

  -- The arith-block table: which `once_arith.block.*` label maps to which
  -- (arch-payload) block. `nothing` ⇒ an external SigOp lowering.
  ArithEnv : Set
  ArithEnv = String → Maybe Payload

  -- The SigOp-event extractor for an external `call-sym` — the honest
  -- label→SigOp resolution boundary.
  EvExtractor : Set
  EvExtractor = String → State → List SigOpEvent

  ----------------------------------------------------------------------
  -- The emit-and-continue trace loop (fuel = step budget), mutually with its
  -- fetch / call / exec dispatch.
  ----------------------------------------------------------------------
  -- Plan 0.105: each takes the binary's LOG `h` (the calls made so far), which
  -- an external call's answer depends on; the log grows by exactly the events.
  -- D320: what a run shows is its calls AND how it ended (`Once.IR.Semantics.Out`): a
  -- halted machine, a pc off the code and a failing instruction all END the run
  -- (`halted` — the process is gone); only running out of fuel says nothing.
  run-events       : EvExtractor → ArithEnv → List SigOpEvent → ℕ → Program → State → Out
  run-events-fetch : EvExtractor → ArithEnv → List SigOpEvent → ℕ → Program → State → Maybe Instr → Out
  run-events-instr : EvExtractor → ArithEnv → List SigOpEvent → ℕ → Program → State → Instr → Maybe String → Out
  run-events-site  : EvExtractor → ArithEnv → List SigOpEvent → ℕ → Program → State → (lbl : String) → Dec (lbl ≡ host-leave-symbol) → Out
  run-events-host  : EvExtractor → ArithEnv → List SigOpEvent → ℕ → Program → State → (lbl : String) → Dec (lbl ≡ host-exhausted-symbol) → Out
  run-events-call  : EvExtractor → ArithEnv → List SigOpEvent → ℕ → Program → State → String → Maybe Payload → Out
  run-events-ret   : EvExtractor → ArithEnv → List SigOpEvent → ℕ → Program → Maybe State → Out
  run-events-exec  : EvExtractor → ArithEnv → List SigOpEvent → ℕ → Program → State → Maybe State → Out

  run-events ev env h zero    prog s = cut
  run-events ev env h (suc n) prog s =
    if halted s then stop else run-events-fetch ev env h n prog s (fetch prog (pc s))

  run-events-fetch ev env h n prog s nothing  = stop
  run-events-fetch ev env h n prog s (just i) = run-events-instr ev env h n prog s i (matchCall s i)

  -- a call: of the Host's `leave` (D320) — the run ends, `returned`; otherwise
  -- an arith block or an external SigOp, by the arith-block table.
  run-events-instr ev env h n prog s i (just lbl) = run-events-site ev env h n prog s lbl (lbl ≟ host-leave-symbol)
  -- ordinary instruction: execute, emit nothing.
  run-events-instr ev env h n prog s i nothing    = run-events-exec ev env h n prog s (execInstr prog s i)

  run-events-site ev env h n prog s lbl (yes _) = ended (returned tt)
  run-events-site ev env h n prog s lbl (no _)  = run-events-host ev env h n prog s lbl (lbl ≟ host-exhausted-symbol)

  -- D374: a call of the Host's `exhausted` — a room check failed; the run ends
  -- `exhausted`.
  run-events-host ev env h n prog s lbl (yes _) = ended exhausted
  run-events-host ev env h n prog s lbl (no _)  = run-events-call ev env h n prog s lbl (env lbl)

  -- arith block: dispatch, NO event, continue.
  run-events-call ev env h n prog s lbl (just pl) =
    run-events ev env h n prog (dispatchArith pl s)
  -- external SigOp: emit its event, and continue from where the call returns
  -- — with the world's answer in place, at the log before the call.
  run-events-call ev env h n prog s lbl nothing =
    ev lbl s ▹ run-events-ret ev env (h ++ ev lbl s) n prog (ret-call h lbl s)

  -- where the callee leaves the run: back in the program, or out of memory.
  run-events-ret ev env h n prog (just s′) = run-events ev env h n prog s′
  run-events-ret ev env h n prog nothing   = ended exhausted

  run-events-exec ev env h n prog s nothing   = stop
  run-events-exec ev env h n prog s (just s') = run-events ev env h n prog s'

  ----------------------------------------------------------------------
  -- "No reachable external SigOp ⇒ empty trace" — the concrete analogue of the
  -- abstract `FlatEvents.flat-events-[]`. The ONLY emitting branch of
  -- `run-events` is `run-events-call … nothing` (an external SigOp, `env lbl ≡
  -- nothing`); so if every fetchable `call-sym` is instead an ARITH block
  -- (`env lbl ≡ just pl`, dispatched with no event), the whole `run-events`
  -- trace is `[]`. By fuel induction, mirroring `run-events`'s fetch/instr/
  -- call/exec dispatch. This is the D4 pure/straight-line case: it pairs with
  -- `flat-events-[]` to give `conc-flat-sim` for any IR whose lowering invokes
  -- no external SigOp (both sides `[]`).
  --
  -- Hypothesis: at every program counter, a fetched instruction that is a
  -- `call-sym lbl` resolves to an arith block (`env lbl ≡ just pl`).
  ----------------------------------------------------------------------
  run-events-[] :
      ∀ (ev : EvExtractor) (env : ArithEnv) (prog : Program)
    → (∀ s i lbl → fetch prog (pc s) ≡ just i → matchCall s i ≡ just lbl
         → Σ Payload (λ pl → env lbl ≡ just pl))
    → ∀ (h : List SigOpEvent) (fuel : ℕ) (s : State) → proj₁ (run-events ev env h fuel prog s) ≡ []
  run-events-[] ev env prog H h zero    s = refl
  run-events-[] ev env prog H h (suc n) s with halted s
  ... | true  = refl
  ... | false with fetch prog (pc s) in eqf
  ...   | nothing = refl
  ...   | just i  with matchCall s i in eqm
  ...     | just lbl with lbl ≟ host-leave-symbol
  ...       | yes _ = refl
  ...       | no _ with lbl ≟ host-exhausted-symbol
  ...         | yes _ = refl
  ...         | no _ with H s i lbl eqf eqm
  ...           | (pl , eqv) rewrite eqv = run-events-[] ev env prog H h n (dispatchArith pl s)
  run-events-[] ev env prog H h (suc n) s | false | just i | nothing with execInstr prog s i
  ...       | nothing  = refl
  ...       | just s'  = run-events-[] ev env prog H h n s'

  ----------------------------------------------------------------------
  -- Per-step bridge for a NON-call instruction: one `run-events` step over an
  -- ordinary instruction (`matchCall i ≡ nothing`) emits NO event and advances
  -- to `execInstr`'s post-state — i.e. it behaves exactly as the plain execInstr
  -- loop (`X.exec`) does, with an empty event contribution. This is what lets
  -- the recovered `X.exec`-based `block-step`s (which cover the call-free
  -- CCC-structural blocks) be reused inside the `run-events` induction:
  -- `run-events` IS the machine, `X.exec` is its call-free sub-engine.
  ----------------------------------------------------------------------
  run-events-noncall : ∀ ev env h n prog s i {s'}
                     → halted s ≡ false → fetch prog (pc s) ≡ just i
                     → matchCall s i ≡ nothing → execInstr prog s i ≡ just s'
                     → run-events ev env h (suc n) prog s ≡ run-events ev env h n prog s'
  run-events-noncall ev env h n prog s i hs ft mc ex
    rewrite hs | ft | mc | ex = refl

  -- STUCK: an ordinary instruction whose `execInstr` fails (an unmapped memory
  -- operand, a bad address) ends the trace — `run-events-exec … nothing ≡ []`.
  -- The concrete counterpart of the abstract machine HALTING, so it is what the
  -- "both machines stop here" correspondence cases ride on.
  run-events-stuck : ∀ ev env h n prog s i
                   → halted s ≡ false → fetch prog (pc s) ≡ just i
                   → matchCall s i ≡ nothing → execInstr prog s i ≡ nothing
                   → run-events ev env h (suc n) prog s ≡ stop
  run-events-stuck ev env h n prog s i hs ft mc ex
    rewrite hs | ft | mc | ex = refl

  ----------------------------------------------------------------------
  -- Per-step reductions at a SigOp `call-sym` (the two cases `run-events`
  -- handles that `X.exec` cannot). These are what the `events-agree` induction
  -- uses for the `instr-sigop` case.
  ----------------------------------------------------------------------

  -- HALTED: a halted state emits no further events (one fuel step suffices; the
  -- `if halted s` guard fires `[]`). The concrete analogue of `flat-events-step
  -- true = []`; `events-agree`'s base/halted case pairs the two.
  run-events-halted : ∀ ev env h n prog s → halted s ≡ true
                    → run-events ev env h (suc n) prog s ≡ stop
  run-events-halted ev env h n prog s hd rewrite hd = refl

  -- FETCH-NONE: when the pc fetches nothing (past the program end), run-events
  -- emits [] (the `run-events-fetch … nothing` branch — or [] directly if halted).
  -- The concrete analogue of `flat-events-fetch nothing = []`; closes the program-
  -- end (wp-end) case of events-agree. With-free (J-bridge on halted s).
  run-events-fetch-none : ∀ ev env h n prog s → fetch prog (pc s) ≡ nothing
                        → run-events ev env h (suc n) prog s ≡ stop
  run-events-fetch-none ev env h n prog s ft = go (halted s) refl
    where go : ∀ (b : Bool) → halted s ≡ b
             → (if b then stop else run-events-fetch ev env h n prog s (fetch prog (pc s))) ≡ stop
          go true  _ = refl
          go false _ = cong (run-events-fetch ev env h n prog s) ft

  -- ARITH block (`env lbl ≡ just pl`): dispatch the block, emit NO event, and
  -- advance to the dispatched post-state. (Pure ⇒ matches `flat-events`' `[]`.)
  run-events-arith : ∀ ev env h n prog s i lbl pl
                   → halted s ≡ false → fetch prog (pc s) ≡ just i
                   → matchCall s i ≡ just lbl → ¬ (lbl ≡ host-leave-symbol) → ¬ (lbl ≡ host-exhausted-symbol)
                   → env lbl ≡ just pl
                   → run-events ev env h (suc n) prog s ≡ run-events ev env h n prog (dispatchArith pl s)
  run-events-arith ev env h n prog s i lbl pl hs ft mc nl ne el
    rewrite hs | ft | mc | dec-no (lbl ≟ host-leave-symbol) nl | dec-no (lbl ≟ host-exhausted-symbol) ne | el = refl

  -- EXTERNAL SigOp (`env lbl ≡ nothing`): emit its event `ev lbl s` and continue
  -- past the call. (Matches `flat-events`' `machine-event si` via the contract.)
  run-events-external : ∀ ev env h n prog s i lbl
                      → halted s ≡ false → fetch prog (pc s) ≡ just i
                      → matchCall s i ≡ just lbl → ¬ (lbl ≡ host-leave-symbol) → ¬ (lbl ≡ host-exhausted-symbol)
                      → env lbl ≡ nothing
                      → run-events ev env h (suc n) prog s ≡ ev lbl s ▹ run-events-ret ev env (h ++ ev lbl s) n prog (ret-call h lbl s)
  run-events-external ev env h n prog s i lbl hs ft mc nl ne el
    rewrite hs | ft | mc | dec-no (lbl ≟ host-leave-symbol) nl | dec-no (lbl ≟ host-exhausted-symbol) ne | el = refl

  -- THE HOST'S `leave` (D320): the run ends there, `returned`.
  run-events-leave : ∀ ev env h n prog s i
                   → halted s ≡ false → fetch prog (pc s) ≡ just i
                   → matchCall s i ≡ just host-leave-symbol
                   → run-events ev env h (suc n) prog s ≡ ended (returned tt)
  run-events-leave ev env h n prog s i hs ft mc
    rewrite hs | ft | mc = refl

  -- THE HOST'S `exhausted` (D374): the run ends there, `exhausted`.
  run-events-exhausted : ∀ ev env h n prog s i
                       → halted s ≡ false → fetch prog (pc s) ≡ just i
                       → matchCall s i ≡ just host-exhausted-symbol
                       → run-events ev env h (suc n) prog s ≡ ended exhausted
  run-events-exhausted ev env h n prog s i hs ft mc
    rewrite hs | ft | mc = refl
