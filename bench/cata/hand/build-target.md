# T4c row 3 target: `ana`, the build loop (from the hand asm, 2026-12-10)

Sources: `bench/cata/hand/build.s` (x86_64), `bench/cata/hand/x86_32/build.s`, `bench/cata/hand/riscv64/build.s`,
`bench/cata/c/build.c`, `bench/cata/list.main.once` (the loop), `bench/cata/results-2026-12-10-map-ana.txt`. Plan 0.159
T4c steps 1–2. No compiler change was made.

## 0. Confirmed first: the linear core runs each `ana` iteration as its own round, not `ana` as one big step

Plan 0.159 T4c row 3 asked for this before any proof plan. Each layer, read from the code:

- **Core.** `ana step` elaborates to `liter f φ` (`formal/Once/LinCore/Core/Syntax.agda:534–538`, "the result (`inl`)
  or the next state (`inr`)"). `--dump-core` of the bench program shows `(lamω (iter bev))` around the step.
- **Events semantics.** `r-iter` (`Events/Semantics.agda:330–332`) is one `Run` of the round `f`, then `Next`.
  `Next.again` (`:368`) is a *new* `Run ds (liter f φ)` on the next state, and `done` (`:367`) ends the loop. A run of
  k iterations is k nested round derivations, each a finite `Run` of `f`. No rule runs the loop as one opaque step.
- **Image machine.** `compᴵ ds (liter f φ) k = iloop (compᴵ ds f end) ⨾ k` (`Image/Machine.agda:251`), with `loop`
  "a finite round, run again while it says so" (`:191–201`, D317). The step `i-loop` (`Image/Run.agda:158–161`) enters
  the round with `case k (loop body ⨾ k)` pushed on the return stack. The round's `end` returns there (`i-reti`), and
  `i-case₂` re-enters the loop (`inr`) or `i-case₁` continues with `k` (`inl`). Each iteration is a finite sequence
  of `StepI` steps.
- **VCode.** `lowI nm (loop c)` (`VCode/Compile/Lower.agda:619–632`) makes a head block over the shape's fresh names,
  lowers the round into it, and ends the round in `dispK`'s dispatch: `inl` goes to the exit block, `inr` jumps to the
  head again. `VCode/Sim/Step/LoopEntry.agda` (header) proves the entry is "one control step". Emitted, the loop is a
  real loop: in `--vcode` x86_64 the round's block ends `jmp` back to its head (`once_…lincore_3b13`, observed).

So the plan's proof shape holds as written: each iteration lands per round (`inr`: one round back to the head; `inl`:
the exit). Infinite runs come from the generic step-to-run lifting. No loop invariant over data and no coinduction of
`ana`'s own is needed. The cost today is **inside the round**, not in the loop structure (§1).

## 1. Measured facts

- **The round by hand.** The state `(n, acc)` lives in two registers. Step's case `fst p == 0` is the branch, `inr`
  is the back edge, and `In (inr (n, acc))` is allocated and written in the loop. Per round:

  | variant | x86_64 | x86_32 | riscv64 |
  |---|---:|---:|---:|
  | `TOPTEST`: the literal shape, the case at the head, `jmp` back | 15 | 14 | 10 |
  | default: rotated, `dec` sets the next round's case flags (loop inversion) | **13** | **12** | **9** |
  | `SPLITFL`: versioned on the free list, the bump-only loop | 9 | 8 | 8 |

  The alloc pops the free list or bumps with the room check: 8 / 7 / 4 instructions (bump path; the free list is
  empty here). Then 2 stores, the move of acc, and `n-1` with the branch.
- **Whole program, N = 20000, instructions per element** (the loop and `stop`'s `sumL`, 5 per element in every hand
  and C build; Once's is the T3b sum arm, also 5):

  | | x86_64 | x86_32 | riscv64 |
  |---|---:|---:|---:|
  | hand (default) | **18.0** | **17.0** | **14.0** |
  | hand `SPLITFL` | 14.0 | 14.0 | 13.0 |
  | hand `TOPTEST` | 20.0 | 19.0 | 15.0 |
  | C, null-nil (`c-null`) | 26.4 | 18.0 | 18.0 |
  | C, Once's 3-word layout (`c-best`) | 27.4 | 20.0 | 20.0 |
  | Once `--vcode` today | 241.0 | 288.0 | 365.0 |
  | Once `--vcode --inline-alloc` | 221.0 | | |

- **Cycles (x86).** Whole program, cycles:u per element: x86_64 hand 10.7 (`SPLITFL` 9.7, `TOPTEST` 13.4), `c-null`
  23.4, `c-best` 26.2, Once 86.0. x86_32 hand / `c-null` 0.88, `SPLITFL` 0.92. The row alone (TSC around the loop) is
  dominated by first-touch page faults of the fresh heap (320 KiB, 80 pages, kernel time that cycles:u does not
  count). Over two runs it reads hand / `c-null` 1.10–1.12 for the default, 0.98–0.99 for `TOPTEST` and 0.91–0.96 for
  `SPLITFL`. That the default reads slower than `TOPTEST` here, against cycles:u, is not explained (fault time). For
  this row the whole-program cycles:u is the comparison to trust.
- **gcc versions the loop by itself.** At `-O2` it splits the C build loop (x86_64 and x86_32): a free-list loop
  while the list holds cells, then a bump-only loop, because the loop body frees nothing. That is the `SPLITFL` shape,
  so it is what C gives.
- **Once today: the round is 236 instructions** (x86_64, counted per function from qemu's instruction trace; N =
  20000, every number below is per round):

  | part | instructions |
  |---|---:|
  | the round's block (`lincore_3b13`): the state through the frame, the Bool materialised (`cmp; sbb; add`) then tested, the round's `inr` tag materialised (`mov $1`) then tested by the dispatch | 62 |
  | the arms `next p` / `stop p`, built as **closure cells** (7 and 6 words: four code words and the captures), called through a code word (`call *8(%r12)`) | 94 |
  | those two closure cells: alloc (2 calls) and free (2 calls) | 52 |
  | `In`: the cons cell's alloc (a call) | 16 |
  | `==`: an out-of-line sigop block call (`arith.block.piiK4…`) | 12 |

  The source writes `step p = case (next p) (stop p) (fst p == 0)` with `next p, stop p : Unit → …`. The case
  selects one closure and applies it to `unit`, and both closures are built every round.

## 2. The codegen (in order of gain; each a separate change)

1. **No closures for a case's arms that are applied at once** (about 160 per round: 94 + 52 and most of the dispatch).
   `case (next p) (stop p) b` applied to `unit` is `case b of inl → next p unit | inr → stop p unit`, the arms
   β-reduced. A closure built and applied once, linearly, is its body (`evω ∘ (lamω body ⊗ x)` → `body[x]`). This is
   a core rewrite (`CoreOpt`). **It touches G4's files, so it comes after G4 merges.** It must keep the
   `lend`/`bcopy` structure the core gives the captures of `p` today (see `--dump-core`). After the rewrite only the
   arm taken uses them.
2. **`==` inline, and branch on the compare** (12 + the materialised Bool's 6). With D762's inline arith, `vop eq`
   in registers, then `brt` on its result, or better a compare-and-branch when the Bool's only use is the case. That
   is an emission peephole, like T3b's flags note.
3. **`In` as an inline alloc in the loop** (16 → 8 x86_64, 4 riscv64): what `--inline-alloc` does today
   (−20 per round measured, 241 → 221).
4. **The dispatch on a known tag** (`mov $1; test; je; jmp`, 4): each arm ends with its constant `inl`/`inr`, so the
   arm jumps straight to the exit or the head. This is jump threading of a constant block parameter into `dispK`'s
   `brt`.
5. **The state in registers across the back edge**: the head block's fresh names (`freshS`) are given registers, and
   nothing goes through the frame once (1) removes the indirect call.
6. **Loop inversion** (−2 per round): the case's test is duplicated at the entry and at the bottom. On x86 the
   bottom test is free: the flags of `dec`. Fact: the test reads only the state and has no events, so duplicating a
   pure block keeps the trace.
7. **Versioning on the free list** (−4 per round on x86, −1 on riscv64; gcc's shape). Fact: the round frees nothing
   (no `vfree`/`vfreec` in its blocks, a syntactic check), so "the free list is empty" is a loop invariant once true.
   **This needs the allocator's state visible in VCode** (a bump-only `valloc` or a free-list test), which is a
   codegen-layer change (a new VIns or a refined `valloc`). Under the "no codegen layer change" rule it needs a D-entry
   and the user's approval. Recommendation: do 1–6 first. Then decide on 7 together with the same split for every
   alloc-without-free loop (the borrowed map's, `list-map-target.md` §2b).

With 1–6 the round is the default hand loop: 13 on x86_64, 12 on x86_32, 9 on riscv64, about 18x less than today and
at or below `c-null`.

## 3. The proof (T4c row 3 as planned, confirmed by §0)

- Per round: the round's blocks simulate the round's `Run` (`r-iter`'s first premise), then the dispatch goes to the
  head (`again`) or the exit (`done`). The head's re-entry is `LoopEntry`'s one control step, so no data invariant is
  needed.
- (1) is a core rewrite proved against the core's meaning (`CoreOpt` already proves its rewrites so). (2), (4) and (6)
  are VCode-level: a compare-and-branch fusion, a threaded constant `brt`, and a duplicated pure test. (3) is the
  existing inline-alloc lowering.
- `In` in the loop allocates once per round, in round order. That order is the semantics' own (the round's `Run` has
  its `alloc` event), so the trace is equal, not reordered. (Contrast the borrowed map's destination passing,
  `list-map-target.md` §3.)

## 4. Open

- `stop`'s `run (snd p) % 256` is outside the loop and not this row's subject. `% 256` is D055's total `%`, guarded
  where needed.
- The row-alone TSC reading needs a pre-faulted heap to be meaningful for allocating loops (a harness change, if
  wanted).
- riscv64 `--vcode` exits are wrong today (`exit` reads `a0`, the model passes `t0`: plan 0.111 §5). Instruction counts
  are unaffected. The hand and C riscv64 exits agree.
