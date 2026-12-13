# `Once.Spec.ABI`: what a callee owes at a call (plan 0.111 S1)

**Status.** Revision 2, 2026-12-10, keep-going mode, for the user's review at merge time together with the codegen.
Revision 1 (a32597754) was rejected by three reviews (category theory; the stubs and Hosts; provability with today's
machinery). This revision answers every point (§10 lists them, each with where it is fixed and how it was checked
against the code). **S1 is implemented**: the Agda in §4 is the checked code, not a sketch. Inputs: plan 0.111 §0–§6
(S0's per-arch measurements in §6); the Spec (`Once.Spec`, `Spec.Signature`, `Spec.Observation`, `Spec.Boundary`,
`Spec.Trace`, `Spec.Correct`); GOAL.md; D061, D080, D257, D374, D381–D383, D398, D447, D451, D074; plan 0.110. The
decision-log entry is **D767**.

The question the user asked: *"Review the Spec patch so that it is principled and in a way that a category theorist would
like it."* The answer is one statement, over any machine and any convention, of when a callee meets a meaning: a
Hoare-style tracking relation whose pre- and postconditions are built from one layout and one placement rule. The
register facts of each target are a three-line instance in the target layer.

---

## 1. What is there today, and why it is not enough

**The Spec has the meaning half.** An interpretation of Σ is `Spec.Observation.Interp`: a `Model` (constants, pure
functions) and a `World` (`answer : (o : Op Σ) → History → ⟦arg o⟧ᵇ → NotEmpty (ans o) → ⟦ans o⟧ᵇ`). `CorrectCompiler`
quantifies `∀ I → exec arch (sigOf tp) I bytes ⊑ ⟦ arch ⟧ˢ tp I`; the apex instance takes `Implementation = Obs.Interp`
(`Adequacy/SpecApex.agda`).

**The Spec had half a boundary.** `Spec.ABI` (D381) gave the layout of a base value in words; that part stays. It also
gave D382's passing rules (`PCS`/`Class`/`Loc`/`argument`/`answer`: C's struct-by-value rules with float/integer
classes). Nothing implemented or imported them; the machine passes one word, the value or the address of a flat block
(D447).

**The machine-level half is in three trusted places, and S0 found each false somewhere** (plan 0.111 §6): `ret-call`
("the callee changes nothing": stubs clobber caller-saved registers on all three arches, use up to 34 words of stack
against a 5-word room, and write structured answers to memory); `ev-`/`call-at-<arch>` and conjunct (b) of
`external-sigop-contract` (riscv64's model passes in `t0`, the Linux stubs read `a0`: the `--vcode` 16/100 regression;
the 3-tuple stubs read a nested layout nobody passes); conjunct (c), which concludes the compiler's own `CompiledCorr`
inside an axiom (D161/D165). Several facts hold by luck: no caller-saved register read after a call, callee-saved
discipline (riscv64 `raise` writes `s0`), alignment, the entry layout.

---

## 2. The structure

### 2.1 The objects

The base types `BTy` (`Spec.Signature`) are `unit`, `void`, `int`, `float`, `_*_`, `_+_`: **first order**. There is no
`⇒` among them, `DeclType` is first order, so no closure crosses a boundary and the structure at the boundary is
distributive, not cartesian closed. `⟦_⟧ᵇ` is their standard model in `Set`.

An operation `o` is interpreted by the world as a **history-indexed function**: at history `h`,
`World.answer o h : ⟦arg o⟧ᵇ → NotEmpty (ans o) → ⟦ans o⟧ᵇ` (the state-passing reading of `Spec.Observation`; the trace
semantics there threads `h`). A value declaration is a plain function, `Model.valueᵐ`.

A target supplies a **machine** (`Spec.ABI.Machine`): states, a word in every register (*a register always holds a
word*), memory read a word at a time at word-aligned byte addresses (`load : State → Carrier → Maybe Carrier`,
`nothing` = not mapped), a relation `Resumes` ("continues after the call"), and `Owned`, the calling program's own
memory (§2.6). The Spec does not contain any CPU semantics: it is stated over any `Machine`, and the CPU models
instantiate it (S2).

### 2.2 The layout is a monoidal relation, strict on (×, 1)

`Layout F b v ws` (D381, re-indexed on `BTy`) relates a value to its words: `int` one word, `float` its encoding,
`unit` none, `a * b` the concatenation, `a + b` a tag word, the payload and unspecified padding to the larger side,
`void` nothing. It is a **relation** (it has no action on arrows, so it is not a functor). On the (×, 1) fragment it is
strict monoidal, and this is now **proved** (`Once.ABI.Laws`, from the List monoid):

- `words` is a monoid homomorphism `(BTy, *, unit) → (ℕ, +, 0)` (`words-unit`, `words-*`: definitional);
- `layout-assoc : Layout ((a*b)*c) ((x,y),z) ws ⇔ Layout (a*(b*c)) (x,(y,z)) ws`;
- `layout-unitˡ : Layout (unit*a) (tt,x) ws ⇔ Layout a x ws`, and `layout-unitʳ`, its mirror.

So a re-association or a unit of a **product** costs no code at a boundary. **The claim stops there.** The coproduct
structure is not free in words: `(a+b)+c` and `a+(b+c)` have different tag words; `a+void` carries a tag
(`words (a+void) = 1 + words a`); the distributor moves the tag (`(x, inj₁ y)` is `ws ++ 0 ∷ ys`, `inj₁ (x,y)` is
`0 ∷ ws ++ ys`); and the symmetry `a×b ≅ b×a` permutes words. A sum-of-products normal form (one n-ary tag word first)
would make every distributive iso except symmetry an identity on words, but it changes D381 and the codegen for no
present need; it is recorded as a possible later refinement, not taken (D767).

Flat versus nested products: a nested layout (a pointer per pair) is also a monoidal relation, but its associator is
real code that rebuilds pointers and needs memory, `unit` occupies a cell, and C cannot read it as a struct. The flat
one is the strict one: **that is the principle that decides flat** (D381 confirmed). S0 found the nested reading only in
the Linux 3-tuple stubs (`socket`, `lseek`, on x86-64 and riscv64), which are the ones that crash.

`Layout` is over **cells** (a word, or `nothing`, no word that can be read) and takes a **form**: as *read* (an
argument), a float is any pattern that decodes to the value and padding is any cell; as *written* (an answer), a float
is its encoding and padding is the word zero. So a caller owes little and the program gets back known words.

`Layout` is total (padding by zeros, as the image writes it: `layout-total`) and length-exact (`layout-length`).
`readWords F b ws` reads a value back from the first words of `ws` and returns the rest; `layout-read` proves that a
value *at the target* (one `readAt` leaves unchanged: an `Int` normalised, a `Float` fitted) is read back from its
layout whatever follows it. That is what lets the machine *observe* an argument (§2.7).

### 2.3 Placement: one rule for arguments and answers

```agda
data Place = absent | in-reg | by-ref
place : BTy → Place
place int = in-reg ; place float = in-reg            -- a scalar is its word
place unit = absent ; place void = absent            -- no words: nothing is passed
place (a * b) = by-ref ; place (a + b) = by-ref      -- a block: its address (also of no words, `unit * unit`)
```

and one `At s r base p ws` ("the words `ws` are at place `p`, by register `r`, the block at `base`"):

| place | `At` says |
|---|---|
| `absent` | nothing (`ws = []`; the register is unspecified) |
| `in-reg` | `reg s r ≡ w` (`ws = [w]`) |
| `by-ref` | `reg s r ≡ base` and the words are at `base` |

The argument is `At s arg (reg s arg) (place a) ws`. The answer is `At s' ret (reg s dst) (place b) ws`: a block answer
is written at the destination the caller named in the *pre*-state, and the callee returns that address in `ret`, as C's
`sret` does on SysV. So for every place **the register holds the value's handle**: the word itself, or the address of
the words. One definition serves both directions; the threshold is stated once, in `place`, and the windows (§2.5) are
derived from it (`inMemory (place b) (words b)`).

**Placement is by kind, as D447 has it, not by word count.** A scalar generator is its word; a composite is a block,
even of one word (`Bool = unit + unit` is passed by reference). Revision 1 proposed word count, which would put `Bool`
in a register; review 3 showed that conflicts with the abstract machine (`SMCore.in-memory?`, `fits-in-reg?`,
`decode-at` D398, `call-sigop-val`, VEmit's `r-sigop` marshalling, `ReadTypedAdequate`), i.e. a change at the bottom of
the cone plus codegen, for one-word compounds only. By kind is principled too (generators by value, composites by
their block, no-word values not at all) and needs neither. **D447 stands; D382's class rules are replaced** (nothing
implements them).

Each operation has a plain C prototype under the platform's C convention (`word_t` = `uint64_t` on x86-64 and riscv64,
`uint32_t` on x86-32, which uses `__attribute__((fastcall))`):

| argument | answer | prototype |
|---|---|---|
| scalar | scalar | `word_t f(word_t a)` |
| block | scalar | `word_t f(const word_t *a)` |
| scalar or block | block | `word_t *f(A a, word_t *dst)` (returns `dst`; `A` as in the rows above) |
| no words | block | `word_t *f(word_t unused, word_t *dst)` (the first parameter is a dummy, so `dst` stays second) |
| any | no words | as above, returning `void` |

A C function written to D382's struct-by-value rules (a `Float` in `xmm0`/`fa0`/`st0`, a two-word struct in two
registers) is reached through a wrapper stub, which owes `Tracks` like any stub. No generic "adapter lemma" is claimed
(revision 1's §2.7 pasting claim is withdrawn, §10). This keeps the C struct rules out of the Spec and keeps a
floating-point register file out of the CPU models, which have none.

### 2.4 The precondition: the argument together with the answer's destination

`Asks a b s v` is over **A ⊗ Dst_b**, not over A: a block answer is written where the caller says, so the destination
is part of the question. It holds when

- `argument`: `s ⊩ᵃ a ∋ v`, i.e. `Σ ws. Layout a v ws × At s arg (reg s arg) (place a) ws`;
- `sp-aligned`: `sp` is a multiple of `sp-align-words` words;
- `arg-aligned`, `dst-aligned`: the address of a block *that has a word* is word-aligned;
- `stack-own`, `arg-own`, `dst-own`: the stack window, the argument block and the destination block are the program's;
- `arg-apart`: the argument block is apart from the stack window (otherwise a stub that pushes would corrupt its own
  input);
- `dst-apart`: the destination block is apart from the argument block and from the stack window (C `restrict`).

### 2.5 The postcondition, and the frame as its own conjunct

A callee is `Callee = State → Outcome`, with three outcomes:

```agda
data Outcome = returns State | halts | exhausts
data Post b s f : Outcome → Set where
  answered  : (p : NotEmpty b) → s ⨾ s' ⊩ʳ b ∋ readAt tn b (f p) → Frame b s s' → Post b s f (returns s')
  no-answer : ¬ NotEmpty b → Post b s f halts
  ran-out   : Post b s f exhausts
Tracks a b f c = ∀ s v → Asks a b s v → Post b s (f v) (c s)
```

The totality condition is in **one place**: a callee answers exactly when an answer exists, and that is not a
consequence of `void` being initial (revision 1 said so; it was a clause, and `void-initial` was vacuous: both are
gone). `ran-out` is the out-of-memory end: `Spec.Trace`'s `⊑` already lets any run end `exhausted` at any point
(D374), so a callee that runs out (an allocation stub whose `mmap` fails) is honest, not a breach. The answer is read
at the target (`readAt`, D397): the world is width-free, the register is not.

`Frame b s s'` is a separate conjunct of `answered`, and says:

- `resumes`: `s'` continues after the call;
- `regs`: every register in `preserved = sp ∷ others` holds what it held;
- `memory`: every **aligned** word of `Owned` memory outside the stack window and the destination window holds what it
  held. The stack window is `stack-words` words below the pre-call `sp`; the destination window is the answer's block.

Nothing else is said: caller-saved registers and flags hold *some* words; memory that is not `Owned` may change. The
proof has to hold whatever the callee chose (S3): demonic choice by universal quantification, no havoc value.

**Word granularity.** Revision 1 read a word at any *byte* address. On a byte-addressed CPU the word at `base−1`
overlaps a window at `base`, so its frame forbade the very write the answer needs, and `Conforms` would have been
unprovable for real stubs. Now `load` is read only at aligned addresses, windows are unions of aligned words, and a
write of any width changes only the aligned words it overlaps, so a frame over aligned words is a frame over every
byte. The models' memory (`Addr → Maybe Word`, keyed by address) instantiates `load` directly.

This is a tracking relation (a Hoare triple over `Asks` and `Post`), and is named so (`Tracks`). Revision 1 called the
encodings assemblies and the call a realisability square; without an identity tracker and composition of callees
(a `Callee` resumes "after the call", so `c₁ ; c₂` does not start `c₂` at a call) that vocabulary was not earned, and
it is dropped.

### 2.6 What `Owned` is

`Owned` is **the calling program's own memory**: its region (heap and stack) and its own image sections. It is
*not* the whole image. Review 2 showed why: the seL4 `start` stub writes the Host's `.bss`
(`Program.x86_64:71-74`: `once_sel4_program_tcb`, `once_sel4_program_arg`; `Program.riscv64:85-88`), and in a
multi-program image (`examples/seL4/Echo`, `Exhausted/Monitor`) other threads write the Host's tables
(`once_sel4_program_regions`) while the caller is blocked in `seL4_Call`/`Recv`/`Wait`. The Host's mutable state is
the platform's, not the program's, so it is not `Owned`, and a stub may change it. The obligation this puts on the
compiler (S2/S4): compiled code does not keep a value in Host-mutable memory across an external call. It does not
today; the S2 sweep checks it. Where the image and region lie is the platform contract's business (§7); `Owned` is its
one interface.

### 2.7 The event is the question, the answer is the world's move

For an operation the observable event `eventOf o v` is **not** part of the callee's obligation. The machine observes it
at the call by reading the argument place (`decode-arg`, D383), and `decode-asks` (proved) says that what it reads is
the value the caller asked at. The callee tracks the world's *answer*. What the event means outside the process
(bytes on stdout, an exit status) is the interpretation's semantic contract (D061).

### 2.8 What is not covered, stated

- **The environment ending the run at an inhabited answer type.** Linux `raise` with a terminating signal, `kill` of
  the own pid, `pause`, a write killed by `SIGPIPE`, seL4 `Recv`/`Wait` with no sender, `TCB_Suspend` of the caller.
  `Spec.Observation`'s world answers whenever an answer exists, and `Tracks` follows it. Such a run is outside the
  model, as a process killed from outside is outside any verified compiler's statement. It is a **platform-contract
  clause** (§7): *the environment does not end or indefinitely block the run at an operation whose answer type is
  inhabited*. The alternative, a `Spec.Trace` end "ended by the environment" (or reading a never-answered block as a
  prefix), is a Spec change to `Spec.Trace` outside this ABI addition, so it is recorded for the user (D767), not made.
- **FFI in.** `Tracks` is direction-neutral, but S1 states only the obligation of code Once calls (`Conform`). That a
  compiled library export tracks its meaning under κ (so a C client can call it) is the dual statement, with the
  export as `c`; it is plan 0.137's, not claimed here.

---

## 3. The decisions (D767), each with its principle

| # | Decision | Principle |
|---|---|---|
| D1 | **Products are flat** (D381 confirmed). The nested Linux 3-tuple stubs, `socket` and `lseek` on x86-64 and riscv64 (the only `Int * Int * Int` signatures in `Syscalls.once`; x86-32's `Syscalls.x86_32` has only `exit0`, `exit`, `fd_dup`), change to flat. | The flat layout is strict monoidal on (×, 1), proved (§2.2); the nested one is not. |
| D2 | **Placement by kind** (D447 kept): scalar in the register, no-word value not passed, any other value by reference. One `At` for arguments and answers; a block answer's address is returned in `ret` (sret). Argument = 1st integer-argument register, destination = 2nd, answer = integer return register. **[replaces D382's class rules]** | One rule, stated once (§2.3); every op has a C prototype; no FP register file; no change to the abstract machine's classification. |
| D3 | **The totality condition in one place** (`Post`): answer iff an answer exists; plus `ran-out` (D374). `Unit` = no words, so its answer leaves `ret` unspecified. | Matches `Spec.Observation` and `Spec.Trace`'s `⊑` exactly; no special case. |
| D4 | **Block answers are written at `dst`**, its own register, its window disjoint from the argument's and the stack's; `ret = dst` on return. **[amends D451: `dst` is not the return register on entry; no overlap]** | Destination passing (D451, D147), with the domain A ⊗ Dst_b (§2.4). `ret = dst` is the C sret rule and is what today's stubs do (S0). |
| D5 | **One stack window per target**: 64 words below the pre-call `sp` (return address included). Replaces `sigop-call-words = 5`. | The callee's resources are part of its interface. Measured: riscv64 ≤ 34 words, x86-64 seL4 CNode/TCB 34, x86-32 about 28, Linux ≤ 20. A per-op grade is a later refinement. (Superseded by D797: each stub declares its words, `#once stack`.) |
| D6 | **Preserved = sp ∷ the platform's callee-saved set** (riscv64 with `gp`, `tp`); everything else, flags included, unspecified. | Assume what the boundary really guarantees (plan 0.110's shape). |
| D7 | **`sp` 16-aligned at the call** on all three targets. | The platform C value. Codegen: frames containing an external call round to 16 (approved at merge). |
| D8 | **Memory**: the callee may write the stack window, the destination window and memory that is not `Owned`; `Owned` = the calling program's region and own image, not the Host's mutable state (§2.6); word-granular frame (§2.5). | The frame rule, honest about seL4's Host. |
| D9 | **Pure FFI uses the same `Tracks`** with `Model.valueᵐ` (`WellFormedDecl`: inhabited codomain, so `no-answer` never applies) and no event. | An external call is external whether or not it is effectful (G3). |
| D10 | **The model's external step is a parameter**: the implementation's callee, under ∀ I. | `CorrectCompiler` already quantifies over implementations: demonic choice by ∀. |
| D11 | **The Spec states the convention record; the instances live in the target layer** (`Once.Target.<arch>.ABI`), as `Spec.Numerics` / `Target.Arch.arch-numerics` do. | The Spec stays arch-free; arch facts are instances (the arch-placement rule). |
| D12 | **The environment ending the run at an inhabited answer is a platform-contract clause** (§2.8), not a `Post` outcome. | Changing `Spec.Trace` is outside this addition; the clause states honestly what Linux/seL4 can do. |

The concrete conventions (`Once/Target/<arch>/ABI.agda`):

| | x86-64 (SysV) | x86-32 (fastcall) | riscv64 (LP64) |
|---|---|---|---|
| word | 8 | 4 | 8 |
| argument | `rdi` | `ecx` | `a0` |
| destination | `rsi` | `edx` | `a1` |
| answer | `rax` | `eax` | `a0` |
| preserved | `rsp rbx rbp r12 r13 r14 r15` | `esp ebx esi edi ebp` | `sp gp tp s0`–`s11` |
| stack window | call-words (1) + the stub's declared words | call-words (1) + the stub's declared words | the stub's declared words (D797) |
| `sp` alignment | 2 words (16 B) | 4 words (16 B) | 2 words (16 B) |

- The argument registers are today's `Input1` on x86-64 (`rdi`) and x86-32 (`ecx`). riscv64 moves from `t0` to `a0`,
  which the Linux stubs read: the fix of the riscv64 `--vcode` regression.
- x86-64 and x86-32: the models' register files are the whole integer files, so the convention is over
  `PhysReg.Reg`. riscv64: the model lacks `gp tp s5`–`s11 t5 t6`, so the convention is over the whole file `GPR` and
  `fromPhys : PhysReg.Reg → GPR` embeds the model's (**`fp` is `s0`**: a real preserved register in the model, which
  `raise`'s `s0` write breaks; S2 fixes the stub). For the registers the model lacks, `Frame.regs` holds trivially on
  the model; that a *real* stub keeps them is guaranteed only by the S2 stub sweep (a gate), which S0 calls TRUE BY
  LUCK today. This is stated, not called sound.

---

## 4. The Agda (S1, checked)

All `--safe` in the Spec; no postulate, no `with`, no renaming/hiding/public. The old `Spec.ABI` (indexed on
`Base ∅ₖ A`, with D382's `PCS`/`Class`/`Loc`/`argument`/`answer`, imported only by `Once.Spec`) is replaced.

- **`Once.Spec.ABI.Layout`**: `words`, `Layout` (on `BTy`), `readWords` (with its two combinators `after`, `both`).
- **`Once.Spec.ABI`**: `Machine`, `Convention` (`preserved = sp ∷ others`; `sp-align-words`), `Place`, `place`,
  `inMemory`, and `module Call M κ tn`: `Aligned`, `WordsAt`, `At`, `_⊩ᵃ_∋_`, `_⨾_⊩ʳ_∋_`, windows, `Asks`, `Frame`,
  `Outcome`, `Callee`, `Post`, `Tracks`, `loadWords`, `wordsOf`, `decode-arg`.
- **`Once.Spec.ABI.Conform Σ`**: `Callees` (one per declaration: `op : History → Op Σ → Callee`, `fun`, `const`) and
  `Conforms I cs` (every callee tracks its declaration's meaning in `I`).
- **`Once.Target.{X86-64,X86-32,RiscV64}.ABI`**: `sysv-x86-64`, `fastcall-i386`, `lp64-riscv64` (+ riscv64's `GPR`,
  `fromPhys`).
- **`Once.ABI.Laws`** (not Spec: proofs, checked, never trusted): `layout-length`, `layout-total`, `words-unit`,
  `words-*`, `layout-assoc`, `layout-unitˡ`, `layout-unitʳ`, `layout-read`, `unit-arg`, `decode-asks`. It uses
  `Once.Float.EncodingLaws.decode-encode` and `Metatheory.Float.Range.fitV-inRange`, which is why it is outside the
  Spec (the Spec imports only the Spec, plan 0.114).

`Once.Spec` imports the three Spec modules under "What a value looks like where it crosses a boundary, and what code
called there owes".

---

## 5. Each S0 finding, resolved

| S0 finding (plan 0.111 §6) | Under the ABI | Where it is fixed |
|---|---|---|
| riscv64 argument `t0` (model) vs `a0` (Linux stubs) | `arg = a0` | Emitter at `call-sym`; `Test/Emit.riscv64` and every seL4 riscv64 stub read `a0` (S2). |
| 3-tuple stubs read nested (x86-64, riscv64: `socket`, `lseek`) | D1: flat | `Syscalls.{x86_64,riscv64}` read `0,8,16(arg)` (S2). |
| Structured answers: `ret-call` writes a register, the stub writes memory | D4: `dst`, `ret = dst` | Model: S3. Stubs read the buffer from `rsi`/`edx`/`a1` and return it in `rax`/`eax`/`a0` (S2). |
| Caller-saved registers clobbered (all arches) | D6: unspecified | S3: the abstract step and `FlatCorr` stop claiming `Input1` after a call (§6 S3a). |
| riscv64 `raise` writes `s0` (= the model's `fp`) | D6: `s0` preserved | Stub fix (S2). |
| Stack room 5 words vs measured up to 34 | D5: 64 words | `sigop-call-words` → `stack-words κ` (S2). |
| Alignment by luck | D7: 16 | Frame rounding (S2, codegen). |
| Flags kept (x86-32) | unspecified | S3. |
| Entry layout by luck; Host's `.bss` written by `start` | `Owned` = the program's own memory (§2.6) | Platform contract and runtime verification (plan 0.111 §5). |
| `Math/{Int,Float}.riscv64`, six `.x86_64` files do not assemble | rewrite to the convention | S2, plus the assemble gate. |

---

## 6. The steps that follow (summary; the per-module list is plan 0.111 §7)

**S2: the implementation gains its machine half.** There is no `Implementation` record in `Once.Compiler`; the apex
instance is `Adequacy/SpecApex.agda`, `Implementation = Obs.Interp`, with `exec arch Σ J bytes = VC.exec (toInterp …
J) arch bytes`. S2 makes it a record `{ interp : Obs.Interp Σ ; callees : ∀ arch → Callees … ; conforms : ∀ arch →
Conforms … interp (callees arch) }` and carries `callees` through `VC.exec`, `FileRun`, the `TraceLoop` records, down to
each arch's `ret-call` field (e.g. `X86-64/ConcFlatSim.agda`), which today is built from the FrameSemantics world
(`fs-interp FS`). Each CPU model instantiates `Machine`. Emitter, stubs and gates as §5.

**S3: `ret-call` is the implementation's callee, and the abstract machine follows the ABI.** Not only the `RunTrace`
files: `FlatCorr` (`FlatCorrespondence.agda`) has unconditional `in1-eq` and `out-eq`, and the abstract sigop step
(`SigOpFrame`, `SMCore`) keeps `Input1`. `Input1` (`rdi`, `ecx`, `t0`) is caller-saved on **all three** arches, so
`in1-eq` after a call is unprovable on each. S3a changes this at the bottom of the cone; S3b–d follow the red up. With
`ret = dst` (D4) `out-eq` stays provable after a block answer (`Output` is `rax`/`eax`/`a0` = `ret`, holding the
buffer as `SMCore` says); after a no-word answer (`Unit`, a no-word product) `Output` is unspecified and S3a makes
`out-eq` follow.

**S4: `external-sigop-contract` a theorem, ×3**, by D080's split: (a) internal; (b) the model's observation is
`eventOf o (decode-arg s (arg o))`, from the emitter's `call-site-asks` and `decode-asks`; (c) `CompiledCorr` after the
call from `Post.answered`. (c) needs that every value live across an external call is in a preserved register or in
`Owned` memory outside both windows. With today's register roles this holds **without G3**: the compiler's registers
other than `Output`/`Input1` are preserved (x86-64 `rbx rbp r12`–`r15 rsp`; x86-32 `ebx esi edi ebp esp`; riscv64
`s1`–`s4 sp`, with `fp` = `s0`; `ra`, which the call itself writes, is spilled by each function's prologue, `AbstractToRiscV.agda:299`, re-checked in S4). So S4 does not wait for G3.

**S5: gates and probes** (the apex red on an x86-64 value kept in `rdi`/`r8` across a call, an x86-32 model callee
clobbering `edx`, a riscv64 emitter passing in `t0` only, the frontier inside the stack window).

---

## 7. What stays trusted

After S4 the apex rests on: **the CPU semantics** (with the encoder after the merge, the encoding too); **the platform
contract** (accepted, the user 2026-12-10: "outside main"): the entry state, what `syscall`/`ecall`/`int 0x80` do,
where the image and region lie (which `Owned` names, Host mutable state excluded), and **that the environment does not
end or indefinitely block the run at an operation whose answer type is inhabited** (§2.8); and **the logic**.
`Conforms` is a hypothesis of the apex (∀ I), discharged per (operation × target) by proof from the CPU semantics of the
stub plus the syscall contract (D061). The naming step (symbol ↦ declaration) goes with plan 0.163.

---

## 8. For the user's review at merge

1. **The Spec change** (`make spec-approve` is the user's; until then `spec-freeze --gate` reports the four files).
2. **D2 replaces D382's class rules** with the word convention; **D447 stands** (placement by kind).
3. **D4 amends D451**: `dst` its own register, disjoint windows, `ret = dst` on return.
4. **D5** 64 words uniform; **D7** 16-byte alignment (a codegen change, with the freeze diff).
5. **D11** instances in the target layer; riscv64's absent registers rest on the stub sweep.
6. **D12 / §2.8**: the environment-ends-the-run clause is platform contract; the alternative is a `Spec.Trace` change.
7. **Not taken**: the sum-of-products layout (§2.2); word-count placement (§2.3).

---

## 9. D767

The entry is in `docs/compiler/decision-log.md`.

---

## 10. The reviews of revision 1, point by point

**Review 1 (category theory).**
1. Strict monoidal functor asserted, not stated → called a monoidal relation; `layout-assoc`, `layout-unitˡ`,
   `layout-unitʳ`, `words-unit`, `words-*` proved (`Once.ABI.Laws`), §2.2.
2. "A canonical iso costs no code" too strong → restricted to (×, 1); the coproduct isos and symmetry named as not free;
   SOP normal form recorded, not taken, §2.2.
3. The domain depends on `b`; Asm vocabulary unearned → `Asks` stated over A ⊗ Dst_b (§2.4); `Frame` a separate
   conjunct; "assembly/realisability" dropped, `Tracks` named a tracking relation (§2.5).
4. Pasting claim unbacked → withdrawn; a C struct-by-value function is reached through a stub that owes `Tracks`
   itself; D382 is replaced on its own grounds (nothing implements it; no FP register file), §2.3.
5. "Void halts is a consequence" false; `void-initial` vacuous → totality in one place (`Post`), no terminal/initial
   claim, `void-initial` deleted, §2.5.
6. Rules stated more than once → one `Place`/`place`/`At`, windows derived via `inMemory`; `CalleeSaved` removed;
   `preserved = sp ∷ others`, §2.3, §4.
7. Byte addresses vs words → `load` at aligned addresses (Maybe), `Aligned` in the frame and in `Asks`, §2.5.
8. `arg` vs stack window → `arg-apart` and `arg-own` in `Asks`, §2.4.
9. Exponentials, FFI in → first order stated (§2.1); FFI in stated as not covered (plan 0.137), §2.8.
10. Kleisli wording → history-indexed function (§2.1); `Kept × Footprint` heuristic removed; C prototype table fixed
    (§2.3).

**Review 2 (stubs and Hosts).**
1. `Owned = image ∪ region` false (seL4 `start`, Host tables) → `Owned` = the calling program's own memory, Host mutable
   state excluded; checked `Host.x86_64:82-87`, `Host.riscv64:61-65`; §2.6.
2. "halts exactly when empty" false for raise/kill/pause/SIGPIPE/Recv → platform-contract clause (§2.8, §7, D12);
   `ran-out` added for out-of-memory ends.
3. riscv64 has `fp` = `s0` → `fromPhys fp = s0`; absent registers rest on the S2 sweep, stated; checked
   `RiscV64/PhysReg.agda:26-33`; §3.
4. Scope nits → D1 lists `socket`, `lseek`, x86-64 and riscv64 only; checked `Syscalls.once:81,132` and
   `Syscalls.x86_32` (`exit0`, `exit`, `fd_dup`).
5. C prototype → table fixed (§2.3), with the dummy first parameter for a no-word argument.

**Review 3 (provability).** (The review text reached this revision cut off inside item 5, at "The square has no
out-of"; read as the out-of-memory outcome, which `ran-out` adds.)
1. S2 targets a nonexistent record → S2 rewritten over `SpecApex`'s `Implementation = Obs.Interp` and the chain down to
   `ret-call` (§6; plan 0.111 §7 per module); checked `SpecApex.agda:116-121,216`.
2. `in1-eq`/`out-eq` → S3a at the bottom of the cone (all three arches, x86-64 included); `ret = dst` keeps `out-eq` for
   block answers; checked `SMCore.agda:1655-1660,1944-1948`.
3. D447 amendment conflicts with SMCore → withdrawn; placement by kind (§2.3).
4. S4(c) depends on G3 → it does not: today's roles keep every live value in preserved registers (§6).
5. Out-of-memory outcome → `ran-out` (§2.5).
