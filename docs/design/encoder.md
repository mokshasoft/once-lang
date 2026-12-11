# Encoder: making `as-faithful-<arch>` a theorem

status: DESIGN (2026-12-10; revised the same day after its verification, Appendix A). **Decided (the user,
2026-12-10): the encoder is done AFTER the merge** of branch `0.146-linear-core-4`, as its own plan started from
master; this document is that plan's input. The route (§4) and D1–D4 (§8) are still the user's. **Option (B) of
D765 (modular CPU models) goes with the encoder** (§5): D765 took (A), a reached-state invariant beside
`CompiledCorr`, on the branch.
relates: plan 0.111 §5 (the trusted-base target), plan 0.163 (structured symbols), plan 0.107 / D262 (the
`as-faithful` trust law), D272 (`as-faithful` was once ⊥), D765 (`RegRange` restated; option B deferred here),
`GOAL.md` "Verified, without axioms" and "Three compile times", the `<arch>-runtime` postulate (the runtime objects;
no plan exists for it yet: plan 0.111 §5 only says "provable, to plan").

## 0. Summary

The user's target (plan 0.111 §5) is that only the CPU semantics is trusted, and that it includes the instruction
encoding. Today three postulates per arch stand where the bytes are made: `decode-<arch>`, `assemble-<arch>` and
`as-faithful-<arch> : ∀ F → AsmWF F → decode (assemble (print F)) ≡ just F`.

`as-faithful` carries more than "the printer and `as` are right". The program it decodes to, `RF.Image`, runs on a
symbolic machine. That machine's pc is an instruction index. Its labels are instructions. Its memory holds whole words.
Its arith blocks run as `XInstr` payloads. The hardware has none of this. So `decode` cannot be the ISA's decoder,
because bytes do not contain an `Image`. The postulate also hides a representation change and every macro expansion
the printer makes (§1.2). Whichever way the bytes get made, the target therefore needs the same core:

- **L0**, a byte-level CPU model per arch (fetch, decode, execute). This model is the trusted base, and its decoder
  is the encoding.
- **L1**, today's `Image` machine. It becomes a proved abstraction of L0.

The options differ in what produces the bytes and in how they are tied to L1:

1. Once encodes the instructions and writes the ELF itself.
2. The system `as`/`ld` stay, and each build is checked by decoding what they produced.
3. Hybrids of the two.

**Recommendation: option 1, reached through 3b (Once writes a relocatable `.o`, `ld` links it with the runtime
objects), with option 2's check used as the test oracle during migration.** The
recommendation rests on four facts:

- Option 1 proves everything at the compiler's compile time. `GOAL.md` says no proof obligation may surface when a
  user compiles a program.
- It removes the toolchain from the trusted base, which the TCB0 end state requires.
- It makes the bytes reproducible. Today they depend on the toolchain's defaults (§1.2b).
- It costs about the same as option 2, because the L0 model and the L1→L0 simulation dominate both.

## 1. What is trusted today (measured 2026-12-10)

### 1.1 The postulates

`formal/Once/Adequacy/CPU/{X86-64,X86-32,RiscV64}.agda`, per arch:

| postulate | meaning |
|---|---|
| `decode-<arch> : List Byte → Maybe RF.Image` | "the CPU's decoder", but its codomain is the symbolic `Image` |
| `assemble-<arch> : String → List Byte` | GNU `as` (and implicitly `ld`) |
| `as-faithful-<arch>` | `decode (assemble (print F)) ≡ just F` for every `AsmWF F` |

`Adequacy/CPU/Interface.agda` uses them only through `exec-print`, and `Adequacy/Compile.agda` uses them only through
`exec-file`/`file-bytes`. The trust is concentrated in one place (D262), which makes it easy to replace.

### 1.2 What `as-faithful` actually carries

a. **The printer's text against the GNU syntax.** This covers `RF.print`, `instrToLine`/`showInstr`, `emit-payload`,
   the `.extern`/`.bss` lines and `AsmSym` validity (D272).

b. **`as`'s encoding choices.** Measured with binutils 2.44 on this machine:
   - x86 branch relaxation (`jmp` to a near label is `eb fe`, rel8), and imm8 or imm32 picked by value
     (`add $8,%rsp` is `48 83 c4 08`; `add $1000,%rsp` is `48 81 …`).
   - Displacement size.
   - **riscv branch relaxation by `as`.** A B-type conditional branch (`beq`, …) whose target is out of its ±4 KiB
     range is rewritten by `as` into the inverted branch over a `j`: a `beq` to a label about 8 KiB away assembles
     to `bne +8; j far` (verified 2026-12-10). This is `as`'s own relaxation and happens whatever `ld` is told;
     `--no-relax` (§1.2e) only turns off *linker* relaxation.
   - riscv pseudo-instruction expansion. `li rd, imm` with any `ℤ` takes up to 8 instructions, `call` becomes
     `auipc`+`jalr`, and `lla`, `mv`, `j` and `ret` are expanded too.
   - **Whether riscv code is compressed (RVC) depends on the toolchain's default `-march`.** This machine's
     `riscv64-unknown-linux-gnu-as` reports `rv64imafd` with no C, and `li a0,0` is 4 bytes. A toolchain that
     defaults to `rv64gc` emits 2-byte forms. The CLI passes no `-march`, so the bytes of a riscv64 binary depend on
     which `AS` is installed.

c. **The representation change.** The L1 machine (`CCC/Target/<arch>/Semantics.agda`) differs from the hardware in
   these ways:
   - `pc` is an instruction index, and `label`, `local-1` and `local-2` are instructions that cost a step.
   - Code addresses are indices: `lea rip+label` / `lla` load `find-label`'s index, and `call` pushes `pc+1`.
   - riscv `auipc` computes `pc + imm·4096` over an index.
   - `Memory = Addr → Maybe Word` is word-granular, so a write at `a` does not touch `a+1`.
   - `rip+sym` / `lla-sym` evaluate to the constant `heap-base + d`.
   - On x86, `add`/`sub` set `cf = false`, and `updateFlags` models only zf.
   - `call-sym` halts. What an external call does comes from the postulated `call-at-<arch>`/`ev-<arch>`.

   For these to be faithful, the bytes would have to run like the `Image` under a relation between indices and
   addresses, and between words and bytes. Nothing states or proves that relation today.

d. **Arith blocks run as payloads.** `run-trace-<arch>` dispatches `block-env (blocks F)` and gives each `XInstr`
   its meaning through `val-<arch>`. The printer expands one `XInstr` into an idiom:
   - x86-64 `Xdiv-safe-rrr` becomes `movq/cqto/idivq/movq`.
   - `Xsdiv-pow2-rri` becomes a six-instruction sign-bias sequence.
   - Float operations get NaN canonicalisation, and `Xfcmp` gets a flag-to-word sequence.
   - **Not all idioms are straight-line.** The guarded div/rem idioms (`Arith/Backend/X86-64/Emit.agda`, around
     line 270) contain local numeric labels (`2:`, `3:`) and a `jmp`: an `XInstr` payload has internal branches,
     which the encoder must lay out (and relax, where a target can be far) and the L1→L0 lemmas must simulate as
     control flow inside one L1 step.

   `Arith/Backend/X86-64/Emit.agda` calls this "the same trusted-printer seam". The float part is also the named
   `float-xinstr-sim` residual.

e. **Linking.**
   - `ld` runs with `--no-relax` on riscv64 and `-m elf_i386` on x86-32.
   - **On riscv64 `ld` resolves every intra-function branch and code address, not only the external calls.** With
     binutils' default `-mrelax` (the CLI passes no `-mno-relax` to `as`), `as` leaves relocations even for near local
     labels inside Once's own code: `R_RISCV_BRANCH` on `beq`/`bne`, `R_RISCV_JAL` on `j`, and
     `R_RISCV_PCREL_HI20`/`R_RISCV_PCREL_LO12_I` plus `R_RISCV_RELAX` on `lla`. `--no-relax` stops `ld` from
     shrinking those sequences, but `ld` still computes every one of those offsets. So today's riscv trust in `ld` is
     trust in its application of these relocation kinds at every branch and code address, which `as-faithful` also
     hides. (On x86 `as` resolves branches to local labels in the same section itself, as measured above; which of
     Once's other symbols it leaves to `ld` is measured at S0.)
   - `objcopy --redefine-sym` renames `once_main` to `once_program_<n>`, and the impl files' clean names to the
     mangled ones.
   - The Host objects (`Strata/Hosts/*/Host.<arch>`, 971 lines in total) and the impl objects
     (`Strata/Interpretations/**/*.<arch>`, 4888 lines for x86-64) are hand-written assembly. Their meaning is the
     separate `<arch>-runtime` postulate.

**Consequence.** While `decode` stays postulated, `as-faithful` is consistent only by fiat, and D272 found it ⊥ once.
Making only `decode` concrete (bytes → `Image`) would need it to undo linking, relaxation and macro expansion. That
is option 2's checker (§3.2), not a CPU decoder.

## 2. The target, stated

**L0, trusted (the CPU semantics, with the encoding).** Per arch:

- `State₀`: the general registers, the flags the ISA defines for the instructions in use, byte-addressed memory, and
  `pc` as a byte address. On x86 it also holds the xmm registers that the float idioms touch. On riscv64 it holds the
  `f` registers.
- `decode₀ : Mem₀ → Addr → Maybe (Instr₀ × ℕ)`: the manual's encoding, as a partial function over the instruction
  forms Once emits. Any other byte pattern means no step, which is a fault and therefore an observable `halted`, as
  `ud2`/`unimp` are today. `Instr₀` is the real instruction set: no labels, no pseudo-instructions, and immediates and
  displacements at their encoded widths.
- `exec₀ : Instr₀ → State₀ → Maybe State₀`, reviewed clause by clause against the SDM or the RISC-V manual. That is
  today's review convention, now over the real machine.
- `step₀ s = decode₀ (mem s) (pc s) >>= λ (i , n) → exec₀ i (s with pc advanced by n)`.

The trusted review surface becomes the decoder table plus `exec₀`. A partial decoder over Once's subset is smaller
than a full one, and that is enough: an unmodelled pattern faults and never silently means something.

**The platform contract (already accepted as trusted, plan 0.111 §5).** The loader maps the ELF's `PT_LOAD`
segments at their addresses and enters at `e_entry` with `sp` in a stack region. Bare metal and seL4 make the same
statement over their own memory maps. Today's `stack-span` and `stack-top-in-stack` belong here. This is the only
fact about loading, and it is stated over an ELF, never over the compiler's output (the D261 rule).

**L1, proved: today's `Image` machine.** The theorem that replaces `as-faithful` is this. For every `F` with
`AsmWF F` (and the premises Certified already carries), every interpretation `ι` and the bytes `B` the build
produces, the L0 trace of the loaded `B` equals `run-trace ι F`. `exec-file` keeps its shape. `exec` becomes the L0
run over the loaded ELF, and `decode-<arch>`, `assemble-<arch>` and `as-faithful-<arch>` are deleted.

**The core is the same for every option.** It has three parts:

- L0 per arch.
- The L1→L0 simulation. This is generic over an arch record, as `feedback-arch-code-placement` requires, and it
  carries:
  - the code-address relation, index `k` ↦ `base + off(k)`;
  - the memory relation, word `a` ↦ 8 (or 4) little-endian bytes at an aligned address;
  - the flags relation, on x86 only;
  - closure code pointers stored in memory, which are addresses under the same relation;
  - the call/`ret` return-address relation.
- Per arch, one simulation lemma per L1 instruction or macro: `XInstr` idioms, riscv `li`/`call`/`lla` expansions,
  and the block `subq/…/addq/ret` frame.

## 3. The options

### 3.1 Option 1: Once encodes and writes the ELF

Once computes the layout and the bytes itself:

- `size : Instr → ℕ` and `encode : Instr → Addr → (Label → Addr) → List Byte` per arch.
- A layout pass that is generic over the arch record and maps `Image → (offsets, bytes)`.
- Branch relaxation as a monotone fixpoint (start with every branch short and grow the ones that do not reach). This
  matches `as` byte for byte. On x86 it chooses rel8/rel32; on riscv64 it rewrites an out-of-range B-type branch
  into the inverted branch over a `j` (§1.2b), exactly as `as` does; it also lays out the local branches inside the
  `XInstr` idioms (§1.2d).
- A static ELF writer (`ET_EXEC`, a few `PT_LOAD` segments, a symbol table for debugging only).

Per arch it proves `decode₀ (encode i a L) ≡ just (i₀ , size i)` for each emitted form. Each such lemma is local, and
a pattern match on the form proves it. Together with the layout, this gives
"at `off(k)` the bytes decode to instruction `k`, resolved".

- **Trusted afterwards:** L0 (with `decode₀`) and the platform contract. Neither `as` nor `ld` is trusted for Once's
  code.
- **Proved:** the encoder round trip, the layout, relaxation, the L1→L0 simulation and the ELF writer's segment
  placement. The writer's part is a theorem that the bytes at vaddr `v` of the loaded image are the layout's.
- **The runtime objects (Host, impl files)** need one of two choices, D4 in §8:
  - (a) Port them to `Image`s in Once's instruction AST. The same encoder handles them, and this also starts
    discharging `<arch>-runtime`.
  - (b) Keep `as` for them as an interim, emit a relocatable `.o` for Once's code (option 3b), and validate the
    link. 4888 lines of x86-64 impl assembly is real porting work, though much of it is syscall stubs.
- **Plan 0.163.** Symbols become addresses inside Once's own layout. `Sym` (`src c` / `blk d`) maps to an offset,
  injective because `Sym` is. The postulates `call-at-<arch>`/`ev-<arch>` ("which SigOp a call target is") are
  **plan 0.111 S4's**, which discharges them by its own route (symbol ↦ key through the resolved `CanonicalName`,
  the CLI rename the remaining trusted step); the encoder does not open a second route. After 0.111 the encoder's
  layout only has to preserve what 0.111's statement reads (each external call site's symbol), which the layout's
  inverse map gives. `symStr` survives only for the ELF symbol table and for the Host's
  `once_program_<n>` entry names. The `objcopy` renames disappear: Once writes the final names. `AsmSym` validity
  (D272) is moot for the code Once encodes. **0.163 should land first.** It changes no codegen, and it removes the
  string reasoning the layout map would otherwise inherit.
- **Runtime impact:** none if the encoder matches `as`'s choices (§1.2b), which is the S2 byte-diff criterion
  (§6). If it diverges deliberately (for example rel32 everywhere at first), x86 code grows by about 3 bytes per
  short branch. riscv64 **does** need relaxation: `--no-relax` turns off only the linker's, and `as` relaxes
  out-of-range B-type branches itself (§1.2b), so the encoder must do the same to match. RVC is off on this
  toolchain.
- **Compile time (program):** faster. No `as`/`ld`/`objcopy` processes start, and encoding is linear. MAlonzo
  `List (Fin 256)` is slow, so bytes should be `ℕ` below 256 or `Word8` at the FFI boundary. The final file write is
  one `ByteString` write in the CLI, which only copies bytes.
- **Compile time (Agda):** the round-trip lemmas are many small cases, so each arch's encoder gets its own module
  and each instruction family its own module (KEEP-GOING §4). Literal-byte normalisation must not run at check time:
  keep `encode`'s immediates opaque in lemmas, with no concrete-program comparison (D700).
- **Size (estimates, Agda lines):**
  - L0: x86-64 800–1300 (REX/ModRM/SIB decoding plus the SSE subset with bit-exact float semantics; the first
    estimate, 600–900, was low per the verification), x86-32 500–700, riscv64 300–400 (fixed formats plus D).
  - Encoder and round trip: x86-64 700–1000, x86-32 500–800, riscv64 400–500 (with B-type relaxation).
  - Layout, relaxation and the ELF writer: 600–900 generic.
  - L1→L0 simulation: 1500–3000 generic plus 500–1200 per arch. Float idioms are the largest per-arch part.

### 3.2 Option 2: keep `as`/`ld`, validate each build (translation validation)

The CLI still runs `as`/`ld`. A checker in Once, verified and extracted, then reads the **final executable**. It
parses the ELF, finds the Once code by its symbols, decodes it with the same trusted `decode₀`, and reconstructs an
`Image`: labels from the decoded offsets, payloads from the block symbols. It then checks that the result equals
`F`. Failure is a compile error.

- **Trusted afterwards:** L0 and the platform contract, the same as option 1. `as` and `ld` are untrusted: a wrong
  output is rejected, never believed.
- **Proved:** checker soundness, plus the same L1→L0 simulation. A pass yields the theorem's premise "the bytes at
  `off(k)` decode to instruction `k`".
- **Extra work over option 1:**
  - An ELF reader for the linked executable. Symbols are needed; relocations are not, because the final executable
    is already resolved. But on riscv64 that resolution is `ld`'s at every intra-function branch and code address
    (§1.2e), so the checker validates `ld`'s output everywhere, not only at external call sites: each decoded
    branch/`jal`/`auipc`+`addi` pair must land on the offset of the label the `Image` names.
  - **Recognisers for `as`'s choices:** both branch widths, imm8 and imm32, every `li` expansion
    (lui/addiw/slli/addi chains, proved to load the constant), riscv's relaxed out-of-range branch (`bne +8; j far`
    for a far `beq`, §1.2b), the idioms' internal branches (§1.2d), and RVC if a toolchain compresses.
  - The checker must accept whatever `as` legitimately emits. Option 1 decides each of these once.
- **Saved over option 1:** the encoder, layout and ELF writer. That is roughly the same amount of code as the
  recognisers and the reader.
- **Runtime impact:** none. The bytes are `as`'s.
- **Compile time (program):** slower. Every build adds the `as`/`ld` processes plus a parse, a decode and a
  comparison, all linear.
- **GOAL alignment: weaker.**
  - A proof obligation discharged at the program's compile time is what `GOAL.md` "Three compile times" warns
    against. The checker is verified code, not a proof, but a rejection is an error the program's author cannot fix.
  - The toolchain stays a dependency. The bytes still vary with the installed `as` (§1.2b), so a `rv64gc` toolchain
    turns into a compile error until RVC recognisers exist.
  - TCB0 ("no trust in any code") eventually needs Once to make its bytes anyway.
- **Plan 0.163:** only partly used. The checker maps ELF symbols back to `Sym` by parsing `symStr`, so injectivity
  is needed in the parsing direction too.

### 3.3 Other options

- **3a. `.byte` text.** Once encodes and the `.s` file holds `.byte` lines, so `as` only containerises them.
  Symbols are still `.globl` labels, and external calls are `.reloc` directives or `call sym` lines. This is option 1
  minus the ELF writer. The trust in `as` shrinks to copying bytes, which is still a trust unless the link is
  validated. On riscv64 it also removes today's intra-function relocations (§1.2e): the offsets are in the bytes, so
  `ld` no longer computes them. Possible as a stepping stone, but **not on the recommended route** (§4): 3b gives the
  same and drops `as` for Once's code as well.
- **3b. Once writes a relocatable `.o`, and `ld` links it with the Host and impl objects.** Once encodes its own
  `.text` and emits relocations only for external symbols (x86-64 `R_X86_64_PLT32`, x86-32 `R_386_PC32`, riscv
  `R_RISCV_CALL` with no `RELAX`). "Relocations only for external symbols" holds on riscv64 too, but only because
  Once picks every intra-function offset itself; today's `as` does not (§1.2e). The trust left is `ld`'s
  application of a few relocation kinds, and a link-level
  validation like option 2's, restricted to the relocated call sites, closes it. This is the **interim for the
  runtime objects** under option 1 (D4 (b)).
- **3c. An external verified encoder** (CakeML's HOL4 x86-64/RISC-V encoders, or Sail-generated decoders). This
  brings in trust in another prover and a translation, and it does not fit the Agda-only base or TCB0. It is
  rejected as an implementation, **but kept as a review aid**: differential-test `decode₀` against objdump and
  against Sail's decoder on every form Once emits.
- **3d. Status quo, honestly named.** Keep the postulates, and in `GOAL.md` rename them "the assembler and the
  linker" (they already are hypotheses there). This does not meet the user's target. It is listed as the baseline.

### 3.4 Comparison

| | 1 (Once encodes, writes ELF) | 2 (validate `as`/`ld`) | 3a (`.byte`) | 3b (Once `.o` + `ld`) |
|---|---|---|---|---|
| trusted: CPU + encoding | yes | yes | yes | yes |
| trusted: `as` | no | no | copies bytes (unless validated) | no (for Once code) |
| trusted: `ld` | no | no | yes (unless validated) | a few relocation kinds (or validated) |
| L1→L0 simulation | needed | needed | needed | needed |
| extra code | encoder, layout, ELF writer | ELF reader, recognisers | encoder, layout | encoder, layout, `.o` writer |
| binary changes | none if it matches `as` | none | none | none |
| program compile time | faster | slower | same | slightly faster |
| toolchain dependency | none (after the runtime is ported) | yes | yes | `ld` |
| `GOAL.md` (three times, TCB0) | aligned | weaker | stage | stage |

## 4. Recommendation

**Option 1, reached through 3b, with option 2's check as the test oracle at every stage.** (3a is not a stage of
this route, §3.3.) Neither option
saves the dominant cost (L0 plus the simulation). Option 1 then wins on four counts:

- **Proof at the compiler's compile time.** It is proved when the compiler is built.
- **Reproducible bytes.** No `-march`/relaxation defaults from the toolchain leak into a binary.
- **Faster program builds.**
- **No toolchain dependency.** Bare-metal and seL4 targets then need no cross binutils.

The oracle is the byte-level comparison of Once's encoding against `as`'s output, read off the object or the
executable by `objdump` in the test scripts. While `as` still exists it is a test, not a trust: the S2 criterion is
"0 bytes differ", in the spirit of `feedback-verify-emitted-by-asm-diff`.

## 5. Order relative to the other plans

- **Plan 0.111 first.** S1–S5 fix the false `external-sigop-contract`, and the ABI they put in the Spec is what L0's
  call/`ecall` clauses must respect. This design does not touch 0.111's files.
- **Plan 0.163 before stage S4** (§3.1 "Plan 0.163").
- **After the merge (the user, 2026-12-10).** Everything this design builds on (plan 0.111, the `Certified`
  premises under D765 (A), G3, …) lands on branch `0.146-linear-core-4` first; the encoder is a separate plan
  started from master after that merge, so it builds on the branch's CPU-model changes (plan 0.111 S3's `ret-call`,
  G3's riscv s5–s11) instead of conflicting with them. Its files (`Adequacy/CPU/*`, the CPU models, `CLI.hs`'s
  link step, a new encoder/layout/ELF layer) and its size warrant its own MERGE.md round.
- **D765 option (B), modular CPU models, goes with the encoder.** D765 refuted `Certified`'s `RegRange` (it bounds
  every register of every related model state; models are `ℕ`) and took (A) on the branch: a reached-state invariant
  `InRange s` carried beside `CompiledCorr`. (B) makes the CPU models modular as the hardware is (`lea`,
  `push`/`pop`/`call`/`ret` through `W.⊕`/`W.⊖`), a change to the trusted CPU semantics. The encoder changes that
  semantics anyway: L0 (§2) is the new trusted model, and it is modular by construction (byte memory, `w`-bit
  registers, wrapping arithmetic, byte-address `pc`). So (B) is not a second edit of today's models: it is L0, and
  today's `ℕ`-valued L1 becomes a proved layer whose non-modular steps (`rsp ± 8`, `r + d`, code indices) are shown
  to agree with L0's wrapping ones. That agreement needs exactly the no-wrap facts (A)'s `InRange` invariant and the
  `SlotAddrNoWrap`/`AddrNoWrap` premises already carry, so (A) is reused by S3's simulation, not thrown away. Once L0
  is the base, `InRange` for L0 states holds by the model; for L1 it remains the simulation's invariant.
- **`<arch>-runtime`** coincides with D4 (a). Porting the Host and impl files to `Image`s gives them L1 semantics,
  which is what discharging the `<arch>-runtime` postulate needs anyway. No plan for it exists yet (plan 0.111 §5:
  "provable, to plan"); the encoder plan's S5 would be its natural home.
- **`LitFits`, `SlotAddrNoWrap` and `AddrNoWrap`** (plan 0.159; proved since, D765, and `RegRange` removed, D773: none
  is a `Certified` premise now) also carry `LitFits`-style facts. The encoder needs the same ones (an immediate fits its encoded width), so
  they should be stated once and shared.

## 6. Staged plan (proposal, to become a plan file once chosen)

Each stage ends with `make agda MODULE=<topmost>` exit 0, the 3-arch `--vcode` and slot exit tests, and the byte
oracle where one applies.

- **S0, measure (no Agda).**
  - For each arch, list every `Instr` and `XInstr` form and operand shape Once emits, together with every printer
    macro: `li`, `call`, the `XInstr` idioms, the block frame, `.bss`.
  - Read `as`'s choices off objdump for each form.
  - Record the toolchain default `-march` (RVC) and decide whether the CLI pins it now. Pinning `-march=rv64imafd`
    makes today's bytes reproducible: a small CLI change, no codegen change on this machine.
  - Output: the form table that L0 and the encoder are scoped to.
- **S1, L0 per arch (trusted, reviewed).** For x86-64, x86-32 and riscv64:
  - `State₀`, `decode₀` over the S0 table, and `exec₀`.
  - Differential tests: `decode₀` against `objdump -d` on every test binary, and `exec₀` traces against
    qemu-user on the exit tests. These are review aids, not trust.
  - A D-entry states the new trusted base.
- **S2, encoder, layout and relaxation (proved). Runs in parallel with S1 after S0.**
  - The round-trip lemmas against `decode₀`.
  - The oracle: Once's `.text` bytes equal `as`'s, with 0 differing bytes over every test program on all three
    arches.
  - Emission still goes through the text path.
- **S3, the L1→L0 simulation (proved). The bulk.**
  - First the generic layer over the arch record: the code-address relation, memory, flags and the call/return
    relation. This is where D765 (B) lands: L0's words wrap, L1's `ℕ` steps are shown to agree with them under D765
    (A)'s `InRange` invariant and the no-wrap facts (§5).
  - Then the per-arch instruction and macro lemmas. Floats last, since they discharge `float-xinstr-sim`.
  - The theorem replaces `as-faithful` in `ArchSemantics`. `exec` becomes L0 over the loaded bytes.
  - `decode-<arch>`, `assemble-<arch>` and `as-faithful-<arch>` are deleted.
- **S4, emission (after plan 0.163).**
  - Stage 3b: the CLI writes Once's code as a relocatable `.o` and keeps `ld` for the runtime objects.
  - A link-level check closes `ld` (option 2 restricted to external call sites).
  - The `objcopy` renames go.
- **S5, the runtime as `Image`s (discharging the `<arch>-runtime` postulate; no plan for it exists yet).**
  - Port the Host and impl files. Once writes the static ELF itself, and `ld` and `as` leave the pipeline.
  - Bare-metal and seL4 Hosts supply their memory map as the platform contract's parameter, in place of a linker
    script.
  - `GOAL.md`'s "the tools" hypothesis loses "the assembler and the linker".

Codegen is unchanged at every stage by construction (the S2 oracle). If a stage chooses different encodings (for
example rel32 at first), that is a codegen change and is approved at merge (`codegen-approve-at-merge`).

## 7. Risks

- **L0 fidelity is now the whole trust.** A wrong `exec₀` clause (for example x86 flags after `add`, which L1
  models as `cf = false`) is a hole the proofs cannot see. Mitigations:
  - Scope L0 to the S0 table.
  - Run differential tests against qemu and Sail.
  - Model the flags the ISA sets, not the ones Once reads. L1 keeps its simplification and S3 proves it sound for
    the flags Once reads.
- **Word versus byte memory in S3.** Every L1 memory access must be aligned and must not overlap code. The layout
  separates code from heap and stack, and the platform contract states it. The proof needs the alignment invariants
  that `SlotAddrNoWrap`/`AddrNoWrap` already partly state.
- **Code pointers as data.** Closures store L1 indices in memory. S3's relation maps them into addresses
  everywhere, in registers and in memory alike. This is the most invasive part of the simulation.
- **Check-time cost.** The encoder lemmas over concrete bytes can normalise slowly. Keep them opaque, put one
  family in each module, and stop at 60 s or 3 GB per module (KEEP-GOING §4).
- **Size.** In total S1–S3 is several thousand Agda lines per arch, with a generic core. It is comparable to the
  register-codegen proofs (plan 0.159), not to a small plan.

## 8. Decisions for the user

**The fork.** It is how `as-faithful` becomes a theorem. Plan 0.111 §5 fixes the target ("CPU semantics with the
encoding" as the only machine trust) but not the route. The route decides whether the compiler emits bytes itself
(a runtime and CLI change) and which hypotheses `GOAL.md` lists.

- **D1, route.**
  - Option 1 (Once encodes and writes the ELF; principled; aligned with the three compile times and TCB0; no Spec
    change; CLI change; binaries unchanged when the S2 oracle holds; faster builds).
  - Option 2 (validate `as`/`ld`; leaves a compile-time-3 failure mode and the toolchain dependency; no change to
    the binaries; slower builds).
  - 3a/3b as stages only.

  **Recommended: option 1 via 3b, with option 2's comparison as the oracle.**
- **D2, the trusted base becomes a byte-level CPU model (L0), and today's `Image` machine becomes a proved layer
  (L1).** Every option needs this. It is a change to the trusted CPU semantics, so it needs a D-entry, and a
  `GOAL.md` edit when "the assembler and the linker" leave the hypotheses. No Spec change. It subsumes D765's
  option (B) (modular CPU models, §5). **Recommended: yes.**
- **D3, riscv64 compression.**
  - Pin `-march` without C now, and do no RVC in the encoder. Bytes stay as today on this toolchain and are
    reproducible on any toolchain.
  - Or add RVC later as a measured code-size option: roughly 20–30% smaller riscv `.text`, plus about 400 Agda lines
    for the encoder and L0, weighed under `feedback-code-size-all-fronts`.

  **Recommended: pin now, decide RVC by measurement after S3.**
- **D4, the runtime objects.**
  - (a) Port them to `Image`s, which also discharges `<arch>-runtime`.
  - (b) Keep `as`+`ld` for them, with link validation.

  **Recommended: (b) as the interim in S4 and (a) as the end state in S5.**

## Appendix A. Verification of the first version (77a314dbc) and what changed

The verifier accepted the design (recommendation and D1–D4 hold) and asked for corrections before the user decides.
All were checked and applied the same day (2026-12-10; no Agda, no build):

| # | point | disposition | where |
|---|---|---|---|
| 1 | §3.1 "riscv64 needs no relaxation because of `--no-relax`" is wrong: `--no-relax` is linker-only; `as` relaxes an out-of-range B-type branch (`beq` ~8 KiB away → `bne +8; j far`) | accepted | §1.2b (new item), §3.1 relaxation and runtime impact, §3.2 recognisers, riscv encoder estimate 400–500 |
| 2 | §1.2e under-states `ld` on riscv64: with `as`'s default `-mrelax`, near local labels get `R_RISCV_BRANCH`/`R_RISCV_JAL`/`PCREL_HI20`+`LO12_I`+`RELAX`, so `ld` resolves every intra-function branch and code address | accepted | §1.2e, §3.2 ELF reader, §3.3 3a and 3b |
| 3 | recommendation worded three ways ("via 3b", "through 3a and 3b", "Stage 3a/3b") | accepted: **option 1 via 3b** everywhere; 3a is not on the route | §0, §3.3, §4, §6 S4 |
| 4a | the guarded div/rem idioms have local labels and a `jmp` | accepted | §1.2d, §3.1 relaxation |
| 4b | "the `<arch>-runtime` plan" does not exist | accepted: named as the postulate; no plan yet | header, §5, §6 S5 |
| 4c | `call-at`/`ev` as layout lookups overlaps plan 0.111 S4 | accepted: deferred to 0.111 S4 | §3.1 "Plan 0.163" |
| 5 | x86-64 L0 600–900 lines may be low with bit-exact SSE | accepted: 800–1300 | §3.1 size |

Added after the verification: the encoder is done **after the merge** (the user, 2026-12-10), and **D765 option (B)
(modular CPU models) goes with it** (header, §5, §6 S3, §8 D2).
