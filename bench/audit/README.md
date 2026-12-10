# bench/audit — the codegen of every CCC IR construct, against C and hand asm (plan 0.159 T4d)

T4d step 1, measurement and targets only: no compiler change. The audit puts one small program
per construct of the CCC IR (`formal/Once/IR.agda`) beside the C a programmer writes for it and
a hand-written x86_64 target in `bench/cata/hand` style. It measures Once's two paths: the
default (slot) path and `--vcode`, the register path that T5 makes the only one. From the
`.s` it records what `--vcode` does wrong per construct, the target shape, and whether the
generic walk can close the gap (T4d step 2) or an arm or a core rewrite must (T4c).

```
bench/audit/run.sh                  # everything (~25 min): loop rows, then cata rows
bench/audit/run.sh loop iter call   # some loop rows
bench/audit/run.sh cata list-map    # some cata rows (bench/cata's programs, read only)
bench/audit/round.sh call           # exactly what one --vcode round of a row executes (gdb)
bench/audit/round.sh call --vcode --inline
```

Results: `results-2026-12-10.txt` (compiler 4450f1822, i5-10210U; N = 10^6 rounds, LIST_N = 20000,
TREE_D = 14). Nothing here is in the frozen corpus (plan 0.164). `run.sh` only reads
`bench/cata`.

## Files

| file | what |
|---|---|
| `loop.head.once`, `loop.tail.once` | the driver: an `Iter` (`ana step` at `Eff`), N rounds over (i, acc), `acc := f (i, acc)`, exit acc mod 256. The round is a `destruct`, with no closures |
| `rows/<row>.once` | one construct each: defines `f` (and its helpers). A row whose first line is `-- whole:` is a whole program (`nu`, `iter-caseclo`) |
| `c/loop.c` | the C of every loop row (`-DR_<row>`); a closure is a code pointer and an environment, the list cell comes from `bench/cata/c/pool.h` (Once's allocator) |
| `hand/loop.s` | the hand target of every loop row (`--defsym R_<row>=1`), linked with Once's runtime objects. Variants: `KNOWN=1` (nu: coalgebra known, fused), `FUSED=1` (in-cata: `cata alg ∘ In` fused) |
| `run.sh` | builds and measures every column: `d` (default), `v` (`--vcode`), `vi` (`--vcode --inline`), `c` (gcc -O2 -fwrapv), `h` (hand), `hx` (hand variant). It reports instructions:u, best-of-3 cycles:u, `.text` and max RSS, and fails a row unless all columns exit alike |
| `round.sh`, `trace-gdb.py`, `decomp.py` | one round single-stepped under gdb (3 rounds minus 2): instructions by class and function, split into dup/drop helpers, arith blocks, allocator and the rest |

**Method.** A construct's cost per use is `(row − iter) / N` instructions in the same column. The
`iter` row is the round with nothing extra, so it measures `Iter` itself. Cata rows are
per element, `(row − drop row of the same mode) / LIST_N`, as in bench/cata. Trees are per node
(16383 nodes at TREE_D = 14; the hand tree-sum's +1/node confirms the count).

## The baseline: one `Iter` round (`iter`)

`f p = snd p * 31 + fst p`; the round tests `i == 0`, computes `i − 1` and `f`, and loops.

| | d | v | vi | C | hand |
|---|---:|---:|---:|---:|---:|
| instructions / round | 639 | 162 | 162 | 6.2 | 4 |
| cycles / round | 312 | 65 | 65 | 3.3 | 4.0 |
| `.text` bytes | 14438 | 6470 | 6470 | 313 | 1739 (runtime incl.) |

Hand: `imul $31,acc; add i,acc; dec i; jnz` (the state in registers, the `== 0` case on the
back edge's flags). gcc's 6-instruction loop takes 3.3 cycles: it uses `shl/sub/lea` for `*31`,
where the hand's `imul` has 3 cycles of latency on the acc chain. That is a scheduling choice,
not a construct gap.

**What the 162 `--vcode` instructions are** (`round.sh iter`, read against the `.s`):

| cause | instr / round | target |
|---|---:|---|
| **dup/drop/no-op of flat values as called helpers**: the linear core's `bcopy` of an `Int` (8-instruction function), `drop` of an `Int` (7) and `drop`/no-op of `Unit` (6), 9 calls per round, each with a 3-instruction call sequence (`leaq 0(%rsp),%rax; movq %rax,%rdi; call`) | 61 + 27 = **88** | 0: a flat dup is a register name, a flat drop is nothing |
| **arithmetic out of line**: `==` and `*` call `arith$block…` functions (12 and 9 instructions) with the operands stored to a stack buffer (4–6 caller instructions each) | 21 + ~12 = **33** | `cmp`, `imul`: 2 |
| **the Bool re-encoded**: `sete; movzbq` in the block, then `cmpq $1; sbbq; addq` (the `inr` side of `==` turned into the case's tag) and `testq; je` | 8 | `cmp; jcc` fused, or the back edge's flags |
| **known tags not folded**: the round's `inl`/`inr` is materialised (`movq $1,%r13; testq; je`) and branched on twice (the step's sum, then Iter's) | 9 | 0: jump threading |
| **state in frame slots**: i, acc, i−1 and the products live at 64..88(%rsp), and every value is moved through `%rax` | ~20 | registers (2 values live) |

This is the generic walk's bill, and every row below pays it again for each value its
construct adds. `--inline` changes nothing here (`f` is used once and already inlined).

## Loop rows, ranked by the gap to hand (`v − h`, instructions per use over `iter`)

`d`, `v`, `vi`, `c`, `h` are instructions per use over the `iter` row of the same column. `cyc v`
is the `--vcode` cycles per use. `.text +` is the `--vcode` image's growth over `iter`. `split`
is the `--vcode` round (`round.sh`) as helpers / arith blocks / allocator / rest. **G** means the
generic walk can close it, **A** that an arm or a core rewrite must (the levers are listed after
the table).

| row (construct) | d | v | vi | C | h (hx) | gap | cyc v | .text + | split of the v round | what `--vcode` does wrong (from the `.s`) | target shape | closed by |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---|---|---|---|
| `in-cata-gen` (In ×2 + Cata, general algebra, one-element list) | 1358 | 445 | 445 | 1 | 16 (0) | **429** | 178 | 9472 | 61/30/78/438 | the general fold's walk over one cell (pointer reversal down and back), `chkL` entered as a closure call (cell built, thunk, room check), 3 allocations + frees per round (the list cell, the closure, a frame) | `In` = an in-loop alloc and 2 stores, the fold one `imul; add` per cell, the cell spliced to the free list (16). Fused: 0 | A3 (fusion), G1–G3, G5 (the call), A5 (the walk) |
| `closure` (curry: two `adder a` closures, apply through a higher-order def) | 469 | 370 | 370 | 0 | 0 | **370** | 150 | 4256 | 76/21/52/383 | each `adder a` is a heap closure cell (2 allocs + 2 frees per round), `app1` and each closure are entered through thunks (`call *8(%r12)`) with the arguments in a stack buffer and a stack-room check per entry | both closures are known at their only call, so they are specialised away: 0. If one is unknown: an env cell plus `call *code` (~6) | A2 (known closures β-reduced) for the 370; G5/G1 for what remains of an unknown closure |
| `curry-apply` (`apply (curry g a, b)`, with `mixC = curry mixQ`) | 452 | 308 | 308 | 0 | 0 | **308** | 125 | 5264 | 46/21/78/325 | 3 cells per round: `mixC` (a point-free def is a closure value), the partial application, and its thunk's frame record. 3 indirect entries | `apply ∘ ⟨curry g ∘ a, b⟩ = g ∘ ⟨a, b⟩` (the CCC β law): 0 | A2 (core β), G6 (closed `mixC` static) |
| `nu` (Out of `ana (\s -> (s, s+1))`, once per round; Ana/in-ν re-suspend) | 461 | 302 | 302 | 1 | 6 (1) | **296** | 126 | 960 | 106/21/26/311 | each force enters the suspension's code through a thunk, the coalgebra (`2b5`) dups its seed by helper calls, and the tail is a **new** 7-word suspension (alloc + free per force); the seed goes through stack buffers | generic Out of an owned suspension: `mov 8(s),%rdi; call *(s)`, the coalgebra 3 instructions, the tail's seed stored back **in the same cell** (6). Coalgebra known: the seed in a register, `add; inc` (1) | G7 (in-place reuse of the owned cell) + G1/G3 → ~6; A4 (Out∘Ana fusion) → 1 |
| `call` (a def used twice: two Calls of `mix`) | 404 | 294 | **98** | 4 | 2 | **292** | 116 | 2576 | 54/30/52/320 | a Call of a top-level def is `app (clo L)`: a 5-word closure cell allocated per call, filled with 4 code words, a stack-room check, an indirect call to a thunk that frees the cell and calls the body, args and result via a stack buffer. `--inline` removes the calls; 65 remain from the pair `(fst p, mix p)` (see `pair`) | a direct `call` with arguments in registers, or inlined (D623) | G5 (direct calls, no cell), G1 |
| `iter-caseclo` (the round as `case (next p) (stop p) b`, the bench/cata mains' idiom) | 218 | 259 | 259 | 0 | 0 | **259** | 114 | 3520 | 103/21/26/271 | each arm `next p`/`stop p` is a `Unit → _` closure over p, built per round (a 7-word cell), and `dist` + `evω` enter the taken one through a thunk | `case f g b x = case (f x) (g x) b`: the arms' bodies inline in the branch, no closure (0) | A1 (core rewrite). It matters most: every bench/cata `build` loop pays it per element |
| `in-cata-sum` (In ×2 + Cata, sum arm) | 1331 | 224 | 224 | 1 | 15 (0) | **209** | 94 | 3392 | 46/21/43/276 | the sum arm's loop is good, but `sumL` is entered as a closure call (a cell per round), the one-element list is built by helper-heavy `In` code, and the nil layer re-encoded | `In` in-loop (alloc + 2 stores), the arm's loop, splice (15). Fused: 0 | G5, G1–G3; A3 for 0 |
| `terminal` (`five = (\u -> 5) . terminal`, applied) | 366 | 186 | 186 | 1 | 0 | **186** | 87 | 2352 | 46/21/26/255 | the point-free def is a closure value: a 5-word cell per use, entered indirectly, its `terminal` a drop helper chain, then `const 5` | the constant 5 as an immediate (`lea 5(acc,i)`): 0 | G6 (closed function value static / called directly) + G8 |
| `compose` (`f = mixQ . swapQ`) | 528 | 181 | 181 | 0 | 0 | **181** | 72 | 2592 | 46/21/26/250 | as `terminal`: `f` is built as a heap closure each round (`alloc_2a5`, 4 code words, a room check of 216 bytes), entered with `call *8(%r12)`, freed in its thunk; `swapQ`'s pair is dup'ed and dropped by helpers | `∘` of known morphisms is sequencing: 0 | G6 + G1 |
| `pair` (`proj (p, p)`: ⟨_,_⟩, 2 fst, 2 snd) | 287 | 93 | 93 | 0 | 0 | **93** | 42 | 1248 | 85/21/0/149 | the pair is copied by a pair-dup helper that calls the word-dup helper per component, and each projection drops the other half by helper calls | projections are register naming: 0 | G1 |
| `case-eq` (case on a runtime `==`) | 91 | 50 | 50 | 2 | 2 | **48** | 20 | 1264 | 39/33/0/140 | a second `==` block call (12 + buffer), `sete/movzb`, `cmp $1/sbb/add` re-encode, `test/je`; both arms re-copy `snd p` | `cmp $7,i; je cold` (2) | G2 (compare fused with the branch) + G1 |
| `const` (`+ 12345`) | 53 | 45 | 45 | 1 | 0 | **45** | 23 | 368 | 64/21/0/122 | the literal is `const ∘ drop` on a lent environment: the unit, the lent pair and the operands copied and dropped by helpers (helpers 31 → 64) | an immediate (`lea 12345(acc,i)`): 0 | G8 + G1 |
| `div-lit` (`/ 7`) | 66 | 51 | 51 | 6 | 7 | **44** | 52 | 400 | 46/37/0/130 | the `/` block keeps both guards (zero, MIN/−1) and `idiv` for a literal divisor, plus the literal's `const ∘ drop` helpers | gcc's reciprocal multiply (7 instructions, ~0 cycles on this chain, against `idiv`'s ~26) | G8 (literal-specialised division, D055's safe-literal case) |
| `mod-lit` (`% 7`) | 67 | 52 | 52 | 10 | 11 | **41** | 52 | 336 | 46/38/0/130 | as `div-lit` | reciprocal + `lea/sub` (11) | G8 |
| `inline2` (two mix steps inline) | 64 | 33 | 33 | 4 | 2 | **31** | 11 | 272 | 39/30/0/126 | one more `*` block call and one more word dup | `add; imul` (2) | G2 + G1 |
| `mul` (`fst p * fst p`) | 57 | 31 | 31 | 2 | 2 | **29** | 18 | 224 | 39/30/0/124 | `*` is a call to `arith$block…M` (9 inside, ~7 caller: operands to a buffer); `fst p` dup'ed by a helper | `mov; imul; add` (2) | G2 + G1 |
| `mod-var` (`1000003 % i`) | 47 | 26 | 26 | 3 | 3 | **23** | 38 | 160 | 31/38/0/119 | the guarded block call | `cqto; idiv` (3); the zero guard elided by the round's `i ≠ 0` fact | G2 (+ A6 for the guard) |
| `div-var` (`1000003 / i`) | 46 | 25 | 25 | 3 | 3 | **22** | 38 | 224 | 31/37/0/119 | as `mod-var` | as `mod-var` | G2 (+ A6) |
| `add` (`+ fst p`) | 43 | 17 | 17 | 0 | 0 | **17** | 3.5 | 144 | 39/21/0/119 | the `+` itself is inline (one `addq`), but its operand `fst p` is dup'ed by a helper call (`bcopy`) | `lea (acc,i,2)`: 0 | G1 |
| `initial` (`Int + Void`, Right arm `initial`) | 42 | 12 | 12 | 0 | 0 | **12** | 7 | 1920 | 31/21/0/122 | at run time it is `case-known`. The unreachable `initial` arm costs 1344 bytes of `.text` over `case-known` | no code for a `Void` arm | G4 (known tag), dead-arm removal |
| `case-known` (`destruct (inl x)`) | 42 | 12 | 12 | 0 | 0 | **12** | 3.5 | 576 | 31/21/0/122 | the `inl` tag is stored and branched on: the case of a known constructor is not folded | 0 | G4 |
| `id` (two `id`) | −44 | −15 | −15 | 0 | 0 | −15 | −7 | −96 | 16/21/0/110 | **cheaper than `iter`**: `id (snd p)` moves the linear core's dups so one word-dup helper fewer runs. A sign that the cost follows where the bridge puts dup/drop, not the construct | 0 | — (G1 makes both 0) |

Totals that the table rests on: `results-2026-12-10.txt`. Every row: all six columns exit alike.
Max RSS is 388 KB in every Once loop row, `nu` included: the forced suspensions are freed, so
nothing leaks per round.

## Cata rows (bench/cata's programs), ranked by the gap per element

Per element (lists) / per node (trees), over the drop row of the same mode. `c` is bench/cata's
`c-null` (null-nil layout), `h` its hand row. The drop rows are absolute (build + free).

| row | mode | d | v | C | h | gap v − h | cyc v | cyc h | RSS v / h (KB) | what `--vcode` does (gap cause) | closed by |
|---|---|---:|---:|---:|---:|---:|---:|---:|---|---|---|
| tree-map | borrowed | 1682 | 849 | 76 | 46 | **804** | 355 | 22 | 768 / 768 | lent fold, a call per node (D520 `bcata`); the copy/new node via helpers | A5 (worklist, T4d/T4c) |
| tree-sum | borrowed | 767 | 706 | 16 | 11 | **696** | 302 | 6 | 768 / 768 | lent fold, a call per node; not the arm | A5 (monoid arm over a tree, worklist) |
| tree-drop | borrowed (build + sum) | 1520 | 746 | 140 | 88 | **658** | 336 | 47 | 768 / 768 | the tree `grow` cata (pairs of trees) + the build loop | A1 + G1–G5 |
| tree-drop | owned (build + free) | 939 | 710 | 139 | 87 | **623** | 332 | 49 | 768 / 768 | as above | A1 + G1–G5 |
| tree-general | borrowed | 898 | 605 | 52 | 32 | **573** | 272 | 11 | 768 / 768 | lent general fold, a call per node | A5 |
| list-rev | borrowed | 1098 | 591 | 33 | 27 | **564** | 331 | 14 | 5120 / 640 | function carrier: a closure per element, the chain applied by trampolines; stack 5 MB | A5 (fused carrier, T4c) |
| list-foldl | borrowed | 688 | 510 | 16 | 14 | **496** | 506 | 11 | 6016 / 388 | as list-rev; 6 MB of closure chain and stack | A5 |
| list-sum | borrowed | 361 | 487 | 5 | 4 | **483** | 221 | 3 | 2176 / 388 | the sum arm is owned-only; the lent fold calls per node (stack 2 MB at 20000; aborts past 50000, D754) | A5 = T3b's borrowed forward loop |
| list-map | borrowed | 1016 | 509 | 37 | 28 | **481** | 173 | 14 | 640 / 640 | lent general walk + a new cell per element through helpers | A5 (destination passing, T4c 2) |
| list-count | borrowed | 305 | 457 | 4 | 4 | **453** | 195 | 6 | 2176 / 388 | lent fold, not recognised as a monoid | T3b |
| list-rev | owned | 969 | 387 | 20 | 14 | **373** | 247 | 20 | 4864 / 388 | function carrier: closures per element (no in-place relink) | A5 |
| list-drop | owned (build + free) | 658 | 384 | 25 | 17 | **367** | 158 | 11 | 388 / 388 | **the build loop**: `Iter` with the case-of-closures round (`iter-caseclo`: a closure cell per element) + `In` via helpers; the free | A1 + G1–G5 |
| list-general | borrowed | 471 | 369 | 24 | 23 | **346** | 198 | 17 | 2176 / 388 | lent general fold, a call per node | A5 (`list-general.s`: reverse links down, fold back, restore) |
| list-drop | borrowed (build + sum) | 1087 | 351 | 26 | 18 | **333** | 149 | 15 | 388 / 388 | build loop as above + the sum arm | A1 + G1–G5 |
| list-foldl | owned | 559 | 344 | 13 | 11 | **333** | 431 | 10 | 6016 / 388 | closure chain: cycles 431/element (memory-bound, 6 MB) | A5 (fused carrier) |
| list-map | owned | 887 | 305 | 21 | 14 | **291** | 107 | 20 | 388 / 388 | general walk; frees and allocates instead of reusing the cell (D505 not migrated, T5) | A5 (in place, 6/elem) + G7 |
| tree-map | owned | 1211 | 311 | 45 | 23 | **288** | 125 | 6 | 768 / 768 | generic tree walk, new nodes through helpers | A5 + G7 |
| list-general | owned | 539 | 200 | 22 | 18 | **182** | 99 | 19 | 388 / 388 | **the generic walk itself** (pointer reversal down and back): the cleanest measure of it on a list | G1–G5 (the generic walk made good) |
| tree-general | owned | 712 | 169 | 36 | 22 | **148** | 96 | 2 | 768 / 768 | **the generic tree walk** | G1–G5 |
| list-count | owned | 401 | 91 | 1 | 1 | **90** | 28 | 0.6 | 388 / 388 | `1 + acc` not recognised (sum arm is `head + acc`) | T3b |
| tree-sum | owned | 581 | 36 | 1 | 1 | **35** | 12 | −1.6 | 768 / 768 | close to the drop | G1 |
| list-sum | owned | 429 | −33 | 1 | 1 | −34 | −7 | 4 | 388 / 388 | the sum arm (D625/D632): cheaper than the drop | done |

`out-μ`/`para` (§6.1 of the findings) has no surface form. Read literally, `cata (fmap In)` is a
store-flavour general walk, the `list-map`/`tree-map` cost above. Copies show as the borrowed
rows' gap over owned (the lent fold); a borrowed row's RSS is its stack, a call per node.

## Constructs not isolated, and why

- **`initial`**: no run time (a `Void` arm). Measured as code only: +1344 bytes in `--vcode`.
- **`in-ν`** has no surface form outside `ana`. It is measured inside `nu` (the re-suspension).
- **Observable SigOps**: the only working one on x86 is `exit` (once per program). The compiler's
  pure SigOps (arith) are the `add`/`mul`/`div`/`mod`/`case-eq` rows.
- **`Iter`** is the baseline itself (162 / round, against 4).
- **Frees**: the drop rows (build + free) and the owned rows. **Trampolines**: `list-foldl`,
  `list-rev` (function carriers).

## The levers

**G, the generic walk** (T4d step 2: no schema; they apply to every construct):

- **G1. Flat dup/drop inline.** A `bcopy`/`drop` of a word, a flat pair or `Unit` is a register
  name or nothing. Today each is a call to a per-type helper function, 6–8 instructions plus a
  3-instruction call sequence, nested for pairs. That is 88 of `iter`'s 162, and the largest
  share of `pair`, `const`, `add`, `nu` and `iter-caseclo`.
- **G2. Scalar arithmetic inline, the compare fused with its branch.** `==`, `*`, `/`, `%` are
  calls to `arith$block` functions with operands in a stack buffer (§4c's in-loop lowering).
  The Bool of a compare is re-encoded twice before it is branched on.
- **G3. Registers across the round, arguments and results in registers.** Today the loop state
  lives in frame slots, every value passes through `%rax`, and every call takes a pointer to a
  stack buffer (`leaq 0(%rsp),%rdi`).
- **G4. Known tags folded (jump threading), dead `Void` arms removed** (`case-known`,
  `initial`, and the `inl`/`inr` every Iter round re-tests).
- **G5. Direct calls to defs** (D623): no closure cell, thunk or stack-room check per call
  (`call`: 294 → ~2; `--inline` 98).
- **G6. Closed function values static**: a point-free def (`f = g . h`, `five`, `curry g`) has
  no free variables. Its value is a code pointer, or the def is called directly, never a heap
  cell per use (`compose`, `terminal`, part of `curry-apply`).
- **G7. In-place reuse of an owned cell** (D505 `xchg`, the T5 migration): the forced
  suspension (`nu` → ~6), map cells.
- **G8. Literals as immediates; division by a literal as a reciprocal multiply** (`const`,
  `div-lit`, `mod-lit`).

G1–G4 alone bring the `iter` round from 162 to the hand's 4–6, which is the bound T4d step 2
asks for. The generic walks are `list-general` owned (200 / element, hand 18) and
`tree-general` owned (169 / node, hand 22), and their excess is the same G1–G3 bill.

**A, arms and core rewrites** (equational laws, chosen by shape; T4c order):

- **A1. Case of closures → case of applications** (`case f g b ∘ x`, with arms `next p`/`stop
  p`): the idiom of every bench/cata `main`. `iter-caseclo` 259, and most of the drop rows'
  367/element.
- **A2. β for known closures**: `apply ∘ ⟨curry g ∘ a, b⟩ = g ∘ ⟨a, b⟩` and known closures at
  their call (`curry-apply` 308, `closure` 370). D625's CoreOpt substitutes known bodies only in
  lent calls.
- **A3. `cata alg ∘ In` fusion** (`in-cata-*`, hx = 0). The plan puts fold fusion outside
  0.159.
- **A4. `Out ∘ Ana` fusion** for a known coalgebra (`nu` hx = 1).
- **A5. Cata arms**: T3b (monoid, borrowed forward loop: list-sum/count borrowed), list-map
  (destination passing, in place), the fused function carriers (foldl, rev), the tree worklists
  (tree-* borrowed and map), the lent non-associative fold (`list-general.s`).
- **A6. A range fact for the division guard** (`i ≠ 0` from the round's case). It is small:
  the hand saves the guard's 2–4 instructions.

**Order suggested by the gaps.** G1 + G2 + G3 first: every row pays them, and they are the
generic walk. Then G5/G6 (closures of closed defs, 180–290 per use) and A1 (the build loop of
every bench row). Then the arms in T4c's order.
