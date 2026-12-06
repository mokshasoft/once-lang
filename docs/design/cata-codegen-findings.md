# Cata codegen: findings for the representation decision (plan 0.159, D620)

Written 2026-12-05 for the user's decision: **which data representation and which codegen
approach Once commits to**, one choice that works with the ABI and everything else, before the
compiler is changed (once) and before deciding what to prove. Everything here is measured on
x86_64 (`bench/cata/hand`, `bench/sort`) unless marked *estimate*.

## 1. The short version

* Today's compiler is **13–55x slower than C** on the cata suite. Hand-written code that follows
  the cata's shape is **faster than C's best shape** in every row (lists 0.60–0.85x C's
  instructions, trees 0.60–0.68x; the cata alone 0.56–1.04x C's time). It is **25–50x fewer
  instructions than Once on lists, ~17x on trees.**
* The speed comes from choosing the loop **per cata shape**, not from one general cata scheme. A
  small set of shapes covers every row (§4).
* **Representation matters as much again.** Chunked lists (K elements per cell, K = 16) are another
  **1.5–3.5x** faster than one element per cell, and come within 1.0–1.3x of the fused lower bound
  (no list at all) on the owned rows that keep their cells (map, rev, scan).
* **One element per cell is chunking with K = 1.** One codegen, generic in K, covers both, so the
  choice of K is a constant to configure (§8), not two designs.
* **The fit axis is real.** A layer that fits is in place with 0 alloc, 0 free, 0 copy. A layer that
  grows allocates. A layer that **shrinks** can reuse the bigger cell, wasting a word: **2.06x
  faster** than allocating a fitting cell, but the free must then know the block's real size (§5.3).
* **Proof (*estimate*).** The shape-directed loops reuse the instruction-level proof already built
  (R4's emission joint). What is new is one loop invariant per shape, a list or tree segment
  predicate. Chunking adds an index dimension to those invariants: *estimate* 1.5–2x the D621 proof
  per shape, not a new kind of proof. The hardest single piece is filter's in-place compaction
  (§7).
* **Sorts.** Two separate findings (§6):
  - **Today's compiler:** insertion and bubble sort written with folds only run about **1000x C**
    at N = 200 and grow as about n^2.8 (likely a copy per step). No sort has been hand-coded in the
    new style yet. They are single-list loops, so near-C is the expectation, not a measurement.
  - **The language, under any codegen:** merge and leftist-heap sort look at two heads per step.
    Once has no `out` (one layer off) or `para`, and the fold that stands in for `out`,
    `cata (fmap In)`, rebuilds the whole list, so a fuelled merge is O(n·m). The fix need not be
    surface syntax: the compiler can recognise that fold as a pointer read (§6.1). Either way, the
    layout must be able to address "the rest of the list" cheaply. For chunks a borrowed tail is
    a 2-word view in registers, which D422's second-class borrows allow, so this does not by
    itself favour one element per cell (§6.1).

## 2. The three axes

| axis | values | what it decides |
|---|---|---|
| **linearity** | owned (the input is consumed) / borrowed (the input is used again) | owned may rewrite, relink or free the input's cells; borrowed must allocate its output and leave the input intact (it may *temporarily* reverse links, restoring them, §4) |
| **cata type** | functor (list, tree) × algebra shape: *store* (puts the recursive result in a field: map, filter, expand, mapw), *reduce* (associative: sum), *affine* (`r ↦ a·r + b`: the checksum), *function carrier applied at once* (foldl, rev, flatten), *general* (none of these: `(r·r + v) % 1009`), *read* (inspects a result: height's max) | which loop: forward, destination passing, link reversal, worklist, recursion, fused |
| **fit** (owned only) | the output layer's size vs the consumed cell's: same (`Int → Int`), grows (`Int → Int × Int`), shrinks (`Int × Int → Int`) | in place (0 alloc/free/copy) / allocate + free / reuse with waste (a switch) |

## 3. Codegen approaches measured

| approach | what it is | where |
|---|---|---|
| **A. Today** | one general lowering: a call per layer, a closure per step in loops, every intermediate a fresh cell; proved per instruction (R4 done, R2b in progress) | `once build --vcode` |
| **B. Shape loops, one element per cell (D621)** | a loop chosen per cata shape (§4); payload inline, nil null, inlined size-class alloc/free | `bench/cata/hand/*.s` |
| **C. Chunked** | B over cells of up to K elements `[next \| s \| e \| v0..v(K-1)]` | `*.chunk.s`, K = 4, 8, 16, 32 |
| **D. Affine fold** | an affine algebra folded forward (`Σ vᵢ·31^(i-1)`), no backward pass | `AFFINE` switch, lists and trees |
| **E. Fusion** | producer (`ana`) and cata meet: no structure at all | `*.fused.s` (the lower bound) |
| **F. Twigs (trees)** | a node with two leaf children as a 1-word cell behind a tagged pointer | `*.twig.s` |
| **G. Fit variants** | in place / allocate / reuse with waste | `list-map`, `list-mapw`, `list-mapn.s` |

## 4. The ideal shape per cata type and linearity

| cata (list) | owned | borrowed | fact it rests on |
|---|---|---|---|
| map (store, fits) | **in place**, 0 alloc/free/copy | destination passing, 1 alloc/elem | linearity; output layer fits |
| mapw (store, grows) | destination passing into the larger class; input spliced away | same, input kept | output class > input class |
| filter (store or pass) | kept cells relinked, dropped freed | destination passing, 1 alloc/kept | the hole stays open over a drop |
| expand (store, 1 → 2) | cell reused for x, 1 alloc for x+1 | 2 alloc/elem | |
| sum, drop (reduce) | forward loop; the list **spliced** onto the free list at the end | read loop | associativity; a consumed list is a free chain |
| foldl, rev (function carrier) | fused to an accumulator loop; rev rewires links, 0 alloc | 1 alloc/elem (rev) | the carrier is applied once, at once |
| general | links reversed going down, fold coming back, chain spliced | links reversed and **restored** | nothing reads the list meanwhile (the borrow's scope) |
| chk (affine) | **one forward walk** with a running power (D) | same | affine maps compose (reassociation) |
| scan (scanr +) | reversed down, rewritten up; or two forward passes (total − prefix) | a cell per element | + has an inverse (the two-pass form) |

| cata (tree) | owned | borrowed |
|---|---|---|
| sum, drop | pre-order worklist on the hardware stack (non-null children only), free each | same, read |
| height (read) | worklist of (node, depth); a null right child never sets the max | same |
| general, chk | post-order recursion over non-null children (the return address is the phase) | same |
| chk, affine | pre-order worklist of (node, weight 3^left · 7^right): ties with recursion | same |
| map | in place over a worklist | destination passing, (source, hole) pairs |
| mirror | links swapped in place | destination passing, holes swapped |
| prune | worklist of links, cut subtrees freed, link nulled | destination passing, cut subtrees skipped |
| flatten | reverse in-order down the right spine, consing | same |

Common to all: loops are bottom-tested, with loop state in registers. That alone moved tree-height
from 1.17x to 0.68x of C.

## 5. Performance evidence

**Measures.** *Whole program:* instructions and cycles from `perf`. *The cata alone:* TSC ticks
around the row, the least of 15 runs. Compared against C's best shape in the same null-nil layout.
N = 20000 elements; trees of depth 14 (16383 nodes).

### 5.1 Approach A vs B vs C (whole-program instructions, owned)

| row | Once today (A) | C best | hand D621 (B) |
|---|---|---|---|
| list-map | 23.9 M | 0.93 M | 0.62 M |
| list-sum | — | 0.53 M | 0.36 M |
| tree-map | 31.5 M | 3.00 M | 1.80 M |
| tree-sum | 22.5 M | 2.29 M | 1.44 M |

Today's owned list-map makes **100 018 allocations and as many frees** at N = 20000:
- 40 002 three-word list cells (no in-place reuse);
- about 60 000 five-, six- and seven-word closures in the build loop.

The ideal makes 20 001: the build's cells, and none in the map.

### 5.2 The cata alone, lists (ticks; owned / borrowed; affine fold applied where it fits)

| row | C best (null nil) | B: D621 | C: K = 8 | C: K = 16 | E: fused |
|---|---|---|---|---|---|
| sum | 60.2k / 138k | 59.1k / 117k | 28.1k / 51.8k | 17.3k / 34.7k | 12.9k / 25.8k |
| map | 246k / 472k | 121k / 362k | 56.6k / 184k | 40.7k / 160k | 32.5k / 58.0k |
| mapw | 665k / 683k | 520k / 595k | 318k / 337k | 286k / 298k | 35.5k / 47.7k |
| filter | 139k / 232k | 110k / 228k | 84.2k / 145k | 68.9k / 131k | 13.3k / 26.5k |
| expand | 759k / 879k | 453k / 655k | 249k / 383k | 231k / 376k | 60.8k / 74.1k |
| rev | 261k / 490k | 127k / 355k | 51.5k / 226k | 41.0k / 215k | 30.9k / 44.3k |
| scan | 314k / 542k | 209k / 471k | 83.9k / 241k | 63.7k / 215k | 68.4k / 92.7k |
| general | 340k / 401k | 274k / 332k | 223k / 253k | 216k / 237k | 198k / 212k |
| foldl | 193k / 251k | 192k / 251k | 199k / 224k | 199k / 214k | 192k / 212k |

* **K = 16** is the sweet spot. K = 32 reaches the fused bound on sum (13.1k) but loses on map
  borrowed (188k) and filter owned (93.7k).
* **foldl does not move** in any representation, even fused: its `% 1009` chain is the bound. No
  layout helps an arithmetic chain.
* **The affine fold** on its own (D621, no chunks) took map owned from 189k to 121k and rev from
  198k to 127k. It removes the backward pass from every row that consumes through the checksum.
* **Borrowed rows** stay above fusion by their allocation: each output cell is new.

### 5.3 The fit axis

| owned layer | best form | the cata alone | memory per element |
|---|---|---|---|
| `Int → Int` (map, fits) | in place: 0 alloc, 0 free, 0 copy | 121k (D621) / 40.7k (K16) | unchanged |
| `Int → Int × Int` (mapw, grows) | allocate the larger cell, splice the input away | 520k (D621) / 286k (K16) | 16 → 24 B |
| `Int × Int → Int` (mapn, shrinks), **reuse** | write the 2-word output into the 3-word cell | **177k** | 24 B (one word wasted) |
| same, **allocate** | a 2-word cell per element, the 3-word one freed | 365k | 16 B |
| same, allocate, input spliced at the end | | 382k | 16 B |

**Reuse is 2.06x faster than allocating.** The cost: every output cell is a 3-word block holding a
2-word value, so whoever frees it must know its block size. Three ways to get that:
- **statically**, by tracking each value's provenance in the compiler: exact, but a list built from
  mixed sources (an append of a reused list and a fresh one) defeats it;
- **a size per block**, a header word or tag bits: costs memory or a tag test;
- **freeing every cell of a type to its largest class**: wastes memory everywhere.

That is why the user's suggestion fits well: a compiler or config switch, off by default, with
static provenance tracking where the switch is on.

### 5.4 Trees

* **B (shape loops)** against C's best in the same layout, the cata alone: 0.56–0.90x.
* **Affine chk** (a weighted worklist) ties with the leaf-skipping recursion (143k vs 139k). Only
  flatten's list consumer gains (10%).
* **F (twigs):** a third less memory and 20% fewer instructions, but the cata alone gains only
  0–11% (map 124k vs 139k), and every tree consumer needs a three-way test.

### 5.5 Machine notes

The machine was shared during all of this. Cycle columns are noisy (single cases at ±10–20%);
instruction counts are exact. Each conclusion above holds across several rows, not one reading.

## 6. Sorts (`bench/sort`, D509's set)

**The C references** (the best shape per algorithm, null-nil layout, owned, instructions):

| N | insertion | bubble | bottom-up merge | leftist heap |
|---|---|---|---|---|
| 2 000 | 6.3 M | 74.3 M | 0.53 M | 1.31 M |
| 20 000 | — | — | 4.51 M | 15.1 M |

**Once:**
- **insertion** is a fold of inserts. `insert` is a fold over the sorted list whose carrier is a
  function of the pending element (`Unit + Int → List`). It is linear.
- **bubble**: a pass is a fold whose carrier is the list's first layer, and n passes are a Nat fold
  over fuel.
- **Both are correct** (checked against Python at N = 0 … 2000 via C). Once at N = 100 / 200
  (instructions; **today's compiler**, not the shape-loop codegen of §4):

  | | N = 100 | N = 200 | growth per doubling |
  |---|---|---|---|
  | insertion | 37.1 M (190x C) | 259 M (1070x C) | x7.0 |
  | bubble | 81.7 M (230x C) | 587 M (640x C) | x7.2 |

  Expected growth is x4 (O(n²)). The extra factor n suggests a copy of the structure per step. The
  compiler warns "not linear (a copy here)" for the function carriers and the case arms; I haven't
  confirmed where the copy happens. The in-place rewriting of §4 is what removes such copies.
  Under the shape-loop codegen these sorts are single-list loops, the kind §5 brings to or below
  C. This is an expectation until they are hand-coded.
- **Merge and heap sort were not written in Once.** A merge step must look at the heads of two
  lists. Once's surface has `cata`, `In`, `case` and an effectful `ana`, but no `out` (one layer
  off) and no `para`. The only way to unfold one layer is `cata (fmap In)`, which, read literally,
  rebuilds the whole list. So a fuelled merge is O(n·m) **whatever the codegen**, unless the
  compiler treats that fold specially (§6.1). This is the D509 finding. The fallback is still a
  proved prim.

### 6.1 `out` and `para`: an optimisation, not syntax, but it touches the layout

**What the sorts need is `out`,** taking one layer off: `List → 1 + Int × List`. `para` is the
general form: each layer sees the original substructure as well as the folded result. `out` is
the case that uses only the substructure.

Both are already expressible as folds:
- `out = cata (fmap In)` (Lambek's lemma);
- `para alg = snd ∘ cata ⟨In ∘ fmap fst, alg⟩`, a fold whose carrier rebuilds the subtree next to
  the result (`docs/design/para-bounded-hylo.md`).

So `para` need not be surface syntax. The compiler can **recognise** these folds the way §4
recognises an affine algebra:
- A fold whose algebra is `In ∘ fmap fst` on the substructure component **is the identity on the
  structure.**
- For an owned value, the rebuilt substructure is the original cell, so nothing is copied or
  walked.
- `cata (fmap In)` then becomes "read the cell": the head and the tail pointer, O(1).

This matches the user's rule (memory: size and speed through compile configuration, not syntax).
Programs stay total folds, and the proof is one fold law (the Lambek/para identity), proved once.

**Linearity limit.** In `para`, each layer gets the substructure **and** a result computed from it.
For an owned structure that is two uses of one value. The rule follows:
- If the algebra uses only the substructure (`out`), or only the result (a plain `cata`), it is
  linear.
- If it uses both, the substructure must be lent while the result is computed (a borrow), or it is
  copied.

The sorts need only `out`, so they stay linear.

**The effect on the layout.** `out` hands back "the rest of the list" as a value. What that value
is depends on the representation:

| layout | `out` on an owned list | `out` on a borrowed list | merge's output |
|---|---|---|---|
| D621 (one element per cell) | head = the cell's payload, tail = its next pointer; the cell is reused for the output (relink, 0 alloc) | tail = the next pointer: free | cells relinked, as C does |
| chunked | head = `v[s]`, then `s++` in the header; tail = the same chunk pointer | the tail is a position **inside** a chunk: a 2-word view (chunk, s), or chunks aligned to a power of two so masking an interior pointer finds the header | written into fresh chunks (the writer of §3); drained input chunks freed: at most one partial chunk extra per list |
| trees (`out` on a node) | children = the node's pointers | same | — |

So `out` costs nothing in D621. Chunks need a decision on borrowed tails, one of:
- **Fat views:** a borrowed list becomes 2 words (pointer, index). That changes the ABI for
  borrowed list arguments.
- **Aligned chunks:** 16 header bytes + 14 slots = 128 bytes (K = 14), or 256 bytes (K = 30). An
  interior pointer to a slot then identifies its chunk by masking. That fixes K to these sizes and
  wastes alignment space in a bump allocator.

**D422 settles this for fat views (checked 2026-12-06).** Borrows are a second context, not a type:
"a borrow cannot escape into a result, a closure's environment or a ν's seed". A borrowed tail
therefore never lives in a heap cell, only in registers or a frame slot for the duration of a
`lend`. So:
- The fat view `(chunk, s)` changes only the calling convention of lent list arguments (one more
  register on x86_64), never the heap layout.
- At K = 1 the index is the constant 0 and is elided: still one codegen generic in K.
- Aligned chunks are not needed, and K stays free.
- `para`'s case that uses both the substructure and the result is a `lend`, so it is covered by
  the same rule.

So `out`/`para` does **not** by itself favour D621. What remains is cost, not representation:
merge loses per-element relinking (a value store into recycled output chunks instead, at most one
partial chunk extra per list), and insertion into a full chunk splits it (extra code and proof
cases). That is unmeasured: the hand-coded sorts on both layouts decide it (§10).

What the sorts add to the representation question: bubble on chunks is array swaps within a chunk
(good); insertion on chunks shifts elements inside a chunk (a memmove of at most K words); merge on
chunks merges into fresh chunks (relinking per element is lost); heap is a tree, unaffected. Hand
code for the sorts has not been written yet. C's shapes above are near-ideal for one element per
cell (relink loops).

## 7. Proof complexity (*estimates*, with the evidence they rest on)

**What exists.** Approach A's proof is per instruction:
- R4, the emission joint: every VCode step related to the flat machine, 29 modules, 11.2k lines.
  Done.
- R2b, the lowering simulation: 19 modules, 5.1k lines. Not done.
- Together: about 100 decisions (D520–D619) and 131 commits since 2026-12-01.

It is generic in the program: it proves whatever VCode the lowering emits, and that VCode is the
13–55x code.

**What the shape loops need.** Three layers:
1. **The algebra fact,** proved once per algebra class in Agda: associativity (reduce),
   affine composition (affine), store-shape (the result sits in one field), the carrier applied once
   (function carriers). Small: tens to low hundreds of lines each.
2. **A loop schema per shape,** proved once, generic in the algebra: forward loop, destination
   passing (a segment ending in a hole), link reversal (two segments: reversed prefix and rest),
   worklist (a stack of pending subtrees), and recursion (as today). Each is a loop invariant over a
   heap segment predicate: standard separation-logic material, about 6 schemas.
3. **The instructions inside the loop,** which R4's emission joint already covers, **if the loops
   are emitted as VCode.** The per-instruction work done so far is reused, not thrown away.

**Answering the user's question: is chunked much harder to prove than D621?**
- One element per cell **is** chunking with K = 1: s = 0 and e = 1 always, and the header words
  vanish. A proof generic in a *slice descriptor* (where a cell's live elements are) yields D621 as
  the instance whose descriptor is constant. So it is one proof, not two.
- What chunking adds, per schema:
  - the abstraction "the list is the concatenation of each chunk's `v[s..e)`", with `s ≤ e ≤ K`;
  - an inner index loop inside each chunk.
  
  *Estimate:* **1.5–2x the D621 proof per schema.** The new kind of reasoning is index arithmetic
  over slices, which Agda handles well.
- The hardest single piece is **filter's in-place compaction**: the write position must never pass
  the read position, across chunks.
- Partial chunks (filter's output, a short list) are the main source of extra cases.
- **Compared with the first approach (A):** A's proof is long because it is per instruction, and it
  proves slow code. The shape loops need *fewer, larger* invariants on top of the same instruction
  layer. *Estimate:* the shape layer for D621 is of the order of R2b's remaining work (weeks, not
  months). Chunks add about half again.

**Per approach** (*estimates*):

| approach | new proof beyond the shared instruction layer |
|---|---|
| D (affine fold) | a ring identity (affine maps compose) + the forward schema: **small** |
| E (fusion) | a source-level law (cata ∘ ana fusion); no heap reasoning, but the compiler must find producer/consumer pairs: **small to moderate** |
| B (shape loops, D621) | the algebra facts + about 6 loop schemas: **moderate** |
| C (chunked) | B's schemas generic in the slice descriptor: **B x 1.5–2** |
| F (twigs) | a three-way reference case in every tree schema: **moderate, for a small gain** |
| G (shrink reuse) | the free's block size: static provenance (a typing invariant) or a size header: **moderate**, only where the switch is on |

## 8. Constants and configuration (the user, 2026-12-05)

Constants get a sensible default, can be overridden by a compiler switch, and later per
definition:
- **K** (the chunk size). Measured best: 16. A short list pays a whole chunk (144 bytes for one
  element at K = 16), so for an embedded target a smaller default (8), or growing chunks (a small
  head, doubling; not yet measured) may fit better.
- **The shrink-reuse switch** (§5.3): off by default.
- **Later, per definition:** a hot list type might want K = 32 (sum-like consumers), a list of
  small or short values K = 1.

## 9. Options for the decision

1. **D621 only** (one element per cell, inline payloads, null nil) + shape loops + the affine fold.
   - Gain: 25–50x over today; 0.6–0.85x C's instructions.
   - Proof: the smallest new layer.
   - Leaves the 1.5–3.5x of chunking on the table.
2. **Chunked, generic in K, with D621 as K = 1** + shape loops + the affine fold. Default K a
   switch (8 or 16), per type/definition later.
   - Gain: on owned rows that keep their cells, within 1.0–1.3x of fusion.
   - Proof: about 1.5–2x option 1's shape layer. It is one codegen, so choosing K = 1 later costs
     nothing.
   - Memory: worse for short lists unless chunks grow.
3. **Either, plus fusion** where producer and consumer meet. Orthogonal to 1/2: a source-level
   pass, small proof, large wins where it applies (it is the bound itself).
4. **Twigs:** not recommended. A small gain against complexity in every tree consumer.
5. **Shrink reuse:** as a switch, off by default (2.06x where it applies, costs memory and needs
   block-size knowledge).

**My recommendation:**
- **Option 2**, with K a configured constant (default 8 until growing chunks are measured).
- **The affine fold and destination passing** as standard schemas.
- **Fusion as a separate later pass.**
- **`out`/`para` as a recognised fold** (no new syntax): the sorts need it whatever the codegen.
  If option 2 is chosen, a borrowed tail inside a chunk is a fat view `(chunk, s)` in registers
  only, since D422's borrows never reach the heap (§6.1).

Option 2 contains option 1 as K = 1, so it does not close a door. The proof is written once over
slices.

## 10. Still open (not measured)

* Growing chunks (memory of short lists).
* SIMD over full chunks (needs an x86-64-v3 target: an ABI and target question).
* Hand code for the sorts (insertion and bubble in the shape-loop style; merge and heap with `out`
  as a pointer read), D621 and chunked.
* Borrowed tails in chunks: settled as fat views by D422's second-class borrows (§6.1); the cost of
  the extra register is unmeasured.
* Where Once's sorts copy (the n^2.8).
* The same rows on riscv64 / x86_32.

## Where the evidence is

* `bench/cata/hand/README.md`: every transformation with its fact (items 1–17).
* `bench/cata/hand/results-2026-12-05.txt` (D621, all rows) and `results-2026-12-05-variants.txt`
  (chunked, affine, fused, twigs).
* `bench/cata/hand/run.sh`: hand vs C, plus the cata alone by TSC; variants by `V=` and `ASX=`.
* `bench/sort/`: the sorts (C references, Once insertion and bubble, `run.sh`), and
  `bench/sort/README.md`.
* D620 (codegen first) and D621 (inline payloads, null nil) in `docs/compiler/decision-log.md`.
