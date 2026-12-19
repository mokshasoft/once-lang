# bench/cata — every cata flavour × linearity, in Once and in C

The cata is the backbone of a data-processing program, so its code generation decides
Once's performance. This suite dogfoods the cata codegen the way S5's sorts dogfood the
in-place passes. It has one Once program per **(flavour, linearity)** cell, two C programs
per cell, and a runner that checks they all agree and counts what each costs.

```
bench/cata/run.sh                 # all rows (LIST_N=50000; the function-carrier rows need ≤ 20000 today)
LIST_N=20000 bench/cata/run.sh    # the run in results-2026-12-01.txt
bench/cata/run.sh list-map tree-map
```

Each row is measured four ways, and all four must exit with the same code (else `FAIL`):

| column   | what it is |
|----------|------------|
| `once`   | `once build`: room checks on |
| `once-u` | `once build --unchecked`: no room checks (`once − once-u` is what the checks cost) |
| `c-rec`  | the C a functional programmer writes: one recursive function per cata, a fresh cell per output node, each owned input cell freed (the **general cata** under gcc -O2) |
| `c-best` | the **specialised shape** a codegen could emit for the flavour: loops, destination passing, in place over owned data, an explicit stack (the POC of what to generate) |

The C allocator (`c/pool.h`) is Once's: one 8 MiB region, a free list per size, no
headers, and an exhausted region aborts. A Once row is joined as
`<kind>.prelude.once + <row>.once + run line + <kind>.main.once`. Its output, if any, is
consumed by an order-sensitive checksum, so that a wrong order, a wrong mirror or a lost
element changes the exit code.

## The table: flavour (by the algebra's shape) × linearity

A cata's algebra gets one layer whose recursive positions hold **results**. What the
algebra does with those results decides whether a forward loop is enough. Three cases:

- **store**: the algebra puts each result into a field of the cell it builds.
- **reduce**: the algebra combines the results with an operator.
- **read**: the algebra inspects a result to decide what to build.

| row | flavour | algebra shape | backward pass? | **owned** (input consumed) | **borrowed** (input used again) |
|---|---|---|---|---|---|
| list-map | map | store | **no**: destination passing (the new cell's link is a hole the next step fills) | in place: 0 alloc, 0 free | 1 alloc/elem |
| list-mapb, list-mapc, list-mapf | list-map whose algebra branches; is a function called; holds a fold (plan 0.159 C12) | store | **no** | in place; `mapf` allocates its inner list only | 1 alloc/elem |
| list-mapw | map, the layer grows (`Int → Int × Int`) | store | **no** | 1 alloc/elem (a larger cell), the input freed: no in-place reuse | 1 alloc/elem |
| list-filter | filter | store or pass through | **no**: a dropped element leaves the hole open | kept cells relinked, dropped freed | 1 alloc/kept |
| list-expand | concatMap (1 → 2) | store (into the innermost new cell) | **no** | reuse + 1 alloc/elem | 2 alloc/elem |
| list-sum | sum | reduce, associative | **no**: an accumulator, front to back | free/elem | nothing |
| list-count | length (`1 + acc`) | reduce, a monoid over g(head) = 1 | **no** | free/elem | nothing |
| bool-and, bool-or | all-and / all-or over `List Bool` | reduce, a monoid with a zero; the algebra a `case` | **no** | free/elem | nothing; stops at the zero |
| list-foldl | left fold | function carrier (acc), applied at once | **no**: fused, a loop carrying acc | free/elem | nothing |
| list-rev | reverse | function carrier building cells | **no**: fused | links rewired in place, 0 alloc | 1 alloc/elem |
| list-general | `(r·r + a) mod 1009` | reduce, neither associative nor affine | **yes**: pending payloads on a stack (or links reversed) | free on the way down | stack only |
| list-scan | scanr (+) | read (the payload needs the result) | **yes** | in place: reverse down, rewrite + restore back | stack + 1 alloc/elem, built from the end |
| tree-sum | sum | reduce, assoc + comm | no pending *results*; a worklist of nodes (depth h) | free/node | nothing |
| tree-height | 1 + max | reduce (rewritable as deepest leaf) | worklist of (node, depth) after the rewrite; else frames | free/node | nothing |
| tree-map | map | store | one child by destination passing, the other on the stack | in place, any order, 0 alloc | 1 alloc/node |
| tree-mirror | mirror | store (permuted) | as map | 2 links exchanged in place | 1 alloc/node |
| tree-prune | filter on trees | store or drop the children's results | pre-order is legal (dropped results need not be made) | cut subtrees freed, node becomes the leaf | 1 alloc/kept |
| tree-general | `(l·l + v + 3r) mod 1009` | reduce, general | **yes**: frames (node, visit, left result), depth h | free/node | frames only |
| tree-flatten | in-order to list | function carrier; **shape change** (4-word → 3-word cells) | traversal stack (right to left, push onto acc) | free tree + alloc list (or reuse a cell, one word spare) | 1 alloc/node |
| list-drop, tree-drop | baseline | — | — | build + free | build + sum |

So map, filter, expand, the associative reductions, and the function-carrier folds that
are applied at once need no backward pass over a list. They need no stack at all. Only an
algebra that *reads* a result (scan) or *reduces it non-associatively* (general) needs
one. On a tree, every flavour except an owned in-place map or mirror keeps O(height) of
something: pending nodes for most, pending results only for the general reduction.

Three ways out of a backward pass that the compiler cannot see from the shape alone:

- **Associativity** of `+`, `*`, `max`, `and`, `or`, `xor`. Known for primitives, so the
  compiler can use it.
- **Affinity**: `r ↦ c·r + a` composes, so it runs as a loop.
- **Rewrites** such as height = deepest leaf.

## What the first run found (results-2026-12-01.txt; per element = per list cell or tree node)

The costs below are per element, after subtracting the same mode's drop baseline:

| row | once | c-rec | c-best | once / c-best |
|---|---:|---:|---:|---:|
| list-drop (total, build + free) | 765 | 31 | 26 | 29× |
| list-sum owned | 435 | 1 | 1 | ~435× |
| list-general owned | 539 | 13 | 23 | 23× |
| list-map owned | 899 | 25 | 22 | 41× |
| list-filter owned | 758 | 20 | 14 | 55× |
| list-expand owned | 1481 | 56 | 56 | 26× |
| list-scan owned | 1083 | 37 | 30 | 36× |
| list-foldl owned | 559 | 8 | 13 | 43× |
| **list-rev owned** | **2,571,078 (quadratic)** | 11 | 22 | — |
| tree-drop (total, grow + free) | 1410 | 91 | 95 | 15× |
| tree-sum owned | 297 | 3 | 0.5 | ~600× |
| tree-general owned | 347 | 21 | 17 | 20× |
| **tree-map owned** | **3703 (n log n)** | 24 | 22 | 172× |
| **tree-mirror owned** | **3682 (n log n)** | 21 | 22 | 171× |
| **tree-flatten owned** | **3504 (n log n)** | 23 | 15 | 234× |

1. **Room checks are 3–4 % of Once's instructions** (`once` vs `once-u`, every row). They
   are not where the 20–600× goes. Batching them is worth doing, but not first.
2. **Copies from variable-level sharing.** Four rows copy data the algebra only takes
   apart, and these are the bold rows above:
   - `(fst t, snd t)`, with both parts non-flat, warns "the two components of a pair" and
     copies `t`, a whole subtree, at every node. That costs O(n log n) in tree-map and
     tree-mirror.
   - `snd p (… fst p …)`, an application whose function and argument project the same
     variable, warns "the function and the argument of an application" and copies `p`.
     In list-rev `p` holds the rest of the closure chain, so the whole chain is copied at
     every step: O(n²), 51 G instructions at n = 20000. tree-flatten, the same pattern on
     a tree, is O(n log n).
   - The sharing check is per variable (`Linear.agda` `sharedIx`). Disjoint projections
     are only recognised for a fork's arms (`ov`), not for a pair or an application.
     `In (inr t)`, the whole layer, is cheap: tree-map with it costs 64 M instructions,
     against 165 M with `(fst t, snd t)`.
3. **The function-carrier folds run out of room.** list-foldl aborts between 35k and 40k
   elements, and list-rev between 20k and 25k. That is ~220 bytes per element of closure
   chain, where a fused loop needs none.
4. **The general codegen costs 300–900 instructions per layer**, against 1–25 in C.
   Three quarters of a hot block is `movq` between frame slots, plus a call per layer and
   per alloc. Even list-sum, an associative reduction, runs as the general fold: pointer
   reversal down, then back up.
5. **Recursion vs loops in C.**
   - Lists: in instructions `c-rec` ≈ `c-best`. In cycles the loops win 1.3–2×: list-map
     owned is 1.36 M cycles recursive vs 0.76 M in place.
   - Trees: native recursion ≈ the explicit stack, as D517's prototype found. The stack is
     never slower, but recursion is not slower either.
   - The specialised shape pays off most where it removes allocation (owned map, filter,
     rev, scan: in place).

## The monoid arm's targets (plan 0.159 T3b; results-2026-12-10-monoid.txt)

Three rows test the sum arm generalised to any monoid (D685, D689): `bool-and` and `bool-or`
over a list of `Bool` (`Unit + Unit`: its own prelude and main, `bool.*.once`; `BOOL_AT=k` puts
the monoid's zero at element k), and `list-count` (`cons x acc = 1 + acc`). Their hand code is
in `hand/` (`hand/run.sh` runs them; `ASX="--defsym CASE=1"` the variant below).

- **Layout.** `Bool` is one word, its tag: false = `inl` = 0, true = `inr` = 1. A `List Bool`
  is null-nil, 2-word cells. So `and`/`or` on the tags are the machine's `and`/`or`.
- **Owned**: the plain forward loop, as `sumL`: the op on the head word, the chain spliced
  onto the free list at the end. 5 instructions per element; gcc's loop is 6 (a free per cell).
- **Borrowed**: a forward read loop that **leaves at the zero** (false for and, true for or).
  The op is one instruction (`andq`/`orq` with the head in memory) and its flags are the exit
  test, so the exit costs one branch: 5 instructions per element, gcc 6. A variant (`CASE`)
  tests the head's tag instead (the algebra's `case`, no accumulator). Borrowed, it has the same
  count. Owned, it has 6 per element up to the zero and 4 after it (a walk to the splice). The
  time is the same.
- **count** never loads the head: `inc` plus the link chain, 4 (borrowed) or 5 (owned).
- **Time.** Every loop is the dependent link-load chain: the row alone is 0.96–1.00 of C
  (`c-null`), about 2.85 TSC ticks per element. A zero halfway halves the borrowed fold.
- **Once today.** Neither the default path nor `--vcode` recognises these folds (the sum arm
  is `head + acc` on `Int` only), so they run the general fold. Under `--vcode` that costs +91
  (count) and +330 (and/or) instructions per element owned, and 333 / 622 for the lent fold,
  with no early exit. The sum arm costs less than the list's drop.
