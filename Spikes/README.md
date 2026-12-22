# Spikes

Small, self-contained proofs of concept that settle the SHAPE of a design before it moves into the
compiler and its proof (`formal/`). A spike is cheap to change: it imports nothing outside `Spikes/` but
the standard library, it checks in seconds, and no gate or backstop reads it. Once its shape is settled,
the design is recorded as a D-entry and migrated into `formal/`; the spike then stays only as long as its
plan is open.

Each spike directory names its plan:

| directory | plan | what it shapes |
|---|---|---|
| (`LinCore/`, migrated 2026-11-12 to `formal/Once/LinCore/`) | 0.146 (memory by a linear core) | the linear core Once compiles through: its terms, its alloc/free events over D402's two heaps, `NoLeak` and the space claim, then the pass from `Once.IR` |
| `SepFlat/` | 0.159 (register codegen: the list-sum arm, D632) | a cata arm's proof as a loop invariant over a list segment: one location map (a register write keeps the heap by computation), one `ok` lemma per instruction, the chain free (the batch free) proved once; the owned list sum's hand loop (5 instructions a cell, the list spliced whole) proved in 90 lines; `PushFrames` (arm 2, tree-general B): the push mode's joint — `Chain` with one `pushed` constructor, push/pop/call/return related, the kept word back after a call (`keep-call-pop`) |

Check with `Spikes/check.sh [module.agda ...]` (each module in its own Agda process, under
`formal/scripts/agda-safe.sh`'s memory cap).

Not here: proofs the compiler relies on (those are `formal/`, apex-reachable: no islands), and
exploratory research with no plan behind it.
