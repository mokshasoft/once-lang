# Draft decision: the null-nil exchange in place (D-number to be assigned; the code says D803)

Plan 0.159 T5 (reuse in place), the lever "xchg in place".

## Why

`VCode.Compile.Lower.xchgL lay-null` (D505's exchange of a null-nil node: a list cell, its
layer `1 + G (μ…)`) read the old layer out with `muOut … true` (a join; a cons node's cell
freed) and then built the new node with `muIn` (a join; a cons layer a freshly allocated
cell). A list map or any fold that rebuilds its list cell by cell therefore freed a cell and
allocated one of the same size at every element. The free and the alloc are pure overhead:
the old cell is owned (the exchange consumes the node), has exactly the new cell's size
(`cellW lay-null w`), and is never read again.

bench/cata, x86-64, per element (owned): list-general -29 instructions, list-map -58
(borrowed -58). The risky subset is unchanged.

## The rule

The exchange is one join (`branchJ (hd p) (suc w)`) over the old node's word:

- old node null (tag word 0): the old layer is the tag 0 (`vtag … nullTag` on every name of
  the layer) and the new node is built as `muIn` builds it (a nil layer: the null node; a
  cons layer: a fresh cell), then a jump to the join;
- old node a cell: its layer is loaded (`vtag consTag`, `ldN p 0`), then a branch on the new
  layer's tag (`arms (hd l)`):
  - new tag 0: the cell is freed (`vfree p (cellW lay-null w)`), the new node is the null
    word, jump to the join;
  - new cons: the new payload is stored over the old one (`stN p 0 (cellOrd …)`), the new
    node is the same pointer `p`, jump to the join (the cell kept: no free, no alloc).

`arms t f₀ f₁` is the generic two-block branch (reserve two labels, branch, fill them in
order). The VCode is the prototype's (5aa875108) label for label and name for name; the
prototype's `xnArms/xnLc/xnLn` are replaced by `arms`, `xnFree`, `xnKeep`.

No Spec change, no change of any VCodeCorrect statement.

## The proofs

Data once: one helper per shape, its lemmas shared with the existing users.

- `Lowering.PointLowering`: `ArmsAt`/`armsAt` (the two blocks of `arms`, their code, their
  `Fin`s); `caseAt` and `ecaseAt` are now derived from it. `JoinAt` gains `finZ`/`finN`
  (each arm's `Fin` to the end of the join), so a branch nested inside a `branchJ` arm is
  reached from the join.
- `Lowering.BlocksGrow`: `arms-g`, `xnNil-g`, `xnCons-g`; `xchgL-g lay-null` via `branchJ-g`.
- `Image.Refers`: `arms-ok`; `xchgL-ok lay-null` via `branchJ-ok`/`pre-ok`/`muIn-ok`/`seqI-ok`.
- `Shape.Lowering`: `arms-ok` moved from module `Cs` to module `Mu` (shared by case and the
  exchange); `xnNil-sh`, `xnCons-sh`, `xchgL-null`.
- `Sim.Exchange.Runs` (module `XS`): the runs split into heads and arms over one record
  `Lands σ₀ ws mX` (the join reached, its names holding `ws`, the environment agreeing below
  the start, the trace), composed by `lands-pre` and closed by `lands-jmp`:
  `xNilHead` (branch + the tag-0 layer), `xConsHead` (branch + tag + load), `xFree`
  (branch + free + null tag + jump: the heap frame `Frm … [b]`), `xKeep` (branch + store +
  jump: the heap changed only at block `b`, the new payload `At` the cell, the allocator
  unchanged). The null-node build reuses `BuildNode.inNil/inCons` unchanged (continuation
  `XS.kJ`, the jump to the join).
- `Sim.Exchange.CaseKit`: `XC` takes the `xchgL lay-null` code; `finish` consumes a `Lands`.
- `Sim.Exchange.OldNil` (nil→nil, nil→cons): `xNilHead`, then `inNil`/`inCons`, a shared
  `nilLand`; places `ext θ i 0` / `ext θ i nx` as before.
- `Sim.Exchange.OldCons`: cons→nil: `xConsHead` + `xFree`, place `ext θ i 0` (as before,
  the free now after the load). cons→cons (new): `xConsHead` + `xKeep`, the placement
  unchanged (`θ′ = θ`): the heap differs only at the block `θ i`, every carried value is off
  it (`offOld` from `Inj` and `Good i h`), so the frame `Frm H H′ al al [θ i]` carries them
  all (`XT` with `Agree θ θ` trivially); the new node is `vcons` at the same place, its
  payload `At` the cell from `xKeep`, its block live as before (allocator unchanged).

## Checks

make agda on every edited module (exit 0; slowest edited module Shape.Lowering ~40 s,
OldCons 40 s, OldNil 32 s); VCodeCorrect X86-64, X86-32, RiscV64 exit 0; MAlonzo
regenerated, cabal build exe:once exit 0. Emitted code: identical to the prototype
5aa875108 (freeze --build with both compilers, 9,072 of 9,072 rows the same); against
D801/D802 it carries the prototype's change (list-general -29, list-map -58 instructions per
element on x86-64), for approval at the master merge. Exit tests and the full freeze gate
were not rerun on this branch (the emitted code is the prototype's, which passed exit tests
224/224 + seL4 on x86-64).
