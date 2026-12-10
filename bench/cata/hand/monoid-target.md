# T3b target: the forward monoid arm (from the hand asm, 2026-12-10)

Sources: `bench/cata/hand/{bool-and,bool-or,list-count}.s` (`CASE=1` variants), `bench/cata/c/{bool-and,bool-or,list-count}.c`,
`bench/cata/results-2026-12-10-monoid.txt`, the README section "The monoid arm's targets". No compiler change was made.

## 0. Measured facts the target rests on

- **Layout (read from the lowering, confirmed by a build).** `Unit + Unit` is `wsz = suc (0 ⊔ 0) = 1` word, its tag.
  `lowP linl` gives `vtag t 0`, `linr` gives `vtag t 1`. The surface Bool is false = `inl` = 0, true = `inr` = 1
  (`==`'s `vnz` flag is the `inr` side). `List Bool = μ(1 + (1+1) ⊗ Id)` is `lay-null` (`muLay (Kone ⊕f _)`), so the
  cell is `cellW lay-null 3 = 2` words. In `cellOrd` order that is **[link @0, tag @8]** (D633: `cellLink`, `consHead = 1`).
  The hand harness `list-common.s` keeps the pre-D633 mirror, [head @0, link @8]. It has the same instruction count.
- **Instruction count per element (hand).**
  - Owned: 5 (op, keep prev, load link, test, jnz), then one splice. gcc: 6 (a free per cell).
  - Borrowed with the op as an instruction: 5 (`andq/orq mem,acc`; `jz/jnz` out; load link; test; jnz). gcc: 6.
  - Borrowed as a case on the tag: 5 (`cmpq $0,mem`; `je/jne` out; ...). It has no accumulator.
  - count: 4 borrowed (`inc`, no head load) and 5 owned.
- **Time.** Every loop is bound by the dependent link-load chain, about 2.85 TSC ticks per element. Against C
  (`c-null`, the row alone) the hand code is 0.93–1.00. The op form and the case form are equal within noise.
  The early exit pays exactly as far as it skips: a zero halfway costs about 0.5 of the borrowed walk.
- **Once today.** No fold is recognised: `sumFold?` is `Int`, head + acc, a sigop. Under `--vcode` the fold
  alone costs, per element:

  | fold | instructions per element |
  |---|---:|
  | count owned | +91 |
  | and/or owned | +330 |
  | lent count | 333 |
  | lent and/or | 622 |
  | sum arm (for reference) | −33 against the drop |

  The default path costs 50–70x C.

## 1. The class (the recogniser's result; one record, D689: one arm, not one per op)

`monoidFold? F alg : Maybe MonoidFold`. It accepts `F = Kone ⊕f (K A ⊗f Idf)` with `A` a one-word flat type
(`Bt int`, or `One ⊕t One`) and the result type `A`. It has these fields:

- `c` is the nil layer's constant (`constOf`, extended to tags);
- `g` is what the cons layer reads of the head: the head word, or a constant (count: `g = lit 1`, so the head is
  never loaded);
- `op` is the monoid. It has the carrier words, `∙`, `ε`, the operand order (`hFirst`, D685: `acc ∙ x` or the
  opposite monoid), and optionally a zero `z` with stdlib `Algebra.Definitions.LeftZero z _∙_`. The instances are:
  - `+` on Int (today's sum: `ε = 0`, no zero);
  - and on Bool (`ε = true = 1`, `z = false = 0`);
  - or on Bool (`ε = false = 0`, `z = true = 1`);
  - later `*` (z = 0), bitwise and/or/xor, min/max on Int words.

The Bool ops are **case-shaped**: `and p = case (fst p) of inl → false | inr → snd p`. Today `sev` returns
`nothing` at a case. It needs one case on the head variable whose arms are a constant or the tail variable
(`sv-var 1`). That case is the op's recognition (the D-entry T3b asks for). The case's constant arm is the zero,
and its pass-through arm is the unit. The recogniser checks that the constant equals the other arm's tag, so the
algebra is `x ∙ acc` with `{ε, z}` as the carrier.

Negative cases the recogniser must refuse: `-`, `x + x`, the tail used twice, a non-constant nil, and Float `+`.
Each needs a named reason for `--report` (T3c).

## 2. The loop (VCode blocks; D627 layout: the cons block after the head, the loop falls through)

### 2a. Borrowed, op with a zero (case form, recommended for Bool)

```
head(cell)        : brt cell  nil []        | cons [cell]
cons(cell)        : vld h cell consHead ; brt h  ZERO-SIDE [] | UNIT-SIDE [cell]   -- and: 0 = zero; or: ≠0 = zero
cont(cell)        : vld n cell cellLink ; brt n  nil []  | cons [n]                 -- the back edge
zero()            : vlit r z ; ret r                                                -- z ∙ rest ∙ c = z (LeftZero)
nil()             : nilEnd ε c  (ret c when ε ∙ c folds to c; else vlit + op)
```

The loop has no accumulator. The prefix walked holds only units (the carrier is `{ε, z}`), so the accumulator
is `ε` by `identityˡ` and needs no register. The exit test is `brt` on the head's tag word, which is already in
VCode, already emitted (`test` + `jcc`), and already proved. **No new VIns and no emission change.** On x86_64
the emitted loop is

```
1:  cmpq $0, 8(%cur)      ; je/jne .zero      ; tag @8 (D633)
    movq 0(%cur), %cur    ; testq %cur,%cur ; jnz 1b
```

That is 5 instructions per element, the same as `bool-and.s CASE=1` `andB`. riscv64: `ld t,8(c); beqz/bnez t,zero;
ld c,0(c); bnez c,1b` (4). x86_32: the same shape with 4-byte words.

### 2b. Owned (the plain loop, D-plan: the rest must be freed anyway)

The op form needs an accumulator update. VCode has no select or `and` on words, so for Bool the plain loop *is*
the case form with a drain:

```
head(cell)              : brt cell nil [] | cons [cell, cell]                -- first rides along (D633)
cons(cell, first)       : vld h cell consHead ; brt h ZERO [cell, first] | UNIT [cell, first]
cont(cell, first)       : vmov p cell ; vld n cell cellLink ; brt n endU [first, p] | cons [n, first]
drain(cell, first)      : vmov p cell ; vld n cell cellLink ; brt n endZ [first, p] | drain [n, first]
endU(first, last)       : vfreec first last 2 ; jmp nil []                   -- the unit side's answer
endZ(first, last)       : vfreec first last 2 ; vlit r z ; ret r
```

Per element this is 6 up to the zero and 4 after it, against 5 for the `andq` form. The time is equal (measured,
`bool-and.s CASE=1` `andL`). Registers, with all four of D626's (r13, r14, rbx, rbp): cell, first, p, n. `p`/`n`
take the cell's location as in today's sum arm (the "previous before the link" trick), so the back edge moves
nothing. Four names are live at most, so nothing spills.

### 2c. Op as an arch-supplied instruction (Int monoids; count; the `andq` form)

```
cons(acc, cell[, first]) : vld h cell consHead   -- omitted when g is a constant (count)
                         ; vop s (args h acc) (r)  -- s the op's sigop, inlined in registers (D626/D739 RegEx)
                         [; brt-on (r == z) → zero]   -- only with a zero; z = 0: brt r directly
                         ; vmov p cell ; vld n cell cellLink ; brt n end … | cons [r, n, …]
```

The op is the arch's register instruction behind `vop s`. It is a field of the arch record that today is
`SumArch.rx` (the add's `RegEx`). It generalises to `MonoidArch.rx : ∀ s → isOp s ≡ true → …`, one proof per op
per arch. The exit test with a zero `z ≠ 0` costs a compare against a literal plus `brt` (2 VIns). With `z = 0` it
is `brt r`. The x86 flags of `and`/`or` make the `test` redundant, but that is an emission peephole, optional and
not needed for the target. For count, `g = lit 1` is hoisted out of the loop (`vlit one` in the entry) and
`vop add (one, acc)`. Emitted it is `addq %one, %acc` (`inc` is a peephole), which gives 4 borrowed and 5 owned.

**Choice.** Bool uses the case on the tag (2a/2b): it needs no new instruction or sigop, no `Bool`-as-word fact
in the arch record, and its speed is equal. Int monoids use the arch-supplied instruction (2c): their op is a
real sigop already in `vop`. So the arm has one function `monoidFoldFun j wE wC (MonoidFold)`. It replaces
`sumFoldFun`, and its cons block is built from the op's lowering: `opCase z` → `brt h`, or `opIns s g` → `vop s`.

## 3. The proof shape (D632 loop invariant over `LSeg`; `VCode.Arm.Monoid.ForwardFold` for the algebra)

- Invariant at `cons`: the list is `pre ++ ys`, the cursor is at `ys`, and the accumulator is
  `lfold ε pre` (op form) or `All (_≈ ε) pre` (case form). Owned also holds `LSeg first … cell` intact, for
  `vfreec`.
- Normal exit: `reassoc` (exists), `lfold ε xs ∙ c ≈ rfold c xs`.
- Zero exit: a new lemma over stdlib `Monoid` + `LeftZero z`: `lfold z xs ≈ z`, hence
  `lfold ε pre ≈ z → lfold ε (pre ++ rest) ∙ c ≈ z`. Case form: `pre` all units, so `lfold ε pre ≈ ε`
  and `ε ∙ z ≈ z`. That is the one extra case of the loop invariant the plan names.
- Bool instances come from stdlib `Data.Bool.Properties` (`∧-isMonoid`-style bundles, `∧-zeroˡ`, `∨-zeroˡ`),
  carried to tag words by `inl ↦ 0`, `inr ↦ 1` (the `vtag` lemma, no arch fact).
- Modules (T4b scheme, under `LinCore/VCode/Arm/Monoid/`):
  - `ForwardFold` (exists);
  - `Zero` (the LeftZero exit lemma);
  - `Op` (the op record: lowering, effect, optional zero; instances Add, BoolCase);
  - `Function` (`monoidFoldFun`, from `ListSum/Function`);
  - `Loop`, `Blocks`, `Segment` (migrated from `ListSum/*`, generic in the op);
  - `ListSum/*` becomes the `Add` instance, or is deleted.

  The recogniser goes in `CoreOpt.Rewrite` (`monoidFold?`, replacing `sumFold?`), and `CoreOpt.SymbolicRun`
  inverts it. The arch record grows from `SumArch` to `MonoidArch` (`rx` per op). The case form needs no new field.
- D700: state the block facts over the op as a variable. Do not compare two spellings of `monoidFoldFun`'s code.

## 4. What the hand asm leaves open (for the D-entry)

- The borrowed loop (2a) is a **lent** fold. Today that is `bcata` / `Image.bfoldᴵ`, a call per node on both
  paths, and `blockFun`'s schema choice sees only `kfold`, the owned fold. So the borrowed target needs the
  schema at the lent fold as well. This is T5's "lent fold in constant stack", and it also fixes
  `fold-long-list`'s abort. The read-only loop has no frees and no `first`.

- The owned case form spends 1 more instruction per element than `andq` until the zero and saves 1 after it,
  for equal time. Choosing it for Bool keeps VCode unchanged, so it is principled under the "no codegen layer
  change" rule.
- The codegen freeze (D757) will show the emitted-code change for list-sum only if `monoidFoldFun`'s Add
  instance emits differently from `sumFoldFun`. The target is a byte-identical list-sum (`cmp` the `.s`).
- `--report` lines: `forward-monoid(and, zero=false)`, `forward-monoid(or, zero=true)`, `forward-monoid(+)`,
  `forward-monoid(+, g=const 1)` for count.
