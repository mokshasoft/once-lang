# bench/sort — D509's sorts as a benchmark (plan 0.159, D620)

The input: `[v_1 .. v_N]`, `v_i = i * 7919 mod 10007` (built by `sort.main.once`'s `ana`, or by
`c/sort.h` over bench/cata's list). The answer: chkL of the sorted list (plus 1000 * sum of the input
when borrowed), so a wrong order shows in the exit code.

| sort | Once | C (`c/`) |
|---|---|---|
| insertion | `sort-insertion.once`: a fold of inserts; insert is a fold over the sorted list whose carrier is a function of the pending element (`Unit + Int -> List`) | each cell relinked by a pointer-to-pointer walk |
| bubble | `sort-bubble.once`: a pass is a fold whose carrier is the list's first layer; n passes a Nat fold over fuel | n passes, payloads swapped |
| bottom-up merge | not written: a merge looks at two heads, and Once has no `out`/`para` (one layer off costs a whole fold) | the binary-counter form, cells relinked |
| leftist heap | not written: meld needs two heads, likewise | a heap node per element, the cells reused for the output |

`run.sh [ROW...]` (env `LIST_N`, default 2000) builds and measures Once (where it exists) and C, in
Once's layout today (`c-best`) and with null nil (`c-null`, `-DNULLNIL`). Once's sorts are about
1000x C at N = 200 and grow as about n^2.8, so measure them at N = 100–200.
Results: results-2026-12-05.txt. Findings: docs/design/cata-codegen-findings.md §6.
