### D8xx — Plan 0.159 T4d, the `ana` lever (part A): the exponential's action fused (2026-12-14)

(Draft for the lead: the D-number and its place in `decision-log.md` are set at landing.)

- **Why.** bench/cata's build loop (`ana step`, `step p = case (next p) (stop p) (fst p == 0)`) cost 198
  instructions per element on x86-64 `--vcode` (281 on x86-32) after D799/D800. The hand target
  (bench/cata/hand/build-target.md) has no closure cell in the loop. `--dump-core` showed each arm still as
  `evω ∘ ((lamω (blift post ∘ bev ∘ blift pre) ∘ (lamωᶜ b₀ ∘ env)) ⊗ id)`: the arm's closure `lamωᶜ b₀`,
  coerced to the case's type by a second closure that converts its result (`post = case (inl∘zero)
  (inr∘id)`). Two guards blocked the existing rules. `Lifted.relamω` substitutes into the outer closure only
  over an environment of words (`known?`'s `wordsOnly`), and here the environment is a closure. G5's β rule
  takes the outer call only at a flat environment (`kcAt`'s `flatL`). So every round built two closure cells
  and called one through the other.
- **The rule** (`CoreOpt.ExpMap`). The exponential is a functor and curry is natural:
  `(g^f) ∘ curry b₀ = curry (g ∘ b₀ ∘ (id ⊗ f))`. In the core:
  `llamω t γ ∘l q ↦ llamωᶜ (kt (mpSub m b₀)) γ′ ∘l p`, where:
  - `t`'s owned form (D493/D497's certificate `ownOf t`) is a chain of `o-lift`/`o-pre` around `o-ev`. `Mp` is
    a view over the certificate, so the shape is read once. `MpV` exposes that the environment is a closure
    type, and `mp?` decides it (CATCHALL, its proofs take the `Maybe`).
  - The converted closure is found at the operand's leaf `here` by A2's `Fd`, with a new kind `at-fuse`.
    `b₀` is its call as a body at no environment (`kcOne`/`fdOne`: the owning kind's body, or the borrowing
    kind's environment lent to its body, then dropped). `p` is what is left of the operand (`fdRest`).
  - `mpSub` is the chain with `b₀` in place of the call, spelled as `ownT` spells it: `levω ↦ b₀`,
    `o-lift g ↦ g ∘l _`, `o-pre f ↦ _ ∘l (lid ⊗l f)`.
  - The fused body's known tags are taken (`kt`: the conversion's `case` meets `b₀`'s injection), and its
    grade is decided again (`gd?`). If the grade is undecided, the old closure is kept.
  - Wiring: `Lifted.relamω`'s `nothing` case, so the rule applies only where the substitution route does not.
- **`at-fuse`** (`KnownClosure.At`, which replaces the `Bool` `tl`: `at-call`, `at-tail`, `at-fuse`). A fused body
  is not copied (it appears once, in the new closure), so `branchOk at-fuse = true`. The borrowing kind
  still needs a flat environment, as at a call (D799 (2): its lent body's copies are copies). The other
  callers keep their meaning: `evAt at-call` (KnownTag, was `false`) and `evAt at-tail` (Lifted.root, was
  `true`).
- **Cost.** One closure cell fewer per fusion, and nothing copied. The new closure's owned call moves its
  environment, as the old outer call moved the inner closure. Its lent call copies the environment once
  (`cin`), as the old one did through `bev`. The body appears once. After the fusion, G5 takes the arm's
  call (`evω ∘ ((lamωᶜ b′ ∘ p) ⊗ id)`, `b′` branch-free), and `ktC` does the round's case-of-case. One pass is
  enough (bottom-up). The build round's core after CoreOpt holds no closure (`--dump-core`: no `lamω`/`lamωᶜ`
  in L3's `iter`).
- **Proofs.**
  - `CoreOpt.ExpMapLaws`:
    - `one-call`: the found closure's call as a term at its level equals its body at none.
    - `fd-K`: the operand computes the found closure, related to what is left of it by `Laws.KT (kωᶜ b₀)`
      (the existing relation for an owning closure's known body). Proved from `fd-sound`, `fd-call` and
      `MonadLaws.fmap-R`.
    - `mp-call`: by induction on `Mp`, the chain around the call is the chain around the body. The base is
      the `KT` hypothesis. The steps use `>>=-cong`, `ret-bind` and `fmap-bind`.
    - `exp-call`: both closures mean the same function, by `lg-coh`, `own-≈` (D493), `mp-call`, `kt-sound`
      and `lg-coh`.
  - `CoreOpt.MonadLaws`: `fmap-bind`, `bind-fmap` and `fmap-ret` moved there from KnownClosureLaws'
    `private` block (data once), plus `fmap-R`.
  - `Sound`: `expMap-R`/`expG-R`/`exp-k`, the closure rule's shape (`subst-R`/`subst-k`) at the fused closure.
  - `OpsKept`: `expMap-ok`. The fused body's ops are among the converting closure's (`mpSub-ok`) and the found
    closure's (`fdOne-ok`). The rest's ops are among the operand's (`rest-ok`).
  - No Spec change, no change to `Implementation.agda`, no new postulate.
- **Measured** (bench/cata build loop, `b20000`/`b40000` scratch programs of the design,
  `(I(40000) − I(20000)) / 20000` per element, including sumL's 5):
  - x86-64 `--vcode`: 198 → **67**.
  - x86-32 `--vcode`: 281 → **85**.
  - Both are the design's target (the `destruct` form without arm closures). riscv64 was not measured.
  - bench/cata (default build, LIST_N 50000), per element: `list-sum` owned 198 → 67 and borrowed 202 → 72;
    `list-map` owned 393 → 262 and borrowed 429 → 299. Every row drops by 131, its build loop.
  - bench/audit loop rows (x86-64 d/v/vi): all 72 row/column cells identical in exit code, text and per-use.
    No audit row has a coerced closure.
  - Risky subset (x86-64, `--vcode` and `--vcode --inline`, `.s` lines, old → new): cmp-all 762/1205,
    float-cmp-order 1664/2211, float-cmp-rest 1975/2602, monoid-and 1668/3902, monoid-or 1668/3902 and
    mul-wrap 1053/1511. All are unchanged.
- **Checks.**
  - `make agda` exit 0 on each edited or new module: MonadLaws, KnownClosure, KnownClosureLaws, ExpMap,
    ExpMapLaws, Lifted, KnownTag/KnownTagLaws (through Sound), Sound, OpsKept, PipelineSound, LentPassSound,
    AtApex, LentOpsKept and LentArmLaws.
  - VCodeCorrect ×3 exit 0.
  - MAlonzo regenerated (new `MAlonzo.Code.Once.LinCore.CoreOpt.ExpMap` in once.cabal), cabal build.
  - Exit tests 224/224 on x86-64, x86-32 and riscv64, and seL4 ×3 passed.
  - Emitted code changes, for approval at the master merge.
- **Left.**
  - The full freeze (the lead's, once per lever).
  - The design's audit row `iter-caseclo-mu`, not added here.
  - The design's part B (a constant-tag branch in VCode) was dropped per the review. Its target goes to
    generic-walk L1.
  - The gap to the hand row (67 → 18) is outside this item: `==` inline and compare-and-branch (plan 0.165),
    alloc, inversion, SPLITFL (a user decision).
  - OpsKept checks in about 70 s. The rest of the module took about 57 s with the new clause stubbed, so most
    of that time is not from this item. The new clause needed `l⊆ {xs = P ds t}` explicit: without it,
    unifying against `llamω`'s ops ran past 300 s.
