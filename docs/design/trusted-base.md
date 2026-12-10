# The trusted base: each postulate's fate

Target (the user, 2026-12-10; plan 0.111 §5): nothing trusted but the CPU semantics (with the encoding), the
platform's contract (entry state, syscalls: "outside main", accepted for now) and the logic. This file records,
postulate by postulate, what happened to the ones plan 0.111 §5 lists as **"Provable, to plan"** and are small
(the string facts, `bisimS-to-eq`). The rest of §5 (`<arch>-runtime`, the per-arch contracts, `Certified`'s
premises, the encoding) is tracked in plan 0.111 and plan 0.159.

## Removed (branch 0.159-small-postulates)

| Postulate | Where | Fate |
|---|---|---|
| `bisimS-to-eq` (bisimilar ⇒ equal on `νS`) | `Once.Semantics.Functor.Laws` | **Gone.** Its only uses turned a bisimulation into an equality for three laws nobody imports: `anaS-Out-id` (`Functor.Laws`), `sem-CoIn-CoOut`, `sem-ana-Out-id` (`Semantics.Value.Laws`). They are now stated as `_∼S_`, which is what is proved. `Functor.Laws` gains `∼S-refl`. `AnaErased` (the one apex-cone importer of `Functor.Laws`) only ever used `_∼S_`. |
| `alpha⇒¬digit` (`isAlpha c ≡ true → isDigit c ≡ false`) | `Once.Target.SymbolInjective` | **Proved, restated.** The length-prefix argument needs a digit predicate that is disjoint from an identifier start; it never needed the primitive `isDigit`. Its digit is now `isDecDigit` (one of '0'..'9', decided on the char's code), and `digit-elim` pins a digit to one of ten literals, on which `isAlpha` computes. So `alpha⇒¬digit : isAlpha c ≡ true → isDecDigit c ≡ false` is a theorem. Consumers moved with it: `SymbolFresh`, `SymbolValid`, `LabelSymbols`, `Arith.SigOp.DigestInjective`, `LinCore.Bridge.Program.ExternalNames` (its `zenc-digit` is now `digit-elim` over ten `refl`s). The compiler's own `symbol-char?` still calls `isDigit`; nothing about it is assumed. |

`Once.Semantics.Value.Laws` did not check since plan 0.98 (`Res`-valued `unfoldS`/`sem-CoOut`) and was a backstop
island; it is revived against the `Res` layer and leaves `scripts/backstop.islands`. `sem-CoIn-CoOut` now reads
"if `CoOut` observes a layer `l` of `x`, `CoIn l ∼S x`" (an observation may stop since plan 0.98).
`Once.Semantics.Machine.Laws` stays an island: it imports the gone `Once.IR.Semantics.Value.Laws` as a `public`
re-export, and repairing it means keeping a `public` import (left to whoever needs the module).

## Not provable in stock Agda (findings)

### T1/T2 `toList-++`, `toList∘fromList` (`Once.Postulates`)

**Unprovable as stated, in stock Agda 2.8.0 and 2.9.0 with stdlib 2.3.** `String` is a builtin whose
`primStringAppend`, `primStringToList`, `primStringFromList` compute on literals only. The only facts Agda exports
about them are in `Agda.Builtin.String.Properties`: `primStringToListInjective` and
`primStringFromListInjective` (2.9.0 adds none). Injectivity alone does not give either fact: a model where
`toList` is any injective map unrelated to `fromList` and `_++_` satisfies both primitives' exported properties and
refutes both postulates. The stdlib states the same facts (`Data.String.Unsafe.toList-++`, `toList∘fromList`) by
`trustMe`, i.e. the same trust under another name.

Users (2026-12-10):

- **Symbols** (`toList-++` and `toList∘fromList` of `showNat`/`z-encode`): `Target.SymbolInjective`, `SymbolValid`,
  `SymbolFresh`, `Adequacy.LabelSymbols`, `LabelSymInj`, `ImageLabelsDistinct`, `Arith.SigOp.DigestInjective`,
  `LinCore.ImageSyms`, `LinCore.Bridge.Program.ExternalNames`, `CCC.Codegen.AllocOutline`. **Plan 0.163**
  (structured symbols: a symbol as data, rendered to text only at the printer) removes these uses: the
  injectivity arguments then run on the structure, not on `String`.
- **The front end** (`Adequacy.SpecFront.Render`, `Words`, `GuardBack`): `showCanonical` injectivity and the
  Spec lexer's `fromList` words. Not in plan 0.163's scope as written.
- **`once fmt`'s proofs** (`Format.Proof.*`: `Lexing`, `LexOK`, `Rerender`, `Written`, `Words`, `Walk`, `WF`,
  `Expr`, `Module`, `Sources`, `GAnchors`, `ItemsLex`): `toList ∘ fromList` of a rendered lexeme. Not in plan
  0.163's scope.

The route for the last two is the same as plan 0.163's: keep text as `List Char` in what the proofs reason about
and convert to `String` once, at the boundary, where the only fact needed is the exported injectivity. Not done
here: it reshapes the front end's and the formatter's types (a plan of its own; plan 0.163 should say whether it
takes them).

### T3 `isDigit-value` (`Once.Postulates`) — needs the user's decision

`isDigit c ≡ true → toℕ c ∸ toℕ '0' < 10`, used by `Format.Proof.LexOK` (a float literal's fraction fits its
digits, so `once fmt` prints it back). **Unprovable while the Spec's lexer uses the primitive**: `primIsDigit` is
opaque on a variable char and Agda exports nothing about it, and the theorem it serves would be false for a
`isDigit` that accepted any non-ASCII digit. It cannot be avoided in the proof: `Once.Spec.Surface.Lexing`
(`Digits`, `Fraction`, `lex-int`, `lex-float`, `lex-ident`) decides digits by `Data.Char.isDigit`.

Options:

- **A. The Spec's lexer decides a digit on the code** (as `isDecDigit` above, or `48 ≤ toℕ c ≤ 57`), defined
  in the Spec (`Once.Name.Chars` or `Spec.Surface.Lexing`). T3 becomes a theorem by the same `digit-elim`
  argument. GOAL/Spec: a Spec text change (D-entry), but the language is unchanged: Agda specifies `primIsDigit`
  as Haskell's `Data.Char.isDigit`, which accepts exactly '0'..'9'. Runtime: compile-time lexing only (a
  ten-way comparison instead of one primitive call); emitted code unchanged; no codegen change.
- **B. Keep T3** as a tool hypothesis (testable on the extracted code by enumerating the 1 114 112 chars).

Recommendation: **A** — it is the user's target (no trusted assumption about the tools), it costs nothing at
run time, and it makes the Spec say what it means instead of inheriting a primitive's documentation.

## The external call (plan 0.111, status 2026-12-10, branch 0.111-s2: S5 run without S3, not closed)

| Trusted item | Where | State |
|---|---|---|
| `external-sigop-contract` ×3 | `ArchCorrectness/<arch>/ConcFlatSim` | **A definition** (D769 S4 (a)): its `env sym ≡ nothing` conjunct is the file's arith table. Restated at the call past the moves on all three arches (S2.1, S2.4), flagged for the user at merge. |
| `external-sigop-call` ×3 (the rest of the old contract: the event (b) and `CompiledCorr` after the call (c)) | same | **Postulate**, same premises as the old contract, one conjunct fewer. Holds of any state at the call, so it hides every S5 probe from the apex. Goes with S4 (b), (c), after S3. |
| `ret-call` "the callee changes nothing" | `Arith/Backend/<arch>/RunTrace` (parameter, through `ret-call-by`) | **Still the model** (false for a conforming callee, §5 of the plan); the callees are threaded (S2.3) but unread. S3b replaces it by the callee's outcome. |
| `ev-<arch>`, `call-at-<arch>` | `Adequacy/CPU/<arch>` | **Postulates**, unchanged. S4 (b) keeps only the symbol ↦ declaration naming (plan 0.163). |
| `RegRange` ×3 (`Certified` premise) | `Once.Certified` | **Premise**, waits on S3b (D765). |

Runtime evidence (not a proof, S5): with the test stubs `Test/Emit.<arch>` now a worst-case conforming callee
(every caller-saved register overwritten), the emitter's corpus output is unchanged on every arch and path, and
mutant emitters that keep a value in `r8` (x86-64) or `edx` (x86-32) across a call, or pass riscv64's argument in
`t0` only, go red in the exit tests. The apex catches none of them until the two postulate rows above go.

## Kept (out of scope here)

`extensionality` (`Once.Postulates`) and `funext` (`Semantics.Value.Laws`): the logic, accepted (plan 0.111 §5).

## D-entry draft (number at merge)

**D— — The small postulates of plan 0.111 §5: `bisimS-to-eq` and `alpha⇒¬digit` gone; the string facts are
unprovable in stock Agda (2026-12-10, branch 0.159-small-postulates).**
`bisimS-to-eq` is removed: its three uses were unconsumed laws, now stated up to bisimilarity (`anaS-Out-id`,
`sem-CoIn-CoOut`, `sem-ana-Out-id`); `Semantics.Value.Laws` is revived against the `Res` layer (plan 0.98) and
leaves the backstop islands. `alpha⇒¬digit` is a theorem: the symbol-injectivity argument's digit is
`isDecDigit` (code-decided, `digit-elim` to ten literals), not the primitive `isDigit`, which it never needed.
T1/T2 (`toList-++`, `toList∘fromList`) cannot be proved from what Agda 2.8/2.9 exports (injectivity only);
symbols lose them with plan 0.163, the front end and `once fmt` need the same `List Char` treatment (open). T3
(`isDigit-value`) needs the Spec's lexer to decide digits on the code (option A above, the user's decision).
