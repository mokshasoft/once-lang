# SPIKE-GENERIC-SYNTAX — the kernel's syntax as a binding signature (2026-11-27)

> The user's question: should the Spec's traversals be generic? Not "is it
> needed" but "how much simpler would the proofs, and the Knot, be?"
> Each step has a success criterion; the `refl` tests have a negative
> control. Modules are untracked, in `POC/tmp/` (outside the trust roots,
> as earlier spikes in `bootstrap/tmp`), until the result is decided.

## 0. What is hand-written today

- `Spec/Syntax.agda` (1284 lines): `RTm`/`RTy` by hand; per operation, one
  clause per former, for terms and types: `renTm`/`renTy`, `subTm`/`subTy`,
  their congruences, the FOUR fusion lemmas (`renTm-renTm`, `subTm-renTm`,
  `renTm-subTm`, `subTm-subTm`) and `subTm-id`.
- The metatheory adds separate typing lemmas for renaming and substitution
  (`ren-ty`, `Sub⊢`), each by induction over the 55 typing rules.
- The object level already has the generic form: `Lib/Syn` (a binding
  signature, Allais et al.), `Lib/SynTrav` ("renaming and substitution are
  ONE theorem, instantiated twice"). The Knot's signature of the kernel is
  read back out of the Spec by a generator.

## 1. The spike

| step | question | success criterion | state |
|---|---|---|---|
| S1 | One traversal by a kit over a META-level binding signature (`Lib/Syn`'s shape: sorts, constructors, fields `rec s k` / `nat`, variables at one sort); one congruence; one fusion theorem; renaming and substitution as instances; the four fusion lemmas as corollaries | checks `--safe`, no sized types, no funext | ✅ `tmp/GenSyn.agda`, first try. Each fusion corollary proves only its one-binder case (vz, vs) |
| S2 | A kernel-shaped fragment (two sorts, binders of depth 1 and 2, a `nat` field for `ref`) with pattern synonyms; the definitional equalities the metatheory relies on | `Π-stable`, `lam-ren`, `natrec-sub` (double binder), `ref-sub`, `var-sub`, a concrete β-substitution, all by `refl`; a negative control fails ON CONVERSION | ✅ `tmp/GenSynFrag.agda`; control `tmp/GenSynNeg.agda` fails with `var vz != ref 1`, its positive twin passes |
| S3 | Typing over the generic syntax: (a) the fragment's typing rules by hand, its substitution-typing lemma using the generic fusion; (b) ONE typing-preservation lemma for every kit, given a typed kit | (a) shorter than the hand-written control, no slower; (b) states and proves for the fragment | ✅ (b), 2026-11-27: `tmp/GenSynKit.agda` (150 lines) proves once, for every SYNTACTIC kit (fresh variable `var vz`, weakening `ren vs`): fusion with renaming and substitution on both sides, simulation (the traversal IS a substitution), one commuting square, and weakening and single substitution through it. `tmp/GenSynTy.agda` (181 lines): the fragment's typing (`var`, `lam`, `app`, `nzero`, `nsuc`, `natrec` with its double binder, `conv`; `U`, `Nat`, `El`, `Π`) and ONE lemma `pres` for every typed kit; `⊢wk` and `Sub⊢` are its two instances (substitution built on weakening), and β's typed environment `single⊢` a corollary. Each rule's case is one to six lines and uses only the generic lemmas, no per-former equation. Conversion stability under any kit comes from simulation. Both check in about 3 s. (a)'s timing control is deferred to S4, where a hand-written twin is built anyway |
| S4 | A semantic proof over the encoded syntax: one lemma that cases on terms (β subject reduction, or a parallel-reduction substitution lemma) | reads like the hand-written one; Agda time within the ±12% noise floor of a hand-written control on the same fragment | ✅ correctness and readability, 2026-11-27; timing below resolution at this size. Lemma: parallel reduction's substitution lemma (Takahashi), with β and natrec's two ι rules (one substitutes under two binders). Generic `tmp/GenSynPar.agda`: ONE congruence rule `⇒con` for every former, the lemma once for every kit with a value relation, renaming and substitution as instances; its β/ι cases read exactly like the hand-written ones, and all 14 formers' congruence is one line. Control `tmp/HandFrag.agda` + `tmp/HandPar.agda`: per-former renaming, substitution, four fusion lemmas, identity, four commutation lemmas, and the lemma twice. Non-blank lines: generic, signature-specific 54 + 92 = 146 vs hand 212 + 78 = 290; the generic infrastructure (`GenSyn` + `GenSynKit`, 244) is paid once for every signature. Per former: about 2 lines generic, about 17 by hand, so the infrastructure pays for itself from about 20 formers (the kernel has about 60). All three modules check in about 3 s wall-clock including start-up: too small to separate, so timing waits for S6 |
| S5 | The Knot link: the Knot's object-level signature and the Spec's syntax as two interpretations of ONE signature; one generic decoder (object term → meta term) and one agreement theorem, for every signature | proved for the fragment, with no per-constructor clause | 🟡 part 1 ✅ 2026-11-27: the Knot's object level is ALREADY generic (`Lib/SynTravRed`, `Lib/SynUnq` over trees `STm`); what is per former is the BRIDGE from the Spec's hand-written `RTm`/`RTy` (generated `Terms`, `Unquote` 2445 lines, `RenAgree`, `SubAgree`, from rows parsed out of `Spec/Syntax`). `tmp/GenSynQuote.agda`: the quotation of the generic syntax into the kernel's own terms in `Lib/SynUnq`'s exact encoding, ONE definition for every signature, with closedness and injectivity proved once. A signature supplies only an `Enum` (tag, decoder, round trip: three lines per former, no case analysis on pairs). `tmp/GenSynQuoteFrag.agda`: the fragment's `Enum`, `lam`/`Π`+`El`/`ref` quotations by `refl`, injectivity as an instance; `tmp/GenSynQuoteNeg.agda` (swapped tags) fails on conversion. Design note: the Spec keeps O(1) named tags; `STm`'s positional `NthG`/`NthSh` proofs (unary, up to ~50 deep per node) stay object-side. Part 2 ✅ 2026-11-27: `tmp/GenSynAgree.agda`, RENAMING AGREES (the Knot's renaming traversal at `⌜ t ⌝` reduces to `⌜ ren ρ t ⌝`) as ONE induction over the generic arguments, for every signature, over `Lib/SynTravRed` (5.6 s). The generated `Knot/RenAgree` has one 2–7-line case per former; here the constructor case is one line (`trav-con` at the node, then a field-by-field induction) and the variable case is `RenAgree`'s, plus ONE cast: at an abstract variable tag the substitutions β leaves are closed only propositionally (`tag-sub`), where the generated version had the concrete tag `0`. `tmp/GenSynAgreeFrag.agda` (5.0 s): the fragment's object signature (each shape `toShape` of the constructor's own fields), a position table (`atᵍ`/`atʰ`, one per former), well-formedness from one generic function over fields, and the agreement as one application. Left for the switch: substitution agreement (`SubAgree`, the same pattern with the substitution kit), and deriving the object signature and position table from the `Enum` so that a signature writes only its constructors and fields. Finding: `tag`/`num`/`conₗ` are signature-free but live in parameterised Lib modules (instance copies); the generic quotation must use the same instance as `trav-con`, so the switch moves them to a non-parameterised module |
| S8 | (2026-11-27, after the switch stalled at `Fundamental/Syntactic`) Are the failures an ABSTRACTION gap? The anti-renaming proofs matched derivations at `renTm ρ t` and relied on Agda inverting the old constructor-headed `renTm` (a hidden invariant). Generic relations instead: (1) "renaming reflects formers" proved once; (2) reduction as ONE congruence rule plus a table of contractions; (3) preservation, reflection and SN anti-renaming, stated with EQUATIONS `v ≡ ren ρ t`, proved once | no per-former congruence clause; no reliance on Agda inverting a traversal; real kernel signature | ✅ `tmp/RedGen.agda` (generic, every signature) and `tmp/RedKern.agda` (the real KSig with β, natrec's zero rule, and a GUARDED transport rule `tr d (hrefl c t) e ▷ e` when `flat? c`, its side condition asking one question of the tag). Each rule supplies only its own preservation and reflection (explicit inversion via `ren-node`). Measured on `Spec/Reduction`: 150 constructors, 88 of them congruence, and the congruence is UNIFORM (every former, every subterm position: 68 for terms, 20 for types), so one generic rule replaces the 88 exactly and adds no reduction |
| S6 | Measure at scale, AT THE USE SITES: (a) a fresh cold-sweep baseline first (the last `sweep-cold.log` was in `/tmp` and did not survive the power cut); (b) the full kernel signature, `Spec/Syntax` switched on a scratch branch with pattern synonyms keeping its API; (c) cold times of the metatheory (`Confluence`, `SubjectReduction`, `TySub`) and of the Knot's heaviest modules (`RedCompDecode` 211 s, `RedDecodeXi` 177 s, `JudgeDecodeTm` 141 s, `RedXiConGen` 122 s, `JudgeConGen` 66 s) against (a); (d) where slower, `agda-profile.sh` on that module before any verdict | no module slower beyond the ±12% noise floor; or, where slower, a profiled cause with a fix | ✅ (a)–(d) done 2026-12-03, §5: **+19.9 %** over 169 modules, 31 flagged. (d): cause 1 fixed (`NoHead`, NormTy 169 → 41 s); cause 2 = the encoding at concrete formers, no cheap fix (unbundling `BSig` refuted). **Accepted (the user, 2026-12-03)**: ~+17 % for the uniform metatheory. Open: a concrete use-site layer over it (§2b), since use sites (gcd, Knot) pay the cost |
| S7 | Inventory of the libraries: for each of the 66 `Lib/` modules and the Knot's families, does it (i) disappear (a per-former fact the generic layer now proves), (ii) shrink, (iii) stay as is, or (iv) need rework; with line counts before and after for (i)–(ii) | a table; every (iv) with a reason | ✅ 2026-12-03, §4 |
| S9 | (2026-12-03, the user: "could it be made even more generic? usually that is where it paid off most") The typing rules as DATA: a first-order rule signature (the data the Knot quotes), ONE generic judgment over it; is a use-site derivation as cheap as with hand-written rules, and does the Knot's per-rule layer become one theorem? | §6: (a)–(d) on the `tmp/` fragment | S9a–c ✅ 2026-12-03 (§6.1): one-line smart constructors AND patterns, `pres` in 3 cases for every rule; construction +7 % (noise), inversion ~3.8× per function; S9d ⬜ |

## 2. Why the Knot would simplify (to be confirmed by S5)

The Knot is the kernel's own syntax and judgments, encoded in the kernel.
Today the two sides meet by hand and by generator:
- the Knot's kernel signature is read out of `Spec/Syntax` by
  `tools/gen-knot.py`;
- decoding a Knot term into a Spec term (F6, `Knot/Exact`, the
  `JudgeDecode*` modules: `JudgeDecodeTm` 141 s in the last cold sweep) and
  the traversal agreements (`NbETravAgree`, `Knot/RenAgree`) are written
  per constructor.

If the Spec's syntax is DEFINED as the meta-level interpretation of a
binding signature, and the Knot's as the object-level interpretation of the
SAME signature, then the signature is written once, the generator that
reads it back is gone (the user's criterion: "if we have to write code to
generate the Knot something is wrong"), and decoding and agreement are one
theorem each, about all signatures.

What does NOT become generic: the reduction and typing RULES are content,
one per former, and the semantic metatheory (confluence, the logical
relation, NbE soundness) cases on them. S4 measures whether that layer
stays as readable and as fast over the encoded syntax.

## 2a. The deciding question: the use sites (the user, 2026-11-27)

The Spec layer is not where the verdict is. What decides is how the change
lands in the Knot and the libraries that stay valid after it: is their code
cleaner, and is it faster or slower to check AT THE USE SITE? Inputs:

- **Everything uses the syntax.** All 66 `Lib/` modules import
  `Spec/Syntax`, as do the Knot (69 modules, 1488 s of the ~3400 s cold
  sweep) and the metatheory.
- **What should get cleaner.**
  - Knot: the generator that reads the kernel's signature out of the Spec,
    the per-constructor decoders (F6: `Knot/Exact`, `JudgeDecode*`,
    `RedCompDecode`, `RedDecodeXi`), the traversal agreements
    (`NbETravAgree`, `Knot/RenAgree`): one signature and one theorem each,
    if S5 holds.
  - Metatheory: the structural layer (`TySub`, `SubjectReductionBase`'s
    `wk-sub`, `ren-ty`/`Sub⊢`) becomes instances (S3); the congruence cases
    of the semantic proofs (`Confluence`, `RedCong`) collapse into one
    generic case (S4).
  - Lib: modules that restate per-former syntax facts at object level.
    Which of the 66 those are is S7's inventory.
- **What could get slower (the risk to measure, not to assume).**
  - TERM SIZE. A former becomes `con c (a ∷ʳ b ∷ʳ [])`: a tag plus one cell
    per field, about twice the nodes of the hand-written constructor. My
    notes record that Agda's cost is elaborated term size
    ("agda-cost-is-elaborated-term-size") and that the Knot's heaviest
    modules are dominated by it. Pattern synonyms hide the encoding from the
    reader, not from Agda.
  - NORMALISATION. Every `ren`/`sub` on a concrete term now unfolds through
    `trav`, `travA` and `extN`. The definitional equalities hold (S2), but
    their cost on the Knot's large concrete terms is unmeasured.
  - Instance copies: the kit is a record, and my notes record that instance
    copies defeat syntactic equality (PLAN-REF's 100 → 540 s).
  - IMPLICITS (the user, 2026-11-27: "implicit params usually hurt
    performance"). Benign: implicits fixed by an explicit argument's type
    (`Γ`/`Δ` from `ρ : Env K Γ Δ`, the sort from `Tm Σ s Γ`). Risky: ones
    solved against a COMPUTED index: (i) `Args Σ Γ (fields Σ c)`, where
    matching `t ∷ʳ as` unifies `rec s k ∷ fs` with the computed field list
    (the "computed-index cost is solve order" case, 267×); (ii) the
    quotation's target scope `{Θ}`, fixed only by the expected type (as in
    `Lib/SynUnq` today). Rule for the switch: the Spec's public syntax keeps
    an implicit only where an explicit argument's type fixes it; S6 profiles
    (i) and (ii) first.
- **How it is measured.** S6 (below, revised) and S7.

## 2b. If the encoding is slow: a Spec/implementation correspondence

The generic syntax `Tm K` and a hand-written datatype (today's `RTm`) are
both the initial algebra of the signature's functor, so they are related
by a unique isomorphism. That gives a fallback that keeps the generic layer
AND today's use-site performance:
- **Spec:** the generic syntax. Every structural theorem is proved there
  once (fusion, identity, congruence, typing preservation, the congruence
  cases of reduction).
- **Implementation:** the concrete datatype with hand-written `renTm`/`subTm`.
  The metatheory, the libraries and the Knot work on it, so the Knot's terms
  keep today's size.
- **Bridge, one module:** per former, the encode/decode clause (the
  isomorphism) and one `cong`-plus-IH clause per operation (hand-written
  `renTm`/`subTm` agree with the generic traversal). It is mechanical, about
  4 lines per former instead of about 17 lines of proof.
- **Transfer:** each generic theorem becomes a lemma stated on concrete
  terms. Its proof goes through the isomorphism once, in the bridge; use
  sites see only the concrete statement, with no casts. This transports
  propositions once, not data at every use site.

**Decided (the user, 2026-11-27): (2) only if S6 shows performance needs
it.** "A completely general abstraction is better most of the times ...
Full generalization beats partial" (the POC's measurements agree:
"half-generalization is the worst case", 147 s / 350 s-OOM / 5 s).

Options, best first: (1) the generic syntax is the only syntax, if S6 says
it is fast enough; (2) this split; (3) the concrete datatype and the bridge
generated from the signature by reflection (`unquoteDecl data`), checked,
so nothing is added to the trusted base. (2) is also the shape that fits
master's hand-written `Tm S m n`.

S6 runs on a separate branch (`spike-generic-syntax`) after a fresh cold
baseline on `dt-dhott-poc`. Its first measurement is the TRANSITIONAL state
(every module kept, on the new encoding), which measures the encoding's cost
honestly; modules S5 makes obsolete are measured again by their
replacements.

## 3. Consequences recorded elsewhere

- PLAN-GRADED D11: the spike runs before G1, because G1's usage fields
  would otherwise be added to every hand-written traversal and lemma first.
- PLAN-GRADED D12 (item 3, diamond imports): with a kit, link-time
  re-levelling of `ref` is one more instance (a ref map in the kit) and its
  commuting and typing lemmas come from the generic ones. That makes flat
  levels (no change to `ref`'s syntax, the NbE table, or the Knot) the
  recommended option, instead of segment-relative addresses.

## 4. S7: the library inventory (2026-12-03)

Line counts against `dt-dhott-poc` (`90fa6e904`), after the S6(b) sweep
(`7bb730cbb`, `3d98c1391`):

| area | base | spike | Δ |
|---|---|---|---|
| Spec | 5 342 | 5 279 | −63 (`Syntax` 1 284 → 607; new `Bind` 432, `BindRed` 171, `Scope` +25) |
| Metatheory | 26 436 | 23 191 | −3 245 (`LogicalRelation` 9 228 → 5 819; new `Stuck` 158) |
| Lib | 19 965 | 20 838 | +873 (of which PLAN-CASE's `Case`/`CaseRules`/`CaseInd` +842 and the `Max`/`Dvd` sealing +210, both NOT caused by the syntax: without them −179) |
| Knot (71 modules) | 42 155 | 42 239 | +84 |

Per module:

- **(i) disappear**: `Lib/CongMacro` (144 lines). It was a per-former
  congruence table (`quote app ↦ ⟶*-appˡ`); on the generic syntax a
  congruence is one rule at a field position, and the formers (pattern
  synonyms) cannot be quoted. It had no user.
- **(ii) shrink**: `Lib/DvdArith` (54 → 8 removed lines: duplicate
  congruences, now one law each in `Lib/Dvd`).
- **(iii) stay as is**: every other Lib module (~60). Each changed by 1–4
  lines: an explicit `Spec.Scope` import (`Spec/Syntax` no longer re-exports
  `Cx`/`∙`). The Knot's 71 modules also stay, apart from small edits: their
  per-former code (`Terms`, `Unquote`, `RenAgree`, `SubAgree`, the decoders)
  is GENERATED from the Spec's rows and unchanged in size. Its disappearance
  is S5's switch (§1, S5 "left for the switch"), not something S6 could show.
- **(iv) rework**, each for a reason the generic syntax forces:
  - `Lib/SynUnq`: normality of quotes now goes through the generic
    `RedK.node-normal (λ ())`, one line per form. A per-ξ enumeration would
    also owe the head and past-the-last-field cases of the generic `Step`.
  - `Lib/Decode`, `Lib/SynFib`, Knot `Sig`/`OpAgree`/`SubAgree`/`JudgeCase`,
    and Examples `Mutual`/`Vec`/`MuNest`/`KripkeIx`/`WkTm`: `num`/`tag`/`sel`
    are no longer constructor-headed (every former is `KS.node`), so an
    implicit read back off `num n`/`tag k` stays unsolved. The fixes, in
    order of preference: state the lemma over a head VARIABLE when the number
    is unused (`node-n`, `⟶*-arg₁`); give a family with one fixed index
    pinned typings once (`⊢KI`/`⊢kix`/`⊢ksort`/`⊢kdepth`, Mutual's
    `⊢I`/`⊢ixI`); else pin at the call.
  - `Metatheory/FormerCensus`: the formers are `KCon`'s constructors, and the
    classifiers are keyed (`Metatheory/Stuck`), so the catch-all gates count
    per key (`spineK` 17, unchanged; `stablecdK`→`introcd` 13).
  - `Examples/Signature`: the kernel syntax is imported qualified, because a
    pattern synonym cannot be disambiguated from `Spec/Annotated`'s
    constructors by type.
  - Two generators: `gen-knot.py` (the meta signature renamed `KBSig`; the
    Knot's index interface `⊢KI`…), `gen-judge.py` (its rule parser rebuilds
    the old typed texts from `_⊳_` and the ξ pattern synonyms; no `{_}` Γ-skip).

## 5. S6: measured at scale (2026-12-03)

(a) Baseline: `dt-dhott-poc` (`90fa6e904`) in a worktree, the Knot closure
(169 modules) cold, one module per process (`tools/check-seq.sh`): 3 928 s.
(b) Every module green on the generic syntax (`7bb730cbb`, `3d98c1391`),
except `Comparison/GcdRoute2Kernel` (OOM, old gcd step, user decision).
(c) The same closure cold on the spike, same harness: **4 709 s, +19.9 %**
(`tools/compare-sweeps.py`, flag = > 12 % AND > 5 s). 31 modules flagged; the
worst:

| module | base | spike |
|---|---|---|
| Metatheory/NormTy | 28 | 169 (+504 %) |
| Examples/Knot/Judge | 15 | 89 (+493 %) |
| Algorithm/Eval | 9 | 34 (+278 %) |
| Examples/Knot/Sub | 25 | 71 (+184 %) |
| Metatheory/Fundamental/Syntactic | 92 | 201 (+118 %) |
| Lib/SynDecode | 34 | 71 (+109 %) |
| Metatheory/Confluence | 21 | 43 (+105 %) |

and one large WIN: Metatheory/LogicalRelation 274 → 178 (−35 %, the keyed
`Stuck`). The Knot's heaviest decoders are +4…12 % (inside or at the noise
floor). Logs: `handoff-tools/{base,spike-cold}.log`, `s6c.txt`.

(d) In progress. A first suspect, before profiling: on the generic reduction
a reduction out of an introduction form is refuted by
`λ { (⟶head ()) ; (⟶cong ()) }` where it was `λ ()` — a pattern lambda that
unifies against every `_⊳_` contraction. NormTy has 14, SR/Red 17,
Canonicity 12. But Fundamental/Syntactic and Confluence have none and are
still +118 % / +105 %, so there is a second, general cost.

**Cause 1, the absurd head refutation: real in ONE module only.**
- NormTy, profiled (`7af79ed74`): elNF 68 s and homNF⁰/homNF 33 s each,
  ~490 k unfoldings of `Syn.Tm`/`⟦_⟧`/`kfields`. Each of 49 stuck clauses
  carried a pattern lambda that refutes every `_⊳_` contraction through the
  head's computed field types. Refuted once, against a Bool the concrete
  head computes (`El-normal`/`Hom-normal`): **169 → 41 s** (base 28 s).
- Generalised as `Metatheory/NoHead` (`nohead`/`noheadᴺ`, one clause per
  former) at the other 53 sites in 6 modules. Times with dependencies
  cached, against (c): RedCong 16 → 16, Injectivity 22 → 22, SR/Red 25 →
  24, Fundamental/Semantic 34 → 37, Canonicity 40 → 40, NormTy 41 → 34.
  LogicalRelation A/B, back to back: committed 199/198 s, NoHead 185 s
  (−7 %, noise). **Cost-neutral outside NormTy**; kept, as the one form
  for all 60 formers instead of a pattern lambda at each site.
- `nohead` cannot be used where the source is a `var` (not a `node`):
  SubjectReduction's two `tgU`/`hsʳ` sites keep `(⟶head ())`, which is
  cheap there.
- ⚠ Timing on this box: mem-guard waits behind other sessions' agda.
  Read times from its `start`/`done` lines, not from check-seq's `wall=`
  (which showed Canonicity at 2269 s).

So NormTy's +504 % is mostly explained (41 s vs 28 s is still +46 %). The
other 30 flagged modules share a different cause.

**Cause 2, general: the signature indirection at concrete formers.**
Confluence profiled on both branches (`agda-profile.sh`, base from the
`.s6base` worktree with its own STAGE; light contention on both):

| | base | spike |
|---|---|---|
| CPU | 20.8 s | 50.7 s |
| unfoldings | 234 k | 767 k |
| conversion checks | 38 k | 102 k |

Per site, the growth is ~3× wherever concrete NESTED formers are matched or
built: `tri-tr` 3.5 → 11.8 s, `tri-ord` 2.2 → 7.2, `stkA?-⟹` 0.7 → 2.1,
`tri-dih`/`tri-dp`/`tri-hr` ~0.6 → ~1.9. The traversals over an abstract
`c` are FLAT: `⟹-sub` 1.8 → 1.4, `⟹-ren` 1.2 → 1.4, `⟹→⟶*` 1.4 → 1.1.
The new unfoldings are the encoding: `RTm` is now a function alias (108 k),
`⟦_⟧` 65 k, `kfields` 55 k, `KBSig` 45 k (each `fields KBSig c` /
`Con KBSig s` unfolds the record), `_⊗_` 19 k. New conversion checks:
`KBSig` 26 k, `Srt.tm` 7.5 k, `_,ᶠ_` 5.4 k, `⟨⟩` 2.2 k, `KS.node` 1.9 k.
That is, every concrete `node` pays `RTm` → `Syn.Tm KBSig` → `fields
KBSig c` → `kfields c` → `⟦_⟧` field by field to η-records, at each nesting
level, in each elaboration and comparison. There is no single hot site to
refute once, as there was in NormTy.

Fundamental/Syntactic, profiled the same way: CPU 106 → 237 s, of which
ONE function, `snr-anti` (anti-renaming of a head reduction, inverts
`SNRed (renTm ρ t) v` at each concrete `t`), 97 → 220 s. Unfoldings 0.86 M →
4.07 M: `kfields` 631 k, `KBSig` 522 k, `Syn.Tm` 492 k, `Trav.renF` 365 k,
`⟦_⟧` 359 k, `Trav.ren` 271 k (base: `RTm` 409 k, `renTm` 206 k). Conversion
checks 228 k → 412 k, of which `KBSig` 133 k (32 %). Same mechanism, plus
the generic renaming `renTm` → `Trav.ren` → `renF (fields KBSig c)` evaluated
under every inversion.

Levers:
- ❌ unbundle `BSig` (Syn/Trav/BindRed over `Σv`/`Σc`/`Σf` directly, so
  `fields KBSig c` is literally `kfields c`). Tried 2026-12-03, branch
  `exp-unbundle-bsig` (4 Spec files, 61 lines; green through
  Fundamental/Syntactic). `KBSig` left the profile (45 k unfoldings, 26 k
  conversions), but conversion checks ROSE 102 k → 128 k (the four
  components are compared one by one: `Srt` 26 k, `Srt.tm` 16 k, `KCon`
  9.8 k, `kfields` 8.9 k), and allocation did not move: Confluence 80.9 G →
  82.4 G. Check times (dependencies cached) Confluence 43 → 49 s,
  Fundamental/Syntactic 201 → 229 s, against a box ~12 % slower today
  (LogicalRelation 178 → 198 s with no change). REFUTED: the projection
  was cheap; its unfold COUNT overstated its cost. The cost is the field
  types themselves (`RTm` → `Syn.Tm`, `⟦_⟧`, `kfields`, `_⊗_`).
- per-former field types computed in one step (not `kfields` then `⟦_⟧`):
  breaks the generic traversals' definitional link to `kfields`.
- data products (no η): refuted in `6a4fcce29` (coverage by computation lost;
  Injectivity 265 → 25 s WITH η).
- §2b's split (concrete datatype at the use sites, generic Spec, one
  bridge): restores the use-site encoding by construction; the only lever
  that addresses cause 2 at its root.

The Knot's flagged modules (Judge 15 → 89 s, Sub 25 → 71, Algorithm/Eval
9 → 34) have the SAME source as on base apart from one import (Judge also
`⊢SI` → its pinned alias `⊢KI`), so their slowdown is what they elaborate:
the Knot's large concrete codes (KD's 51 constructors), i.e. cause 2. They
could not be profiled here: under the profiler's flags their dependency
`Knot/JudgeRowsGen` exhausts a 5 GB heap, and the 7.5 GB box is shared.

**S6(d) verdict (2026-12-03).** Cause 1 (an absurd pattern lambda per site
against every contraction) had a fix: NormTy 169 → 41 s, `Metatheory/NoHead`
for every former. Cause 2 does not have a cheap fix: it is the encoding at
CONCRETE formers, ~3× at the sites that match or build nested concrete
terms, ~1× at abstract traversals. Unbundling `BSig` was the cheap
candidate and is refuted; data products were refuted earlier. What remains
is the +20 % (less NormTy's recovered ~2 %), set against S7's −3 245 lines
and LogicalRelation's −35 %. Whether that counts as "performance needs it"
(§3: then §2b's split) is the user's call.

**Decided (the user, 2026-12-03): accept.** "For an increase of 17% I can
buy the more uniform metatheory." That accepts the cost for the METATHEORY; it does not rule
out §2b's concrete layer for the use sites, which is the next question
(gcd needed pins and >5.5 GB through the lost constructor-headed
inversion; Knot/Judge 15 → 89 s). By area, from (c): Knot (71
modules) 2 401 → 2 695 s (+12.2 %; without Judge and Sub +7.4 %),
Metatheory 686 → 979 s (+42.7 %, before NormTy's fix), Lib 248 → 314 s,
Algorithm 109 → 142 s, Spec 47 → 40 s. The Knot's use-site SIMPLIFICATION
is still untested: its per-former code is generated and unchanged (+84
lines); that is S5's switch.


## 6. S9: the judgment as data (planned 2026-12-03)

**Decided (the user, 2026-12-03):** take this path; §2b's concrete
use-site layer is set aside ("put that aside for now and lets take the 2
path instead").

**Why.** Only the SYNTAX is generic. Reduction is half way (one
congruence rule plus a table of 52 contractions, S8); typing is one
hand-written constructor per rule. The Knot's bulk is PER RULE (my notes:
13× the kernel, ~29 definitions per rule): `JudgeRowsGen` (3 951 lines),
`JudgeConGen` (1 848), `JudgeDecodeTm` (1 788), `RedXiConGen`,
`RedCompConGen`, the `*Decode` modules, about half of the Knot's 2 401 s.
Their rules come from `tools/gen-judge.py` PARSING the Spec's Agda text:
the rule signature exists, but in Python. Made an Agda datum, the kernel's
judgment and the Knot's object judgment are two readings of ONE signature
(S5, extended from syntax to judgments).

**The second use-site lever** (S6's profile): the encoding costs ~3× only
where nested CONCRETE terms are matched or built; over an abstract former
or a variable it is flat. Use-site libraries state their laws at
variables / abstract formers (PLAN-CASE did this for gcd: `IndG` 91 →
8.7 s, `le` 85 + 13 → 8.8 s). S9 keeps that rule for its own API.

**Steps, on a fragment (U, Nat, El, Π, lam, app, nzero, nsuc, natrec,
var, conv: `tmp/GenSynTy`'s rules), over the REAL `Spec/Bind`:**

| step | question | success criterion |
|---|---|---|
| S9a | A first-order rule language: per former, schematic metavariables (with binder arity), premises (a context extension, a subject, a type: meta-expressions with substitution), a conclusion type. ONE judgment `⊢var`/`⊢conv`/`⊢rule` interpreting it | strictly positive, `--safe`; per-rule smart constructors `⊢lam`, `⊢app`, `⊢natrec` with the hand-written types, and inversion, both by one-liners |
| S9b | Typing preservation under every typed kit, proved ONCE for every rule (`tmp/GenSynTy.pres` has one case per rule) | one generic case: meta-expression interpretation commutes with the traversal (one lemma) |
| S9c | Use-site cost: a gcd-shaped concrete derivation (a natrec program and its typing) through the smart constructors | within the ±12 % noise floor of the same derivation over `tmp/GenSynTy`'s hand-written judgment; no extra pins |
| S9d | The Knot side: the rule signature quoted once into `Lib/Syn`'s object encoding; an object derivation decoded to a meta one by ONE function | proved for the fragment, no per-rule clause |

Risks, from the record: computed indices are a SOLVE-ORDER cost
(`computed-index-cost-is-solve-order`, 267×); the rule interpretation must
not normalise at every concrete use (the Knot's description-normalisation
trap; S6's cause 2). S9c measures exactly that before anything is switched.

### 6.1 S9a–c results (2026-12-03)

Files: `tmp/GenRule` (the rule language and the ONE judgment, 257 lines),
`tmp/GenRuleFrag` (the fragment's signature, its rules as data, the smart
constructors and patterns), `tmp/GenRulePres` (S9b), `tmp/GenRuleHand`
(the hand-written control), `tmp/GenRuleUseG` / `tmp/GenRuleUseH` (the
same use site against each; they differ in the import and the module name
only). All `--safe`, no postulates.

**S9a ✅.** A rule is `rule metas prems concl`. The metavariables are the
node's own fields (`asgF`) followed by the rule's extra schematic ones (Π's
`A B` for `lam`/`app`, the motive `M` for `natrec`). Expressions `Ex Ψ s k`
have local variables, metavariables, metavariables under a substitution
(`mv m args`, which gives `B[u]` and `M[suc n]`) and formers. A field binds
at most 2 variables, enforced by `Small b`, a computed ⊤/⊥, so no transport
is needed. The judgment has three constructors (`⊢var`, `⊢conv`,
`⊢node`). Each smart constructor is ONE line with the hand-written type,
e.g. `⊢natrec m z s n = ⊢node (M ∷ᵃ []) (m ∷ᵖ z ∷ᵖ s ∷ᵖ n ∷ᵖ []ᵖ) refl`,
and so is each pattern (`pattern ⊢lamᵖ a d = ⊢node (_ ∷ᵃ _ ∷ᵃ []) (a ∷ᵖ d ∷ᵖ []ᵖ) refl`).

*Found by S9c:* with COMPUTED indices (the conclusion `⟪ concl ⟫ θ`, a
conversion at `clOf e B`), inversion at the use site fails with
`UnificationStuck` (`clOf e B ≟ Nat`). Building derivations was fine;
matching on them was not. The fix is that every index is a VARIABLE:
`⊢conv` converts at the classifier (`Conv (cls s) A B`, ⊥ at an
unclassified sort), and `⊢node` carries `C ≡ ⟪ concl ⟫ θ` (the "Henry
Ford" form). The smart constructors pass `refl`, the patterns match
`refl`, and the use-site code is unchanged.

**S9b ✅.** `pres` has THREE cases for every rule signature (against one
case per rule in `tmp/GenSynTy`). It is generic over a typed kit
(`TKit`), and instantiated for weakening (`⊢wk`) and for substitution
built on it (`⊢sub`). The one real lemma is `⟪⟫-trav` (interpreting an
expression commutes with a traversal), by induction on expressions; its
`mv` case is `square`.

**S9c: construction ✅, inversion costs.** The use site is `add`/`mul`/`exp`
as natrec programs with their typings, a nested tower, one program under a
binder, one with a non-Nat motive (natrec into `Π Nat (Π Nat Nat)`),
plus 80 generated derivations (towers of apps over numerals, half under a
binder), and two inversion functions (`inv-suc`, `inv-lam`, through
`⊢conv` with `_≅_ = _≡_`). Every implicit is left to Agda, with **no pins**
on either side. Each module was timed alone with its `.agdai` deleted
(`--profile=modules`, `+RTS -s`), alternating H/G:

| | H (hand-written) | G (rules as data) | G/H |
|---|---|---|---|
| construction only, 2 runs each | 3 235, 3 230 ms; 4.92 GB alloc | 3 457, 3 444 ms; 5.57 GB | +7 % time (noise floor ±12 %), +13 % alloc |
| with the 2 inversions, 3 runs each | 3 272–3 342 ms; 5.1–5.3 GB; 77–89 MB res. | 4 150–4 157 ms; 6.40 GB; 132 MB res. | +25 % |
| `inv-lam` + `inv-suc` (`--profile=definitions`) | 44 + 28 = 72 ms | 182 + 91 = 273 ms | 3.8× |
| `Typing.TypeSig` (`--profile=internal`), with/without the inversions | 664 / 643 ms | 971 / 691 ms | +280 ms, not yet attributed |

So *building* a derivation through the rule data costs nothing measurable.
*Inverting* one costs ~4× per inversion function at this size: the
unifier must compute `⟪ concl ⟫ θ` once `θ` is split, to match the
`refl`. A use site that inverts often (the Knot's decoders do) pays that
per clause. What remains open is whether the cost grows with the rule's
size or stays a constant per match; gcd-style use sites mostly build.

**S9d ⬜** (next): quote `rules` into `Lib/Syn`'s object encoding and
decode an object derivation with ONE function. That replaces the
per-rule `JudgeRowsGen`/`JudgeConGen`/`JudgeDecodeTm` layer. Since S9c
shows inversion is the costly direction, S9d should measure its decoder
per clause from the start.

### 6.2 gcd on the base syntax vs the spike (2026-12-03)

The 25 gcd modules (Lib/Natrec, Case*, Mul, Dvd*, Max, NatMax; Examples/Lib0,
Gcd/*, GcdCase/*, AbsProbe, OneApp) were copied onto base `90fa6e904`
(worktree `.s6base`, branch `exp-gcd-on-base`, uncommitted; the only edit
is `Spec.Scope` → `Spec.Syntax` in the imports). They were checked one per
process, interfaces deleted, and timed from mem-guard's start→done (the
base run's wall times include mem-guard waiting while another agda was
running: `Lib/Case` was 64 s of wall for 3 s of agda).

- **All 25 check green on base, with the spike's source, pins included.**
- The 23 modules other than the two below: base 195 s, spike 203 s (+4 %, noise).
- `GcdCase/Step`: base 59, 56 s; spike 28, 30 s. `GcdCase/Ext`: base 77, 71 s; spike 19, 19 s. Two samples each, so the spike is 2–4× FASTER there. The cause has not been looked into.

So on gcd the generic syntax costs nothing overall, and the GcdCase use site
gets faster. Whether its pins are now removable on base was not tried.

### 6.3 The criterion: how the proofs read (the user, 2026-12-03)

"time is not the most important thing in regards to abstractions, what is
important is how the proofs read to a proof engineer/mathmatician. If we
can express these invariants very efficiently then we're onto something."

Read that way, S9 has three layers:

- **Use sites**: read exactly as with hand-written rules (`⊢natrec ty-Nat ⊢nzero (⊢app …) (⊢var here)`; inversion by `⊢lamᵖ a d`).
- **Metatheory**: an invariant is stated ONCE, as its mathematical content. `pres` has 3 cases, and its one lemma `⟪⟫-trav` says "interpreting a rule commutes with substitution".
- **The rules themselves**: these were the weak layer (`prem 2 ([]ᵗ ▸ nd `Nat []ᶠ ▸ mvi #3) tm (mvi #1) (mv #3 ([]ᵐ ,ᵐ nd `nsuc (lv (vs vz) ∷ᶠ []ᶠ)))`). They now read as inference rules (`tmp/GenRuleFrag.RuleDefs`, no change to the judgment), for example:

```agda
rules `lam    = ruleΛ (ty⁰ ∷ ty¹ ∷ []) λ t A B →
                  ◇ ⊢ty A
                ∷ ◇ ▸ A ⊢ t 𝑣₀ ∶ B 𝑣₀
                ∷ [] ⟹ Π A (B 𝑣₀)
rules `app    = ruleΛ (ty⁰ ∷ ty¹ ∷ []) λ t u A B →
                  ◇ ⊢ t ∶ Π A (B 𝑣₀)
                ∷ ◇ ⊢ u ∶ A
                ∷ [] ⟹ B u
rules `natrec = ruleΛ (ty¹ ∷ []) λ z s n M →
                  ◇ ▸ Nat ⊢ty M 𝑣₀
                ∷ ◇ ⊢ z ∶ M nzero
                ∷ ◇ ▸ Nat ▸ M 𝑣₀ ⊢ s 𝑣₁ 𝑣₀ ∶ M (nsuc 𝑣₁)
                ∷ ◇ ⊢ n ∶ Nat
                ∷ [] ⟹ M n
```

Two devices remove the earlier blemishes (positional metavariables
`mvi #1`, and `ᵉ`-marked formers):

- **Metavariables are λ-bound, and a metavariable with `j` binders is a
  FUNCTION of `j` arguments** (`M n`, `t 𝑣₀`), as in the inference rule.
  `ruleΛ` (in `tmp/GenRule`) instantiates them. Applied to exactly its own
  binders, a metavariable IS the plain metavariable (`apM` checks this on
  the closed rule data), so the rules interpret to the same terms
  definitionally. The smart constructors are still `⊢node … refl`.
- **One set of former names.** Ex's constructors are named like the term
  syntax's (`node`, `_,ᶠ_`, `⟨⟩`), so the term pattern synonyms
  (`Π`, `Nat`, `nsuc`, …) are overloaded and serve in the rules as well.

What remains: binders inside a premise are de Bruijn (`𝑣₀`, `𝑣₁`). The
λ-binder device could name those too (`◇ ▸ Nat ⊩ λ n → M n`).

### 6.4 S9d, planned against the REAL Knot (2026-12-03)

A fragment-level S9d (an object judgment as an Agda description, decoded
to `J`) would be a tautology: `J` already IS the judgment its rules
generate. The test that matters is the Knot's own description language.

**Reading of `JudgeRowsGen`.** Each row is a rule-as-data, unrolled by the
generator. `⊢app`'s row is

    σ E0 : Ty J,  σ E1 : Ty (J+1),  ρ (G ⊢ F0 ∷ kPi E0 E1),  ρ (G ⊢ F1 ∷ E0),  Ford  X ≡ sub0 E1 F1

which is `◇ ⊢ t ∶ Π A (B 𝑣₀) ∷ ◇ ⊢ u ∶ A ∷ [] ⟹ B u`. The metavariables
are the σ's, the premises the ρ's at computed indices, and the conclusion
the Ford. Around each row the generator emits, per telescope tail
(`⁽0⁾ ⁽1⁾ ⁽2⁾`), `-cong`, `-sub`, `-β` and `ok` lemmas: about 30
definitions per rule. Lib/Syn already does the same for SYNTAX: one
signature as data, with `tel`, `sub-tel`, `telOK` and `⊢conSyn` proved
once by recursion on shapes. S9d is that construction for JUDGMENTS.

| step | what | criterion |
|---|---|---|
| d1 | the rule language over Lib/Syn's `Sig`, and its OBJECT interpretation `⟪_⟫ᴷ` (an `Ex` to a Knot term: `node` ↦ the Knot constructor, `mv` ↦ `sub0`), with `⟪⟫ᴷ-sub` and `⊢⟪⟫ᴷ` | each proved once, by recursion on `Ex` |
| d2 | `rowOf : Rule → Tel`, with its `TelLaw` and `TelOK` proved once | `rowOf rule⊢app` IS `T⊢app` (refl, or one proof), so the swap needs no downstream change |
| d3 | the row's constructor (`JudgeConGen`, per rule) and decoder (`JudgeDecodeTm`, per rule), each written once | the fragment's rules go through with no per-rule clause |
| d4 | swap the Knot's rows for `rowOf` over the whole rule table; delete the generator's row/con/decode output | green; per-rule definitions → 0; then time it |

**The fork d3 exposes.** The decoder's target is the Spec's typing
judgment. While that judgment stays hand-written, decoding a row into it is
a per-rule step again (smart-constructor-like, one line per rule, but still
one per rule). If the Spec's typing is ITSELF the generic `J` over the
same rule data, the decoder is one function between two readings of one
signature, and the Knot's exactness (F5/F6) becomes a theorem about all
rule signatures. That is the principled end state. d1–d3 do not depend on
it, so it is decided once d3 shows the cost.

**Decided (the user, 2026-12-03):** "Well, cost in edits are really not a
thing if its clearly principled end state. Lets attempt that!" So the
Spec's typing becomes the generic judgment over the rule data, and the
Knot's rows and decoder come from the same data.

## 7. S10: the Spec's typing AS the generic judgment (planned 2026-12-03)

The decision is quoted at the end of §6.4. The kernel's `_⊢_∷_` / `_⊢ty_`
(`Spec/Typing`, 50 rules) becomes `J` over a rule signature, which is the
same data the Knot's rows (§6.4 d1–d4) are generated from.

**What the real rules need beyond the fragment** (`Spec/Typing`, read
2026-12-03):

| need | rules | extension |
|---|---|---|
| two rules for one former, by a field's shape | `⊢trU` (motive `var vz`), `⊢tr` (motive `⌜Hom⌝ c a (var vz)`) | a former has a CHOICE of rules; an EQUATION premise pins a field (`d ≐ ⌜Hom⌝ c a 𝑣₀`) |
| side conditions | `⊢tr` (`NoNatC c`, `occTm vz c ≡ false`, `… a ≡ false`), `⊢ap` (`flat? cA ≡ true`), `⊢ref` (`d <ˢ n`) | a SIDE premise: a predicate name, interpreted by the signature |
| derived classifiers | `iinst`, `MethTy`, `DescF`, `motCtx`, `nrs`, `pairS`, `fsucS`, `methS` | all are macros over formers and substitution, so they become Ex-level macros (`iinst j t M` = `M j t`). Where the Spec's definition differs from the interpretation only propositionally (`iinst` substitutes twice), the Spec's definition is CHANGED to the interpretation's form |
| a classifier from the definition signature | `⊢ref` (`εwkTy (type d)`) | a built-in rule, like `⊢var`/`⊢conv` |

**Stages**, each ending green:

- **A. The rule signature, beside the old typing.**
  - A1: extend `tmp/GenRule` with rule choice, equation and side premises.
  - A2: write the 50 rules as data (`Spec/Rules`).
  - A3, **the gate**: one-line smart constructors with EXACTLY the current constructor types, by `refl`, and the same for patterns. Where `refl` fails, the Spec's derived operation is redefined so that it holds.
- **B. The swap.** `Spec/Typing`'s `_⊢_∷_`/`_⊢ty_` become `J`; the old constructor names become pattern synonyms (expression and pattern). Rebuild everything and fix the fallout. `TypingA` (the annotated judgment, "rule for rule the kernel's `⊢`") is judged at this point: either it is generated from the same rules, or it stays.
- **C. Collapse the syntactic metatheory.** Weakening and substitution typing become S9b's `pres` (3 cases). The SEMANTIC metatheory (the fundamental lemma, canonicity) stays per rule, because that is real per-rule mathematics. It becomes a case on the rule, not on 50 constructors.
- **D. The Knot** (§6.4 d1–d4): rows, constructors and decoder come from the same rule data, and the decoder is one function between two readings of one signature.

Judged first by how the rules, the use sites and the theorems read (§6.3),
then by time.

### 7.1 Stage A results (2026-12-03)

- **Contexts are shared.** `Spec/BindCtx` defines the induction-recursive
  `Ctx`, `⌊_⌋` and `_∋_∷_` over ANY signature, and `Spec/Base`
  instantiates it at `KBSig` under the same names. A premise sits under 0,
  1 or 2 context entries, each its own `Prems` constructor (`∷ᵖ⁰` `∷ᵖ¹`
  `∷ᵖ²`), so every premise context is written out and erases
  definitionally: there is no transport.
- **A2: `Spec/Rules`.** All 50 rules are data and read as inference rules.
  For example:

      rules `natrec _ = ruleΛ (ty¹ ∷ []) λ z s n M →
                          ◇ ▸ Nat ⊢ty M 𝑣₀
                        ∷ ◇ ⊢ z ∶ M nzero
                        ∷ ◇ ▸ Nat ▸ M 𝑣₀ ⊢ s 𝑣₁ 𝑣₀ ∶ M (nsuc 𝑣₁)
                        ∷ ◇ ⊢ n ∶ Nat
                        ∷ [] ⟹ M n

  - `tr` has two rules, `tr-U` and `tr-Hom`. Each pins the motive by an
    equation, `d 𝑣₀ ≐¹ ⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) 𝑣₀`.
  - Side conditions are named: `no-Nat`, `vz-free` and `flat`.
  - `ref` has no rule (`RIx `ref` is empty). It is `Prim`, a primitive
    rule parameter of the judgment, because its classifier comes from the
    definition signature.
  - The former names are generated from `Spec/Syntax`'s synonyms.
  - The file checks in 1 s of CPU.
- **A3, THE GATE PASSES: `Spec/TypingR`.** Every `Spec/Typing`
  constructor, at its exact type (copied), is `⊢node θ premises refl`. The
  module checks in 6 s.
- **Two reading choices made it hold.** Both are principled; neither is a
  workaround. Each was settled by what the existing proofs needed.
  1. **Weakening is read as RENAMING, in the kernel's two forms.**
     - A metavariable with no binders of its own, used under `k` more
       binders, is weakened ONE BINDER AT A TIME (`wkⁿ k`: `renTm vs
       (renTm vs D)`). That is exactly what context extension, `⊢wk` and
       `there` build.
     - Under its own binders it reads as `ren (extRʲ (wkN k))`
       (`mvw¹`/`mvw²`, `wk2M`'s form).
     - Other variable-argument shapes are substitutions.
     - The constructors are separate (`mvw⁰` `mvw¹` `mvw²`). A computed
       index `k ⊕ j` made matching on `Ex` stuck (S9c's lesson again).
     - ★ **Measured, and rejected:** reading every weakening as ONE renaming
       (`wk²` in `MethTy`). It is uniform, but every derivation of the
       weakened `D` is built by two `⊢wk`s, so `Metatheory/Premises` alone
       needed three new transports for one changed position. ("Build,
       don't transport.")
     - ★ **Also rejected:** a `consR` reading of variable arguments. It is
       pointwise equal to `extR (extR …)` but not definitionally, so every
       naturality proof about `wk2M` broke.
  2. **The Spec states its substitutions as the rules read them.**
     - `single`, `single2`, `nrs`, `pairS`, `fsucS` and `methS` are
       `consS …` forms; on every variable they compute what their old
       clauses did.
     - `iinst j t M` is ONE substitution, `subTy (single2 j t) M`. It was
       `single t` after `extS (single j)`. `Spec/Base.iinst-two` relates
       the two forms.
     - Several proofs got SHORTER: `iinst-mono`/`-monoˢ` are now one
       pointwise reduction each; `meth-inst`, NbE's `renᵀ`/`agreeᵀ` cases
       for `tinst₂`, and `Injectivity`'s `DIh-ρ` cases lose a step. Only
       `iinst-wf` (TySub), which builds the two substitutions one at a
       time, takes a cast.
     - The NbE readback of a stuck two-slot instantiation is `iinst` too
       (the core mirrors the Spec's normal form).

### 7.2 Stage B: the swap, and INTRO FORMS vs VIEWS (2026-12-04)

- **The swap.** `Spec/Typing`'s `_⊢_∷_` is `J Γ tm t A` and `_⊢ty_` is
  `J Γ ty A tt`, over `Spec/Rules`. `TypingR` is merged into it and deleted.
  Agda discards the type sort's `⊢conv`/`⊢prim` cases by itself
  (`Conv nothing = ⊥`; `Prim` at `ty` is empty), so functions over `⊢ty`
  need no extra clauses.
- **First attempt, as planned: the old names as pattern synonyms for
  construction AND matching.** Agda 2.8 accepts hidden arguments in pattern
  synonyms, so all implicit-argument call sites type-checked unchanged and
  `Spec/Typing` and `TySub` were green. **But construction through a
  synonym blows up:** `Lib/MonusLe`'s `⊢mlS` exhausted 3–4 GB (37 GB
  allocated in one `where` binding; the patched profiler shows only a few
  thousand unfoldings and conversion checks, so it is term building, not
  reduction).
- **Cause (measured by elimination).** A premise is checked in the context
  `G ▹ ⟪ A ⟫ (asgF xs ++ᵃ θ)`, a rule READING, which Agda never reduces in
  an index; `xs` holds the node's own fields, so a body elaborated inline
  sits in a context that syntactically contains its own term meta. Ruled
  out: duplicate module-instance copies of `ren` (6 s, 142 MB); `⊢node`'s
  argument order (conclusion before premises: still OOM, reverted); a
  reading in the context as such (generic last entry: green). The control:
  the same `⊢lam` through a FUNCTION with the old type (literal premise
  context) is green.
- **No single synonym can serve both directions.** A cheap expression form
  needs the literal context entry; a pattern must bind each variable once
  (Agda: `RepeatedVariablesInPattern`).
- **Decision (option 1, revised).** The user: "if we go that path I think the
  marked views make sense, so we don't call different things the same", and
  on generating the typed forms from the rule data: "Generating the spec,
  that does not really matter, right? These have to stay in sync anyways and
  the spec is the spec." Then: "yes, run it and continue on this option 1
  revised path."
  - **The Spec** is `Spec/Rules` (the rules as data) and `J`.
  - **Intro forms** keep the old names. Each is written out at the type the
    kernel states it at, and DEFINED as its rule (`⊢lam 𝒹0 𝒹1 = ⊢lamᵛ 𝒹0
    𝒹1`), so `refl` (the gate) keeps the conventional statement and the data
    in step. That text is Spec, maintained by hand.
  - **Views**, marked `ᵛ` (`⊢lamᵛ`, `ty-Πᵛ`, `⊢varᵛ`, …), are pattern
    synonyms over `⊢node`, for inversion only.
  - **Invariant: no derivation is constructed through a reading.** It holds
    by construction (intro forms have literal premise types); `Lib/MonusLe`
    in the sweep is its measured guard.
- **Once in Once.** The blow-up itself is Agda's (unreduced indices, closures
  in meta contexts). A checker by evaluation (S7) evaluates a rule's
  instantiation once into values. But the Knot is built in Agda, so stage D's
  generated rows need intro forms with literal types too.

#### 7.2.1 The swap's fallout, by the known patterns (2026-12-04)

The user: "we should really look for these bad patterns before profiling."
Every module that ran out of memory after the swap had an unchanged or
nearly unchanged text. The causes were **latent hot spots the swap pushed
over the edge**. None was a defect of the swap itself.

| module | pattern (checklist) | fix | before → after |
|---|---|---|---|
| `Lib/MonusLe` | untyped `where` derivations; deep `⊢var` cast inline | type `zA`/`sA`/`inner`; name the IH (`ihS : ∀ {X} → …`) | OOM → 48 s / 410 MB (stage A: 125 s) |
| `Lib/MonusPlus` | the same | the same | OOM → 71 s / 710 MB |
| `Lib/Amrec` | a deep `⊢var (there³ here)` at a CONCRETE big entry (`irrB`) | `⊢var³ (T : RTy) …` over an abstract entry, instantiated, plus `irrB-at` (refl) | OOM > 5 GB → 64 s / 1.58 GB (stage A: 65 s / 1.5 GB) |

- **Method for `Amrec`.** Stage A was profiled in a worktree. Its `dIH` was
  already the top site there (8 s, 14 GB allocated).
- **Measured and reverted**, none of which moved `Amrec`:
  - one `BindCtx` instance;
  - opaque intro forms (green across 89 modules, but no measured benefit);
  - one cast per step;
  - abstracting only the top entry;
  - lifting the typed `where` to a private module (identical numbers).
- **Spec-side fixes.**
  - `pref` is indexed by `ref d`, so the inversion lemmas refute it by
    unification.
  - `J` stays internal to `Spec/Typing`. It is applied once (`module Jdg`);
    the interface is `_⊢_∷_`, `_⊢ty_`, the intro forms and the views.

**Open at this commit (sweep stopped at 203/305, 2026-12-04).** The modules up
to 158 are green. Three Examples were killed for MEMORY, with no error
message: `Examples.AmrecC`, `Examples.Dogfood` and `Examples.Gcd.StepExt`.
They block `DivC`, `AmrecInst` and the Gcd chain. Modules from 203 on were
not reached. Next: scan the three for the patterns above first; for any whose
text is unchanged, profile the last green tree too.

#### 7.2.2 The real causes, and the workarounds reverted (2026-12-05)

⚠ **The table in §7.2.1 diagnosed the wrong causes.** Its per-module fixes
(typed `where`s, `⊢var³`, `irrB-at`) are reverted in `8aece6f48`; the
modules are green without them. Two Spec-side causes and one context cause:

1. **A judgment alias is not rigid.** Agda checks an application's target
   against the expected type before its arguments only when the target is
   rigid — a datatype, not a defined function (`isRigid`,
   `Rules/Application.hs`). With `Γ ⊢ t ∷ A = J …` a function, every
   lemma's arguments were elaborated blind. Fix: `J` is NAMED by renaming
   (`open Jdg renaming (J to _⊢_∷_)`), the sort implicit. The same holds
   for `_⊢ty_`: the type rules' intro forms state their targets as
   `Γ ⊢ T ∷ tt` (Dogfood's `⊢aAuxMot`: 24.3 GB through the alias, 8.0 GB
   rigid, against a 7.0 GB baseline). `_⊢ty_` stays as notation for
   lemma types.
2. **A concrete core in a context type.** A module parameter
   `core : Core₀.Kc ⊑ᴰ 𝒮` was unfolded by some index unifications of the
   generic judgment (θ split + premise-list split, e.g. TypingAgree's
   `tr-Hom` clause, body a hole): 128 GB / 155 s; 12 s over an abstract `K`
   or an opaque one. Neither a record wrapper (with or without η) helped.
   Fix: `Knot/CoreO` — `KcO` opaque, `toKc` the identity. Modules that only
   carry the core take `core : KcO ⊑ᴰ 𝒮` and apply the Knot at `toKc core`
   (TypingAgree 80 s / 1.5 GB, SigWfAgree 25 s).
3. **Misdiagnoses on the way**, each measured and dropped: the equation
   premise's shape in the views (a constructor pattern on a forced index
   breaks coverage in every consumer; pattern synonyms cannot hold dot
   patterns); header bisection's "first bad import" (a memory ceiling, not
   a cause — the residency climbed steadily).

**Full run (306 modules, one per process, 300 MB free floor): 304 green.**
Open:

- `Examples/Dogfood` (and `AmrecInst`, `DivC` through it) exceeds memory.
  NOT the swap: measured cold, Dogfood allocates 63 GB on `dt-dhott-poc`,
  **130 GB at stage A** (`b52002663`, the old typing datatype on the
  generic syntax) and ~100 GB after the swap. Per branch proof the spike
  is 2–2.7× the base, uniformly over every sub-part. Agda's profiler
  (`--profile=internal --profile=conversion`, stock agda, interfaces
  reused) on the `⊢mZBr` probe: CheckRHS 1.36 vs 0.24 s, Positivity 2.3 vs
  1.0 s, InterfaceInstantiateFull 1.5 vs 0.5 s, `compare equal` 1139 vs
  210 — elaborated **term size**. A generic node is
  `node {s}{Γ} code (a ,ᶠ b ,ᶠ ⟨⟩)` where the base had one constructor, and
  a derivation repeats its terms in every implicit. This is the use-site
  cost §5 accepted for the metatheory only; the use-site layer (§2b) is
  still open.
- `Comparison/GcdRoute2Kernel` was already out of memory at S6 (§5); it
  waits on the user's port-or-retire decision (PLAN-CASE).

### 7.3 Stage C: the syntactic metatheory collapses (2026-12-05 – 12-07)

Three steps, each measured against stage B (`8aece6f48`) and `dt-dhott-poc`:

| step | what | module | stage B → C | `dt-dhott-poc` |
|---|---|---|---|---|
| `80b5daffb` | `JMap` (Spec/Rule): two instances of the judgment over the same rules; maps of the conversions and the primitives lift to every derivation | SigMono | 60 GB / 37 s → 0.76 GB / 3 s | 1.8 GB / 1 s |
| | | SigExt | 78 GB / 56 s → 9.6 GB / 3 s | — / 3 s |
| `cd6153291` | `Metatheory/RulePres`: preservation ONCE for every rule signature (4 cases); TySub's ren/sub lemmas are its instances | TySub | 116 GB / 58 s → 3.1 GB / 3 s | 7.5 GB / 4 s |
| `c7a0df081` | premises an iterated PRODUCT, a function of the premise list, not a datatype indexed by it (inversion only reduces the list) | Validity | 74 → 31 s | 4 s |
| | | SubjectReduction | 93 → 68 s | 39 s |

(GB = allocation.) `_≅ᴷ_` moved to `Spec/Reduction 𝒮` so that typings at
different name bounds share one conversion. `cf0b34f22`: the premise-list
synonyms stay out of `Spec/Typing`'s public interface (they clash with
`Lib/Sorted`'s and `Lib/Syn`'s names).

**Sweep at `cf0b34f22` (one module per process, check.sh's cap, 305 modules):
300 green.**

- `Examples/Dogfood` exceeds the cap (re-run alone on a quiet machine:
  killed after 6 min). It is the open use-site cost of §7.2.2, and stage C
  does not touch it. `AmrecInst`, `DivC` and `Trust/Examples` fail only
  through it.
- `Examples/PredsCore` was killed in the sweep, but that was CONTENTION
  (MemAvailable 1.8 GB next to another session's agda). `Knot/CoreRef`
  re-checked it green 6 minutes later. Note that on `dt-dhott-poc` it
  already peaks at 4.9 GB (PwCore 4.3 GB): the checker-by-evaluation core
  segments sit at the cap on BOTH branches. At stage B, `PwCore` exceeded
  the comparison profiler's 5 GB cap with the same allocation as the base
  (170 GB) but twice the residency (4.7 vs 2.2 GB), which blocked ~60 Knot
  modules in that comparison.
- `Comparison/GcdRoute2Kernel` was not run (out of memory since S6; port or
  retire, PLAN-CASE). **Fixed 2026-12-07** without porting: the branches
  used the step as `w (w (w gcdStp))` / `⊢wk³ ⊢gcdStp`, re-walking the
  concrete step under each renaming (`⊢zBr` alone ~114 s). `gcdStp` and
  `⊢gcdStp` are context-polymorphic, so the weakenings were dropped (state
  generically, instantiate): 12.2 s / 0.55 GB, against 9.7 s / 0.29 GB for
  Route 3. The same text would help the base; it is a text fix, not the
  spec. **Every module of the branch now checks.**

**Dogfood, simplified (2026-12-07).** The user: Dogfood is "to try to prove
at least parts of the Spec in the most simple way possible on this spec",
and "lets simplify it as much as possible, there are probably other things
we can fix that does not only come from the spec change". The merge rule:
this branch is merged only if its abstractions prove better, so every
module must be migrated and fit memory and time.

- **What Dogfood held:** the measure recursor written out by hand TWICE,
  at carrier `Nat` and at a carrier variable `cA`. Both were line-for-line
  copies of the proof `Lib/Amrec` ships. Its `⊢amrec` was uncallable (stated
  AT the context, premise `Γ₄ ⊢ x ∷ El cA` unsatisfiable).
- **Now:** `Lib/Amrec.AmTΠ` at the context of the four hypotheses as object
  variables. Four premises, each a variable lookup; `⊢amrecΠ` is a Π-typed
  term, so the recursor is callable. `AmrecInst` takes the bounded
  auxiliary from `Dogfood.Bounded` (`AmT` at `Γ₄`).
- **Cost:** 7.7 GB allocated, 0.32 GB residency (of which ~6.8 GB is
  loading the imports), against 63 GB on `dt-dhott-poc` and >100 GB (out of
  memory) here before. This simplification is NOT the spec change: the same
  rewrite would shrink the base too, so the comparison must use the new
  text on both sides. Measured before the rewrite, split in halves: Nat
  51 GB, carrier 96 GB, of which per-definition `⊢aSBr`/`⊢aZBr` were only
  20 + 13 s of 140 s and the rest unattributed (not imports: 10 s).
- `Trust/Examples` had a committed `import DirectedHoTT.tmp.Dog` (gen-trust
  run while a scratch probe existed, `cd6153291`); regenerated.

Before the branch is compared with `dt-dhott-poc` and fast-forwarded: rerun
`tools/compare-branches.sh` for the candidate on a quiet machine.

### 7.4 Stage D: the Knot from the rule data (planned 2026-12-07)

**Why now (the user, 2026-12-07).** Reading the branch against
`dt-dhott-poc`: the metatheory reads clearly better (one preservation
proof, LogicalRelation −3 400 lines), but proofs written IN the Spec
(Dogfood, gcd, Lib) read the same on both, and the branch prints goals as
`KS.node \`app (… ,ᶠ …)`. The branch's case for "the spec expressing the
spec" is that rules are first-order data the Knot can quote; that is
stage D. The user: "lets try stage D".

**What the Knot generates today, per rule** (`tools/gen-judge.py`):
`JudgeRowsGen` (3 951 lines: per rule a parametric telescope `T⊢xI`, its
`-A-cong`, `-I-sub`, `-I-cong`, `okT⊢xI`, then one tail `⁽ᵏ⁾` per
existential with `-cong`/`-sub`/`-β`/`ok`, the row `r⊢x`, `allr⊢x`,
`ok⊢x`: ~30 definitions per rule), `JudgeConGen` (1 848),
`JudgeDecodeTm`/`Ty` (2 144), `GenHelpers`, `PredsCon`/`PredsAgree`. The
syntax side (`Knot/Sig`, `Ctors`, `Terms`, `Unquote`, `RenAgree`,
`SubAgree`) is `gen-knot.py`'s, S5's switch not yet taken.

**Steps**, each ending green and measured:

| step | what | criterion |
|---|---|---|
| D0 | the Knot's constructor TAGS and SHAPES read off `KBSig` (`kix : KCon s → ℕ`, `ksh : KCon s → Shape`, the position proofs by recursion), gated against the generated `Knot/Sig` | `TyShs`/`TmShs` ≡ the `KBSig` reading by `refl`; the generated `kX` ≡ `conₗ (kix \`X) …` by `refl` |
| d1 | the OBJECT reading of a rule expression, `⟪_⟫ᴷ : Ex Ψ s k → (object assignment) → RTm Δ` at depth `J + k` (`node` ↦ `conₗ (kix c)` of the fields, `mvi` ↦ the assigned term, `mvw⁰/¹/²` ↦ `trav` by `WKᵏ`/`LIFT`, `mv` ↦ `trav` by a `CONS` chain, `lv` ↦ `kvar`), its law `⟪⟫ᴷ-sub` and typing `⊢⟪⟫ᴷ` | each ONE recursion on `Ex`, no per-former clause |
| d2 | `rowOf : Rule c → Tel` (existentials σ, premises ρ at `tmIx`/`tyIx`, equation and side premises and the conclusion as Fords), its `TelLaw` and `TelOK` once | `rowOf (rules \`app _)` agrees with `T⊢app` (refl or one proof) |
| d3 | the row's constructor and decoder, once | the fragment (`lam`, `app`, `Π`, `El`, `nzero`, `nsuc`, `natrec`) goes through with no per-rule clause |
| d4 | swap the Knot's rows for `rowOf` over `rules`; delete the generated rows/constructors/decoders | green; per-rule generated definitions → 0; time against `JudgeRowsGen`'s |

**Open choice for d2, recorded not decided:** the generator makes a rule
a CASE row (on the conclusion type's head) when the conclusion is a
constructor pattern of fresh metavariables (`⊢lam`: `Π A B`), and a Ford
otherwise (D496). Whether `rowOf` reads that off the rule (a computable
test on `concl`) or Fords every conclusion is decided at d2 by what the
decoder (d3) costs.

#### 7.4.1 D0 and d1 (2026-12-07)

- **D0 ✅** `Examples/Knot/ConTags`: `kshape c = shOf (kfields c)`, `kix`,
  and the gate `kpos` (one `kp _ (atʰ n)` per former; each type-checks only
  if the generated shape at tag `n` IS `kshape` of the former). Green
  first try (16 s): the generated `Knot/Sig` and `KBSig` agree, former by
  former, in `KCon`'s order (terms after the variable former).
- **d1 ✅** `Examples/Knot/RuleRead`: `⟪_⟫ᴷ` (an `Ex` to a Knot term at
  depth `J + k`), `envK` (an `MArgs` to a `CONS` chain over `WKᵏ`), the law
  `⟪⟫ᴷ-sub` and the typing `⊢⟪⟫ᴷ`: each one recursion on expressions, no
  clause per former (15 s with its imports).

**What d2 has to settle, read off `gen-judge.py`'s table:**
- **Side conditions are not all codes.** `NoNatC` and `flat?` are Knot
  predicate families (`Knot/Preds`, the core's codes): a side premise
  reads as a σ-field of the family, supplied per SIDE (three entries), not
  per rule. But `occTm vz c ≡ false` (⊢tr) has no Knot family: the
  generator encodes it as STRENGTHENING, `c = wk c₀` (the metavariable at
  the outer depth, used weakened). Either the Knot gains an occurs family,
  or the Spec's `⊢tr` states the motive's parts as weakenings (`mvw⁰`) and
  the side condition disappears. The second is the grounded statement
  (strengthening, not a Boolean test) and is a Spec change: Spec first.
- **Case rows vs Fords** (D496): `lam`, `pair`, the codes and the
  constructors are CASE rows on the conclusion type's head; a uniform
  `rowOf` would Ford them. Decided at d3 by the decoder's cost.
- **The syntax link is generated too.** d3's decoder needs `quote (⟪e⟫ θ) ≡
  ⟪e⟫ᴷ (quote ∘ θ)` once, which needs the Knot's quotation to be generic
  (S5's switch: `Terms`, `Unquote`, `RenAgree`, `SubAgree`), not only its
  rows. So stage D includes S5's switch.

**`⊢tr`'s occurs check → strengthening (2026-12-07, Spec first).** The
Spec's `tr-Hom` now types the motive's code and point in the OUTER context
and uses them weakened (`⌜Hom⌝ (wk c) (wk a) v₀`); the `vz-free` side
condition is gone (`KSide` is `no-Nat | flat`). Why it is the grounded
statement: "`c` does not mention the bound variable" IS "`c` is a
weakening"; the Boolean test was the algorithm's view of it, and the Knot
already stated the weakening (its row strengthened). Who pays:
- **RulePres: nothing** — TySub's preservation covered the new rule
  without a case (only the side lemma lost a clause).
- **Subject reduction:** a step inside the motive must stay a weakening:
  `⟶-unwk` (weakening REFLECTS reduction), 3 lines from `occ-red` +
  `⟶-sub` + `strengthen`, no 52-case anti-renaming.
- **Algorithmic side unchanged:** `⊢ᴬtr` keeps the occurs check (it reads
  raw syntax and DECIDES strengthening); erasure reads it back with
  `strengthen` at the source endpoint (`dt` supplies the term).
- **Fundamental:** `sem-tr` untouched; `fund` bridges with `wkIH` (an
  outer IH read at the extended environment's tail).
- **Simpler:** the Overview's `⊢trans` (three premises gone), the Knot
  encoder (`strength` and two casts gone), the generated decoder (no
  `wk-agree-tm` casts, no `occ-ren-tm` arguments), and the Knot's `tr` row
  now has the Spec rule's shape, which is what d2's `rowOf` needs.

#### 7.4.2 d2 (2026-12-07)

- **d2 ✅** `Examples/Knot/RuleRow` (388 lines, every rule): `rowOf R q j p c`
  is σ per metavariable (its sort's code at its depth), then premise by
  premise ρ (`tmIx`/`tyIx` under the premise's context extension, `cext`
  of the readings), σ (`⌜Id⌝`) per equation, σ (`⌜NNC⌝`/`⌜Flat⌝`) per
  side, then the conclusion as a Ford. Its law `rowOf-law : TelLaw (rowOf
  R)` and its typing `okRow : … → TelOK Ξ JT (rowOf R q j p c)` are each
  one recursion over the premise list on top of d1. The generated rows
  need ~30 definitions per rule (`JudgeRowsGen`, 3 951 lines).
- **The prefix is current-context, not `Δ ⋯ n`.** The first version bound
  all metavariables, then read the body in `Δ` extended `n` times. That
  is fine for the law, but the typing needs a `Ctx` whose erasure IS that
  `Cx`, and no recursion on a variable list gives that definitionally.
  So each binder instead weakens the environment `(J, G, X, θ)` and fills
  its own metavariable's slot (`setᵒ`). Unfilled slots hold a placeholder
  of the right sort (`kU`, `knzero`, `nzero`), so the assignment is typed
  at every step and no "bound so far" invariant is needed.
- **Gate ✅** (`Knot/RuleRowGate`, kept apart so `RuleRow` does not depend
  on the rows it will replace): `rowOf (rules \`app _)` IS the generated
  `T⊢appA` by `refl`, except for the conclusion's environment. The
  generator's opaque `sub0` is `trav … (SINGLE J u)` and the reading's is
  `trav … (CONS J J u (WKN 0))`: the same environment after one β, but
  not the same term.
- **Where the uniform row differs from the generated ones** (d3's input):
  1. CASE rows (`lam`, `pair`, the codes, `con`): the generator matches
     the conclusion type's head; `rowOf` Fords it.
  2. Solved metavariables: the generator substitutes a metavariable
     equal to the conclusion type (`fst`'s `A := X`) or to an equation's
     right-hand side (`tr`'s `d := ⌜Hom⌝ …`). `rowOf` keeps them as σ and
     Fords the equation.
  3. Layout: the generator puts side proofs in the σ prefix; `rowOf`
     keeps them in premise order.
  4. Instantiation: `sub0`/`nrsK`/`fsucSK`/… (opaque helpers, D-cost
     reasons) against the reading's `trav`+`CONS`.
  All four are representation choices, not meaning. d3 decides them by
  the decoder's cost; d4 swaps the rows wholesale, so the uniform row
  does not have to equal the generated one.

#### 7.4.3 d3 (2026-12-07)

- **d3a, S5's switch** (`Knot/Quote`): the quotation of the kernel's
  syntax into the Knot is ONE recursion on `node`/`var` over `KBSig`
  (`quoteᴷ`, its typing `⊢quoteᴷ` one recursion), no clause per former.
  D0's tags make it reduce former by former to the generated `kX …`, so
  the generated `Knot/Terms` only names it at the two sorts, and the 84
  downstream modules (RenAgree, SubAgree, QView, Unquote, the decoders,
  TypingAgree, Exact, Trust) checked unchanged, at no time cost.
- **d3b** (`Knot/RuleAgree`): the object reading of a rule expression
  agrees with the quotation of its Spec reading,
  `⟪ e ⟫ᴷ (dep Γ) θK ⟶* quoteᴷ (⟪ e ⟫ θ)`, one recursion on expressions.
  It is stated for any Knot assignment that only REDUCES to the quoted one
  (`QRed`), because a row reads the node's fields through projections
  (`fst`/`snd` of the payload).
- **d3c** (`Knot/RuleCon`, `Knot/RuleDecode`): a rule's constructor
  payload `rowPay` and its typing `⊢rowPay` (12 s), one recursion over the
  metavariable prefix and one over the premise list. The premises are a
  product by recursion (`PremsK`), as in the Spec's `Prems`. The decoder
  `decRow` (40 s) is parametric in the description and the induction
  hypothesis, with one clause per PREMISE KIND: prefix (unquote), judgment
  (induction, the index by `read-agree'`), equation (`idrefl` and
  injective normal quotations), side (`PredsDecode`), and the conclusion.

#### 7.4.4 d4 (2026-12-08): the generated typing family is gone

**What changed.** The Knot's typing family (`⊢ty`/`⊢`) is read off the
rule table; nothing about it is generated per rule any more.

- `Knot/JudgeRows`: a former's row is `conRow c (allR c)`, which is
  `rowOf (rules c r)` for each of its rules and then, at a term, the
  head's conversion row. The table is one line per former. The lookup law
  `rowAtV` is one `refl` line per former, a view (`at-rule` / `at-ref`)
  like `kpos`. `Spec/Rules` gives a former's rules a KIND (`rk-one`,
  `rk-tr`, `rk-none`, so `RIx c = RK (kindOf c)`) so that `allR c` lists
  them.
- `Knot/RuleEncode`: one constructor per RULE INDEX (`conRule`), one
  conversion constructor (`convCon`), plus the variable's two.
- `Knot/TypingAgree`: the encoder is one recursion on the Spec judgment
  (`enJ`) and one on its premises (`enP`), with one clause per premise
  kind. It keeps its API (`enTy`/`enTm`).
- `Knot/JudgeDecode`: one dispatcher, with the same API (`decTy`/`decTm`).
  A node is decoded by `rows-dec` at `ruleCs c (allR c)` and `decRow` per
  rule; the variable and the reference keep their own handlers.

**Deleted:**

| module | lines |
|---|---|
| `JudgeRowsGen` | 3 951 |
| `JudgeConGen` | 1 848 |
| `JudgeDecodeTm` | 1 788 |
| `JudgeDecodeTy` | 356 |
| `ConvHead` | 86 |
| `RuleRowGate` (d2's agreement gate, now moot) | 46 |

That is 8 075 lines. A further 625 lines of generator code went too:
`gen-judge.py`'s table, per-rule decoders and dispatcher, and
`gen-knot.py`'s `ConvHead`. Both generators' `--check` pass with every
other output unchanged. In their place are 855 hand-written lines
(`JudgeRows` 343, `RuleEncode` 129, `TypingAgree` 233 against 291 before,
`JudgeDecode` 150 against 591).

**Per-rule definitions: 0.** What remains is per FORMER: the table line
and the lookup line. A former is data in `KBSig` and the Knot's table is
a list, so the law that the table at `kix c` is `conRow c` needs one line
per former; it is the same shape as `kpos`.

**A trap found on the way.** A datatype constructor whose argument type
is a transparent `RowLaw c` (an equation about `rowT`, the whole table)
pushed `JudgeRows` past 3.5 GB, against 16 s and 1 GB with `RowLaw` made
`opaque` and read through `rowLaw`. Bisected to the 4-line `data`
declaration. With `NO_POSITIVITY_CHECK` it still blew up, so the
positivity check is not the cause. The `refl` lines sit in an
`unfolding RowLaw` block.

**Time.** These are per-module times from two full sweeps. Both are ALL
GREEN, but they are not equally loaded: the baseline sweep (2026-12-07
18:48, before stage D) shared the machine with another
session's agda, and took 7 777 s over 280 modules against this one's
2 252 s over 250. So read the ratios as rough. Every module below is above
the ±12 % noise floor.

| typing family | before (generated) | after (d4) |
|---|---|---|
| rows | `JudgeRowsGen` 131 s | `JudgeRows` 9 s |
| table / fibres | `Judge` 85 s | `Judge` 10 s |
| constructors | `JudgeConGen` 156 s | `RuleEncode` 10 s |
| decoders | `JudgeDecodeTy` 30 s + `JudgeDecodeTm` (killed once, 1 354 s) + `JudgeDecode` 39 s | `JudgeDecode` 15 s |
| conversion heads | `ConvHead` 17 s | — |
| encoder | `TypingAgree` 38 s | `TypingAgree` 17 s |
| consumers | `Exact` 20 s, `SigWfAgree` 26 s | `Exact` 16 s, `SigWfAgree` 23 s |

`RuleCon` and `RuleDecode` (d3's, 13 s) are paid once whatever the rule
count. Without the contended `JudgeDecodeTm`, the family was ≈ 500 s and
is now ≈ 75 s with d3's modules counted. The criterion "time against
`JudgeRowsGen`'s" is met: 9 s against 131 s.

#### 7.4.5 Readability after D (2026-12-08): items 1–4

The user asked whether the proofs after D read as a proof engineer would
write them. Four items remain:

1. **The binder-arity tower**: `prem 0/1/2` clauses. It is NOT the
   Knot's; it is the Spec's. `Ctx` is inductive-recursive
   (`⌊_⌋ : Ctx → Cx`), so `G` extended by a telescope of ABSTRACT length
   has a stuck `⌊ … ⌋`, and even STATING "the premise's judgment, in
   `G ++ Δ`" at an abstract arity is ill-typed. `Small` (≤ 2) exists to
   avoid that transport (`Spec/Rule` l. 61). Every consumer of `Prems`
   (`Spec/Rule`'s `Prems`/`jmapP`, `RulePres`, the Knot's encoder and
   decoder) splits 0/1/2. The grounded fix is SCOPE-INDEXED contexts,
   `Ctx : Cx → Set` with `_++_ : Ctx Γ → CExt Γ b → Ctx (Γ ⋯ b)`
   (definitional with the current right-recursive `⋯`). That is a
   migration of ~5 300 `⌊ ⌋` uses in ~190 files, a stage of its own:
   deferred, to discuss with 3 and 4.
   What was done: the Knot side no longer repeats it. The quoted context
   is extended by ONE recursion on the telescope (`qext`: object terms
   are untyped, so nothing is stuck), so the three `prem` clauses are
   identical one-liners and differ only in the Spec context.
2. **Hand-spelled reduction paths** (DONE): the premise kinds' index
   agreement is named once in `Knot/RuleDecode`: `ctxAgree` (a premise's
   context), `clAgree` (its classifier), `premAgree` (a judgment premise's
   index), `sideAgree` + `decSideT` (a side premise, one clause per side
   kind). The encoder's and decoder's premise clauses are one line each,
   and side premises one clause (was one per side kind, twice).
3. **Anonymous tuples** from `pay-σ`/`pay-ρ`: after E.
4. **Per-former table and lookup lines**: after E.

### 7.5 What stage D leaves generated: the reduction family (proposed 2026-12-08; E1 done, E0 as stage A 2026-12-08)

After d4 the Knot still generates, per CONTRACTION and per congruence
position, about 21 k lines:

| module | lines |
|---|---|
| `Red` | 8 307 |
| `RedT` | 2 930 |
| `RedCompDecode` | 2 768 |
| `RedXiConGen` | 1 618 |
| `RedDecodeXi` | 1 585 |
| `RedCompConGen` | 1 043 |
| `RedTConGen` | 992 |
| `RedTDecodeXi` | 511 |
| `RedDecode`, `RedTDecode`, `RedAgree`, `RedTAgree` | ≈ 600 |

`Pw*`, `Preds*` and the syntax side (`Unquote` 2 446, `Sig`, `Ctors`,
`RenAgree`, `SubAgree`) are generated too. The congruence side is
already uniform in the Spec (S8: ONE congruence rule, so the `Xi`
modules are a per-position unrolling of one rule). The contractions are
not: `Spec/Reduction`'s `_⊳_` is a hand-written datatype of ~35
constructors, some guarded (`pw? c ≡ true`).

**The stage (2026-12-08: the user chose it after items 1–2 below).**
Read against the Spec, the two halves differ:

- **Congruence is already data.** `Spec/BindRed` has one `⟶cong` rule,
  every former and every field, and the ξ names are pattern synonyms. The
  Knot unrolls it per (head, recursive field), which is all of
  `RedXiConGen` and `RedDecodeXi` and every `ξ` row in `Red`/`RedT`. That
  can be read off `KBSig`'s fields now, with no Spec change.
- **The ~55 contractions `_⊳_` are not data.** E0 meets three things
  `Rule` never had to say:
  1. DEEP left-hand sides (`app (lam t) u`; `tr (⌜Hom⌝ c a m) (hrefl
     (⌜Σ⌝ c₁ c₂) s) e`). If a contraction's source is the reading of a
     pattern, inversion sticks (S9: computed indices stick inversion ⇒
     Ford form).
  2. Right-hand sides that call META FUNCTIONS: `pwBody`, `pwShift`
     (`hrefl-pw`, `tr-pw`), and δ's `εwkTm (Defs.body 𝒮 d)`. `Ex` cannot
     say these.
  3. Side conditions that are Boolean CLASSIFIERS (`pw?`, `stkA?`,
     `stkC?` `≡ true`) and δ's `d <ˢ size`. `Rule`'s sides are already
     predicates on an expression (`no-Nat`, `flat`), so this one is the
     closest fit.

**One family, not two.** The Knot has two reduction families, `Red`
(terms) and `RedT` (types), each with an all-`None` fibre at the other
sort. A type former's TERM field steps by a σ over `Red`'s code
(`El`, `Hom`, `Id`, `IMu`, `Desc`, `DIh`: the only rows that refer to
`Red`). The Spec has ONE relation over both sorts (`_⟶ᴳ_ {s}`), so the
grounded form is one family. Then every ξ premise is a ρ at the field's
own sort, and a generic ξ row needs no per-former fact (such as "a term
former has no type field").

| step | what | criterion |
|---|---|---|
| E1a | `Knot/XiRow`: a recursive field's position (`RecIx`), the payload's field and its replacement (`fldAt`/`setAt`), the ξ row (σ reduct, ρ premise at the field's sort and depth, Ford target), its law and its typing, once | checks; no per-former clause |
| E1b | one reduction family over both sorts; each head's row is its generic ξ rows, then its generated contraction rows; `K⟶ᵀ` is the family at tag 0 | Red/RedT consumers green |
| E1c | one ξ constructor and one ξ decoder; the encoders `RedAgree`/`RedTAgree` and decoders become one each over the sort, the ξ case one clause over `Step` | `RedXiConGen`, `RedDecodeXi`, `RedTDecodeXi` and the generated ξ rows deleted; green; timed |
| E0 | contractions as data: design the language for (1)–(3) first (a `tmp/` spike on β, `natrec-suc`, `tr-J-Σ`, `hrefl-pw`, `δref`), then `_⊳_` as one constructor over a table, keeping its API by pattern synonyms. Gate: `Confluence`/`SubjectReduction` green, no slower than noise | the five spike contractions as data; inversion by pattern synonyms costs no more than now |
| E2 | a contraction's row, constructor and decoder once, reusing `RuleRead`/`RuleAgree` | per-contraction generated definitions → 0 |
| E3 | swap and delete, as d4 | `Red`/`RedT`/`RedCompDecode`/… gone; green; timed |

E1 first: it is independent of the Spec. It is about half of `Red`/`RedT`
(88 ξ rows at ~28 generated lines each, against ~55 contraction rows at
40–60), plus all of `RedXiConGen` (1 618) and `RedDecodeXi` (1 585).

#### 7.5.1 E1 (2026-12-08): one family, the ξ side written once

**Done, green** (sweep: ALL GREEN, 311 modules). E1b and E1c landed
together.

- `Metatheory/BindPos` (Spec side, over any `BSig`): a recursive field's
  position `FldIx`, `getF`/`setF`, and `At R fs xs ys` (a relation at one
  position, the rest unchanged) over ANY relation. `stepAt` turns a step
  at a position into a `Step`; `stepPos` turns a `Step` into a position.
  The binder-arity split of `⟦_⟧` is confined to four tuple primitives and
  `shift`.
- `Knot/XiRow`: the ξ row (σ reduct, ρ premise at the FIELD's sort and
  depth, Ford target), its law, its β, its typing (`okXi`, `⊢xiPay`), and
  a former's ξ rows before a tail (`xiCs`, `nthXi`, `xiAll`). There is no
  per-former clause. Checked equal by `refl` to the generated rows (app,
  lam).
- `Knot/Red` (hand-written): ONE family over both sorts. A former's row is
  `headRow c = rows (xiCs c … (comp s c …))`; the table is one line per
  former; the law at a former is opaque (`RowLaw`/`rowLaw`/`fibR`, as d4).
  `K⟶`/`K⟶ᵀ` are `KR tm`/`KR ty`, and the old code names are kept, so the
  consumers (`Conv*`, `Exact`) changed their imports only. One ξ
  constructor, `conXi`.
- `Knot/XiDecode` (`decXi`, `xiH`), `Knot/RedDecode` (one `decR` over the
  sort: one clause for a variable, one for a node, recursion on the
  inhabitant's size), `Knot/RedAgree` (one `enR`: `⟶head` goes to the
  generated `enHead`, `⟶cong` goes to `enAt`. The recursion through `Step`
  is structural because `At` carries the encoded field step).
- Generated, contractions only: `RedRowsTm`/`RedRowsTy` (each head's
  contraction rows and `comp⟶`/`comp⟶ᵀ`, one function of the former), the
  constructors (`RedCompConGen`, `RedTConGen`), the decoders and
  `compH⟶`/`compH⟶ᵀ` (`RedCompDecode`), and the encoders `enHead`
  (`RedCompAgree`).
- Deleted: `RedXiConGen`, `RedDecodeXi`, `RedTDecodeXi`, `RedTDecode`,
  `RedTAgree`, the type family `RedTₘ`, and every generated ξ row.

| | before | after |
|---|---|---|
| reduction modules, lines | 20 368 | 9 740 (995 hand-written) |
| `RedCompDecode` | 920 s (cold sweep 12-07) | 237 s / 4.5 GB (alone) |
| `RedDecodeXi` + `RedTDecodeXi` | 486 + 65 s | deleted |
| `Red` + `RedT` | 314 + 71 s | 12 s + the generated rows |
| `RedXiConGen` | 164 s | deleted |
| `RedCompConGen` / `RedTConGen` | 123 / 72 s | 108 / 34 s |
| `RedDecode` / `RedAgree` | 42 / 29 s | 12 / 12 s |

The "before" times are from the 2026-12-07 cold sweep, the "after" times
from single-module checks with dependencies built. The two are not the
same measurement, but the ratios are far outside noise.

Lessons, all from the known list:
- `xiRow` ignores its parameter `q`, so every use pins `{q = q}`
  (unsolved-meta-means-missing-pin).
- `⊢conRowₖ`'s `Cs` is not inferable through `selF`, so it is pinned.
- Encoding needs the generic relation's CONSTRUCTORS (`RedK.⟶cong`), not
  the pattern synonym.

Next: E0 (contractions as data).

#### 7.5.2 E0 (2026-12-08): the contractions as data; the swap measured and NOT taken

**The language.** The rules' expressions (`Spec/Rule`) already say
everything but three things. The spike (`tmp/`, deleted) settled each:

1. DEEP left sides: a contraction's left side is its HEAD former's
   fields as a pattern (`ExF`), and the head is the index of its name
   (`CIx \`tr`), so the table is grouped by head, as the Knot's rows are.
   Read in Ford form (`t ≡ node c (⟪ lhs ⟫ᶠ θ)`), inversion at a concrete
   head computes; a shape with no contraction is refuted by `()`.
2. META FUNCTIONS on the right: `Spec/Rule` gains a parameter, a family
   `Op s i k` of named total functions from `i` local binders to `k`,
   read by `⟦_⟧ᵒ`, and `Ex` one constructor, `op`. ★ Indexed by depth
   so that `op`'s indices are variables: with the depths COMPUTED
   (`opOut o k`), `apM` failed coverage with `UnificationStuck`, the S9c
   lesson again. The typing rules pass an EMPTY family (`NoOp`), so an
   `op` case is absurd wherever a typing rule is read (`RulePres`,
   `RuleRead`, `RuleAgree`: one `()` clause each, and one `TKit` field,
   `op⊢`, the ops' naturality, `λ ()` for typing). The contractions pass
   `pwBody`, `pwShift` and `↑` (weakening a meta under its own binder:
   `tr-pw`'s `renTm vs a`; a substitution would not be `ren`
   definitionally).
3. Boolean CLASSIFIERS: side conditions, as `Rule`'s are, at a depth
   (`isPw`, `isStkA`, `isStkC`, `isPw₁`).

δ (a reference unfolds to its body) reads the signature, so it is
primitive, as `⊢ref` is for typing.

**`Spec/Contractions`** (3 s): the 51 contractions, one line or two each,
in `Spec/Rules`' named-binder notation, e.g.

    contraction c-β          = contrΛ (tm¹ ∷ tm⁰ ∷ []) λ t u → (lam (t 𝑣₀) ,ᶠ u ,ᶠ ⟨⟩) ⟼ t u
    contraction c-natrec-suc = contrΛ (tm⁰ ∷ tm² ∷ tm⁰ ∷ []) λ z s n →
      (z ,ᶠ s 𝑣₁ 𝑣₀ ,ᶠ nsuc n ,ᶠ ⟨⟩) ⟼ s n (natrec z (s 𝑣₁ 𝑣₀) n)

A metavariable used under more binders is weakened by the notation
(`dpay I D (app f 𝑣₀)` is the kernel's `dpay (renTm vs I) (renTm vs D)
(app (renTm vs f) (var vz))`), so most right sides are shorter than the
kernel's.

**`Spec/ContractionsR`** (6 s): `_⊳ᶜ_`, the table as a relation (one
constructor, Ford form, δ primitive), and the kernel's `_⊳_` in both
directions, one clause per contraction each way. Coverage holds the
table to the kernel's whole `_⊳_`. Every contraction reads to the
letter (`refl`) except `natrec-suc`: the table's step is ONE simultaneous
substitution, `s[n, natrec z s n]` (`single2`, as `iinst` since S10); the
kernel's is two. Equal by `natrec-suc-one` (fusion).

**The swap (planned E0 gate) is NOT taken: measured.** The question was
whether `_⊳_` itself can be the one constructor over the table. The
control was determinism over every pair of contractions at the three
heads with many (`tr` 9, `ordtr` 5, `hrefl` 3), against the same proof
on the kernel's `_⊳_`, by `--profile=definitions`:

| | table (Ford form) | kernel `_⊳_` |
|---|---|---|
| `det-tr` (81 pairs) | 13.0 s | 3.9 s |
| `det-ordtr` (25) | 5.8 s | 1.6 s |
| `det-hrefl` (9) | 1.7 s | 0.63 s |
| module peak | 886 MB | 159 MB |

That is ~3.3× per case, the S9 inversion cost again. The cost is reading
the left side out of the table at each split. An η-record assignment
(no `θ` split) moved it by noise (`tr` 13.0 → 10.9 s, `hrefl` 1.7 → 2.9
s). The metatheory's contraction cases (Confluence, SubjectReduction,
LogicalRelation, NormTy, …) are of exactly this shape, so the gate
("no slower than noise") fails. The way past it is the S10 one:
metatheory GENERIC over the table (determinism/orthogonality by
computation on the patterns, stability under traversals once), not per
case. That is a separate decision; nothing below depends on it.

So E0 lands as S10's stage A did: the table in the Spec, the kernel's
hand-written relation unchanged, a proven bridge. The Knot (E2) reads the
table and converts through the bridge.

**Revised before E2 (2026-12-08): ONE rule language, no meta-operations.**
Items 2 and 3 above gave the contractions their own instance of
`Spec/Rule` (own sides `CSide`, own ops `KOp`). Then the Knot would need
a second reader, row builder and decoder for the contractions' `Ex`. That
is exactly the per-instance duplication E2 exists to remove. Each op was
a function where the rule language already has a better word:

- `↑ (a 𝑣₀)` is `a 𝑣₁`: a metavariable APPLIED at another binder;
- `pwShift` maps both inner binders to the outer one (the old endpoint is
  junk), so `pwShift (pwBody C)` is a depth-2 metavariable at the
  DIAGONAL, `B 𝑣₁ 𝑣₁`;
- `pwBody` is partial (defined at pw-able codes), so it is not an
  expression at all but a PREMISE on its graph, its value a metavariable
  of the rule's own: `B 𝑣₁ 𝑣₀ isPwBodyOf¹ c 𝑣₀`. The classifier `pw?` is
  then part of the graph, `⟦ pwBodyOf k ⟧ʳ C B = (pw? C ≡ true) × (B ≡ pwBody C)`.

So `Spec/Rule` replaces `Op`/`op` with RELATIONS (`Rel`, a premise
kind `rel r e₁ e₂`, each term under its own depth), and `Spec/Rules`'
one instance carries every side condition (`no-Nat`, `flat`, `stkA`,
`stkC`) and the one relation (`pwBodyOf k`). `RulePres`' `op⊢` becomes
`rel⊢` (the graph is stable: `pw?-ren/sub`, `pwBody-ren/sub`, one
`ren≡ᵏ` for the depth), and the Knot's premise readers gain one clause
per kind, all from existing pieces: `⌜StkA⌝`/`⌜StkC⌝` (Preds), `⌜Pw⌝`
(PwCore), `decStkA/C`, `decPw` (whose statement IS `⟦ pwBodyOf 0 ⟧ʳ`),
`⊢stkAC/⊢stkCC`, `⊢pwC` (matched on `refl` for the value). The one cast is
`dep-⋯`, the same one `unqS` already makes. The bridge gains one equation,
named in its header: `tr-pw`'s applications `a 𝑣₁` and `B 𝑣₁ 𝑣₁` are
substitutions by variables where the kernel renames (`sub-ren`, pointwise
`refl`).


#### 7.5.3 E2 design (2026-12-08): the Knot's contraction rows read off the table

The user, at the start: write what a proof engineer would write. So: one
row builder, one typing lemma, one constructor, one decoder and one
encoder, each by recursion over the TABLE (the left side's pattern, the
right side's expression), with no per-contraction definitions.

The Knot's organisation stays as D496/D497 fixed it, because it is the
mathematics: rows BY HEAD at the top; a deep left side is a NESTED CASE
(`Lib/SynPat`'s `Pat`: one live row at the pattern's head, the enclosing
payloads carried in the convoy), not an `⌜Id⌝` premise; only computed
outputs are Forded (the target `X ≡ reduct`). What changes is that the
nesting is a FOLD over the pattern (`ExF`): a metavariable field is a
payload projection, a `node` opens one `Pat` case whose row is the fold
one level down, and a pattern on a variable under a binder (`tr`'s motive
`𝑣₀`) is D497's motive Ford.

- The leaf's object assignment is the projections the fold reached each
  metavariable by; a metavariable NOT in the left side (only a graph's
  value, `B` in `hrefl-pw`/`tr-pw`) is σ-bound, as a typing rule's
  metavariables are (`RuleRow.prefix`).
- The leaf: the premises, read by the TYPING rules' reader (`premsT`,
  revised §7.5.2: one rule language, so side conditions and the `Pw`
  graph are already read, typed and decoded there), then the Ford target,
  the right side read at that assignment (`⟪_⟫ᴷ`).
- Each head's contraction rows are the table's list for that head
  (`Spec/Contractions` gains the enumeration `cixs c`); `Knot/Red`'s
  `comp` becomes this, and `RedRowsTm`/`RedRowsTy` go.
- The decoder: `case-any` + `pat-hit` at each `node` of the pattern,
  recursing on the pattern; the payload is MATCHED where unification
  allows, and any transport that survives sits in one generic lemma
  (named as a compromise if so). Then through `Spec/ContractionsR` to
  the kernel's `_⊳_`. The encoder is the converse.

Order: rows and their typing on β, natrec-suc, ordtr-sss, tr-J-Σ,
hrefl-pw (one of each pattern kind) in `tmp/`, the decoder on the same
five FIRST (the risk), then the full table, then swap and delete as d4.

**Refined (2026-12-08): a left side COMPILES to a case tree whose leaves
are rules.** Two facts settle the shape. Every left side is linear, and
every metavariable occurs in it except a graph's value (`B` in
`hrefl-pw`/`tr-pw`); a scan of the table confirmed both. And the
generated `tr` rows already treat a pattern UNDER A BINDER (the motive
`⌜Hom⌝ (c 𝑣₀) (a 𝑣₀) (m 𝑣₀)`, depth 1) by D497's Ford, not by a case:
its metavariables σ-bound at `⌜Tm⌝ (nsuc J)`, one equation between the
field and the pattern. So pattern compilation is:

- a node at depth 0 is a `CASE` (one `Pat` level, the enclosing payloads
  in the convoy);
- a metavariable at its own binders is a projection of a payload;
- a node or variable at depth > 0 is a FIELD metavariable (a projection),
  its own metavariables σ-bound, and an equation premise
  `F 𝑣₀ ≐ pattern`;
- the leaf is exactly a typing rule's row: `prefix` (the σ-bound
  metavariables, the graph's value among them), `premsT` (the equations,
  then the side conditions and relations), and the Ford target, which is
  `conclT (just s) rhs` once the readers take the output CLASS
  (`o : Maybe Srt`, typing passes `kcls s`; done, this commit).

So the leaf's row, law, typing, decoder (`decPre`/`decPrems`) and
encoder (`⊢metaPay`, `enP`) are the typing rules' own, unchanged; only
the case tree above the leaf is new code.

**The compilation, concretely** (Knot side, `Examples/Knot/ContrRow`; the
Spec does not grow):

- *Field metavariables.* A Forded field needs a metavariable for the
  `≐` premise to read. The compiled rule's metavariables are the
  contraction's followed by one per Forded field (`Ψ ++ Fs`, each
  `mt s k` at the field's sort and binders); the contraction's
  expressions embed by a meta-renaming `renᴹ` (one structural function
  on `Ex`, with its reading law `⟪ renᴹ ι e ⟫ᴷ J θ ≡ ⟪ e ⟫ᴷ J (θ ∘ ι)`,
  both in the Knot).
- *Payload sources.* A payload is named by its absolute LEVEL: 0 is the
  head's, each `CASE` opens the next. At level L the current payload is
  the row's `p`; level a < L is element L-1-a of the convoy's stack.
  Field i of a payload is `fst (sndⁱ pl)`. A metavariable's value is its
  (level, field) read this way: a projection, so the law is `refl` per
  step.
- *Convoy.* The head row's convoy is the target X; each `CASE` passes
  `X ,ₚ (p ,ₚ stack)` (the generated rows' layout, `NestIx.NC`), typed by
  the stack of the opened nodes' shapes.
- *Work list.* The fold walks the left side in PRE-ORDER as a list of
  pending (level, first field index, field patterns); a depth-0 `node`
  pushes its fields at the next level and becomes a `CASE` whose row is
  the rest of the walk; the empty list is the leaf.

Order (unchanged): `tmp/` on β (one case), natrec-suc (a case, a
depth-2 metavariable), ordtr-sss (nested cases), tr-J-Σ (a Ford and
nested cases) and hrefl-pw (no case, a graph); the decoder on the same
five first.

**Built in `tmp/ContrRow` (2026-12-08), revising the above:**

- *Conditions are a Spec notion.* A contraction has no judgment premise,
  only conditions; `Spec/Rule` now says so: `Prem = prem | cond Cond`,
  `Cond = _≐_ | side | rel`, `Holds`/`HoldAll` their meaning, and
  `Contr.sides : List (Cond metas)`. Every reader has ONE `cond` clause
  (`condCode`, `⊢cond`, `decCond`, `enCond`, `holds⊢`) instead of three.
  The typing of a conditions-only telescope (`okConds`) holds at ANY
  index (no ρ), and `okPrefixAt` types the existential prefix at any
  closed index for any weakening-stable invariant, given its tail: the
  typing rules pass (context, output) and `okPrems`, a contraction
  passes (output) and `okConds`.
- *Positions are typed, not numbered.* The heads opened so far are a
  list, NEWEST FIRST (the convoy's stack in the same order, so a push is
  a pair, not a snoc). A metavariable's value is a `Pos`: `fld y` (a
  field of the current payload, `y` its position in the field list, so
  `fieldsᵒ`/`⊢fieldsᵒ` read and type it) or `up π` (deeper in the
  stack). No invariant is needed: a position's meta IS its field's.
- *Continuations are Kripke.* The walk is continuation-passing; a
  continuation takes the heads opened since (`hs ⊑ hs'`) and lifts the
  positions it holds (`wkP`). The typing (`okWalkF`/`okWalkE`/`okRestF`)
  follows the walk clause for clause; the case is `Pat.⊢CASE` at the
  head's shape (`look-nth`), the leaf `okPrefixAt` with `okConds`.
- The refl comparison with the generated rows is impossible past a case:
  a `CASE` with an open `q` is a stuck neutral whose module arguments
  include the whole row record, so conversion compares the two rows'
  LAWS. (The β run did confirm the structure: only the right side's
  reading differed, `sub0` vs the generic meta-substitution.)
