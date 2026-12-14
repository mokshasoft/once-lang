**D??? (2026-12-14, plan 0.159 L1, for the lead's numbering): a branch on the tag just written is a jump to
the arm the tag picks; the tag is not written when the branch is its one use.**

*Why.* The lowering often writes a tag and branches on it at once (`vtag t c ⨾ brt t l₀ a₀ l₁ a₁`): a case
on a sum it has just built (an `inj` and its `case` meeting after inlining). The flat code then wrote the
tag into its register or slot, tested it, and branched. But which arm runs is known when the code is
emitted: the flat machine's `tag-test` sends tag 0 to `l₀` and any other tag to `l₁`. Measured on x86-64
(absolute per round): in-cata-gen −23, in-cata-sum −7, iter −3, iter-caseclo −3, nu −2 instructions.
Nothing grows.

*The rule* (`VCode.Compile.Emit.seqC`, beside D635's fused load):

    seqC ps nx m (vtag t c) (brt t′ l₀ a₀ l₁ a₁) =
      if t ≡ᵇ t′ then litC ps nx m t c (pickL c l₀ l₁) (pickL c a₀ a₁)
      else consT (insC (vtag t c)) (codeC ps nx m (brt t′ l₀ a₀ l₁ a₁))
    litC ps nx m t c l a = (if once t then [] else insC (vtag t c)) ++ jumpTo ps nx l a , m

`pickL` (top level in `Compile.Emit`): 0 the first arm, any other the second. The jump's code is the
jump's own (`codeC (jmp l a)`). The tag is left unwritten only when the branch is its one use in the
function (D635's `once t`, over `usesF`).

*Why `once t` and not `t ∉ a`.* The prototype skipped the write when the picked arm's arguments do not
pass `t`. That is not enough. A VCode jump keeps the environment (`jumpS` sets the parameters on top of
it), and the names live at a jump are `jlive l a = a ∪ (LI l − P l)`. So a target block may read `t`
without it being passed. The lowering builds exactly this shape: arms with no arguments,
`brt t L0 [] L1 []` into `vblock [] …`, whose bodies read names carried through. With `once t` the branch
is the tag's only use, so `t` is no argument and is live at no block's head.

*The proofs.*
- **Deadness, a program check that holds of every function.** `Emit.Joint.FuseCheck.fzDeadI` (D654's
  check) gains the tag's case: at `vtag t v` followed by `c`, either the emission does not fold there
  (`not (brtOn t c ∧ once t)`) or `armsDead t c`, meaning `t ∉ jlive l₀ a₀ ∪ jlive l₁ a₁`. The program
  check `FunP.fzT`, `pv`'s conjunct `allSF (FzD f) f`, is unchanged. Its proof `Check.FusedLoad.fz-ok` is
  generalised rather than copied:
  - a *spot* is any instruction defining `h`, followed by a head using `h` (`defH`, `useH` over `hdU`,
    the names a code's head uses). Before, it was only a load followed by a sigop using its name.
  - `W` bounds spots plus live-at-head by the code's uses. `Spot` (one use in the function plus a spot)
    gives that `h` is live at no block's head in any liveness round (`fr`), and that the spot's code
    holds the one use (`atMost`).
  - `dead` (D653's fused load) and the new `armsDead` (L1) both read off `Spot`. `armsDead`'s argument:
    the branch's `t` takes the one use, so `count t (a₀ ++ a₁) = 0`, and `LI` never holds `t`.
- **The emitted code's view.** `Emit.ImageFacts.CodeQ.CodeV` gains `v-lit` (code equation
  `≡ litC …`). It is decided by `vtagV` through `litV` (on `t ≡ᵇ t′`, as `vldV` goes through `fuseV`). Each consumer gets
  one case, all from the jump's lemmas and the tag's `insQ`: `viewM`, `viewQ`, `viewCnt` (ImageFacts),
  `viewE` (Image.Guarded), `viewNL` (absurd: `NB`), `viewCv` (Image.SymbolsAny), and `viewQ`
  (Image.EveryInstruction).
- **Sequential codes.** `Joint.seqI (vtag t c) c′ = not (brtOn t c′)`. `brtOn` is top level in Joint,
  with its view `LiteralBranch.brt-view` / `BrtOn`. `vtag-seq` (through `litSeq`) mirrors `vld-seq`. `joint-vtag` takes its
  `seqI` like `joint-vld`, and `vtag-str`/`vtag-keep` are named once and shared.
- **The segment** (`Emit.LiteralBranch.JointLit.At`, `Emit.AssembleLiteral`, `Emit.Step.litSeg`). From a
  related running state at `vtag t v ⨾ brt t l₀ a₀ l₁ a₁`:
  - `flat₁`: the flat machine runs `pre = if once t then [] else insC (vtag t v)`, a straight trace.
  - `litAt`: this reaches the jump's state `JumpAt e₁ m₁ (runS pre fs) l a` at the tag's environment.
    - Written: by the tag's own step, `vtag-step`, the names live at the jump being live before the tag,
      other than `t`, and of another colour (`def-sep`).
    - Not written: the flat state is unchanged, and the VCode memory differs only in `Output`
      (`run-const`, `rel-regs`). `t` is live at neither arm (`armsDead`), and the other names read as
      before.
    - Definedness: `t ∷ D`, the picked arm's `jumpD`.
  - The jump's own proof, `JointJmp.jump-tail`, takes the jump's state to the arm's block.
  - The VCode side is two steps. `step₁` is the tag step. `step₂`: the branch reads `e₁ t = SV-Tag v`,
    `tag-test` picks `pickL v`, and `jump-eq` gives the block.
  - Frames: the tag's code as any straight trace (`Kept.k-run`), then the jump's moves and pc
    (`frames-kept`).
  - `Step.litSeg` is K = 1: one control step (`c-eq`); the inner state's observation is the end's, since
    both have memory `m₁` (`qt2`). A two-step segment over abstract states, `seg2`, is now shared with
    D652's `fzSeg`; it cut `fzSeg` from 9.6 s to 2.9 s and Step's total from 68 s to 53 s. It is dispatched from `unseq` through `brt-view`.
  - `step-lit-at` takes the arm's block and buffer from the function's checks (`FunP.tgts`, `FunP.blk`,
    `codeB`). `codeB`, `posB`, `tgtB`, `tgtQ` moved from Step to AssembleLiteral, which keeps Step under
    its time cap.

*Emitted code* changes, for approval at the master merge. No Spec change.
