# `Once.Spec.ABI`: the machine-level half of an interpretation's obligation (plan 0.111 S1)

**Status.** Design, 2026-12-10, written in keep-going mode for the user's review at merge time, together with the codegen.
No Agda has been written yet. Inputs: plan 0.111 §0–§6, including S0's per-arch measurements (§6, all three arches); the
Spec (`Once.Spec`, `Spec.Signature`, `Spec.Observation`, `Spec.Boundary`, `Spec.Correct`, today's `Spec.ABI`); GOAL.md;
D061, D080, D257, D381–D383, D398, D447, D451, D074; plan 0.110. The decision-log entry is **D767** (§9 has its draft). It
amends three earlier entries, and each amendment is marked **[amends Dnnn]** where it is made.

The question the user asked: *"Review the Spec patch so that it is principled and in a way that a category theorist would
like it."* The answer below is that the ABI is **not** a list of register facts. It is one realisability square,
stated once for any machine and any convention. The register facts are three small records, one per target, at the
bottom of the module.

---

## 1. What is there today, and why it is not enough

**The Spec has the meaning half.** An interpretation of Σ is `Spec.Observation.Interp`: a `Model` (constants, pure
functions) and a `World` (`answer : (o : Op Σ) → History → ⟦arg o⟧ᵇ → NotEmpty (ans o) → ⟦ans o⟧ᵇ`). `CorrectCompiler`
quantifies `∀ I → exec arch (sigOf tp) I bytes ⊑ ⟦ arch ⟧ˢ tp I`.

**The Spec has half a boundary.** `Spec.ABI` (D381) gives the layout of a base value in words. That part is right and
stays. It also gives D382's passing rules, `PCS`/`Class`/`Loc`/`argument`/`answer`: C's struct-by-value rules, with
float and integer classes, ≤ 2 words in registers, x87 `st0` on i386, and so on. **Nothing implements them.** No emitter
marshals to them, no stub reads them, and nothing imports them. The machine actually passes one word: the value, or the
address of a flat block (D447).

**The machine-level half is in three trusted places, and S0 found each of them false somewhere** (plan 0.111 §6):

- `ret-call` claims that the callee changes nothing. In fact stubs clobber caller-saved registers on all three arches,
  and on riscv64 that includes `t0` = `Input1`. Stubs use far more stack than the 5-word room: up to 34 words on
  riscv64 seL4. Structured answers are written to memory.
- `ev-`/`call-at-<arch>` and `external-sigop-contract` (b) claim the argument is in a fixed register. On riscv64 the
  model's register is `t0` and the Linux stubs read `a0`: this is the `--vcode` 16/100 regression. The 3-tuple stubs
  (`socket`, `lseek`) read a nested layout that no caller passes, and SIGSEGV on x86-64 and riscv64.
- `external-sigop-contract` (c) concludes `CompiledCorr`, which is the compiler's own invariant inside an axiom
  (D161/D165).

Several other facts hold only by luck: no read of a caller-saved register after a call, callee-saved discipline
(riscv64 `raise` breaks it for `s0`), alignment, and the entry layout.

---

## 2. The structure

### 2.1 The objects

The base types `BTy` (`Spec.Signature`) are the objects of the free distributive category on the two generators `Int`
and `Float`: `unit`, `void`, `_*_`, `_+_`. `⟦_⟧ᵇ` is their standard model in `Set`, and it preserves 1, 0, × and +.
An operation `o : Op Σ` is an arrow `arg o → ans o` of the Kleisli category of Σ's free monad. At a history `h`, the
world interprets it as the function `World.answer o h : ⟦arg o⟧ᵇ → ⟦ans o⟧ᵇ`, partial only where `ans o` is empty. A
value declaration is a plain arrow `a → b`, interpreted by `Model.valueᵐ`.

A target supplies a **machine**: a set of states, each giving a word for every register and every address (no
undefined values: *a register always holds a word*), a resumption relation ("continues after the call"), and the
predicate `Owned` (which addresses are the program's own memory: image and region). The Spec does not contain the CPU
semantics. It is stated over any `Machine`, and the CPU models instantiate it (S2). In model-theoretic terms, this is
a theory and its models.

### 2.2 The layout is a strict monoidal functor (flat products)

`Layout F b v ws` (D381, unchanged in content) relates a value to its words. It sends

- `a * b` to the concatenation: `Layout (a * b) (x , y) (ws ++ vs)`;
- `unit` to the empty sequence;
- `a + b` to a tag word followed by the payload, padded to the larger side;
- `void` to nothing: no value, so no layout.

On products this is a **strict** monoidal functor `(BTy, ×, 1) → (Words, ++, [])`. The associator `(a × b) × c ≅
a × (b × c)` and the unitors `a × 1 ≅ a ≅ 1 × a` are sent to identities on words. A canonical isomorphism of the
language therefore costs no code at a boundary. This is GOAL's "the categorical plumbing compiles to nothing", at the
boundary itself.

A nested layout (one pointer per pair) is also a functor, but not a strict one. Its associator is real code that
rebuilds pointers, and it needs memory to do so. `Unit` would occupy a cell instead of nothing, and C could not read the
value as a struct. **That is the principle that decides flat over nested** (§3, D1). S0 found both in use: the Linux
3-tuple stubs read the nested form, and they are the ones that crash.

`Layout` is total and length-exact (`length ws ≡ words b`). It is *functional backwards*: the words determine the value
read at the target (§4.1, `layout-decode`). That is what lets the machine *observe* an argument (§2.6).

### 2.3 The placement factors through the layout

Where the words go at a call depends **only on the word sequence**, which means only on its length. It does not depend
on the type's syntax, and it does not depend on the C type that would represent it:

| words | argument | answer |
|---|---|---|
| 0 | nothing (the argument register is unspecified) | nothing (the return register is unspecified) |
| 1 | the word, in the argument register | the word, in the return register |
| ≥ 2 | the address of the words, in the argument register (read-only for the callee, valid for the call) | written at the address the caller put in the destination register |

So the encoding of a base type at a target is the composite `Placement ∘ Layout`. This replaces D382's per-class rules
**[amends D382]**. It also replaces D447's "scalar vs compound by base kind": a one-word compound such as `Bool` or
`Int * Unit` is now passed in the register **[amends D447]**.

Each operation still has a plain C prototype under the platform's C calling convention, so D382's reason (an
interpretation can be written in C, and a library export can be called from C) is kept:

```c
word_t f(word_t a);                       /* 1 word → 1 word                 */
word_t f(const word_t *a);                /* ≥2 words → 1 word               */
void   f(const word_t *a, word_t *dst);   /* any → ≥2 words (dst: 2nd param) */
```

Here `word_t` is `uint64_t` on x86-64 and riscv64, and `uint32_t` on x86-32. i386 uses `__attribute__((fastcall))`.

D382's class split (a `Float` in `xmm0`/`fa0`/`st0`) is a fact about C's *types*. The boundary's type is the word
sequence, and a `Float` word *is* its encoding (`Spec.Float.Encoding`). A C function that takes a struct by value is
reached through a wrapper that realises the identity between the two conventions (§2.7). That keeps the C struct rules
out of the Spec and out of every call site. It also keeps a floating-point register file out of the CPU models, which
have none today.

### 2.4 The encodings are assemblies

For a base type `b`, the relation `s ⊩ b ∋ v` ("the state `s` realises the value `v` at the argument place") is
`Σ ws. Layout b v ws × ArgAt s ws`. The pair `(⟦b⟧ᵇ, ⊩_b)` is an **assembly** over machine states, in the sense of
realisability. The answer side `⊩ʳ` is the same over a pair (pre-state, post-state), because the destination is named
before the call.

Two consequences follow from the universal properties alone, with no case analysis:

- **`unit` is terminal.** Its only value has the empty layout, and `ArgAt s []` holds for every state. So every state
  realises `tt`. A `Unit` answer requires nothing: the return register is unspecified afterwards. Today's stubs return
  0, which is allowed but not required.
- **`void` is initial.** There is no value, so nothing realises an answer. The square below can then only be met by a
  callee that **does not return**. "A `Void` op halts" is a consequence of the definition, not a clause of it.

### 2.5 The call is a realisability square

Let `f : ⟦a⟧ᵇ → ⟦b⟧ᵇ` be the meaning: the world's answer at history `h` for an operation, or the model's function for a
value. A callee `c : State → Maybe State` (`nothing`: the run ends there) **realises** `f` when

```
        ⟦a⟧ᵇ ───────── f ────────▶ ⟦b⟧ᵇ  (read at the target: Spec.Boundary.readAt)
         ▲                            ▲
     ⊩ᵃ  │                            │  ⊩ʳ  (and Frame)
         │                            │
       State ───────── c ────────▶ State
```

commutes laxly. For every pre-state `s` and value `v` such that the caller **asks** (`Asks a b s v`: `s` realises `v`,
the destination window is the program's and lies apart from the argument and the stack window, and `sp` is aligned),
`c s` is one of two things:

- `just s'`, where `s'` realises `readAt (f v)` at the answer place and keeps the **frame**; or
- `nothing`, and then `b` is empty.

The world's value is width-free, which is why the answer is read at the target (D397's `readAt`): the register holds
the word at the target's width.

### 2.6 The frame is the identity part of the call

Let `Frame a b s s'` say:

- `s'` resumes after the call;
- every **preserved** register (the platform's callee-saved set, `sp` among them) holds what it held;
- every `Owned` address outside the two windows holds what it held. The windows are the stack window (`stack-words`
  words below the pre-call `sp`) and the destination window (the answer's words, when there are ≥ 2).

Write the state as `Kept × Footprint`. The callee is then `id_Kept × c₀`, which is the frame rule. Nothing is said
about the rest:

- caller-saved registers and flags hold *some words*;
- memory that is not `Owned` (kernel, mmapped regions, the seL4 IPC buffer) may change.

So "havoc" needs no special value. The callee simply chooses, and the proof must hold whatever it chooses (§6, S3).

### 2.7 The event is the question, the answer is the world's move

For an operation, the observable event `eventOf o v` is **not** part of the callee's obligation. The machine *observes*
it at the call by decoding the argument place (`decode-arg`, D383: "the event extractor reads the argument by
`Spec.ABI`"). The callee realises the world's *answer*.

This is the interaction-tree reading of D257. The program asks a question, the encoded `(o, v)`. The world answers,
and the answer comes back encoded in the post-state. What the event means outside the process (bytes on stdout, an
exit status) is the interpretation's semantic contract (D061), proved or postulated offline.

**Squares paste.** If `c₁` realises `id` from convention κ to κ′ (an adapter) and `c₂` realises `f` under κ′, then
`c₁ ; c₂` realises `f` under κ. So a C function written to D382's struct-by-value rules, or any other convention, is
reached through an adapter. That adapter is proved once, generically, and the Spec's one convention stays one.

---

## 3. The decisions (D767), each with its principle

| # | Decision | Principle |
|---|---|---|
| D1 | **Products are flat** (D381 confirmed). The nested Linux tuple stubs (`socket`, `lseek`, `bind`, `send`, `recv`, … ×3 arches) change to flat. | The layout is a strict monoidal functor: canonical isomorphisms cost no code, and `Unit` occupies nothing (§2.2). The nested form is the one that crashes in S0. |
| D2 | **Placement by word count** (0 / 1 / ≥ 2), at fixed places: argument = the platform's 1st integer-argument register, destination = the 2nd, answer = the integer return register. **[amends D382, D447]** | The encoding factors through the layout (§2.3). One rule, one C prototype per operation, no floating-point register file. The argument never moves with the answer type: the destination comes *after* the argument, `void f(const A*, R* dst)`. |
| D3 | **`Unit` = no words, `Void` = no layout.** A `Unit` answer leaves the return register unspecified. A `Void` op must not return. | `unit` is terminal and `void` is initial in the assembly category (§2.4). Neither is a special case in the square. D074 already says a `Unit` has no residence. |
| D4 | **Structured answers are written in place at `dst`** (D451's destination passing, D147). `dst` is its own register, and its window is disjoint from the argument's words and from the stack window (C `restrict`). The return register is unspecified after a buffered answer. **[amends D451: no overlap; the buffer is no longer in the return register on entry]** | Destination passing: an answer `R` with ≥ 2 words is the arrow `A × Dst → 1` that fills `Dst`. The weakest callee obligation is preferred: the caller provides disjoint windows, so the callee need not order reads before writes. |
| D5 | **One stack window per target**: `stack-words = 64` words below the pre-call `sp`, the return-address push included (512 B on 64-bit, 256 B on x86-32). It replaces `sigop-call-words = 5`. | The callee's resources are part of its interface. A per-target constant keeps declarations unchanged (the third compile time sees only signatures). Measured maxima: riscv64 34 words (seL4 CNode/TCB/Untyped), x86-64 seL4 > 33, x86-32 seL4 ≥ 28, Linux ≤ 20. A per-op grade is a later refinement if a callee needs more. |
| D6 | **Preserved = the platform C ABI's callee-saved set plus `sp`** (riscv64 also `gp`, `tp`). Everything else, flags included, is unspecified. | "Assume what the boundary really guarantees" (plan 0.110's shape). Preserved registers are stated positively, so "volatile" is simply "not preserved" (G3 §3.2 reads exactly this). |
| D7 | **`sp` is 16-aligned at the call** on all three targets. | It is the platform C value, which is what a C-written callee assumes (S0: today it holds by luck, because no stub needs it). Codegen cost: frames containing an external call round to 16. |
| D8 | **Memory**: the callee may write the stack window, the destination window, and memory that is not the program's (`¬ Owned`). The argument block is `Owned` and outside both windows, so it is unchanged. | The frame rule (§2.6). Allocation stubs and seL4 IPC buffers write outside `Owned` and conform. |
| D9 | **Pure FFI uses the same square** with `Model.valueᵐ`. Its codomain is non-empty (`WellFormedDecl`), so it never halts, and it has no event. | An external call is external whether or not it is effectful (G3: "External = sigop-owner, never effect"). One square serves both. |
| D10 | **The model's external step is a parameter**: the implementation's callee, under ∀ I. There is no nondeterministic CPU model. | `CorrectCompiler` already quantifies over implementations. A proof that holds for every conforming callee holds for whatever the hardware does: demonic choice, by universal quantification. |
| D11 | **The Spec names registers, not semantics.** `Once.Spec.ABI.Targets` declares each target's register names and its `Convention`. The CPU models map their register files onto those names (S2). | It keeps the Spec independent of the implementation's models. A reader of the Spec sees each target's convention in a few lines. |

The concrete conventions:

| | x86-64 (SysV) | x86-32 (fastcall) | riscv64 (LP64) |
|---|---|---|---|
| word | 8 | 4 | 8 |
| argument | `rdi` | `ecx` | `a0` |
| destination | `rsi` | `edx` | `a1` |
| answer | `rax` | `eax` | `a0` |
| preserved | `rbx rbp r12 r13 r14 r15 rsp` | `ebx esi edi ebp esp` | `sp gp tp s0`–`s11` |
| stack window | 64 words | 64 words | 64 words |
| `sp` alignment at the call | 16 | 16 | 16 |

Two things about the table:

- **The argument registers are today's** `Input1` on x86-64 (`rdi`) and on x86-32 (`ecx`, which is also fastcall's
  first register). riscv64 moves from `t0` to the LP64 `a0`, which the Linux stubs already read. That is the fix for
  the riscv64 `--vcode` regression.
- **The 64-bit targets have no `Float` argument in FP registers**: a `Float` word travels as its bits (D2).

---

## 4. The proposed Agda

These are the signatures. The proofs listed under "laws" are S1 work. Everything is `--safe`, with no postulate, no
`with`, and no renaming/hiding/public. There are three modules, each imported by `Once.Spec` under the existing heading
"What a value looks like where it crosses a boundary". Today's `Spec.ABI` content is split: the layout moves to
`ABI.Layout`, and D382's `PCS`/`Class`/`Loc`/`argument`/`answer` are deleted (nothing imports them).

### 4.1 `Once.Spec.ABI.Layout` (D381, re-indexed on `BTy`)

```agda
{-# OPTIONS --safe #-}
module Once.Spec.ABI.Layout where

open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe using (Maybe; just)
open import Data.Nat using (ℕ; suc; _+_; _⊔_)
open import Data.Product using (Σ-syntax; _,_)
open import Data.Sum using (inj₁; inj₂)
open import Data.Unit using (tt)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Once.Spec.Signature using (BTy; unit; void; int; float; ⟦_⟧ᵇ)
import Once.Spec.Signature as S    -- `S._*_`, `S._+_`: the types' product and sum (ℕ's `_+_` is open), as in Spec.Boundary
open import Once.Spec.Word using (Carrier)
open import Once.Spec.Float.Dyadic using (FloatFormat)
open import Once.Spec.Float.Encoding using (encode)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.Spec.Boundary using (readAt)

-- a base type's size in words: static
words : BTy → ℕ
words unit    = 0
words void    = 0
words int     = 1
words float   = 1
words (a S.* b) = words a + words b
words (a S.+ b) = suc (words a ⊔ words b)

-- the value `v` of `b` occupies the words `ws`, lowest address first
data Layout (F : FloatFormat) : (b : BTy) → ⟦ b ⟧ᵇ → List Carrier → Set where
  l-unit  : Layout F unit tt []
  l-int   : ∀ {v} → Layout F int v (v ∷ [])
  l-float : ∀ {v} → Layout F float v (encode F v ∷ [])
  l-pair  : ∀ {a b x y ws vs} → Layout F a x ws → Layout F b y vs → Layout F (a S.* b) (x , y) (ws ++ vs)
  l-inl   : ∀ {a b x ws pad} → Layout F a x ws → length (ws ++ pad) ≡ words a ⊔ words b
          → Layout F (a S.+ b) (inj₁ x) (0 ∷ ws ++ pad)
  l-inr   : ∀ {a b y vs pad} → Layout F b y vs → length (vs ++ pad) ≡ words a ⊔ words b
          → Layout F (a S.+ b) (inj₂ y) (1 ∷ vs ++ pad)

-- reading words back as a value (padding ignored, a float by `Spec.Float.Encoding.decode`)
decodeᵇ : FloatFormat → (b : BTy) → List Carrier → Maybe ⟦ b ⟧ᵇ

-- laws (S1):
layout-length : ∀ {F b v ws} → Layout F b v ws → length ws ≡ words b
layout-total  : ∀ F (b : BTy) (v : ⟦ b ⟧ᵇ) → Σ[ ws ∈ List Carrier ] Layout F b v ws
layout-decode : ∀ tn {b v ws} → Layout (TargetNum.float-format tn) b (readAt tn b v) ws
              → decodeᵇ (TargetNum.float-format tn) b ws ≡ just (readAt tn b v)
```

`layout-total` needs a canonical padding. It uses zeros, which is what the image writes (D451's `writeZeros`).
`layout-decode` is the "functional backwards" law. It is stated at values read at the target, because Layout stores an
`Int` unnormalised.

### 4.2 `Once.Spec.ABI` (the square)

```agda
{-# OPTIONS --safe #-}
module Once.Spec.ABI where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ; _+_; _*_; _∸_; _≤_; _<_; _≤ᵇ_)
open import Data.Product using (Σ-syntax; _×_; _,_)
open import Relation.Binary.PropositionalEquality using (_≡_)
open import Relation.Nullary using (¬_)
open import Once.Spec.Signature using (BTy; ⟦_⟧ᵇ; NotEmpty; unit)
open import Once.Spec.Word using (Carrier)
open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open import Once.Spec.Boundary using (readAt)
open import Once.Spec.ABI.Layout using (Layout; words)

-- A MACHINE, as the boundary sees it: total registers and memory (a register always holds a word)
record Machine (Reg : Set) : Set₁ where
  field
    State   : Set
    reg     : State → Reg → Carrier
    load    : State → Carrier → Carrier       -- the word at a byte address
    Resumes : State → State → Set             -- s' continues after the call s is at
    Owned   : Carrier → Set                   -- the program's memory: its image and its region

-- A CONVENTION: where the words go, what the callee keeps, what it may use
record Convention (Reg : Set) : Set where
  field
    word-bytes  : ℕ
    arg dst ret : Reg
    sp          : Reg
    preserved   : List Reg                    -- callee-saved
    sp-kept     : sp ∈ preserved
    stack-words : ℕ                           -- the callee's window below the pre-call sp
    sp-align    : ℕ

CalleeSaved : ∀ {Reg} → Convention Reg → Reg → Set
CalleeSaved κ r = r ∈ Convention.preserved κ

module Call {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) where
  open Machine M
  open Convention κ

  F = TargetNum.float-format tn

  -- the words ws, from the address a up
  data WordsAt (s : State) : Carrier → List Carrier → Set where
    []  : ∀ {a} → WordsAt s a []
    _∷_ : ∀ {a w ws} → load s a ≡ w → WordsAt s (a + word-bytes) ws → WordsAt s a (w ∷ ws)

  -- PLACEMENT, by the number of words only (§2.3)
  data ArgAt (s : State) : List Carrier → Set where
    a-none : ArgAt s []
    a-one  : ∀ {w} → reg s arg ≡ w → ArgAt s (w ∷ [])
    a-many : ∀ {w₁ w₂ ws} → WordsAt s (reg s arg) (w₁ ∷ w₂ ∷ ws) → ArgAt s (w₁ ∷ w₂ ∷ ws)

  data AnsAt (s s' : State) : List Carrier → Set where      -- dst is read in the PRE-state
    r-none : AnsAt s s' []
    r-one  : ∀ {w} → reg s' ret ≡ w → AnsAt s s' (w ∷ [])
    r-many : ∀ {w₁ w₂ ws} → WordsAt s' (reg s dst) (w₁ ∷ w₂ ∷ ws) → AnsAt s s' (w₁ ∷ w₂ ∷ ws)

  -- THE ENCODINGS (assemblies over states, §2.4)
  _⊩ᵃ_∋_ : State → (b : BTy) → ⟦ b ⟧ᵇ → Set
  s ⊩ᵃ b ∋ v = Σ[ ws ∈ List Carrier ] (Layout F b v ws × ArgAt s ws)

  _⨾_⊩ʳ_∋_ : State → State → (b : BTy) → ⟦ b ⟧ᵇ → Set
  s ⨾ s' ⊩ʳ b ∋ v = Σ[ ws ∈ List Carrier ] (Layout F b v ws × AnsAt s s' ws)

  -- WINDOWS: a base address and a number of words
  Window : Set
  Window = Carrier × ℕ

  _∈ʷ_ : Carrier → Window → Set
  x ∈ʷ (base , n) = base ≤ x × x < base + n * word-bytes

  -- a value's words in memory: those it has, when it has ≥ 2 (else none)
  memWords : BTy → ℕ
  memWords b = if 2 ≤ᵇ words b then words b else 0

  stack-window : State → Window
  stack-window s = (reg s sp ∸ stack-words * word-bytes , stack-words)

  arg-window : BTy → State → Window
  arg-window a s = (reg s arg , memWords a)

  dst-window : BTy → State → Window
  dst-window b s = (reg s dst , memWords b)

  -- WHAT THE CALLER GIVES, at the call (argument type a, answer type b)
  record Asks (a b : BTy) (s : State) (v : ⟦ a ⟧ᵇ) : Set where
    field
      argument  : s ⊩ᵃ a ∋ v
      aligned   : Σ[ k ∈ ℕ ] reg s sp ≡ k * sp-align
      stack-own : ∀ {x} → x ∈ʷ stack-window s → Owned x
      dst-own   : ∀ {x} → x ∈ʷ dst-window b s → Owned x
      dst-apart : ∀ {x} → x ∈ʷ dst-window b s → ¬ (x ∈ʷ arg-window a s) × ¬ (x ∈ʷ stack-window s)

  -- WHAT THE CALLEE KEEPS (§2.6)
  record Frame (b : BTy) (s s' : State) : Set where
    field
      resumes : Resumes s s'
      regs    : ∀ r → r ∈ preserved → reg s' r ≡ reg s r
      memory  : ∀ x → Owned x → ¬ (x ∈ʷ stack-window s) → ¬ (x ∈ʷ dst-window b s) → load s' x ≡ load s x

  -- A CALLEE: from the call to its return (`just`), or the end of the run (`nothing`)
  Callee : Set
  Callee = State → Maybe State

  -- THE SQUARE (§2.5)
  data Post (b : BTy) (s : State) (f : NotEmpty b → ⟦ b ⟧ᵇ) : Maybe State → Set where
    returns : ∀ {s'} (p : NotEmpty b) → s ⨾ s' ⊩ʳ b ∋ readAt tn b (f p) → Frame b s s' → Post b s f (just s')
    halts   : ¬ NotEmpty b → Post b s f nothing

  Realises : (a b : BTy) → (⟦ a ⟧ᵇ → NotEmpty b → ⟦ b ⟧ᵇ) → Callee → Set
  Realises a b f c = ∀ s v → Asks a b s v → Post b s (f v) (c s)

  -- THE OBSERVATION of an argument (D383): the machine reads it, and the callee does not choose it
  decode-arg : State → (a : BTy) → Maybe ⟦ a ⟧ᵇ
  -- law (S1):
  decode-asks : ∀ {a v s} → s ⊩ᵃ a ∋ readAt tn a v → decode-arg s a ≡ just (readAt tn a v)
```

`decode-arg` reads `memWords a` words at `reg s arg`, or the register, or nothing. It is total because `load` and `reg`
are total. The laws `unit-terminal : ∀ s → s ⊩ᵃ unit ∋ tt` and `void-initial : ∀ s s' v → ¬ (s ⨾ s' ⊩ʳ void ∋ v)` are
one line each, and they are stated so a reader sees §2.4.

### 4.3 `Once.Spec.ABI.Conform` (an interpretation's machine half, per target)

```agda
{-# OPTIONS --safe #-}
open import Once.Spec.Signature using (Signature)
module Once.Spec.ABI.Conform (Σ : Signature) where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.Spec.Signature using (Op; module Op; arg; argAt; _∶_; value; constant; unit)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Observation Σ using (History; Interp; module Interp; World; module World; Model; module Model)
open import Once.Spec.ABI using (Machine; Convention; module Call)

module _ {Reg : Set} (M : Machine Reg) (κ : Convention Reg) (tn : TargetNum) where
  open Call M κ tn

  -- one callee per declaration: an operation's answers depend on the history, a value's do not
  record Callees : Set where
    field
      op    : History → Op Σ → Callee
      fun   : ∀ {c a q b} → (c ∶ value a q b) ∈ Σ → Callee
      const : ∀ {c b} → (c ∶ constant b) ∈ Σ → Callee

  -- THE OBLIGATION: every callee realises its declaration's meaning in I
  record Conforms (I : Interp) (cs : Callees) : Set where
    field
      ops    : ∀ h (o : Op Σ) →
               Realises (arg o) (Op.ans o) (λ v p → World.answer (Interp.world I) o h v p) (Callees.op cs h o)
      funs   : ∀ {c a q b} (d : (c ∶ value a q b) ∈ Σ) →
               Realises (argAt q a) b (λ v _ → Model.valueᵐ (Interp.model I) d v) (Callees.fun cs d)
      consts : ∀ {c b} (d : (c ∶ constant b) ∈ Σ) →
               Realises unit b (λ _ _ → Model.constantᵐ (Interp.model I) d) (Callees.const cs d)
```

### 4.4 `Once.Spec.ABI.Targets` (the three instances)

```agda
{-# OPTIONS --safe #-}
module Once.Spec.ABI.Targets where

open import Data.List using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Relation.Binary.PropositionalEquality using (refl)
open import Once.Spec.ABI using (Convention)

data X86-64 : Set where
  rax rbx rcx rdx rsi rdi rbp rsp r8 r9 r10 r11 r12 r13 r14 r15 : X86-64
data I386 : Set where
  eax ebx ecx edx esi edi ebp esp : I386
data RV64 : Set where
  zero ra sp gp tp t0 t1 t2 t3 t4 t5 t6 s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
    a0 a1 a2 a3 a4 a5 a6 a7 : RV64

sysv-x86-64 : Convention X86-64     -- System V AMD64
sysv-x86-64 = record
  { word-bytes = 8 ; arg = rdi ; dst = rsi ; ret = rax ; sp = rsp
  ; preserved = rbx ∷ rbp ∷ r12 ∷ r13 ∷ r14 ∷ r15 ∷ rsp ∷ []
  ; sp-kept = there (there (there (there (there (there (here refl))))))
  ; stack-words = 64 ; sp-align = 16 }

fastcall-i386 : Convention I386     -- i386 System V, fastcall: the first two words in ecx, edx
fastcall-i386 = record
  { word-bytes = 4 ; arg = ecx ; dst = edx ; ret = eax ; sp = esp
  ; preserved = ebx ∷ esi ∷ edi ∷ ebp ∷ esp ∷ []
  ; sp-kept = there (there (there (there (here refl))))
  ; stack-words = 64 ; sp-align = 16 }

lp64-riscv64 : Convention RV64      -- RISC-V LP64 (no FP state in the model: fs0–fs11 join `preserved` with it)
lp64-riscv64 = record
  { word-bytes = 8 ; arg = a0 ; dst = a1 ; ret = a0 ; sp = sp
  ; preserved = sp ∷ gp ∷ tp ∷ s0 ∷ s1 ∷ s2 ∷ s3 ∷ s4 ∷ s5 ∷ s6 ∷ s7 ∷ s8 ∷ s9 ∷ s10 ∷ s11 ∷ []
  ; sp-kept = here refl
  ; stack-words = 64 ; sp-align = 16 }
```

The CPU models (`Target/<arch>/PhysReg.Reg`) have *subsets* of these registers. riscv64 has no `s0`, `s5`–`s11`, `gp`,
`tp`, `t5`, `t6`, and the G3 design costs that widening. S2 gives each model a map `toSpec : PhysReg.Reg → <Target>`.
The model's `Machine` (`reg s r` for `r` a Spec name) reads registers the model lacks as a fixed word (0). This is
sound: the compiler never writes them, and the convention only asks to *preserve* them, which a fixed value does
trivially.

---

## 5. Each S0 finding, resolved

| S0 finding (plan 0.111 §6) | Under the ABI | Where it is fixed |
|---|---|---|
| riscv64 argument `t0` (model) vs `a0` (Linux stubs) | `arg = a0` | Emitter: put the argument in `a0` at `call-sym` (the slot path already does). Stubs: `Test/Emit.riscv64` and every seL4 riscv64 stub read `a0`, not `t0` (S2). |
| 3-tuple stubs read nested (x86-64, riscv64) | D1: flat | `Syscalls.<arch>` tuple stubs read `0,8,16(arg)` ×3 arches (S2). |
| Structured answers: `ret-call` writes a register, the stub writes memory | D4: `dst` window, return register unspecified | Model: S3. Stubs: seL4 IPC/`getUntyped` read the buffer from `rsi`/`edx`/`a1` instead of `rax`/`eax`/`a0` (S2). |
| Caller-saved registers clobbered (all arches; riscv64 `t0` = `Input1`) | D6: unspecified | Model: S3 (the callee chooses them). Proofs: no `in1-eq`/`ecx`/`t0` after a call (S4). |
| Callee-saved: riscv64 `raise` writes `s0` | D6: `s0` preserved | Stub fix (S2). |
| Stack room 5 words vs measured 4–34 | D5: 64 words | `sigop-call-words` → `stack-words κ` (S2). Each stub's depth is checked ≤ 64 (S2 gate). |
| Alignment by luck | D7: 16 | Frames containing an external call round to 16 (S2, codegen). |
| Flags kept (x86-32) | unspecified | S3. Proofs that read a flag after a call go red, and the lowering never does. |
| Entry layout by luck; `Owned` | `Owned` = image ∪ region | Platform contract and runtime verification (plan 0.111 §5); `Owned` is its one interface. |
| `Math/{Int,Float}.riscv64`, six `.x86_64` files do not assemble | D2 (`Math/Int.riscv64` reads `a0, a1` by value: C struct style) | Rewrite to the convention (S2), and add them to the assemble gate. |

---

## 6. The steps that follow

**S1: the modules above.** Write §4's four modules, prove the laws (`layout-length`, `layout-total`, `layout-decode`,
`decode-asks`, `unit-terminal`, `void-initial`), delete D382's `PCS`/`Loc`/`argument`/`answer`, and import the modules
in `Once.Spec`. Write D767 into the log. No consumer exists yet, so the cone is the Spec.

**S2: `Implementation` gains its machine half.** The instance's `Implementation S` (in `Once.Compiler`) becomes

```agda
record Implementation (S : ISig) : Set where
  field
    meaning   : Contract.Impl S                                       -- the semantic half, as today
    callees   : (a : Arch) → ABI.Conform.Callees (sigΣ S) (machine a) (conv a) (tn a)
    conforms  : (a : Arch) → ABI.Conform.Conforms (sigΣ S) (machine a) (conv a) (tn a)
                               (interp-of meaning) (callees a)
```

Here `interp-of` is the existing bridge from `Contract.Impl` to `Spec.Observation.Interp` (`Adequacy/SpecInterp`), and
`sigΣ` the signature bridge. S2 also does the following:

- Each CPU model instantiates `Machine` with `toSpec`, `Resumes` = pc after the call and not halted, and `Owned` =
  image ∪ region from the runtime parameters.
- Emitter at `call-sym`, by D2/D4: argument in `arg`, destination in `dst`. One `mv a0,t0` on riscv64, and the
  `Output`→`dst` move for buffered answers. A one-word compound is passed by value (D447 amended). The answer slots
  are kept apart from the argument's (D451 amended). Frames round to 16 (D7). The room check uses `stack-words`.
- Stubs, ×3 arches: flat tuples, `dst` register, riscv64 `a0`, `raise`, the files that do not assemble.
- **Gates:** `--vcode` and slot exit tests on all three arches. A stub sweep (the S0 tools) shows every stub within
  64 words, preserving its set, and reading `arg`/`dst`. Codegen freeze diff for the merge approval.

The riscv64 `a0` change lands **first** in S2: it is what unblocks trusting any riscv64 `--vcode` result.

**S3: `ret-call` reads the ABI.** `RunTraceMachine.RunMachine` already takes `ret-call` as a parameter. Each arch's
`exec` passes the implementation's callee for the called symbol's declaration instead of `ret-with`. Because
`CorrectCompiler` is `∀ I`, the proof sees only what `Conforms` grants: the answer at the answer place, the frame, and
nothing else. Caller-saved registers, flags and the two windows become whatever the callee chose. This is the "any state
the ABI permits" of plan 0.111 §2.3, with no nondeterminism in the CPU model.

Expected red, by S0:

- the 5-word room;
- `in1-eq` after a call (x86-32 `ecx`, riscv64 `t0`);
- any use of `Output` = 0 after a `Unit` op (D074 says a Unit has no residence, so the *proof* is fixed);
- flags after a call on x86-32.

Each red is either an emitter fix or a proof that used a fact it must not.

**S4: `external-sigop-contract` becomes a theorem, ×3, by D080's split.**

- (a) `env sym ≡ nothing` is internal: the symbol is not an arith block (`ArithTable`, D262).
- (b) The event is the abstract one. The model's observation at a call is defined as `eventOf o (decode-arg s (arg o))`.
  The emitter's lemma `call-site-asks : CompiledCorr … → Asks (arg o) (ans o) s v` (with `v` the correspondence's
  abstract argument) and `decode-asks` give it.
- (c) `CompiledCorr` after the call is proved from `Post.returns`: the answer encoded at the answer place, and `Frame`.
  It also uses the compiler's own invariant at an external `call-sym` that every live value is in a preserved register
  or in `Owned` memory outside both windows (G3's volatile clear, §3.2–3.3.1 of `docs/design/g3/design.md`).

After S4, `ev-<arch>` and `call-at-<arch>` keep only the **symbol ↦ declaration** naming, read from the symbol table
and the CLI's rename. Plan 0.163's structured symbols make that a theorem.

**S5: gate and regression probes.** The apex and backstop, extraction, `cabal test`, and exit tests ×3. These probes
must turn the apex red:

- an x86-64 emitter keeping a value in `rdi`/`r8` across a call;
- an x86-32 model callee clobbering `edx`;
- a riscv64 emitter passing in `t0` only;
- the frontier inside the stack window at a call.

Plus a structured-answer conformance test, and the A3 runtime test carried over from plan 0.113 D.

---

## 7. What stays trusted

After S4, the apex `CorrectCompiler` rests on three things:

- **The CPU semantics** of each target. With the encoder (after the merge, `docs/design/encoder.md`) this includes the
  instruction encoding, so `decode-`, `assemble-` and `as-faithful-<arch>` stop being trusted.
- **The platform contract**, accepted (the user, 2026-12-10: "outside main"). It has three parts:
  - the entry state: `pc` at the entry, `sp` in the stack region, the image loaded, `.bss` zeroed (plan 0.110 for the
    registers);
  - what `syscall`/`ecall`/`int 0x80` do to registers and memory and what they make observable;
  - the placement of the image and region, which `Owned` names.
- **The logic**: Agda's kernel, plus `funext` where it is still listed.

The interpretations' `Conforms` are **hypotheses of the apex, not trust in it** (∀ I). They become trust only when a
concrete interpretation is linked. Even then, D061 says each one is discharged per (operation × target), by proof from
the CPU semantics of the stub's code plus the platform's syscall contract. A Linux stub's `Realises` is exactly that
proof. The remaining naming step (symbol ↦ declaration) goes with plan 0.163.

---

## 8. For the user's review at merge

1. **D2 amends D382** (C struct-by-value per class). It becomes the word convention, with by-reference for ≥ 2 words
   and C-callable prototypes. D382's goal is kept, and its class rules become an adapter (§2.7). If D382 as written is
   preferred, §4.2 changes only in `ArgAt`/`AnsAt`. The square, the frame and the S3/S4 route are unchanged, but the
   CPU models then need FP registers (and x87 `st0` on i386).
2. **D2 amends D447**: by word count, not by base kind. A one-word compound such as `Bool` goes in the register.
3. **D4 amends D451**:
   - the buffer is in its own register (`dst`), not the return register on entry;
   - the answer's window is disjoint from the argument's;
   - the return register is unspecified after a buffered answer.
4. **D5**: 64 words is a uniform per-target allowance. Per-operation grades are deferred.
5. **D7**: 16-byte alignment is a codegen change (frame rounding), approved with the freeze diff.
6. **D11**: register names in the Spec (`Targets`) and a `toSpec` map per CPU model. riscv64 registers the model lacks
   read as a fixed word.

Risks: S3's red is expected to be wide (every `ret-call` user ×3 arches), and G3's checker and volatile clear (§3.3.1
there) are the matching emitter-side invariant. Do 0.111 S2–S4 before G3's implementation, which is already the order
in HANDOFF.

---

## 9. D767, draft for the log

> **D767: `Once.Spec.ABI`: AN EXTERNAL CALL IS A REALISABILITY SQUARE (plan 0.111 S1) (2026-12-10).**
> **Proposed** (keep-going; the user approves the Spec patch at merge with the codegen).
> **Decision:**
> - The Spec states, for any machine and convention, when a callee realises a declaration's meaning. A value's
>   encoding is `Placement ∘ Layout`, with the layout flat (strict monoidal, D381). For an operation or a value
>   function `f`, from any state where the caller asks at `v`, the callee either returns with `readAt (f v)` at the
>   answer place, keeping the frame (callee-saved registers, `sp`, `Owned` memory outside the stack and destination
>   windows), or halts exactly when the answer type is empty.
> - The event is the call, read by `decode-arg` (D383). Placement is by word count: 0 nothing, 1 the register, ≥ 2 by
>   reference, answers into `dst`. The conventions are SysV x86-64 (`rdi`/`rsi`/`rax`), fastcall i386
>   (`ecx`/`edx`/`eax`) and LP64 riscv64 (`a0`/`a1`/`a0`), each with a 64-word stack window, 16-byte alignment and the
>   platform's callee-saved set.
> - `Implementation` gains `Callees` + `Conforms` per arch (S2). The model's external step is the implementation's
>   callee (S3). `external-sigop-contract` becomes a theorem (S4).
>
> **Amends:** D382 (classes replaced by the word convention; C struct-by-value through adapters), D447 (word count,
> not base kind), D451 (`dst` register, disjoint windows).
>
> **Why:** see `docs/design/abi/design.md` §2–§3.
