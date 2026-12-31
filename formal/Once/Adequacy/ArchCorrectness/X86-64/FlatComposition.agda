-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-64.FlatComposition
--
-- Plan 0.32 Phase D (composition, Stage 1): the BLOCK-OFFSET machinery
-- for the abstract↔x86 plus-simulation. Each abstract instruction lowers
-- to a contiguous x86 BLOCK (1 instr for most, 2 for alloc-heap, …), so
-- the x86 pc is NOT the flat pc — it is `blk-off prog (flat-pc)`, the sum
-- of block lengths before it. This module proves the load-bearing
-- `find-label` preservation: a jump that lands at flat index `j` lands at
-- x86 index `blk-off prog j` in the compiled program. (Injective encodings
-- + a non-lockstep simulation — see the plus-simulation design.)
--
-- Plan 0.65 G1b: ALL OF THAT IS NOW ARCH-GENERIC and lives in
-- `…FlatCore.{HeadView,FlatComposition}`. What is left here is what only an
-- ISA can say — which instructions are labels (`is-label?`), that the scan
-- steps past the ones that are not (`skip-law`) and decides on the ones that
-- are (`label-hit` / `label-miss`), and how THIS emitter lowers each abstract
-- instruction (`headView`, 39 clauses). The correspondence gets the theorems
-- back by instantiation.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.Adequacy.ArchCorrectness.X86-64.FlatComposition (FS : FrameSemantics) where

open import Data.Nat.Base using (ℕ; zero; suc)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (just)
open import Data.List using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (Label; _≡ᵇᴸ_)
open import Once.Type using (fits-int; fits-float)
import Once.CCC.Target.X86-64.Semantics as X
import Once.CCC.Target.X86-64.Syntax as XS
open import Once.CCC.Target.X86-64.Syntax
  using (Program; mov; lea; add; sub; sbb; imul; imul3; imul1; sar; leax; leai; clr; jb-fwd2; je-fwd3; local-3; cqto; idiv; setcc; movzb; jcc; cmp; test; jmp; je; jne; call; call-sym; call-l; ret; push; pop; nop; ud2; syscall; jbe-fwd; local-1; jbe-fwd2; local-2; ja-sym; jae-sym; label; reg; imm; slots)
open import Once.Target.X86-64.PhysReg using (rsp; rax; rdx; rdi; r11)
open import Once.CCC.Target.X86-64.AbstractToX86 using (compile-abstract; compile-trace; room-code; sigop-code)
import Once.CCC.Target.X86-64.AbstractToX86
import Data.Nat
import Once.CCC.Target.X86-64.CodeGen.Primitives
open import Data.Bool.Base using (if_then_else_)
open import Once.CCC.Codegen.SigOpCall using (block-answer)
open import Once.SigOp.Info using (SigOpInfo; SigOpSem; Internal; External; sigop-owner)
open import Data.Sum using (_⊎_; inj₁; inj₂)

------------------------------------------------------------------------
-- WHICH INSTRUCTIONS ARE LABELS, and the three scan equations that follow.
-- One `refl` per constructor: the case split is what makes
-- `X.find-label-go`'s catch-all reduce, and it is the enumeration this module
-- used to carry inside `find-label-go-skip`. Same evidence; it now lives where
-- the constructors do, and the correspondence gets a three-line induction.
------------------------------------------------------------------------
is-label? : XS.Instr → Bool
is-label? (label _) = true
is-label? (mov _ _) = false
is-label? (lea _ _) = false
is-label? (add _ _) = false
is-label? (sub _ _) = false
is-label? (sbb _ _) = false
is-label? (imul _ _) = false
is-label? (imul3 _ _ _) = false
is-label? (imul1 _) = false
is-label? (sar _ _) = false
is-label? (leax _ _ _ _ _) = false
is-label? (leai _ _ _) = false
is-label? (clr _) = false
is-label? jb-fwd2 = false
is-label? je-fwd3 = false
is-label? local-3 = false
is-label? cqto = false
is-label? (idiv _) = false
is-label? (setcc _ _) = false
is-label? (movzb _ _) = false
is-label? (jcc _ _) = false
is-label? (ja-sym _) = false
is-label? (jae-sym _) = false
is-label? (cmp _ _) = false
is-label? (test _ _) = false
is-label? (jmp _) = false
is-label? (je _) = false
is-label? (jne _) = false
is-label? (call _) = false
is-label? (call-sym _) = false
is-label? (call-l _) = false
is-label? ret = false
is-label? (push _) = false
is-label? (pop _) = false
is-label? nop = false
is-label? ud2 = false
is-label? syscall = false
is-label? jbe-fwd = false
is-label? local-1 = false
is-label? jbe-fwd2 = false
is-label? local-2 = false

-- The scan steps past a non-label. One `refl` per constructor: the case split
-- is what makes `X.find-label-go`'s catch-all reduce.
skip-law : ∀ (t : Label) (i : XS.Instr) (rest : Program) (xi : ℕ)
         → is-label? i ≡ false
         → X.find-label-go t (i ∷ rest) xi ≡ X.find-label-go t rest (suc xi)
skip-law t (label _) rest xi ()
skip-law t (mov _ _) rest xi _ = refl
skip-law t (lea _ _) rest xi _ = refl
skip-law t (add _ _) rest xi _ = refl
skip-law t (sub _ _) rest xi _ = refl
skip-law t (sbb _ _) rest xi _ = refl
skip-law t (imul _ _) rest xi _ = refl
skip-law t (imul3 _ _ _) rest xi _ = refl
skip-law t (imul1 _) rest xi _ = refl
skip-law t (sar _ _) rest xi _ = refl
skip-law t (leax _ _ _ _ _) rest xi _ = refl
skip-law t (leai _ _ _) rest xi _ = refl
skip-law t (clr _) rest xi _ = refl
skip-law t jb-fwd2 rest xi _ = refl
skip-law t je-fwd3 rest xi _ = refl
skip-law t local-3 rest xi _ = refl
skip-law t cqto rest xi _ = refl
skip-law t (idiv _) rest xi _ = refl
skip-law t (setcc _ _) rest xi _ = refl
skip-law t (movzb _ _) rest xi _ = refl
skip-law t (jcc _ _) rest xi _ = refl
skip-law t (ja-sym _) rest xi _ = refl
skip-law t (jae-sym _) rest xi _ = refl
skip-law t (cmp _ _) rest xi _ = refl
skip-law t (test _ _) rest xi _ = refl
skip-law t (jmp _) rest xi _ = refl
skip-law t (je _) rest xi _ = refl
skip-law t (jne _) rest xi _ = refl
skip-law t (call _) rest xi _ = refl
skip-law t (call-sym _) rest xi _ = refl
skip-law t (call-l _) rest xi _ = refl
skip-law t ret rest xi _ = refl
skip-law t (push _) rest xi _ = refl
skip-law t (pop _) rest xi _ = refl
skip-law t nop rest xi _ = refl
skip-law t ud2 rest xi _ = refl
skip-law t syscall rest xi _ = refl
skip-law t jbe-fwd rest xi _ = refl
skip-law t local-1 rest xi _ = refl
skip-law t jbe-fwd2 rest xi _ = refl
skip-law t local-2 rest xi _ = refl

-- The scan DECIDES on a label instruction, by `_≡ᵇᴸ_`. (`label-miss`
-- subsumes what Plan 0.63 called `find-label-go-skip-other`: a `thunk` label
-- against a `once` target, where the `false` is `_≡ᵇᴸ_`'s catch-all.)
label-hit : ∀ (ℓ t : Label) (rest : Program) (xi : ℕ)
          → (ℓ ≡ᵇᴸ t) ≡ true
          → X.find-label-go t (label ℓ ∷ rest) xi ≡ just xi
label-hit ℓ t rest xi eq rewrite eq = refl

label-miss : ∀ (ℓ t : Label) (rest : Program) (xi : ℕ)
           → (ℓ ≡ᵇᴸ t) ≡ false
           → X.find-label-go t (label ℓ ∷ rest) xi ≡ X.find-label-go t rest (suc xi)
label-miss ℓ t rest xi eq rewrite eq = refl

-- `has-label` and the `HeadView` datatype are generic; only the 39-clause
-- `headView` below is about this emitter.
import Once.Adequacy.ArchCorrectness.FlatCore.HeadView
module HeadView′ = Once.Adequacy.ArchCorrectness.FlatCore.HeadView
       FS XS.Instr compile-abstract is-label? label
  using (HeadView; has-label; hv-clabel; hv-otherlabel; hv-plain; no-label-all)
open HeadView′
import Once.CCC.Target.X86-64.RegSigop as RSig
open import Once.Arith.Machine.TwoAddr using (module TwoAddr)
import Data.Unit
import Data.List.Relation.Unary.All
import Once.Arith.Machine.ReciprocalEach

-- plan 0.111 S2.4 (D769): a SigOp's call, after the move when external: no label
sigop-no-label : ∀ {A B} {σ : SigOpSem A B} (w : Internal σ ⊎ External σ) d sym
               → has-label (sigop-code w d sym) ≡ false
sigop-no-label (inj₁ _) d     sym = refl
sigop-no-label (inj₂ _) true  sym = refl
sigop-no-label (inj₂ _) false sym = refl

-- a chain's instructions are no labels (`TwoAddr.Only`, the divide's `ReciprocalEach`)
private
  NL : XS.Instr → Set
  NL i = is-label? i ≡ false

  mul-nl : ∀ d a n → NL (RSig.mulN d a n)
  mul-nl d a n = go (RSig.scaled n)
    where
      go : ∀ c → NL (if c then RSig.scaleN3 d a n 0 else imul3 d a n)
      go true  = refl
      go false = refl

  div-nl : Once.Arith.Machine.ReciprocalEach.Each RSig.div-arch NL
  div-nl = record { mr = λ _ _ → refl ; mn = λ _ _ → refl ; mh = λ _ → refl ; sb = λ _ _ → refl ; ad = λ _ _ _ → refl ; sr = λ _ _ → refl ; ml = mul-nl }

  chain-nl : TwoAddr.Each RSig.arch (λ _ → Data.Unit.⊤) NL
  chain-nl = record
    { qr = λ _ → Data.Unit.tt ; qi = λ _ → Data.Unit.tt
    ; pm = λ _ _ _ _ → refl ; pa = λ _ _ _ _ → refl ; ps = λ _ _ _ _ → refl ; pml = λ _ _ _ → refl
    ; par = λ _ _ _ → refl ; pan = λ _ _ _ → refl ; pmn = mul-nl ; psc = λ _ _ _ _ → refl ; prk = λ _ _ _ _ → refl ; pt = refl
    ; pdv = Once.Arith.Machine.ReciprocalEach.Only.divide-all RSig.div-arch NL div-nl
    ; pcm = λ _ _ _ _ → refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[] }

reg-op-no-label : ∀ (op : RegOp) → has-label (compile-abstract (instr-reg-op op)) ≡ false
reg-op-no-label out-nz = refl
reg-op-no-label out-z = refl
reg-op-no-label (r-dead _) = refl
reg-op-no-label (r-bit _) = refl
-- D636: the two-address chain: movs, adds, subs, imuls (D762), the divide's and the compare's sequences, the trap — no label
reg-op-no-label (r-sigop si as d) =
  no-label-all _ (TwoAddr.Only.rsigop-all RSig.arch chain-nl si _ _
    (Data.List.Relation.Unary.All.universal (λ _ → Data.Unit.tt) _))


-- D488 (a3): a check's two parts have no label
-- (D491: the region's part and the limit's first, when there are stack words)
room-no-label : ∀ h k → has-label (room-code h k) ≡ false
room-no-label zero    zero    = refl
room-no-label zero    (suc _) = refl
room-no-label (suc _) zero    = refl
room-no-label (suc _) (suc _) = refl

-- (an empty frame's adjustment is no instruction)
sp-sub : ∀ n → has-label (Once.CCC.Target.X86-64.AbstractToX86.spAdj (λ k → sub (reg rsp) (imm k)) n) ≡ false
sp-sub zero    = refl
sp-sub (suc n) = refl

sp-ret : ∀ n → has-label (Once.CCC.Target.X86-64.AbstractToX86.spAdj (λ k → add (reg rsp) (imm k)) n ++ ret ∷ []) ≡ false
sp-ret zero    = refl
sp-ret (suc n) = refl

list-no-label : ∀ k → has-label (compile-abstract (instr-list k)) ≡ false
list-no-label (l-take _ _)  = refl
list-no-label (l-give _ _)  = refl
list-no-label (l-bump _ _)  = refl
list-no-label (l-bumpt _ _) = refl
list-no-label l-fits        = refl
list-no-label (l-room _)    = refl
list-no-label (l-link r h)  = ln (h Data.Nat.≡ᵇ Once.CCC.Target.X86-64.AbstractToX86.head-reg-word)
  where -- (D813: the head's word a register or the record's, one move or two, no label)
        ln : ∀ b → has-label (Once.CCC.Target.X86-64.AbstractToX86.linkCode (Once.CCC.Target.X86-64.AbstractToX86.recOf b h) (Once.CCC.Target.X86-64.AbstractToX86.place-of (p-at r free-link))) ≡ false
        ln true  = refl
        ln false = refl
list-no-label (l-next r h)  = ln (h Data.Nat.≡ᵇ Once.CCC.Target.X86-64.AbstractToX86.head-reg-word)
  where ln : ∀ b → has-label (Once.CCC.Target.X86-64.AbstractToX86.nextCode (Once.CCC.Target.X86-64.AbstractToX86.place-of (p-at r free-link)) (Once.CCC.Target.X86-64.AbstractToX86.recOf b h)) ≡ false
        ln true  = refl
        ln false = refl

-- (D812: an integer literal is one instruction, `clr` at the word 0, else `mov`: no label either way)
const-no-label : ∀ n d → has-label (compile-abstract (instr-load (s-const fits-int n) d)) ≡ false
const-no-label n d = cw (Once.CCC.Target.X86-64.CodeGen.Primitives.IntW.fromℤ n Data.Nat.≡ᵇ 0)
  where cw : ∀ b → has-label ((if b then clr (Once.CCC.Target.X86-64.AbstractToX86.reg-for d)
                                else mov (reg (Once.CCC.Target.X86-64.AbstractToX86.reg-for d)) (imm (Once.CCC.Target.X86-64.CodeGen.Primitives.IntW.fromℤ n))) ∷ []) ≡ false
        cw true  = refl
        cw false = refl

headView : ∀ (i : AbstractInstr) → HeadView i
headView (instr-load (s-reg _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-slot _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-at _ _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-rec _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-addr-slot _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-addr-at _ _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-tag _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-const fits-int n) d) = hv-plain (const-no-label n d) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-const fits-float _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-code _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-store _ (p-slot _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-store _ (p-at _ _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-store _ (p-rec _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView instr-call-closure = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView instr-save-closure-reg = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-free-heap _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-room q) = hv-plain (room-no-label (Room.room-h q) (Room.room-s q)) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-alloc-heap ar _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-sigop si) = hv-plain (sigop-no-label (sigop-owner (SigOpInfo.sem si)) (block-answer (SigOpInfo.conB si)) _) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-reg-op op) = hv-plain (reg-op-no-label op) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-label m)) = hv-clabel m refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-call-fn f)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-start b rsv)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl c-leave) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-entry m b)) =
  hv-otherlabel m (Once.CCC.Target.X86-64.AbstractToX86.spAdj (λ n → sub (reg rsp) (imm n)) (slots b)) refl (sp-sub (slots b))
                (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-ret b)) = hv-plain (sp-ret (slots b)) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-jmp m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-tag-zero m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
-- D629: a register's test and its branch; D633: the chain free (spliced before lowering: no code)
headView (instr-ctrl (c-branch-reg (cd-tag r) true m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-reg (cd-tag r) false m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-reg (cd-zf r) true m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-reg (cd-zf r) false m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
-- (plan 0.165 C1) the compare-and-branch: `cmp; jcc`
headView (instr-ctrl (c-branch-reg (cd-cmp o r x) z m)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-free-chain _ _ _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
-- (plan 0.159) the push and the pop, a branch on a cell's word, a list's cells taken and given
headView (instr-ctrl (c-branch-reg (cd-mem _ _) true _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-branch-reg (cd-mem _ _) false _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-push _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-pop _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-push-at _ _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-keep _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-call-top _)) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-list k) = hv-plain (list-no-label k) (λ _ _ _ → refl) (λ _ _ _ → refl)

------------------------------------------------------------------------
-- …and that is the whole arch-specific surface. The block-offset machinery,
-- the two scan-preservation theorems and their negative direction, and the
-- `fetch-block-*` family all come back by instantiating the core.
--
-- Note what x86-64 discharges with `refl`: `compile-trace`'s two defining
-- equations, all three `fetch` equations, and the empty scan. That every one
-- of them is `refl` is the evidence that the parameterisation is over facts
-- the three arches genuinely share, rather than over x86-64's shape.
------------------------------------------------------------------------
import Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition
module FlatComposition = Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition FS XS.Instr
       compile-abstract compile-trace refl (λ _ _ → refl)
       X.fetch (λ _ → refl) (λ _ _ → refl) (λ _ _ _ → refl)
       is-label? label X.find-label-go (λ _ _ → refl) skip-law
       label-hit label-miss headView
  using (blk-len; blk-off; blk-off-suc; fetch-block-2nd; fetch-block-3rd; fetch-block-head
        ; fetch-block-nth; find-label-corr; find-label-none-corr; find-thunk-corr)
