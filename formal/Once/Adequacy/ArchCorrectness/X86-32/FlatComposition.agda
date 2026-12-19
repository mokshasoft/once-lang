-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.X86-32.FlatComposition
--
-- Plan 0.66 X2, x86-32's copy of x86-64's arch-specific composition surface.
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

module Once.Adequacy.ArchCorrectness.X86-32.FlatComposition (FS : FrameSemantics) where

open import Data.Nat.Base using (ℕ; zero; suc; _+_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (just)
open import Data.List using ([]; _∷_; _++_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)

open import Once.CCC.Machine.SMCore
open import Once.CCC.Label using (Label; _≡ᵇᴸ_)
open import Once.Type using (fits-int; fits-float)
import Once.CCC.Target.X86-32.Semantics as X
import Once.CCC.Target.X86-32.Syntax as XS
open import Once.CCC.Target.X86-32.Syntax
  using (Program; mov; lea; add; sub; sbb; imul; cltd; idiv; setcc; movzb; jcc; cmp; test; jmp; je; jne; call; call-sym; call-l; ret; push; pop; nop; ud2; jbe-fwd; local-1; jbe-fwd2; local-2; label; mov-code; jmp-l; reg; imm; slots)
open import Once.Target.X86-32.PhysReg using (esp)
open import Once.CCC.Target.X86-32.AbstractToX86-32 using (compile-abstract; compile-trace; fits-or-out; room-code; room-fits?; start-tail; part; heap-room; heap-code; room-code′; lower-pick; lower-room-c; sigop-code)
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
is-label? cltd = false
is-label? (idiv _) = false
is-label? (setcc _ _) = false
is-label? (movzb _ _) = false
is-label? (jcc _ _) = false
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
is-label? (mov-code _ _) = false
is-label? (jmp-l _) = false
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
skip-law t cltd rest xi _ = refl
skip-law t (idiv _) rest xi _ = refl
skip-law t (setcc _ _) rest xi _ = refl
skip-law t (movzb _ _) rest xi _ = refl
skip-law t (jcc _ _) rest xi _ = refl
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
skip-law t (mov-code _ _) rest xi _ = refl
skip-law t (jmp-l _) rest xi _ = refl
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
import Once.CCC.Target.X86-32.RegSigop as RSig
open import Once.Arith.Machine.TwoAddr using (module TwoAddr)
import Data.Unit
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
import Once.Target.X86-32.PhysReg

-- plan 0.111 S2.4 (D769): a SigOp's call, after the move when external: no label
sigop-no-label : ∀ {A B} {σ : SigOpSem A B} (w : Internal σ ⊎ External σ) d sym
               → has-label (sigop-code w d sym) ≡ false
sigop-no-label (inj₁ _) d     sym = refl
sigop-no-label (inj₂ _) true  sym = refl
sigop-no-label (inj₂ _) false sym = refl

-- (plan 0.165) the divide's and the compare's sequences: moves, `cltd`, `idiv`, `cmp`, `setcc`, `movzb`
private
  NL : XS.Instr → Set
  NL i = is-label? i ≡ false

  mv-by : ∀ c a b → Data.List.Relation.Unary.All.All NL (if c then [] else mov (reg a) (reg b) ∷ [])
  mv-by true  a b = Data.List.Relation.Unary.All.[]
  mv-by false a b = refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]

  mvR-nl : ∀ a b → Data.List.Relation.Unary.All.All NL (RSig.mvR a b)
  mvR-nl a b = mv-by (RSig.eqR a b) a b

  div-nl : ∀ t n rem → Data.List.Relation.Unary.All.All NL (RSig.divI t n rem)
  div-nl t n rem =
    Data.List.Relation.Unary.All.Properties.++⁺ (mvR-nl Once.Target.X86-32.PhysReg.eax t)
      (refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷
        mvR-nl t (if rem then Once.Target.X86-32.PhysReg.edx else Once.Target.X86-32.PhysReg.eax))

  cmp-nl : ∀ o t b → Data.List.Relation.Unary.All.All NL (RSig.cmpI o t b)
  cmp-nl o t b = refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ refl Data.List.Relation.Unary.All.∷ Data.List.Relation.Unary.All.[]

reg-op-no-label : ∀ (op : RegOp) → has-label (compile-abstract (instr-reg-op op)) ≡ false
reg-op-no-label out-nz = refl
reg-op-no-label out-z = refl
reg-op-no-label (r-dead _) = refl
-- D636: the two-address chain: movs, adds, subs, imuls (D762), the divide's and the compare's sequences, the trap — no label
reg-op-no-label (r-sigop si as d) =
  no-label-all _ (TwoAddr.Only.rsigop-all RSig.arch (λ _ → Data.Unit.⊤) (λ _ → Data.Unit.tt) (λ _ → Data.Unit.tt)
    (λ i → is-label? i ≡ false) (λ _ _ _ _ → refl) (λ _ _ _ _ → refl) (λ _ _ _ _ → refl) (λ _ _ _ → refl) refl
    div-nl (λ o t b _ → cmp-nl o t b) si _ _
    (Data.List.Relation.Unary.All.universal (λ _ → Data.Unit.tt) _))


-- D488: a check is its code or its call, and the start that code then the frame and the limit:
-- no label either way
fo-no-label : ∀ (c : Bool) k → has-label (fits-or-out c (room-code k)) ≡ false
fo-no-label true  k = refl
fo-no-label false k = refl

start-no-label : ∀ (c : Bool) k b r → has-label (fits-or-out c (room-code k) ++ start-tail b r) ≡ false
start-no-label true  k b r = refl
start-no-label false k b r = refl

-- D488 (a3): a check's two parts (each its code or the call) have no label
part-no-label : ∀ (c : Bool) (code : Program) → has-label code ≡ false → has-label (part c code) ≡ false
part-no-label true  code e = e
part-no-label false code e = refl

hc-no-label : ∀ h → has-label (heap-code h) ≡ false
hc-no-label zero        = refl
hc-no-label h@(suc _)   = part-no-label (room-fits? h) (heap-room h) refl

-- (D491: the limit's part first, when there are stack words)
room-no-label : ∀ h k → has-label (room-code′ h k) ≡ false
room-no-label h zero      = hc-no-label h
room-no-label h k@(suc _) = by (room-fits? k)
  where
    lr : ∀ c → has-label (lower-room-c c h k ++ heap-code h) ≡ false
    lr true  = hc-no-label h
    lr false = hc-no-label h
    by : ∀ d → has-label (lower-pick d h k ++ heap-code h) ≡ false
    by true  = lr (room-fits? (h + k))
    by false = hc-no-label h

-- (an empty frame's adjustment is no instruction)
sp-sub : ∀ n → has-label (Once.CCC.Target.X86-32.AbstractToX86-32.spAdj (λ k → sub (reg esp) (imm k)) n) ≡ false
sp-sub zero    = refl
sp-sub (suc n) = refl

sp-ret : ∀ n → has-label (Once.CCC.Target.X86-32.AbstractToX86-32.spAdj (λ k → add (reg esp) (imm k)) n ++ ret ∷ []) ≡ false
sp-ret zero    = refl
sp-ret (suc n) = refl

headView : ∀ (i : AbstractInstr) → HeadView i
headView (instr-load (s-reg _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-slot _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-at _ _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-word (p-rec _)) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-addr-slot _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-addr-at _ _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-tag _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-load (s-const fits-int _) _) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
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
headView (instr-ctrl (c-start b rsv)) = hv-plain (start-no-label (room-fits? (rsv + b)) (rsv + b) b rsv) (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl c-leave) = hv-plain refl (λ _ _ _ → refl) (λ _ _ _ → refl)
headView (instr-ctrl (c-entry m b)) =
  hv-otherlabel m (Once.CCC.Target.X86-32.AbstractToX86-32.spAdj (λ n → sub (reg esp) (imm n)) (slots b)) refl (sp-sub (slots b))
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

------------------------------------------------------------------------
-- …and that is the whole arch-specific surface. The block-offset machinery,
-- the two scan-preservation theorems and their negative direction, and the
-- `fetch-block-*` family all come back by instantiating the core.
--
-- Note what x86-32 discharges with `refl`: `compile-trace`'s two defining
-- equations, all three `fetch` equations, and the empty scan — the same list
-- x86-64 and riscv64 discharge. The ISA surface that genuinely differs is
-- three lines: no `syscall`, and two constructors x86-64 does not have
-- (`mov-code`, `jmp-l`, both non-labels).
------------------------------------------------------------------------
import Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition
module FlatComposition = Once.Adequacy.ArchCorrectness.FlatCore.FlatComposition FS XS.Instr
       compile-abstract compile-trace refl (λ _ _ → refl)
       X.fetch (λ _ → refl) (λ _ _ → refl) (λ _ _ _ → refl)
       is-label? label X.find-label-go (λ _ _ → refl) skip-law
       label-hit label-miss headView
  using (blk-len; blk-off; blk-off-suc; fetch-block-2nd; fetch-block-3rd; fetch-block-head
        ; fetch-block-nth; find-label-corr; find-label-none-corr; find-thunk-corr)
