-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.ArithSimCore  (Plan 0.54 rung B / B2.3)
--
-- The ARCH-GENERIC arith concrete↔abstract simulation — R/R-scratch/R-input,
-- all per-instruction R-step cases, the block composition (R-sim/Rf-sim), the
-- Rf assembly, the endpoints (result-correct/R-init), and the
-- `arith-block-correct` capstone, written ONCE.
--
-- CLOBBER-AGNOSTIC design (rule of three, x86-64 + riscv64): the proof only
-- ever needs two facts per instruction, and both are arch-neutral —
--   * `rt-<i>` (READ-TARGET): after `i`, reading its arith target back yields
--     the value (in op-form over the pre-state register reads);
--   * `rf-other` (READ-FRAME, one generic param): after ANY `i`, reading a
--     NON-target arith register is unchanged.
-- The core makes NO assumption about the concrete write shape (how many io
-- registers `i` clobbers, or which). Each arch DISCHARGES `rt`/`rf-other` from
-- its own frame lemmas: x86-64 peels its rax/rdx idiv clobbers; riscv64's native
-- div/rem clobber nothing, so it discharges them directly. That difference —
-- which broke a writeReg-shape parameterisation — lives entirely in the arch
-- instances, not here.
--
-- What is ARCH-NEUTRAL and imported directly: the WHOLE abstract side
-- (`exec-xinstr`/`exec-xprog`/`xreg-idx`, the store, `bin-op`/`un-op`,
-- `block-value-semM`, `block-semM`/`toWord`, the Word64 ops).
--
-- What is a PARAMETER: the concrete machine (`St`, `rr`=read-register,
-- `mem`, `arith-reg`, `out-reg`, `def`, `sa`=scratch-addr, `pl`=path-load),
-- the opaque step/block-fold (`e1`/`eb`) with their `eb-nil`/`eb-cons`
-- reductions, and the read-back facts (`rt-*` + `rf-other`).
------------------------------------------------------------------------

module Once.Adequacy.ArchCorrectness.ArithSimCore where

open import Data.Nat using (ℕ; _≟_; _+_; _*_; NonZero)
open import Data.Nat.Properties using (*-cancelˡ-≡; +-cancelˡ-≡)
open import Data.Bool.Base using (Bool; true; false)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Maybe.Properties using (just-injective)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Properties using (++-assoc)
open import Data.Product.Base using (_×_; _,_; proj₁; Σ-syntax)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst; subst₂)
open import Relation.Nullary using (¬_; yes; no)
open import Data.Empty using (⊥; ⊥-elim)

open import Once.Arith.Backend.XInstr.Syntax as XI using (XInstr; XReg; XScratch; mk-scratch)
open XI using (XR0; XR1)
open import Once.Arith.Machine.Shape using (InputShape; ⟦_⟧S; InputPath)
open import Once.Arith.Machine.AbsState using (ArithAbsState; _[_]; _[_↦_]; init; store-write-same; store-write-other; output-of)
open import Once.Arith.Machine.Shape using (Path; here-int; here-flt; go-fst; go-snd; readLeaf; ⌊_⌋ᴾ; flat-off; project-path; projectF-path)
open import Once.Arith.Machine.AbsInstr using (AbstractInstr; spill; bin-op; un-op; maybe-zero; maybe-zero-f; move-to-out)
import Once.Arith.Backend.Correct as Correct
-- PLAN 0.75 F4: pinned at `NInt`. The simulation core models two INTEGER
-- scratch registers (`XR0`/`XR1`); a float block needs its own register file
-- and has no correspondence here yet. Stated in the type so the gate sees it.
open import Once.Arith.Type using (NInt; NFloat)
open import Once.Arith.Machine.IR using (MArithIR; alit; aflit; ainput; aadd; asub; amul; adiv; amod; aneg; ai2f; acmp; afcmp)
open import Once.Arith.Backend.XInstr.CodeGen using (_≟x_; emit; emit-program)
open import Once.Arith.Machine.Compile using (compile-abs; compile-go; mul-op; div-op; rem-op; mul-choose; div-choose; div-instr; rem-instr; pow2?; safe-divisor?)
open import Once.Arith.SigOp.BlockSem using (block-semM)
open import Once.Arith.SigOp.BlockSemBridge using (toWord)
open import Once.Arith.Backend.BlockValueSemM using (block-value-semM)

import Once.Spec.Word as OnceWord
import Once.Word as OnceWordL

------------------------------------------------------------------------
-- `tgt` — each XInstr's primary arith target (arch-neutral). `nothing` for
-- the instructions that write no arith register (spill, mov-out). Drives the
-- generic frame `rf-other`.
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum; module TargetNum)
open TargetNum using (int-bits; float-format)
import Once.Float.Word as FA
open import Once.Arith.CmpOp using (cmp-bit; fcmp-bit)
open import Once.Float.Word using (round)

------------------------------------------------------------------------
-- PLAN 0.74 J5 — parameterised by the TARGET.
--
-- This module had TWO bakes of 64 (`open Correct 64` and
-- `open OnceWord.Word64`), and it is the shared CORRESPONDENCE core: the
-- statement that a concrete arith interpreter agrees with `block-semM`. With
-- 64 on both sides of that statement, the x86-32 instance was proving that a
-- 64-bit model of x86-32 matches a 64-bit meaning — true, and about no real
-- machine. The width is the instance’s now.
------------------------------------------------------------------------

module At (tn : TargetNum) where

  open Correct (int-bits tn) (float-format tn) using (exec-xinstr; exec-xprog; exec-xprog-++; xreg-idx)
  open OnceWord.Width (int-bits tn) using (toℤ; _⊕_; _⊖_; _⊗_; _/ˢ_; _%ˢ_; ⊝_; fromℤ)
  open OnceWordL.WidthLaws (int-bits tn) using (shlᵂ; sdiv2ᵏ)

  tgt : XInstr → Maybe XReg
  tgt (XI.Xmov-imm d _)         = just d
  tgt (XI.Xmov-rr d _)          = just d
  tgt (XI.Xmov-m-r d _)         = just d
  tgt (XI.Xmov-arg d _ _)       = just d
  tgt (XI.Xadd-rr d _)          = just d
  tgt (XI.Xsub-rr d _)          = just d
  tgt (XI.Ximul-rr d _)         = just d
  tgt (XI.Xneg-r d)             = just d
  tgt (XI.Xshl-rri d _ _)       = just d
  tgt (XI.Xdiv-rrr d _ _)       = just d
  tgt (XI.Xcmp-rrr _ d _ _)     = just d
  tgt (XI.Xfcmp-rrr _ d _ _)    = just d
  tgt (XI.Xfdiv-rrr d _ _)      = just d
  tgt (XI.Xrem-rrr d _ _)       = just d
  tgt (XI.Xdiv-safe-rrr d _ _)  = just d
  tgt (XI.Xrem-safe-rrr d _ _)  = just d
  tgt (XI.Xsdiv-pow2-rri d _ _) = just d
  -- PLAN 0.75 F4: the float instructions. Each writes ONE register and
  -- touches no scratch, so both of these are the integer clauses verbatim —
  -- which is the register discipline being kind-independent, again.
  tgt (XI.Xfadd-rr d _)           = just d
  tgt (XI.Xfsub-rr d _)           = just d
  tgt (XI.Xfmul-rr d _)           = just d
  tgt (XI.Xfsubr-rr d _)          = just d
  tgt (XI.Xfneg-r d)              = just d
  tgt (XI.Xi2f-r d _)             = just d
  tgt (XI.Xmov-fimm d _)          = just d
  tgt (XI.Xmov-farg d _ _)        = just d
  tgt (XI.Xmov-r-m _ _)         = nothing
  tgt (XI.Xmov-out _)           = nothing

  -- The frame hypothesis every instance's `rf-other` feeds to its arith-window
  -- lemma: from a non-target `x` (via the `rf-other` hypothesis at `just d`),
  -- the physical-register inequality `¬ (d ≡ x)`. Generic over XReg.
  ¬d≡x : ∀ (d x : XReg) → (∀ d' → just d ≡ just d' → ¬ (x ≡ d')) → ¬ (d ≡ x)
  ¬d≡x d x h d≡x = h d refl (sym d≡x)

  -- ADDITIVE scratch-address injectivity — the arch-generic core of every backend's
  -- `sa-inj`. Every arch now addresses scratch as `base + stride·slot` (the reserved
  -- frame, addressed UP from the lowered stack pointer): x86-64/riscv64 stride 8,
  -- x86-32 stride 4. Stacks grow downward on all three; the abstract machine has no
  -- stack-growth direction, so each arch picks additive addressing, making the
  -- slot→address map UNCONDITIONALLY injective (no frontier bound). Each `sa-inj` is
  -- one application of this: `additive-sa-inj (readReg (regs s) <sp>) <stride> …`.
  additive-sa-inj : ∀ (base stride k₁ k₂ : ℕ) .{{_ : NonZero stride}}
                  → ¬ (k₁ ≡ k₂) → ¬ (base + stride * k₁ ≡ base + stride * k₂)
  additive-sa-inj base stride k₁ k₂ ne eq =
    ne (*-cancelˡ-≡ k₁ k₂ stride (+-cancelˡ-≡ base (stride * k₁) (stride * k₂) eq))

  ------------------------------------------------------------------------
  -- Block structure (arch-neutral). The compiled arith block ENDS with
  -- `Xmov-out XR0`: `compile-abs e = compile-go 0 e ++ [move-to-out 0]`, and
  -- `emit (move-to-out 0) = [Xmov-out XR0]` (abs-reg 0 = just XR0). Used to
  -- discharge `output-extract` (the block's result is the final Xmov-out).
  ------------------------------------------------------------------------

  emit-program-++ : ∀ (xs ys : List _) → emit-program (xs ++ ys) ≡ emit-program xs ++ emit-program ys
  emit-program-++ []       ys = refl
  emit-program-++ (i ∷ is) ys =
    trans (cong (emit i ++_) (emit-program-++ is ys))
          (sym (++-assoc (emit i) (emit-program is) (emit-program ys)))

  block-shape : ∀ {sh n} (e : MArithIR sh n)
              → emit-program (compile-abs e) ≡ emit-program (compile-go 0 e) ++ (XI.Xmov-out XR0 ∷ [])
  block-shape e = emit-program-++ (compile-go 0 e) (move-to-out 0 ∷ [])

  ------------------------------------------------------------------------
  -- Load well-formedness.
  --
  -- `Xmov-arg`/`Xmov-farg` carry an UNTYPED `InputPath` — the ISA is shape-free
  -- by design — so an instruction cannot say on its own that its path lands on
  -- a leaf of the kind it reads. That fact is decided by the PROGRAM, not by
  -- any state, so it travels beside the program as a well-formedness relation
  -- and is DISCHARGED here, by induction on the IR: `compile-go` emits those
  -- two instructions only from an `ainput`, which holds a typed `Path sh n`.
  ------------------------------------------------------------------------

  LoadOK : InputShape → XInstr → Set
  LoadOK sh (XI.Xmov-arg  d p k) = Σ-syntax (Path sh NInt)   (λ tp → (⌊ tp ⌋ᴾ ≡ p) × (flat-off tp ≡ k))
  LoadOK sh (XI.Xmov-farg d p k) = Σ-syntax (Path sh NFloat) (λ tp → (⌊ tp ⌋ᴾ ≡ p) × (flat-off tp ≡ k))
  {-# CATCHALL #-}
  LoadOK sh _                  = ⊤

  LoadsWF : InputShape → List XInstr → Set
  LoadsWF sh []       = ⊤
  LoadsWF sh (i ∷ is) = LoadOK sh i × LoadsWF sh is

  lw-++ : ∀ {sh} (xs ys : List XInstr)
        → LoadsWF sh xs → LoadsWF sh ys → LoadsWF sh (xs ++ ys)
  lw-++ []       ys _        wy = wy
  lw-++ (x ∷ xs) ys (ox , w) wy = ox , lw-++ xs ys w wy

  -- | The same, one level up: `emit-program` distributes over `++`.
  lw-cat : ∀ {sh} (xs ys : List AbstractInstr)
         → LoadsWF sh (emit-program xs) → LoadsWF sh (emit-program ys)
         → LoadsWF sh (emit-program (xs ++ ys))
  lw-cat {sh} xs ys wx wy =
    subst (LoadsWF sh) (sym (emit-program-++ xs ys))
          (lw-++ (emit-program xs) (emit-program ys) wx wy)

  -- The three instruction SELECTORS (strength reduction / divisor guard). Each
  -- is factored through a chooser on the decision, so one `with` makes it
  -- reduce; every branch is an arithmetic instruction, hence trivially OK.
  -- Matching on the CHOOSER's own argument, not on the decision inside
  -- `mul-op`/`div-op`: `with pow2? b` abstracts syntactically, and `mul-op b`
  -- does not mention `pow2? b` until it is unfolded, so the branch bodies
  -- would not reduce. This is the shape those choosers were factored for.
  lw-mul-choose : ∀ {sh} (mj : Maybe ℕ) → LoadsWF sh (emit (mul-choose mj))
  lw-mul-choose (just j) = _
  lw-mul-choose nothing  = _

  lw-div-instr : ∀ {sh} (t : Bool) → LoadsWF sh (emit (div-instr t))
  lw-div-instr true  = _
  lw-div-instr false = _

  lw-rem-instr : ∀ {sh} (t : Bool) → LoadsWF sh (emit (rem-instr t))
  lw-rem-instr true  = _
  lw-rem-instr false = _

  lw-div-choose : ∀ {sh} (mj : Maybe ℕ) (t : Bool) → LoadsWF sh (emit (div-choose mj t))
  lw-div-choose (just j) t = _
  lw-div-choose nothing  t = lw-div-instr t

  lw-mul-op : ∀ {sh sh'} (b : MArithIR sh' NInt) → LoadsWF sh (emit (mul-op b))
  lw-mul-op b = lw-mul-choose (pow2? b)

  lw-div-op : ∀ {sh sh'} (b : MArithIR sh' NInt) → LoadsWF sh (emit (div-op b))
  lw-div-op b = lw-div-choose (pow2? b) (safe-divisor? b)

  lw-rem-op : ∀ {sh sh'} (b : MArithIR sh' NInt) → LoadsWF sh (emit (rem-op b))
  lw-rem-op b = lw-rem-instr (safe-divisor? b)

  -- The two program SKELETONS. `++` cannot be inverted by unification, so the
  -- left operand is named and everything to its right is inferred; stating the
  -- skeleton once keeps the twelve IR clauses to one line each.
  lw-bin : ∀ {sh n m} (d : ℕ) (a : MArithIR sh n) (b : MArithIR sh m) (tl : List AbstractInstr)
         → LoadsWF sh (emit-program (compile-go d a))
         → LoadsWF sh (emit-program (compile-go (ℕ.suc d) b))
         → LoadsWF sh (emit-program tl)
         → LoadsWF sh (emit-program (compile-go d a ++ (spill 0 d ∷ []) ++
                                     compile-go (ℕ.suc d) b ++ tl))
  lw-bin d a b tl wa wb wtl =
    lw-cat (compile-go d a) ((spill 0 d ∷ []) ++ compile-go (ℕ.suc d) b ++ tl) wa
      (lw-cat (spill 0 d ∷ []) (compile-go (ℕ.suc d) b ++ tl) _
        (lw-cat (compile-go (ℕ.suc d) b) tl wb wtl))

  lw-un : ∀ {sh n} (d : ℕ) (a : MArithIR sh n) (tl : List AbstractInstr)
        → LoadsWF sh (emit-program (compile-go d a))
        → LoadsWF sh (emit-program tl)
        → LoadsWF sh (emit-program (compile-go d a ++ tl))
  lw-un d a tl wa wtl = lw-cat (compile-go d a) tl wa wtl

  compile-loads : ∀ {sh n} (d : ℕ) (e : MArithIR sh n)
                → LoadsWF sh (emit-program (compile-go d e))
  compile-loads d (alit z)   = _
  compile-loads d (aflit dc) = _
  -- THE TWO CLAUSES THIS WHOLE RELATION EXISTS FOR: the typed path erased by
  -- `compile-go` is handed straight back as the witness.
  compile-loads {n = NInt}   d (ainput p) = (p , refl , refl) , _
  compile-loads {n = NFloat} d (ainput p) = (p , refl , refl) , _
  compile-loads {n = NInt}   d (aadd a b) = lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) _
  compile-loads {n = NFloat} d (aadd a b) = lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) _
  compile-loads {n = NInt}   d (asub a b) = lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) _
  compile-loads {n = NFloat} d (asub a b) = lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) _
  compile-loads {n = NInt}   d (amul a b) =
    lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) (_ , lw-++ (emit (mul-op b)) [] (lw-mul-op b) _)
  compile-loads {n = NFloat} d (amul a b) = lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) _
  compile-loads {n = NInt}   d (adiv a b) =
    lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) (_ , lw-++ (emit (div-op b)) [] (lw-div-op b) _)
  compile-loads {n = NFloat} d (adiv a b) = lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) _
  compile-loads d (acmp o a b) = lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) _
  compile-loads d (afcmp o a b) = lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) _
  compile-loads d (amod a b) =
    lw-bin d a b _ (compile-loads d a) (compile-loads (ℕ.suc d) b) (_ , lw-++ (emit (rem-op b)) [] (lw-rem-op b) _)
  compile-loads {n = NInt}   d (aneg a) = lw-un d a _ (compile-loads d a) _
  compile-loads {n = NFloat} d (aneg a) = lw-un d a _ (compile-loads d a) _
  compile-loads d (ai2f a)              = lw-un d a _ (compile-loads d a) _

  compile-loads-abs : ∀ {sh n} (e : MArithIR sh n)
                    → LoadsWF sh (emit-program (compile-abs e))
  compile-loads-abs e = lw-cat (compile-go 0 e) (move-to-out 0 ∷ []) (compile-loads 0 e) _

  ------------------------------------------------------------------------
  -- Spill is the ONLY instruction that writes the abstract scratch store (and,
  -- concretely, memory). `NonSpill` marks the other 15; `scratch-unchanged` is
  -- their (arch-neutral) abstract-scratch invariance, feeding `scratch-frame`.
  ------------------------------------------------------------------------

  NonSpill : XInstr → Set
  NonSpill (XI.Xmov-r-m _ _) = ⊥
  {-# CATCHALL #-}
  NonSpill _                 = ⊤

  scratch-unchanged : ∀ i → NonSpill i → ∀ {sh} (s : ArithAbsState sh)
                    → ArithAbsState.scratch (exec-xinstr i s) ≡ ArithAbsState.scratch s
  scratch-unchanged (XI.Xmov-imm _ _)         _ s = refl
  scratch-unchanged (XI.Xmov-rr _ _)          _ s = refl
  scratch-unchanged (XI.Xmov-m-r _ _)         _ s = refl
  scratch-unchanged (XI.Xmov-arg _ _ _)       _ s = refl
  scratch-unchanged (XI.Xadd-rr _ _)          _ s = refl
  scratch-unchanged (XI.Xsub-rr _ _)          _ s = refl
  scratch-unchanged (XI.Ximul-rr _ _)         _ s = refl
  scratch-unchanged (XI.Xneg-r _)             _ s = refl
  scratch-unchanged (XI.Xshl-rri _ _ _)       _ s = refl
  scratch-unchanged (XI.Xdiv-rrr _ _ _)       _ s = refl
  scratch-unchanged (XI.Xcmp-rrr _ _ _ _)    _ s = refl
  scratch-unchanged (XI.Xfcmp-rrr _ _ _ _)   _ s = refl
  scratch-unchanged (XI.Xfdiv-rrr _ _ _)      _ s = refl
  scratch-unchanged (XI.Xrem-rrr _ _ _)       _ s = refl
  scratch-unchanged (XI.Xdiv-safe-rrr _ _ _)  _ s = refl
  scratch-unchanged (XI.Xrem-safe-rrr _ _ _)  _ s = refl
  scratch-unchanged (XI.Xsdiv-pow2-rri _ _ _) _ s = refl
  scratch-unchanged (XI.Xfadd-rr _ _)         _ s = refl
  scratch-unchanged (XI.Xfsub-rr _ _)         _ s = refl
  scratch-unchanged (XI.Xfmul-rr _ _)         _ s = refl
  scratch-unchanged (XI.Xfsubr-rr _ _)        _ s = refl
  scratch-unchanged (XI.Xfneg-r _)            _ s = refl
  scratch-unchanged (XI.Xi2f-r _ _)           _ s = refl
  scratch-unchanged (XI.Xmov-fimm _ _)        _ s = refl
  scratch-unchanged (XI.Xmov-farg _ _ _)      _ s = refl
  scratch-unchanged (XI.Xmov-out _)           _ s = refl

  -- NO instruction changes the abstract input (all update regs/scratch/output).
  input-unchanged : ∀ i {sh} (s : ArithAbsState sh)
                  → ArithAbsState.input (exec-xinstr i s) ≡ ArithAbsState.input s
  input-unchanged (XI.Xmov-imm _ _)         s = refl
  input-unchanged (XI.Xmov-rr _ _)          s = refl
  input-unchanged (XI.Xmov-r-m _ _)         s = refl
  input-unchanged (XI.Xmov-m-r _ _)         s = refl
  input-unchanged (XI.Xmov-arg _ _ _)       s = refl
  input-unchanged (XI.Xadd-rr _ _)          s = refl
  input-unchanged (XI.Xsub-rr _ _)          s = refl
  input-unchanged (XI.Ximul-rr _ _)         s = refl
  input-unchanged (XI.Xneg-r _)             s = refl
  input-unchanged (XI.Xshl-rri _ _ _)       s = refl
  input-unchanged (XI.Xdiv-rrr _ _ _)       s = refl
  input-unchanged (XI.Xcmp-rrr _ _ _ _)    s = refl
  input-unchanged (XI.Xfcmp-rrr _ _ _ _)   s = refl
  input-unchanged (XI.Xfdiv-rrr _ _ _)      s = refl
  input-unchanged (XI.Xrem-rrr _ _ _)       s = refl
  input-unchanged (XI.Xdiv-safe-rrr _ _ _)  s = refl
  input-unchanged (XI.Xrem-safe-rrr _ _ _)  s = refl
  input-unchanged (XI.Xsdiv-pow2-rri _ _ _) s = refl
  input-unchanged (XI.Xfadd-rr _ _)         s = refl
  input-unchanged (XI.Xfsub-rr _ _)         s = refl
  input-unchanged (XI.Xfmul-rr _ _)         s = refl
  input-unchanged (XI.Xfsubr-rr _ _)        s = refl
  input-unchanged (XI.Xfneg-r _)            s = refl
  input-unchanged (XI.Xi2f-r _ _)           s = refl
  input-unchanged (XI.Xmov-fimm _ _)        s = refl
  input-unchanged (XI.Xmov-farg _ _ _)      s = refl
  input-unchanged (XI.Xmov-out _)           s = refl

  module Core
    (St Reg  : Set)
    (rr       : St → Reg → ℕ)                    -- read a register (= readReg ∘ regs)
    (mem      : St → ℕ → Maybe ℕ)                -- read memory (= readMem ∘ memory)
    (arith-reg : XReg → Reg)
    (out-reg  : Reg)                             -- where Xmov-out writes (rax / a0)
    (def      : Maybe ℕ → ℕ)
    (def-just : ∀ w → def (just w) ≡ w)
    (sa       : St → XScratch → ℕ)               -- scratch-addr
    (pl       : St → InputPath → ℕ → ℕ)          -- path-load (D391: the leaf's word offset)
    (e1       : XInstr → St → St)                -- concrete step (opaque)
    (eb       : List XInstr → St → St)           -- concrete block fold (opaque)
    (eb-nil   : ∀ s → eb [] s ≡ s)
    (eb-cons  : ∀ i is s → eb (i ∷ is) s ≡ eb is (e1 i s))
    -- MEMORY-EFFECT primitives (drive scratch-frame). Only spill writes memory;
    -- the scratch address is step-invariant (sp is never written), and injective
    -- in the slot (riscv `sp+8·slot` unconditionally; x86-64 needs its frontier).
    (sa-inv       : ∀ i s sc → sa (e1 i s) sc ≡ sa s sc)
    (sa-inj       : ∀ s sc sc' → ¬ (XScratch.slot sc ≡ XScratch.slot sc') → ¬ (sa s sc ≡ sa s sc'))
    (mem-keep     : ∀ i s addr → NonSpill i → mem (e1 i s) addr ≡ mem s addr)
    (mem-spill-hit  : ∀ sc' src s → mem (e1 (XI.Xmov-r-m sc' src) s) (sa s sc') ≡ just (rr s (arith-reg src)))
    (mem-spill-miss : ∀ sc' src s addr → ¬ (addr ≡ sa s sc') → mem (e1 (XI.Xmov-r-m sc' src) s) addr ≡ mem s addr)
    -- LAYOUT well-formedness at a state — the frame's calling-convention contract
    -- (scratch is in-stack with headroom; the input value is heap-resident). Its
    -- content is per-arch; it is PRESERVED across each step (arith touches neither
    -- the stack pointer nor the input region) and threaded through Rf so the
    -- memory-layout obligations (pl-inv's spill case; sa-inj) discharge from the
    -- GLOBAL region model rather than being postulated. Supplied by the frame.
    -- plan 0.123 α′ (f3c): indexed by the INPUT SHAPE — a layout fact is about
    -- the cells the block's input occupies (its typed leaves), not every offset.
    (WF           : InputShape → St → Set)
    (wf-e1        : ∀ {sh} i s → WF sh s → WF sh (e1 i s))
    -- PATH-LOAD invariance: no instruction changes the concrete input read (the
    -- input pointer is never written; spill's write is disjoint from the input,
    -- which `WF s` witnesses via the region model).
    -- plan 0.123 α′ (f3c): what the PROGRAM guarantees of an instruction, beside
    -- the state's WF — x86-64 needs a spill's slot inside the block's frame to
    -- keep it off an input the caller's stack holds; riscv64/x86-32 ask nothing.
    (IOk          : XInstr → Set)
    (pl-inv       : ∀ {sh} i s → WF sh s → IOk i → ∀ {n} (p : Path sh n)
                  → pl (e1 i s) ⌊ p ⌋ᴾ (flat-off p) ≡ pl s ⌊ p ⌋ᴾ (flat-off p))
    -- READ-FRAME: reading a non-target arith register is unchanged by `i`.
    (rf-other : ∀ i s x → (∀ d → tgt i ≡ just d → ¬ (x ≡ d))
              → rr (e1 i s) (arith-reg x) ≡ rr s (arith-reg x))
    -- READ-TARGET: reading `i`'s arith target back yields its value (op-form).
    (rt-mov-imm : ∀ d z s   → rr (e1 (XI.Xmov-imm d z) s)   (arith-reg d) ≡ fromℤ z)
    (rt-mov-rr  : ∀ d src s  → rr (e1 (XI.Xmov-rr d src) s)  (arith-reg d) ≡ rr s (arith-reg src))
    (rt-reload  : ∀ d sc s   → rr (e1 (XI.Xmov-m-r d sc) s)  (arith-reg d) ≡ def (mem s (sa s sc)))
    (rt-arg     : ∀ d p k s  → rr (e1 (XI.Xmov-arg d p k) s)   (arith-reg d) ≡ pl s p k)
    -- The float load reads THE SAME memory — a path-load is a path-load — so
    -- every arch discharges this exactly as it discharges `rt-arg`. Only the
    -- ABSTRACT interpretation of those bytes differed, and the typed path now
    -- decides that.
    (rt-farg    : ∀ d p k s  → rr (e1 (XI.Xmov-farg d p k) s)  (arith-reg d) ≡ pl s p k)
    (rt-add     : ∀ d src s  → rr (e1 (XI.Xadd-rr d src) s)  (arith-reg d) ≡ rr s (arith-reg d) ⊕ rr s (arith-reg src))
    (rt-sub     : ∀ d src s  → rr (e1 (XI.Xsub-rr d src) s)  (arith-reg d) ≡ rr s (arith-reg d) ⊖ rr s (arith-reg src))
    (rt-imul    : ∀ d src s  → rr (e1 (XI.Ximul-rr d src) s) (arith-reg d) ≡ rr s (arith-reg d) ⊗ rr s (arith-reg src))
    (rt-neg     : ∀ d s      → rr (e1 (XI.Xneg-r d) s)       (arith-reg d) ≡ ⊝ rr s (arith-reg d))
    (rt-shl     : ∀ d src imm s → rr (e1 (XI.Xshl-rri d src imm) s) (arith-reg d) ≡ shlᵂ (rr s (arith-reg src)) imm)
    (rt-div     : ∀ d a b s  → rr (e1 (XI.Xdiv-rrr d a b) s)      (arith-reg d) ≡ rr s (arith-reg a) /ˢ rr s (arith-reg b))
    (rt-rem     : ∀ d a b s  → rr (e1 (XI.Xrem-rrr d a b) s)      (arith-reg d) ≡ rr s (arith-reg a) %ˢ rr s (arith-reg b))
    -- plan 0.108: the comparison writes its 0/1 word.
    (rt-cmp     : ∀ o d a b s → rr (e1 (XI.Xcmp-rrr o d a b) s)  (arith-reg d) ≡ cmp-bit (int-bits tn) o (rr s (arith-reg a)) (rr s (arith-reg b)))
    (rt-div-safe : ∀ d a b s → rr (e1 (XI.Xdiv-safe-rrr d a b) s) (arith-reg d) ≡ rr s (arith-reg a) /ˢ rr s (arith-reg b))
    (rt-rem-safe : ∀ d a b s → rr (e1 (XI.Xrem-safe-rrr d a b) s) (arith-reg d) ≡ rr s (arith-reg a) %ˢ rr s (arith-reg b))
    (rt-sdiv    : ∀ d src imm s → rr (e1 (XI.Xsdiv-pow2-rri d src imm) s) (arith-reg d) ≡ sdiv2ᵏ (rr s (arith-reg src)) imm)
    (rt-out     : ∀ src s    → rr (e1 (XI.Xmov-out src) s) out-reg ≡ rr s (arith-reg src))
    -- PLAN 0.75 F4: the FLOAT step lemmas. Same shape as their integer twins —
    -- "this instruction writes this value into this register" — and each arch
    -- discharges them from its own `execInstr`. The value is
    -- `Once.Spec.Float.Arith`'s operation at the target's format, which is the same
    -- function the abstract machine and the denotation call, so a discharged
    -- lemma is `refl`-shaped and the pins are what check the operation.
    (rt-fadd    : ∀ d src s  → rr (e1 (XI.Xfadd-rr d src) s)  (arith-reg d) ≡ FA.fadd (float-format tn) (rr s (arith-reg d)) (rr s (arith-reg src)))
    (rt-fsub    : ∀ d src s  → rr (e1 (XI.Xfsub-rr d src) s)  (arith-reg d) ≡ FA.fsub (float-format tn) (rr s (arith-reg d)) (rr s (arith-reg src)))
    (rt-fmul    : ∀ d src s  → rr (e1 (XI.Xfmul-rr d src) s)  (arith-reg d) ≡ FA.fmul (float-format tn) (rr s (arith-reg d)) (rr s (arith-reg src)))
    -- …and the REVERSE subtract, whose operand order is the whole point.
    (rt-fsubr   : ∀ d src s  → rr (e1 (XI.Xfsubr-rr d src) s) (arith-reg d) ≡ FA.fsub (float-format tn) (rr s (arith-reg src)) (rr s (arith-reg d)))
    (rt-fneg    : ∀ d s      → rr (e1 (XI.Xfneg-r d) s)       (arith-reg d) ≡ FA.fneg (float-format tn) (rr s (arith-reg d)))
    (rt-i2f     : ∀ d src s  → rr (e1 (XI.Xi2f-r d src) s)    (arith-reg d) ≡ FA.i2f (float-format tn) (toℤ (rr s (arith-reg src))))
    (rt-fimm    : ∀ d dc s   → rr (e1 (XI.Xmov-fimm d dc) s)  (arith-reg d) ≡ round (float-format tn) dc)
    -- Float division is THREE-address, so its read-back names both sources —
    -- unlike `rt-fmul`'s 2-address `dst := dst op src`.
    (rt-fdiv    : ∀ d a b s  → rr (e1 (XI.Xfdiv-rrr d a b) s)     (arith-reg d) ≡ FA.fdiv (float-format tn) (rr s (arith-reg a)) (rr s (arith-reg b)))
    -- plan 0.150: the FLOAT comparison writes its 0/1 word (the Spec's symbol
    -- at the target's format, defined — hardware agreement is the residual).
    (rt-fcmp    : ∀ o d a b s → rr (e1 (XI.Xfcmp-rrr o d a b) s) (arith-reg d) ≡ fcmp-bit (float-format tn) o (rr s (arith-reg a)) (rr s (arith-reg b)))
    where

    ----------------------------------------------------------------------
    -- xreg-idx is arch-neutral, so its injectivity is proved here.
    ----------------------------------------------------------------------
    xreg-idx-inj : ∀ {x y} → xreg-idx x ≡ xreg-idx y → x ≡ y
    xreg-idx-inj {XR0} {XR0} refl = refl
    xreg-idx-inj {XR1} {XR1} refl = refl

    -- From a target `just d` and `x ≢ d`, the `rf-other` frame hypothesis.
    frame-hyp : ∀ {i d x} → tgt i ≡ just d → ¬ (x ≡ d)
              → (∀ d' → tgt i ≡ just d' → ¬ (x ≡ d'))
    frame-hyp ti≡ ¬x≡d d' ti≡' x≡d' = ¬x≡d (trans x≡d' (just-injective (trans (sym ti≡') ti≡)))

    -- The vacuous frame hypothesis for a no-arith-target instruction.
    no-tgt-hyp : ∀ (i : XInstr) {x} → tgt i ≡ nothing → (∀ d → tgt i ≡ just d → ¬ (x ≡ d))
    no-tgt-hyp i ti≡ d ti≡' with trans (sym ti≡) ti≡'
    ... | ()

    ----------------------------------------------------------------------
    -- R — the register correspondence.
    ----------------------------------------------------------------------
    R : ∀ {sh} → ArithAbsState sh → St → Set
    R s-abs s-conc =
      ∀ (x : XReg) (w : ℕ)
      → (ArithAbsState.regs s-abs [ xreg-idx x ]) ≡ just w
      → w ≡ rr s-conc (arith-reg x)

    n≢j : ∀ {w : ℕ} → nothing ≡ just w → ⊥
    n≢j ()

    -- Inversion: a defined `bin-op`/`un-op` result is the op of the register reads.
    bin-value : ∀ {sh} (f : ℕ → ℕ → ℕ) (dr sr : XReg)
                  (s-abs : ArithAbsState sh) (s-conc : St) (w : ℕ)
              → R s-abs s-conc
              → bin-op f (ArithAbsState.regs s-abs [ xreg-idx dr ])
                         (ArithAbsState.regs s-abs [ xreg-idx sr ]) ≡ just w
              → w ≡ f (rr s-conc (arith-reg dr)) (rr s-conc (arith-reg sr))
    bin-value f dr sr s-abs s-conc w r eq
      with ArithAbsState.regs s-abs [ xreg-idx dr ] in ed | ArithAbsState.regs s-abs [ xreg-idx sr ] in es
    ... | just a | just b = trans (sym (just-injective eq)) (cong₂ f (r dr a ed) (r sr b es))
    ... | just a | nothing = ⊥-elim (n≢j eq)
    ... | nothing | just b = ⊥-elim (n≢j eq)
    ... | nothing | nothing = ⊥-elim (n≢j eq)

    un-value : ∀ {sh} (f : ℕ → ℕ) (sr : XReg)
                 (s-abs : ArithAbsState sh) (s-conc : St) (w : ℕ)
             → R s-abs s-conc
             → un-op f (ArithAbsState.regs s-abs [ xreg-idx sr ]) ≡ just w
             → w ≡ f (rr s-conc (arith-reg sr))
    un-value f sr s-abs s-conc w r eq
      with ArithAbsState.regs s-abs [ xreg-idx sr ] in es
    ... | just a  = trans (sym (just-injective eq)) (cong f (r sr a es))
    ... | nothing = ⊥-elim (n≢j eq)

    ----------------------------------------------------------------------
    -- The per-instruction step. UNIFORM: the `yes` branch combines the abstract
    -- value inversion with `rt-<i>`; the `no` branch rides `r` through the
    -- abstract frame and `rf-other`. Reload/arg need R-scratch/R-input (below).
    ----------------------------------------------------------------------

    -- The `no` (x ≢ target) half, shared by every value instruction. `vₐ` is the
    -- abstract value written to the target (inferred from `eq` at each call).
    step-other : ∀ {sh} {vₐ : Maybe ℕ} (i : XInstr) (d x : XReg) (w : ℕ)
                   (s-abs : ArithAbsState sh) (s-conc : St)
               → tgt i ≡ just d → R s-abs s-conc → ¬ (x ≡ d)
               → (ArithAbsState.regs s-abs [ xreg-idx d ↦ vₐ ]) [ xreg-idx x ] ≡ just w
               → w ≡ rr (e1 i s-conc) (arith-reg x)
    step-other i d x w s-abs s-conc ti≡ r ¬eq eq =
      trans (r x w (trans (sym (store-write-other (ArithAbsState.regs s-abs) (xreg-idx d) (xreg-idx x) _
                                  (λ ie → ¬eq (sym (xreg-idx-inj ie))))) eq))
            (sym (rf-other i s-conc x (frame-hyp ti≡ ¬eq)))

    ----------------------------------------------------------------------
    -- Piece 4 — the output/result endpoint.
    ----------------------------------------------------------------------
    result-correct : ∀ {sh} (src : XReg) (s-abs : ArithAbsState sh) (s-conc : St) (v : ℕ)
                   → R s-abs s-conc
                   → ArithAbsState.regs s-abs [ xreg-idx src ] ≡ just v
                   → rr (e1 (XI.Xmov-out src) s-conc) out-reg ≡ v
    result-correct src s-abs s-conc v r eq = trans (rt-out src s-conc) (sym (r src v eq))

    ----------------------------------------------------------------------
    -- Piece 3 — init correspondence (register part), vacuous.
    ----------------------------------------------------------------------
    R-init : ∀ {sh} (env : ⟦ sh ⟧S) (s-conc : St) → R (init env) s-conc
    R-init env s-conc x w eq = ⊥-elim (n≢j eq)

    ----------------------------------------------------------------------
    -- R-scratch — the scratch correspondence (for reload).
    ----------------------------------------------------------------------
    R-scratch : ∀ {sh} → ArithAbsState sh → St → Set
    R-scratch s-abs s-conc =
      ∀ (sc : XScratch) (w : ℕ)
      → (ArithAbsState.scratch s-abs [ XScratch.slot sc ]) ≡ just w
      → mem s-conc (sa s-conc sc) ≡ just w

    R-step-reload : ∀ {sh} (d : XReg) (sc : XScratch) (s-abs : ArithAbsState sh) (s-conc : St)
                  → R s-abs s-conc → R-scratch s-abs s-conc
                  → R (exec-xinstr (XI.Xmov-m-r d sc) s-abs) (e1 (XI.Xmov-m-r d sc) s-conc)
    R-step-reload d sc s-abs s-conc r rs x w eq with x ≟x d
    ... | yes refl =
          sym (trans (rt-reload d sc s-conc)
                     (trans (cong def (rs sc w (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq)))
                            (def-just w)))
    ... | no ¬eq = step-other (XI.Xmov-m-r d sc) d x w s-abs s-conc refl r ¬eq eq

    ----------------------------------------------------------------------
    -- R-input — the input correspondence (for arg).
    ----------------------------------------------------------------------
    -- | The machine word a TYPED leaf holds: the leaf itself, an `Int` word
    -- (D397) or a float pattern. No `Maybe`, so no default to be false about.
    leafWord : ∀ {sh n} → Path sh n → ⟦ sh ⟧S → ℕ
    leafWord here-int   z       = z
    leafWord here-flt   w       = w
    leafWord (go-fst p) (x , _) = leafWord p x
    leafWord (go-snd p) (_ , y) = leafWord p y

    leafWord-int : ∀ {sh} (tp : Path sh NInt) (inp : ⟦ sh ⟧S)
                 → leafWord tp inp ≡ readLeaf tp inp
    leafWord-int here-int   z       = refl
    leafWord-int (go-fst p) (x , _) = leafWord-int p x
    leafWord-int (go-snd p) (_ , y) = leafWord-int p y

    leafWord-flt : ∀ {sh} (tp : Path sh NFloat) (inp : ⟦ sh ⟧S)
                 → leafWord tp inp ≡ readLeaf tp inp
    leafWord-flt here-flt   w       = refl
    leafWord-flt (go-fst p) (x , _) = leafWord-flt p x
    leafWord-flt (go-snd p) (_ , y) = leafWord-flt p y

    -- | The call-site laid the argument out. Quantified over TYPED paths, which
    -- is the whole repair: the old statement claimed the concrete load equals
    -- the INTEGER reading at EVERY path, which is false at a float leaf — so a
    -- block with a float parameter could not satisfy its own precondition, and
    -- `Xmov-farg` could not be proved against it.
    R-input : ∀ {sh} → ArithAbsState sh → St → Set
    R-input {sh} s-abs s-conc =
      ∀ {n} (p : Path sh n)
      → pl s-conc ⌊ p ⌋ᴾ (flat-off p) ≡ leafWord p (ArithAbsState.input s-abs)

    -- | The one thing an instruction cannot say about itself: that its path
    -- lands on a leaf of the type it reads. The ISA is untyped BY DESIGN (the
    -- syntax is shape-free even where the semantics is not), so the fact
    -- travels beside the program rather than inside the instruction — which is
    -- what a well-formedness relation is for.
    --
    -- Discharged by construction: `compile-go` only ever emits these two from
    -- an `ainput`, which now holds a typed path.
    R-step-arg : ∀ {sh} (d : XReg) (tp : Path sh NInt) (s-abs : ArithAbsState sh) (s-conc : St)
               → R s-abs s-conc → R-input s-abs s-conc
               → R (exec-xinstr (XI.Xmov-arg d ⌊ tp ⌋ᴾ (flat-off tp)) s-abs) (e1 (XI.Xmov-arg d ⌊ tp ⌋ᴾ (flat-off tp)) s-conc)
    R-step-arg d tp s-abs s-conc r ri x w eq with x ≟x d
    ... | yes refl =
          sym (trans (rt-arg d ⌊ tp ⌋ᴾ (flat-off tp) s-conc)
              (trans (ri tp)
              (trans (leafWord-int tp (ArithAbsState.input s-abs))
              (trans (sym (cong maybe-zero (project-path tp (ArithAbsState.input s-abs))))
                     (just-injective (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))))))
    ... | no ¬eq = step-other (XI.Xmov-arg d ⌊ tp ⌋ᴾ (flat-off tp)) d x w s-abs s-conc refl r ¬eq eq

    -- | The float twin, and it is the SAME proof — which is the point. It was a
    -- postulate only because `R-input` could not describe a float leaf; now
    -- that it can, `rt-farg` (the concrete load is the same memory read as
    -- `rt-arg`'s) closes it exactly as `rt-arg` closes the integer one.
    R-step-farg : ∀ {sh} (d : XReg) (tp : Path sh NFloat) (s-abs : ArithAbsState sh) (s-conc : St)
                → R s-abs s-conc → R-input s-abs s-conc
                → R (exec-xinstr (XI.Xmov-farg d ⌊ tp ⌋ᴾ (flat-off tp)) s-abs) (e1 (XI.Xmov-farg d ⌊ tp ⌋ᴾ (flat-off tp)) s-conc)
    R-step-farg d tp s-abs s-conc r ri x w eq with x ≟x d
    ... | yes refl =
          sym (trans (rt-farg d ⌊ tp ⌋ᴾ (flat-off tp) s-conc)
              (trans (ri tp)
              (trans (leafWord-flt tp (ArithAbsState.input s-abs))
              (trans (sym (cong maybe-zero-f (projectF-path tp (ArithAbsState.input s-abs))))
                     (just-injective (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))))))
    ... | no ¬eq = step-other (XI.Xmov-farg d ⌊ tp ⌋ᴾ (flat-off tp)) d x w s-abs s-conc refl r ¬eq eq

    ----------------------------------------------------------------------
    -- Rf = R × R-scratch × R-input — the FULL relation and block simulation.
    ----------------------------------------------------------------------
    Rf : ∀ {sh} → ArithAbsState sh → St → Set
    Rf {sh} s-abs s-conc = R s-abs s-conc × R-scratch s-abs s-conc × R-input s-abs s-conc × WF sh s-conc

    -- The per-instruction step, TOTAL over XInstr. UNIFORM: the `yes` (x ≡ target)
    -- branch combines the abstract value inversion with `rt-<i>`; the `no` branch
    -- rides `r` through the abstract frame and `rf-other`. Reload/arg consume the
    -- R-scratch/R-input components; spill/out write no arith register (rf-other).
    ----------------------------------------------------------------------
    -- The float input leaf, PROVEN (was the one F4 residual).
    --
    -- It was a postulate because `R-input` could not describe a float leaf: it
    -- claimed the concrete load equals the INTEGER reading at every path, and a
    -- float leaf's bytes are a pattern. That was not a proof difficulty — the
    -- missing fact, which leaf a load reads, is decided by the PROGRAM and is
    -- not recoverable from a state relation.
    --
    -- Typed paths supply it: `ainput` carries a `Path sh n`, `compile-go`
    -- erases it into the untyped ISA, and `LoadOK` carries it alongside the
    -- program. `R-input` is then stated over typed paths and is true at BOTH
    -- leaf kinds, and the two step lemmas are the same proof twice.
    ----------------------------------------------------------------------

    R-step-full : ∀ {sh} (i : XInstr) → LoadOK sh i
                → (s-abs : ArithAbsState sh) (s-conc : St)
                → Rf s-abs s-conc → R (exec-xinstr i s-abs) (e1 i s-conc)
    -- PLAN 0.75 F4: the float register operations, PROVEN from the arch's
    -- `rt-f*` lemmas — the same two-branch shape as every integer instruction.
    R-step-full (XI.Xfadd-rr d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value (FA.fadd (float-format tn)) d src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-fadd d src s-conc))
    ... | no ¬eq = step-other (XI.Xfadd-rr d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xfsub-rr d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value (FA.fsub (float-format tn)) d src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-fsub d src s-conc))
    ... | no ¬eq = step-other (XI.Xfsub-rr d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xfmul-rr d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value (FA.fmul (float-format tn)) d src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-fmul d src s-conc))
    ... | no ¬eq = step-other (XI.Xfmul-rr d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xfsubr-rr d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value (FA.fsub (float-format tn)) src d s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-fsubr d src s-conc))
    ... | no ¬eq = step-other (XI.Xfsubr-rr d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xfneg-r d) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (un-value (FA.fneg (float-format tn)) d s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-fneg d s-conc))
    ... | no ¬eq = step-other (XI.Xfneg-r d) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xi2f-r d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (un-value (λ q → FA.i2f (float-format tn) (toℤ q)) src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-i2f d src s-conc))
    ... | no ¬eq = step-other (XI.Xi2f-r d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xmov-fimm d dc) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (sym (just-injective (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq)))
                           (sym (rt-fimm d dc s-conc))
    ... | no ¬eq = step-other (XI.Xmov-fimm d dc) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xmov-m-r d sc) lok s-abs s-conc (r , rsc , _ , _) = R-step-reload d sc s-abs s-conc r rsc
    R-step-full (XI.Xmov-r-m sc src) lok s-abs s-conc (r , _ , _) x w eq =
      trans (r x w eq) (sym (rf-other (XI.Xmov-r-m sc src) s-conc x (no-tgt-hyp (XI.Xmov-r-m sc src) refl)))
    R-step-full (XI.Xmov-arg d p k) (tp , refl , refl) s-abs s-conc (r , _ , ri , _) =
      R-step-arg d tp s-abs s-conc r ri
    R-step-full (XI.Xmov-farg d p k) (tp , refl , refl) s-abs s-conc (r , _ , ri , _) =
      R-step-farg d tp s-abs s-conc r ri
    R-step-full (XI.Xmov-out src) lok s-abs s-conc (r , _ , _) x w eq =
      trans (r x w eq) (sym (rf-other (XI.Xmov-out src) s-conc x (no-tgt-hyp (XI.Xmov-out src) refl)))
    R-step-full (XI.Xmov-imm d z) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (sym (just-injective (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq)))
                           (sym (rt-mov-imm d z s-conc))
    ... | no ¬eq = step-other (XI.Xmov-imm d z) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xmov-rr d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (r src w (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-mov-rr d src s-conc))
    ... | no ¬eq = step-other (XI.Xmov-rr d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xadd-rr d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value _⊕_ d src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-add d src s-conc))
    ... | no ¬eq = step-other (XI.Xadd-rr d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xsub-rr d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value _⊖_ d src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-sub d src s-conc))
    ... | no ¬eq = step-other (XI.Xsub-rr d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Ximul-rr d src) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value _⊗_ d src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-imul d src s-conc))
    ... | no ¬eq = step-other (XI.Ximul-rr d src) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xneg-r d) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (un-value ⊝_ d s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-neg d s-conc))
    ... | no ¬eq = step-other (XI.Xneg-r d) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xshl-rri d src imm) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (un-value (λ q → shlᵂ q imm) src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-shl d src imm s-conc))
    ... | no ¬eq = step-other (XI.Xshl-rri d src imm) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xdiv-rrr d a b) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value _/ˢ_ a b s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-div d a b s-conc))
    ... | no ¬eq = step-other (XI.Xdiv-rrr d a b) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xcmp-rrr o d a b) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value (cmp-bit (int-bits tn) o) a b s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-cmp o d a b s-conc))
    ... | no ¬eq = step-other (XI.Xcmp-rrr o d a b) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xfcmp-rrr o d a b) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value (fcmp-bit (float-format tn) o) a b s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-fcmp o d a b s-conc))
    ... | no ¬eq = step-other (XI.Xfcmp-rrr o d a b) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xfdiv-rrr d a b) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value (FA.fdiv (float-format tn)) a b s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-fdiv d a b s-conc))
    ... | no ¬eq = step-other (XI.Xfdiv-rrr d a b) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xrem-rrr d a b) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value _%ˢ_ a b s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-rem d a b s-conc))
    ... | no ¬eq = step-other (XI.Xrem-rrr d a b) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xdiv-safe-rrr d a b) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value _/ˢ_ a b s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-div-safe d a b s-conc))
    ... | no ¬eq = step-other (XI.Xdiv-safe-rrr d a b) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xrem-safe-rrr d a b) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (bin-value _%ˢ_ a b s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-rem-safe d a b s-conc))
    ... | no ¬eq = step-other (XI.Xrem-safe-rrr d a b) d x w s-abs s-conc refl r ¬eq eq
    R-step-full (XI.Xsdiv-pow2-rri d src imm) lok s-abs s-conc (r , _ , _) x w eq with x ≟x d
    ... | yes refl = trans (un-value (λ q → sdiv2ᵏ q imm) src s-abs s-conc w r (trans (sym (store-write-same (ArithAbsState.regs s-abs) (xreg-idx d) _)) eq))
                           (sym (rt-sdiv d src imm s-conc))
    ... | no ¬eq = step-other (XI.Xsdiv-pow2-rri d src imm) d x w s-abs s-conc refl r ¬eq eq

    -- The INPUT frame — R-input preservation. PROVED from `pl-inv` (the concrete
    -- input read is unchanged) + `input-unchanged` (the abstract input is unchanged).
    input-frame : ∀ {sh} (i : XInstr) (s-abs : ArithAbsState sh) (s-conc : St)
                → WF sh s-conc → IOk i → R-input s-abs s-conc → R-input (exec-xinstr i s-abs) (e1 i s-conc)
    input-frame i s-abs s-conc wf ok rin p =
      trans (pl-inv i s-conc wf ok p)
            (trans (rin p) (cong (leafWord p) (sym (input-unchanged i s-abs))))

    -- Same slot ⇒ same scratch address (XScratch eta: `sc = mk-scratch (slot sc)`).
    sa-slot-eq : ∀ s sc sc' → XScratch.slot sc ≡ XScratch.slot sc' → sa s sc ≡ sa s sc'
    sa-slot-eq s sc sc' slot≡ = cong (λ n → sa s (mk-scratch n)) slot≡

    -- The 15 NON-spill instructions leave both abstract scratch and concrete
    -- memory@scratch-addr untouched (scratch-unchanged + mem-keep), and the
    -- address is step-invariant (sa-inv) ⇒ R-scratch rides through unchanged.
    nonspill-sf : ∀ i (nsp : NonSpill i) {sh} (s-abs : ArithAbsState sh) (s-conc : St)
                → R-scratch s-abs s-conc → R-scratch (exec-xinstr i s-abs) (e1 i s-conc)
    nonspill-sf i nsp s-abs s-conc rsc sc w eq =
      trans (cong (λ a → mem (e1 i s-conc) a) (sa-inv i s-conc sc))
            (trans (mem-keep i s-conc (sa s-conc sc) nsp)
                   (rsc sc w (trans (sym (cong (λ σ → σ [ XScratch.slot sc ]) (scratch-unchanged i nsp s-abs))) eq)))

    -- The SCRATCH frame — R-scratch preservation. PROVED from the memory-effect
    -- primitives (+ R for the spill hit, whose new cell = the spilled register).
    scratch-frame : ∀ {sh} (i : XInstr) (s-abs : ArithAbsState sh) (s-conc : St)
                  → R s-abs s-conc → R-scratch s-abs s-conc
                  → R-scratch (exec-xinstr i s-abs) (e1 i s-conc)
    scratch-frame (XI.Xmov-r-m sc' src) s-abs s-conc r rsc sc w eq with XScratch.slot sc ≟ XScratch.slot sc'
    ... | yes slot≡ =
          trans (cong (λ a → mem (e1 (XI.Xmov-r-m sc' src) s-conc) a)
                      (trans (sa-inv (XI.Xmov-r-m sc' src) s-conc sc) (sa-slot-eq s-conc sc sc' slot≡)))
                (trans (mem-spill-hit sc' src s-conc)
                       (cong just (sym (r src w
                         (trans (sym (store-write-same (ArithAbsState.scratch s-abs) (XScratch.slot sc')
                                       (ArithAbsState.regs s-abs [ xreg-idx src ])))
                                (subst (λ n → (ArithAbsState.scratch s-abs [ XScratch.slot sc' ↦ ArithAbsState.regs s-abs [ xreg-idx src ] ]) [ n ] ≡ just w)
                                       slot≡ eq))))))
    ... | no slot≢ =
          trans (cong (λ a → mem (e1 (XI.Xmov-r-m sc' src) s-conc) a) (sa-inv (XI.Xmov-r-m sc' src) s-conc sc))
                (trans (mem-spill-miss sc' src s-conc (sa s-conc sc) (sa-inj s-conc sc sc' slot≢))
                       (rsc sc w (trans (sym (store-write-other (ArithAbsState.scratch s-abs) (XScratch.slot sc') (XScratch.slot sc)
                                               (ArithAbsState.regs s-abs [ xreg-idx src ]) (λ e → slot≢ (sym e)))) eq)))
    scratch-frame (XI.Xmov-imm d z) s-abs s-conc r rsc = nonspill-sf (XI.Xmov-imm d z) tt s-abs s-conc rsc
    scratch-frame (XI.Xmov-rr d src) s-abs s-conc r rsc = nonspill-sf (XI.Xmov-rr d src) tt s-abs s-conc rsc
    scratch-frame (XI.Xmov-m-r d sc) s-abs s-conc r rsc = nonspill-sf (XI.Xmov-m-r d sc) tt s-abs s-conc rsc
    scratch-frame (XI.Xmov-arg d p k) s-abs s-conc r rsc = nonspill-sf (XI.Xmov-arg d p k) tt s-abs s-conc rsc
    scratch-frame (XI.Xadd-rr d src) s-abs s-conc r rsc = nonspill-sf (XI.Xadd-rr d src) tt s-abs s-conc rsc
    scratch-frame (XI.Xsub-rr d src) s-abs s-conc r rsc = nonspill-sf (XI.Xsub-rr d src) tt s-abs s-conc rsc
    scratch-frame (XI.Ximul-rr d src) s-abs s-conc r rsc = nonspill-sf (XI.Ximul-rr d src) tt s-abs s-conc rsc
    scratch-frame (XI.Xneg-r d) s-abs s-conc r rsc = nonspill-sf (XI.Xneg-r d) tt s-abs s-conc rsc
    scratch-frame (XI.Xshl-rri d src imm) s-abs s-conc r rsc = nonspill-sf (XI.Xshl-rri d src imm) tt s-abs s-conc rsc
    scratch-frame (XI.Xdiv-rrr d a b) s-abs s-conc r rsc = nonspill-sf (XI.Xdiv-rrr d a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xcmp-rrr o d a b) s-abs s-conc r rsc = nonspill-sf (XI.Xcmp-rrr o d a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xfcmp-rrr o d a b) s-abs s-conc r rsc = nonspill-sf (XI.Xfcmp-rrr o d a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xfdiv-rrr d a b) s-abs s-conc r rsc = nonspill-sf (XI.Xfdiv-rrr d a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xrem-rrr d a b) s-abs s-conc r rsc = nonspill-sf (XI.Xrem-rrr d a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xdiv-safe-rrr d a b) s-abs s-conc r rsc = nonspill-sf (XI.Xdiv-safe-rrr d a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xrem-safe-rrr d a b) s-abs s-conc r rsc = nonspill-sf (XI.Xrem-safe-rrr d a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xsdiv-pow2-rri d src imm) s-abs s-conc r rsc = nonspill-sf (XI.Xsdiv-pow2-rri d src imm) tt s-abs s-conc rsc
    -- The float instructions write no memory, so they are all `nonspill-sf`.
    scratch-frame (XI.Xfadd-rr a b) s-abs s-conc r rsc = nonspill-sf (XI.Xfadd-rr a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xfsub-rr a b) s-abs s-conc r rsc = nonspill-sf (XI.Xfsub-rr a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xfmul-rr a b) s-abs s-conc r rsc = nonspill-sf (XI.Xfmul-rr a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xfsubr-rr a b) s-abs s-conc r rsc = nonspill-sf (XI.Xfsubr-rr a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xfneg-r a) s-abs s-conc r rsc = nonspill-sf (XI.Xfneg-r a) tt s-abs s-conc rsc
    scratch-frame (XI.Xi2f-r a b) s-abs s-conc r rsc = nonspill-sf (XI.Xi2f-r a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xmov-fimm a b) s-abs s-conc r rsc = nonspill-sf (XI.Xmov-fimm a b) tt s-abs s-conc rsc
    scratch-frame (XI.Xmov-farg a b k) s-abs s-conc r rsc = nonspill-sf (XI.Xmov-farg a b k) tt s-abs s-conc rsc
    scratch-frame (XI.Xmov-out src) s-abs s-conc r rsc = nonspill-sf (XI.Xmov-out src) tt s-abs s-conc rsc

    Rf-step : ∀ {sh} (i : XInstr) → LoadOK sh i → IOk i → (s-abs : ArithAbsState sh) (s-conc : St)
            → Rf s-abs s-conc → Rf (exec-xinstr i s-abs) (e1 i s-conc)
    Rf-step i lok ok s-abs s-conc rf@(rr₀ , rsc , rin , wf) =
      R-step-full i lok s-abs s-conc rf , scratch-frame i s-abs s-conc rr₀ rsc
      , input-frame i s-abs s-conc wf ok rin , wf-e1 i s-conc wf

    IOksWF : List XInstr → Set
    IOksWF []       = ⊤
    IOksWF (i ∷ is) = IOk i × IOksWF is

    -- The fold carries the program's `LoadsWF` and peels one `LoadOK` per
    -- instruction — the only place the program fact is consumed.
    Rf-sim : ∀ {sh} (xs : List XInstr) → LoadsWF sh xs → IOksWF xs
           → (s-abs : ArithAbsState sh) (s-conc : St)
           → Rf s-abs s-conc
           → Rf (exec-xprog xs s-abs) (eb xs s-conc)
    Rf-sim []       lw _ s-abs s-conc rf rewrite eb-nil s-conc = rf
    Rf-sim (i ∷ is) (lok , lw) (ok , oks) s-abs s-conc rf rewrite eb-cons i is s-conc =
      Rf-sim is lw oks (exec-xinstr i s-abs) (e1 i s-conc) (Rf-step i lok ok s-abs s-conc rf)

    ----------------------------------------------------------------------
    -- Rf at block entry (`init env`).
    ----------------------------------------------------------------------
    R-scratch-init : ∀ {sh} (env : ⟦ sh ⟧S) (s-conc : St) → R-scratch (init env) s-conc
    R-scratch-init env s-conc sc w eq = ⊥-elim (n≢j eq)

    Rf-init : ∀ {sh} (env : ⟦ sh ⟧S) (s-conc : St)
            → WF sh s-conc → R-input (init env) s-conc → Rf (init env) s-conc
    Rf-init env s-conc wf ri = R-init env s-conc , R-scratch-init env s-conc , ri , wf

    ----------------------------------------------------------------------
    -- THE ARITH-BLOCK VALUE THEOREM (top-down capstone).
    ----------------------------------------------------------------------
    -- `eb` over a concatenation (derived from the opaque `eb-nil`/`eb-cons`).
    eb-++ : ∀ xs ys s → eb (xs ++ ys) s ≡ eb ys (eb xs s)
    eb-++ []       ys s = cong (eb ys) (sym (eb-nil s))
    eb-++ (i ∷ is) ys s =
      trans (eb-cons i (is ++ ys) s)
            (trans (eb-++ is ys (e1 i s)) (cong (eb ys) (sym (eb-cons i is s))))

    -- The block ENDS with `Xmov-out XR0` (block-shape). Running it, the concrete
    -- result register holds the abstract output — PROVED: the final Xmov-out's
    -- concrete out-reg = arith-reg XR0's read (rt-out), which R ties to the
    -- abstract reg 0 = the block output (block-value-semM makes it defined).
    output-extract : ∀ {sh n} (e : MArithIR sh n) (env : ⟦ sh ⟧S) (s-conc : St)
      → R (exec-xprog (emit-program (compile-abs e)) (init env))
          (eb (emit-program (compile-abs e)) s-conc)
      → output-of (exec-xprog (emit-program (compile-abs e)) (init env))
          ≡ just (rr (eb (emit-program (compile-abs e)) s-conc) out-reg)
    output-extract {sh} e env s-conc R-end = trans (block-value-semM tn e env) (cong just body)
      where
        pre = emit-program (compile-go 0 e)
        aPre  = exec-xprog pre (init env)
        cPre  = eb pre s-conc
        blk≡ : exec-xprog (emit-program (compile-abs e)) (init env) ≡ exec-xinstr (XI.Xmov-out XR0) aPre
        blk≡ = trans (cong (λ p → exec-xprog p (init env)) (block-shape e))
                     (exec-xprog-++ pre (XI.Xmov-out XR0 ∷ []) (init env))
        ebk≡ : eb (emit-program (compile-abs e)) s-conc ≡ e1 (XI.Xmov-out XR0) cPre
        ebk≡ = trans (cong (λ p → eb p s-conc) (block-shape e))
                     (trans (eb-++ pre (XI.Xmov-out XR0 ∷ []) s-conc)
                            (trans (eb-cons (XI.Xmov-out XR0) [] cPre) (eb-nil (e1 (XI.Xmov-out XR0) cPre))))
        R' : R (exec-xinstr (XI.Xmov-out XR0) aPre) (e1 (XI.Xmov-out XR0) cPre)
        R' = subst₂ (λ a b → R a b) blk≡ ebk≡ R-end
        bvs' : ArithAbsState.regs aPre [ xreg-idx XR0 ] ≡ just (block-semM e tn (toWord tn sh env))
        bvs' = subst (λ t → output-of t ≡ just (block-semM e tn (toWord tn sh env))) blk≡ (block-value-semM tn e env)
        rr-eq : block-semM e tn (toWord tn sh env) ≡ rr (e1 (XI.Xmov-out XR0) cPre) (arith-reg XR0)
        rr-eq = R' XR0 (block-semM e tn (toWord tn sh env)) bvs'
        body : block-semM e tn (toWord tn sh env) ≡ rr (eb (emit-program (compile-abs e)) s-conc) out-reg
        body = trans (trans rr-eq (rf-other (XI.Xmov-out XR0) cPre XR0 (no-tgt-hyp (XI.Xmov-out XR0) refl)))
                     (sym (trans (cong (λ t → rr t out-reg) ebk≡) (rt-out XR0 cPre)))

    arith-block-correct : ∀ {sh n} (e : MArithIR sh n) (env : ⟦ sh ⟧S) (s-conc : St)
      → WF sh s-conc
      → IOksWF (emit-program (compile-abs e))
      → R-input (init env) s-conc
      → rr (eb (emit-program (compile-abs e)) s-conc) out-reg
          ≡ block-semM e tn (toWord tn sh env)
    arith-block-correct e env s-conc wf oks ri =
      just-injective
        (trans (sym (output-extract e env s-conc
                       (proj₁ (Rf-sim (emit-program (compile-abs e)) (compile-loads-abs e) oks (init env) s-conc (Rf-init env s-conc wf ri)))))
               (block-value-semM tn e env))
