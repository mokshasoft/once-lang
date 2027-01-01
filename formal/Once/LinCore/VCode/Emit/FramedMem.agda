-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedMem — plan 0.159 step 4a (3c) (x86-32's tree walks): ★ THE VCODE MACHINE'S STEP READS NO FRAME,
-- where the instruction is one of a loop that pushes (`Framed`: no push or pop itself, no call, no SigOp through the buffer)
-- and the names' words are no stack addresses (`Stop.NS`, the relation's `Joint.Run.ns`): at the memory with the pushed
-- frames on (`ontoM A`) it is the step without them, put back (`stepI-onto`), and so a whole step, jumps and branches with it
-- (`stepS-onto`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc)
open import Data.Nat.Properties using (_≟_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.Type using (fits-int; fits-float)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedMem (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where

open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.Core.Syntax fmt using (module Sig)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS; gate-ns)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS}
open FlatMachine {FS} using (FlatState; module FlatState; mkFlatFull; flat-step-straight; straight-at; gate-ok; tag-test; present)
open FlatState using (floc; falloc; fpc)
open LocState using (regs)
open ExecFinal {FS} using (exec-load-at-resolved; exec-store-at-resolved; live-size)
open AbstractExec {FS} using (exec-abstract; reg-guard; reg-rd; reg-in)
open Step {FS} {ℕ} _≟_ ldConst

-- a memory with the frames `A` for its own
ontoM : Frames → Mem → Mem
ontoM A (mem s al) = mem s (ontoA A al)

private
  toM : FlatState → Mem
  toM fs = mem (floc fs) (falloc fs)

  flat : Mem → FlatState
  flat (mem s al) = mkFlatFull s al 0 [] (SV-Tag 0) nothing

  run-flat : ∀ i fs → run i (toM fs) ≡ toM (flat-step-straight i fs)
  run-flat i fs = go (gate-ok i (floc fs) (falloc fs))
    where
      go : ∀ b → (if b then mem (proj₁ (exec-abstract i (floc fs) (falloc fs))) (proj₂ (exec-abstract i (floc fs) (falloc fs))) else faultM (toM fs))
               ≡ toM (straight-at b i fs)
      go true  = refl
      go false = refl

-- ★ a flat instruction that steps alike with the frames on
run-onto : ∀ i A m → flat-step-straight i (onto A (flat m)) ≡ onto A (flat-step-straight i (flat m)) → run i (ontoM A m) ≡ ontoM A (run i m)
run-onto i A (mem s al) e =
  trans (run-flat i (onto A (flat (mem s al)))) (trans (cong toM e) (sym (cong (ontoM A) (run-flat i (flat (mem s al))))))

private
  load-ns : ∀ A k x m → NS x → run (load-at k) (withI x (ontoM A m)) ≡ ontoM A (run (load-at k) (withI x m))
  load-ns A k x (mem s al) n = run-onto (load-at k) A (withI x (mem s al))
    (cong (λ g → record fs { floc = reg-guard (reg-rd s′ Input1 ∧ reg-in Output) s′ (exec-load-at-resolved k Output g s′) ; falloc = ontoA A al ; fpc = 1 })
          (trans (gate-ns n (ontoA A al) k) (sym (gate-ns n al k))))
    where
      s′ = record s { regs = writeReg (regs s) Input1 x }
      fs = flat (mem s′ al)

  store-ns : ∀ A k x y m → NS x → run (store-at k) (withO y (withI x (ontoM A m))) ≡ ontoM A (run (store-at k) (withO y (withI x m)))
  store-ns A k x y (mem s al) n = run-onto (store-at k) A (withO y (withI x (mem s al)))
    (cong (λ g → record fs { floc = reg-guard (reg-rd s′ Output ∧ reg-rd s′ Input1) s′ (exec-store-at-resolved (live-size al) k g y s′) ; falloc = ontoA A al ; fpc = 1 })
          (trans (gate-ns n (ontoA A al) k) (sym (gate-ns n al k))))
    where
      s′ = record s { regs = writeReg (writeReg (regs s) Input1 x) Output y }
      fs = flat (mem s′ al)

-- ★ the instructions of a loop that pushes, the pushes and pops apart
data Framed : VIns ℕ → Set where
  f-mov   : ∀ d s → Framed (vmov d s)
  f-ld    : ∀ d p j → Framed (vld d p j)
  f-st    : ∀ p j s → Framed (vst p j s)
  f-addr  : ∀ d p j → Framed (vaddr d p j)
  f-alloc : ∀ d j → Framed (valloc d j)
  f-freec : ∀ f l j → Framed (vfreec f l j)
  f-lit   : ∀ {b} d (v : Lit b) → NoFrame (ldConst v) → Framed (vlit d v)
  f-tag   : ∀ d t → Framed (vtag d t)
  f-code  : ∀ d ℓ → Framed (vcode d ℓ)
  f-z     : ∀ d s → Framed (vz d s)
  f-nz    : ∀ d s → Framed (vnz d s)
  f-bumpt : ∀ d j → Framed (vbumpt d j)
  f-room  : ∀ n → Framed (vroom n)
  f-fits  : Framed vfits
  f-op    : ∀ s as rs → pureW s ≡ true → Framed (vop s as rs)

-- the names' words
NSE : Env → Set
NSE e = ∀ n w → e n ≡ just w → NS w

private
  OntoP : Frames → Env × Mem → Env × Mem
  OntoP A (e , m) = e , ontoM A m

  use-onto : ∀ {X : Set} (G : X → X) (o : Maybe W) {k k′ : W → X} {d d′ : X}
           → (∀ x → o ≡ just x → k′ x ≡ G (k x)) → d′ ≡ G d → maybe′ k′ d′ o ≡ G (maybe′ k d o)
  use-onto G (just x) a b = a x refl
  use-onto G nothing  a b = b

  nam : ∀ A d e m {m′} → m′ ≡ ontoM A m → named d e m′ ≡ OntoP A (named d e m)
  nam A d e m refl = refl

-- (a tag's or a pointer's is refused alike)
nz-onto : ∀ A x m → nzRun x (ontoM A m) ≡ ontoM A (nzRun x m)
nz-onto A (SV-Lit fits-int v)   m = run-onto (instr-reg-op out-nz) A (withO (SV-Lit fits-int v) m) (nf-nz A (flat (withO (SV-Lit fits-int v) m)))
nz-onto A (SV-Lit fits-float v) m = refl
nz-onto A (SV-Tag t)            m = refl
nz-onto A (SV-Ptr l)            m = refl
nz-onto A (SV-Code c)           m = refl

-- ★ one instruction
stepI-onto : ∀ A {i} → Framed i → ∀ e m → NSE e → stepI i e (ontoM A m) ≡ OntoP A (stepI i e m)
stepI-onto A (f-mov d s)     e m n = use-onto (OntoP A) (e s) (λ x q → refl) refl
stepI-onto A (f-ld d p j)    e m n = use-onto (OntoP A) (e p) (λ x q → nam A d e (run (load-at j) (withI x m)) (load-ns A j x m (n p x q))) refl
stepI-onto A (f-st p j s)    e m n =
  use-onto (OntoP A) (e p) (λ x q → use-onto (OntoP A) (e s) (λ y r → cong (e ,_) (store-ns A j x y m (n p x q))) refl) refl
stepI-onto A (f-addr d p j)  e m n =
  use-onto (OntoP A) (e p) (λ x q → nam A d e (run (addr-at j) (withI x m)) (run-onto (addr-at j) A (withI x m) (nf-addr Input1 j Output A (flat (withI x m))))) refl
stepI-onto A (f-alloc d j)   e m n = nam A d e (run (instr-alloc-heap Output j) m) (run-onto (instr-alloc-heap Output j) A m (nf-alloc Output j A (flat m)))
stepI-onto A (f-freec f l j) e m n =
  use-onto (OntoP A) (e f) (λ x q → use-onto (OntoP A) (e l) (λ y r →
    cong (e ,_) (run-onto (instr-free-chain j Output Input1) A (withI y (withO x m)) (nf-chain j Output Input1 A (flat (withI y (withO x m)))))) refl) refl
stepI-onto A (f-lit d v nf)  e m n = nam A d e (run (ldConst v) m) (run-onto (ldConst v) A m (nf A (flat m)))
stepI-onto A (f-tag d t)     e m n = nam A d e (run (instr-load-tag-lit t) m) (run-onto (instr-load-tag-lit t) A m (nf-tag t Output A (flat m)))
stepI-onto A (f-code d ℓ)    e m n = nam A d e (run (instr-load-code-addr ℓ) m) (run-onto (instr-load-code-addr ℓ) A m (nf-code ℓ Output A (flat m)))
stepI-onto A (f-z d s)       e m n =
  use-onto (OntoP A) (e s) (λ x q → nam A d e (run (instr-reg-op out-z) (withO x m)) (run-onto (instr-reg-op out-z) A (withO x m) (nf-z A (flat (withO x m))))) refl
stepI-onto A (f-nz d s)      e m n = use-onto (OntoP A) (e s) (λ x q → nam A d e (nzRun x m) (nz-onto A x m)) refl
stepI-onto A (f-bumpt d j)   e m n = nam A d e (run (instr-list (l-bumpt Output j)) m) (run-onto (instr-list (l-bumpt Output j)) A m (nf-bumpt Output j A (flat m)))
stepI-onto A (f-room k)      e m n = cong (e ,_) (run-onto (instr-list (l-room k)) A m (nf-room k A (flat m)))
stepI-onto A f-fits          e m n = cong (e ,_) (run-onto (instr-list l-fits) A m (nf-fits A (flat m)))
stepI-onto A (f-op s as rs w) e m n = go (gets e as)
  where
    word : ∀ ws → vopRun s ws (length rs) (ontoM A m) ≡ (proj₁ (vopRun s ws (length rs) m) , ontoM A (proj₂ (vopRun s ws (length rs) m)))
    word ws = trans (at (ontoM A m)) (trans (val (present (decodeWs (SigOpInfo.baseA (Sig.info s)) ws)))
                                            (sym (cong (λ r → proj₁ r , ontoM A (proj₂ r)) (at m))))
      where
        at : ∀ m′ → vopRun s ws (length rs) m′ ≡ wordRun s ws m′
        at m′ = cong (λ b → if b then wordRun s ws m′ else opRun s ws (length rs) m′) w
        val : ∀ b → (wAns s ws ∷ [] , (if b then ontoM A m else faultM (ontoM A m))) ≡ (wAns s ws ∷ [] , ontoM A (if b then m else faultM m))
        val true  = refl
        val false = refl
    go : ∀ o → maybe′ (λ ws → let r = vopRun s ws (length rs) (ontoM A m) in sets e rs (proj₁ r) , proj₂ r) (e , faultM (ontoM A m)) o
             ≡ OntoP A (maybe′ (λ ws → let r = vopRun s ws (length rs) m in sets e rs (proj₁ r) , proj₂ r) (e , faultM m) o)
    go (just ws) = cong (λ r → sets e rs (proj₁ r) , proj₂ r) (word ws)
    go nothing   = refl

-- ★★ A STEP OF THE MACHINE
module _ (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Machine {FS} {ℕ} _≟_ ldConst fr using (VState; vstate; module VState; stepS; jumpS; faultS; blockAt)

  ontoV : Frames → VState → VState
  ontoV A σ = record σ { vmem = ontoM A (VState.vmem σ) }

  -- code that steps so: an instruction above, a jump, a branch
  data FramedC : VCode ℕ → Set where
    c-ins : ∀ {i c} → Framed i → FramedC (i ⨾ c)
    c-jump : ∀ {l as} → FramedC (jmp l as)
    c-brt : ∀ {t l₀ a₀ l₁ a₁} → FramedC (brt t l₀ a₀ l₁ a₁)

  private
    halt-onto : ∀ A σ {x x′} → x′ ≡ ontoV A x
              → (if LocState.halted (Mem.loc (VState.vmem σ)) then ontoV A σ else x′) ≡ ontoV A (if LocState.halted (Mem.loc (VState.vmem σ)) then σ else x)
    halt-onto A σ refl = go (LocState.halted (Mem.loc (VState.vmem σ)))
      where
        go : ∀ b {x} → (if b then ontoV A σ else ontoV A x) ≡ ontoV A (if b then σ else x)
        go true  = refl
        go false = refl

    jump-onto : ∀ A σ l as → jumpS (ontoV A σ) l as ≡ ontoV A (jumpS σ l as)
    jump-onto A σ l as = bl (blockAt (VState.blocks σ) l)
      where
        ws : ∀ b (o : Maybe (List W)) → maybe′ (λ v → record (ontoV A σ) { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) v }) (faultS (ontoV A σ)) o
                                      ≡ ontoV A (maybe′ (λ v → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) v }) (faultS σ) o)
        ws b (just v) = refl
        ws b nothing  = refl
        bl : ∀ o → maybe′ (λ b → maybe′ (λ v → record (ontoV A σ) { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) v }) (faultS (ontoV A σ)) (gets (VState.env σ) as))
                          (faultS (ontoV A σ)) o
                 ≡ ontoV A (maybe′ (λ b → maybe′ (λ v → record σ { code = VBlock.body b ; env = sets (VState.env σ) (VBlock.params b) v }) (faultS σ) (gets (VState.env σ) as)) (faultS σ) o)
        bl (just b) = ws b (gets (VState.env σ) as)
        bl nothing  = refl

    ins-onto : ∀ A {i c} → Framed i → ∀ frm bl e m st → NSE e
             → stepS P (vstate frm bl (i ⨾ c) e (ontoM A m) st) ≡ ontoV A (stepS P (vstate frm bl (i ⨾ c) e m st))
    ins-onto A {i} {c} F frm bl e m st n = at F (cong (λ r → vstate frm bl c (proj₁ r) (proj₂ r) st) (stepI-onto A F e m n))
      where
        σ = vstate frm bl (i ⨾ c) e m st
        R : Mem → VState
        R m′ = let r = stepI i e m′ in vstate frm bl c (proj₁ r) (proj₂ r) st
        at : Framed i → R (ontoM A m) ≡ ontoV A (R m) → stepS P (ontoV A σ) ≡ ontoV A (stepS P σ)
        at (f-mov _ _)     q = halt-onto A σ q
        at (f-ld _ _ _)    q = halt-onto A σ q
        at (f-st _ _ _)    q = halt-onto A σ q
        at (f-addr _ _ _)  q = halt-onto A σ q
        at (f-alloc _ _)   q = halt-onto A σ q
        at (f-freec _ _ _) q = halt-onto A σ q
        at (f-lit _ _ _)   q = halt-onto A σ q
        at (f-tag _ _)     q = halt-onto A σ q
        at (f-code _ _)    q = halt-onto A σ q
        at (f-z _ _)       q = halt-onto A σ q
        at (f-nz _ _)      q = halt-onto A σ q
        at (f-bumpt _ _)   q = halt-onto A σ q
        at (f-room _)      q = halt-onto A σ q
        at f-fits          q = halt-onto A σ q
        at (f-op _ _ _ _)  q = halt-onto A σ q

  stepS-onto : ∀ A {σ} → FramedC (VState.code σ) → NSE (VState.env σ) → stepS P (ontoV A σ) ≡ ontoV A (stepS P σ)
  stepS-onto A {vstate frm bl (i ⨾ c) e m st}         (c-ins F) n = ins-onto A F frm bl e m st n
  stepS-onto A {σ@(vstate frm bl (jmp l as) e m st)}  c-jump    n = halt-onto A σ (jump-onto A σ l as)
  stepS-onto A {σ@(vstate frm bl (brt t l₀ a₀ l₁ a₁) e m st)} c-brt n = halt-onto A σ (by (e t))
    where
      two : ∀ (o : Maybe Bool) → maybe′ (λ z → if z then jumpS (ontoV A σ) l₀ a₀ else jumpS (ontoV A σ) l₁ a₁) (faultS (ontoV A σ)) o
                               ≡ ontoV A (maybe′ (λ z → if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) (faultS σ) o)
      two (just true)  = jump-onto A σ l₀ a₀
      two (just false) = jump-onto A σ l₁ a₁
      two nothing      = refl
      by : ∀ o → maybe′ (λ x → maybe′ (λ z → if z then jumpS (ontoV A σ) l₀ a₀ else jumpS (ontoV A σ) l₁ a₁) (faultS (ontoV A σ)) (tag-test (just x)))
                        (faultS (ontoV A σ)) o
               ≡ ontoV A (maybe′ (λ x → maybe′ (λ z → if z then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) (faultS σ) (tag-test (just x))) (faultS σ) o)
      by (just x) = two (tag-test (just x))
      by nothing  = refl
