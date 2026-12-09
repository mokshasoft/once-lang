-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.ListCopy.Round (was `VCopyRound`, T4b) — plan 0.159 R2b (D740): ★ ONE ROUND OF A
-- LIST'S FORWARD COPY ON THE MACHINE (`VCode.Compile.Lower.copyL lay-null`'s `L` and
-- `Lstep`). At the loop's head `L(f, pv, s)` with `s` an old cons cell's
-- pointer: the branch to `Lstep`, the old cell's words loaded, a fresh
-- cell (the counter's block) allocated and filled with them, the previous
-- new cell's link patched to it, the jump back to `L(f, c′, link)`. And
-- the exit: `s` the null word, `Lend` then `X` with `x` the first cell's
-- word. Only the machine: the names, the heap, the allocator.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool using (Bool; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (Maybe; just; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁)
open import Data.Unit.Base using (tt)
import Data.List.Properties
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)

module Once.LinCore.VCode.Sim.ListCopy.Round
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; brt; jmp; valloc; vst; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; ldN; stN; cellLink; module Lowering)
open import Once.LinCore.VCode.Sim.ListCopy.Placement fmt ans bw using (sizeC-self; sizeC-miss)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.ResidueLowering
import Once.LinCore.VCode.Trace.StraightCopy

module CR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS; faultS; Susp)
  open Lowering U ncty using (seqI; nth)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷; gets-∷⁺; gets-cong; set-miss; set-hit; sets-miss)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (step-run; steps-+; ldN-run; stN-run; st-step; alloc-step; allocM; stM; inb; wh-hit; wh-miss)
  open FlatMachine {FS} using (tag-test)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-1; pre; Str)
  open Once.LinCore.VCode.Trace.ResidueLowering.SL fmt bw {FS} ldConst fr P U ncty using (seqI-pre)
  open Once.LinCore.VCode.Trace.StraightCopy.TS fmt bw {FS} ldConst fr P using (tr-eq; tr-len; tr-pre; str-++; str-ldN; str-stN; len-ldN; len-stN)

  -- a stretch of loads, a run of stores: its length
  len-round : ∀ a b → (a + suc (b + 1)) + 1 ≡ a + suc (b + 2)
  len-round a b = trans (Data.Nat.Properties.+-assoc a (suc (b + 1)) 1) (cong (λ z → a + suc z) (Data.Nat.Properties.+-assoc b 1 1))

  heapOf : Mem → HeapLocation → Maybe W
  heapOf m = LocState.heapMem (Mem.loc m)

  nxOf : Mem → ℕ
  nxOf m = AllocState.next-heap-ref (Mem.alloc m)

  logOf : Mem → _
  logOf m = LocState.ev-log (Mem.loc m)

  haltOf : Mem → Bool
  haltOf m = LocState.halted (Mem.loc m)

  -- an allocation's allocator: the counter's block of `k` words, the counter bumped
  alA : ℕ → AllocState {FS} → AllocState {FS}
  alA k al = record al { next-heap-ref = suc (AllocState.next-heap-ref al)
                       ; block-size = size-with k (AllocState.next-heap-ref al) (AllocState.block-size al) }

  seqI-++ : ∀ as bs k → seqI (as ++ bs) k ≡ seqI as (seqI bs k)
  seqI-++ []       bs k = refl
  seqI-++ (i ∷ as) bs k = cong (i ⨾_) (seqI-++ as bs k)

  -- words where a cell's locations agree
  at-move : ∀ (H H′ : HeapLocation → Maybe W) i o ws → (∀ k → H′ (cellLoc i k) ≡ H (cellLoc i k)) → At H i o ws → At H′ i o ws
  at-move H H′ i o []       eq _        = _
  at-move H H′ i o (w ∷ ws) eq (hw , a) = trans (eq o) hw , at-move H H′ i (suc o) ws eq a

  -- two cells' locations differ
  loc-ne : ∀ p q k j → ¬ p ≡ q → ¬ cellLoc (0 , p) k ≡ cellLoc (0 , q) j
  loc-ne p q k j ne e = ne (cong (ref-of {FS}) e)

  -- the first name's word
  hd-of : ∀ e ys {w ws} → gets e ys ≡ just (w ∷ ws) → e (nth ys 0) ≡ just w
  hd-of e []       ()
  hd-of e (y ∷ ys) g = go (gets-∷ e y ys g)
    where
      go : ∀ {w ws} → (Σ W λ v → Σ (List W) λ vs → w ∷ ws ≡ v ∷ vs × e y ≡ just v × gets e ys ≡ just vs) → e y ≡ just w
      go (v , vs , refl , ey , _) = ey

  ----------------------------------------------------------------------
  -- control: a branch, a jump
  ----------------------------------------------------------------------

  brt-go : ∀ frm bl sk t l₀ a₀ l₁ a₁ (e : Env) m {w z} → e t ≡ just w → tag-test (just w) ≡ just z → haltOf m ≡ false
         → stepS P (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m sk)
           ≡ (if z then jumpS (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m sk) l₀ a₀ else jumpS (vstate frm bl (brt t l₀ a₀ l₁ a₁) e m sk) l₁ a₁)
  brt-go frm bl sk t l₀ a₀ l₁ a₁ e m et tg h =
    trans (step-run refl h)
      (trans (cong (maybe′ (λ x → maybe′ (λ z′ → if z′ then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) _ (tag-test (just x))) _) et)
             (cong (maybe′ (λ z′ → if z′ then jumpS σ l₀ a₀ else jumpS σ l₁ a₁) _) tg))
    where σ = vstate frm bl (brt t l₀ a₀ l₁ a₁) e m sk

  jump-go : ∀ (σ : VState) l as {ps c ws} → blockAt (VState.blocks σ) l ≡ just (vblock ps c) → gets (VState.env σ) as ≡ just ws
          → jumpS σ l as ≡ record σ { code = c ; env = sets (VState.env σ) ps ws }
  jump-go σ l as {ps} {c} eb eg =
    trans (cong (maybe′ (λ b′ → maybe′ (λ ws′ → record σ { code = VBlock.body b′ ; env = sets (VState.env σ) (VBlock.params b′) ws′ })
                                       (faultS σ) (gets (VState.env σ) as)) (faultS σ)) eb)
          (cong (maybe′ (λ ws′ → record σ { code = c ; env = sets (VState.env σ) ps ws′ }) (faultS σ)) eg)

  jmp-go : ∀ frm bl sk l as (e : Env) m → haltOf m ≡ false
         → stepS P (vstate frm bl (jmp l as) e m sk) ≡ jumpS (vstate frm bl (jmp l as) e m sk) l as
  jmp-go frm bl sk l as e m h = step-run refl h

  ----------------------------------------------------------------------
  -- ★ the loop's code, at fixed names, labels and frame
  ----------------------------------------------------------------------

  module R (frm : ℕ) (bl : List (VBlock ℕ)) (sk : List Susp) (lL lS lE lX : ℕ)
           (f pv s f′ pv′ s′ c′ f″ x : ℕ) (ys : Nm) (cw : ℕ) (cX : VCode ℕ) where

    bodyL : VCode ℕ
    bodyL = brt s lE (f ∷ []) lS (f ∷ pv ∷ s ∷ [])

    Jmp : VCode ℕ
    Jmp = jmp lL (f′ ∷ c′ ∷ nth ys cellLink ∷ [])

    bodyS : VCode ℕ
    bodyS = seqI (ldN s′ 0 ys ++ valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []) Jmp

    atL : Env → Mem → VState
    atL e m = vstate frm bl bodyL e m sk

    atX : Env → Mem → VState
    atX e m = vstate frm bl cX e m sk

    -- the step's code after its loads
    K₁ : VCode ℕ
    K₁ = valloc c′ cw ⨾ seqI (stN c′ 0 ys) (vst pv′ cellLink c′ ⨾ Jmp)

    bodyS≡ : bodyS ≡ seqI (ldN s′ 0 ys) K₁
    bodyS≡ = trans (seqI-++ (ldN s′ 0 ys) (valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []) Jmp)
                   (cong (λ z → seqI (ldN s′ 0 ys) (valloc c′ cw ⨾ z)) (seqI-++ (stN c′ 0 ys) (vst pv′ cellLink c′ ∷ []) Jmp))

    -- the round's steps: the branch, the loads, the allocation, the stores, the link, the jump
    rN : ℕ
    rN = suc (length ys + suc (length ys + 2))

    module H (bL : blockAt bl lL ≡ just (vblock (f ∷ pv ∷ s ∷ []) bodyL))
             (bS : blockAt bl lS ≡ just (vblock (f′ ∷ pv′ ∷ s′ ∷ []) bodyS))
             (bE : blockAt bl lE ≡ just (vblock (f″ ∷ []) (jmp lX (f″ ∷ []))))
             (bX : blockAt bl lX ≡ just (vblock (x ∷ []) cX))
             (d-fpv : ¬ f ≡ pv) (d-fs : ¬ f ≡ s) (d-pvs : ¬ pv ≡ s)
             (d-f′pv′ : ¬ f′ ≡ pv′) (d-f′s′ : ¬ f′ ≡ s′) (d-pv′s′ : ¬ pv′ ≡ s′) (d-c′pv′ : ¬ c′ ≡ pv′) (d-c′f′ : ¬ c′ ≡ f′)
             (s′ys : All (λ y → ¬ s′ ≡ y) ys) (c′ys : All (λ y → ¬ c′ ≡ y) ys)
             (pv′ys : All (λ y → ¬ pv′ ≡ y) ys) (f′ys : All (λ y → ¬ f′ ≡ y) ys)
             (rdY : ∀ e ws → length ws ≡ length ys → gets (sets e ys ws) ys ≡ just ws)
             (cL : ℕ) (ge : All (cL ≤_) (f ∷ pv ∷ s ∷ f′ ∷ pv′ ∷ s′ ∷ c′ ∷ f″ ∷ x ∷ [])) (geY : All (cL ≤_) ys)
             (lys : length ys ≤ cw) (cw1 : 1 ≤ cw) where

      private
        lt-ne : ∀ {k y} → k < cL → cL ≤ y → ¬ k ≡ y
        lt-ne kc cy = Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans kc cy)

        gk : ∀ {a} → a ∈ (f ∷ pv ∷ s ∷ f′ ∷ pv′ ∷ s′ ∷ c′ ∷ f″ ∷ x ∷ []) → cL ≤ a
        gk q = Data.List.Relation.Unary.All.lookup ge q

      -- ★ the exit: the null word, `Lend`, then `X` with `x` bound to the first cell's word
      endEnv : Env → W → Env
      endEnv e wF = set (set e f″ wF) x wF

      endL : ∀ e m wF → e f ≡ just wF → e s ≡ just (SV-Tag 0) → haltOf m ≡ false
           → stepsS P 2 (atL e m) ≡ atX (endEnv e wF) m
      endL e m wF ef es h =
        trans (cong (stepS P) E₁)
              (trans (jmp-go frm bl sk lX (f″ ∷ []) (set e f″ wF) m h)
                     (jump-go (vstate frm bl (jmp lX (f″ ∷ [])) (set e f″ wF) m sk) lX (f″ ∷ []) bX
                              (gets-∷⁺ (set e f″ wF) f″ [] (set-hit e f″ wF) refl)))
        where
          E₁ : stepS P (atL e m) ≡ vstate frm bl (jmp lX (f″ ∷ [])) (set e f″ wF) m sk
          E₁ = trans (brt-go frm bl sk s lE (f ∷ []) lS (f ∷ pv ∷ s ∷ []) e m es refl h)
                     (jump-go (atL e m) lE (f ∷ []) bE (gets-∷⁺ e f [] ef refl))

      -- ★ (D744) the exit's trace: a branch, a jump
      endL-tr : ∀ e m wF → e f ≡ just wF → e s ≡ just (SV-Tag 0) → haltOf m ≡ false → Tr 2 (atL e m)
      endL-tr e m wF ef es h = tr-step (λ _ → tt) (tr-eq E₁ (tr-1 (λ _ → tt)))
        where
          E₁ : stepS P (atL e m) ≡ vstate frm bl (jmp lX (f″ ∷ [])) (set e f″ wF) m sk
          E₁ = trans (brt-go frm bl sk s lE (f ∷ []) lS (f ∷ pv ∷ s ∷ []) e m es refl h)
                     (jump-go (atL e m) lE (f ∷ []) bE (gets-∷⁺ e f [] ef refl))

      endEnv-x : ∀ e wF → endEnv e wF x ≡ just wF
      endEnv-x e wF = set-hit (set e f″ wF) x wF

      endEnv-keep : ∀ e wF k → k < cL → endEnv e wF k ≡ e k
      endEnv-keep e wF k kc =
        trans (set-miss (set e f″ wF) x wF k (lt-ne kc (gk (there (there (there (there (there (there (there (there (here refl))))))))))))
              (set-miss e f″ wF k (lt-ne kc (gk (there (there (there (there (there (there (there (here refl)))))))))))

      ----------------------------------------------------------------------
      -- ★ a round
      ----------------------------------------------------------------------

      record Round (e : Env) (m : Mem) (wF : W) (p : ℕ) (w₀ : W) (rest : List W) : Set where
        field
          e₆   : Env
          m₅   : Mem
          run  : stepsS P rN (atL e m) ≡ atL e₆ m₅
          ef   : e₆ f ≡ just wF
          epv  : e₆ pv ≡ just (cellPtr (0 , nxOf m))
          es   : e₆ s ≡ just w₀
          keep : ∀ k → k < cL → e₆ k ≡ e k
          hp   : heapOf m₅ (cellLoc (0 , p) 0) ≡ just (cellPtr (0 , nxOf m))
          hnx  : At (heapOf m₅) (0 , nxOf m) 0 (w₀ ∷ rest)
          hot  : ∀ hl → ¬ ref-of {FS} hl ≡ nxOf m → ¬ hl ≡ cellLoc (0 , p) 0 → heapOf m₅ hl ≡ heapOf m hl
          al   : Mem.alloc m₅ ≡ alA cw (Mem.alloc m)
          hal  : haltOf m₅ ≡ false
          lg   : logOf m₅ ≡ logOf m
          -- ★ (D744) the round's trace: the branch, then a plain stretch to the jump
          tr   : Tr rN (atL e m)

      round : ∀ e m wF p b w₀ rest
            → e f ≡ just wF → e pv ≡ just (cellPtr (0 , p)) → e s ≡ just (cellPtr (0 , b))
            → At (heapOf m) (0 , b) 0 (w₀ ∷ rest) → length (w₀ ∷ rest) ≡ length ys
            → AllocState.freed (Mem.alloc m) p ≡ false → AllocState.block-size (Mem.alloc m) p ≡ cw → p < nxOf m
            → AllocState.freed (Mem.alloc m) (nxOf m) ≡ false
            → haltOf m ≡ false
            → Round e m wF p w₀ rest
      round e m wF p b w₀ rest ef epv es atb len frp szp pnx frn h = record
        { e₆ = e₆ ; m₅ = m₅
        ; run = RUN
        ; ef = trans (set-miss (set (set e₃ f wF) pv ptrN₂) s w₀ f d-fs)
                     (trans (set-miss (set e₃ f wF) pv ptrN₂ f d-fpv) (set-hit e₃ f wF))
        ; epv = subst (λ z → e₆ pv ≡ just (cellPtr (0 , z))) nxeq
                  (trans (set-miss (set (set e₃ f wF) pv ptrN₂) s w₀ pv d-pvs) (set-hit (set e₃ f wF) pv ptrN₂))
        ; es = set-hit (set (set e₃ f wF) pv ptrN₂) s w₀
        ; keep = KEEP
        ; hp = subst (λ z → heapOf m₅ (cellLoc (0 , p) 0) ≡ just (cellPtr (0 , z))) nxeq
                 (wh-hit (heapOf m₄) (cellLoc (0 , p) cellLink) ptrN₂)
        ; hnx = subst (λ z → At (heapOf m₅) (0 , z) 0 (w₀ ∷ rest)) nxeq
                  (at-move (heapOf m₄) (heapOf m₅) (0 , nx₂) 0 (w₀ ∷ rest)
                     (λ k → wh-miss (heapOf m₄) (cellLoc (0 , p) cellLink) ptrN₂ (cellLoc (0 , nx₂) k)
                              (loc-ne p nx₂ cellLink k (Data.Nat.Properties.<⇒≢ p<nx₂)))
                     at₄)
        ; hot = HOT
        ; al = trans am₄ (cong (alA cw) am₂)
        ; hal = h₄
        ; lg = trans lg₄ lg₂
        ; tr = TR }
        where
          ptrP = cellPtr (0 , p)
          ptrB = cellPtr (0 , b)
          e₁ : Env
          e₁ = set (set (set e f′ wF) pv′ ptrP) s′ ptrB
          e₁s′ : e₁ s′ ≡ just ptrB
          e₁s′ = set-hit (set (set e f′ wF) pv′ ptrP) s′ ptrB
          e₁pv′ : e₁ pv′ ≡ just ptrP
          e₁pv′ = trans (set-miss (set (set e f′ wF) pv′ ptrP) s′ ptrB pv′ d-pv′s′) (set-hit (set e f′ wF) pv′ ptrP)
          e₁f′ : e₁ f′ ≡ just wF
          e₁f′ = trans (set-miss (set (set e f′ wF) pv′ ptrP) s′ ptrB f′ d-f′s′)
                       (trans (set-miss (set e f′ wF) pv′ ptrP f′ d-f′pv′) (set-hit e f′ wF))
          -- 1: the branch to the step
          E₁ : stepS P (atL e m) ≡ vstate frm bl bodyS e₁ m sk
          E₁ = trans (brt-go frm bl sk s lE (f ∷ []) lS (f ∷ pv ∷ s ∷ []) e m es refl h)
                     (jump-go (atL e m) lS (f ∷ pv ∷ s ∷ []) bS
                              (gets-∷⁺ e f (pv ∷ s ∷ []) ef (gets-∷⁺ e pv (s ∷ []) epv (gets-∷⁺ e s [] es refl))))
          -- the trace: the branch, then `bodyS` (plain) to the jump
          isT : List (VIns ℕ)
          isT = valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []
          isS : List (VIns ℕ)
          isS = ldN s′ 0 ys ++ isT
          STR : Str isS Jmp
          STR = str-++ (ldN s′ 0 ys) isT Jmp (str-ldN s′ 0 ys (pre isT Jmp) tt)
                  (tt , str-++ (stN c′ 0 ys) (vst pv′ cellLink c′ ∷ []) Jmp (str-stN c′ 0 ys (pre (vst pv′ cellLink c′ ∷ []) Jmp)) (tt , tt))
          LEN : length isS + 1 ≡ length ys + suc (length ys + 2)
          LEN = trans (cong (_+ 1) (trans (Data.List.Properties.length-++ (ldN s′ 0 ys))
                        (cong₂ (λ a b → a + suc b) (len-ldN s′ 0 ys)
                               (trans (Data.List.Properties.length-++ (stN c′ 0 ys)) (cong (_+ 1) (len-stN c′ 0 ys))))))
                      (len-round (length ys) (length ys))
          TR : Tr rN (atL e m)
          TR = tr-step (λ _ → tt) (tr-eq E₁ (tr-len LEN (tr-pre isS Jmp (vstate frm bl bodyS e₁ m sk) (seqI-pre isS Jmp) STR (λ _ _ → tt))))
          -- 2: the old cell's words loaded
          LD = ldN-run frm bl K₁ sk s′ (0 , b) 0 ys (w₀ ∷ rest) e₁ m e₁s′ s′ys atb (sym len) h
          m₂ = proj₁ LD
          E₂ : stepsS P (length ys) (vstate frm bl (seqI (ldN s′ 0 ys) K₁) e₁ m sk) ≡ vstate frm bl K₁ (sets e₁ ys (w₀ ∷ rest)) m₂ sk
          E₂ = proj₁ (proj₂ LD)
          hm₂ : heapOf m₂ ≡ heapOf m
          hm₂ = proj₁ (proj₂ (proj₂ LD))
          h₂ : haltOf m₂ ≡ false
          h₂ = proj₁ (proj₂ (proj₂ (proj₂ LD)))
          am₂ : Mem.alloc m₂ ≡ Mem.alloc m
          am₂ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ LD))))
          lg₂ : logOf m₂ ≡ logOf m
          lg₂ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LD))))
          e₂ = sets e₁ ys (w₀ ∷ rest)
          nx₂ = nxOf m₂
          nxeq : nx₂ ≡ nxOf m
          nxeq = cong AllocState.next-heap-ref am₂
          ptrN₂ = cellPtr (0 , nx₂)
          -- 3: the fresh cell
          K₂ = seqI (stN c′ 0 ys) (vst pv′ cellLink c′ ⨾ Jmp)
          e₃ = set e₂ c′ ptrN₂
          m₃ = allocM m₂ cw
          E₃ : stepS P (vstate frm bl K₁ e₂ m₂ sk) ≡ vstate frm bl K₂ e₃ m₃ sk
          E₃ = alloc-step frm bl K₂ sk c′ cw e₂ m₂ h₂
          -- 4: the words into it
          gY : gets e₃ ys ≡ just (w₀ ∷ rest)
          gY = trans (gets-cong e₂ e₃ ys (Data.List.Relation.Unary.All.map (λ {y} ne → set-miss e₂ c′ ptrN₂ y (λ q → ne (sym q))) c′ys))
                     (rdY e₁ (w₀ ∷ rest) len)
          frN : AllocState.freed (Mem.alloc m₂) nx₂ ≡ false
          frN = subst (λ a → AllocState.freed a (AllocState.next-heap-ref a) ≡ false) (sym am₂) frn
          leN : 0 + length ys ≤ AllocState.block-size (Mem.alloc m₃) nx₂
          leN = subst (length ys ≤_) (sym (sizeC-self cw nx₂ (AllocState.block-size (Mem.alloc m₂)))) lys
          SN = stN-run frm bl (vst pv′ cellLink c′ ⨾ Jmp) sk c′ (0 , nx₂) 0 ys (w₀ ∷ rest) e₃ m₃ (set-hit e₂ c′ ptrN₂) gY frN leN h₂
          m₄ = proj₁ SN
          E₄ : stepsS P (length ys) (vstate frm bl K₂ e₃ m₃ sk) ≡ vstate frm bl (vst pv′ cellLink c′ ⨾ Jmp) e₃ m₄ sk
          E₄ = proj₁ (proj₂ SN)
          at₄ : At (heapOf m₄) (0 , nx₂) 0 (w₀ ∷ rest)
          at₄ = proj₁ (proj₂ (proj₂ SN))
          un₄ : ∀ hl → (¬ ref-of {FS} hl ≡ nx₂ ⊎ HeapLocation.heap-offset hl < 0) → heapOf m₄ hl ≡ heapOf m₃ hl
          un₄ = proj₁ (proj₂ (proj₂ (proj₂ SN)))
          h₄ : haltOf m₄ ≡ false
          h₄ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ SN))))
          am₄ : Mem.alloc m₄ ≡ Mem.alloc m₃
          am₄ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ SN)))))
          lg₄ : logOf m₄ ≡ logOf m₃
          lg₄ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ SN)))))
          -- 5: the previous cell's link
          p<nx₂ : p < nx₂
          p<nx₂ = subst (p <_) (sym nxeq) pnx
          ep₃ : e₃ pv′ ≡ just ptrP
          ep₃ = trans (set-miss e₂ c′ ptrN₂ pv′ (λ q → d-c′pv′ (sym q))) (trans (sets-miss e₁ ys (w₀ ∷ rest) pv′ pv′ys) e₁pv′)
          frP : AllocState.freed (Mem.alloc m₄) p ≡ false
          frP = trans (cong (λ a → AllocState.freed a p) am₄) (trans (cong (λ a → AllocState.freed a p) am₂) frp)
          szP : AllocState.block-size (Mem.alloc m₄) p ≡ cw
          szP = trans (cong (λ a → AllocState.block-size a p) am₄)
                  (trans (sizeC-miss cw nx₂ (AllocState.block-size (Mem.alloc m₂)) p (Data.Nat.Properties.<⇒≢ p<nx₂))
                         (trans (cong (λ a → AllocState.block-size a p) am₂) szp))
          ib = inb (Mem.alloc m₄) (0 , p) cellLink frP (subst (0 <_) (sym szP) cw1)
          m₅ = stM m₄ ptrP ptrN₂ (cellLoc (0 , p) cellLink)
          E₅ : stepS P (vstate frm bl (vst pv′ cellLink c′ ⨾ Jmp) e₃ m₄ sk) ≡ vstate frm bl Jmp e₃ m₅ sk
          E₅ = st-step frm bl Jmp sk pv′ cellLink c′ (0 , p) e₃ m₄ ep₃ (set-hit e₂ c′ ptrN₂) ib h₄
          -- 6: back to the head
          gJ : gets e₃ (f′ ∷ c′ ∷ nth ys cellLink ∷ []) ≡ just (wF ∷ ptrN₂ ∷ w₀ ∷ [])
          gJ = gets-∷⁺ e₃ f′ (c′ ∷ nth ys cellLink ∷ [])
                 (trans (set-miss e₂ c′ ptrN₂ f′ (λ q → d-c′f′ (sym q))) (trans (sets-miss e₁ ys (w₀ ∷ rest) f′ f′ys) e₁f′))
                 (gets-∷⁺ e₃ c′ (nth ys cellLink ∷ []) (set-hit e₂ c′ ptrN₂)
                   (gets-∷⁺ e₃ (nth ys cellLink) [] (hd-of e₃ ys gY) refl))
          e₆ = set (set (set e₃ f wF) pv ptrN₂) s w₀
          E₆ : stepS P (vstate frm bl Jmp e₃ m₅ sk) ≡ atL e₆ m₅
          E₆ = trans (jmp-go frm bl sk lL (f′ ∷ c′ ∷ nth ys cellLink ∷ []) e₃ m₅ h₄)
                     (jump-go (vstate frm bl Jmp e₃ m₅ sk) lL (f′ ∷ c′ ∷ nth ys cellLink ∷ []) bL gJ)
          RUN : stepsS P rN (atL e m) ≡ atL e₆ m₅
          RUN = trans (cong (stepsS P (length ys + suc (length ys + 2))) (trans E₁ (cong (λ z → vstate frm bl z e₁ m sk) bodyS≡)))
                  (trans (steps-+ (length ys) (suc (length ys + 2)) (vstate frm bl (seqI (ldN s′ 0 ys) K₁) e₁ m sk))
                  (trans (cong (stepsS P (suc (length ys + 2))) E₂)
                  (trans (cong (stepsS P (length ys + 2)) E₃)
                  (trans (steps-+ (length ys) 2 (vstate frm bl K₂ e₃ m₃ sk))
                  (trans (cong (stepsS P 2) E₄)
                  (trans (cong (stepsS P 1) E₅) E₆))))))
          KEEP : ∀ k → k < cL → e₆ k ≡ e k
          KEEP k kc =
            trans (set-miss (set (set e₃ f wF) pv ptrN₂) s w₀ k (lt-ne kc (gk (there (there (here refl))))))
            (trans (set-miss (set e₃ f wF) pv ptrN₂ k (lt-ne kc (gk (there (here refl)))))
            (trans (set-miss e₃ f wF k (lt-ne kc (gk (here refl))))
            (trans (set-miss e₂ c′ ptrN₂ k (lt-ne kc (gk (there (there (there (there (there (there (here refl))))))))))
            (trans (sets-miss e₁ ys (w₀ ∷ rest) k (Data.List.Relation.Unary.All.map (lt-ne kc) geY))
            (trans (set-miss (set (set e f′ wF) pv′ ptrP) s′ ptrB k (lt-ne kc (gk (there (there (there (there (there (here refl)))))))))
            (trans (set-miss (set e f′ wF) pv′ ptrP k (lt-ne kc (gk (there (there (there (there (here refl))))))))
                   (set-miss e f′ wF k (lt-ne kc (gk (there (there (there (here refl)))))))))))))
          HOT : ∀ hl → ¬ ref-of {FS} hl ≡ nxOf m → ¬ hl ≡ cellLoc (0 , p) 0 → heapOf m₅ hl ≡ heapOf m hl
          HOT hl nr np =
            trans (wh-miss (heapOf m₄) (cellLoc (0 , p) cellLink) ptrN₂ hl (λ q → np (sym q)))
                  (trans (un₄ hl (inj₁ (λ q → nr (trans q nxeq))))
                         (cong (λ H → H hl) hm₂))
