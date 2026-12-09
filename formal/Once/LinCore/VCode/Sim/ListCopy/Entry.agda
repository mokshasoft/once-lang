-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.ListCopy.Entry (was `VCopyFirst`, T4b) — plan 0.159 R2b (D740): ★ A LIST COPY'S ENTRY
-- ON THE MACHINE (`VCode.Compile.Lower.copyL lay-null`'s branch, `Lnull`, `Lfirst`).
-- The list's word decides: the null word goes to `Lnull` (the tag into
-- `r₀`, then `X` with it), a cell's pointer to `Lfirst` (the cell's words
-- loaded, the first new cell allocated and filled with them, the loop's
-- head entered with `f = pv =` the new cell and `s` its link word).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (false)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Data.Unit.Base using (tt)
import Data.List.Properties
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState; module AllocState; SV-Tag)
open import Once.Memory.HeapAddress using (HeapLocation; module HeapLocation)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Data.List.Membership.Propositional using (_∈_)

module Once.LinCore.VCode.Sim.ListCopy.Entry
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; brt; jmp; valloc; vtag; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; ldN; stN; cellLink; nullTag; module Lowering)
open import Once.LinCore.VCode.Sim.ListCopy.Placement fmt ans bw using (sizeC-self)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.ListCopy.Round
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.ResidueLowering
import Once.LinCore.VCode.Trace.StraightCopy

module CF {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; mem; module Mem)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS; Susp)
  open Lowering U ncty using (seqI; nth)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (gets-∷⁺; gets-cong; set-miss; set-hit; sets-miss)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (steps-+; ldN-run; stN-run; alloc-step; allocM; tag-step; tagM; inb)
  open Once.LinCore.VCode.Sim.ListCopy.Round.CR fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (heapOf; nxOf; logOf; haltOf; alA; seqI-++; at-move; hd-of; brt-go; jump-go; jmp-go)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; pre; Str)
  open Once.LinCore.VCode.Trace.ResidueLowering.SL fmt bw {FS} ldConst fr P U ncty using (seqI-pre)
  open Once.LinCore.VCode.Trace.StraightCopy.TS fmt bw {FS} ldConst fr P using (tr-eq; tr-len; tr-pre; str-++; str-ldN; str-stN; len-ldN; len-stN)

  module E (frm : ℕ) (bl : List (VBlock ℕ)) (sk : List Susp) (a r₀ c x : ℕ) (xs : Nm) (lN lF lL lX : ℕ)
           (f pv s : ℕ) (bodyL : VCode ℕ) (cw : ℕ) (cX : VCode ℕ) where

    start : Env → Mem → VState
    start e m = vstate frm bl (brt a lN [] lF []) e m sk

    bodyF : VCode ℕ
    bodyF = seqI (ldN a 0 xs ++ valloc c cw ∷ stN c 0 xs) (jmp lL (c ∷ c ∷ nth xs cellLink ∷ []))

    K₁ : VCode ℕ
    K₁ = valloc c cw ⨾ seqI (stN c 0 xs) (jmp lL (c ∷ c ∷ nth xs cellLink ∷ []))

    bodyF≡ : bodyF ≡ seqI (ldN a 0 xs) K₁
    bodyF≡ = seqI-++ (ldN a 0 xs) (valloc c cw ∷ stN c 0 xs) (jmp lL (c ∷ c ∷ nth xs cellLink ∷ []))

    fN : ℕ
    fN = suc (length xs + suc (length xs + 1))

    module H (bN : blockAt bl lN ≡ just (vblock [] (vtag r₀ nullTag ⨾ jmp lX (r₀ ∷ []))))
             (bF : blockAt bl lF ≡ just (vblock [] bodyF))
             (bL : blockAt bl lL ≡ just (vblock (f ∷ pv ∷ s ∷ []) bodyL))
             (bX : blockAt bl lX ≡ just (vblock (x ∷ []) cX))
             (axs : All (λ y → ¬ a ≡ y) xs) (cxs : All (λ y → ¬ c ≡ y) xs)
             (rdX : ∀ e ws → length ws ≡ length xs → gets (sets e xs ws) xs ≡ just ws)
             (lxs : length xs ≤ cw) where

      -- ★ the null word: `Lnull`, the tag, `X`
      nilEnv : Env → Env
      nilEnv e = set (set e r₀ (SV-Tag 0)) x (SV-Tag 0)

      first-nil : ∀ e m → e a ≡ just (SV-Tag 0) → haltOf m ≡ false
                → stepsS P 3 (start e m) ≡ vstate frm bl cX (nilEnv e) (tagM m 0) sk
      first-nil e m ea h =
        trans (cong (stepsS P 2) E₁)
          (trans (cong (stepsS P 1) (tag-step frm bl (jmp lX (r₀ ∷ [])) sk r₀ nullTag e m h))
            (trans (jmp-go frm bl sk lX (r₀ ∷ []) (set e r₀ (SV-Tag 0)) (tagM m 0) h)
                   (jump-go (vstate frm bl (jmp lX (r₀ ∷ [])) (set e r₀ (SV-Tag 0)) (tagM m 0) sk) lX (r₀ ∷ []) bX
                            (gets-∷⁺ (set e r₀ (SV-Tag 0)) r₀ [] (set-hit e r₀ (SV-Tag 0)) refl))))
        where
          E₁ : stepS P (start e m) ≡ vstate frm bl (vtag r₀ nullTag ⨾ jmp lX (r₀ ∷ [])) e m sk
          E₁ = trans (brt-go frm bl sk a lN [] lF [] e m ea refl h) (jump-go (start e m) lN [] bN refl)

      -- ★ (D744) the null word's trace: the branch, the tag, the jump
      first-nil-tr : ∀ e m → e a ≡ just (SV-Tag 0) → haltOf m ≡ false → Tr 3 (start e m)
      first-nil-tr e m ea h =
        tr-step (λ _ → tt) (tr-eq E₁ (tr-pre (vtag r₀ nullTag ∷ []) (jmp lX (r₀ ∷ [])) _ refl (tt , tt) (λ _ _ → tt)))
        where
          E₁ : stepS P (start e m) ≡ vstate frm bl (vtag r₀ nullTag ⨾ jmp lX (r₀ ∷ [])) e m sk
          E₁ = trans (brt-go frm bl sk a lN [] lF [] e m ea refl h) (jump-go (start e m) lN [] bN refl)

      -- ★ a cell's pointer: `Lfirst`, the first new cell, the loop's head
      record First (e : Env) (m : Mem) (w₀ : W) (rest : List W) : Set where
        field
          e₁   : Env
          m₁   : Mem
          run  : stepsS P fN (start e m) ≡ vstate frm bl bodyL e₁ m₁ sk
          ef   : e₁ f ≡ just (cellPtr (0 , nxOf m))
          epv  : e₁ pv ≡ just (cellPtr (0 , nxOf m))
          es   : e₁ s ≡ just w₀
          eq₁  : e₁ ≡ set (set (set (set (sets e xs (w₀ ∷ rest)) c (cellPtr (0 , nxOf m))) f (cellPtr (0 , nxOf m)))
                               pv (cellPtr (0 , nxOf m))) s w₀
          hnx  : At (heapOf m₁) (0 , nxOf m) 0 (w₀ ∷ rest)
          hot  : ∀ hl → ¬ ref-of {FS} hl ≡ nxOf m → heapOf m₁ hl ≡ heapOf m hl
          al   : Mem.alloc m₁ ≡ alA cw (Mem.alloc m)
          hal  : haltOf m₁ ≡ false
          lg   : logOf m₁ ≡ logOf m
          -- ★ (D744) the run's trace: the branch, then `bodyF` (plain) to the jump
          tr   : Tr fN (start e m)

      first-cons : ∀ e m b w₀ rest
                 → e a ≡ just (cellPtr (0 , b)) → At (heapOf m) (0 , b) 0 (w₀ ∷ rest) → length (w₀ ∷ rest) ≡ length xs
                 → AllocState.freed (Mem.alloc m) (nxOf m) ≡ false → haltOf m ≡ false
                 → (d-fpv : ¬ f ≡ pv) → (d-fs : ¬ f ≡ s) → (d-pvs : ¬ pv ≡ s)
                 → First e m w₀ rest
      first-cons e m b w₀ rest ea atb len frn h d-fpv d-fs d-pvs = record
        { e₁ = e₆ ; m₁ = m₄
        ; run = RUN
        ; ef = trans (set-miss (set (set e₃ f ptrN) pv ptrN) s w₀ f d-fs)
                     (trans (set-miss (set e₃ f ptrN) pv ptrN f d-fpv) (set-hit e₃ f ptrN))
        ; epv = trans (set-miss (set (set e₃ f ptrN) pv ptrN) s w₀ pv d-pvs) (set-hit (set e₃ f ptrN) pv ptrN)
        ; es = set-hit (set (set e₃ f ptrN) pv ptrN) s w₀
        ; eq₁ = refl
        ; hnx = at₄
        ; hot = λ hl ne → trans (un₄ hl (inj₁ ne)) (cong (λ H → H hl) hm₂)
        ; al = trans am₄ (cong (λ z → alA cw z) am₂)
        ; hal = h₄
        ; lg = trans lg₄ lg₂
        ; tr = TR }
        where
          nx = nxOf m
          ptrN = cellPtr (0 , nx)
          -- 1: the branch to `Lfirst`
          E₁ : stepS P (start e m) ≡ vstate frm bl bodyF e m sk
          E₁ = trans (brt-go frm bl sk a lN [] lF [] e m ea refl h) (jump-go (start e m) lF [] bF refl)
          -- the trace
          isT : List (VIns ℕ)
          isT = valloc c cw ∷ stN c 0 xs
          isF : List (VIns ℕ)
          isF = ldN a 0 xs ++ isT
          Jf : VCode ℕ
          Jf = jmp lL (c ∷ c ∷ nth xs cellLink ∷ [])
          STR : Str isF Jf
          STR = str-++ (ldN a 0 xs) isT Jf (str-ldN a 0 xs (pre isT Jf) tt) (tt , str-stN c 0 xs Jf)
          LEN : length isF + 1 ≡ length xs + suc (length xs + 1)
          LEN = trans (cong (_+ 1) (trans (Data.List.Properties.length-++ (ldN a 0 xs))
                        (cong₂ (λ p q → p + suc q) (len-ldN a 0 xs) (len-stN c 0 xs))))
                      (Data.Nat.Properties.+-assoc (length xs) (suc (length xs)) 1)
          TR : Tr fN (start e m)
          TR = tr-step (λ _ → tt) (tr-eq E₁ (tr-len LEN (tr-pre isF Jf (vstate frm bl bodyF e m sk) (seqI-pre isF Jf) STR (λ _ _ → tt))))
          -- 2: the old cell's words
          LD = ldN-run frm bl K₁ sk a (0 , b) 0 xs (w₀ ∷ rest) e m ea axs atb (sym len) h
          m₂ = proj₁ LD
          E₂ : stepsS P (length xs) (vstate frm bl (seqI (ldN a 0 xs) K₁) e m sk) ≡ vstate frm bl K₁ (sets e xs (w₀ ∷ rest)) m₂ sk
          E₂ = proj₁ (proj₂ LD)
          hm₂ : heapOf m₂ ≡ heapOf m
          hm₂ = proj₁ (proj₂ (proj₂ LD))
          h₂ : haltOf m₂ ≡ false
          h₂ = proj₁ (proj₂ (proj₂ (proj₂ LD)))
          am₂ : Mem.alloc m₂ ≡ Mem.alloc m
          am₂ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ LD))))
          lg₂ : logOf m₂ ≡ logOf m
          lg₂ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LD))))
          e₂ = sets e xs (w₀ ∷ rest)
          nxeq : nxOf m₂ ≡ nx
          nxeq = cong AllocState.next-heap-ref am₂
          -- 3: the first new cell
          J = jmp lL (c ∷ c ∷ nth xs cellLink ∷ [])
          K₂ = seqI (stN c 0 xs) J
          ptr₂ = cellPtr (0 , nxOf m₂)
          e₃′ = set e₂ c ptr₂
          m₃ = allocM m₂ cw
          E₃ : stepS P (vstate frm bl K₁ e₂ m₂ sk) ≡ vstate frm bl K₂ e₃′ m₃ sk
          E₃ = alloc-step frm bl K₂ sk c cw e₂ m₂ h₂
          gX : gets e₃′ xs ≡ just (w₀ ∷ rest)
          gX = trans (gets-cong e₂ e₃′ xs (Data.List.Relation.Unary.All.map (λ {y} ne → set-miss e₂ c ptr₂ y (λ q → ne (sym q))) cxs))
                     (rdX e (w₀ ∷ rest) len)
          frN : AllocState.freed (Mem.alloc m₂) (nxOf m₂) ≡ false
          frN = subst (λ z → AllocState.freed z (AllocState.next-heap-ref z) ≡ false) (sym am₂) frn
          leN : 0 + length xs ≤ AllocState.block-size (Mem.alloc m₃) (nxOf m₂)
          leN = subst (length xs ≤_) (sym (sizeC-self cw (nxOf m₂) (AllocState.block-size (Mem.alloc m₂)))) lxs
          SN = stN-run frm bl J sk c (0 , nxOf m₂) 0 xs (w₀ ∷ rest) e₃′ m₃ (set-hit e₂ c ptr₂) gX frN leN h₂
          m₄ = proj₁ SN
          E₄ : stepsS P (length xs) (vstate frm bl K₂ e₃′ m₃ sk) ≡ vstate frm bl J e₃′ m₄ sk
          E₄ = proj₁ (proj₂ SN)
          at₄′ : At (heapOf m₄) (0 , nxOf m₂) 0 (w₀ ∷ rest)
          at₄′ = proj₁ (proj₂ (proj₂ SN))
          at₄ : At (heapOf m₄) (0 , nx) 0 (w₀ ∷ rest)
          at₄ = subst (λ z → At (heapOf m₄) (0 , z) 0 (w₀ ∷ rest)) nxeq at₄′
          un₄′ : ∀ hl → (¬ ref-of {FS} hl ≡ nxOf m₂ ⊎ HeapLocation.heap-offset hl < 0) → heapOf m₄ hl ≡ heapOf m₃ hl
          un₄′ = proj₁ (proj₂ (proj₂ (proj₂ SN)))
          un₄ : ∀ hl → (¬ ref-of {FS} hl ≡ nx ⊎ HeapLocation.heap-offset hl < 0) → heapOf m₄ hl ≡ heapOf m₃ hl
          un₄ hl (inj₁ ne) = un₄′ hl (inj₁ (λ q → ne (trans q nxeq)))
          un₄ hl (inj₂ lt) = un₄′ hl (inj₂ lt)
          h₄ : haltOf m₄ ≡ false
          h₄ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ SN))))
          am₄ : Mem.alloc m₄ ≡ alA cw (Mem.alloc m₂)
          am₄ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ SN)))))
          lg₄ : logOf m₄ ≡ logOf m₂
          lg₄ = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ SN)))))
          e₃ = set e₂ c ptrN
          e₃≡ : e₃′ ≡ e₃
          e₃≡ = cong (λ z → set e₂ c (cellPtr (0 , z))) nxeq
          -- 4: the loop's head
          gJ : gets e₃ (c ∷ c ∷ nth xs cellLink ∷ []) ≡ just (ptrN ∷ ptrN ∷ w₀ ∷ [])
          gJ = gets-∷⁺ e₃ c (c ∷ nth xs cellLink ∷ []) (set-hit e₂ c ptrN)
                 (gets-∷⁺ e₃ c (nth xs cellLink ∷ []) (set-hit e₂ c ptrN)
                   (gets-∷⁺ e₃ (nth xs cellLink) [] (hd-of e₃ xs (subst (λ z → gets z xs ≡ just (w₀ ∷ rest)) e₃≡ gX)) refl))
          e₆ = set (set (set e₃ f ptrN) pv ptrN) s w₀
          E₅ : stepS P (vstate frm bl J e₃′ m₄ sk) ≡ vstate frm bl bodyL e₆ m₄ sk
          E₅ = trans (cong (λ z → stepS P (vstate frm bl J z m₄ sk)) e₃≡)
                 (trans (jmp-go frm bl sk lL (c ∷ c ∷ nth xs cellLink ∷ []) e₃ m₄ h₄)
                        (jump-go (vstate frm bl J e₃ m₄ sk) lL (c ∷ c ∷ nth xs cellLink ∷ []) bL gJ))
          RUN : stepsS P fN (start e m) ≡ vstate frm bl bodyL e₆ m₄ sk
          RUN = trans (cong (stepsS P (length xs + suc (length xs + 1))) (trans E₁ (cong (λ z → vstate frm bl z e m sk) bodyF≡)))
                  (trans (steps-+ (length xs) (suc (length xs + 1)) (vstate frm bl (seqI (ldN a 0 xs) K₁) e m sk))
                  (trans (cong (stepsS P (suc (length xs + 1))) E₂)
                  (trans (cong (stepsS P (length xs + 1)) E₃)
                  (trans (steps-+ (length xs) 1 (vstate frm bl K₂ e₃′ m₃ sk))
                  (trans (cong (stepsS P 1) E₄) E₅)))))

      -- sealed: where it is used, the run's end stays names
      opaque
        first-consO : ∀ e m b w₀ rest
                    → e a ≡ just (cellPtr (0 , b)) → At (heapOf m) (0 , b) 0 (w₀ ∷ rest) → length (w₀ ∷ rest) ≡ length xs
                    → AllocState.freed (Mem.alloc m) (nxOf m) ≡ false → haltOf m ≡ false
                    → (d-fpv : ¬ f ≡ pv) → (d-fs : ¬ f ≡ s) → (d-pvs : ¬ pv ≡ s)
                    → First e m w₀ rest
        first-consO = first-cons
