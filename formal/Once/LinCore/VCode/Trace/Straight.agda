-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Trace.Straight (was `VTrS`, T4b) — plan 0.159 R4 (D744): ★ THE TRACES OF THE
-- LOWERING'S STRAIGHT STRETCHES (landing group g-struct).
--
--   * `Smp`: an instruction that owes nothing before any code (not a
--     sigop, a call, or a load); a stretch of them is `Str` (`str-smp`);
--     the lowering's stores (`stN`) and a header's code words (`codeSt`)
--     are such stretches;
--   * `tr-smp`: such a stretch's trace from its code alone, at any length
--     equal to its own;
--   * `tr-ldN`: a cell's words loaded (`ldN`, as `VCode.Machine.LoadCell.ldN-run`): each load
--     owes `LoadOK` before a sigop, which the cell's word gives
--     (`load-ok`), so the stretch may end before any code.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Bool.Base using (Bool; true; false)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Memory.HeapAddress using (heap-loc)

module Once.LinCore.VCode.Trace.Straight (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; module Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; _⨾_; module Step; module Machine; jmp; brt; ret; leave; vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallc; vpush; vpop; vpushz; vtake; vgive; vbump; vbumpt; vfits; vroom; vkeep; vcallt)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (ldN; stN; module Lowering)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.ResidueLowering
import Once.LinCore.VCode.Emit.Stop

------------------------------------------------------------------------
-- 1. ★ INSTRUCTIONS THAT OWE NOTHING, WHATEVER FOLLOWS
------------------------------------------------------------------------

module TS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS)
  open Lowering U ncty using (seqI)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P
    using (Tr; Str; PlainI; NotVop; ResL; ResC; LoadOK; running; tr-0; tr-step; tr-1; tr-+; tr-straight; res-code; frozens; plain-code; pre)
  open Once.LinCore.VCode.Trace.ResidueLowering.SL fmt bw {FS} ldConst fr P U ncty using (tr-seq; seqI-pre)
  open Once.LinCore.VCode.Emit.Stop fmt {FS} using (ldOut; heapOf)

  Smp : VIns ℕ → Set
  Smp (vmov _ _)       = ⊤
  Smp (vst _ _ _)      = ⊤
  Smp (vaddr _ _ _)    = ⊤
  Smp (valloc _ _)     = ⊤
  Smp (vfree _ _)      = ⊤
  Smp (vlit _ _)       = ⊤
  Smp (vtag _ _)       = ⊤
  Smp (vcode _ _)      = ⊤
  Smp (vnz _ _)        = ⊤
  Smp (vz _ _)         = ⊤
  Smp (vfreec _ _ _)   = ⊤
  Smp (vpush _) = ⊤
  Smp (vpop _) = ⊤
  Smp (vpushz _ _) = ⊤
  Smp (vtake _ _) = ⊤
  Smp (vgive _ _) = ⊤
  Smp (vbump _ _) = ⊤
  Smp (vbumpt _ _) = ⊤
  Smp vfits = ⊤
  Smp (vroom _) = ⊤
  Smp (vkeep _) = ⊤
  Smp (vld _ _ _)      = ⊥
  Smp (vop _ _ _)      = ⊥
  Smp (vcall _ _ _)    = ⊥
  Smp (vcallc _ _ _ _) = ⊥
  Smp (vcallt _ _ _)   = ⊥

  smp-plain : ∀ i c → Smp i → PlainI i c
  smp-plain (vmov _ _)     c _ = tt
  smp-plain (vst _ _ _)    c _ = tt
  smp-plain (vaddr _ _ _)  c _ = tt
  smp-plain (valloc _ _)   c _ = tt
  smp-plain (vfree _ _)    c _ = tt
  smp-plain (vlit _ _)     c _ = tt
  smp-plain (vtag _ _)     c _ = tt
  smp-plain (vcode _ _)    c _ = tt
  smp-plain (vnz _ _)      c _ = tt
  smp-plain (vz _ _)       c _ = tt
  smp-plain (vfreec _ _ _) c _ = tt
  smp-plain (vpush _) c _ = tt
  smp-plain (vpop _) c _ = tt
  smp-plain (vpushz _ _) c _ = tt
  smp-plain (vtake _ _) c _ = tt
  smp-plain (vgive _ _) c _ = tt
  smp-plain (vbump _ _) c _ = tt
  smp-plain (vbumpt _ _) c _ = tt
  smp-plain vfits c _ = tt
  smp-plain (vroom _) c _ = tt
  smp-plain (vkeep _) c _ = tt
  smp-plain (vld _ _ _)    c ()
  smp-plain (vop _ _ _)    c ()
  smp-plain (vcall _ _ _)  c ()
  smp-plain (vcallc _ _ _ _) c ()
  smp-plain (vcallt _ _ _) c ()

  str-smp : ∀ is K → All Smp is → Str is K
  str-smp []       K []       = tt
  str-smp (i ∷ is) K (s ∷ ss) = smp-plain i (pre is K) s , str-smp is K ss

  all-stN : ∀ p o ns → All Smp (stN p o ns)
  all-stN p o []       = []
  all-stN p o (n ∷ ns) = tt ∷ all-stN p (suc o) ns

  len-stN : ∀ p o ns → length (stN p o ns) ≡ length ns
  len-stN p o []       = refl
  len-stN p o (n ∷ ns) = cong suc (len-stN p (suc o) ns)

  len-ldN : ∀ p o ns → length (ldN p o ns) ≡ length ns
  len-ldN p o []       = refl
  len-ldN p o (n ∷ ns) = cong suc (len-ldN p (suc o) ns)

  all-++ : ∀ {xs ys} → All Smp xs → All Smp ys → All Smp (xs ++ ys)
  all-++ = Data.List.Relation.Unary.All.Properties.++⁺

  -- ★ a stretch that owes nothing: its trace, at any length equal to its own
  tr-smp : ∀ is K σ → VState.code σ ≡ seqI is K → All Smp is → ∀ {N} → length is ≡ N → Tr N σ
  tr-smp is K σ e a q = subst (λ n → Tr n σ) q (tr-seq is K σ e (str-smp is K a))

  -- tag words into names (`VCode.Machine.LoadCell.tagsN-run`'s code)
  all-tags : ∀ t ds → All Smp (Data.List.map (λ n → vtag n t) ds)
  all-tags t []       = []
  all-tags t (d ∷ ds) = tt ∷ all-tags t ds

  tr-tags : ∀ frm bl c st ds t (e : Env) m → Tr (length ds) (vstate frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) e m st)
  tr-tags frm bl c st ds t e m =
    tr-smp (Data.List.map (λ n → vtag n t) ds) c (vstate frm bl (seqI (Data.List.map (λ n → vtag n t) ds) c) e m st) refl
           (all-tags t ds) (Data.List.Properties.length-map (λ n → vtag n t) ds)

  -- loads then a stretch that owes nothing, then code that is not a sigop
  str-ldN : ∀ p o ns is K → Str is K → NotVop (pre is K) → Str (ldN p o ns ++ is) K
  str-ldN p o []           is K s nv = s
  str-ldN p o (n ∷ [])     is K s nv = nv , s
  str-ldN p o (n ∷ m ∷ ns) is K s nv = tt , str-ldN p (suc o) (m ∷ ns) is K s nv

  -- loads before code that is not a sigop
  str-ld : ∀ p o ns K → NotVop K → Str (ldN p o ns) K
  str-ld p o []           K nv = tt
  str-ld p o (n ∷ [])     K nv = nv , tt
  str-ld p o (n ∷ m ∷ ns) K nv = tt , str-ld p (suc o) (m ∷ ns) K nv

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

  endB : ∀ i is K frm bl e m st → PlainI i (pre is K) → Str is K → (b : Bool) → LocState.halted (Mem.loc m) ≡ b
       → running (stepsS P (suc (length is)) (vstate frm bl (i ⨾ pre is K) e m st))
       → VState.code (stepsS P (suc (length is)) (vstate frm bl (i ⨾ pre is K) e m st)) ≡ K

  -- ★ a running machine past a straight stretch is at the stretch's end
  straight-end : ∀ is K σ → VState.code σ ≡ pre is K → Str is K → running (stepsS P (length is) σ)
               → VState.code (stepsS P (length is) σ) ≡ K
  straight-end []       K σ                         ce _          _ = ce
  straight-end (i ∷ is) K (vstate frm bl _ e m st) refl (pl , str) r = endB i is K frm bl e m st pl str _ refl r

  endB i is K frm bl e m st pl str true  h r =
    ⊥-elim (t≢f (trans (sym h) (trans (cong (λ τ → LocState.halted (Mem.loc (VState.vmem τ)))
                                             (sym (frozens (suc (length is)) (vstate frm bl (i ⨾ pre is K) e m st) h))) r)))
  endB i is K frm bl e m st pl str false h r =
    straight-end is K (stepS P (vstate frm bl (i ⨾ pre is K) e m st)) (plain-code i (pre is K) pl h) str r

  -- ★★ a straight stretch then a control instruction (whose residue is nothing)
  tr-ctrl : ∀ is K σ → VState.code σ ≡ pre is K → Str is K → (∀ e m → ResC K e m) → Tr (length is + 1) σ
  tr-ctrl is K σ ce str rk =
    tr-+ {length is} {1} {σ} (tr-straight is K σ ce str)
         (tr-1 (λ r → res-code (stepsS P (length is) σ) (straight-end is K σ ce str r) (rk _ _)))

  -- the same in the lowering's sequencing
  tr-ctrlS : ∀ is K σ → VState.code σ ≡ seqI is K → Str is K → (∀ e m → ResC K e m) → Tr (length is + 1) σ
  tr-ctrlS is K σ ce str rk = tr-ctrl is K σ (trans ce (seqI-pre is K)) str rk

  ----------------------------------------------------------------------
  -- 2. ★ A CELL'S WORDS LOADED: every load reads a word
  ----------------------------------------------------------------------

  private
    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

  -- ★ a load from a cell whose word is there reads it
  load-ok : ∀ (e : Env) m p i o {w} → e p ≡ just (cellPtr i) → LocState.heapMem (Mem.loc m) (cellLoc i o) ≡ just w
          → LoadOK e m p o
  load-ok e m p i o {w} ep hw {x} ex =
    w , subst (λ y → ldOut o (heapOf y) (Mem.loc m) ≡ just w) (just-inj (trans (sym ep) ex))
              (trans (cong (λ o′ → LocState.heapMem (Mem.loc m) (heap-loc _ o′)) (Data.Nat.Properties.+-identityʳ o)) hw)

  -- a load's residue before any code
  resL-any : ∀ {e m p o} → LoadOK e m p o → ∀ c → ResL p o c e m
  resL-any ok (vop _ _ _ ⨾ _)        = ok
  resL-any ok (vmov _ _ ⨾ _)         = tt
  resL-any ok (vld _ _ _ ⨾ _)        = tt
  resL-any ok (vst _ _ _ ⨾ _)        = tt
  resL-any ok (vaddr _ _ _ ⨾ _)      = tt
  resL-any ok (valloc _ _ ⨾ _)       = tt
  resL-any ok (vfree _ _ ⨾ _)        = tt
  resL-any ok (vlit _ _ ⨾ _)         = tt
  resL-any ok (vtag _ _ ⨾ _)         = tt
  resL-any ok (vcode _ _ ⨾ _)        = tt
  resL-any ok (vnz _ _ ⨾ _)          = tt
  resL-any ok (vz _ _ ⨾ _)           = tt
  resL-any ok (vcall _ _ _ ⨾ _)      = tt
  resL-any ok (vcallc _ _ _ _ ⨾ _)   = tt
  resL-any ok (vfreec _ _ _ ⨾ _)     = tt
  resL-any ok (vpush _ ⨾ _) = tt
  resL-any ok (vpop _ ⨾ _) = tt
  resL-any ok (vpushz _ _ ⨾ _) = tt
  resL-any ok (vtake _ _ ⨾ _) = tt
  resL-any ok (vgive _ _ ⨾ _) = tt
  resL-any ok (vbump _ _ ⨾ _) = tt
  resL-any ok (vbumpt _ _ ⨾ _) = tt
  resL-any ok (vfits ⨾ _) = tt
  resL-any ok (vroom _ ⨾ _) = tt
  resL-any ok (vkeep _ ⨾ _) = tt
  resL-any ok (vcallt _ _ _ ⨾ _) = tt
  resL-any ok (jmp _ _)              = tt
  resL-any ok (brt _ _ _ _ _)        = tt
  resL-any ok (ret _)                = tt
  resL-any ok leave                  = tt

  -- ★★ the trace of `VCode.Machine.LoadCell.ldN-run`'s run, under its premises
  tr-ldN : ∀ frm bl c st p i o ds ws (e : Env) m → e p ≡ just (cellPtr i) → All (λ d → ¬ p ≡ d) ds
         → At (LocState.heapMem (Mem.loc m)) i o ws → length ds ≡ length ws → LocState.halted (Mem.loc m) ≡ false
         → Tr (length ds) (vstate frm bl (seqI (ldN p o ds) c) e m st)
  tr-ldN frm bl c st p i o []       ws       e m ep nd        at        eq h = tr-0
  tr-ldN frm bl c st p i o (d ∷ ds) []       e m ep nd        at        () h
  tr-ldN frm bl c st p i o (d ∷ ds) (w ∷ ws) e m ep (pd ∷ nd) (hw , at) eq h =
    tr-step (λ _ → resL-any (load-ok e m p i o ep hw) (seqI (ldN p (suc o) ds) c))
            (subst (Tr (length ds)) (sym (ld-step frm bl (seqI (ldN p (suc o) ds) c) st d p o i e m ep hw h))
                   (tr-ldN frm bl c st p i (suc o) ds ws (set e d w) (ldM m (cellPtr i) w)
                           (trans (set-miss e d w p pd) ep) nd at (Data.Nat.Properties.suc-injective eq) h))
