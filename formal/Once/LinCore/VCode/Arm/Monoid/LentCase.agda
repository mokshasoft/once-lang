-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.LentCase — plan 0.159 T3b S6b (D768; docs/design/t3b/design.md §5,
-- bench/cata/hand/monoid-target.md §2a): ★ THE BORROWED CASE FORM'S LOOP, ITS FUNCTION AND ITS CALL, on
-- the VCode machine: a read-only loop over a list segment (D632's shape, `Arm.Monoid.Loop.LSeg`), no
-- frees.
--
-- `VCode.Compile.Lower.LentCaseCode`'s blocks run from a cell of a segment whose heads are tags: the
-- cons block loads the head and branches on it; at the unit's tag the next block loads the link and
-- goes on (or, at nil, to the nil's tag); at the zero's tag the loop is OUT: the zero's tag is the
-- answer. The walk keeps no accumulator: what it has passed holds only units, so the answer is the
-- nil's tag unless a zero was met. Per cell that is the monoid's left unit (`Drain.unit-at`) on the
-- walk and its LEFT ZERO at the exit (`Drain.zero-at`, stdlib's `∧`/`∨` zero: the per-cell form of
-- `Arm.Monoid.Zero.zero-at`, the prefix walked being all units). The machine only loads and tags:
-- every heap word, the allocator, the log are kept (`Fin.kpt`). Every instruction is plain (no sigop,
-- no call), so each state's residue is `⊤` (`Drain.Go`).
--
-- `fnRun`: entry to `ret`; `callRun`: from a caller at `vcall`, through the frame's entry and gate (as
-- `Arm.Monoid.DrainCall.DC.Call`), to the caller's next code with the answer bound, nothing freed
-- (`Freed` over no cells, so the caller's side is `DrainCall`'s).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; map; foldr)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Arm.Monoid.LentCase
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; vcall; vld; vtag; brt; jmp; ret; _⨾_; module Step; module Machine)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; tagN; module Lowering)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L; nm-ne)
open import Once.LinCore.VCode.Arm.Monoid.Drain fmt ans bw using (module D; isZ; zero-at; unit-at)
open import Once.LinCore.VCode.Arm.Monoid.DrainCall fmt ans bw using (module DC)
open import Once.LinCore.VCode.Arm.Monoid.Function fmt ans bw using (module C)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (caseOp)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Machine.Leave
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell

module LC {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Once.LinCore.VCode.Machine.Leave fmt {FS} ldConst fr using (leaveM-ok)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS; findFn; susp; ∅; enterM; leaveM)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step; tag-step; tagM)
  open L {FS} U ncty wordOf ldConst fr P using (LSeg; Kept; kept-trans; kept-refl; kept-ld; jump-eq; brt-step; jmp-step; nilW; Freed; freed-nil)
  open D {FS} U ncty wordOf ldConst fr P using (Go; go-0; go-step; go-+; tagW; kept-tag; side-step)
  open DC {FS} U ncty wordOf ldConst fr P using (gets1)
  open C {FS} U ncty wordOf ldConst fr P using (ret-step; call-step)
  open Lowering U ncty using (module LentCaseCode; consHead)

  module Run (wE : ℕ) (c z : Bool) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr))
             (bh : blockAt bl 0 ≡ just (vblock (LentCaseCode.cl₀ wE c z ∷ []) (LentCaseCode.headC wE c z)))
             (bc : blockAt bl 1 ≡ just (vblock (LentCaseCode.cl₁ wE c z ∷ []) (LentCaseCode.consC wE c z)))
             (bx : blockAt bl 2 ≡ just (vblock (LentCaseCode.cl₂ wE c z ∷ []) (LentCaseCode.nextC wE c z)))
             (bn : blockAt bl 3 ≡ just (vblock [] (LentCaseCode.nilC wE c z)))
             (bz : blockAt bl 4 ≡ just (vblock (LentCaseCode.cl₄ wE c z ∷ []) (LentCaseCode.zeroC wE c z))) where
    open LentCaseCode wE c z

    ne : ∀ {a b} → ¬ a ≡ b → ¬ wE + a ≡ wE + b
    ne = nm-ne wE

    σ : VCode ℕ → Env → Mem → VState
    σ k e m = vstate frm bl k e m st

    -- the answer
    foldC : List Bool → Bool
    foldC = foldr (caseOp z) c

    ------------------------------------------------------------------
    -- ★ THE ENDS: a tag returned, the machine kept
    ------------------------------------------------------------------

    record Fin (σ₀ : VState) (m₀ : Mem) (t : Bool) : Set where
      field
        N   : ℕ
        res : ℕ
        e′  : Env
        m′  : Mem
        run : Go N σ₀ (σ (ret (res ∷ [])) e′ m′)
        out : e′ res ≡ just (tagW t)
        kpt : Kept m₀ m′

    -- the tag `t` made in `r`, then returned
    tagFin : ∀ r t (e : Env) m → LocState.halted (Mem.loc m) ≡ false → Fin (σ (vtag r (tagN t) ⨾ ret (r ∷ [])) e m) m t
    tagFin r t e m hm = record
      { N = 1 ; res = r ; e′ = set e r (tagW t) ; m′ = tagM m (tagN t)
      ; run = go-step (σ (vtag r (tagN t) ⨾ ret (r ∷ [])) e m) (σ (ret (r ∷ [])) (set e r (tagW t)) (tagM m (tagN t)))
                (tag-step frm bl (ret (r ∷ [])) st r (tagN t) e m hm) (λ _ → tt)
                (go-0 (σ (ret (r ∷ [])) (set e r (tagW t)) (tagM m (tagN t))))
      ; out = set-hit e r (tagW t)
      ; kpt = kept-tag m (tagN t) hm }

    -- a run first kept, its answer the same tag by another name
    fin-pre : ∀ {N₀ σ₀ σ₁ m₀ m₁ t t′} → Go N₀ σ₀ σ₁ → Kept m₀ m₁ → Fin σ₁ m₁ t → t ≡ t′ → Fin σ₀ m₀ t′
    fin-pre {N₀} {σ₀} {σ₁} G K R refl = record
      { N = N₀ + Fin.N R ; res = Fin.res R ; e′ = Fin.e′ R ; m′ = Fin.m′ R
      ; run = go-+ N₀ σ₀ σ₁ G (Fin.run R) ; out = Fin.out R ; kpt = kept-trans K (Fin.kpt R) }

    ------------------------------------------------------------------
    -- ★ THE CONS LOOP: from a cell, over the units, out at the first zero or at the nil
    ------------------------------------------------------------------

    brtC : VCode ℕ
    brtC = brt h₁ (l₀Of z) (cl₁ ∷ []) (l₁Of z) (cl₁ ∷ [])

    brtN : VCode ℕ
    brtN = brt n₂ nilL [] consL (n₂ ∷ [])


    -- the unit's side, up to the branch on the link: the head loaded, the jump to the next block, the link loaded
    unitPre : ∀ {i b nw} (e : Env) m → e cl₁ ≡ just (cellPtr i)
            → LocState.heapMem (Mem.loc m) (cellLoc i consHead) ≡ just (tagW b) → LocState.heapMem (Mem.loc m) (cellLoc i cellLink) ≡ just nw
            → LocState.halted (Mem.loc m) ≡ false → isZ z b ≡ false
            → Go 3 (σ consC e m) (σ brtN (set (sets (set e h₁ (tagW b)) (cl₂ ∷ []) (cellPtr i ∷ [])) n₂ nw) (ldM (ldM m (cellPtr i) (tagW b)) (cellPtr i) nw))
    unitPre {i} {b} {nw} e m ecl hh hn hm q =
      go-step (σ consC e m) (σ brtC e₁ m₁) (ld-step frm bl brtC st h₁ cl₁ consHead i e m ecl hh hm) (λ _ → tt)
        (go-step (σ brtC e₁ m₁) (σ nextC e₂ m₁)
           (trans (side-step frm bl st z b h₁ zeroL nextL (cl₁ ∷ []) e₁ m₁ (set-hit e h₁ (tagW b)) hm)
                  (trans (cong (λ l → jumpS (σ brtC e₁ m₁) l (cl₁ ∷ [])) (cong (λ t → if t then zeroL else nextL) q))
                         (jump-eq (σ brtC e₁ m₁) nextL (cl₁ ∷ []) bx (gets1 e₁ (trans (set-miss e h₁ (tagW b) cl₁ (ne (λ ()))) ecl)))))
           (λ _ → tt)
           (go-step (σ nextC e₂ m₁) (σ brtN (set e₂ n₂ nw) (ldM m₁ (cellPtr i) nw))
              (ld-step frm bl brtN st n₂ cl₂ cellLink i e₂ m₁ (set-hit e₁ cl₂ (cellPtr i)) hn hm) (λ _ → tt)
              (go-0 (σ brtN (set e₂ n₂ nw) (ldM m₁ (cellPtr i) nw)))))
      where
        e₁ = set e h₁ (tagW b)
        m₁ = ldM m (cellPtr i) (tagW b)
        e₂ = sets e₁ (cl₂ ∷ []) (cellPtr i ∷ [])

    cons : ∀ bs is {i b} (e : Env) m → e cl₁ ≡ just (cellPtr i)
         → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (tagW b ∷ map tagW bs) (i ∷ is) → LocState.halted (Mem.loc m) ≡ false
         → Fin (σ consC e m) m (foldC (b ∷ bs))

    sideK : ∀ bs is {i b} (e : Env) m → e cl₁ ≡ just (cellPtr i)
          → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (tagW b ∷ map tagW bs) (i ∷ is) → LocState.halted (Mem.loc m) ≡ false
          → ∀ x → isZ z b ≡ x → Fin (σ consC e m) m (foldC (b ∷ bs))

    unitK : ∀ bs is {i b nw} (e : Env) m → e cl₁ ≡ just (cellPtr i)
          → LocState.heapMem (Mem.loc m) (cellLoc i consHead) ≡ just (tagW b) → LocState.heapMem (Mem.loc m) (cellLoc i cellLink) ≡ just nw
          → LSeg (LocState.heapMem (Mem.loc m)) nw (map tagW bs) is → LocState.halted (Mem.loc m) ≡ false → isZ z b ≡ false
          → Fin (σ consC e m) m (foldC (b ∷ bs))

    cons bs is {i} {b} e m ecl sg hm = sideK bs is {i} {b} e m ecl sg hm (isZ z b) refl

    -- ★ the zero: OUT, its tag the answer (the monoid's left zero)
    sideK bs is {i} {b} e m ecl (_ , hh , _) hm true q =
      fin-pre {N₀ = 2} (go-step (σ consC e m) (σ brtC e₁ m₁) (ld-step frm bl brtC st h₁ cl₁ consHead i e m ecl hh hm) (λ _ → tt)
                          (go-step (σ brtC e₁ m₁) (σ zeroC e₄ m₁)
                             (trans (side-step frm bl st z b h₁ zeroL nextL (cl₁ ∷ []) e₁ m₁ (set-hit e h₁ (tagW b)) hm)
                                    (trans (cong (λ l → jumpS (σ brtC e₁ m₁) l (cl₁ ∷ [])) (cong (λ t → if t then zeroL else nextL) q))
                                           (jump-eq (σ brtC e₁ m₁) zeroL (cl₁ ∷ []) bz (gets1 e₁ (trans (set-miss e h₁ (tagW b) cl₁ (ne (λ ()))) ecl)))))
                             (λ _ → tt) (go-0 (σ zeroC e₄ m₁))))
        (kept-ld m (cellPtr i) (tagW b) hm) (tagFin r₄ z e₄ m₁ hm) (sym (zero-at z b (foldC bs) q))
      where
        e₁ = set e h₁ (tagW b)
        m₁ = ldM m (cellPtr i) (tagW b)
        e₄ = sets e₁ (cl₄ ∷ []) (cellPtr i ∷ [])
    -- the unit: on to the link
    sideK bs is {i} {b} e m ecl (_ , hh , nw , hn , rest) hm false q = unitK bs is {i} {b} {nw} e m ecl hh hn rest hm q

    -- the link nil: the nil's tag (the monoid's left unit)
    unitK [] [] {i} {b} {nw} e m ecl hh hn refl hm q =
      fin-pre {N₀ = 4} (go-+ 3 {1} (σ consC e m) (σ brtN e₃ m₂) (unitPre {i} {b} {nw} e m ecl hh hn hm q)
                          (go-step (σ brtN e₃ m₂) (σ nilC e₃ m₂)
                             (trans (brt-step frm bl st n₂ nilL [] consL (n₂ ∷ []) e₃ m₂ (set-hit e₂ n₂ nilW) refl hm)
                                    (jump-eq (σ brtN e₃ m₂) nilL [] bn refl))
                             (λ _ → tt) (go-0 (σ nilC e₃ m₂))))
        (kept-trans (kept-ld m (cellPtr i) (tagW b) hm) (kept-ld m₁ (cellPtr i) nilW hm)) (tagFin r₃ c e₃ m₂ hm) (sym (unit-at z b c q))
      where
        m₁ = ldM m (cellPtr i) (tagW b)
        m₂ = ldM m₁ (cellPtr i) nilW
        e₂ = sets (set e h₁ (tagW b)) (cl₂ ∷ []) (cellPtr i ∷ [])
        e₃ = set e₂ n₂ nilW
    -- the next cell: the cons block again, from it
    unitK (b′ ∷ bs′) (i′ ∷ is′) {i} {b} {nw} e m ecl hh hn (refl , rest′) hm q =
      fin-pre {N₀ = 4} (go-+ 3 {1} (σ consC e m) (σ brtN e₃ m₂) (unitPre {i} {b} {nw} e m ecl hh hn hm q)
                          (go-step (σ brtN e₃ m₂) (σ consC eC m₂)
                             (trans (brt-step frm bl st n₂ nilL [] consL (n₂ ∷ []) e₃ m₂ (set-hit e₂ n₂ (cellPtr i′)) refl hm)
                                    (jump-eq (σ brtN e₃ m₂) consL (n₂ ∷ []) bc (gets1 e₃ {n₂} (set-hit e₂ n₂ (cellPtr i′)))))
                             (λ _ → tt) (go-0 (σ consC eC m₂))))
        (kept-trans (kept-ld m (cellPtr i) (tagW b) hm) (kept-ld m₁ (cellPtr i) (cellPtr i′) hm))
        (cons bs′ is′ {i′} {b′} eC m₂ (set-hit e₃ cl₁ (cellPtr i′)) (refl , rest′) hm)
        (sym (unit-at z b (foldC (b′ ∷ bs′)) q))
      where
        m₁ = ldM m (cellPtr i) (tagW b)
        m₂ = ldM m₁ (cellPtr i) (cellPtr i′)
        e₂ = sets (set e h₁ (tagW b)) (cl₂ ∷ []) (cellPtr i ∷ [])
        e₃ = set e₂ n₂ (cellPtr i′)
        eC = sets e₃ (cl₁ ∷ []) (cellPtr i′ ∷ [])

    ------------------------------------------------------------------
    -- ★★ THE ARM'S FUNCTION: entry to `ret`, the answer the fold of the tags, the machine kept
    ------------------------------------------------------------------

    fnRun : ∀ bs is (e : Env) m {xw} → e x ≡ just xw
          → LSeg (LocState.heapMem (Mem.loc m)) xw (map tagW bs) is → LocState.halted (Mem.loc m) ≡ false
          → Fin (σ entryC e m) m (foldC bs)
    fnRun [] [] e m {xw} ex refl hm =
      fin-pre {N₀ = 2} (go-step (σ entryC e m) (σ headC eH m) (jmp-step frm bl st 0 (x ∷ []) e m bh (gets1 e ex) hm) (λ _ → tt)
                          (go-step (σ headC eH m) (σ nilC eH m)
                             (trans (brt-step frm bl st cl₀ nilL [] consL (cl₀ ∷ []) eH m (set-hit e cl₀ nilW) refl hm)
                                    (jump-eq (σ headC eH m) nilL [] bn refl))
                             (λ _ → tt) (go-0 (σ nilC eH m))))
        (kept-refl m hm) (tagFin r₃ c eH m hm) refl
      where
        eH = sets e (cl₀ ∷ []) (nilW ∷ [])
    fnRun (b ∷ bs) (i ∷ is) e m {xw} ex sg@(refl , _) hm =
      fin-pre {N₀ = 2} (go-step (σ entryC e m) (σ headC eH m) (jmp-step frm bl st 0 (x ∷ []) e m bh (gets1 e ex) hm) (λ _ → tt)
                          (go-step (σ headC eH m) (σ consC eC m)
                             (trans (brt-step frm bl st cl₀ nilL [] consL (cl₀ ∷ []) eH m (set-hit e cl₀ (cellPtr i)) refl hm)
                                    (jump-eq (σ headC eH m) consL (cl₀ ∷ []) bc (gets1 eH (set-hit e cl₀ (cellPtr i)))))
                             (λ _ → tt) (go-0 (σ consC eC m))))
        (kept-refl m hm) (cons bs is {i} {b} eC m (set-hit eH cl₁ (cellPtr i)) sg hm) refl
      where
        eH = sets e (cl₀ ∷ []) (cellPtr i ∷ [])
        eC = sets eH (cl₁ ∷ []) (cellPtr i ∷ [])

  ----------------------------------------------------------------------
  -- ★★ THE CALL: the caller at `vcall`, the function's frame entered, its body, its `ret`; nothing freed
  ----------------------------------------------------------------------

  module Call (wE : ℕ) (c z : Bool) (F : VFun ℕ) (f : CanonicalName)
              (fF : findFn P (e-fn f) ≡ just F)
              (eF : VFun.entry F ≡ LentCaseCode.entryC wE c z)
              (bh : blockAt (VFun.blocks F) 0 ≡ just (vblock (LentCaseCode.cl₀ wE c z ∷ []) (LentCaseCode.headC wE c z)))
              (bc : blockAt (VFun.blocks F) 1 ≡ just (vblock (LentCaseCode.cl₁ wE c z ∷ []) (LentCaseCode.consC wE c z)))
              (bx : blockAt (VFun.blocks F) 2 ≡ just (vblock (LentCaseCode.cl₂ wE c z ∷ []) (LentCaseCode.nextC wE c z)))
              (bn : blockAt (VFun.blocks F) 3 ≡ just (vblock [] (LentCaseCode.nilC wE c z)))
              (bz : blockAt (VFun.blocks F) 4 ≡ just (vblock (LentCaseCode.cl₄ wE c z ∷ []) (LentCaseCode.zeroC wE c z))) where

    -- ★★ THE CALL OF THE ARM — from the caller at `vcall`, its list's word heading a segment of tags, to
    -- the caller's next code: the answer bound, nothing freed, every other word kept; with its trace
    callRun : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r ws bs is {xw}
            → gets e₀ as ≡ just ws → sets ∅ (VFun.params F) ws wE ≡ just xw
            → LSeg (LocState.heapMem (Mem.loc m₀)) xw (map tagW bs) is
            → LocState.halted (Mem.loc m₀) ≡ false
            → Σ ℕ λ N → Σ Mem λ m′ → Go N (vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀)
                                           (vstate frm₀ bl₀ cK (set e₀ r (tagW (foldr (caseOp z) c bs))) m′ st₀)
                × Freed m₀ m′ []
    callRun frm₀ bl₀ cK st₀ e₀ m₀ as r ws bs is {xw} eg ex sg hm =
      suc (Fin.N FR + 1) , mF
      , go-step σ₀ σ₁ (call-step frm₀ bl₀ cK st₀ f as (r ∷ []) e₀ m₀ fF eg hm) (λ _ → tt)
          (go-+ (Fin.N FR) σ₁ σR (subst (λ cd → Go (Fin.N FR) (vstate (fr F) (VFun.blocks F) cd eP mE stF) σR) (sym eF) (Fin.run FR))
             (go-step σR (vstate frm₀ bl₀ cK (set e₀ r (tagW (foldr (caseOp z) c bs))) mF st₀)
                (trans (ret-step (fr F) (VFun.blocks F) (Fin.res FR) (Fin.e′ FR) (Fin.m′ FR) frm₀ bl₀ e₀ cK (r ∷ []) st₀ (Fin.out FR) (Freed.f-hlt FD))
                       (cong (λ q → vstate frm₀ bl₀ cK (set e₀ r (tagW (foldr (caseOp z) c bs))) q st₀) (leaveM-ok (fr F) (Fin.m′ FR) mkm fsm)))
                (λ _ → tt) (go-0 (vstate frm₀ bl₀ cK (set e₀ r (tagW (foldr (caseOp z) c bs))) mF st₀))))
      , record { f-miss = Freed.f-miss FD ; f-hit = Freed.f-hit FD ; f-M = Freed.f-M FD
               ; f-al = cong (FlatMachine.leave-frame {FS}) (Freed.f-al FD) ; f-M-miss = Freed.f-M-miss FD
               ; f-hlt = Freed.f-hlt FD ; f-log = Freed.f-log FD }
      where
        σ₀ = vstate frm₀ bl₀ (vcall f as (r ∷ []) ⨾ cK) e₀ m₀ st₀
        stF = susp frm₀ bl₀ e₀ cK (r ∷ []) ∷ st₀
        eP = sets ∅ (VFun.params F) ws
        mE = enterM (fr F) m₀
        σ₁ = vstate (fr F) (VFun.blocks F) (VFun.entry F) eP mE stF
        open Run wE c z (fr F) (VFun.blocks F) stF bh bc bx bn bz using (fnRun; Fin; module Fin)
        FR = fnRun bs is eP mE {xw} ex sg hm
        σR = vstate (fr F) (VFun.blocks F) (ret (Fin.res FR ∷ [])) (Fin.e′ FR) (Fin.m′ FR) stF
        FD : Freed mE (Fin.m′ FR) []
        FD = freed-nil (Fin.kpt FR)
        fsm : AllocState.frame-slots (Mem.alloc (Fin.m′ FR)) ≡ fr F
        fsm = cong AllocState.frame-slots (Freed.f-al FD)
        mkm : FlatMachine.by-call {FS} (AllocState.marks (Mem.alloc (Fin.m′ FR))) ≡ true
        mkm = cong (λ a → FlatMachine.by-call {FS} (AllocState.marks a)) (Freed.f-al FD)
        mF = mem (Mem.loc (Fin.m′ FR)) (FlatMachine.leave-frame {FS} (Mem.alloc (Fin.m′ FR)))
