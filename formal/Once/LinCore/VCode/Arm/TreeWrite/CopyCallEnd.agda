-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.TreeWrite.CopyCallEnd — plan 0.159, the other tree walks, map B47: ★ THE LENT COPY'S CALL,
-- ITS END (`CopyCall`'s): the call's result (`Res`: the caller's next code, the heap off the copies' blocks, the
-- allocator bumped a cell a node); a node root's call from its node block on, over any run to the pop block
-- (`nodeFin`): the null stop popped to the end block, the root's copy popped and returned (`endRun`, `tailRun`), the
-- frame left (`Walk.CallReuse.CR.Wrap`). Stated over variables, at a variable count: no run is unfolded or stepped in
-- conversion (D700).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _<_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)
open import Once.Memory.HeapAddress using (HeapLocation)
open import Data.List.Membership.Propositional using (_∈_)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState; module AllocState; SV-Tag)
import Once.CCC.Machine.Flat
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
import Data.List.Relation.Unary.All

module Once.LinCore.VCode.Arm.TreeWrite.CopyCallEnd (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mmu; minl; minr; mone)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; valloc; vfits; vtag; vpush; vpop; brt; jmp; ret; _⨾_; vcall; module Step; module Machine)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; nullTag)
open import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc fmt ans bw using (rng)
open import Once.LinCore.VCode.Arm.TreeWrite.CopySetup fmt ans bw using (module CSU)
import Once.LinCore.VCode.Arm.Recursion.Push
import Once.LinCore.VCode.Arm.TreeWalk.Steps
import Once.LinCore.VCode.Arm.TreeWalk.NodeLent
import Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc
import Once.LinCore.VCode.Arm.TreeWrite.HoleWaits
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Walk.CallReuse
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Sim.FreeKeepsWords

module CCE {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr)
  open VRelW {FS} U wordOf using (VV; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; popM; pushM)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; findFn; Susp; susp; ∅; enterM; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tag-step; tagM; allocM; alloc-step; fits-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; jmp-step; brt-step; jump-eq)
  open Once.LinCore.VCode.Arm.Recursion.Push.PP fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (Stk; module Stk; stk-push; stk-pop; out-pop; pop-step; Same; module Same; same-pop; same-trans)
  open Once.LinCore.VCode.Arm.TreeWalk.Steps.TS fmt ans bw {FS} U ncty wordOf ldConst fr P using (push-step)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-0; tr-step; tr-+)
  open Once.LinCore.VCode.Arm.Walk.CallReuse.CR fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Wrap)
  open Once.LinCore.VCode.Arm.TreeWrite.CopyAlloc.CA fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (bump; bumpN; next-bumpN; freed-bumpN; size-new; stk-alloc)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (vv-frame)
  open CSU {FS} U ncty wordOf ldConst fr P using (CCode; CSetup; module Loop)
  open Lowering U ncty using (module TreeNames)
  open Once.CCC.Machine.Flat.FlatMachine {FS} using (leave-frame; leave-frame-aux; by-call)

  -- ★ the allocator bumped: its frames as they were, the frame left after the bumps the bumps after the frame left
  bumpN-slots : ∀ w k a → AllocState.frame-slots (bumpN w k a) ≡ AllocState.frame-slots a
  bumpN-slots w zero    a = refl
  bumpN-slots w (suc k) a = bumpN-slots w k (bump w a)

  bumpN-marks : ∀ w k a → AllocState.marks (bumpN w k a) ≡ AllocState.marks a
  bumpN-marks w zero    a = refl
  bumpN-marks w (suc k) a = bumpN-marks w k (bump w a)

  bumpN-freed : ∀ w k a → record (bumpN w k a) { freed = AllocState.freed a } ≡ bumpN w k a
  bumpN-freed w zero    a = refl
  bumpN-freed w (suc k) a = bumpN-freed w k (bump w a)

  bumpN-leave : ∀ w k a {f b fs} → AllocState.saved-frames a ≡ (f , b) ∷ fs
              → leave-frame (bumpN w k a) ≡ bumpN w k (leave-frame-aux ((f , b) ∷ fs) a)
  bumpN-leave w zero    a e = cong (λ s → leave-frame-aux s a) e
  bumpN-leave w (suc k) a e = bumpN-leave w k (bump w a) e

  -- ★ the call's result: the caller's next code with the answer's word bound, the heap as it was off the `k` fresh
  -- blocks, `Q` of the heap, the allocator bumped `k` cells of `wC` words
  record Res (frm₀ : ℕ) (bl₀ : List (VBlock ℕ)) (cK : VCode ℕ) (st₀ : List Susp) (e₀ : Env) (m₀ : Mem) (g : CanonicalName)
             (as : List ℕ) (r₀ : ℕ) (xw : W) (wC k : ℕ) (Q : (HeapLocation → Maybe W) → Set) : Set where
    field
      N   : ℕ
      m′  : Mem
      run : stepsS P N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀) ≡ vstate frm₀ bl₀ cK (set e₀ r₀ xw) m′ st₀
      off : ∀ hl → ¬ ref-of {FS} hl ∈ rng (AllocState.next-heap-ref (Mem.alloc m₀)) k
          → LocState.heapMem (Mem.loc m′) hl ≡ LocState.heapMem (Mem.loc m₀) hl
      got : Q (LocState.heapMem (Mem.loc m′))
      al  : Mem.alloc m′ ≡ bumpN wC k (Mem.alloc m₀)
      hlt : LocState.halted (Mem.loc m′) ≡ false
      log : LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m₀)
      tr  : Tr N (vstate frm₀ bl₀ (vcall g as (r₀ ∷ []) ⨾ cK) e₀ m₀ st₀)

  module End (C : CCode) (F : VFun ℕ) (g : CanonicalName) (fF : findFn P (e-fn g) ≡ just F)
              (be : blockAt (VFun.blocks F) (CCode.endL C) ≡ just (vblock [] (vpop (TreeNames.acc (CCode.x C)) ⨾ vfits ⨾ ret (TreeNames.acc (CCode.x C) ∷ [])))) where
    open CCode C
    open TreeNames x using (t; acc; d)
    open Once.LinCore.VCode.Arm.TreeWalk.NodeLent.NL fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (steps-∘)
    open Once.LinCore.VCode.Arm.TreeWrite.HoleWaits.HW fmt ans bw {FS} U ncty wordOf ldConst fr P {G} using (hpOf)
    module WA = Wrap F g acc fF


    -- ★ the end: the null stop popped, to the end block, the root's copy popped, the frontier checked against the limit
    -- (D833 option a; over a variable memory: no run is unfolded in conversion)
    endRun : ∀ st (cd : VCode ℕ) → cd ≡ vpop d ⨾ brt d endL [] takeL [] → ∀ (e : Env) (m : Mem) {a M} (c : W) → Stk a M (SV-Tag nullTag ∷ c ∷ []) m
           → (stepsS P 4 (vstate (fr F) (VFun.blocks F) cd e m st)
               ≡ vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) (set (set e d (SV-Tag nullTag)) acc c) (popM (popM m)) st)
             × Stk a M [] (popM (popM m)) × Same m (popM (popM m))
             × Tr 4 (vstate (fr F) (VFun.blocks F) cd e m st)
    endRun st cd refl e m {a} {M} c S₆ = atN 4 R4 , S₉ , same-trans (same-pop m S₆) (same-pop m₇ S₇) , T4
      where
        nul : W
        nul = SV-Tag nullTag
        e₇ = set e d nul
        m₇ = popM m
        S₇ : Stk a M (c ∷ []) m₇
        S₇ = stk-pop m S₆
        S₉ : Stk a M [] (popM m₇)
        S₉ = stk-pop m₇ S₇
        σ6 σ7 σ8 σ9 : VState
        σ6 = vstate (fr F) (VFun.blocks F) (vpop d ⨾ brt d endL [] takeL []) e m st
        σ7 = vstate (fr F) (VFun.blocks F) (brt d endL [] takeL []) e₇ m₇ st
        σ8 = vstate (fr F) (VFun.blocks F) (vpop acc ⨾ vfits ⨾ ret (acc ∷ [])) e₇ m₇ st
        σ9 = vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) (set e₇ acc c) (popM m₇) st
        P1 : stepS P σ6 ≡ σ7
        P1 = trans (pop-step (fr F) (VFun.blocks F) (brt d endL [] takeL []) st d e m (Stk.hlt S₆))
                   (cong (λ w → vstate (fr F) (VFun.blocks F) (brt d endL [] takeL []) (set e d w) m₇ st) (out-pop m S₆))
        P2 : stepS P σ7 ≡ σ8
        P2 = trans (brt-step (fr F) (VFun.blocks F) st d endL [] takeL [] e₇ m₇ (set-hit e d nul) refl (Stk.hlt S₇)) (jump-eq σ7 endL [] be refl)
        P3 : stepS P σ8 ≡ (vstate (fr F) (VFun.blocks F) (vfits ⨾ ret (acc ∷ [])) (set e₇ acc c) (popM m₇) st)
        P3 = trans (pop-step (fr F) (VFun.blocks F) (vfits ⨾ ret (acc ∷ [])) st acc e₇ m₇ (Stk.hlt S₇))
                   (cong (λ w → vstate (fr F) (VFun.blocks F) (vfits ⨾ ret (acc ∷ [])) (set e₇ acc w) (popM m₇) st) (out-pop m₇ S₇))
        -- (the state before the fits step spelled out, not named: its step is then compared syntactically, not run)
        P4 : stepS P (vstate (fr F) (VFun.blocks F) (vfits ⨾ ret (acc ∷ [])) (set e₇ acc c) (popM m₇) st) ≡ σ9
        P4 = fits-step (fr F) (VFun.blocks F) (ret (acc ∷ [])) st (set e₇ acc c) (popM m₇) (Stk.hlt S₉)
        -- (the run's statement at a variable count, so that conversion steps nothing: the four steps unfolded against
        -- themselves run the fits step's code, slowly)
        atN : ∀ n → stepsS P n σ6 ≡ σ9
            → stepsS P n (vstate (fr F) (VFun.blocks F) (vpop d ⨾ brt d endL [] takeL []) e m st)
              ≡ vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) (set (set e d (SV-Tag nullTag)) acc c) (popM (popM m)) st
        atN n q = q
        R4 : stepsS P 4 σ6 ≡ σ9
        R4 = step+ 3 σ6 σ7 P1 (step+ 2 σ7 σ8 P2 (step+ 1 σ8 (vstate (fr F) (VFun.blocks F) (vfits ⨾ ret (acc ∷ [])) (set e₇ acc c) (popM m₇) st) P3 (step+ 0 (vstate (fr F) (VFun.blocks F) (vfits ⨾ ret (acc ∷ [])) (set e₇ acc c) (popM m₇) st) σ9 P4 refl)))
        T4 : Tr 4 σ6
        T4 = tr-step (λ _ → tt) (subst (Tr 3) (sym P1) (tr-step (λ _ → tt) (subst (Tr 2) (sym P2)
               (tr-step (λ _ → tt) (subst (Tr 1) (sym P3) (tr-step (λ _ → tt) (subst (Tr 0) (sym P4) tr-0)))))))

    -- ★ a run to the pop block, then the end (over variables: no run is unfolded in conversion)
    tailRun : ∀ st {σ : VState} N (e : Env) (m : Mem) {a M} (c : W)
            → stepsS P N σ ≡ vstate (fr F) (VFun.blocks F) (vpop d ⨾ brt d endL [] takeL []) e m st → Tr N σ
            → Stk a M (SV-Tag nullTag ∷ c ∷ []) m
            → (stepsS P (N + 4) σ ≡ vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) (set (set e d (SV-Tag nullTag)) acc c) (popM (popM m)) st)
              × Tr (N + 4) σ × Stk a M [] (popM (popM m)) × Same m (popM (popM m))
    tailRun st {σ} N e m c R T S₆ =
      -- (both states named, not inferred: an inferred one would run the four steps, the fits step's slowly)
      steps-∘ N 4 σ (vstate (fr F) (VFun.blocks F) (vpop d ⨾ brt d endL [] takeL []) e m st)
                    (vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) (set (set e d (SV-Tag nullTag)) acc c) (popM (popM m)) st) R (proj₁ ER) , tr-+ {N} {4} {σ} T (subst (Tr 4) (sym R) (proj₂ (proj₂ (proj₂ ER)))) , proj₁ (proj₂ ER) , proj₁ (proj₂ (proj₂ ER))
      where ER = endRun st (vpop d ⨾ brt d endL [] takeL []) refl e m c S₆

    -- ★ a node root's call from its node block on (over variables: the node run is any run to the pop block, so
    -- nothing of it is unfolded in conversion): the stop popped, the root's copy returned, the frame left
    nodeFin : ∀ frm₀ bl₀ cK st₀ (e₀ : Env) m₀ as r₀ aw → gets e₀ as ≡ just aw → LocState.halted (Mem.loc m₀) ≡ false
            → ∀ (k : ℕ) (cw xw : W) → cw ≡ xw → ∀ {σE σ5 : VState}
            → σE ≡ vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) aw) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀)
            → ∀ n₀ → stepsS P n₀ σE ≡ σ5 → Tr n₀ σE
            → ∀ N (e : Env) (m : Mem)
            → stepsS P N σ5 ≡ vstate (fr F) (VFun.blocks F) (vpop d ⨾ brt d endL [] takeL []) e m (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀) → Tr N σ5
            → Stk (bumpN wC k (Mem.alloc (enterM (fr F) m₀))) (AllocState.freed (Mem.alloc (enterM (fr F) m₀))) (SV-Tag nullTag ∷ cw ∷ []) m
            → (∀ hl → ¬ ref-of {FS} hl ∈ rng (AllocState.next-heap-ref (Mem.alloc m₀)) k → hpOf m hl ≡ LocState.heapMem (Mem.loc m₀) hl)
            → LocState.ev-log (Mem.loc m) ≡ LocState.ev-log (Mem.loc m₀)
            → ∀ {B : LTy} (φ : Id → ℕ) (alF : AllocState {FS}) (u : MV B) → VV (φ , hpOf m , alF) u (xw ∷ [])
            → Res frm₀ bl₀ cK st₀ e₀ m₀ g as r₀ xw wC k (λ h → VV (φ , h , alF) u (xw ∷ []))
    nodeFin frm₀ bl₀ cK st₀ e₀ m₀ as r₀ aw eg hm k cw xw cq {σE} {σ5} eσ n₀ R6 T6 N e m RO TO S₆ OFF LOG φ alF u GOT = fin (n₀ + (N + 4)) RUN TRb
      where
        stF = susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀
        a₀ = Mem.alloc (enterM (fr F) m₀)
        TL = tailRun stF N e m cw RO TO S₆
        m₉ : Mem
        m₉ = popM (popM m)
        S₉ : Stk (bumpN wC k a₀) (AllocState.freed a₀) [] m₉
        S₉ = proj₁ (proj₂ (proj₂ TL))
        SM₉ : Same m m₉
        SM₉ = proj₂ (proj₂ (proj₂ TL))
        AL9 : Mem.alloc m₉ ≡ bumpN wC k a₀
        AL9 = trans (Stk.al S₉) (bumpN-freed wC k a₀)
        σ9 : VState
        σ9 = vstate (fr F) (VFun.blocks F) (ret (acc ∷ [])) (set (set e d (SV-Tag nullTag)) acc cw) m₉ stF
        RUN = subst (λ σ → stepsS P (n₀ + (N + 4)) σ ≡ σ9) eσ (steps-∘ n₀ (N + 4) σE σ5 σ9 R6 (proj₁ TL))
        TRb = subst (Tr (n₀ + (N + 4))) eσ (tr-+ {n₀} {N + 4} {σE} T6 (subst (Tr (N + 4)) (sym R6) (proj₁ (proj₂ TL))))
        -- the end at a variable count (so no step is computed in conversion)
        fin : ∀ N₁ → stepsS P N₁ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) aw) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀)) ≡ σ9 → Tr N₁ (vstate (fr F) (VFun.blocks F) (VFun.entry F) (sets ∅ (VFun.params F) aw) (enterM (fr F) m₀) (susp frm₀ bl₀ e₀ cK (r₀ ∷ []) ∷ st₀))
            → Res frm₀ bl₀ cK st₀ e₀ m₀ g as r₀ xw wC k (λ h → VV (φ , h , alF) u (xw ∷ []))
        fin N₁ RN TR = record
          { N = suc (N₁ + 1) ; m′ = mem (Mem.loc m₉) (leave-frame (Mem.alloc m₉)) ; run = proj₁ WRp
          ; off = λ hl nr → trans (Same.s-heap SM₉ hl) (OFF hl nr)
          ; got = vv-frame {φ} (record { h-miss = λ hl _ → Same.s-heap SM₉ hl ; a-size = λ _ → refl ; a-next = refl ; a-free = λ _ _ → refl })
                    (λ _ _ _ → Data.List.Relation.Unary.All.[]) GOT
          ; al = trans (cong leave-frame AL9) (bumpN-leave wC k a₀ refl)
          ; hlt = Stk.hlt S₉ ; log = trans (Same.s-log SM₉) LOG ; tr = proj₂ WRp }
          where
            WRp = WA.wrap frm₀ bl₀ cK st₀ e₀ m₀ as r₀ aw eg hm N₁ (set (set e d (SV-Tag nullTag)) acc cw) m₉ RN
                    (trans (set-hit (set e d (SV-Tag nullTag)) acc cw) (cong just cq)) (Stk.hlt S₉)
                    (trans (cong AllocState.frame-slots AL9) (bumpN-slots wC k a₀))
                    (trans (cong (λ a → by-call (AllocState.marks a)) AL9) (cong by-call (bumpN-marks wC k a₀))) TR
