-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.Loop — plan 0.159 arm 3 (foldl) B: ★ THE WALK'S LOOP ON THE MACHINE
-- (`Lowering.AccWalkCode.listOwn`'s block 1, `Arm.Monoid.Loop`'s form): from a cell of the list's segment, the step's
-- code (any code that, at the cell, leaves the next accumulator's word in `acc`: `StepH`), the cell kept as the last
-- (`vmov l x`), its link loaded into `x`, the branch on it; at the segment's end, the end block with the accumulator
-- the steps' over the heads (`WalkW`), the first cell where it was, the last in `l`, only registers changed.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_)
open import Data.List using (List; []; _∷_; map)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Unit.Base using (tt)
open import Data.Bool.Base using (false)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)

module Once.LinCore.VCode.Arm.Walk.Loop
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; VIns; vld; vmov; vfreec; brt; jmp; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.CoreOpt.Recognise.Entry using (g-head)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; module Lowering)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue

module WL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; blockAt; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (LSeg; lseg-stable; lseg-g; Kept; module Kept; kept-trans; kept-ld; kept-refl; mov-step; jump-eq; jmp-step; brt-step; step+; lastI;
           Cells; cells-eq; Freed; module Freed; freed-nil; kept-freed; freeRun)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-step; tr-+; steps-+)
  open Lowering U ncty using (consHead; seqI)

  -- a run, then a run from where it ended (the states are arguments: nothing runs the machine)
  steps-then : ∀ n k σ σ′ σ″ → stepsS P n σ ≡ σ′ → stepsS P k σ′ ≡ σ″ → stepsS P (n + k) σ ≡ σ″
  steps-then n k σ σ′ σ″ p q = trans (steps-+ n k σ) (trans (cong (stepsS P k) p) q)

  -- a step, then the rest's trace (the states explicit)
  tr-then : ∀ {N σ σ₁} → stepS P σ ≡ σ₁ → VResR σ → Tr N σ₁ → Tr (suc N) σ
  tr-then {N} e r t = tr-step r (subst (Tr N) (sym e) t)

  -- the steps over the heads, the accumulator's chain
  data WalkW {Sem Acc : Set} (StepR : Sem → Acc → Acc → Set) : List Sem → Acc → Acc → Set where
    ww-nil  : ∀ {h} → WalkW StepR [] h h
    ww-cons : ∀ {x xs h h′ w} → StepR x h h′ → WalkW StepR xs h′ w → WalkW StepR (x ∷ xs) h w

  -- `xN` the node, `acc` the accumulator, `f` the first cell, `l` the last so far (distinct where one is written)
  module Walk (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN acc f l : ℕ) (stepC : List (VIns ℕ))
              (dxl : ¬ xN ≡ l) (dax : ¬ acc ≡ xN) (dal : ¬ acc ≡ l) (dfx : ¬ f ≡ xN) (dfl : ¬ f ≡ l)
              {Sem Acc : Set} (hw : Sem → W) (aw : Acc → W) (StepR : Sem → Acc → Acc → Set)
              (Inv : Mem → Set) (inv-kept : ∀ {m m′} → Kept m m′ → Inv m → Inv m′) where

    -- ★ the step's run: the next accumulator's word in `acc`, the node and the first cell where they were
    record StepOut (e : Env) (m : Mem) (k : VCode ℕ) (h′ : Acc) : Set where
      field
        N     : ℕ
        e′    : Env
        m′    : Mem
        run   : stepsS P N (vstate frm bl (seqI stepC k) e m st) ≡ vstate frm bl k e′ m′ st
        acc-e : e′ acc ≡ just (aw h′)
        x-e   : e′ xN ≡ e xN
        f-e   : e′ f ≡ e f
        kpt   : Kept m m′
        tr    : Tr N (vstate frm bl (seqI stepC k) e m st)

    StepH : Set
    StepH = ∀ {x h h′} → StepR x h h′ → ∀ (e : Env) m i nx k → e xN ≡ just (cellPtr i) → e acc ≡ just (aw h)
          → LocState.heapMem (Mem.loc m) (cellLoc i consHead) ≡ just (hw x)
          → LocState.heapMem (Mem.loc m) (cellLoc i cellLink) ≡ just nx
          → LocState.halted (Mem.loc m) ≡ false → Inv m → StepOut e m k h′

    module Body (stepH : StepH) (eb : VCode ℕ)
                (bc : blockAt bl 1 ≡ just (vblock [] (seqI stepC (vmov l xN ⨾ vld xN xN cellLink ⨾ brt xN 2 [] 1 []))))
                (be : blockAt bl 2 ≡ just (vblock [] eb)) where
      brtC cont cbody : VCode ℕ
      brtC  = brt xN 2 [] 1 []
      cont  = vmov l xN ⨾ vld xN xN cellLink ⨾ brtC
      cbody = seqI stepC cont

      record Out (e : Env) (m : Mem) (w : Acc) (i : Id) (is : List Id) : Set where
        field
          N     : ℕ
          e′    : Env
          m′    : Mem
          run   : stepsS P N (vstate frm bl cbody e m st) ≡ vstate frm bl eb e′ m′ st
          acc-e : e′ acc ≡ just (aw w)
          f-e   : e′ f ≡ e f
          l-e   : e′ l ≡ just (cellPtr (lastI i is))
          kpt   : Kept m m′
          inv   : Inv m′
          tr    : Tr N (vstate frm bl cbody e m st)

      -- ★ THE LOOP: from a cell of the segment to the end block
      loop : ∀ xs is {x h w i} (e : Env) m → WalkW StepR (x ∷ xs) h w → e xN ≡ just (cellPtr i) → e acc ≡ just (aw h)
           → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (map hw (x ∷ xs)) (i ∷ is)
           → LocState.halted (Mem.loc m) ≡ false → Inv m → Out e m w i is
      loop [] [] {x} {h} {w} {i} e m (ww-cons sr ww-nil) ex ea (_ , hh , n , hn , refl) hm iv = record
        { N = StepOut.N S + 3 ; e′ = e₃ ; m′ = m₂
        ; run = steps-then (StepOut.N S) 3 σ₀ σ₁ _ (StepOut.run S) (step+ 2 σ₁ σ₂ M (step+ 1 σ₂ σ₃ L (step+ 0 σ₃ _ B refl)))
        ; acc-e = trans (set-miss e₂ xN _ acc dax) (trans (set-miss e₁ l _ acc dal) (StepOut.acc-e S))
        ; f-e = trans (set-miss e₂ xN _ f dfx) (trans (set-miss e₁ l _ f dfl) (StepOut.f-e S))
        ; l-e = trans (set-miss e₂ xN _ l (λ q → dxl (sym q))) (set-hit e₁ l _)
        ; kpt = K₂ ; inv = inv-kept K₂ iv
        ; tr = tr-+ (StepOut.tr S) (subst (Tr 3) (sym (StepOut.run S)) (tr-then M (λ _ → tt) (tr-then L (λ _ → tt) (tr-then B (λ _ → tt) (λ _ ())))))
        }
        where
          S  = stepH sr e m i n cont ex ea hh hn hm iv
          e₁ = StepOut.e′ S
          m₁ = StepOut.m′ S
          K₁ = StepOut.kpt S
          e₂ = set e₁ l (cellPtr i)
          e₃ = set e₂ xN n
          m₂ = ldM m₁ (cellPtr i) n
          K₂ = kept-trans K₁ (kept-ld m₁ (cellPtr i) n (Kept.k-hlt K₁))
          x₁ : e₁ xN ≡ just (cellPtr i)
          x₁ = trans (StepOut.x-e S) ex
          σ₀ = vstate frm bl cbody e m st
          σ₁ = vstate frm bl cont e₁ m₁ st
          σ₂ = vstate frm bl (vld xN xN cellLink ⨾ brtC) e₂ m₁ st
          σ₃ = vstate frm bl brtC e₃ m₂ st
          M : stepS P σ₁ ≡ σ₂
          M = mov-step frm bl (vld xN xN cellLink ⨾ brtC) st l xN e₁ m₁ x₁ (Kept.k-hlt K₁)
          L : stepS P σ₂ ≡ σ₃
          L = ld-step frm bl brtC st xN xN cellLink i e₂ m₁ (trans (set-miss e₁ l _ xN dxl) x₁) (trans (Kept.k-heap K₁ _) hn) (Kept.k-hlt K₁)
          B : stepS P σ₃ ≡ vstate frm bl eb e₃ m₂ st
          B = trans (brt-step frm bl st xN 2 [] 1 [] e₃ m₂ (set-hit e₂ xN n) refl (Kept.k-hlt K₂)) (jump-eq σ₃ 2 [] be refl)
      loop (x′ ∷ xs′) (i′ ∷ is′) {x} {h} {w} {i} e m (ww-cons {h′ = h′} sr rest) ex ea (_ , hh , n , hn , (refl , seg′)) hm iv = record
        { N = StepOut.N S + 3 + Out.N Q ; e′ = Out.e′ Q ; m′ = Out.m′ Q
        ; run = steps-then (StepOut.N S + 3) (Out.N Q) σ₀ σ₄ _ R3 (Out.run Q)
        ; acc-e = Out.acc-e Q
        ; f-e = trans (Out.f-e Q) (trans (set-miss e₂ xN _ f dfx) (trans (set-miss e₁ l _ f dfl) (StepOut.f-e S)))
        ; l-e = Out.l-e Q
        ; kpt = kept-trans K₂ (Out.kpt Q) ; inv = Out.inv Q
        ; tr = tr-+ (tr-+ (StepOut.tr S) (subst (Tr 3) (sym (StepOut.run S)) (tr-then M (λ _ → tt) (tr-then L (λ _ → tt) (tr-then B (λ _ → tt) (λ _ ()))))))
                    (subst (Tr (Out.N Q)) (sym R3) (Out.tr Q))
        }
        where
          S  = stepH sr e m i n cont ex ea hh hn hm iv
          e₁ = StepOut.e′ S
          m₁ = StepOut.m′ S
          K₁ = StepOut.kpt S
          e₂ = set e₁ l (cellPtr i)
          e₃ = set e₂ xN n
          m₂ = ldM m₁ (cellPtr i) n
          K₂ = kept-trans K₁ (kept-ld m₁ (cellPtr i) n (Kept.k-hlt K₁))
          x₁ : e₁ xN ≡ just (cellPtr i)
          x₁ = trans (StepOut.x-e S) ex
          σ₀ = vstate frm bl cbody e m st
          σ₁ = vstate frm bl cont e₁ m₁ st
          σ₂ = vstate frm bl (vld xN xN cellLink ⨾ brtC) e₂ m₁ st
          σ₃ = vstate frm bl brtC e₃ m₂ st
          M : stepS P σ₁ ≡ σ₂
          M = mov-step frm bl (vld xN xN cellLink ⨾ brtC) st l xN e₁ m₁ x₁ (Kept.k-hlt K₁)
          L : stepS P σ₂ ≡ σ₃
          L = ld-step frm bl brtC st xN xN cellLink i e₂ m₁ (trans (set-miss e₁ l _ xN dxl) x₁) (trans (Kept.k-heap K₁ _) hn) (Kept.k-hlt K₁)
          B : stepS P σ₃ ≡ vstate frm bl cbody e₃ m₂ st
          B = trans (brt-step frm bl st xN 2 [] 1 [] e₃ m₂ (set-hit e₂ xN n) refl (Kept.k-hlt K₂)) (jump-eq σ₃ 1 [] bc refl)
          σ₄ = vstate frm bl cbody e₃ m₂ st
          R3 : stepsS P (StepOut.N S + 3) σ₀ ≡ σ₄
          R3 = steps-then (StepOut.N S) 3 σ₀ σ₁ σ₄ (StepOut.run S) (step+ 2 σ₁ σ₂ M (step+ 1 σ₂ σ₃ L (step+ 0 σ₃ σ₄ B refl)))
          Q : Out e₃ m₂ w i′ is′
          Q = loop xs′ is′ {x′} {h′} {w} {i′} e₃ m₂ rest (set-hit e₂ xN n)
                (trans (set-miss e₂ xN _ acc dax) (trans (set-miss e₁ l _ acc dal) (StepOut.acc-e S)))
                (lseg-stable (Kept.k-heap K₂) (map hw (x′ ∷ xs′)) (i′ ∷ is′) (refl , seg′))
                (Kept.k-hlt K₂) (inv-kept K₂ iv)

    -- ★★ THE OWNED WALK'S FUNCTION BODY (`listOwn`): the entry's branch, the first cell kept (block 0), the loop, the
    -- segment spliced onto the free list whole (block 2, `vfreec`), the `ret` of the accumulator (block 3)
    module Fn (stepH : StepH) (wC : ℕ) (daf : ¬ acc ≡ f)
              (b0 : blockAt bl 0 ≡ just (vblock [] (vmov f xN ⨾ jmp 1 [])))
              (bc : blockAt bl 1 ≡ just (vblock [] (seqI stepC (vmov l xN ⨾ vld xN xN cellLink ⨾ brt xN 2 [] 1 []))))
              (b2 : blockAt bl 2 ≡ just (vblock [] (vfreec f l wC ⨾ jmp 3 [])))
              (b3 : blockAt bl 3 ≡ just (vblock [] (ret (acc ∷ [])))) where
      open Body stepH (vfreec f l wC ⨾ jmp 3 []) bc b2 using (Out; module Out; loop; cbody)

      entC retC : VCode ℕ
      entC = brt xN 3 [] 0 []
      retC = ret (acc ∷ [])

      fnRun : ∀ xs is {h w} (e : Env) m {xw} → WalkW StepR xs h w → e xN ≡ just xw → e acc ≡ just (aw h)
            → LSeg (LocState.heapMem (Mem.loc m)) xw (map hw xs) is → Cells wC (Mem.alloc m) is
            → LocState.halted (Mem.loc m) ≡ false → Inv m
            → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate frm bl entC e m st) ≡ vstate frm bl retC e′ m′ st
                × e′ acc ≡ just (aw w) × Freed m m′ is × Tr N (vstate frm bl entC e m st)
      -- the empty list: straight to the `ret`
      fnRun [] [] e m ww-nil ex ea refl C hm iv =
        1 , e , m , step+ 0 σE _ B refl , ea , freed-nil (kept-refl m hm) , tr-then B (λ _ → tt) (λ _ ())
        where
          σE = vstate frm bl entC e m st
          B : stepS P σE ≡ vstate frm bl retC e m st
          B = trans (brt-step frm bl st xN 3 [] 0 [] e m ex refl hm) (jump-eq σE 3 [] b3 refl)
      fnRun (x ∷ xs) (i ∷ is) {h} {w} e m ww ex ea (refl , seg) C hm iv =
        suc (suc (suc (Out.N O + 2))) , e′ , proj₁ FR
        , step+ (suc (suc (Out.N O + 2))) σE σ0 B (step+ (suc (Out.N O + 2)) σ0 σ1 M0 (step+ (Out.N O + 2) σ1 σ2 J1 (steps-then (Out.N O) 2 σ2 σ3 _ (Out.run O)
            (step+ 1 σ3 σ4 (proj₁ (proj₂ FR)) (step+ 0 σ4 _ J3 refl)))))
        , Out.acc-e O
        , kept-freed (Out.kpt O) (proj₂ (proj₂ FR))
        , tr-then B (λ _ → tt) (tr-then M0 (λ _ → tt) (tr-then J1 (λ _ → tt)
            (tr-+ (Out.tr O) (subst (Tr 2) (sym (Out.run O))
               (tr-then (proj₁ (proj₂ FR)) (λ _ → tt) (tr-then J3 (λ _ → tt) (λ _ ())))))))
        where
          e₀ = set e f (cellPtr i)
          σE = vstate frm bl entC e m st
          σ0 = vstate frm bl (vmov f xN ⨾ jmp 1 []) e m st
          σ1 = vstate frm bl (jmp 1 []) e₀ m st
          σ2 = vstate frm bl cbody e₀ m st
          B : stepS P σE ≡ σ0
          B = trans (brt-step frm bl st xN 3 [] 0 [] e m ex refl hm) (jump-eq σE 0 [] b0 refl)
          M0 : stepS P σ0 ≡ σ1
          M0 = mov-step frm bl (jmp 1 []) st f xN e m ex hm
          J1 : stepS P σ1 ≡ σ2
          J1 = jmp-step frm bl st 1 [] e₀ m bc refl hm
          O : Out e₀ m w i is
          O = loop xs is e₀ m ww (trans (set-miss e f _ xN (λ q → dfx (sym q))) ex) (trans (set-miss e f _ acc daf) ea) (refl , seg) hm iv
          e′ = Out.e′ O
          m′ = Out.m′ O
          σ3 = vstate frm bl (vfreec f l wC ⨾ jmp 3 []) e′ m′ st
          FR = freeRun g-head frm bl st wC f l (jmp 3 []) e′ m′ i (map hw xs) is (hw x)
                 (trans (Out.f-e O) (set-hit e f _)) (Out.l-e O)
                 (lseg-g g-head (hw x ∷ map hw xs) (i ∷ is) (lseg-stable (Kept.k-heap (Out.kpt O)) (hw x ∷ map hw xs) (i ∷ is) (refl , seg)))
                 (cells-eq (Kept.k-al (Out.kpt O)) C) (Kept.k-hlt (Out.kpt O))
          σ4 = vstate frm bl (jmp 3 []) e′ (proj₁ FR) st
          J3 : stepS P σ4 ≡ vstate frm bl retC e′ (proj₁ FR) st
          J3 = jmp-step frm bl st 3 [] e′ (proj₁ FR) b3 refl (Freed.f-hlt (proj₂ (proj₂ FR)))

    -- ★★ THE LENT WALK'S FUNCTION BODY (`listLent`): its entry is the loop's branch; a cell's round the step, the link
    -- loaded into `f` (the walk's `t`), moved to the node, the branch again; nil: the `ret` of the accumulator. Nothing
    -- freed: only registers change.
    module Lent (stepH : StepH) (daf : ¬ acc ≡ f)
                (b0 : blockAt bl 0 ≡ just (vblock [] (seqI stepC (vld f xN cellLink ⨾ vmov xN f ⨾ brt xN 1 [] 0 []))))
                (b1 : blockAt bl 1 ≡ just (vblock [] (ret (acc ∷ [])))) where
      entB contB cbodyB retB : VCode ℕ
      entB   = brt xN 1 [] 0 []
      contB  = vld f xN cellLink ⨾ vmov xN f ⨾ entB
      cbodyB = seqI stepC contB
      retB   = ret (acc ∷ [])

      fnRunB : ∀ xs is {h w} (e : Env) m {xw} → WalkW StepR xs h w → e xN ≡ just xw → e acc ≡ just (aw h)
             → LSeg (LocState.heapMem (Mem.loc m)) xw (map hw xs) is → LocState.halted (Mem.loc m) ≡ false → Inv m
             → Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′ → stepsS P N (vstate frm bl entB e m st) ≡ vstate frm bl retB e′ m′ st
                 × e′ acc ≡ just (aw w) × Kept m m′ × Tr N (vstate frm bl entB e m st)
      fnRunB [] [] e m ww-nil ex ea refl hm iv =
        1 , e , m , step+ 0 σE _ B refl , ea , kept-refl m hm , tr-then B (λ _ → tt) (λ _ ())
        where
          σE = vstate frm bl entB e m st
          B : stepS P σE ≡ vstate frm bl retB e m st
          B = trans (brt-step frm bl st xN 1 [] 0 [] e m ex refl hm) (jump-eq σE 1 [] b1 refl)
      fnRunB (x ∷ xs) (i ∷ is) {h} {w} e m (ww-cons {h′ = h′} sr rest) ex ea (refl , hh , n , hn , seg′) hm iv =
        suc (StepOut.N S + 2 + proj₁ R) , proj₁ (proj₂ R) , proj₁ (proj₂ (proj₂ R))
        , step+ (StepOut.N S + 2 + proj₁ R) σE σ0 B
            (steps-then (StepOut.N S + 2) (proj₁ R) σ0 σ3 _ R3 (proj₁ (proj₂ (proj₂ (proj₂ R)))))
        , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R))))
        , kept-trans K₂ (proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))))
        , tr-then B (λ _ → tt) (tr-+ (tr-+ (StepOut.tr S) (subst (Tr 2) (sym (StepOut.run S)) (tr-then L (λ _ → tt) (tr-then M (λ _ → tt) (λ _ ())))))
            (subst (Tr (proj₁ R)) (sym R3) (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R))))))))
        where
          σE = vstate frm bl entB e m st
          σ0 = vstate frm bl cbodyB e m st
          B : stepS P σE ≡ σ0
          B = trans (brt-step frm bl st xN 1 [] 0 [] e m ex refl hm) (jump-eq σE 0 [] b0 refl)
          S  = stepH sr e m i n contB ex ea hh hn hm iv
          e₁ = StepOut.e′ S
          m₁ = StepOut.m′ S
          K₁ = StepOut.kpt S
          x₁ : e₁ xN ≡ just (cellPtr i)
          x₁ = trans (StepOut.x-e S) ex
          e₂ = set e₁ f n
          m₂ = ldM m₁ (cellPtr i) n
          K₂ = kept-trans K₁ (kept-ld m₁ (cellPtr i) n (Kept.k-hlt K₁))
          e₃ = set e₂ xN n
          σ1 = vstate frm bl contB e₁ m₁ st
          σ2 = vstate frm bl (vmov xN f ⨾ entB) e₂ m₂ st
          σ3 = vstate frm bl entB e₃ m₂ st
          L : stepS P σ1 ≡ σ2
          L = ld-step frm bl (vmov xN f ⨾ entB) st f xN cellLink i e₁ m₁ x₁ (trans (Kept.k-heap K₁ _) hn) (Kept.k-hlt K₁)
          M : stepS P σ2 ≡ σ3
          M = mov-step frm bl entB st xN f e₂ m₂ (set-hit e₁ f n) (Kept.k-hlt K₂)
          R3 : stepsS P (StepOut.N S + 2) σ0 ≡ σ3
          R3 = steps-then (StepOut.N S) 2 σ0 σ1 σ3 (StepOut.run S) (step+ 1 σ1 σ2 L (step+ 0 σ2 σ3 M refl))
          R = fnRunB xs is {h′} {w} e₃ m₂ rest (set-hit e₂ xN n)
                (trans (set-miss e₂ xN _ acc dax) (trans (set-miss e₁ f _ acc daf) (StepOut.acc-e S)))
                (lseg-stable (Kept.k-heap K₂) (map hw xs) is seg′) (Kept.k-hlt K₂) (inv-kept K₂ iv)
