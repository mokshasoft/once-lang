-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Monoid.Drain — plan 0.159 T3b S6a (D768; docs/design/t3b/design.md §5,
-- bench/cata/hand/monoid-target.md §2b): ★ THE DRAIN LOOP on the VCode machine, a loop over a list
-- segment (D632's shape, `VCode.Arm.Monoid.Loop.LSeg`).
--
-- `VCode.Compile.Lower.CaseCode`'s blocks run from a cell of a segment whose heads are tags: the cons
-- block loads the head and branches on it; at the unit's tag the unit's side loads the link and goes
-- on (or, at nil, to the end without a zero); at the zero's tag the drain walks the rest to its last
-- cell (the end at a zero). The walk keeps no accumulator: what it has passed holds only units, so the
-- answer is the nil's tag unless a zero was met (`cons`'s `val`: the right fold of `CaseForm.caseOp`,
-- by `zero-at`/`unit-at`, stdlib's `∧`/`∨` zero and unit). The ends free the whole segment, first to
-- last (`Loop.freeRun`), and return the tag (`Fin`). Each run carries its residue trace (D744): every
-- instruction of the arm is plain (no sigop, no call), so each state's residue is `⊤`.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
import Data.Nat
open import Data.Bool using (Bool; true; false; not; if_then_else_)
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

module Once.LinCore.VCode.Arm.Monoid.Drain
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; VCode; vld; vmov; vfreec; vtag; brt; jmp; ret; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; tagN; module Lowering)
open import Once.LinCore.VCode.Arm.Monoid.Loop fmt ans bw using (module L; nm-ne)
open import Once.LinCore.CoreOpt.Recognise.Entry using (g-head)
open import Once.LinCore.VCode.Arm.Monoid.CaseForm fmt ans bw using (caseOp)
open import Data.List.Membership.Propositional using (_∈_)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue

------------------------------------------------------------------------
-- the monoid at a cell: its tag the zero, or the unit (`CaseForm.zero-op`, `unit-op`)
------------------------------------------------------------------------

-- the tag `b` is the zero `z`
isZ : Bool → Bool → Bool
isZ z b = if z then b else not b

zero-at : ∀ z b y → isZ z b ≡ true → caseOp z b y ≡ z
zero-at false false y _  = refl
zero-at true  true  y _  = refl
zero-at false true  y ()
zero-at true  false y ()

unit-at : ∀ z b y → isZ z b ≡ false → caseOp z b y ≡ y
unit-at false true  y _  = refl
unit-at true  false y _  = refl
unit-at false false y ()
unit-at true  true  y ()

module D {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt; jumpS)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (ldM; ld-step; tag-step; tagM; steps-+)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; VResR; tr-0; tr-step; tr-+)
  open L {FS} U ncty wordOf ldConst fr P using (LSeg; lseg-stable; lseg-g; Kept; kept-trans; kept-refl; kept-ld; mov-step; jump-eq; brt-step;
    gets2; lastI; Cells; Freed; freeRun; jmp-step; freed-nil; kept-freed; cells-eq; nilW)
  open Lowering U ncty using (module CaseCode; consHead)

  -- a tag's word
  tagW : Bool → W
  tagW b = SV-Tag (tagN b)

  ----------------------------------------------------------------------
  -- 1. ★ RUNS WITH THEIR TRACES, the states explicit (nothing runs the machine to compare them)
  ----------------------------------------------------------------------

  record Go (N : ℕ) (σ σ′ : VState) : Set where
    constructor go
    field
      steps : stepsS P N σ ≡ σ′
      tr    : Tr N σ

  go-0 : ∀ σ → Go 0 σ σ
  go-0 σ = go refl tr-0

  go-step : ∀ {N} σ σ′ {σ″} → stepS P σ ≡ σ′ → VResR σ → Go N σ′ σ″ → Go (suc N) σ σ″
  go-step {N} σ σ′ e r (go s t) = go (trans (cong (stepsS P N) e) s) (tr-step {N} {σ} r (subst (Tr N) (sym e) t))

  go-+ : ∀ a {b} σ σ′ {σ″} → Go a σ σ′ → Go b σ′ σ″ → Go (a + b) σ σ″
  go-+ a {b} σ σ′ (go s₁ t₁) (go s₂ t₂) = go (trans (steps-+ a b σ) (trans (cong (stepsS P b) s₁) s₂)) (tr-+ {a} {b} {σ} t₁ (subst (Tr b) (sym s₁) t₂))

  -- a tag literal keeps the machine
  kept-tag : ∀ m t → LocState.halted (Mem.loc m) ≡ false → Kept m (tagM m t)
  kept-tag m t h = record { k-heap = λ _ → refl ; k-al = refl ; k-hlt = h ; k-log = refl ; k-flt = refl ; k-lft = refl }

  -- freed, then kept
  freed-kept : ∀ {m₀ m₁ m₂ is} → Freed m₀ m₁ is → Kept m₁ m₂ → Freed m₀ m₂ is
  freed-kept F K = record { f-miss = λ hl nes → trans (Kept.k-heap K hl) (Freed.f-miss F hl nes)
                          ; f-hit = λ hl mm → trans (Kept.k-heap K hl) (Freed.f-hit F hl mm)
                          ; f-M = Freed.f-M F ; f-al = trans (Kept.k-al K) (Freed.f-al F) ; f-M-miss = Freed.f-M-miss F
                          ; f-hlt = Kept.k-hlt K ; f-log = trans (Kept.k-log K) (Freed.f-log F) }

  -- ★ the cons block's branch on a cell's tag `b`: to the drain at the zero, to the unit's side else
  side-step : ∀ frm bl st (z b : Bool) h ld lc as (e : Env) m → e h ≡ just (tagW b) → LocState.halted (Mem.loc m) ≡ false
            → stepS P (vstate frm bl (brt h (if z then lc else ld) as (if z then ld else lc) as) e m st)
              ≡ jumpS (vstate frm bl (brt h (if z then lc else ld) as (if z then ld else lc) as) e m st) (if isZ z b then ld else lc) as
  side-step frm bl st false false h ld lc as e m eh hm = brt-step frm bl st h ld as lc as e m eh refl hm
  side-step frm bl st false true  h ld lc as e m eh hm = brt-step frm bl st h ld as lc as e m eh refl hm
  side-step frm bl st true  false h ld lc as e m eh hm = brt-step frm bl st h lc as ld as e m eh refl hm
  side-step frm bl st true  true  h ld lc as e m eh hm = brt-step frm bl st h lc as ld as e m eh refl hm

  ----------------------------------------------------------------------
  -- 2. ★ THE ARM'S BLOCKS, RUN
  ----------------------------------------------------------------------

  module CA (wE wC : ℕ) (c z : Bool) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List (Machine.Susp {FS} {ℕ} Data.Nat._≟_ ldConst fr)) where
    open CaseCode wE wC c z

    ne : ∀ {a b} → ¬ a ≡ b → ¬ wE + a ≡ wE + b
    ne = nm-ne wE

    σ : VCode ℕ → Env → Mem → VState
    σ k e m = vstate frm bl k e m st

    -- ★ a walk's two steps (`vmov p cl ⨾ vld n cl cellLink`): the cell kept as the previous, its link loaded
    record Walk loud (p n cl : ℕ) (k : VCode ℕ) (e : Env) (m : Mem) (i : Id) (w : W) : Set where
      field
        e₂  : Env
        m₂  : Mem
        kpt : Kept m m₂
        n-e : e₂ n ≡ just w
        p-e : e₂ p ≡ just (cellPtr i)
        old : ∀ k → ¬ k ≡ n → ¬ k ≡ p → e₂ k ≡ e k

    -- the branch on the link that ends a walk
    walk : ∀ p n cl t l₀ a₀ l₁ a₁ (e : Env) m {i w} → ¬ cl ≡ p → ¬ p ≡ n → e cl ≡ just (cellPtr i)
         → LocState.heapMem (Mem.loc m) (cellLoc i cellLink) ≡ just w → LocState.halted (Mem.loc m) ≡ false
         → Σ (Walk p n cl (brt t l₀ a₀ l₁ a₁) e m i w) λ R
             → Go 2 (σ (vmov p cl ⨾ vld n cl cellLink ⨾ brt t l₀ a₀ l₁ a₁) e m) (σ (brt t l₀ a₀ l₁ a₁) (Walk.e₂ R) (Walk.m₂ R))
    walk p n cl t l₀ a₀ l₁ a₁ e m {i} {w} np pn ecl hw hm =
      record { e₂ = e₂ ; m₂ = ldM m (cellPtr i) w ; kpt = kept-ld m (cellPtr i) w hm
             ; n-e = set-hit e₁ n w ; p-e = trans (set-miss e₁ n w p pn) (set-hit e p (cellPtr i))
             ; old = λ k kn kp → trans (set-miss e₁ n w k kn) (set-miss e p (cellPtr i) k kp) }
      , go-step (σ (vmov p cl ⨾ vld n cl cellLink ⨾ B) e m) (σ (vld n cl cellLink ⨾ B) e₁ m)
          (mov-step frm bl (vld n cl cellLink ⨾ B) st p cl e m ecl hm) (λ _ → tt)
          (go-step (σ (vld n cl cellLink ⨾ B) e₁ m) (σ B e₂ (ldM m (cellPtr i) w))
             (ld-step frm bl B st n cl cellLink i e₁ m (trans (set-miss e p (cellPtr i) cl np) ecl) hw hm) (λ _ → tt)
             (go-0 (σ B e₂ (ldM m (cellPtr i) w))))
      where
        B = brt t l₀ a₀ l₁ a₁
        e₁ = set e p (cellPtr i)
        e₂ = set e₁ n w

    module Go′ (bc : blockAt bl consL ≡ just (vblock (cl₁ ∷ f₁ ∷ []) consC))
               (bu : blockAt bl contL ≡ just (vblock (cl₂ ∷ f₂ ∷ []) contC))
               (bd : blockAt bl drainL ≡ just (vblock (cl₃ ∷ f₃ ∷ []) drainC))
               (beU : blockAt bl endUL ≡ just (vblock (f₄ ∷ l₄ ∷ []) endUC))
               (beZ : blockAt bl endZL ≡ just (vblock (f₅ ∷ l₅ ∷ []) endZC))
               (bn : blockAt bl nilL ≡ just (vblock [] nilC)) where

      ------------------------------------------------------------------
      -- ★ THE DRAIN: from a cell to the end at a zero, three steps a cell
      ------------------------------------------------------------------

      drainN : List W → ℕ
      drainN []       = 3
      drainN (_ ∷ hs) = 3 + drainN hs

      brtD : VCode ℕ
      brtD = brt n₃ endZL (f₃ ∷ p₃ ∷ []) drainL (n₃ ∷ f₃ ∷ [])

      record DOut (e : Env) (m : Mem) (hs : List W) (is : List Id) (i : Id) (f : W) : Set where
        field
          e′  : Env
          m′  : Mem
          run : Go (drainN hs) (σ drainC e m) (σ endZC e′ m′)
          f-e : e′ f₅ ≡ just f
          l-e : e′ l₅ ≡ just (cellPtr (lastI i is))
          kpt : Kept m m′

      drain : ∀ hs is {i h f} (e : Env) m → e cl₃ ≡ just (cellPtr i) → e f₃ ≡ just f
            → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is) → LocState.halted (Mem.loc m) ≡ false
            → DOut e m hs is i f
      drain [] [] {i} {h} {f} e m ecl ef (_ , hh , n , hn , refl) hm =
        record { e′ = e₃ ; m′ = Walk.m₂ R ; run = go-+ 2 (σ drainC e m) (σ brtD e₂ m₂) (proj₂ WR)
                   (go-step (σ brtD e₂ m₂) (σ endZC e₃ m₂)
                      (trans (brt-step frm bl st n₃ endZL (f₃ ∷ p₃ ∷ []) drainL (n₃ ∷ f₃ ∷ []) e₂ m₂ (Walk.n-e R) refl hm₂)
                             (jump-eq (σ brtD e₂ m₂) endZL (f₃ ∷ p₃ ∷ []) beZ (gets2 e₂ {f₃} {p₃} ef₂ (Walk.p-e R))))
                      (λ _ → tt) (go-0 (σ endZC e₃ m₂)))
               ; f-e = trans (set-miss (set e₂ f₅ f) l₅ (cellPtr i) f₅ (ne (λ ()))) (set-hit e₂ f₅ f)
               ; l-e = set-hit (set e₂ f₅ f) l₅ (cellPtr i)
               ; kpt = Walk.kpt loud R }
        where
          WR = walk p₃ n₃ cl₃ n₃ endZL (f₃ ∷ p₃ ∷ []) drainL (n₃ ∷ f₃ ∷ []) e m {i} {nilW} (ne (λ ())) (ne (λ ())) ecl hn hm
          R  = proj₁ WR
          e₂ = Walk.e₂ R
          m₂ = Walk.m₂ R
          hm₂ = Kept.k-hlt (Walk.kpt loud R)
          ef₂ : e₂ f₃ ≡ just f
          ef₂ = trans (Walk.old loud R f₃ (ne (λ ())) (ne (λ ()))) ef
          e₃ = sets e₂ (f₅ ∷ l₅ ∷ []) (f ∷ cellPtr i ∷ [])
      drain (h′ ∷ hs′) (i′ ∷ is′) {i} {h} {f} e m ecl ef (_ , hh , n , hn , (refl , rest′)) hm =
        record { e′ = DOut.e′ Q ; m′ = DOut.m′ Q
               ; run = go-+ 2 (σ drainC e m) (σ brtD e₂ m₂) (proj₂ WR)
                   (go-step (σ brtD e₂ m₂) (σ drainC e₃ m₂)
                      (trans (brt-step frm bl st n₃ endZL (f₃ ∷ p₃ ∷ []) drainL (n₃ ∷ f₃ ∷ []) e₂ m₂ (Walk.n-e R) refl hm₂)
                             (jump-eq (σ brtD e₂ m₂) drainL (n₃ ∷ f₃ ∷ []) bd (gets2 e₂ {n₃} {f₃} (Walk.n-e R) ef₂)))
                      (λ _ → tt) (DOut.run Q))
               ; f-e = DOut.f-e Q ; l-e = DOut.l-e Q
               ; kpt = kept-trans (Walk.kpt loud R) (DOut.kpt Q) }
        where
          WR = walk p₃ n₃ cl₃ n₃ endZL (f₃ ∷ p₃ ∷ []) drainL (n₃ ∷ f₃ ∷ []) e m {i} {cellPtr i′} (ne (λ ())) (ne (λ ())) ecl hn hm
          R  = proj₁ WR
          e₂ = Walk.e₂ R
          m₂ = Walk.m₂ R
          hm₂ = Kept.k-hlt (Walk.kpt loud R)
          ef₂ : e₂ f₃ ≡ just f
          ef₂ = trans (Walk.old loud R f₃ (ne (λ ())) (ne (λ ()))) ef
          e₃ = sets e₂ (cl₃ ∷ f₃ ∷ []) (cellPtr i′ ∷ f ∷ [])
          Q : DOut e₃ m₂ hs′ is′ i′ f
          Q = drain hs′ is′ {i′} {h′} {f} e₃ m₂
                (trans (set-miss (set e₂ cl₃ (cellPtr i′)) f₃ f cl₃ (ne (λ ()))) (set-hit e₂ cl₃ (cellPtr i′)))
                (set-hit (set e₂ cl₃ (cellPtr i′)) f₃ f)
                (lseg-stable (Kept.k-heap (Walk.kpt loud R)) (h′ ∷ hs′) (i′ ∷ is′) (refl , rest′)) hm₂

      ------------------------------------------------------------------
      -- ★ THE CONS LOOP: from a cell, over the units, to an end (at the first zero, or at the nil)
      ------------------------------------------------------------------

      -- the end reached: at a zero (`true`), or without one
      endOf : Bool → VCode ℕ
      endOf true  = endZC
      endOf false = endUC

      fOf lOf : Bool → ℕ
      fOf true  = f₅
      fOf false = f₄
      lOf true  = l₅
      lOf false = l₄

      record COut (e : Env) (m : Mem) (bs : List Bool) (is : List Id) (i : Id) (f : W) : Set where
        field
          N    : ℕ
          zhit : Bool
          e′   : Env
          m′   : Mem
          run  : Go N (σ consC e m) (σ (endOf zhit) e′ m′)
          f-e  : e′ (fOf zhit) ≡ just f
          l-e  : e′ (lOf zhit) ≡ just (cellPtr (lastI i is))
          kpt  : Kept m m′
          val  : foldr (caseOp z) c bs ≡ (if zhit then z else c)

      brtC : VCode ℕ
      brtC = brt h₁ (l₀Of z) (cl₁ ∷ f₁ ∷ []) (l₁Of z) (cl₁ ∷ f₁ ∷ [])

      brtU : VCode ℕ
      brtU = brt n₂ endUL (f₂ ∷ p₂ ∷ []) consL (n₂ ∷ f₂ ∷ [])

      -- the cell's tag loaded, the branch to its side's block (its cell and the first bound there)
      record Side (e : Env) (m : Mem) (i : Id) (b : Bool) (f : W) : Set where
        field
          e₁  : Env
          m₁  : Mem
          kpt : Kept m m₁
          ld  : Go 1 (σ consC e m) (σ brtC e₁ m₁)
          br  : stepS P (σ brtC e₁ m₁) ≡ jumpS (σ brtC e₁ m₁) (if isZ z b then drainL else contL) (cl₁ ∷ f₁ ∷ [])
          gs  : gets e₁ (cl₁ ∷ f₁ ∷ []) ≡ just (cellPtr i ∷ f ∷ [])

      side : ∀ (e : Env) m {i b f} → e cl₁ ≡ just (cellPtr i) → e f₁ ≡ just f
           → LocState.heapMem (Mem.loc m) (cellLoc i consHead) ≡ just (tagW b) → LocState.halted (Mem.loc m) ≡ false
           → Side e m i b f
      side e m {i} {b} {f} ecl ef hh hm = record
        { e₁ = e₁ ; m₁ = m₁ ; kpt = kept-ld m (cellPtr i) (tagW b) hm
        ; ld = go-step (σ consC e m) (σ brtC e₁ m₁) (ld-step frm bl brtC st h₁ cl₁ consHead i e m ecl hh hm) (λ _ → tt) (go-0 (σ brtC e₁ m₁))
        ; br = side-step frm bl st z b h₁ drainL contL (cl₁ ∷ f₁ ∷ []) e₁ m₁ (set-hit e h₁ (tagW b)) hm
        ; gs = gets2 e₁ {cl₁} {f₁} (trans (set-miss e h₁ (tagW b) cl₁ (ne (λ ()))) ecl) (trans (set-miss e h₁ (tagW b) f₁ (ne (λ ()))) ef) }
        where
          e₁ = set e h₁ (tagW b)
          m₁ = ldM m (cellPtr i) (tagW b)

      mutual
        cons : ∀ bs is {i b f} (e : Env) m → e cl₁ ≡ just (cellPtr i) → e f₁ ≡ just f
             → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (tagW b ∷ map tagW bs) (i ∷ is) → LocState.halted (Mem.loc m) ≡ false
             → COut e m (b ∷ bs) is i f
        cons bs is {i} {b} {f} e m ecl ef sg@(_ , hh , _) hm = sideK bs is (side e m ecl ef hh hm) sg hm (isZ z b) refl

        -- by the side the tag is on
        sideK : ∀ bs is {i b f} {e : Env} {m} → Side e m i b f
              → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (tagW b ∷ map tagW bs) (i ∷ is) → LocState.halted (Mem.loc m) ≡ false
              → ∀ x → isZ z b ≡ x → COut e m (b ∷ bs) is i f
        -- the zero: the drain, from this cell
        sideK bs is {i} {b} {f} {e} {m} S sg hm true q = record
          { N = 1 + suc (drainN (map tagW bs)) ; zhit = true ; e′ = DOut.e′ Q ; m′ = DOut.m′ Q
          ; run = go-+ 1 (σ consC e m) (σ brtC e₁ m₁) (Side.ld S)
                    (go-step (σ brtC e₁ m₁) (σ drainC e₂ m₁)
                       (trans (Side.br S) (trans (cong (λ l → jumpS (σ brtC e₁ m₁) l (cl₁ ∷ f₁ ∷ [])) (cong (λ t → if t then drainL else contL) q))
                                                 (jump-eq (σ brtC e₁ m₁) drainL (cl₁ ∷ f₁ ∷ []) bd (Side.gs S))))
                       (λ _ → tt) (DOut.run Q))
          ; f-e = DOut.f-e Q ; l-e = DOut.l-e Q
          ; kpt = kept-trans (Side.kpt S) (DOut.kpt Q)
          ; val = zero-at z b (foldr (caseOp z) c bs) q }
          where
            e₁ = Side.e₁ S
            m₁ = Side.m₁ S
            e₂ = sets e₁ (cl₃ ∷ f₃ ∷ []) (cellPtr i ∷ f ∷ [])
            Q : DOut e₂ m₁ (map tagW bs) is i f
            Q = drain (map tagW bs) is {i} {tagW b} {f} e₂ m₁
                  (trans (set-miss (set e₁ cl₃ (cellPtr i)) f₃ f cl₃ (ne (λ ()))) (set-hit e₁ cl₃ (cellPtr i)))
                  (set-hit (set e₁ cl₃ (cellPtr i)) f₃ f)
                  (lseg-stable (Kept.k-heap (Side.kpt S)) (tagW b ∷ map tagW bs) (i ∷ is) sg) (Kept.k-hlt (Side.kpt S))
        -- the unit: the link, then the end without a zero or the next cell
        sideK bs is {i} {b} {f} {e} {m} S sg hm false q =
          unitK bs is S sg hm q (proj₁ WR) (proj₂ WR)
          where
            e₁ = Side.e₁ S
            m₁ = Side.m₁ S
            e₂ = sets e₁ (cl₂ ∷ f₂ ∷ []) (cellPtr i ∷ f ∷ [])
            hn : LocState.heapMem (Mem.loc m₁) (cellLoc i cellLink) ≡ just (proj₁ (proj₂ (proj₂ sg)))
            hn = trans (Kept.k-heap (Side.kpt S) _) (proj₁ (proj₂ (proj₂ (proj₂ sg))))
            WR = walk p₂ n₂ cl₂ n₂ endUL (f₂ ∷ p₂ ∷ []) consL (n₂ ∷ f₂ ∷ []) e₂ m₁ {i}
                   (ne (λ ())) (ne (λ ())) (trans (set-miss (set e₁ cl₂ (cellPtr i)) f₂ f cl₂ (ne (λ ()))) (set-hit e₁ cl₂ (cellPtr i)))
                   hn (Kept.k-hlt (Side.kpt S))

        unitK : ∀ bs is {i b f} {e : Env} {m} (S : Side e m i b f)
              → (sg : LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (tagW b ∷ map tagW bs) (i ∷ is)) → LocState.halted (Mem.loc m) ≡ false
              → isZ z b ≡ false
              → (R : Walk p₂ n₂ cl₂ brtU (sets (Side.e₁ S) (cl₂ ∷ f₂ ∷ []) (cellPtr i ∷ f ∷ [])) (Side.m₁ S) i (proj₁ (proj₂ (proj₂ sg))))
              → Go 2 (σ contC (sets (Side.e₁ S) (cl₂ ∷ f₂ ∷ []) (cellPtr i ∷ f ∷ [])) (Side.m₁ S)) (σ brtU (Walk.e₂ R) (Walk.m₂ R))
              → COut e m (b ∷ bs) is i f
        -- the link nil: the end without a zero
        unitK [] [] {i} {b} {f} {e} {m} S (_ , hh , n , hn , refl) hm q R GW = record
          { N = 1 + suc (2 + 1) ; zhit = false ; e′ = e₃ ; m′ = Walk.m₂ R
          ; run = go-+ 1 (σ consC e m) (σ brtC e₁ m₁) (Side.ld S)
                    (go-step (σ brtC e₁ m₁) (σ contC e₂ m₁) (toCont S q) (λ _ → tt)
                       (go-+ 2 (σ contC e₂ m₁) (σ brtU (Walk.e₂ R) (Walk.m₂ R)) GW
                          (go-step (σ brtU (Walk.e₂ R) (Walk.m₂ R)) (σ endUC e₃ (Walk.m₂ R))
                             (trans (brt-step frm bl st n₂ endUL (f₂ ∷ p₂ ∷ []) consL (n₂ ∷ f₂ ∷ []) (Walk.e₂ R) (Walk.m₂ R) (Walk.n-e R) refl hmR)
                                    (jump-eq (σ brtU (Walk.e₂ R) (Walk.m₂ R)) endUL (f₂ ∷ p₂ ∷ []) beU (gets2 (Walk.e₂ R) {f₂} {p₂} (efR S R) (Walk.p-e R))))
                             (λ _ → tt) (go-0 (σ endUC e₃ (Walk.m₂ R))))))
          ; f-e = trans (set-miss (set (Walk.e₂ R) f₄ f) l₄ (cellPtr i) f₄ (ne (λ ()))) (set-hit (Walk.e₂ R) f₄ f)
          ; l-e = set-hit (set (Walk.e₂ R) f₄ f) l₄ (cellPtr i)
          ; kpt = kept-trans (Side.kpt S) (Walk.kpt loud R)
          ; val = unit-at z b c q }
          where
            e₁ = Side.e₁ S
            m₁ = Side.m₁ S
            e₂ = sets e₁ (cl₂ ∷ f₂ ∷ []) (cellPtr i ∷ f ∷ [])
            hmR = Kept.k-hlt (Walk.kpt loud R)
            e₃ = sets (Walk.e₂ R) (f₄ ∷ l₄ ∷ []) (f ∷ cellPtr i ∷ [])
        -- the next cell: the cons block again, from it
        unitK (b′ ∷ bs′) (i′ ∷ is′) {i} {b} {f} {e} {m} S (_ , hh , n , hn , (refl , rest′)) hm q R GW = record
          { N = 1 + suc (2 + suc (COut.N Q)) ; zhit = COut.zhit Q ; e′ = COut.e′ Q ; m′ = COut.m′ Q
          ; run = go-+ 1 (σ consC e m) (σ brtC e₁ m₁) (Side.ld S)
                    (go-step (σ brtC e₁ m₁) (σ contC e₂ m₁) (toCont S q) (λ _ → tt)
                       (go-+ 2 (σ contC e₂ m₁) (σ brtU (Walk.e₂ R) (Walk.m₂ R)) GW
                          (go-step (σ brtU (Walk.e₂ R) (Walk.m₂ R)) (σ consC e₃ (Walk.m₂ R))
                             (trans (brt-step frm bl st n₂ endUL (f₂ ∷ p₂ ∷ []) consL (n₂ ∷ f₂ ∷ []) (Walk.e₂ R) (Walk.m₂ R) (Walk.n-e R) refl hmR)
                                    (jump-eq (σ brtU (Walk.e₂ R) (Walk.m₂ R)) consL (n₂ ∷ f₂ ∷ []) bc (gets2 (Walk.e₂ R) {n₂} {f₂} (Walk.n-e R) (efR S R))))
                             (λ _ → tt) (COut.run Q))))
          ; f-e = COut.f-e Q ; l-e = COut.l-e Q
          ; kpt = kept-trans (kept-trans (Side.kpt S) (Walk.kpt loud R)) (COut.kpt Q)
          ; val = trans (unit-at z b (foldr (caseOp z) c bs′′) q) (COut.val Q) }
          where
            bs′′ = b′ ∷ bs′
            e₁ = Side.e₁ S
            m₁ = Side.m₁ S
            e₂ = sets e₁ (cl₂ ∷ f₂ ∷ []) (cellPtr i ∷ f ∷ [])
            hmR = Kept.k-hlt (Walk.kpt loud R)
            e₃ = sets (Walk.e₂ R) (cl₁ ∷ f₁ ∷ []) (cellPtr i′ ∷ f ∷ [])
            Q : COut e₃ (Walk.m₂ R) (b′ ∷ bs′) is′ i′ f
            Q = cons bs′ is′ {i′} {b′} {f} e₃ (Walk.m₂ R)
                  (trans (set-miss (set (Walk.e₂ R) cl₁ (cellPtr i′)) f₁ f cl₁ (ne (λ ()))) (set-hit (Walk.e₂ R) cl₁ (cellPtr i′)))
                  (set-hit (set (Walk.e₂ R) cl₁ (cellPtr i′)) f₁ f)
                  (lseg-stable (λ l → trans (Kept.k-heap (Walk.kpt loud R) l) (Kept.k-heap (Side.kpt S) l)) (tagW b′ ∷ map tagW bs′) (i′ ∷ is′) (refl , rest′))
                  hmR

        -- the unit's side's jump
        toCont : ∀ {e : Env} {m} {i b f} (S : Side e m i b f) → isZ z b ≡ false
               → stepS P (σ brtC (Side.e₁ S) (Side.m₁ S)) ≡ σ contC (sets (Side.e₁ S) (cl₂ ∷ f₂ ∷ []) (cellPtr i ∷ f ∷ [])) (Side.m₁ S)
        toCont S q =
          trans (Side.br S) (trans (cong (λ l → jumpS (σ brtC (Side.e₁ S) (Side.m₁ S)) l (cl₁ ∷ f₁ ∷ [])) (cong (λ t → if t then drainL else contL) q))
                                   (jump-eq (σ brtC (Side.e₁ S) (Side.m₁ S)) contL (cl₁ ∷ f₁ ∷ []) bu (Side.gs S)))

        -- the first cell, at the walk's end
        efR : ∀ {e : Env} {m} {i b f w} (S : Side e m i b f) (R : Walk p₂ n₂ cl₂ brtU (sets (Side.e₁ S) (cl₂ ∷ f₂ ∷ []) (cellPtr i ∷ f ∷ [])) (Side.m₁ S) i w)
            → Walk.e₂ R f₂ ≡ just f
        efR {i = i} {f = f} S R = trans (Walk.old loud R f₂ (ne (λ ())) (ne (λ ()))) (set-hit (set (Side.e₁ S) cl₂ (cellPtr i)) f₂ f)

      ------------------------------------------------------------------
      -- ★ THE ENDS: the segment freed, the tag returned
      ------------------------------------------------------------------

      record Fin (σ₀ : VState) (m₀ : Mem) (is : List Id) (t : Bool) : Set where
        field
          N   : ℕ
          res : ℕ
          e′  : Env
          m′  : Mem
          run : Go N σ₀ (σ (ret (res ∷ [])) e′ m′)
          out : e′ res ≡ just (tagW t)
          fd  : Freed m₀ m′ is

      -- the nil: the nil's tag
      nilFin : ∀ (e : Env) m → LocState.halted (Mem.loc m) ≡ false → Fin (σ nilC e m) m [] c
      nilFin e m hm = record
        { N = 1 ; res = r₆ ; e′ = set e r₆ (tagW c) ; m′ = tagM m (tagN c)
        ; run = go-step (σ nilC e m) (σ (ret (r₆ ∷ [])) (set e r₆ (tagW c)) (tagM m (tagN c))) (tag-step frm bl (ret (r₆ ∷ [])) st r₆ (tagN c) e m hm) (λ _ → tt)
                  (go-0 (σ (ret (r₆ ∷ [])) (set e r₆ (tagW c)) (tagM m (tagN c))))
        ; out = set-hit e r₆ (tagW c)
        ; fd = freed-nil (kept-tag m (tagN c) hm) }

      -- the end without a zero: the segment freed, to the nil
      endUFin : ∀ (e : Env) m i hs is h → e f₄ ≡ just (cellPtr i) → e l₄ ≡ just (cellPtr (lastI i is))
              → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is) → Cells wC (Mem.alloc m) (i ∷ is)
              → LocState.halted (Mem.loc m) ≡ false → Fin (σ endUC e m) m (i ∷ is) c
      endUFin e m i hs is h ef el sg C hm = record
        { N = 3 ; res = r₆ ; e′ = set e r₆ (tagW c) ; m′ = tagM m₁ (tagN c)
        ; run = go-step (σ endUC e m) (σ (jmp nilL []) e m₁) (proj₁ (proj₂ FR)) (λ _ → tt)
                  (go-step (σ (jmp nilL []) e m₁) (σ nilC e m₁) (jmp-step frm bl st nilL [] e m₁ bn refl hf) (λ _ → tt)
                     (Fin.run NF))
        ; out = set-hit e r₆ (tagW c)
        ; fd = freed-kept (proj₂ (proj₂ FR)) (kept-tag m₁ (tagN c) hf) }
        where
          FR = freeRun g-head frm bl st wC f₄ l₄ (jmp nilL []) e m i hs is h ef el (lseg-g g-head (h ∷ hs) (i ∷ is) sg) C hm
          m₁ = proj₁ FR
          hf = Freed.f-hlt (proj₂ (proj₂ FR))
          NF = nilFin e m₁ hf

      -- the end at a zero: the segment freed, the zero's tag
      endZFin : ∀ (e : Env) m i hs is h → e f₅ ≡ just (cellPtr i) → e l₅ ≡ just (cellPtr (lastI i is))
              → LSeg (LocState.heapMem (Mem.loc m)) (cellPtr i) (h ∷ hs) (i ∷ is) → Cells wC (Mem.alloc m) (i ∷ is)
              → LocState.halted (Mem.loc m) ≡ false → Fin (σ endZC e m) m (i ∷ is) z
      endZFin e m i hs is h ef el sg C hm = record
        { N = 2 ; res = r₅ ; e′ = set e r₅ (tagW z) ; m′ = tagM m₁ (tagN z)
        ; run = go-step (σ endZC e m) (σ (vtag r₅ (tagN z) ⨾ ret (r₅ ∷ [])) e m₁) (proj₁ (proj₂ FR)) (λ _ → tt)
                  (go-step (σ (vtag r₅ (tagN z) ⨾ ret (r₅ ∷ [])) e m₁) (σ (ret (r₅ ∷ [])) (set e r₅ (tagW z)) (tagM m₁ (tagN z)))
                     (tag-step frm bl (ret (r₅ ∷ [])) st r₅ (tagN z) e m₁ hf) (λ _ → tt)
                     (go-0 (σ (ret (r₅ ∷ [])) (set e r₅ (tagW z)) (tagM m₁ (tagN z)))))
        ; out = set-hit e r₅ (tagW z)
        ; fd = freed-kept (proj₂ (proj₂ FR)) (kept-tag m₁ (tagN z) hf) }
        where
          FR = freeRun g-head frm bl st wC f₅ l₅ (vtag r₅ (tagN z) ⨾ ret (r₅ ∷ [])) e m i hs is h ef el (lseg-g g-head (h ∷ hs) (i ∷ is) sg) C hm
          m₁ = proj₁ FR
          hf = Freed.f-hlt (proj₂ (proj₂ FR))
