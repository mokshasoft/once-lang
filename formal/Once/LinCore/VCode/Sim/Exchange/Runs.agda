-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Exchange.Runs (was `VXchgRun`, T4b) — plan 0.159 R2b (D505, D621, D726): the machine
-- runs of `VCode.Sim.Exchange.NullNil`'s exchange OF A NULL-NIL NODE (`StepI.i-xchg`, `muLay F ≡ lay-null`). The lowering
-- (`VCode.Compile.Lower.xchgL lay-null`, D803) is one join over the old node: a null node's
-- layer is the tag 0 and the new node is built as `muIn` builds it; a cons node's layer is
-- loaded, then the new tag decides: 0 frees the cell (the null node), a cons stores the new
-- payload over the old one and keeps the cell (the exchange in place). The image keeps
-- the node's id `i` (`Xchg`: no event); its place moves to the new node's
-- (`ext θ i 0`: no cell, `ext θ i nx`: the counter's block, `θ i`: the cell kept). Every other
-- value of the configuration and of the frames is held off `i` (the image
-- counts `i` once, at the top: `Oth i ≡ 0`), so off the old cell, at its
-- old place, and below the counter.
--
-- 1. the machine runs (a null node's read, a null-nil node's construction),
--    over any continuation: the join reached, the names below untouched;
-- 2. the values carried across a heap freed, grown, written;
-- 3. the four cases (old nil/cons × new nil/cons); step₀'s case.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; length; _++_)
import Data.List
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁)
open import Data.Bool.Base using (true; false)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.SavedFrames using (savedOf)
open import Once.CCC.Codegen.AllocExpandRen using (ref-of)

module Once.LinCore.VCode.Sim.Exchange.Runs
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; Xchg; xg)
open import Once.LinCore.Image.Simulation fmt ans bw using (done)
open import Once.LinCore.Image.Configurations fmt bw using (Slots; []ᵉ; vw; ln; Stk; []ˢ; _∷ˢ_)
open import Once.LinCore.Image.Universe fmt bw
open import Once.LinCore.Core.Values fmt bw using (MV)
open import Once.LinCore.Events.Semantics fmt ans bw using (cnt; δ; δ-same; δ-≢)
open import Once.LinCore.Image.Holds fmt ans bw using (own; held; Within)
open import Once.LinCore.Image.HoldsImage fmt ans bw using (InvH; module InvH; InvI; module InvI; OwnR; envR≤; inv-stepH)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW; lastW; initW)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; VIns; jmp; vtag; vfree; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; Grows; module G; bAt; grows-same; grows-refl; freshN-≤)
open import Once.LinCore.VCode.Lowering.PointLowering fmt bw
open import Once.LinCore.VCode.Sim.TopOperandOwned fmt ans bw using (Inj)
open import Once.LinCore.VCode.Sim.Base.Relation fmt ans bw using (inj-less; inj-keep)
open import Once.LinCore.VCode.Sim.Step.NodeIn fmt ans bw using (ext; ext-yes; ext-no; ext-inj; size-self; size-miss)
open import Once.LinCore.VCode.Sim.Step.NodeInNullNil fmt ans bw using (module SIN)
import Once.LinCore.VCode.Sim.Relation
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.FreeKeepsWords
import Once.LinCore.VCode.Sim.FreeKeepsReturnStack
import Once.LinCore.VCode.Sim.TopOperandOwned
import Once.LinCore.VCode.Sim.AllocKeepsWords
import Once.LinCore.VCode.Sim.FreshBlock
import Once.LinCore.VCode.Sim.Base.Relation
import Once.LinCore.VCode.Sim.Step.Case
import Once.LinCore.VCode.Sim.Step.LoopEntry
import Once.CCC.Codegen.ChainFreeOk
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Trace.Exchange

module XR {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (P : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open In U using (CIn)
  open Once.LinCore.VCode.Sim.Relation.R fmt ans bw {FS} ds f ldConst fr wordOf
  open At U ncty using (JoinAt; module JoinAt; joinAt; bjJ; ArmsAt; module ArmsAt; armsAt; pre-fst; fin-pre; fin-from)
  open Lowering U ncty using (seqI; muIn; lowC; xchgL; xnNil; xnCons; xnFree; xnKeep; arms)
  open G U ncty using (KG; KGN; xnNil-g; xnCons-g)
  open Rel {FS} U wordOf using (W; At; cellPtr)
  open VRelW {FS} U wordOf using (VV; vone; vinl; vinr; vv-len; place; vmuC; vnil; vcons; LiveB)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; gets; set; sets; Mem; mem; module Mem; withI)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; stepsS; blockAt)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst
    using (Below; freshV-ge; freshV-end; freshV-below; freshV-len; gets-sets-fresh; below-up; set-miss; set-hit; sets-miss;
           gets-∷; gets-∷⁺; gets-len; gets-take; gets-drop; gets-cong; gets-sets-below; gets-sets-ord; cellOrd-ord; len-init)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; EnvN; StkN; CfgN; BelowA; envN-sets; stkN-sets; belowA-up)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (tagsN-run; steps-+; tag-step; tagM; ldN-run; free-step; free-run; stN-run; alloc-step; allocM)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.F fmt ans bw {FS} U wordOf using (Frm; Off; vv-frame)
  open Once.LinCore.VCode.Sim.FreeKeepsWords.N fmt ans bw {FS} U wordOf ldConst using (envN-frame; stkN-frame; AllE; AllS; allE-map; allS-map)
  open Once.LinCore.VCode.Sim.FreeKeepsReturnStack.K fmt ans bw {FS} ds f ldConst fr wordOf using (kr-frame; AllR; allR-map; off[])
  open Once.LinCore.VCode.Sim.TopOperandOwned.O fmt ans bw {FS} ds f ldConst fr wordOf using (top-le; module Wi)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.F fmt ans bw {FS} U wordOf using (Grow; Agree; vv-grow)
  open Once.LinCore.VCode.Sim.AllocKeepsWords.K fmt ans bw {FS} ds f ldConst fr wordOf using (envN-grow; stkN-grow; kr-grow)
  open Once.LinCore.VCode.Sim.FreshBlock.R fmt ans bw {FS} ds f ldConst fr wordOf using (Fresh; fresh-held)
  open Once.LinCore.VCode.Sim.Step.Case.SC fmt ans bw {FS} ds f ldConst fr wordOf P using (bAt-blockAt; brt-at)
  open Once.LinCore.VCode.Sim.Step.LoopEntry.SL fmt ans bw {FS} ds f ldConst fr wordOf P using (jmp-at; jump-at)
  open Once.LinCore.VCode.Sim.Base.Relation.BR fmt ans bw {FS} ds f ldConst fr wordOf using (BaseR; base; module L)
  open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll; freeAll-miss; freeAll-mark-miss)
  open L P using (Land; land)
  open SIN {FS} ds f ldConst fr wordOf P using (inZ; inNZ)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; res-code; tr-1)
  open Once.LinCore.VCode.Trace.Exchange.XT fmt bw {FS} ldConst fr P U ncty using (tr-tags; tr-ldN; tr-stN; tr-then; tr-plus)

  logOf : VState → _
  logOf σ = LocState.ev-log (Mem.loc (VState.vmem σ))

  -- (helpers, `VCode.Sim.Exchange.NullNil`'s too)
  module H where
    up-fresh : ∀ w c → c ≤ proj₂ (freshV w c)
    up-fresh w c = subst (c ≤_) (sym (freshV-end w c)) (Data.Nat.Properties.m≤n+m c w)

    blk-at : ∀ bl {F} → bl ≡ St.blks F → ∀ l {b} → bAt (St.blks F) l ≡ just b → blockAt bl l ≡ just b
    blk-at bl {F} hb l eb = trans (cong (λ bs → blockAt bs l) hb) (trans (sym (bAt-blockAt (St.blks F) l)) eb)

    -- three steps, by their equations (no run of the program behind them)
    steps3 : ∀ (a : VState) {b c d : VState} → stepS P a ≡ b → stepS P b ≡ c → stepS P c ≡ d → stepsS P 3 a ≡ d
    steps3 a refl refl refl = refl

    seqI-++ : ∀ xs ys c → seqI (xs ++ ys) c ≡ seqI xs (seqI ys c)
    seqI-++ []       ys c = refl
    seqI-++ (x ∷ xs) ys c = cong (seqI (x ∷ [])) (seqI-++ xs ys c)

    last-all : ∀ {X : Set} {Q : X → Set} x xs → All Q (x ∷ xs) → Q (lastW x xs)
    last-all x []       (q ∷ _)  = q
    last-all x (y ∷ ys) (_ ∷ qs) = last-all y ys qs

    init-all : ∀ {X : Set} {Q : X → Set} x xs → All Q (x ∷ xs) → All Q (initW x xs)
    init-all x []       _        = []
    init-all x (y ∷ ys) (q ∷ qs) = q ∷ init-all y ys qs

    all-ord : ∀ {X : Set} {Q : X → Set} xs → All Q xs → All Q (ordW xs)
    all-ord []       []  = []
    all-ord (x ∷ xs) qs  = last-all x xs qs ∷ init-all x xs qs

    len-ord : ∀ {X : Set} (xs : List X) → length (ordW xs) ≡ length xs
    len-ord []       = refl
    len-ord (x ∷ xs) = cong suc (len-init x xs)

    ne-ge : ∀ {q c} ds → q < c → All (c ≤_) ds → All (λ d → ¬ q ≡ d) ds
    ne-ge ds lt ge = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans lt g)) ge

    hd-word : ∀ {e x xs} ns → gets e ns ≡ just (x ∷ xs) → e (hd ns) ≡ just x × gets e (Data.List.drop 1 ns) ≡ just xs
    hd-word {e} []       ()
    hd-word {e} (p ∷ ns) g =
      let (w , ws′ , eq , ep , gr) = gets-∷ e p ns g
      in trans ep (cong just (sym (Data.List.Properties.∷-injectiveˡ eq)))
       , trans gr (cong just (sym (Data.List.Properties.∷-injectiveʳ eq)))

    one-name : ∀ {e c x} ns → gets e ns ≡ just (x ∷ []) → Below c ns → e (hd ns) ≡ just x × hd ns < c
    one-name {e} []       () _
    one-name {e} (p ∷ ns) g (b ∷ _) = proj₁ (hd-word {e} (p ∷ ns) g) , b

    mutual
      lastinit : ∀ e n ns w {ws} → e n ≡ just w → gets e ns ≡ just ws
               → (e (lastW n ns) ≡ just (lastW w ws)) × (gets e (initW n ns) ≡ just (initW w ws))
      lastinit e n []       w en refl = en , refl
      lastinit e n (m ∷ ms) w en g    = li-step e n m ms w (gets-∷ e m ms g) en

      li-step : ∀ e n m ms w {ws} → (Σ W λ v → Σ (List W) λ vs → ws ≡ v ∷ vs × e m ≡ just v × gets e ms ≡ just vs) → e n ≡ just w
              → (e (lastW m ms) ≡ just (lastW w ws)) × (gets e (n ∷ initW m ms) ≡ just (initW w ws))
      li-step e n m ms w (v , vs , refl , em , gr) en =
        proj₁ (lastinit e m ms v em gr) , gets-∷⁺ e n (initW m ms) en (proj₂ (lastinit e m ms v em gr))

    gets-ordS : ∀ e n ns {ws} → (Σ W λ w → Σ (List W) λ ws′ → ws ≡ w ∷ ws′ × e n ≡ just w × gets e ns ≡ just ws′)
              → gets e (ordW (n ∷ ns)) ≡ just (ordW ws)
    gets-ordS e n ns (w , ws′ , refl , en , g) =
      gets-∷⁺ e (lastW n ns) (initW n ns) (proj₁ (lastinit e n ns w en g)) (proj₂ (lastinit e n ns w en g))

    gets-ord : ∀ e ns {ws} → gets e ns ≡ just ws → gets e (cellOrd ns) ≡ just (ordW ws)
    gets-ord e []       refl = refl
    gets-ord e (n ∷ ns) g    = trans (cong (gets e) (cellOrd-ord (n ∷ ns))) (gets-ordS e n ns (gets-∷ e n ns g))

    take-app : ∀ {X : Set} (xs ys : List X) n → length xs ≡ n → Data.List.take n (xs ++ ys) ≡ xs
    take-app []       ys zero    _ = refl
    take-app (x ∷ xs) ys (suc n) e = cong (x ∷_) (take-app xs ys n (Data.Nat.Properties.suc-injective e))

  open H

  ----------------------------------------------------------------------
  -- 0. an environment agreeing below a counter keeps the names below it
  ----------------------------------------------------------------------

  Agr : Env → Env → ℕ → Set
  Agr e′ e c = ∀ q → q < c → e′ q ≡ e q

  agr-sets : ∀ e c ds ws → All (c ≤_) ds → Agr (sets e ds ws) e c
  agr-sets e c ds ws ge q lt = sets-miss e ds ws q (ne-ge ds lt ge)

  agr-trans : ∀ {e₂ e₁ e c} → Agr e₂ e₁ c → Agr e₁ e c → Agr e₂ e c
  agr-trans a b q lt = trans (a q lt) (b q lt)

  agr-down : ∀ {e′ e c c′} → Agr e′ e c′ → c ≤ c′ → Agr e′ e c
  agr-down a le q lt = a q (Data.Nat.Properties.<-≤-trans lt le)

  gets-agr : ∀ {e′ e c} ns → Agr e′ e c → Below c ns → gets e′ ns ≡ gets e ns
  gets-agr {e′} {e} ns a bl = gets-cong e e′ ns (Data.List.Relation.Unary.All.map (λ {q} lt → a q lt) bl)

  valN-agr : ∀ {rd e′ e c A} {v : MV A} ns → Agr e′ e c → Below c ns → ValN rd e ns v → ValN rd e′ ns v
  valN-agr ns a bl (ws , g , vv) = ws , trans (gets-agr ns a bl) g , vv

  envN-agr : ∀ {rd e′ e c Es} (ns : All (λ _ → Nm) Es) (es : Slots Es) → Agr e′ e c → BelowA c ns → EnvN rd e ns es → EnvN rd e′ ns es
  envN-agr []       []ᵉ         a _        _       = tt
  envN-agr (n ∷ ns) (vw v es)   a (b , bs) (p , q) = valN-agr n a b p , envN-agr ns es a bs q
  envN-agr (n ∷ ns) (ln v x es) a (b , bs) (p , q) = valN-agr n a b p , envN-agr ns es a bs q

  stkN-agr : ∀ {rd e′ e c S} (ns : All (λ _ → Nm) S) (os : Stk S) → Agr e′ e c → BelowA c ns → StkN rd e ns os → StkN rd e′ ns os
  stkN-agr []       []ˢ       a _        _       = tt
  stkN-agr (n ∷ ns) (v ∷ˢ os) a (b , bs) (p , q) = valN-agr n a b p , stkN-agr ns os a bs q

  ----------------------------------------------------------------------
  -- 1. ★ THE MACHINE RUNS (D803), over any continuation: from the exchange's code (a join, `branchJ`,
  -- on the old node) to the join (over the new node's word, then the old layer's), the names below
  -- the exchange's counter untouched
  ----------------------------------------------------------------------

  module XS {F : St} (w′ : ℕ) (np nl : Nm) (k : Nm → Nm → St → VCode ℕ × St) (kg : ∀ a b σ → Grows σ (proj₂ (k a b σ)))
            (σL : St) (fi : Fin σL (proj₂ (xchgL lay-null (suc w′) np nl k σL)) F) where
    w : ℕ
    w = suc w′

    K : ℕ
    K = cellW lay-null w

    cL : ℕ
    cL = St.fresh σL

    zX : ℕ → St → VCode ℕ × St
    zX J σ₁ = xnNil w nl J (freshN w σ₁)

    nzX : ℕ → St → VCode ℕ × St
    nzX J σ₁ = xnCons w (hd np) nl J (freshN w σ₁)

    kX : Nm → St → VCode ℕ × St
    kX ns σ′ = k (Data.List.take 1 ns) (Data.List.drop 1 ns) σ′

    JA : JoinAt F (hd np) (suc w) zX nzX kX σL
    JA = joinAt F (hd np) (suc w) zX nzX kX σL (λ J σ₁ → xnNil-g w nl J σ₁) (λ J σ₁ → xnCons-g w (hd np) nl J σ₁)
                (λ ns σ′ → kg (Data.List.take 1 ns) (Data.List.drop 1 ns) σ′) fi

    J : ℕ
    J = bjJ F σL

    -- the join's names (the new node's word, then the old layer's) and its lowering's state
    js : Nm
    js = proj₁ (freshV (suc w) cL)

    σJ : St
    σJ = JoinAt.σJ JA

    -- the exchange's code, and what follows the join
    cX : VCode ℕ
    cX = proj₁ (xchgL lay-null w np nl k σL)

    cJ : VCode ℕ
    cJ = proj₁ (kX js σJ)

    -- the old node null: the old layer's names, then the new node's build (its continuation a jump to the join)
    σz : St
    σz = JoinAt.σz JA

    oz : Nm
    oz = proj₁ (freshN w σz)

    σ₂z : St
    σ₂z = proj₂ (freshN w σz)

    kJ : Nm → St → VCode ℕ × St
    kJ r σ₃ = jmp J (r ++ oz) , σ₃

    cB : VCode ℕ
    cB = proj₁ (muIn lay-null w nl kJ σ₂z)

    finB : Fin σ₂z (proj₂ (muIn lay-null w nl kJ σ₂z)) F
    finB = fin-from F {σ = σz} refl (fin-pre F (Data.List.map (λ n → vtag n nullTag) oz) (muIn lay-null w nl kJ σ₂z) (JoinAt.finZ JA))

    -- the old node a cell: the old layer's names, its loads, then the two arms on the new tag
    σn : St
    σn = JoinAt.σn JA

    oc : Nm
    oc = proj₁ (freshN w σn)

    σ₂n : St
    σ₂n = proj₂ (freshN w σn)

    fF : St → VCode ℕ × St
    fF σ₃ = xnFree w (hd np) J oc (freshN 1 σ₃)

    fK : St → VCode ℕ × St
    fK = xnKeep w (hd np) nl J oc

    ldC : List (VIns ℕ)
    ldC = vtag (hd oc) consTag ∷ ldN (hd np) 0 (cellOrd (Data.List.drop 1 oc))

    AA : ArmsAt F (hd nl) fF fK σ₂n
    AA = armsAt F (hd nl) fF fK σ₂n (λ σ₃ → grows-same refl (freshN-≤ 1 σ₃)) (λ σ₃ → grows-refl)
                (fin-from F {σ = σn} refl (fin-pre F ldC (arms (hd nl) fF fK σ₂n) (JoinAt.finN JA)))

    cA : VCode ℕ
    cA = proj₁ (arms (hd nl) fF fK σ₂n)

    -- the counters: the cell side's names past the exchange's
    cn≥ : cL ≤ St.fresh σn
    cn≥ = Data.Nat.Properties.≤-trans (up-fresh (suc w) cL) (JoinAt.frN JA)

    ------------------------------------------------------------------
    -- ★ the join reached from a state: the join's names holding `ws`, the names below the exchange's
    -- counter as they were, the memory `mX`
    ------------------------------------------------------------------

    record Lands (σ₀ : VState) (ws : List W) (mX : Mem) : Set where
      constructor lands
      field
        N  : ℕ
        e′ : Env
        eq : stepsS P N σ₀ ≡ vstate (VState.frame σ₀) (VState.blocks σ₀) cJ e′ mX (VState.stack σ₀)
        gj : gets e′ js ≡ just ws
        ag : Agr e′ (VState.env σ₀) cL
        tr : Tr N σ₀

    -- a run before a landing
    lands-pre : ∀ {frm bl sk c₀ e₀ m₀ c₁ e₁ m₁ ws mX} N₁ → stepsS P N₁ (vstate frm bl c₀ e₀ m₀ sk) ≡ vstate frm bl c₁ e₁ m₁ sk
              → Agr e₁ e₀ cL → Tr N₁ (vstate frm bl c₀ e₀ m₀ sk)
              → Lands (vstate frm bl c₁ e₁ m₁ sk) ws mX → Lands (vstate frm bl c₀ e₀ m₀ sk) ws mX
    lands-pre {frm} {bl} {sk} {c₀} {e₀} {m₀} N₁ E A T (lands N e′ eq gj ag tr) =
      lands (N₁ + N) e′ (trans (steps-+ N₁ N (vstate frm bl c₀ e₀ m₀ sk)) (trans (cong (stepsS P N) E) eq)) gj (agr-trans ag A)
            (tr-plus {N₁} {N} E T tr)

    -- the jump to the join
    lands-jmp : ∀ frm bl sk → bl ≡ St.blks F → ∀ (e : Env) m rs ws → gets e rs ≡ just ws → length ws ≡ suc w
              → LocState.halted (Mem.loc m) ≡ false → Lands (vstate frm bl (jmp J rs) e m sk) ws m
    lands-jmp frm bl sk hb e m rs ws g lw h =
      lands 1 (sets e js ws)
        (trans (jmp-at (vstate frm bl (jmp J rs) e m sk) refl h)
               (jump-at (vstate frm bl (jmp J rs) e m sk) J rs (blk-at bl {F} hb J (JoinAt.blkJ JA)) g))
        (gets-sets-fresh e (suc w) cL ws lw) (agr-sets e cL js ws (freshV-ge (suc w) cL)) (tr-1 {vstate frm bl (jmp J rs) e m sk} (λ _ → tt))

    ------------------------------------------------------------------
    -- ★ the old node null: the branch, its side's tags (the old layer the tag 0), to the build
    ------------------------------------------------------------------

    xNilHead : ∀ frm bl sk → bl ≡ St.blks F → ∀ (e : Env) m → e (hd np) ≡ just (SV-Tag 0) → LocState.halted (Mem.loc m) ≡ false
             → Σ Mem λ m₁ → (stepsS P (suc (length oz)) (vstate frm bl cX e m sk)
                              ≡ vstate frm bl cB (sets e oz (Data.List.map (λ _ → SV-Tag 0) oz)) m₁ sk)
                 × (LocState.heapMem (Mem.loc m₁) ≡ LocState.heapMem (Mem.loc m)) × (LocState.halted (Mem.loc m₁) ≡ false)
                 × (Mem.alloc m₁ ≡ Mem.alloc m) × (LocState.ev-log (Mem.loc m₁) ≡ LocState.ev-log (Mem.loc m))
                 × Tr (suc (length oz)) (vstate frm bl cX e m sk)
    xNilHead frm bl sk hb e m gn ru =
      let σ₀ = vstate frm bl cX e m sk
          tg = Data.List.map (λ n → vtag n nullTag) oz
          E₁ : stepS P σ₀ ≡ vstate frm bl (seqI tg cB) e m sk
          E₁ = trans (brt-at σ₀ (JoinAt.at JA) gn refl ru)
                 (trans (jump-at σ₀ (JoinAt.l₀ JA) [] (blk-at bl {F} hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)) refl)
                        (cong (λ cd → vstate frm bl cd e m sk) (pre-fst F tg (muIn lay-null w nl kJ σ₂z))))
          TR = tagsN-run frm bl cB sk oz 0 e m ru
          R = proj₂ (proj₂ TR)
      in proj₁ TR , trans (cong (stepsS P (length oz)) E₁) (proj₁ (proj₂ TR))
         , proj₁ R , proj₁ (proj₂ R) , proj₁ (proj₂ (proj₂ R)) , proj₂ (proj₂ (proj₂ R))
         , tr-then E₁ (λ _ → res-code σ₀ (JoinAt.at JA) tt) (tr-tags frm bl cB sk oz 0 e m)

    ------------------------------------------------------------------
    -- ★ the old node a cell: the branch, its side's loads (the cons tag, the cell's words in its order),
    -- to the arms
    ------------------------------------------------------------------

    xConsHead : ∀ frm bl sk → bl ≡ St.blks F → ∀ (e : Env) m (b : ℕ) {wp : List W}
              → e (hd np) ≡ just (cellPtr (0 , b)) → hd np < cL → At (LocState.heapMem (Mem.loc m)) (0 , b) 0 (ordW wp) → length wp ≡ w′
              → LocState.halted (Mem.loc m) ≡ false
              → Σ Env λ e₁ → Σ Mem λ m₁ → (stepsS P (suc (suc (length (cellOrd (Data.List.drop 1 oc))))) (vstate frm bl cX e m sk)
                                             ≡ vstate frm bl cA e₁ m₁ sk)
                  × (gets e₁ oc ≡ just (SV-Tag consTag ∷ wp)) × (e₁ (hd np) ≡ just (cellPtr (0 , b))) × Agr e₁ e (St.fresh σn)
                  × (LocState.heapMem (Mem.loc m₁) ≡ LocState.heapMem (Mem.loc m)) × (LocState.halted (Mem.loc m₁) ≡ false)
                  × (Mem.alloc m₁ ≡ Mem.alloc m) × (LocState.ev-log (Mem.loc m₁) ≡ LocState.ev-log (Mem.loc m))
                  × Tr (suc (suc (length (cellOrd (Data.List.drop 1 oc))))) (vstate frm bl cX e m sk)
    xConsHead frm bl sk hb e m b {wp} gn pb atc lwp ru =
      let σ₀ = vstate frm bl cX e m sk
          p = hd np
          cn = St.fresh σn
          rn′ = proj₁ (freshV w′ (suc cn))
          lds = ldN p 0 (cellOrd rn′)
          E₁ : stepS P σ₀ ≡ vstate frm bl (vtag cn consTag ⨾ seqI lds cA) e m sk
          E₁ = trans (brt-at σ₀ (JoinAt.at JA) gn refl ru)
                 (trans (jump-at σ₀ (JoinAt.l₁ JA) [] (blk-at bl {F} hb (JoinAt.l₁ JA) (JoinAt.blk₁ JA)) refl)
                        (cong (λ cd → vstate frm bl cd e m sk) (pre-fst F ldC (arms (hd nl) fF fK σ₂n))))
          e₁ = set e cn (SV-Tag consTag)
          m₁ = tagM m consTag
          E₂ : stepS P (vstate frm bl (vtag cn consTag ⨾ seqI lds cA) e m sk) ≡ vstate frm bl (seqI lds cA) e₁ m₁ sk
          E₂ = tag-step frm bl (seqI lds cA) sk cn consTag e m ru
          geo : All (suc cn ≤_) (cellOrd rn′)
          geo = subst (All (suc cn ≤_)) (sym (cellOrd-ord rn′)) (all-ord rn′ (freshV-ge w′ (suc cn)))
          lenL : length (cellOrd rn′) ≡ length (ordW wp)
          lenL = trans (cong length (cellOrd-ord rn′))
                       (trans (len-ord rn′) (trans (freshV-len w′ (suc cn)) (trans (sym lwp) (sym (len-ord wp)))))
          pcn : p < suc cn
          pcn = Data.Nat.Properties.<-≤-trans pb (Data.Nat.Properties.≤-trans cn≥ (Data.Nat.Properties.n≤1+n cn))
          ndo : All (λ d → ¬ p ≡ d) (cellOrd rn′)
          ndo = ne-ge (cellOrd rn′) pcn geo
          ep₁ : e₁ p ≡ just (cellPtr (0 , b))
          ep₁ = trans (set-miss e cn (SV-Tag consTag) p (Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans pb cn≥))) gn
          LR = ldN-run frm bl cA sk p (0 , b) 0 (cellOrd rn′) (ordW wp) e₁ m₁ ep₁ ndo atc lenL ru
          e₂ = sets e₁ (cellOrd rn′) (ordW wp)
          glw : gets e₂ oc ≡ just (SV-Tag consTag ∷ wp)
          glw = gets-∷⁺ e₂ cn rn′
                  (trans (sets-miss e₁ (cellOrd rn′) (ordW wp) cn (ne-ge (cellOrd rn′) (Data.Nat.Properties.n<1+n cn) geo))
                         (set-hit e cn (SV-Tag consTag)))
                  (gets-sets-ord e₁ w′ (suc cn) wp lwp)
          geC : All (cn ≤_) (cellOrd rn′)
          geC = Data.List.Relation.Unary.All.map (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n cn)) geo
      in e₂ , proj₁ LR
         , trans (cong (stepsS P (suc (length (cellOrd rn′)))) E₁) (trans (cong (stepsS P (length (cellOrd rn′))) E₂) (proj₁ (proj₂ LR)))
         , glw , trans (sets-miss e₁ (cellOrd rn′) (ordW wp) p ndo) ep₁
         , agr-trans (agr-sets e₁ cn (cellOrd rn′) (ordW wp) geC) (agr-sets e cn (cn ∷ []) (SV-Tag consTag ∷ []) (Data.Nat.Properties.≤-refl ∷ []))
         , proj₁ (proj₂ (proj₂ LR)) , proj₁ (proj₂ (proj₂ (proj₂ LR))) , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ LR))))
         , proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LR))))
         , tr-then E₁ (λ _ → res-code σ₀ (JoinAt.at JA) tt) (tr-then E₂ (λ _ → tt) (tr-ldN frm bl cA sk p 0 (cellOrd rn′) e₁ m₁ tt))

    ------------------------------------------------------------------
    -- ★ the arms: the new tag 0 (the cell freed, the null node's tag), or the new payload stored over the old
    ------------------------------------------------------------------

    -- the cell side's names below its first fresh one (the arms', past them)
    c₀ : ℕ
    c₀ = St.fresh σ₂n

    xFree : ∀ frm bl sk → bl ≡ St.blks F → ∀ (e : Env) m (b : ℕ) {wsO : List W}
          → e (hd nl) ≡ just (SV-Tag 0) → e (hd np) ≡ just (cellPtr (0 , b)) → gets e oc ≡ just wsO → length wsO ≡ w
          → AllocState.block-size (Mem.alloc m) b ≡ K → AllocState.freed (Mem.alloc m) b ≡ false → LocState.halted (Mem.loc m) ≡ false
          → Σ Mem λ m₃ → Lands (vstate frm bl cA e m sk) (SV-Tag 0 ∷ wsO) m₃
              × Frm (LocState.heapMem (Mem.loc m)) (LocState.heapMem (Mem.loc m₃)) (Mem.alloc m) (Mem.alloc m₃) (b ∷ [])
              × (AllocState.frame-slots (Mem.alloc m₃) ≡ AllocState.frame-slots (Mem.alloc m))
              × (savedOf (Mem.alloc m₃) ≡ savedOf (Mem.alloc m))
              × (LocState.halted (Mem.loc m₃) ≡ false) × (LocState.ev-log (Mem.loc m₃) ≡ LocState.ev-log (Mem.loc m))
    xFree frm bl sk hb e m b {wsO} gl gp go lw bs fz ru =
      let σa = vstate frm bl cA e m sk
          p = hd np
          ptr = cellPtr (0 , b)
          σ₁ = vstate frm bl (vfree p K ⨾ vtag c₀ nullTag ⨾ jmp J (c₀ ∷ oc)) e m sk
          E₁ : stepS P σa ≡ σ₁
          E₁ = trans (brt-at σa (ArmsAt.at AA) gl refl ru)
                     (jump-at σa (ArmsAt.l₀ AA) [] (blk-at bl {F} hb (ArmsAt.l₀ AA) (ArmsAt.blk₀ AA)) refl)
          s′ = Mem.loc (withI ptr m)
          FA = freeAll (b ∷ []) s′ (Mem.alloc m)
          m₂ = mem (proj₁ FA) (proj₂ FA)
          σ₂ = vstate frm bl (vtag c₀ nullTag ⨾ jmp J (c₀ ∷ oc)) e m₂ sk
          E₂ : stepS P σ₁ ≡ σ₂
          E₂ = trans (free-step frm bl (vtag c₀ nullTag ⨾ jmp J (c₀ ∷ oc)) sk p K e m gp ru)
                     (cong (λ q → vstate frm bl (vtag c₀ nullTag ⨾ jmp J (c₀ ∷ oc)) e q sk)
                           (free-run K m b bs fz (Data.Nat.Properties.m≤m⊔n 1 w′)))
          e₃ = set e c₀ (SV-Tag nullTag)
          m₃ = tagM m₂ nullTag
          E₃ : stepS P σ₂ ≡ vstate frm bl (jmp J (c₀ ∷ oc)) e₃ m₃ sk
          E₃ = tag-step frm bl (jmp J (c₀ ∷ oc)) sk c₀ nullTag e m₂ ru
          g₃ : gets e₃ (c₀ ∷ oc) ≡ just (SV-Tag 0 ∷ wsO)
          g₃ = gets-∷⁺ e₃ c₀ oc (set-hit e c₀ (SV-Tag nullTag))
                 (trans (gets-sets-below e c₀ (c₀ ∷ []) (SV-Tag nullTag ∷ []) oc (freshV-below w (St.fresh σn)) (Data.Nat.Properties.≤-refl ∷ [])) go)
          cL≤ : cL ≤ c₀
          cL≤ = Data.Nat.Properties.≤-trans cn≥ (up-fresh w (St.fresh σn))
          fm : Frm (LocState.heapMem (Mem.loc m)) (LocState.heapMem (proj₁ FA)) (Mem.alloc m) (proj₂ FA) (b ∷ [])
          fm = record
            { h-miss = λ hl q → freeAll-miss (b ∷ []) s′ (Mem.alloc m) hl q
            ; a-size = λ y → refl
            ; a-next = refl
            ; a-free = λ y q → freeAll-mark-miss (b ∷ []) s′ (Mem.alloc m) y q }
      in m₃
         , lands-pre 3 (steps3 σa E₁ E₂ E₃) (agr-sets e cL (c₀ ∷ []) (SV-Tag nullTag ∷ []) (cL≤ ∷ []))
             (tr-then E₁ (λ _ → res-code σa (ArmsAt.at AA) tt) (tr-then E₂ (λ _ → tt) (tr-1 {σ₂} (λ _ → tt))))
             (lands-jmp frm bl sk hb e₃ m₃ (c₀ ∷ oc) (SV-Tag 0 ∷ wsO) g₃ (cong suc lw) ru)
         , fm , refl , refl , ru , refl

    xKeep : ∀ frm bl sk → bl ≡ St.blks F → ∀ (e : Env) m (b : ℕ) {wq pad wsO : List W}
          → gets e nl ≡ just (SV-Tag consTag ∷ wq ++ pad) → length wq ≡ w′ → e (hd np) ≡ just (cellPtr (0 , b))
          → gets e oc ≡ just wsO → length wsO ≡ w
          → AllocState.block-size (Mem.alloc m) b ≡ K → AllocState.freed (Mem.alloc m) b ≡ false → LocState.halted (Mem.loc m) ≡ false
          → Σ Mem λ m₃ → Lands (vstate frm bl cA e m sk) (cellPtr (0 , b) ∷ wsO) m₃
              × (∀ hl → ¬ ref-of {FS} hl ≡ b → LocState.heapMem (Mem.loc m₃) hl ≡ LocState.heapMem (Mem.loc m) hl)
              × At (LocState.heapMem (Mem.loc m₃)) (0 , b) 0 (ordW wq)
              × (LocState.halted (Mem.loc m₃) ≡ false) × (Mem.alloc m₃ ≡ Mem.alloc m) × (LocState.ev-log (Mem.loc m₃) ≡ LocState.ev-log (Mem.loc m))
    xKeep frm bl sk hb e m b {wq} {pad} {wsO} gl lwq gp go lw bs fz ru =
      let σa = vstate frm bl cA e m sk
          p = hd np
          ptr = cellPtr (0 , b)
          nt′ = Data.List.take w′ (Data.List.drop 1 nl)
          ys = cellOrd nt′
          E₁ : stepS P σa ≡ vstate frm bl (seqI (stN p 0 ys) (jmp J (p ∷ oc))) e m sk
          E₁ = trans (brt-at σa (ArmsAt.at AA) (proj₁ (hd-word nl gl)) refl ru)
                     (jump-at σa (ArmsAt.l₁ AA) [] (blk-at bl {F} hb (ArmsAt.l₁ AA) (ArmsAt.blk₁ AA)) refl)
          gt : gets e nt′ ≡ just wq
          gt = trans (gets-take e w′ (Data.List.drop 1 nl) (proj₂ (hd-word nl gl))) (cong just (take-app wq pad w′ lwq))
          gc : gets e ys ≡ just (ordW wq)
          gc = gets-ord e nt′ gt
          lnc : length ys ≡ w′
          lnc = trans (sym (gets-len e ys gc)) (trans (len-ord wq) lwq)
          R2 = stN-run frm bl (jmp J (p ∷ oc)) sk p (0 , b) 0 ys (ordW wq) e m gp gc fz
                 (subst (length ys ≤_) (sym bs) (subst (_≤ K) (sym lnc) (Data.Nat.Properties.m≤n⊔m 1 w′))) ru
          m₃ = proj₁ R2
          h₃ = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ R2))))
      in m₃
         , lands-pre (suc (length ys)) (trans (cong (stepsS P (length ys)) E₁) (proj₁ (proj₂ R2))) (λ q _ → refl)
             (tr-then E₁ (λ _ → res-code σa (ArmsAt.at AA) tt) (tr-stN frm bl (jmp J (p ∷ oc)) sk p 0 ys e m))
             (lands-jmp frm bl sk hb e m₃ (p ∷ oc) (ptr ∷ wsO) (gets-∷⁺ e p oc gp go) (cong suc lw) h₃)
         , (λ hl q → proj₁ (proj₂ (proj₂ (proj₂ R2))) hl (inj₁ q)) , proj₁ (proj₂ (proj₂ R2))
         , h₃ , proj₁ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2))))) , proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R2)))))
