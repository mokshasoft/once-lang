-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.Exchange.Runs (was `VXchgRun`, T4b) — plan 0.159 R2b (D505, D621, D726): the machine
-- runs of `VCode.Sim.Exchange.NullNil`'s exchange OF A NULL-NIL NODE (`StepI.i-xchg`, `muLay F ≡ lay-null`). The lowering
-- (`VCode.Compile.Lower.xchgL lay-null`) reads the node's old layer out (`muOut … true`:
-- a join; a cons node's cell freed), then builds the new node from the
-- carried layer (`muIn`: a join; a cons layer a fresh cell). The image keeps
-- the node's id `i` (`Xchg`: no event); its place moves to the new node's
-- (`ext θ i 0`: no cell, `ext θ i nx`: the counter's block). Every other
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
open import Data.Bool.Base using (true; false)
open import Data.Unit.Base using (tt)
open import Relation.Nullary.Negation.Core using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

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
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; jmp; vtag; vfree; _⨾_; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Lowering.BlocksGrow fmt bw using (Fin; module G; bAt; grows-same; freshN-≤)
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
  open At U ncty using (VLow; vlow; module VLow; codeOf; JoinAt; module JoinAt; joinAt; bjJ; outZ; outNZ)
  open Lowering U ncty using (seqI; muIn; muOut; lowC; branchJ)
  open G U ncty using (KG; KGN; lowC-g; muIn-g)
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
  open Once.LinCore.VCode.Trace.Exchange.XT fmt bw {FS} ldConst fr P U ncty using (tr-tags; tr-ldN; tr-then; tr-plus)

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
  -- 1. ★ THE MACHINE RUNS, over any continuation
  ----------------------------------------------------------------------

  -- a null node read (the tags), then the join
  outNil : ∀ {F} (w′ p : ℕ) (kO : Nm → St → VCode ℕ × St) → KGN kO → (σL : St)
         → Fin σL (proj₂ (muOut lay-null (suc w′) true p kO σL)) F
         → ∀ frm bl (e : Env) (m : Mem) sk → bl ≡ St.blks F → e p ≡ just (SV-Tag 0) → LocState.halted (Mem.loc m) ≡ false
         → Σ St λ σJ → Fin σJ (proj₂ (kO (proj₁ (freshV (suc w′) (St.fresh σL))) σJ)) F
             × proj₂ (freshV (suc w′) (St.fresh σL)) ≤ St.fresh σJ
             × Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′
               → (stepsS P N (vstate frm bl (proj₁ (muOut lay-null (suc w′) true p kO σL)) e m sk)
                    ≡ vstate frm bl (proj₁ (kO (proj₁ (freshV (suc w′) (St.fresh σL))) σJ)) e′ m′ sk)
               × (Σ (List W) λ pad → (length pad ≡ w′) × (gets e′ (proj₁ (freshV (suc w′) (St.fresh σL))) ≡ just (SV-Tag 0 ∷ pad)))
               × Agr e′ e (St.fresh σL)
               × (LocState.heapMem (Mem.loc m′) ≡ LocState.heapMem (Mem.loc m)) × (Mem.alloc m′ ≡ Mem.alloc m)
               × (LocState.halted (Mem.loc m′) ≡ false) × (LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m))
               × Tr N (vstate frm bl (proj₁ (muOut lay-null (suc w′) true p kO σL)) e m sk)
  outNil {F} w′ p kO kOg σL fi frm bl e m sk hb gn ru =
    σJ , JoinAt.finJ JA , JoinAt.frJ JA , N , e₃ , m₂ , EQ , (pad , lpad , gz) , AG , HE , AL , h₂ , LG , TRc
    where
      w  = suc w′
      cL = St.fresh σL
      JA = joinAt F p w (outZ F w) (outNZ F w true p) kO σL (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) kOg fi
      J  = bjJ F σL
      σz = JoinAt.σz JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV w cL)
      cz = proj₂ (freshV w cL)
      rz = proj₁ (freshV w cz)
      zw : List W
      zw = Data.List.map (λ _ → SV-Tag 0) rz
      lenz : length zw ≡ w
      lenz = trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) rz) (freshV-len w cz)
      pad = Data.List.map (λ _ → SV-Tag 0) (proj₁ (freshV w′ (suc cz)))
      lpad : length pad ≡ w′
      lpad = trans (Data.List.Properties.length-map (λ _ → SV-Tag 0) (proj₁ (freshV w′ (suc cz)))) (freshV-len w′ (suc cz))
      σ₀ = vstate frm bl (proj₁ (muOut lay-null w true p kO σL)) e m sk
      σ₁ = vstate frm bl (proj₁ (outZ F w J σz)) e m sk
      E₁ : stepS P σ₀ ≡ σ₁
      E₁ = trans (brt-at σ₀ (JoinAt.at JA) gn refl ru)
                 (jump-at σ₀ (JoinAt.l₀ JA) [] (blk-at bl {F} hb (JoinAt.l₀ JA) (JoinAt.blk₀ JA)) refl)
      TR = tagsN-run frm bl (jmp J rz) sk rz 0 e m ru
      m₂ = proj₁ TR
      e₂ = sets e rz zw
      HE = proj₁ (proj₂ (proj₂ TR))
      h₂ = proj₁ (proj₂ (proj₂ (proj₂ TR)))
      AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ TR))))
      LG = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ TR))))
      σ₂ = vstate frm bl (jmp J rz) e₂ m₂ sk
      e₃ = sets e₂ js zw
      E₃ : stepS P σ₂ ≡ vstate frm bl (proj₁ (kO js σJ)) e₃ m₂ sk
      E₃ = trans (jmp-at σ₂ refl h₂)
                 (jump-at σ₂ J rz (blk-at bl {F} hb J (JoinAt.blkJ JA)) (gets-sets-fresh e w cz zw lenz))
      N = suc (length rz + 1)
      EQ : stepsS P N σ₀ ≡ vstate frm bl (proj₁ (kO js σJ)) e₃ m₂ sk
      EQ = trans (cong (stepsS P (length rz + 1)) E₁)
             (trans (steps-+ (length rz) 1 σ₁)
                    (trans (cong (stepsS P 1) (proj₁ (proj₂ TR))) E₃))
      gz : gets e₃ js ≡ just (SV-Tag 0 ∷ pad)
      gz = gets-sets-fresh e₂ w cL zw lenz
      gez : All (cL ≤_) rz
      gez = Data.List.Relation.Unary.All.map (Data.Nat.Properties.≤-trans (up-fresh w cL)) (freshV-ge w cz)
      AG : Agr e₃ e cL
      AG = agr-trans (agr-sets e₂ cL js zw (freshV-ge w cL)) (agr-sets e cL rz zw gez)
      TRc : Tr N σ₀
      TRc = tr-then E₁ (λ _ → res-code σ₀ (JoinAt.at JA) tt)
              (tr-plus {length rz} {1} (proj₁ (proj₂ TR)) (tr-tags frm bl (jmp J rz) sk rz 0 e m) (tr-1 {σ₂} (λ _ → tt)))

  -- a cons node read (the cons tag, the cell's words in its order, the cell freed), then the join
  outCons : ∀ {F} (w′ p : ℕ) (kO : Nm → St → VCode ℕ × St) → KGN kO → (σL : St)
          → Fin σL (proj₂ (muOut lay-null (suc w′) true p kO σL)) F
          → ∀ frm bl (e : Env) (m : Mem) sk → bl ≡ St.blks F → (b : ℕ) {wp : List W}
          → e p ≡ just (cellPtr (0 , b)) → p < St.fresh σL
          → At (LocState.heapMem (Mem.loc m)) (0 , b) 0 (ordW wp) → length wp ≡ w′
          → LiveB (Mem.alloc m) b (cellW lay-null (suc w′)) → LocState.halted (Mem.loc m) ≡ false
          → Σ St λ σJ → Fin σJ (proj₂ (kO (proj₁ (freshV (suc w′) (St.fresh σL))) σJ)) F
              × proj₂ (freshV (suc w′) (St.fresh σL)) ≤ St.fresh σJ
              × Σ ℕ λ N → Σ Env λ e′ → Σ Mem λ m′
                → (stepsS P N (vstate frm bl (proj₁ (muOut lay-null (suc w′) true p kO σL)) e m sk)
                     ≡ vstate frm bl (proj₁ (kO (proj₁ (freshV (suc w′) (St.fresh σL))) σJ)) e′ m′ sk)
                × (gets e′ (proj₁ (freshV (suc w′) (St.fresh σL))) ≡ just (SV-Tag consTag ∷ wp))
                × Agr e′ e (St.fresh σL)
                × Frm (LocState.heapMem (Mem.loc m)) (LocState.heapMem (Mem.loc m′)) (Mem.alloc m) (Mem.alloc m′) (b ∷ [])
                × (AllocState.frame-slots (Mem.alloc m′) ≡ AllocState.frame-slots (Mem.alloc m))
                × (AllocState.saved-frames (Mem.alloc m′) ≡ AllocState.saved-frames (Mem.alloc m))
                × (LocState.halted (Mem.loc m′) ≡ false) × (LocState.ev-log (Mem.loc m′) ≡ LocState.ev-log (Mem.loc m))
                × Tr N (vstate frm bl (proj₁ (muOut lay-null (suc w′) true p kO σL)) e m sk)
  outCons {F} w′ p kO kOg σL fi frm bl e m sk hb b {wp} gn pb atc lwp lb ru =
    σJ , JoinAt.finJ JA , JoinAt.frJ JA , N , e₅ , m₄ , EQ , glw′ , AG , fm
    , cong AllocState.frame-slots AL , cong AllocState.saved-frames AL , h₃ , LOG , TRc
    where
      w  = suc w′
      K  = cellW lay-null w
      cL = St.fresh σL
      JA = joinAt F p w (outZ F w) (outNZ F w true p) kO σL (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) (λ J σ₁ → grows-same refl (freshN-≤ w σ₁)) kOg fi
      J  = bjJ F σL
      σn = JoinAt.σn JA
      σJ = JoinAt.σJ JA
      js = proj₁ (freshV w cL)
      cz = proj₂ (freshV w cL)
      cn = St.fresh σn
      rn′ = proj₁ (freshV w′ (suc cn))
      rn = cn ∷ rn′
      H  = LocState.heapMem (Mem.loc m)
      al = Mem.alloc m
      x  = (0 , b)
      ptr = cellPtr x
      cn≥ : cL ≤ cn
      cn≥ = Data.Nat.Properties.≤-trans (up-fresh w cL) (JoinAt.frN JA)
      lds = ldN p 0 (cellOrd rn′)
      kF  = vfree p K ⨾ jmp J rn
      σ₀ = vstate frm bl (proj₁ (muOut lay-null w true p kO σL)) e m sk
      σ₁ = vstate frm bl (vtag cn consTag ⨾ seqI lds kF) e m sk
      E₁ : stepS P σ₀ ≡ σ₁
      E₁ = trans (brt-at σ₀ (JoinAt.at JA) gn refl ru)
             (trans (jump-at σ₀ (JoinAt.l₁ JA) [] (blk-at bl {F} hb (JoinAt.l₁ JA) (JoinAt.blk₁ JA)) refl)
                    (cong (λ cd → vstate frm bl (vtag cn consTag ⨾ cd) e m sk) (seqI-++ lds (vfree p K ∷ []) (jmp J rn))))
      e₁ = set e cn (SV-Tag consTag)
      m₁ = tagM m consTag
      σ₂ = vstate frm bl (seqI lds kF) e₁ m₁ sk
      E₂ : stepS P σ₁ ≡ σ₂
      E₂ = tag-step frm bl (seqI lds kF) sk cn consTag e m ru
      geo : All (suc cn ≤_) (cellOrd rn′)
      geo = subst (All (suc cn ≤_)) (sym (cellOrd-ord rn′)) (all-ord rn′ (freshV-ge w′ (suc cn)))
      lenL : length (cellOrd rn′) ≡ length (ordW wp)
      lenL = trans (cong length (cellOrd-ord rn′))
                   (trans (len-ord rn′) (trans (freshV-len w′ (suc cn)) (trans (sym lwp) (sym (len-ord wp)))))
      pcn : p < suc cn
      pcn = Data.Nat.Properties.<-≤-trans pb (Data.Nat.Properties.≤-trans cn≥ (Data.Nat.Properties.n≤1+n cn))
      ndo : All (λ d → ¬ p ≡ d) (cellOrd rn′)
      ndo = ne-ge (cellOrd rn′) pcn geo
      ep₁ : e₁ p ≡ just ptr
      ep₁ = trans (set-miss e cn (SV-Tag consTag) p (Data.Nat.Properties.<⇒≢ (Data.Nat.Properties.<-≤-trans pb cn≥))) gn
      LR = ldN-run frm bl kF sk p x 0 (cellOrd rn′) (ordW wp) e₁ m₁ ep₁ ndo atc lenL ru
      m₃ = proj₁ LR
      e₂ = sets e₁ (cellOrd rn′) (ordW wp)
      HE = proj₁ (proj₂ (proj₂ LR))
      h₃ = proj₁ (proj₂ (proj₂ (proj₂ LR)))
      AL : Mem.alloc m₃ ≡ al
      AL = proj₁ (proj₂ (proj₂ (proj₂ (proj₂ LR))))
      σ₃ = vstate frm bl kF e₂ m₃ sk
      ep₂ : e₂ p ≡ just ptr
      ep₂ = trans (sets-miss e₁ (cellOrd rn′) (ordW wp) p ndo) ep₁
      s′  = Mem.loc (withI ptr m₃)
      FA  = freeAll (b ∷ []) s′ (Mem.alloc m₃)
      m₄  = mem (proj₁ FA) (proj₂ FA)
      R4  = free-run K m₃ b (trans (cong (λ a → AllocState.block-size a b) AL) (proj₁ (proj₂ lb)))
                     (trans (cong (λ a → AllocState.freed a b) AL) (proj₁ lb)) (Data.Nat.Properties.m≤m⊔n 1 w′)
      σ₄ = vstate frm bl (jmp J rn) e₂ m₄ sk
      E₄ : stepS P σ₃ ≡ σ₄
      E₄ = trans (free-step frm bl (jmp J rn) sk p K e₂ m₃ ep₂ h₃)
                 (cong (λ q → vstate frm bl (jmp J rn) e₂ q sk) R4)
      lw = SV-Tag consTag ∷ wp
      glw : gets e₂ rn ≡ just lw
      glw = gets-∷⁺ e₂ cn rn′
              (trans (sets-miss e₁ (cellOrd rn′) (ordW wp) cn (ne-ge (cellOrd rn′) (Data.Nat.Properties.n<1+n cn) geo))
                     (set-hit e cn (SV-Tag consTag)))
              (gets-sets-ord e₁ w′ (suc cn) wp lwp)
      e₅ = sets e₂ js lw
      E₅ : stepS P σ₄ ≡ vstate frm bl (proj₁ (kO js σJ)) e₅ m₄ sk
      E₅ = trans (jmp-at σ₄ refl h₃) (jump-at σ₄ J rn (blk-at bl {F} hb J (JoinAt.blkJ JA)) glw)
      N = suc (suc (length (cellOrd rn′) + 1 + 1))
      EQ : stepsS P N σ₀ ≡ vstate frm bl (proj₁ (kO js σJ)) e₅ m₄ sk
      EQ = trans (cong (stepsS P (suc (length (cellOrd rn′) + 1 + 1))) E₁)
             (trans (cong (stepsS P (length (cellOrd rn′) + 1 + 1)) E₂)
               (trans (steps-+ (length (cellOrd rn′) + 1) 1 σ₂)
                 (trans (cong (stepsS P 1) (trans (steps-+ (length (cellOrd rn′)) 1 σ₂) (trans (cong (stepsS P 1) (proj₁ (proj₂ LR))) E₄)))
                        E₅)))
      TRc : Tr N σ₀
      TRc = tr-then E₁ (λ _ → res-code σ₀ (JoinAt.at JA) tt)
              (tr-then E₂ (λ _ → tt)
                (tr-plus {length (cellOrd rn′) + 1} {1} (trans (steps-+ (length (cellOrd rn′)) 1 σ₂) (trans (cong (stepsS P 1) (proj₁ (proj₂ LR))) E₄))
                   (tr-plus {length (cellOrd rn′)} {1} (proj₁ (proj₂ LR)) (tr-ldN frm bl kF sk p 0 (cellOrd rn′) e₁ m₁ tt) (tr-1 {σ₃} (λ _ → tt)))
                   (tr-1 {σ₄} (λ _ → tt))))
      LOG : LocState.ev-log (Mem.loc m₄) ≡ LocState.ev-log (Mem.loc m)
      LOG = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ LR))))
      glw′ : gets e₅ js ≡ just lw
      glw′ = gets-sets-fresh e₂ w cL lw (cong suc lwp)
      ge₁ : All (cL ≤_) (cn ∷ [])
      ge₁ = cn≥ ∷ []
      geC : All (cL ≤_) (cellOrd rn′)
      geC = Data.List.Relation.Unary.All.map (λ g → Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans cn≥ (Data.Nat.Properties.n≤1+n cn)) g) geo
      AG : Agr e₅ e cL
      AG = agr-trans (agr-sets e₂ cL js lw (freshV-ge w cL))
             (agr-trans (agr-sets e₁ cL (cellOrd rn′) (ordW wp) geC) (agr-sets e cL (cn ∷ []) (SV-Tag consTag ∷ []) ge₁))
      fm : Frm H (LocState.heapMem (proj₁ FA)) al (proj₂ FA) (b ∷ [])
      fm = record
        { h-miss = λ hl q → trans (freeAll-miss (b ∷ []) s′ (Mem.alloc m₃) hl q) (cong (λ Hh → Hh hl) HE)
        ; a-size = λ y → cong (λ a → AllocState.block-size a y) AL
        ; a-next = cong AllocState.next-heap-ref AL
        ; a-free = λ y q → trans (freeAll-mark-miss (b ∷ []) s′ (Mem.alloc m₃) y q) (cong (λ a → AllocState.freed a y) AL) }
