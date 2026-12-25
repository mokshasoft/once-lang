-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.StepRunB — plan 0.159 arm 6 (the lent list-map) B: ★ THE LENT MAP'S STEP ON THE
-- MACHINE (`Lowering.ListWriteCode.body`'s fresh step at one word written of one word read: the walked head loaded,
-- `putF`'s code of the head's expression `h`, its word stored as the fresh cell's head). `Arm.ListMap.StepRun.MS.Word`'s
-- run, the store at the fresh cell `m`: the loop's step (`Arm.ListMap.LoopFresh.MF.Fresh.StepF`) at the pairs of an old
-- head and a new one that `h` stands for.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≡ᵇ_)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; if_then_else_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; AllocState)

module Once.LinCore.VCode.Arm.ListMap.StepRunB
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Bt)
open import Once.LinCore.Core.Values fmt bw using (serial; mbase)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VIns; vld; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS)
open import Once.LinCore.VCode.Arm.ListMap.CoreRun fmt ans bw using (nodeSyms)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.ListMap.Loop
import Once.LinCore.VCode.Arm.ListMap.LoopFresh
import Once.LinCore.VCode.Arm.ListMap.StepRun
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue

module MSB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
           (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
           (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; ld-step; st-step; inb; ldM; stM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; Kept; module Kept)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (plainE; BelowE; EnvS; XOut; module XOut; seqI-++; gets-inv; OpC; module Run)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; steps-+; res-at)
  open Once.LinCore.VCode.Arm.ListMap.Loop.ML fmt ans bw {FS} U ncty wordOf ldConst fr P using (wh-cong)
  open Once.LinCore.VCode.Arm.ListMap.LoopFresh.MF fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Fresh)
  open Once.LinCore.VCode.Arm.ListMap.StepRun.MS fmt ans bw {FS} U ncty wordOf ldConst fr P using (Agree; svCE-agree; vw-base)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (load-ok)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr P using (resL)
  open Lowering U ncty using (consHead; seqI; svCE; envF)

  -- `xN` the node, `r` the first fresh cell, `m` the fresh cell, `t` the next, `fl` the fields' names from (the head's at
  -- `fl + 0`), `c` the first fresh name
  module WordB (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN r m t wO fl c : ℕ)
               (d-rx : ¬ r ≡ xN) (d-mx : ¬ m ≡ xN) (d-tx : ¬ t ≡ xN) (d-rm : ¬ r ≡ m) (d-rt : ¬ r ≡ t) (d-mt : ¬ m ≡ t)
               (w2 : 2 Data.Nat.≤ wO)
               {b₁ b₂ : Base} (h : SV) (is : List (VIns ℕ)) (v c′ : ℕ)
               (eqC : svCE h (envF fl) c ≡ just (is , v ∷ [] , c′)) (pl : plainE h ≡ true)
               (flc : fl + 0 < c) (xlt : xN < c) (rlt : r < c) (mlt : m < c)
               (xnf : ¬ xN ≡ fl + 0) (rnf : ¬ r ≡ fl + 0) (mnf : ¬ m ≡ fl + 0) where

    stepC : List (VIns ℕ)
    stepC = vld (fl + 0) xN consHead ∷ is ++ vst m consHead v ∷ []

    -- the pairs of an old head and the new one `h` stands for
    Ok : ⟦ b₁ ⟧b × ⟦ b₂ ⟧b → Set
    Ok (x , y) = Mt (σS (nodeSyms x)) h (Bt b₂) (mbase y)

    hw gw : ⟦ b₁ ⟧b × ⟦ b₂ ⟧b → W
    hw p = wordOf (proj₁ p)
    gw p = wordOf (proj₂ p)

    open Fresh frm bl st xN r m t wO stepC d-rx d-mx d-tx d-rm d-rt d-mt w2 hw gw Ok using (StepF; StepOut; Live)

    -- the head's name alone
    en₀ : ℕ → Maybe ℕ
    en₀ k = if k ≡ᵇ 0 then just (fl + 0) else nothing

    bel : BelowE en₀ c
    bel {k = Data.Nat.zero} refl = flc
    bel {k = suc k} ()

    ag : ∀ (x : ⟦ b₁ ⟧b) → Agree (nodeSyms x) en₀ (envF fl)
    ag x (here refl) = refl
    ag x (there ())

    -- ★ THE STEP
    stepF : StepF
    stepF (x , y) ok e mm i cI k ex em (lt , fr0) hh hm = record
      { N = suc (XOut.N X + 1) ; e′ = e₂ ; m′ = m₃
      ; run = step+ (XOut.N X + 1) σ₀ σ₁ L (trans (steps-+ (XOut.N X) 1 σ₁) (trans (cong (stepsS P 1) RX) (step+ 0 σ₂ _ S refl)))
      ; x-e = trans (XOut.keep X xN xlt) (set-miss e (fl + 0) _ xN xnf)
      ; r-e = trans (XOut.keep X r rlt) (set-miss e (fl + 0) _ r rnf)
      ; m-e = trans (XOut.keep X m mlt) (set-miss e (fl + 0) _ m mnf)
      ; asb = record
          { a-heap = wh-cong (Kept.k-heap KX) (cellLoc cI consHead) (wordOf y)
          ; a-al = Kept.k-al KX ; a-hlt = Kept.k-hlt KX ; a-log = Kept.k-log KX ; a-flt = Kept.k-flt KX ; a-lft = Kept.k-lft KX }
      ; tr = tr-step (λ _ → res-at σ₀ refl (resL (seqI (is ++ vst m consHead v ∷ []) k) (load-ok e mm xN i consHead ex hh))) (subst (Tr (XOut.N X + 1)) (sym L)
               (tr-+ (subst (Tr (XOut.N X)) (cong (λ cd → vstate frm bl cd e₁ m₁ st) (sym CD)) (XOut.tr X))
                     (subst (Tr 1) (sym RX) (tr-step (λ _ → tt) (subst (Tr 0) (sym S) (λ _ ()))))))
      }
      where
        e₁ = set e (fl + 0) (wordOf x)
        m₁ = ldM mm (cellPtr i) (wordOf x)
        CD : seqI (is ++ vst m consHead v ∷ []) k ≡ seqI is (vst m consHead v ⨾ k)
        CD = seqI-++ is (vst m consHead v ∷ []) k
        σ₀ = vstate frm bl (seqI stepC k) e mm st
        σ₁ = vstate frm bl (seqI (is ++ vst m consHead v ∷ []) k) e₁ m₁ st
        L : stepS P σ₀ ≡ σ₁
        L = ld-step frm bl (seqI (is ++ vst m consHead v ∷ []) k) st (fl + 0) xN consHead i e mm ex hh hm
        es : EnvS (nodeSyms x) en₀ e₁
        es {k = Data.Nat.zero} (here refl) refl = set-hit e (fl + 0) (wordOf x)
        es (there ()) _
        X = Run.xrun lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (nodeSyms x) ok en₀ c (trans (svCE-agree ok en₀ (envF fl) (ag x) c) eqC) pl (λ {k} {b} {h′} {n′} → es {k} {b} {h′} {n′}) (λ {k} {n′} → bel {k} {n′})
              frm bl (vst m consHead v ⨾ k) st m₁ hm
        KX = XOut.kept X
        e₂ = XOut.e′ X
        m₂ = XOut.m′ X
        G = gets-inv e₂ v [] (XOut.get X)
        ev : e₂ v ≡ just (wordOf y)
        ev = trans (proj₁ (proj₂ (proj₂ G))) (cong just (hd-eq (trans (sym (proj₂ (proj₂ (proj₂ (proj₂ G))))) (vw-base (XOut.val X {λ _ → nothing})))))
          where
            hd-eq : ∀ {a a′ : W} {as as′} → a ∷ as ≡ a′ ∷ as′ → a ≡ a′
            hd-eq refl = refl
        m₂e : e₂ m ≡ just (cellPtr cI)
        m₂e = trans (XOut.keep X m mlt) (trans (set-miss e (fl + 0) _ m mnf) em)
        RX : stepsS P (XOut.N X) σ₁ ≡ vstate frm bl (vst m consHead v ⨾ k) e₂ m₂ st
        RX = trans (cong (λ cd → stepsS P (XOut.N X) (vstate frm bl cd e₁ m₁ st)) CD) (XOut.run X)
        σ₂ = vstate frm bl (vst m consHead v ⨾ k) e₂ m₂ st
        m₃ = stM m₂ (cellPtr cI) (wordOf y) (cellLoc cI consHead)
        S : stepS P σ₂ ≡ vstate frm bl k e₂ m₃ st
        S = st-step frm bl k st m consHead v cI e₂ m₂ m₂e ev
              (inb (Mem.alloc m₂) cI consHead (trans (cong (λ al → AllocState.freed al (serial cI)) (Kept.k-al KX)) fr0)
                   (subst (λ al → consHead < AllocState.block-size al (serial cI)) (sym (Kept.k-al KX)) lt))
              (Kept.k-hlt KX)
