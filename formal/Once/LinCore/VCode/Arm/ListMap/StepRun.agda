-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.ListMap.StepRun — plan 0.159 arm 5 (list-map) B2(c): ★ THE IN-PLACE MAP'S STEP ON THE
-- MACHINE (`Lowering.ListWriteCode.body`'s in-place step at one word written of one word read: `loads` of the head,
-- `putF`'s code of the head's expression `h`, its store). The head loaded into its field's name, `h`'s code
-- (`Lowering.svCE` at the fields' names `envF`) runs by `Arm.Recursion.Expr.EX.Run.xrun` at the node's word (its names
-- restricted to the head's: `svCE-agree`), its word stored as the head: the loop's step (`Arm.ListMap.Loop.ML.Map.StepM`)
-- at the pairs of an old head and a new one that `h` stands for.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≡ᵇ_)
import Data.Nat
open import Data.List using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (true; false; if_then_else_; _∨_)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState; AllocState)

module Once.LinCore.VCode.Arm.ListMap.StepRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Bt)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mbase; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-pair; sv-lit)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-unit; m-pair; m-inl; m-inr; m-var; m-hidden; m-app; m-lit;
  m-op; m-lam1; m-lamω; m-lamωᶜ; m-ct; m-in; m-condˡ; m-condʳ)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; vld; vst; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS)
open import Once.LinCore.VCode.Arm.ListMap.CoreRun fmt ans bw using (nodeSyms)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.ListMap.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue

module MS {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; vbase; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK; ld-step; st-step; inb; ldM; stM)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (step+; Kept; module Kept)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P
    using (plainE; BelowE; EnvS; XOut; module XOut; seqI-++; gets-inv; OpC; module Run; CLv; cl-sw; cl-no; clv)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-step; tr-+; steps-+; res-at)
  open Once.LinCore.VCode.Arm.ListMap.Loop.ML fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Map; AsBut; wh-cong)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr P using (load-ok)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr P using (resL)
  open Lowering U ncty using (consHead; seqI; svCE; svCL; svC2; svCat; svOp; svVar; envF)

  ------------------------------------------------------------------------
  -- 1. An expression's code reads its symbols' names only
  ------------------------------------------------------------------------

  Agree : Syms → (ℕ → Maybe ℕ) → (ℕ → Maybe ℕ) → Set
  Agree ss en en′ = ∀ {k b h} → (k , (b , h)) ∈ ss → en k ≡ en′ k

  mutual
    svCE-agree : ∀ {ss e A} {v : MV A} → Mt (σS ss) e A v → ∀ en en′ → Agree ss en en′ → ∀ c → svCE e en c ≡ svCE e en′ c
    svCE-agree m-unit en en′ ag c = refl
    svCE-agree m-lit en en′ ag c = refl
    svCE-agree (m-var (_ , (b , h) , mem , _)) en en′ ag c = cong (λ z → svVar z c) (ag mem)
    svCE-agree (m-pair {a = a} {b = b} ma mb) en en′ ag c =
      trans (cong (λ r → svC2 r b en) (svCE-agree ma en en′ ag c)) (svC2-agree (svCE a en′ c) b en en′ (svCE-agree mb en en′ ag))
    svCE-agree (m-op {s = s} {sx = sx} eB mt eo ew) en en′ ag c = cong (svOp s) (svCL-agree (clv s sx) mt en en′ ag c)
    svCE-agree (m-inl _)   en en′ ag c = refl
    svCE-agree (m-inr _)   en en′ ag c = refl
    svCE-agree m-hidden    en en′ ag c = refl
    svCE-agree (m-app _ _ _) en en′ ag c = refl
    svCE-agree (m-lam1 _)  en en′ ag c = refl
    svCE-agree (m-lamω _)  en en′ ag c = refl
    svCE-agree (m-lamωᶜ _) en en′ ag c = refl
    svCE-agree (m-ct _)    en en′ ag c = refl
    svCE-agree (m-in _)    en en′ ag c = refl
    svCE-agree (m-condˡ _ _) en en′ ag c = refl
    svCE-agree (m-condʳ _ _) en en′ ag c = refl

    svCL-agree : ∀ {s ss sx D} {v : MV D} → CLv s sx → Mt (σS ss) sx D v → ∀ en en′ → Agree ss en en′ → ∀ c
               → svCL s sx en c ≡ svCL s sx en′ c
    svCL-agree (cl-no hc) mt en en′ ag c = trans (hc en c) (trans (svCE-agree mt en en′ ag c) (sym (hc en′ c)))
    svCL-agree {s = s} (cl-sw l b hsw) (m-pair _ mb) en en′ ag c =
      trans (cong (λ t → if t then svC2 (svCE b en c) (sv-lit l) en else svC2 (svCE (sv-lit l) en c) b en) hsw)
            (trans (cong (λ r → svC2 r (sv-lit l) en) (svCE-agree mb en en′ ag c))
                   (trans (svC2-agree (svCE b en′ c) (sv-lit l) en en′ (λ _ → refl))
                          (sym (cong (λ t → if t then svC2 (svCE b en′ c) (sv-lit l) en′ else svC2 (svCE (sv-lit l) en′ c) b en′) hsw))))

    svC2-agree : ∀ r b en en′ → (∀ c → svCE b en c ≡ svCE b en′ c) → svC2 r b en ≡ svC2 r b en′
    svC2-agree (just (is , as , c′)) b en en′ q = cong (svCat is as) (q c′)
    svC2-agree nothing b en en′ q = refl

  just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  vw-base : ∀ {rd b} {h : ⟦ b ⟧b} {ws} → VW rd (mbase h) ws → ws ≡ wordOf h ∷ []
  vw-base vbase = refl

  ------------------------------------------------------------------------
  -- 2. ★ The step
  ------------------------------------------------------------------------

  -- `xN` the node, `r` the first cell, `fl` the fields' names from (its head's at `fl + 0`), `c` the first fresh name
  module Word (lok : LitOK) (oV : OpC) (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN r fl c : ℕ) (drx : ¬ r ≡ xN)
              {b₁ b₂ : Base} (h : SV) (is : List (VIns ℕ)) (v c′ : ℕ)
              (eqC : svCE h (envF fl) c ≡ just (is , v ∷ [] , c′)) (pl : plainE h ≡ true)
              (flc : fl + 0 < c) (xlt : xN < c) (rlt : r < c) (xnf : ¬ xN ≡ fl + 0) (rnf : ¬ r ≡ fl + 0) where

    stepC : List (VIns ℕ)
    stepC = vld (fl + 0) xN consHead ∷ is ++ vst xN consHead v ∷ []

    -- the pairs of an old head and the new one `h` stands for
    Ok : ⟦ b₁ ⟧b × ⟦ b₂ ⟧b → Set
    Ok (x , y) = Mt (σS (nodeSyms x)) h (Bt b₂) (mbase y)

    hw gw : ⟦ b₁ ⟧b × ⟦ b₂ ⟧b → W
    hw p = wordOf (proj₁ p)
    gw p = wordOf (proj₂ p)

    open Map frm bl st xN r stepC drx hw gw Ok using (StepM; StepOut; Live)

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
    stepM : StepM
    stepM (x , y) ok e m i nx k ex (lt , fr0) hh hn hm = record
      { N = suc (XOut.N X + 1) ; e′ = e₂ ; m′ = m₃
      ; run = step+ (XOut.N X + 1) σ₀ σ₁ L (trans (steps-+ (XOut.N X) 1 σ₁) (trans (cong (stepsS P 1) RX) (step+ 0 σ₂ _ S refl)))
      ; x-e = trans (XOut.keep X xN xlt) (set-miss e (fl + 0) _ xN xnf)
      ; r-e = trans (XOut.keep X r rlt) (set-miss e (fl + 0) _ r rnf)
      ; asb = record
          { a-heap = wh-cong (Kept.k-heap KX) (cellLoc i consHead) (wordOf y)
          ; a-al = Kept.k-al KX ; a-hlt = Kept.k-hlt KX ; a-log = Kept.k-log KX ; a-flt = Kept.k-flt KX ; a-lft = Kept.k-lft KX }
      ; tr = tr-step (λ _ → res-at σ₀ refl (resL (seqI (is ++ vst xN consHead v ∷ []) k) (load-ok e m xN i consHead ex hh))) (subst (Tr (XOut.N X + 1)) (sym L)
               (tr-+ (subst (Tr (XOut.N X)) (cong (λ cd → vstate frm bl cd e₁ m₁ st) (sym CD)) (XOut.tr X))
                     (subst (Tr 1) (sym RX) (tr-step (λ _ → tt) (subst (Tr 0) (sym S) (λ _ ()))))))
      }
      where
        e₁ = set e (fl + 0) (wordOf x)
        m₁ = ldM m (cellPtr i) (wordOf x)
        CD : seqI (is ++ vst xN consHead v ∷ []) k ≡ seqI is (vst xN consHead v ⨾ k)
        CD = seqI-++ is (vst xN consHead v ∷ []) k
        σ₀ = vstate frm bl (seqI stepC k) e m st
        σ₁ = vstate frm bl (seqI (is ++ vst xN consHead v ∷ []) k) e₁ m₁ st
        L : stepS P σ₀ ≡ σ₁
        L = ld-step frm bl (seqI (is ++ vst xN consHead v ∷ []) k) st (fl + 0) xN consHead i e m ex hh hm
        es : EnvS (nodeSyms x) en₀ e₁
        es {k = Data.Nat.zero} (here refl) refl = set-hit e (fl + 0) (wordOf x)
        es (there ()) _
        X = Run.xrun lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (nodeSyms x) ok en₀ c (trans (svCE-agree ok en₀ (envF fl) (ag x) c) eqC) pl (λ {k} {b} {h′} {n′} → es {k} {b} {h′} {n′}) (λ {k} {n′} → bel {k} {n′})
              frm bl (vst xN consHead v ⨾ k) st m₁ hm
        KX = XOut.kept X
        e₂ = XOut.e′ X
        m₂ = XOut.m′ X
        G = gets-inv e₂ v [] (XOut.get X)
        ev : e₂ v ≡ just (wordOf y)
        ev = trans (proj₁ (proj₂ (proj₂ G))) (cong just (hd-eq (trans (sym (proj₂ (proj₂ (proj₂ (proj₂ G))))) (vw-base (XOut.val X {λ _ → nothing})))))
          where
            hd-eq : ∀ {a a′ : W} {as as′} → a ∷ as ≡ a′ ∷ as′ → a ≡ a′
            hd-eq refl = refl
        x₂ : e₂ xN ≡ just (cellPtr i)
        x₂ = trans (XOut.keep X xN xlt) (trans (set-miss e (fl + 0) _ xN xnf) ex)
        RX : stepsS P (XOut.N X) σ₁ ≡ vstate frm bl (vst xN consHead v ⨾ k) e₂ m₂ st
        RX = trans (cong (λ cd → stepsS P (XOut.N X) (vstate frm bl cd e₁ m₁ st)) CD) (XOut.run X)
        σ₂ = vstate frm bl (vst xN consHead v ⨾ k) e₂ m₂ st
        m₃ = stM m₂ (cellPtr i) (wordOf y) (cellLoc i consHead)
        S : stepS P σ₂ ≡ vstate frm bl k e₂ m₃ st
        S = st-step frm bl k st xN consHead v i e₂ m₂ x₂ ev
              (inb (Mem.alloc m₂) i consHead (trans (cong (λ al → AllocState.freed al (serial i)) (Kept.k-al KX)) fr0)
                   (subst (λ al → consHead < AllocState.block-size al (serial i)) (sym (Kept.k-al KX)) lt))
              (Kept.k-hlt KX)
