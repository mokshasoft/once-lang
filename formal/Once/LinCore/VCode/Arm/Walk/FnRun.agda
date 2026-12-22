-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.FnRun — plan 0.159 arm 3 (foldl) B: ★★ THE WALK FUNCTION'S RUN AT ITS NAME
-- (`Sim.Step.WalkSite.WalkFnRun`), for a list's owned fold the reader read (`Arm.Walk.Read.ListRead`): the entry is
-- `Lowering.AccWalkCode.listOwn` at the reader's word step (`accum-read`), its call runs by `Arm.Walk.Call.callRun`
-- over the step (`Arm.Walk.StepRun.SR.Word.stepH`), and the core's run (`Arm.Walk.CoreRun.Induction.siteRun`) walks
-- the same steps (`WalkR`, the machine's `WalkW`). The code's facts the reader does not fix are the key's (`AccCode`):
-- the cell two words, the step's expression compiled (`svCE`), plain, reading the head's field at most.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≡ᵇ_; _<ᵇ_; z≤n; s≤s)
import Data.Nat
import Data.Nat.Properties
open import Data.List using (List; []; _∷_; _++_; map; length; upTo; filterᵇ)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.Maybe.Base using (Maybe; just; nothing; _>>=_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)

module Once.LinCore.VCode.Arm.Walk.FnRun (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (One; Defs; LTm; Tm; LF∙; μt; Bt; Fn; many; owns; borrows; lentOn; shapeF; _⊗t_)
open import Once.LinCore.CoreOpt.Recognise.MonoidInversion fmt using (LIST)
open import Once.LinCore.CoreOpt.Recognise.Accumulate fmt using (accum; word)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw using (allK; univ; module ProgramW)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mmu; minl; minr; mpair; mone; Id; wsz)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; vmov; vld; vblock; _⨾_; brt; module Step; module Machine)
open import Once.LinCore.Lower fmt bw using (nameA; idx)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; cellW; lay-null; cellLink; muLay)
open import Once.LinCore.VCode.Arm.Walk.Step fmt ans bw using (WalkOut)
open import Once.LinCore.VCode.Arm.Walk.Read fmt using (ListRead; module ListRead; accum-read; bind-eq)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (stepSyms; WalkR; wr-nil; wr-cons; module Induction; module InductionB)
open import Once.LinCore.VCode.Arm.Monoid.ImageRun fmt ans bw using (elems)
open import Once.LinCore.VCode.Arm.Monoid.Segment fmt ans bw using (IL; ids)
import Once.LinCore.VCode.Arm.Monoid.Segment
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Walk.Loop
import Once.LinCore.VCode.Arm.Walk.StepRun
import Once.LinCore.VCode.Arm.Walk.Call
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Sim.Words
import Once.LinCore.VCode.Sim.Step.WalkSite

module FN {FS : FrameSemantics} {Γ} (ds : Defs Γ) (f : LTm Γ One One)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (Pv : List (VFun ℕ)) where
  open ProgramW ds f (univ ds f) refl using (U; ncty)
  open Lowering U ncty using (accFn₀; accNamed; module AccWalkCode; svCE; readsF; sinkS; cellOff; consHead)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn; ∅)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; sets-++; sets-miss; sets-last; sets-snoc)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (plainE; BelowE; OpC)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (LSeg)
  open Once.LinCore.VCode.Arm.Monoid.Segment.S fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (heads; vv-lseg)
  open Once.LinCore.VCode.Arm.Walk.Loop.WL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (WalkW; ww-nil; ww-cons)
  open Once.LinCore.VCode.Sim.Words.VRelW fmt ans bw {FS} U wordOf using (VV; vv-len; vbase; vpair)
  open Once.LinCore.VCode.Sim.Step.WalkSite.WS fmt ans bw {FS} ds f ldConst fr wordOf Pv using (WalkFnRun; WalkFnRunB)

  -- a list's cell width, as the code reads it
  wCL : Base → ℕ
  wCL b₁ = cellW (muLay (LIST b₁)) (wsz (LF∙ (LIST b₁) (μt (LIST b₁))))

  -- ★ the owned walk's core run: the site's (`Induction.siteRun`)
  orunF : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E g} {pa : SrcPath}
            {alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b))}
        → ListRead ds′ alg → ∀ e v a n → WalkOut ds′ pa owns alg e v a n
  orunF {ds′ = ds′} {pa = pa} {alg = alg} R e v (mbase h) n =
    Induction.SiteOut.wo (Induction.siteRun ds′ pa alg nilA nilL nilO consA consL consO wy e v h n)
    where open ListRead R

  -- the core's walk, the machine's
  ww-of : ∀ {bx b₁ b} {xs : List ⟦ b₁ ⟧b} {h w : ⟦ b ⟧b} → WalkR bx {b₁} {b} xs h w
        → WalkW (λ x h h′ → Mt (σS (stepSyms x h)) bx (Bt b) (mbase h′)) xs h w
  ww-of wr-nil        = ww-nil
  ww-of (wr-cons s r) = ww-cons s (ww-of r)

  heads-elems : ∀ {b} (v : MV (IL b)) → heads v ≡ map wordOf (elems v)
  heads-elems (mmu i (minl mone))                = refl
  heads-elems (mmu i (minr (mpair (mbase h) t))) = cong (wordOf h ∷_) (heads-elems t)

  private
    ∷-inj : ∀ {A : Set} {a b : A} → a ∷ [] ≡ b ∷ [] → a ≡ b
    ∷-inj refl = refl

    -- the names' arithmetic: each `x + k`
    lift : ∀ a x b → a + (x + b) ≡ x + (a + b)
    lift a x b = trans (sym (Data.Nat.Properties.+-assoc a x b))
                       (trans (cong (_+ b) (Data.Nat.Properties.+-comm a x)) (Data.Nat.Properties.+-assoc x a b))

    dist : ∀ x {a b i j} → a ≡ x + i → b ≡ x + j → ¬ i ≡ j → ¬ a ≡ b
    dist x pa pb ne q = ne (Data.Nat.Properties.+-cancelˡ-≡ x _ _ (trans (sym pa) (trans q pb)))

    less : ∀ x {a b i j} → a ≡ x + i → b ≡ x + j → i < j → a < b
    less x pa pb lt = subst (_< _) (sym pa) (subst (_ <_) (sym pb) (Data.Nat.Properties.+-monoʳ-< x lt))

    x0 : ∀ x → x ≡ x + 0
    x0 x = sym (Data.Nat.Properties.+-identityʳ x)

    t≢f : ∀ {A : Set} → true ≡ false → A
    t≢f ()

    j≢n : ∀ {A : Set} {a : A} → nothing ≡ just a → ∀ {B : Set} → B
    j≢n ()

  -- ★ THE KEY'S CODE FACTS (owned list walk): the cell two words, the step compiled, plain, the head's field at most read
  module Code {b₁ b : Base} (own : Bool) (xN : ℕ) (bx : SV) where
    module AW = AccWalkCode own xN (wCL b₁) 2 (Bt b) (accum nothing 1 (word bx))
    c : ℕ
    c = 3 + AW.acc
    ls : List ℕ
    ls = filterᵇ (λ i → not (AW.has (2 ∷ []) i)) (readsF bx [])
    psA : List ℕ
    psA = upTo xN ++ xN ∷ []

    -- (the names, as `xN + k`)
    pfb : AW.flds + 0 ≡ xN + 3
    pfb = lift 3 xN 0
    pac : AW.acc ≡ xN + 5
    pac = lift 3 xN 2
    pf : suc AW.acc ≡ xN + 6
    pf = lift 4 xN 2
    pl′ : 2 + AW.acc ≡ xN + 7
    pl′ = lift 5 xN 2
    pc : c ≡ xN + 8
    pc = lift 6 xN 2

    en0 : AW.envW 0 ≡ just (AW.flds + 0)
    en0 = refl
    en2 : AW.envW 2 ≡ just AW.acc
    en2 = refl
    bel : BelowE AW.envW c
    bel {0} refl = less xN (lift 3 xN 0) pc (s≤s (s≤s (s≤s (s≤s z≤n))))
    bel {1} refl = less xN (lift 3 xN 1) pc (s≤s (s≤s (s≤s (s≤s (s≤s z≤n)))))
    bel {2} refl = less xN (lift 3 xN 2) pc (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))
    bel {suc (suc (suc k))} q = j≢n q

  -- ★★ THE OWNED WALK'S RUN at its name
  module Owned (lok : LitOK) (oV : OpC)
               (fPa : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                    → findFn Pv (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)) where

    walkFnRun : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E g} {pa : SrcPath}
                  {alg : Tm Γ′ E (LF∙ (LIST b₁) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b))}
                  (p : (bsig (just E) (μt (LIST b₁)) (Fn many g (Bt b) (Bt b)) , kfold {at = pa} ds′ (LIST b₁) alg) ∈ allK U)
                  (R : ListRead ds′ alg) → let open Code {b₁} {b} true (wsz E) (ListRead.bx R) in
                  (w2 : wCL b₁ ≡ 2) {is : List (VIns ℕ)} {v c′ : ℕ}
                  (eqC : svCE (ListRead.bx R) AW.envW c ≡ just (is , v ∷ [] , c′)) (pl : plainE (ListRead.bx R) ≡ true)
                  (ls0 : ∀ {j} → j ∈ ls → j ≡ 0) (in0 : 0 ∈ readsF (ListRead.bx R) [] → 0 ∈ ls)
              → WalkFnRun ds′ pa alg (orunF R) (nameA (idx p))
    walkFnRun {ds′ = ds′} {b₁ = b₁} {b = b} {E = E} {g = g} {pa = pa} {alg = alg} p R w2 {is} {v} {c′} eqC pl ls0 in0
              frm₀ bl₀ cK st₀ e₀ m₀ as r wsE xw .(wordOf h) θ e vl (mbase h) n eg vE vX vbase CL hm =
      CR.callRun frm₀ bl₀ cK st₀ e₀ m₀ as r (wsE ++ xw ∷ wordOf h ∷ []) (elems vl) (map (Once.LinCore.VCode.Sim.Words.VRelW.place fmt ans bw {FS} U wordOf θ) (ids vl))
        eg EX EA (ww-of (Induction.SiteOut.wr SO)) SG CL hm tt
      where
        open ListRead R
        xN = wsz E
        open Code {b₁} {b} true xN bx
        SO = Induction.siteRun ds′ pa alg nilA nilL nilO consA consL consO wy e vl h n
        module SW = Once.LinCore.VCode.Arm.Walk.StepRun.SR fmt ans bw {FS} U ncty wordOf ldConst fr Pv
        stepCode = SW.Word.stepC lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) (nameA (idx p)) (wCL b₁) (cong (λ w → cellOff w 0) w2) 0 [] [] xN AW.flds AW.acc (suc AW.acc) (2 + AW.acc) c
                     {b₁} {b} bx AW.envW is v c′ ls eqC pl en0 en2 bel ls0 in0
                     (dist xN (x0 xN) pfb (λ ())) (dist xN pac pfb (λ ())) (dist xN pf pfb (λ ()))
                     (less xN (x0 xN) pc (s≤s z≤n)) (less xN pf pc (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                     (dist xN (x0 xN) pl′ (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pl′ (λ ()))
                     (dist xN pf (x0 xN) (λ ())) (dist xN pf pl′ (λ ())) (dist xN pf pac (λ ())) (λ _ → ⊤) (λ _ _ → tt)
        q = stepCode , c′
        F₀ = AW.listOwn (nameA 0) psA q
        F = accNamed (idx p) F₀
        STEP : AW.step (word bx) c ≡ just q
        STEP = bind-eq eqC
        ACC : accFn₀ (kfold {at = pa} ds′ (LIST b₁) alg) ≡ just F₀
        ACC = trans (cong (Lowering.accOf U ncty (nameA 0) true xN psA (LIST b₁) (Fn many g (Bt b) (Bt b))) (accum-read {b₁ = b₁} R))
                (trans (cong (λ t → if t then AW.fn (nameA 0) psA else nothing) (cong (2 ≡ᵇ_) w2))
                       (cong (λ m → m >>= λ q′ → just (AW.listOwn (nameA 0) psA q′)) STEP))
        module WCm = Once.LinCore.VCode.Arm.Walk.Call.WC fmt ans bw {FS} U ncty wordOf ldConst fr Pv
        module CR = WCm.Call
                      F (nameA (idx p)) xN AW.acc (suc AW.acc) (2 + AW.acc) stepCode
                      (dist xN (x0 xN) pl′ (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pl′ (λ ()))
                      (dist xN pf (x0 xN) (λ ())) (dist xN pf pl′ (λ ())) (dist xN pac pf (λ ()))
                      wordOf wordOf (λ x h h′ → Mt (σS (stepSyms x h)) bx (Bt b) (mbase h′)) (λ _ → ⊤) (λ _ _ → tt) (wCL b₁)
                      (λ st → SW.Word.stepH lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) (nameA (idx p)) (wCL b₁) (cong (λ w → cellOff w 0) w2) (fr F) (VFun.blocks F) st
                                xN AW.flds AW.acc (suc AW.acc) (2 + AW.acc) c {b₁} {b} bx AW.envW is v c′ ls eqC pl en0 en2 bel ls0 in0
                                (dist xN (x0 xN) pfb (λ ())) (dist xN pac pfb (λ ())) (dist xN pf pfb (λ ()))
                                (less xN (x0 xN) pc (s≤s z≤n)) (less xN pf pc (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s (s≤s z≤n))))))))
                                (dist xN (x0 xN) pl′ (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pl′ (λ ()))
                                (dist xN pf (x0 xN) (λ ())) (dist xN pf pl′ (λ ())) (dist xN pf pac (λ ())) (λ _ → ⊤) (λ _ _ → tt))
                      (fPa p ACC) refl refl
                      (cong (λ o → just (vblock [] (Lowering.seqI U ncty stepCode
                                 (vmov (2 + AW.acc) xN ⨾ vld xN xN o ⨾ brt xN 2 [] 1 []))))
                            (cong (λ w → cellOff w 1) w2))
                      refl refl
        -- the parameters' words: the view's, then the node's and the accumulator's
        WS3 = sets-++ ∅ (upTo xN) (xN ∷ AW.acc ∷ []) wsE (xw ∷ wordOf h ∷ []) (trans (Data.List.Properties.length-upTo xN) (sym (vv-len vE)))
        PS : (psA ++ AW.acc ∷ []) ≡ upTo xN ++ xN ∷ AW.acc ∷ []
        PS = Data.List.Properties.++-assoc (upTo xN) (xN ∷ []) (AW.acc ∷ [])
        e₁ = sets ∅ (upTo xN) wsE
        SETS : sets ∅ (psA ++ AW.acc ∷ []) (wsE ++ xw ∷ wordOf h ∷ []) ≡ set (set e₁ xN xw) AW.acc (wordOf h)
        SETS = trans (cong (λ qs → sets ∅ qs (wsE ++ xw ∷ wordOf h ∷ [])) PS) WS3
        EX = trans (cong (λ en → en xN) SETS)
                   (trans (set-miss (set e₁ xN xw) AW.acc (wordOf h) xN (dist xN (x0 xN) pac (λ ()))) (set-hit e₁ xN xw))
        EA = trans (cong (λ en → en AW.acc) SETS) (set-hit (set e₁ xN xw) AW.acc (wordOf h))
        LS = vv-lseg vX
        isL = map (Once.LinCore.VCode.Sim.Words.VRelW.place fmt ans bw {FS} U wordOf θ) (ids vl)
        rdm = LocState.heapMem (Mem.loc m₀)
        SG = subst (λ hs → LSeg rdm xw hs isL) (heads-elems vl)
               (subst (λ y → LSeg rdm y (heads vl) isL) (sym (∷-inj (proj₁ (proj₂ LS)))) (proj₂ (proj₂ LS)))

  -- ★ the lent walk's core run: the site's (`InductionB.siteRunB`)
  orunB : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E g} {pa : SrcPath} {p : lentOn ≡ true}
            {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (shapeF (LIST b₁)) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b))}
        → ListRead ds′ alg → ∀ ev v a n → WalkOut ds′ pa (borrows p) alg ev v a n
  orunB {ds′ = ds′} {pa = pa} {p = p} {alg = alg} R (mpair vl e) mone (mbase h) n =
    InductionB.SiteOutB.wo (InductionB.siteRunB ds′ pa {p} alg nilA nilL nilO consA consL consO wy e vl h n)
    where open ListRead R

  -- ★★ THE LENT WALK'S RUN at its name
  module Lent (lok : LitOK) (oV : OpC)
              (fPa : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) {g} → accFn₀ κ ≡ just g
                   → findFn Pv (e-fn (nameA (idx p))) ≡ just (accNamed (idx p) g)) where

    walkFnRunB : ∀ {Γ′} {ds′ : Defs Γ′} {b₁ b E g} {pa : SrcPath} {p : lentOn ≡ true}
                   {alg : Tm Γ′ (LF∙ (LIST b₁) (μt (LIST b₁)) ⊗t E) (LF∙ (shapeF (LIST b₁)) (Fn many g (Bt b) (Bt b))) (Fn many g (Bt b) (Bt b))}
                   (q : (bsig (just (μt (LIST b₁) ⊗t E)) One (Fn many g (Bt b) (Bt b)) , kbfold {at = pa} ds′ (LIST b₁) p alg) ∈ allK U)
                   (R : ListRead ds′ alg) → let open Code {b₁} {b} false (wsz E) (ListRead.bx R) in
                   (w2 : wCL b₁ ≡ 2) {is : List (VIns ℕ)} {v c′ : ℕ}
                   (eqC : svCE (ListRead.bx R) AW.envW c ≡ just (is , v ∷ [] , c′)) (pl : plainE (ListRead.bx R) ≡ true)
                   (ls0 : ∀ {j} → j ∈ ls → j ≡ 0) (in0 : 0 ∈ readsF (ListRead.bx R) [] → 0 ∈ ls)
               → WalkFnRunB ds′ pa p alg (orunB R) (nameA (idx q))
    walkFnRunB {ds′ = ds′} {b₁ = b₁} {b = b} {E = E} {g = g} {pa = pa} {p = p} {alg = alg} q R w2 {is} {v} {c′} eqC pl ls0 in0
               frm₀ bl₀ cK st₀ e₀ m₀ as r .(wl ++ we) .(wordOf h) θ (mpair vl e) (mbase h) n eg (vpair {wa = wl} {we} vL vE) vbase hm =
      CR.callRunB frm₀ bl₀ cK st₀ e₀ m₀ as r ((wl ++ we) ++ wordOf h ∷ []) (elems vl) isL eg EX EA (ww-of (InductionB.SiteOutB.wr SO)) SG hm tt
      where
        open ListRead R
        xN = wsz E
        open Code {b₁} {b} false xN bx
        SO = InductionB.siteRunB ds′ pa {p} alg nilA nilL nilO consA consL consO wy e vl h n
        pt : suc xN ≡ xN + 1
        pt = sym (Data.Nat.Properties.+-comm xN 1)
        pm : 2 + xN ≡ xN + 2
        pm = sym (Data.Nat.Properties.+-comm xN 2)
        module SW = Once.LinCore.VCode.Arm.Walk.StepRun.SR fmt ans bw {FS} U ncty wordOf ldConst fr Pv
        stepCode = SW.Word.stepC lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) (nameA (idx q)) (wCL b₁) (cong (λ w → cellOff w 0) w2) 0 [] [] xN AW.flds AW.acc (suc xN) (2 + xN) c
                     {b₁} {b} bx AW.envW is v c′ ls eqC pl en0 en2 bel ls0 in0
                     (dist xN (x0 xN) pfb (λ ())) (dist xN pac pfb (λ ())) (dist xN pt pfb (λ ()))
                     (less xN (x0 xN) pc (s≤s z≤n)) (less xN pt pc (s≤s (s≤s z≤n)))
                     (dist xN (x0 xN) pm (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pm (λ ()))
                     (dist xN pt (x0 xN) (λ ())) (dist xN pt pm (λ ())) (dist xN pt pac (λ ())) (λ _ → ⊤) (λ _ _ → tt)
        qq = stepCode , c′
        F₀ = AW.listLent (nameA 0) (xN ∷ upTo xN) qq
        F = accNamed (idx q) F₀
        STEP : AW.step (word bx) c ≡ just qq
        STEP = bind-eq eqC
        ACC : accFn₀ (kbfold {at = pa} ds′ (LIST b₁) p alg) ≡ just F₀
        ACC = trans (cong (Lowering.accOf U ncty (nameA 0) false xN (xN ∷ upTo xN) (LIST b₁) (Fn many g (Bt b) (Bt b))) (accum-read {b₁ = b₁} R))
                (trans (cong (λ t → if t then AW.fn (nameA 0) (xN ∷ upTo xN) else nothing) (cong (2 ≡ᵇ_) w2))
                       (cong (λ m → m >>= λ q′ → just (AW.listLent (nameA 0) (xN ∷ upTo xN) q′)) STEP))
        module WCm = Once.LinCore.VCode.Arm.Walk.Call.WC fmt ans bw {FS} U ncty wordOf ldConst fr Pv
        module CR = WCm.CallB
                      F (nameA (idx q)) xN AW.acc (suc xN) (2 + xN) stepCode
                      (dist xN (x0 xN) pm (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pm (λ ()))
                      (dist xN pt (x0 xN) (λ ())) (dist xN pt pm (λ ())) (dist xN pac pt (λ ()))
                      wordOf wordOf (λ x h h′ → Mt (σS (stepSyms x h)) bx (Bt b) (mbase h′)) (λ _ → ⊤) (λ _ _ → tt)
                      (λ st → SW.Word.stepH lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) (nameA (idx q)) (wCL b₁) (cong (λ w → cellOff w 0) w2) (fr F) (VFun.blocks F) st
                                xN AW.flds AW.acc (suc xN) (2 + xN) c {b₁} {b} bx AW.envW is v c′ ls eqC pl en0 en2 bel ls0 in0
                                (dist xN (x0 xN) pfb (λ ())) (dist xN pac pfb (λ ())) (dist xN pt pfb (λ ()))
                                (less xN (x0 xN) pc (s≤s z≤n)) (less xN pt pc (s≤s (s≤s z≤n)))
                                (dist xN (x0 xN) pm (λ ())) (dist xN pac (x0 xN) (λ ())) (dist xN pac pm (λ ()))
                                (dist xN pt (x0 xN) (λ ())) (dist xN pt pm (λ ())) (dist xN pt pac (λ ())) (λ _ → ⊤) (λ _ _ → tt))
                      (fPa q ACC) refl
                      (cong (λ o → just (vblock [] (Lowering.seqI U ncty stepCode (vld (suc xN) xN o ⨾ vmov xN (suc xN) ⨾ brt xN 1 [] 0 []))))
                            (cong (λ w → cellOff w 1) w2))
                      refl
        isL = map (Once.LinCore.VCode.Sim.Words.VRelW.place fmt ans bw {FS} U wordOf θ) (ids vl)
        rdm = LocState.heapMem (Mem.loc m₀)
        LS = vv-lseg vL
        xw = proj₁ LS
        WL : wl ≡ xw ∷ []
        WL = proj₁ (proj₂ LS)
        SG = subst (λ hs → LSeg rdm xw hs isL) (heads-elems vl) (proj₂ (proj₂ LS))
        -- the parameters' words: the node's, the view's, then the accumulator's
        prm = (xN ∷ upTo xN) ++ AW.acc ∷ []
        LEN : length (xN ∷ upTo xN) ≡ length (xw ∷ we)
        LEN = cong suc (trans (Data.List.Properties.length-upTo xN) (sym (vv-len vE)))
        WSq : (wl ++ we) ++ wordOf h ∷ [] ≡ (xw ∷ we) ++ wordOf h ∷ []
        WSq = cong (λ z → (z ++ we) ++ wordOf h ∷ []) WL
        EA = trans (cong (λ ws → sets ∅ prm ws AW.acc) WSq) (sets-last ∅ (xN ∷ upTo xN) (xw ∷ we) AW.acc (wordOf h) LEN)
        UP : All (λ d → ¬ xN ≡ d) (upTo xN)
        UP = Data.List.Relation.Unary.All.map (λ lt e′ → Data.Nat.Properties.<-irrefl (sym e′) lt) (Data.List.Relation.Unary.All.Properties.all-upTo xN)
        EX = trans (cong (λ ws → sets ∅ prm ws xN) WSq)
               (trans (cong (λ en → en xN) (sets-snoc ∅ (xN ∷ upTo xN) (xw ∷ we) AW.acc (wordOf h) LEN))
                 (trans (set-miss (sets ∅ (xN ∷ upTo xN) (xw ∷ we)) AW.acc (wordOf h) xN (dist xN (x0 xN) pac (λ ())))
                   (trans (sets-miss (set ∅ xN xw) (upTo xN) we xN UP) (set-hit ∅ xN xw))))
