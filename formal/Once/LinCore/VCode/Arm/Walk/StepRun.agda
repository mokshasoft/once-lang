-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Walk.StepRun — plan 0.159 arm 3 (foldl) B: ★ THE WALK'S WORD STEP ON THE MACHINE
-- (`Lowering.AccWalkCode.step (word e)`): the expression's code with the node's field loads sunk (`Lowering.sinkS`, the
-- tree recursion's), then `vmov acc v`, runs by `Arm.Recursion.Sunk.xrunS` at the step's symbols (`stepSyms`: the head
-- `0`, a field of the cell, and the accumulator `2`, in `acc`): the next accumulator's word in `acc`, the node and the
-- first cell kept, only registers changed: the walk loop's step (`Arm.Walk.Loop.WL.Walk.StepH`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Empty using (⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Relation.Nullary.Negation.Core using (¬_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Bool.Base using (true)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (StoredValue; AbstractInstr; LocState; module LocState)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Walk.StepRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.List.Membership.Propositional using (_∈_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Syntax fmt using (Bt)
open import Once.LinCore.Core.Values fmt bw using (Id; MV; mbase)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; vld; vmov; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (cellLink; module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (σS)
open import Once.LinCore.VCode.Arm.Walk.CoreRun fmt ans bw using (stepSyms)
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Walk.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue

module SR {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (P : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; vbase; cellLoc; cellPtr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-miss; set-hit)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (LitOK)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr P using (Kept; mov-step; step+)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr P using (plainE; BelowE; seqI-++; gets-inv; OpC)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Ld; ro-kept; ro-hlt)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr P using (Tr; tr-+)
  open Once.LinCore.VCode.Arm.Walk.Loop.WL fmt ans bw {FS} U ncty wordOf ldConst fr P using (module Walk; tr-then; steps-then)
  open Lowering U ncty using (consHead; cellOff; seqI; sinkS; svCE; readsF)

  -- a base value's words: its word
  vw-base : ∀ {rd b} {h : ⟦ b ⟧b} {ws} → VW rd (mbase h) ws → ws ≡ wordOf h ∷ []
  vw-base vbase = refl

  just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  -- `ls` the fields the step loads (the head's at most), `en` the symbols' names: the head's field, the accumulator's
  module Word (lok : LitOK) (oV : OpC) (g : CanonicalName) (wC : ℕ) (off0 : cellOff wC 0 ≡ consHead)
              (frm : ℕ) (bl : List (VBlock ℕ)) (st : List Susp) (xN fb acc f l c : ℕ)
              {b₁ b : Base} (bx : SV) (en : ℕ → Maybe ℕ) (is : List (VIns ℕ)) (v c′ : ℕ) (ls : List ℕ)
              (eqC : svCE bx en c ≡ just (is , v ∷ [] , c′)) (pl : plainE bx ≡ true)
              (en0 : en 0 ≡ just (fb + 0)) (en2 : en 2 ≡ just acc) (bel : BelowE en c)
              (ls0 : ∀ {j} → j ∈ ls → j ≡ 0) (in0 : 0 ∈ readsF bx [] → 0 ∈ ls)
              (xnf : ¬ xN ≡ fb + 0) (anf : ¬ acc ≡ fb + 0) (fnf : ¬ f ≡ fb + 0) (xlt : xN < c) (flt : f < c)
              (dxl : ¬ xN ≡ l) (dax : ¬ acc ≡ xN) (dal : ¬ acc ≡ l) (dfx : ¬ f ≡ xN) (dfl : ¬ f ≡ l) (dfa : ¬ f ≡ acc)
              (Inv : Mem → Set) (inv-kept : ∀ {m m′} → Kept m m′ → Inv m → Inv m′) where

    stepC : List (VIns ℕ)
    stepC = sinkS (map (λ j → vld (fb + j) xN (cellOff wC j)) ls) is ++ vmov acc v ∷ []

    StepR : ⟦ b₁ ⟧b → ⟦ b ⟧b → ⟦ b ⟧b → Set
    StepR x h h′ = Mt (σS (stepSyms x h)) bx (Bt b) (mbase h′)

    open Walk frm bl st xN acc f l stepC dxl dax dal dfx dfl {⟦ b₁ ⟧b} {⟦ b ⟧b} wordOf wordOf StepR Inv inv-kept using (StepH; StepOut)

    FA : List ℕ
    FA = 0 ∷ []

    p0fa : ∀ {j} → j ∈ ls → j ∈ FA
    p0fa jm = subst (_∈ FA) (sym (ls0 jm)) (here refl)

    -- (a name other than the head's field is no field's)
    nf0 : ∀ {n} → ¬ n ≡ fb + 0 → ∀ {j} → j ∈ FA → ¬ n ≡ fb + j
    nf0 ne (here refl) = ne

    -- ★ THE STEP
    stepH : StepH
    stepH {x} {h} {h′} sr e₀ m i nx k ex ea hh hn hm iv = record
      { N = XS.N O + 1 ; e′ = e″ ; m′ = XS.m′ O
      ; run = trans (cong (λ cd → stepsS P (XS.N O + 1) (vstate frm bl cd e₀ m st)) CD)
                (steps-then (XS.N O) 1 σ₀′ σ₁ _ (XS.run O) (step+ 0 σ₁ _ M refl))
      ; acc-e = set-hit (XS.e′ O) acc (wordOf h′)
      ; x-e = trans (set-miss (XS.e′ O) acc _ xN (λ q → dax (sym q))) (XS.keep O xN xlt (nf0 xnf))
      ; f-e = trans (set-miss (XS.e′ O) acc _ f dfa) (XS.keep O f flt (nf0 fnf))
      ; kpt = ro-kept (XS.ro O) hm
      ; tr = subst (λ cd → Tr (XS.N O + 1) (vstate frm bl cd e₀ m st)) (sym CD)
               (tr-+ (XS.tr O) (subst (Tr 1) (sym (XS.run O)) (tr-then M (λ _ → tt) (λ _ ()))))
      }
      where
        fw : ℕ → W
        fw _ = wordOf x
        module LD = Ld true xN wC 0 [] g [] [] fb i fw using (rf-vars; module Fields)
        module FD = LD.Fields FA ls p0fa using (module XR)
        module X = FD.XR lok (λ {s} {x′} {y₀} → oV {s} {x′} {y₀}) (stepSyms x h) en (λ k′ → k′ ∈ readsF bx []) using (EnvP; Pre; XS; xrunS; module XS)
        open X using (XS; module XS)
        envp : X.EnvP e₀
        envp rk (here refl) ek = inj₂ (0 , just-inj (trans (sym ek) en0) , in0 rk , refl)
        envp rk (there (here refl)) ek = inj₁ (subst (λ n′ → e₀ n′ ≡ just (wordOf h)) eqn ea , λ jm q → anf (trans eqn (nf-eq jm q)))
          where
            eqn = just-inj (trans (sym en2) ek)
            nf-eq : ∀ {j n′} → j ∈ FA → n′ ≡ fb + j → n′ ≡ fb + 0
            nf-eq (here refl) q = q
        envp rk (there (there ())) ek
        pre : X.Pre e₀ m c ls
        pre = record
          { envp = envp ; bel = bel
          ; fbb = λ { (here refl) → bel en0 }
          ; ldok = λ jp nj → ⊥-elim (nj jp)
          ; lsP = Data.List.Relation.Unary.All.tabulate (λ jm → jm)
          ; ptr = ex ; xnf = nf0 xnf ; xlt = xlt
          ; cw = λ {j} jm → subst (λ o → LocState.heapMem (Mem.loc m) (cellLoc i (cellOff wC o)) ≡ just (wordOf x)) (sym (ls0 jm))
                              (subst (λ o → LocState.heapMem (Mem.loc m) (cellLoc i o) ≡ just (wordOf x)) (sym off0) hh)
          ; hlt = hm }
        O = X.xrunS sr c eqC pl (LD.rf-vars bx []) pre frm bl (vmov acc v ⨾ k) st
        G = gets-inv (XS.e′ O) v [] (XS.get O)
        ev : XS.e′ O v ≡ just (wordOf h′)
        ev = trans (proj₁ (proj₂ (proj₂ G))) (cong just (hd-eq (trans (sym (proj₂ (proj₂ (proj₂ (proj₂ G))))) (vw-base (XS.val O {λ _ → nothing})))))
          where
            hd-eq : ∀ {a a′ : W} {as as′} → a ∷ as ≡ a′ ∷ as′ → a ≡ a′
            hd-eq refl = refl
        e″ = set (XS.e′ O) acc (wordOf h′)
        σ₀′ = vstate frm bl (seqI (sinkS (map (λ j → vld (fb + j) xN (cellOff wC j)) ls) is) (vmov acc v ⨾ k)) e₀ m st
        σ₁ = vstate frm bl (vmov acc v ⨾ k) (XS.e′ O) (XS.m′ O) st
        M : stepS P σ₁ ≡ vstate frm bl k e″ (XS.m′ O) st
        M = mov-step frm bl k st acc v (XS.e′ O) (XS.m′ O) ev (trans (ro-hlt (XS.ro O)) hm)
        CD : seqI stepC k ≡ seqI (sinkS (map (λ j → vld (fb + j) xN (cellOff wC j)) ls) is) (vmov acc v ⨾ k)
        CD = seqI-++ (sinkS (map (λ j → vld (fb + j) xN (cellOff wC j)) ls) is) (vmov acc v ∷ []) k
