-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2Pick — plan 0.159, the other tree walks, height B, H3: ★ A PICKED ANSWER'S
-- END. A pick's node function (`Lower.lastBy pick`: `lastP` over `joinP`/`sidesP`) ends block 5 in a branch on the
-- test's word (`brtOn 1 rn₁`) to two more blocks, each one side's words then their `ret` (`sideW`). From block 5:
-- the test's words (`Sunk`'s `wordsRun` over the last cuts, as `Body2J1.RetP`), the branch on its tag (`inl`: block
-- 6, `inr`: block 7), the side's words over the same held and joined names (`WordsAfter.wpre-after`) to its `ret`.
-- The node function's other blocks are tree-general's (`Body2*` at the answer form `pick`, H2).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
import Data.Unit
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Body2Pick (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LTy; _⊕t_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; minl; minr)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; VCode; ret; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; Syms)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Answer)
open import Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.Body2
import Once.LinCore.VCode.Arm.Recursion.Body2J1
import Once.LinCore.VCode.Arm.Recursion.Join
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.SunkWords
import Once.LinCore.VCode.Arm.Recursion.WordsAfter

module B2P {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; VW; vinl; vinr)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS; stepsS; jumpS; Susp)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE; gets-inv)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (brt-step; jump-eq)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-step; tr-+; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (VWs; RO; module RO; ro-trans)
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (JoinV; module JoinV)

  private
    hd : List W → W → W
    hd []      d = d
    hd (w ∷ _) d = w

    -- (a test's word is its tag: `inl` 0, `inr` 1)
    hd-l : ∀ {rd A B} {a : MV A} {ws w} → VW rd (minl {B = B} a) ws → ws ≡ w ∷ [] → w ≡ SV-Tag 0
    hd-l (vinl p e) q = cong (λ ws → hd ws (SV-Tag 0)) (sym q)

    hd-r : ∀ {rd A B} {b : MV B} {ws w} → VW rd (minr {A = A} b) ws → ws ≡ w ∷ [] → w ≡ SV-Tag 1
    hd-r (vinr p e) q = cong (λ ws → hd ws (SV-Tag 1)) (sym q)

    tag-l : ∀ {C D} {u : MV C} {ws} → VWs (((C ⊕t D) , minl {B = D} u) ∷ []) ws → Σ W λ w → (ws ≡ w ∷ []) × (w ≡ SV-Tag 0)
    tag-l (q VWs.∷ VWs.[]) = _ , refl , hd-l (q {λ _ → nothing}) refl

    tag-r : ∀ {C D} {u : MV D} {ws} → VWs (((C ⊕t D) , minr {A = C} u) ∷ []) ws → Σ W λ w → (ws ≡ w ∷ []) × (w ≡ SV-Tag 1)
    tag-r (q VWs.∷ VWs.[]) = _ , refl , hd-r (q {λ _ → nothing}) refl

    get-hd : ∀ (e : Env) r rs {w} → gets e (r ∷ rs) ≡ just (w ∷ []) → e r ≡ just w
    get-hd e r rs {w} q =
      let (w′ , ws′ , er , _ , eq) = gets-inv e r rs q in
      trans er (cong just (sym (cong (λ l → hd l w′) eq)))

  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes Answer.pick lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (wC)
    open Lowering U ncty using (seqI)

    -- ★ a pick's node function at its joins `j₀ j₁`, its two sides' words `isA rsA`, `isB rsB` (block 5's end and the
    -- blocks after it, `NodeCode.NCG.sidesT`)
    module _ (j₀ j₁ : N2.J) (isA : List (VIns ℕ)) (rsA : List ℕ) (isB : List (VIns ℕ)) (rsB : List ℕ) (frB : ℕ) (cut1 : List SV × List SV) (e₁ : N2.J₁ cut1 j₀ ≡ just j₁) where
      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))
      rn₁ : List ℕ
      rn₁ = proj₁ (proj₂ (proj₂ (proj₂ j₁)))
      fr₂ : ℕ
      fr₂ = proj₂ (proj₂ (proj₂ (proj₂ j₁)))

      t : N2.T
      t = TR.brtOn 1 rn₁ , seqI isA (ret rsA) ∷ seqI isB (ret rsB) ∷ [] , frB

      open C.At j₀ j₁ t cut1 using (frF; blF; bodyAt)
      open Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes Answer.pick lok
             (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ using (V; t1)

      frn : ℕ
      frn = JNM.JoinV.frn V

      -- (the branch on the test's word: block 6 at `inl`'s tag, block 7 at `inr`'s)
      brt-l : ∀ stF rs (e : Env) m {w} → gets e rs ≡ just (w ∷ []) → w ≡ SV-Tag 0 → LocState.halted (Mem.loc m) ≡ false
            → stepS Pv (vstate frF blF (TR.brtOn 1 rs) e m stF) ≡ jumpS (vstate frF blF (TR.brtOn 1 rs) e m stF) 6 []
      brt-l stF [] e m () wt h
      brt-l stF (r ∷ rs) e m q refl h =
        brt-step frF blF stF r 6 [] 7 [] e m (get-hd e r rs q) refl h

      brt-r : ∀ stF rs (e : Env) m {w} → gets e rs ≡ just (w ∷ []) → w ≡ SV-Tag 1 → LocState.halted (Mem.loc m) ≡ false
            → stepS Pv (vstate frF blF (TR.brtOn 1 rs) e m stF) ≡ jumpS (vstate frF blF (TR.brtOn 1 rs) e m stF) 7 []
      brt-r stF [] e m () wt h
      brt-r stF (r ∷ rs) e m q refl h =
        brt-step frF blF stF r 6 [] 7 [] e m (get-hd e r rs q) refl h

      module PickP (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
        module SLM = Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv
        module SWM = Once.LinCore.VCode.Arm.Recursion.SunkWords.SW fmt ans bw {FS} U ncty wordOf ldConst fr Pv
        module Wd = SWM.Words own x wC 1 (i ∷ l ∷ []) g nils nodes TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss (rn₀ ++ t1) Rd
        module WAm = Once.LinCore.VCode.Arm.Recursion.WordsAfter.WA fmt ans bw {FS} U ncty wordOf ldConst fr Pv own x wC 1 (i ∷ l ∷ []) g nils nodes
                       TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss (rn₀ ++ t1) Rd

        -- ★ the picked side's answer at its `ret`
        record PickOut (stF : List Susp) (e : Env) (m : Mem) (av : Σ LTy MV) : Set where
          field
            N    : ℕ
            e′   : Env
            m′   : Mem
            rs   : List ℕ
            run  : stepsS Pv N (vstate frF blF (bodyAt 5) e m stF) ≡ vstate frF blF (ret rs) e′ m′ stF
            tr   : Tr N (vstate frF blF (bodyAt 5) e m stF)
            ws   : List W
            get  : gets e′ rs ≡ just ws
            vals : VWs (av ∷ []) ws
            ro   : RO m m′

        -- (a branch has no residue, whatever its test's names)
        res-b : ∀ rs (e : Env) m stF → Once.LinCore.VCode.Trace.Residue.VR.VResR fmt {FS} ldConst fr Pv (vstate frF blF (TR.brtOn 1 rs) e m stF)
        res-b []       e m stF _ = Data.Unit.tt
        res-b (r ∷ rs) e m stF _ = Data.Unit.tt

        -- ★ from block 5 through the branch to a side's `ret`: the test's words, the branch, the side's words
        -- (`k` the side's block, `is rs′` its words, `fs` their first fresh name, `bt` the branch's step there)
        sideRun : ∀ stF avc av (e : Env) m (P : Wd.WPre e m frn [])
                → Mts ss (proj₁ cut1) (avc ∷ []) → All (λ e → plainE e ≡ true) (proj₁ cut1)
                → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (proj₁ cut1)
                → ∀ (s : SV) (is : List (VIns ℕ)) (rs′ : List ℕ) (fs : ℕ) {fs′}
                → (O : Wd.WOut frF blF (TR.brtOn 1 rn₁) stF e m frn (avc ∷ []) (proj₁ (proj₂ (proj₂ j₁))) rn₁ fr₂ (Wd.haveOf [] (proj₁ cut1)))
                → stepS Pv (vstate frF blF (TR.brtOn 1 rn₁) (Wd.WOut.e′ O) (Wd.WOut.m′ O) stF) ≡ vstate frF blF (seqI is (ret rs′)) (Wd.WOut.e′ O) (Wd.WOut.m′ O) stF
                → stepsS Pv (Wd.WOut.N O) (vstate frF blF (bodyAt 5) e m stF) ≡ vstate frF blF (TR.brtOn 1 rn₁) (Wd.WOut.e′ O) (Wd.WOut.m′ O) stF
                → fr₂ ≤ fs
                → TR.words TR.sym (rn₀ ++ t1) [] (s ∷ []) fs ≡ just (is , rs′ , fs′)
                → Mts ss (s ∷ []) (av ∷ []) → All (λ e → plainE e ≡ true) (s ∷ [])
                → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (s ∷ [])
                → PickOut stF e m av
        sideRun stF avc av e m P ds pes res s is rs′ fs {fs′} O bt r5 le eS dS pS rS = record
          { N = Wd.WOut.N O + suc (Wd.WOut.N Wa) ; e′ = Wd.WOut.e′ Wa ; m′ = Wd.WOut.m′ Wa ; rs = rs′
          ; run = trans (steps-+ (Wd.WOut.N O) (suc (Wd.WOut.N Wa)) σ5)
                    (trans (cong (stepsS Pv (suc (Wd.WOut.N Wa))) r5) (trans (cong (stepsS Pv (Wd.WOut.N Wa)) bt) (Wd.WOut.run Wa)))
          ; tr = tr-+ {Wd.WOut.N O} {suc (Wd.WOut.N Wa)} {σ5} (Wd.WOut.tr O)
                   (subst (Tr (suc (Wd.WOut.N Wa))) (sym r5)
                     (tr-step {Wd.WOut.N Wa} (res-b rn₁ (Wd.WOut.e′ O) (Wd.WOut.m′ O) stF) (subst (Tr (Wd.WOut.N Wa)) (sym bt) (Wd.WOut.tr Wa))))
          ; ws = Wd.WOut.ws Wa ; get = Wd.wout-gets Wa ; vals = Wd.WOut.vals Wa ; ro = ro-trans (Wd.WOut.ro O) (Wd.WOut.ro Wa) }
          where
            σ5 = vstate frF blF (bodyAt 5) e m stF
            Wa = Wd.wordsRun [] (s ∷ []) (av ∷ []) fs dS pS rS eS
                   (WAm.wpre-none (WAm.wpre-after P O le)) frF blF (ret rs′) stF

        -- (block 5's words, the test's: `Body2J1.RetP.retRun`'s run, its output kept)
        testRun : ∀ stF avc (e : Env) m → Wd.WPre e m frn []
                → Mts ss (proj₁ cut1) (avc ∷ []) → All (λ e → plainE e ≡ true) (proj₁ cut1)
                → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (proj₁ cut1)
                → Wd.WOut frF blF (TR.brtOn 1 rn₁) stF e m frn (avc ∷ []) (proj₁ (proj₂ (proj₂ j₁))) rn₁ fr₂ (Wd.haveOf [] (proj₁ cut1))
        testRun stF avc e m P ds pes res = Wd.wordsRun [] (proj₁ cut1) (avc ∷ []) frn ds pes res (JNM.JoinV.eR V) P frF blF (TR.brtOn 1 rn₁) stF

        hlt5 : ∀ {stF avc e m} (P : Wd.WPre e m frn []) (O : Wd.WOut frF blF (TR.brtOn 1 rn₁) stF e m frn (avc ∷ []) (proj₁ (proj₂ (proj₂ j₁))) rn₁ fr₂ (Wd.haveOf [] (proj₁ cut1)))
             → LocState.halted (Mem.loc (Wd.WOut.m′ O)) ≡ false
        hlt5 P O = trans (cong LocState.halted (RO.rl (Wd.WOut.ro O))) (Wd.WPre.hlt P)

        -- ★ the test `inl`: side A (block 6)
        pickL : ∀ stF {C D} (u : MV C) av (e : Env) m → Wd.WPre e m frn []
              → Mts ss (proj₁ cut1) (((C ⊕t D) , minl {B = D} u) ∷ []) → All (λ e → plainE e ≡ true) (proj₁ cut1)
              → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (proj₁ cut1)
              → ∀ (a : SV) {frA} → TR.words TR.sym (rn₀ ++ t1) [] (a ∷ []) (suc fr₂) ≡ just (isA , rsA , frA)
              → Mts ss (a ∷ []) (av ∷ []) → All (λ e → plainE e ≡ true) (a ∷ [])
              → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (a ∷ [])
              → PickOut stF e m av
        pickL stF {C} {D} u av e m P ds pes res a eA dA pA rA =
          sideRun stF _ av e m P ds pes res a isA rsA (suc fr₂) O
            (trans (brt-l stF rn₁ (Wd.WOut.e′ O) (Wd.WOut.m′ O) (trans (Wd.wout-gets O) (cong just (proj₁ (proj₂ TG)))) (proj₂ (proj₂ TG)) (hlt5 P O))
                   (jump-eq (vstate frF blF (TR.brtOn 1 rn₁) (Wd.WOut.e′ O) (Wd.WOut.m′ O) stF) 6 [] refl refl))
            (Wd.WOut.run O) (Data.Nat.Properties.n≤1+n fr₂) eA dA pA rA
          where
            O = testRun stF _ e m P ds pes res
            TG = tag-l (Wd.WOut.vals O)

        -- ★ the test `inr`: side B (block 7), its words from past side A's (`frA`)
        pickR : ∀ stF {C D} (u : MV D) av (e : Env) m → Wd.WPre e m frn []
              → Mts ss (proj₁ cut1) (((C ⊕t D) , minr {A = C} u) ∷ []) → All (λ e → plainE e ≡ true) (proj₁ cut1)
              → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (proj₁ cut1)
              → ∀ (b : SV) frA → fr₂ ≤ frA → TR.words TR.sym (rn₀ ++ t1) [] (b ∷ []) frA ≡ just (isB , rsB , frB)
              → Mts ss (b ∷ []) (av ∷ []) → All (λ e → plainE e ≡ true) (b ∷ [])
              → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (b ∷ [])
              → PickOut stF e m av
        pickR stF {C} {D} u av e m P ds pes res b frA le eB dB pB rB =
          sideRun stF _ av e m P ds pes res b isB rsB frA O
            (trans (brt-r stF rn₁ (Wd.WOut.e′ O) (Wd.WOut.m′ O) (trans (Wd.wout-gets O) (cong just (proj₁ (proj₂ TG)))) (proj₂ (proj₂ TG)) (hlt5 P O))
                   (jump-eq (vstate frF blF (TR.brtOn 1 rn₁) (Wd.WOut.e′ O) (Wd.WOut.m′ O) stF) 7 [] refl refl))
            (Wd.WOut.run O) le eB dB pB rB
          where
            O = testRun stF _ e m P ds pes res
            TG = tag-r (Wd.WOut.vals O)
