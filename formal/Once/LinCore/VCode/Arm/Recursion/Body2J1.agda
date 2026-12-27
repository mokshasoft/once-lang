-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2J1 — plan 0.159 arm 2 B (R4c): ★ CHILD 1'S JOIN in the two-child body
-- (`Body2`), as child 0's (`Body2J0`): its nil path (`nilRun1`, block 4 to 5), the call path's jump into the join
-- (`toJoin1`), and the call path after the call (`afterCall1`: the cuts' words over the popped held names, to the
-- join). The held names: `rn₀` on the nil path, their fresh copies `fs₁` on the call's.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Body2J1 (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; wsz; serial)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; _⨾_; vld; brt; vroom; jmp; ret; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW; ordW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering; muLay; lay-null; lay-cell; cellW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (BH; Mts)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms)
open import Once.LinCore.VCode.Arm.Recursion.Moves fmt ans bw using (movOK)
open import Data.List.Relation.Unary.All using (All)
open import Relation.Nullary using (¬_)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Answer)
open import Once.LinCore.VCode.Arm.Recursion.NodeCode fmt bw using (module NC)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.BodyBase
import Once.LinCore.VCode.Arm.Recursion.Slots
import Once.LinCore.VCode.Arm.Recursion.Sunk
import Once.LinCore.VCode.Arm.Recursion.SunkWords
import Once.LinCore.VCode.Arm.Recursion.Join
import Once.LinCore.VCode.Arm.Recursion.Expr
import Once.LinCore.VCode.Arm.Recursion.ChildCall
import Once.LinCore.VCode.Arm.Recursion.FoldFun
import Data.Bool.Base
import Data.List.Properties
import Data.List.Base
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.Any
import Once.LinCore.VCode.Sim.Names
import Data.Maybe.Base
import Data.Unit
open import Once.CCC.Machine.Flat using (module FlatMachine)

import Once.LinCore.VCode.Arm.Recursion.Body2
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI; module FoldI)

module B2J1 {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open VRelW {FS} U wordOf using (VV; Rd; θR; hpR; alR; LiveB; place; vcons; vnil; vmuC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ld-step; ldM; LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE; BelowE)
  module SLM = Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  module SWM = Once.LinCore.VCode.Arm.Recursion.SunkWords.SW fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  open SLM using (RO; VWs; ro-kept; ro-hlt; ro-trans; ro-ld)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; serials; brt-step; jump-eq; jmp-step; mov-step; step+; freed-nil)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; VResR; tr-0; tr-step; tr-+; tr-1; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (SK; cur; sk-trans; GAtS)
  open Once.LinCore.VCode.Arm.Recursion.BodyBase.BB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (room-step; freed-trans)


  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (tl : Answer) (lok : LitOK) (oV : OpC) where
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR; module CCm; bel-env; env-mid; ltb-irr; ltb-2; x<sym)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (seqI; cellOff)

    module _ (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) where
      open C.At j₀ j₁ t cut1

      -- child 0's rest's names (the held names), their fresh copies past the call, child 1's cuts
      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))
      fr₁ : ℕ
      fr₁ = proj₂ (proj₂ (proj₂ (proj₂ j₀)))
      fs₁ : List ℕ
      fs₁ = TR.freshL fr₁ (length rn₀)

      module J1 (e₁ : N2.J₁ cut1 j₀ ≡ just j₁) where
        V : JNM.JoinV own x wC 1 (i ∷ l ∷ []) g nils nodes 1 fs₁ rn₀ (proj₁ cut1) (proj₂ cut1) (fr₁ + length rn₀)
              (proj₁ j₁) (proj₁ (proj₂ j₁)) (proj₁ (proj₂ (proj₂ j₁))) (proj₁ (proj₂ (proj₂ (proj₂ j₁)))) (proj₂ (proj₂ (proj₂ (proj₂ j₁))))
        V = JNM.joinV own x wC 1 (i ∷ l ∷ []) g nils nodes 1 fs₁ rn₀ (proj₁ cut1) (proj₂ cut1) (fr₁ + length rn₀) e₁
        open JNM.JoinV V

        -- the join's names
        t1 : List ℕ
        t1 = TR.joinN rn₀ cN nN

        ----------------------------------------------------------------
        -- ★ the nil path: the folded cuts' words to the join's names, then block 5
        ----------------------------------------------------------------
        module NilP1 (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
          module P = JNM.Path own x wC 1 (i ∷ l ∷ []) g nils nodes frc ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss rn₀ Rd
          module Wd = SWM.Words own x wC 1 (i ∷ l ∷ []) g nils nodes frc ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss rn₀ Rd

          nilRun1 : ∀ stF xw avs (e : Env) m → Wd.WPre e m (frc + wC) [] → e x ≡ just xw
                  → Mts ss (map (TR.nilOf 1) (proj₂ cut1)) avs → All (λ e → plainE e ≡ true) (map (TR.nilOf 1) (proj₂ cut1))
                  → All (λ e → ∀ {j} → j ∈ Lowering.readsF U ncty e [] → Rd j) (map (TR.nilOf 1) (proj₂ cut1))
                  → movOK t1 nN ≡ true → length t1 ≡ length nN → x Data.Nat.< frc + wC → ¬ (x ∈ t1)
                  → AtJ (vstate frF blF (bodyAt 4) e m stF) (bodyAt 5) stF xw m [] t1 avs
          nilRun1 stF xw avs e m Pr ex ds pes res ok lt xl xt = record
            { N = P.WMOut.N O + 1
            ; e′ = e′
            ; m′ = m′
            ; run = subst (λ c → stepsS Pv (P.WMOut.N O + 1) (vstate frF blF c e m stF) ≡ vstate frF blF (bodyAt 5) e′ m′ stF) (sym CD)
                      (trans (steps-+ (P.WMOut.N O) 1 σ0) (JSg (stepsS Pv (P.WMOut.N O) σ0) (P.WMOut.run O)))
            ; tr = subst (λ c → Tr (P.WMOut.N O + 1) (vstate frF blF c e m stF)) (sym CD)
                     (tr-+ {P.WMOut.N O} {1} {σ0} (P.WMOut.tr O) (T1g (stepsS Pv (P.WMOut.N O) σ0) (P.WMOut.run O)))
            ; ptr = trans (P.WMOut.keep O x xl (Wd.WPre.xnf Pr) xt) ex
            ; ws = P.WMOut.ws O
            ; get = P.WMOut.get O
            ; vals = P.WMOut.vals O
            ; fd = ro-freed (P.WMOut.ro O) (Wd.WPre.hlt Pr)
            ; sk = ro-sk (P.WMOut.ro O) }
            where
              K = jmp (TR.nextL 1) []
              O : P.WMOut frF blF K stF e m (frc + wC) avs ncW nN t1 frn
              O = P.wmRun frF blF K stF (map (TR.nilOf 1) (proj₂ cut1)) avs (frc + wC) t1 ds pes res eN Pr ok lt
              e′ = P.WMOut.e′ O
              m′ = P.WMOut.m′ O
              σ0 = vstate frF blF (seqI (ncW ++ TR.moves′ t1 nN) K) e m stF
              σ1 = vstate frF blF K e′ m′ stF
              CD : bodyAt 4 ≡ seqI (ncW ++ TR.moves′ t1 nN) K
              CD = cong (λ c → seqI c K) enc
              JS : stepS Pv σ1 ≡ vstate frF blF (bodyAt 5) e′ m′ stF
              JS = jmp-step frF blF stF 5 [] e′ m′ refl refl (trans (ro-hlt (P.WMOut.ro O)) (Wd.WPre.hlt Pr))
              -- (states met at `VState`, D870)
              JSg : ∀ σ → σ ≡ σ1 → stepsS Pv 1 σ ≡ vstate frF blF (bodyAt 5) e′ m′ stF
              JSg σ refl = step+ 0 σ1 _ JS refl
              T1g : ∀ σ → σ ≡ σ1 → Tr 1 σ
              T1g σ refl = tr-1 (λ _ → Data.Unit.tt)

        ----------------------------------------------------------------
        -- ★ the call path's jump to the join: through the nil block where the nil path has no code
        ----------------------------------------------------------------
        JP : List (VIns ℕ) → Env → Mem → List Susp → Set
        JP c e m stF = Σ ℕ λ n → (stepsS Pv n (vstate frF blF (jmp (TR.joinL 1 c) []) e m stF) ≡ vstate frF blF (bodyAt 5) e m stF)
                               × Tr n (vstate frF blF (jmp (TR.joinL 1 c) []) e m stF)

        toJoin1 : ∀ (e : Env) m stF → LocState.halted (Mem.loc m) ≡ false → JP (proj₁ (proj₂ j₁)) e m stF
        toJoin1 e m stF h = by (proj₁ (proj₂ j₁)) refl
          where
            by : ∀ c → proj₁ (proj₂ j₁) ≡ c → JP (proj₁ (proj₂ j₁)) e m stF
            by [] q = subst (λ c → JP c e m stF) (sym q)
                        ( 2
                        , step+ 1 (vstate frF blF (jmp 4 []) e m stF) (vstate frF blF (bodyAt 4) e m stF) S1
                            (subst (λ c → stepsS Pv 1 (vstate frF blF c e m stF) ≡ vstate frF blF (bodyAt 5) e m stF) (sym B4)
                              (step+ 0 (vstate frF blF (jmp 5 []) e m stF) (vstate frF blF (bodyAt 5) e m stF) S2 refl))
                        , tr-step (λ _ → Data.Unit.tt) (subst (Tr 1) (sym S1)
                            (subst (λ c → Tr 1 (vstate frF blF c e m stF)) (sym B4) (tr-step (λ _ → Data.Unit.tt) tr-0))) )
              where
                S1 = jmp-step frF blF stF 4 [] e m refl refl h
                S2 = jmp-step frF blF stF 5 [] e m refl refl h
                B4 : bodyAt 4 ≡ jmp (TR.nextL 1) []
                B4 = cong (λ c → seqI c (jmp (TR.nextL 1) [])) q
            by (c ∷ cs) q = subst (λ c′ → JP c′ e m stF) (sym q)
                              (1 , step+ 0 (vstate frF blF (jmp 5 []) e m stF) (vstate frF blF (bodyAt 5) e m stF) (jmp-step frF blF stF 5 [] e m refl refl h) refl
                                 , tr-1 (λ _ → Data.Unit.tt))

        ----------------------------------------------------------------
        -- ★ AFTER CHILD 1'S CALL: the cuts' words over the popped held names, the jump into the join
        ----------------------------------------------------------------
        module AfterP1 (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
          module P = JNM.Path own x wC 1 (i ∷ l ∷ []) g nils nodes TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss fs₁ Rd
          module Wd = SWM.Words own x wC 1 (i ∷ l ∷ []) g nils nodes TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss fs₁ Rd

          K1 : VCode ℕ
          K1 = jmp (TR.joinL 1 (proj₁ (proj₂ j₁))) []
          rest1 : VCode ℕ
          rest1 = seqI (proj₁ j₁) K1

          record AfterOut1 (stF : List Susp) (xw : W) (e₂ : Env) (m₂ : Mem) (avs : List (Σ LTy MV)) : Set where
            field
              N    : ℕ
              e′   : Env
              m′   : Mem
              run  : stepsS Pv N (vstate frF blF rest1 e₂ m₂ stF) ≡ vstate frF blF (bodyAt 5) e′ m′ stF
              tr   : Tr N (vstate frF blF rest1 e₂ m₂ stF)
              ptr  : e′ x ≡ just xw
              ws   : List W
              get  : gets e′ t1 ≡ just ws
              vals : VWs avs ws
              ro   : RO m₂ m′

          afterCall1 : ∀ stF xw avs (e₂ : Env) m₂ → Wd.WPre e₂ m₂ (fr₁ + length rn₀) [] → e₂ x ≡ just xw
            → Mts ss (map TR.fieldsLast (proj₂ cut1)) avs → All (λ e → plainE e ≡ true) (map TR.fieldsLast (proj₂ cut1))
            → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (map TR.fieldsLast (proj₂ cut1))
            → movOK t1 cN ≡ true → length t1 ≡ length cN → x Data.Nat.< fr₁ + length rn₀ → ¬ (x ∈ t1)
            → AfterOut1 stF xw e₂ m₂ avs
          afterCall1 stF xw avs e₂ m₂ Pr ex ds pes res ok lt xl xt = record
            { N = NK ; e′ = e₄ ; m′ = m₄
            ; run = subst (λ c → stepsS Pv NK (vstate frF blF c e₂ m₂ stF) ≡ vstate frF blF (bodyAt 5) e₄ m₄ stF) (sym CD) R2
            ; tr = subst (λ c → Tr NK (vstate frF blF c e₂ m₂ stF)) (sym CD) T2
            ; ptr = trans (P.WMOut.keep O x xl (Wd.WPre.xnf Pr) xt) ex
            ; ws = P.WMOut.ws O ; get = P.WMOut.get O ; vals = P.WMOut.vals O ; ro = P.WMOut.ro O }
            where
              O : P.WMOut frF blF K1 stF e₂ m₂ (fr₁ + length rn₀) avs ccW cN t1 frc
              O = P.wmRun frF blF K1 stF (map TR.fieldsLast (proj₂ cut1)) avs (fr₁ + length rn₀) t1 ds pes res eC Pr ok lt
              e₄ = P.WMOut.e′ O
              m₄ = P.WMOut.m′ O
              TJ = toJoin1 e₄ m₄ stF (trans (ro-hlt (P.WMOut.ro O)) (Wd.WPre.hlt Pr))
              CD : rest1 ≡ seqI (ccW ++ TR.moves′ t1 cN) K1
              CD = cong (λ c → seqI c K1) ecc
              σ3 = vstate frF blF (seqI (ccW ++ TR.moves′ t1 cN) K1) e₂ m₂ stF
              NK : ℕ
              NK = P.WMOut.N O + proj₁ TJ
              R2 : stepsS Pv NK σ3 ≡ vstate frF blF (bodyAt 5) e₄ m₄ stF
              R2 = trans (steps-+ (P.WMOut.N O) (proj₁ TJ) σ3) (trans (cong (stepsS Pv (proj₁ TJ)) (P.WMOut.run O)) (proj₁ (proj₂ TJ)))
              T2 : Tr NK σ3
              T2 = tr-+ {P.WMOut.N O} {proj₁ TJ} {σ3} (P.WMOut.tr O) (subst (Tr (proj₁ TJ)) (sym (P.WMOut.run O)) (proj₂ (proj₂ TJ)))

        ----------------------------------------------------------------
        -- ★ BLOCK 5: the rest's words over the held names and the join's (`rn₀ ++ t1`), to the `ret` of their names
        ----------------------------------------------------------------
        module RetP (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
          module Wd = SWM.Words own x wC 1 (i ∷ l ∷ []) g nils nodes TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss (rn₀ ++ t1) Rd

          rn₁ : List ℕ
          rn₁ = proj₁ (proj₂ (proj₂ (proj₂ j₁)))

          record RetOut (stF : List Susp) (e : Env) (m : Mem) (avs : List (Σ LTy MV)) : Set where
            field
              N    : ℕ
              e′   : Env
              m′   : Mem
              run  : stepsS Pv N (vstate frF blF (bodyAt 5) e m stF) ≡ vstate frF blF (proj₁ t) e′ m′ stF
              tr   : Tr N (vstate frF blF (bodyAt 5) e m stF)
              ws   : List W
              get  : gets e′ rn₁ ≡ just ws
              vals : VWs avs ws
              ro   : RO m m′

          retRun : ∀ stF avs (e : Env) m → Wd.WPre e m frn []
            → Mts ss (proj₁ cut1) avs → All (λ e → plainE e ≡ true) (proj₁ cut1)
            → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (proj₁ cut1)
            → RetOut stF e m avs
          retRun stF avs e m P ds pes res = record
            { N = Wd.WOut.N Wo ; e′ = Wd.WOut.e′ Wo ; m′ = Wd.WOut.m′ Wo
            ; run = subst (λ c → stepsS Pv (Wd.WOut.N Wo) (vstate frF blF c e m stF) ≡ vstate frF blF (proj₁ t) (Wd.WOut.e′ Wo) (Wd.WOut.m′ Wo) stF)
                      (sym code5) (Wd.WOut.run Wo)
            ; tr = subst (λ c → Tr (Wd.WOut.N Wo) (vstate frF blF c e m stF)) (sym code5) (Wd.WOut.tr Wo)
            ; ws = Wd.WOut.ws Wo ; get = Wd.wout-gets Wo ; vals = Wd.WOut.vals Wo ; ro = Wd.WOut.ro Wo }
            where
              Wo : Wd.WOut frF blF (proj₁ t) stF e m frn avs (proj₁ (proj₂ (proj₂ j₁))) rn₁ (proj₂ (proj₂ (proj₂ (proj₂ j₁)))) (Wd.haveOf [] (proj₁ cut1))
              Wo = Wd.wordsRun [] (proj₁ cut1) avs frn ds pes res eR P frF blF (proj₁ t) stF
              -- (the one place the block is compared with it)
              code5 : bodyAt 5 ≡ seqI (proj₁ (proj₂ (proj₂ j₁))) (proj₁ t)
              code5 = refl
