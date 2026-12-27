-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2J0 — plan 0.159 arm 2 B (R4c): ★ CHILD 0'S JOIN in the two-child body
-- (`Body2`): its nil path (`nilRun`) and its call path (`callRun0`), each to block 2 with the join's names holding the
-- cuts' words. (Split from Body2, D868: the call path is stated over `callC`, the code `ChildCall.callRun` runs, and
-- `code0` alone compares it with the function's block.)
-- (Body2's header follows, for the record:)
-- (`NodeCode.NC.fun`, owned). The node's value seen (`node-view`: its payload's words, its cell), each child's
-- (`kid-view`: nil's tag, or a node's cell); the entry run to child 0's test (`entryRun`: the room check, the child's
-- word loaded, the branch); a point of the body reached (`AtJ`: the run there, the join's names holding the cuts'
-- words, the child's cells freed, the caller's frames kept).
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

module Once.LinCore.VCode.Arm.Recursion.Body2J0 (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; wsz; serial)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; _⨾_; vld; brt; vroom; jmp; module Machine; module Step)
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

module B2J0 {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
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

      ----------------------------------------------------------------
      -- 5. ★ Child 0's join, its nil path: the folded cuts' words moved to the join's names
      ----------------------------------------------------------------

      cut0 : List SV × List SV
      cut0 = TR.cutsK false 0 (TR.b₀ + 0) (proj₂ TR.split) []

      module J0 (e₀ : N2.J₀ ≡ just j₀) where
        V : JNM.JoinV own x wC 1 (i ∷ l ∷ []) g nils nodes 0 [] [] (proj₁ cut0) (proj₂ cut0) (TR.sym + TR.b₀)
              (proj₁ j₀) (proj₁ (proj₂ j₀)) (proj₁ (proj₂ (proj₂ j₀))) (proj₁ (proj₂ (proj₂ (proj₂ j₀)))) (proj₂ (proj₂ (proj₂ (proj₂ j₀))))
        V = JNM.joinV own x wC 1 (i ∷ l ∷ []) g nils nodes 0 [] [] (proj₁ cut0) (proj₂ cut0) (TR.sym + TR.b₀) e₀
        open JNM.JoinV V

        -- the join's names
        t0 : List ℕ
        t0 = TR.joinN [] cN nN

        module NilP (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
          module P = JNM.Path own x wC 1 (i ∷ l ∷ []) g nils nodes frc ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss [] Rd
          module Wd = SWM.Words own x wC 1 (i ∷ l ∷ []) g nils nodes frc ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss [] Rd

          nilRun : ∀ stF xw avs (e : Env) m → Wd.WPre e m (frc + wC) [] → e x ≡ just xw
                 → Mts ss (map (TR.nilOf 0) (proj₂ cut0)) avs → All (λ e → plainE e ≡ true) (map (TR.nilOf 0) (proj₂ cut0))
                 → All (λ e → ∀ {j} → j ∈ Lowering.readsF U ncty e [] → Rd j) (map (TR.nilOf 0) (proj₂ cut0))
                 → movOK t0 nN ≡ true → length t0 ≡ length nN → x Data.Nat.< frc + wC → ¬ (x ∈ t0)
                 → AtJ (vstate frF blF (bodyAt 1) e m stF) (bodyAt 2) stF xw m [] t0 avs
          nilRun stF xw avs e m Pr ex ds pes res ok lt xl xt = record
            { N = P.WMOut.N O + 1
            ; e′ = P.WMOut.e′ O
            ; m′ = P.WMOut.m′ O
            ; run = trans (cong (λ c → stepsS Pv (P.WMOut.N O + 1) (vstate frF blF c e m stF)) CD)
                      (trans (steps-+ (P.WMOut.N O) 1 _) (trans (cong (stepsS Pv 1) (P.WMOut.run O)) JS))
            ; tr = subst (λ c → Tr (P.WMOut.N O + 1) (vstate frF blF c e m stF)) (sym CD)
                     (tr-+ {P.WMOut.N O} (P.WMOut.tr O) (subst (Tr 1) (sym (P.WMOut.run O)) (tr-1 (λ _ → Data.Unit.tt))))
            ; ptr = trans (P.WMOut.keep O x xl (Wd.WPre.xnf Pr) xt) ex
            ; ws = P.WMOut.ws O
            ; get = P.WMOut.get O
            ; vals = P.WMOut.vals O
            ; fd = ro-freed (P.WMOut.ro O) (Wd.WPre.hlt Pr)
            ; sk = ro-sk (P.WMOut.ro O) }
            where
              O = P.wmRun frF blF (jmp (TR.nextL 0) []) stF (map (TR.nilOf 0) (proj₂ cut0)) avs (frc + wC) t0 ds pes res eN Pr ok lt
              CD : bodyAt 1 ≡ seqI (ncW ++ TR.moves′ t0 nN) (jmp (TR.nextL 0) [])
              CD = cong (λ c → seqI c (jmp (TR.nextL 0) [])) enc
              JS : stepsS Pv 1 (vstate frF blF (jmp (TR.nextL 0) []) (P.WMOut.e′ O) (P.WMOut.m′ O) stF)
                   ≡ vstate frF blF (bodyAt 2) (P.WMOut.e′ O) (P.WMOut.m′ O) stF
              JS = jmp-step frF blF stF 2 [] (P.WMOut.e′ O) (P.WMOut.m′ O) refl refl (trans (ro-hlt (P.WMOut.ro O)) (Wd.WPre.hlt Pr))

        -- ★ the call path's jump to the join: through the nil block where the nil path has no code
        JP : List (VIns ℕ) → Env → Mem → List Susp → Set
        JP c e m stF = Σ ℕ λ n → (stepsS Pv n (vstate frF blF (jmp (TR.joinL 0 c) []) e m stF) ≡ vstate frF blF (bodyAt 2) e m stF)
                               × Tr n (vstate frF blF (jmp (TR.joinL 0 c) []) e m stF)

        toJoin0 : ∀ (e : Env) m stF → LocState.halted (Mem.loc m) ≡ false → JP (proj₁ (proj₂ j₀)) e m stF
        toJoin0 e m stF h = by (proj₁ (proj₂ j₀)) refl
          where
            by : ∀ c → proj₁ (proj₂ j₀) ≡ c → JP (proj₁ (proj₂ j₀)) e m stF
            by [] q = subst (λ c → JP c e m stF) (sym q)
                        ( 2
                        , step+ 1 (vstate frF blF (jmp 1 []) e m stF) (vstate frF blF (bodyAt 1) e m stF) S1
                            (subst (λ c → stepsS Pv 1 (vstate frF blF c e m stF) ≡ vstate frF blF (bodyAt 2) e m stF) (sym B1)
                              (step+ 0 (vstate frF blF (jmp 2 []) e m stF) (vstate frF blF (bodyAt 2) e m stF) S2 refl))
                        , tr-step (λ _ → Data.Unit.tt) (subst (Tr 1) (sym S1)
                            (subst (λ c → Tr 1 (vstate frF blF c e m stF)) (sym B1) (tr-step (λ _ → Data.Unit.tt) tr-0))) )
              where
                S1 = jmp-step frF blF stF 1 [] e m refl refl h
                S2 = jmp-step frF blF stF 2 [] e m refl refl h
                B1 : bodyAt 1 ≡ jmp (TR.nextL 0) []
                B1 = cong (λ c → seqI c (jmp (TR.nextL 0) [])) q
            by (c ∷ cs) q = subst (λ c′ → JP c′ e m stF) (sym q)
                              (1 , step+ 0 (vstate frF blF (jmp 2 []) e m stF) (vstate frF blF (bodyAt 2) e m stF) (jmp-step frF blF stF 2 [] e m refl refl h) refl , tr-step (λ _ → Data.Unit.tt) tr-0)

        ----------------------------------------------------------------
        -- ★ AFTER CHILD 0'S CALL: the pointer moved back from its popped name, the cuts' words with their moves, the
        -- jump into the join. Over any environment and memory the call leaves (`Body2C0` gives them).
        ----------------------------------------------------------------
        module AfterP (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
          module P = JNM.Path own x wC 1 (i ∷ l ∷ []) g nils nodes TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss [] Rd

          -- (the pointer's pushed word popped into `f0`)
          f0 : ℕ
          f0 = suc (proj₂ (proj₂ t)) + 0

          rest0 : VCode ℕ
          rest0 = seqI (TR.moves (x ∷ []) (TR.freshL (suc (proj₂ (proj₂ t))) 1))
                       (seqI (proj₁ j₀) (jmp (TR.joinL 0 (proj₁ (proj₂ j₀))) []))

          record AfterOut (stF : List Susp) (xw : W) (e₂ : Env) (m₂ : Mem) (avs : List (Σ LTy MV)) : Set where
            field
              N    : ℕ
              e′   : Env
              m′   : Mem
              run  : stepsS Pv (suc N) (vstate frF blF rest0 e₂ m₂ stF) ≡ vstate frF blF (bodyAt 2) e′ m′ stF
              tr   : Tr (suc N) (vstate frF blF rest0 e₂ m₂ stF)
              ptr  : e′ x ≡ just xw
              ws   : List W
              get  : gets e′ t0 ≡ just ws
              vals : VWs avs ws
              ro   : RO m₂ m′

          afterCall : ∀ stF xw aw avs (e₂ : Env) m₂
            → e₂ f0 ≡ just xw → xw ≡ cellPtr ci → set e₂ x xw (TR.sym + TR.a₀) ≡ just aw
            → LocState.halted (Mem.loc m₂) ≡ false
            → (∀ {b h} → (TR.a₀ , (b , h)) ∈ ss → wordOf h ≡ aw)
            → (∀ {k} → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → k ≡ TR.a₀)
            → (∀ {k b h} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ true → (fw k ≡ wordOf h) × (k ∈ FA))
            → (∀ {j′} → j′ ∈ FA → j′ < wC)
            → (∀ {j′} → j′ ∈ FA → LocState.heapMem (Mem.loc m₂) (cellLoc ci (cellOff wC j′)) ≡ just (fw j′))
            → Mts ss (map TR.fieldsLast (proj₂ cut0)) avs → All (λ e → plainE e ≡ true) (map TR.fieldsLast (proj₂ cut0))
            → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (map TR.fieldsLast (proj₂ cut0))
            → movOK t0 cN ≡ true → length t0 ≡ length cN → ¬ (x ∈ t0)
            → AfterOut stF xw e₂ m₂ avs
          afterCall stF xw aw avs e₂ m₂ ef0 xp ea h₂ kidA rd0 symF faL cwm ds pes res ok lt xt = record
            { N = NK ; e′ = e₄ ; m′ = m₄ ; run = step+ NK σ2 σ3 MVs R2 ; tr = tr-step {NK} {σ2} (λ _ → Data.Unit.tt) (subst (Tr NK) (sym MVs) T2)
            ; ptr = trans (P.WMOut.keep O x (x<sym TR.b₀) (λ {j′} _ q′ → Data.Nat.Properties.<-irrefl q′ (x<sym j′)) xt) (set-hit e₂ x xw)
            ; ws = P.WMOut.ws O ; get = P.WMOut.get O ; vals = P.WMOut.vals O ; ro = P.WMOut.ro O }
            where
              open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit)
              K = jmp (TR.joinL 0 (proj₁ (proj₂ j₀))) []
              e₃ = set e₂ x xw
              σ2 = vstate frF blF rest0 e₂ m₂ stF
              σ3 = vstate frF blF (seqI (proj₁ j₀) K) e₃ m₂ stF
              MVs : stepS Pv σ2 ≡ σ3
              MVs = mov-step frF blF (seqI (proj₁ j₀) K) stF x f0 e₂ m₂ ef0 h₂
              O : P.WMOut frF blF K stF e₃ m₂ (TR.sym + TR.b₀) avs ccW cN t0 frc
              O = P.wmRun frF blF K stF (map TR.fieldsLast (proj₂ cut0)) avs (TR.sym + TR.b₀) t0 ds pes res eC
                    (C.PreC.preCall ci fw FA ss Rd e₃ m₂ aw (trans (set-hit e₂ x xw) (cong just xp)) ea kidA rd0 symF faL cwm h₂) ok lt
              e₄ = P.WMOut.e′ O
              m₄ = P.WMOut.m′ O
              TJ = toJoin0 e₄ m₄ stF (trans (ro-hlt (P.WMOut.ro O)) h₂)
              CD : seqI (proj₁ j₀) K ≡ seqI (ccW ++ TR.moves′ t0 cN) K
              CD = cong (λ c → seqI c K) ecc
              ORun : stepsS Pv (P.WMOut.N O) σ3 ≡ vstate frF blF K e₄ m₄ stF
              ORun = trans (cong (λ c → stepsS Pv (P.WMOut.N O) (vstate frF blF c e₃ m₂ stF)) CD) (P.WMOut.run O)
              OTr : Tr (P.WMOut.N O) σ3
              OTr = subst (λ c → Tr (P.WMOut.N O) (vstate frF blF c e₃ m₂ stF)) (sym CD) (P.WMOut.tr O)
              NK : ℕ
              NK = P.WMOut.N O + proj₁ TJ
              R2 : stepsS Pv NK σ3 ≡ vstate frF blF (bodyAt 2) e₄ m₄ stF
              R2 = trans (steps-+ (P.WMOut.N O) (proj₁ TJ) σ3) (trans (cong (stepsS Pv (proj₁ TJ)) ORun) (proj₁ (proj₂ TJ)))
              T2 : Tr NK σ3
              T2 = tr-+ {P.WMOut.N O} OTr (subst (Tr (proj₁ TJ)) (sym ORun) (proj₂ (proj₂ TJ)))
