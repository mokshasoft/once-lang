-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2M — plan 0.159 arm 2 B (R4c): ★ BLOCK 2 OF THE TWO-CHILD BODY (`Body2`), between
-- the children: from child 0's join (its names holding the cuts' words, `Body2J0`/`Body2C0`), the rest's words
-- (`rc₀`, into `rn₀`), child 1's word loaded, the node's cell freed (owned: `lastT`), the branch on child 1's tag, to
-- its nil block (4) or its call block (3).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; if_then_else_; not)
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

module Once.LinCore.VCode.Arm.Recursion.Body2M (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; wsz; serial)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; vblock; VCode; VIns; _⨾_; vld; brt; vroom; vfreec; jmp; module Machine; module Step)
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
import Once.LinCore.VCode.Arm.Recursion.Body2J0

module B2M {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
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
  open SLM using (RO; module RO; VWs; ro-kept; ro-hlt; ro-hp; ro-trans; ro-ld)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; serials; brt-step; jump-eq; jmp-step; mov-step; step+; freed-nil)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; VResR; tr-0; tr-step; tr-+; tr-1; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (SK; cur; sk-trans; GAtS)
  open Once.LinCore.VCode.Arm.Recursion.BodyBase.BB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freeOne; freed-trans)


  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (tl : Answer) (lok : LitOK) (oV : OpC) where
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR; module CCm; bel-env; env-mid; ltb-irr; ltb-2; x<sym)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (seqI; cellOff)

    module _ (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) where
      open C.At j₀ j₁ t cut1

      module _ (e₀ : N2.J₀ ≡ just j₀) where
        module J = Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
                     (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₀
        open J using (V; t0)
        open JNM.JoinV V

        cut0 : List SV × List SV
        cut0 = TR.cutsK false 0 (TR.b₀ + 0) (proj₂ TR.split) []

        -- the rest's code and names (`j₀`'s), and the code past it: child 1's word, the test (`TR.lastT`)
        rc₀ : List (VIns ℕ)
        rc₀ = proj₁ (proj₂ (proj₂ j₀))
        rn₀ : List ℕ
        rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))
        -- (the lent test's name: `j₁`'s fresh counter)
        fr₂ : ℕ
        fr₂ = proj₂ (proj₂ (proj₂ (proj₂ j₁)))
        br₁ : VCode ℕ
        br₁ = brt (TR.sym + l) (TR.nilL 1) [] (TR.callL 1) []
        -- owned: the word into its name, the node's cell freed, the test; lent: the word into `fr₂` for the branch alone
        K2 K2L : VCode ℕ
        K2 = vld (TR.sym + l) x (cellOff wC l) ⨾ vfreec x x wC ⨾ br₁
        K2L = vld fr₂ x (cellOff wC l) ⨾ brt fr₂ (TR.nilL 1) [] (TR.callL 1) []

        lastC : Bool → VCode ℕ
        lastC o = if o then K2 else K2L

        -- the name the test reads
        tM : Bool → ℕ
        tM o = if o then TR.sym + l else fr₂

        -- the cells the block frees: the node's (owned), none (lent)
        freeN : Bool → Id → List Id
        freeN o ci = if o then ci ∷ [] else []

        CellN : Bool → Mem → Id → Set
        CellN o m ci = if o then Cells wC (Mem.alloc m) (ci ∷ []) else Data.Unit.⊤

        -- (the one place the block is compared with it)
        code2 : bodyAt 2 ≡ seqI rc₀ (lastC own)
        code2 = refl

        -- ★ the test, either mode: the child's word where the call block reads it (`ChildCall.LdPre`)
        record TailOut (o : Bool) (stF : List Susp) (ci : Id) (e₁ : Env) (m₁ : Mem) (cl : W) (z : Bool) : Set where
          field
            N    : ℕ
            e′   : Env
            m′   : Mem
            -- (met at `VState`: never two spellings of a state under a literal count, D870)
            run  : ∀ σ → σ ≡ vstate frF blF (lastC o) e₁ m₁ stF → stepsS Pv N σ ≡ vstate frF blF (if z then bodyAt 4 else bodyAt 3) e′ m′ stF
            tr   : ∀ σ → σ ≡ vstate frF blF (lastC o) e₁ m₁ stF → Tr N σ
            ld   : CCm.LdPre fG C.ansW own g e′ m′ (TR.sym + l) x (cellOff wC l) cl (not o)
            ptr  : e′ x ≡ just (cellPtr ci)
            keep : ∀ n → ¬ (tM o ≡ n) → e′ n ≡ e₁ n
            fd   : Freed m₁ m′ (freeN o ci)
            sk   : ∀ {c} → SK c m₁ m′

        TailT : Bool → Set
        TailT o = ∀ stF ci (e₁ : Env) m₁ cl {z}
          → e₁ x ≡ just (cellPtr ci) → LocState.heapMem (Mem.loc m₁) (cellLoc ci (cellOff wC l)) ≡ just cl
          → LocState.halted (Mem.loc m₁) ≡ false → CellN o m₁ ci → FlatMachine.tag-test {FS} (just cl) ≡ just z → x < tM o
          → TailOut o stF ci e₁ m₁ cl z

        tailO : TailT true
        tailO stF ci e₁ m₁ cl {z} ex₁ hp₁ h₁ Cm tg xt = mkO
          where
            open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
            e₂ = set e₁ (TR.sym + l) cl
            m₂ = ldM m₁ (cellPtr ci) cl
            ne : ¬ (x ≡ TR.sym + l)
            ne q = Data.Nat.Properties.<-irrefl q xt
            ex₂ : e₂ x ≡ just (cellPtr ci)
            ex₂ = trans (set-miss e₁ (TR.sym + l) cl x ne) ex₁
            C₂ : Cells wC (Mem.alloc m₂) (ci ∷ [])
            C₂ = subst (λ a → Cells wC a (ci ∷ [])) (sym (RO.ra (ro-ld m₁ (cellPtr ci) cl))) Cm
            FO = freeOne frF blF stF wC x x br₁ e₂ m₂ ci ex₂ ex₂ C₂ h₁
            m₃ = proj₁ FO
            FD : Freed m₂ m₃ (ci ∷ [])
            FD = proj₁ (proj₂ (proj₂ FO))
            h₃ : LocState.halted (Mem.loc m₃) ≡ false
            h₃ = Freed.f-hlt FD
            σ1 = vstate frF blF K2 e₁ m₁ stF
            σ2 = vstate frF blF (vfreec x x wC ⨾ br₁) e₂ m₂ stF
            σ3 = vstate frF blF br₁ e₂ m₃ stF
            S1 : stepS Pv σ1 ≡ σ2
            S1 = ld-step frF blF (vfreec x x wC ⨾ br₁) stF (TR.sym + l) x (cellOff wC l) ci e₁ m₁ ex₁ hp₁ h₁
            S2 : stepS Pv σ2 ≡ σ3
            S2 = proj₁ (proj₂ FO)
            S3 = brt-step frF blF stF (TR.sym + l) (TR.nilL 1) [] (TR.callL 1) [] e₂ m₃ (set-hit e₁ (TR.sym + l) cl) tg h₃
            J : ∀ z′ → (if z′ then Machine.jumpS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ3 (TR.nilL 1) [] else Machine.jumpS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ3 (TR.callL 1) [])
                       ≡ vstate frF blF (if z′ then bodyAt 4 else bodyAt 3) e₂ m₃ stF
            J true  = jump-eq σ3 4 [] refl refl
            J false = jump-eq σ3 3 [] refl refl
            R3 : stepsS Pv 3 σ1 ≡ vstate frF blF (if z then bodyAt 4 else bodyAt 3) e₂ m₃ stF
            R3 = step+ 2 σ1 σ2 S1 (step+ 1 σ2 σ3 S2 (step+ 0 σ3 _ (trans S3 (J z)) refl))
            ldF : CCm.LdPre fG C.ansW own g e₂ m₃ (TR.sym + l) x (cellOff wC l) cl false
            ldF = CCm.by-env (set-hit e₁ (TR.sym + l) cl)
            keepF : ∀ n → ¬ (TR.sym + l ≡ n) → e₂ n ≡ e₁ n
            keepF n ne′ = set-miss e₁ (TR.sym + l) cl n (λ q → ne′ (sym q))
            fdF : Freed m₁ m₃ (ci ∷ [])
            fdF = freed-trans (ro-freed (ro-ld m₁ (cellPtr ci) cl) h₁) FD
            skF : ∀ {c} → SK c m₁ m₃
            skF {c} = sk-trans {c} {m₁} {m₂} {m₃} (ro-sk (ro-ld m₁ (cellPtr ci) cl)) (λ f k _ → proj₂ (proj₂ (proj₂ FO)) f k)
            T3 : Tr 3 σ1
            T3 = tr-step {2} {σ1} (λ _ → Data.Unit.tt) (subst (Tr 2) (sym S1) (tr-step {1} {σ2} (λ _ → Data.Unit.tt) (subst (Tr 1) (sym S2) (tr-step {0} {σ3} (λ _ → Data.Unit.tt) tr-0))))
            -- (met at `VState`, never under a literal count: it runs the machine, D870)
            Rg : ∀ σ → σ ≡ σ1 → stepsS Pv 3 σ ≡ vstate frF blF (if z then bodyAt 4 else bodyAt 3) e₂ m₃ stF
            Rg σ refl = R3
            Tg : ∀ σ → σ ≡ σ1 → Tr 3 σ
            Tg σ refl = T3
            mkO : TailOut true stF ci e₁ m₁ cl z
            mkO = record
              { N = 3 ; e′ = e₂ ; m′ = m₃ ; run = Rg ; tr = Tg
              ; ld = ldF ; ptr = ex₂ ; keep = keepF ; fd = fdF ; sk = skF }

        tailL : TailT false
        tailL stF ci e₁ m₁ cl {z} ex₁ hp₁ h₁ _ tg xt = record
          { N = 2 ; e′ = e₂ ; m′ = m₂ ; run = Rg ; tr = Tg
          ; ld = CCm.by-ld ci ex₂ (trans (ro-hp (ro-ld m₁ (cellPtr ci) cl) _) hp₁)
          ; ptr = ex₂
          ; keep = λ n ne′ → set-miss e₁ fr₂ cl n (λ q → ne′ (sym q))
          ; fd = ro-freed (ro-ld m₁ (cellPtr ci) cl) h₁
          ; sk = λ {c} → ro-sk (ro-ld m₁ (cellPtr ci) cl) }
          where
            open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
            bt = brt fr₂ (TR.nilL 1) [] (TR.callL 1) []
            e₂ = set e₁ fr₂ cl
            m₂ = ldM m₁ (cellPtr ci) cl
            ex₂ : e₂ x ≡ just (cellPtr ci)
            ex₂ = trans (set-miss e₁ fr₂ cl x (λ q → Data.Nat.Properties.<-irrefl q xt)) ex₁
            σ1 = vstate frF blF K2L e₁ m₁ stF
            σ2 = vstate frF blF bt e₂ m₂ stF
            S1 : stepS Pv σ1 ≡ σ2
            S1 = ld-step frF blF bt stF fr₂ x (cellOff wC l) ci e₁ m₁ ex₁ hp₁ h₁
            S2 = brt-step frF blF stF fr₂ (TR.nilL 1) [] (TR.callL 1) [] e₂ m₂ (set-hit e₁ fr₂ cl) tg h₁
            J : ∀ z′ → (if z′ then Machine.jumpS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ2 (TR.nilL 1) [] else Machine.jumpS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ2 (TR.callL 1) [])
                       ≡ vstate frF blF (if z′ then bodyAt 4 else bodyAt 3) e₂ m₂ stF
            J true  = jump-eq σ2 4 [] refl refl
            J false = jump-eq σ2 3 [] refl refl
            R2 : stepsS Pv 2 σ1 ≡ vstate frF blF (if z then bodyAt 4 else bodyAt 3) e₂ m₂ stF
            R2 = step+ 1 σ1 σ2 S1 (step+ 0 σ2 _ (trans S2 (J z)) refl)
            T2 : Tr 2 σ1
            T2 = tr-step {1} {σ1} (λ _ → Data.Unit.tt) (subst (Tr 1) (sym S1) (tr-step {0} {σ2} (λ _ → Data.Unit.tt) tr-0))
            Rg : ∀ σ → σ ≡ σ1 → stepsS Pv 2 σ ≡ vstate frF blF (if z then bodyAt 4 else bodyAt 3) e₂ m₂ stF
            Rg σ refl = R2
            Tg : ∀ σ → σ ≡ σ1 → Tr 2 σ
            Tg σ refl = T2

        tailRun : ∀ o → TailT o
        tailRun true  = tailO
        tailRun false = tailL

        module MidP (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
          module Wd = SWM.Words own x wC 1 (i ∷ l ∷ []) g nils nodes TR.sym ci fw FA lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss t0 Rd
          open FlatMachine {FS} using (tag-test)

          record MidOut (stF : List Susp) (e : Env) (m : Mem) (avs : List (Σ LTy MV)) (cl : W) (z : Bool) : Set where
            field
              N    : ℕ
              e′   : Env
              m′   : Mem
              run  : stepsS Pv N (vstate frF blF (bodyAt 2) e m stF) ≡ vstate frF blF (if z then bodyAt 4 else bodyAt 3) e′ m′ stF
              tr   : Tr N (vstate frF blF (bodyAt 2) e m stF)
              kid  : CCm.LdPre fG C.ansW own g e′ m′ (TR.sym + l) x (cellOff wC l) cl (not own)
              ptr  : e′ x ≡ just (cellPtr ci)
              ws   : List W
              get  : gets e′ rn₀ ≡ just ws
              vals : VWs avs ws
              fd   : Freed m m′ (freeN own ci)
              sk   : SK (cur m) m m′

          -- ★ the rest's words, child 1's word loaded (owned: the node's cell freed), the branch
          midRun : ∀ stF avs (e : Env) m cl {z}
            → Wd.WPre e m frn []
            → Mts ss (proj₁ cut0) avs → All (λ e → plainE e ≡ true) (proj₁ cut0)
            → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (proj₁ cut0)
            → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC l)) ≡ just cl
            → CellN own m ci
            → tag-test (just cl) ≡ just z
            → ¬ (tM own ∈ rn₀) → x < tM own
            → MidOut stF e m avs cl z
          midRun stF avs e m cl {z} P ds pes res hc Cm tg nl xt = record
            { N = Wd.WOut.N Wo + TailOut.N TO ; e′ = TailOut.e′ TO ; m′ = TailOut.m′ TO
            ; run = subst (λ c → stepsS Pv (Wd.WOut.N Wo + TailOut.N TO) (vstate frF blF c e m stF) ≡ vstate frF blF (if z then bodyAt 4 else bodyAt 3) (TailOut.e′ TO) (TailOut.m′ TO) stF) (sym code2) RUN
            ; tr = subst (λ c → Tr (Wd.WOut.N Wo + TailOut.N TO) (vstate frF blF c e m stF)) (sym code2) TRR
            ; kid = TailOut.ld TO
            ; ptr = TailOut.ptr TO
            ; ws = Wd.WOut.ws Wo
            ; get = trans (gets-cong e₁ (TailOut.e′ TO) rn₀ (Data.List.Relation.Unary.All.tabulate (λ {n} mn → TailOut.keep TO n (λ q → nl (subst (_∈ rn₀) (sym q) mn)))))
                          (Wd.wout-gets Wo)
            ; vals = Wd.WOut.vals Wo
            ; fd = freed-trans (ro-freed (Wd.WOut.ro Wo) (Wd.WPre.hlt P)) (TailOut.fd TO)
            ; sk = sk-trans {cur m} {m} {m₁} {TailOut.m′ TO} (ro-sk (Wd.WOut.ro Wo)) (TailOut.sk TO) }
            where
              open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; gets-cong)
              Wo : Wd.WOut frF blF (lastC own) stF e m frn avs rc₀ rn₀ (proj₂ (proj₂ (proj₂ (proj₂ j₀)))) (Wd.haveOf [] (proj₁ cut0))
              Wo = Wd.wordsRun [] (proj₁ cut0) avs frn ds pes res eR P frF blF (lastC own) stF
              e₁ = Wd.WOut.e′ Wo
              m₁ = Wd.WOut.m′ Wo
              h₁ : LocState.halted (Mem.loc m₁) ≡ false
              h₁ = trans (ro-hlt (Wd.WOut.ro Wo)) (Wd.WPre.hlt P)
              ex₁ : e₁ x ≡ just (cellPtr ci)
              ex₁ = trans (Wd.WOut.keep Wo x (Wd.WPre.xlt P) (Wd.WPre.xnf P)) (Wd.WPre.ptr P)
              hp₁ : LocState.heapMem (Mem.loc m₁) (cellLoc ci (cellOff wC l)) ≡ just cl
              hp₁ = trans (ro-hp (Wd.WOut.ro Wo) _) hc
              C₁ : CellN own m₁ ci
              C₁ = subst (λ a → if own then Cells wC a (ci ∷ []) else Data.Unit.⊤) (sym (RO.ra (Wd.WOut.ro Wo))) Cm
              TO = tailRun own stF ci e₁ m₁ cl {z} ex₁ hp₁ h₁ C₁ tg xt
              σ0 = vstate frF blF (seqI rc₀ (lastC own)) e m stF
              σ1 = vstate frF blF (lastC own) e₁ m₁ stF
              RUN : stepsS Pv (Wd.WOut.N Wo + TailOut.N TO) σ0 ≡ vstate frF blF (if z then bodyAt 4 else bodyAt 3) (TailOut.e′ TO) (TailOut.m′ TO) stF
              -- (the words' end state met at `VState`, D870)
              RUN = trans (steps-+ (Wd.WOut.N Wo) (TailOut.N TO) σ0) (TailOut.run TO (stepsS Pv (Wd.WOut.N Wo) σ0) (Wd.WOut.run Wo))
              TRR : Tr (Wd.WOut.N Wo + TailOut.N TO) σ0
              TRR = tr-+ {Wd.WOut.N Wo} {TailOut.N TO} {σ0} (Wd.WOut.tr Wo) (TailOut.tr TO (stepsS Pv (Wd.WOut.N Wo) σ0) (Wd.WOut.run Wo))
