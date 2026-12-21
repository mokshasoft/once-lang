-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2C0 — plan 0.159 arm 2 B (R4c): ★ CHILD 0'S CALL PATH into its join (split
-- from Body2J0, D869, for the module time cap). Body2J0's header, for the record: CHILD 0'S JOIN in the two-child body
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

module Once.LinCore.VCode.Arm.Recursion.Body2C0 (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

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
open import Once.LinCore.VCode.Arm.Recursion.NodeCode fmt bw using (module NC)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.BodyBase
import Once.LinCore.VCode.Arm.Recursion.Slots
import Once.LinCore.VCode.Arm.Recursion.Sunk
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
import Once.LinCore.VCode.Arm.Recursion.Body2J0

module B2C0 {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; At; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; set; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open VRelW {FS} U wordOf using (VV; Rd; θR; hpR; alR; LiveB; place; vcons; vnil; vmuC)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ld-step; ldM; LitOK)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE; BelowE)
  module SLM = Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  open SLM using (RO; VWs; ro-kept; ro-hlt; ro-trans; ro-ld)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; module Freed; Cells; serials; brt-step; jump-eq; jmp-step; mov-step; step+; freed-nil)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; VResR; tr-0; tr-step; tr-+; tr-1; steps-+)
  open Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (SK; cur; sk-trans; GAtS)
  open Once.LinCore.VCode.Arm.Recursion.BodyBase.BB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (room-step; freed-trans)


  module _ {G : LF} (fG : Flat G) {Γ′} (ds′ : Defs Γ′) {E : LTy} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (I : RecInv ds′ (Kone ⊕f G) alg) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC) where
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR; module CCm; bel-env; env-mid; ltb-irr; ltb-2; x<sym)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (seqI; cellOff)
    open Once.LinCore.VCode.Arm.Recursion.FoldFun.FF fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ansW)

    module _ (j₀ j₁ : N2.J) where
      open C.At j₀ j₁

      module _ (e₀ : N2.J₀ ≡ just j₀) where
        module J = Once.LinCore.VCode.Arm.Recursion.Body2J0.B2J0.J0 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG ds′ pa alg I g x i l nils nodes lok
                     (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ e₀
        open J using (V; t0; toJoin0)
        open JNM.JoinV V

        cut0 : List SV × List SV
        cut0 = TR.cutsK false 0 (TR.b₀ + 0) (proj₂ TR.split) []

        ----------------------------------------------------------------
        -- 6. ★ Child 0's join, its call path: the child folded, the pointer moved back, the cuts' words to the
        -- join's names
        ----------------------------------------------------------------

        module CallP (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
          module A = J.AfterP ci fw FA ss Rd
          open A using (f0; rest0)

          -- (child 0's answer at `c0`)
          c0 : ℕ
          c0 = TR.sym + (TR.a₀ + 0 * 1 + 0)

          -- the call block's code, as `ChildCall.callRun` runs it
          call0 : VCode ℕ → VCode ℕ
          call0 = CCm.callC ds′ fG pa alg I g (x ∷ []) true (TR.sym + i) x (cellOff wC i) c0 (f0 ∷ [])

          -- (the one place the block is compared with it)
          code0 : bodyAt 0 ≡ call0 rest0
          code0 = refl

          c0-eq : c0 ≡ TR.sym + TR.a₀
          c0-eq = cong (TR.sym +_) (trans (Data.Nat.Properties.+-identityʳ (TR.a₀ + 0)) (Data.Nat.Properties.+-identityʳ TR.a₀))

          private
            just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
            just-inj refl = refl

          -- ★ child 0 a node: its call, the pointer moved back, the cuts' words, to the join
          callRun0 : ∀ stF xw cw θ (eE : MV E) j q n avs (e : Env) m
            → e x ≡ just xw → xw ≡ cellPtr ci
            → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC i)) ≡ just cw
            → GAtS ds′ fG pa alg I g true j q
            → VV (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) (mmu {F = Kone ⊕f G} j (minr q)) (cw ∷ [])
            → Cells wC (Mem.alloc m) (map (place θ) (tids (mmu {F = Kone ⊕f G} j (minr q))))
            → LocState.halted (Mem.loc m) ≡ false
            → All (λ b → ¬ serial ci ≡ b) (serials (map (place θ) (tids (mmu {F = Kone ⊕f G} j (minr q)))))
            → (∀ {j′} → j′ ∈ FA → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j′)) ≡ just (fw j′))
            → (∀ {j′} → j′ ∈ FA → j′ < wC)
            → (∀ {k b h} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ true → (fw k ≡ wordOf h) × (k ∈ FA))
            → (∀ {k} → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → k ≡ TR.a₀)
            → (∀ {b h} → (TR.a₀ , (b , h)) ∈ ss → wordOf h ≡ ansW ds′ fG pa alg I eE (mmu j (minr q)) n)
            → ¬ (TR.sym + TR.a₀ ≡ f0)
            → Mts ss (map TR.fieldsLast (proj₂ cut0)) avs → All (λ e → plainE e ≡ true) (map TR.fieldsLast (proj₂ cut0))
            → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (map TR.fieldsLast (proj₂ cut0))
            → movOK t0 cN ≡ true → length t0 ≡ length cN → ¬ (x ∈ t0)
            → AtJ (vstate frF blF (call0 rest0) e m stF) (bodyAt 2) stF xw m (map (place θ) (tids (mmu {F = Kone ⊕f G} j (minr q)))) t0 avs
          callRun0 stF xw cw θ eE j q n avs e m ex xp hp ih vv C h nk cwm faL symF rd0 kidA nf0 ds pes res ok lt xt = record
            { N = CCm.CallOut.N CO + suc NK ; e′ = A.AfterOut.e′ AO ; m′ = A.AfterOut.m′ AO ; run = RUN ; tr = TRR ; ptr = A.AfterOut.ptr AO
            ; ws = A.AfterOut.ws AO ; get = A.AfterOut.get AO ; vals = A.AfterOut.vals AO ; fd = FD ; sk = SKK }
            where
              open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss)
              is₀ = map (place θ) (tids (mmu {F = Kone ⊕f G} j (minr q)))
              aw = ansW ds′ fG pa alg I eE (mmu j (minr q)) n
              σ0 = vstate frF blF (call0 rest0) e m stF
              CO : CCm.CallOut ds′ fG pa alg I g frF blF rest0 stF e m (x ∷ []) (xw ∷ []) (f0 ∷ []) true (TR.sym + i) x (cellOff wC i) c0 cw θ eE j q n
              CO = CCm.callRun ds′ fG pa alg I g frF blF rest0 stF e m (x ∷ []) (xw ∷ []) (f0 ∷ []) true (TR.sym + i) x (cellOff wC i) c0 cw θ eE j q n
                     (cong (λ w → Data.Maybe.Base.maybe′ (λ w′ → just (w′ ∷ [])) nothing w) ex) refl (CCm.by-ld ci (trans ex (cong just xp)) hp) ih vv C h
              e₂ = set (set (set e (TR.sym + i) cw) c0 aw) f0 xw
              m₂ = CCm.CallOut.m′ CO
              h₂ : LocState.halted (Mem.loc m₂) ≡ false
              h₂ = Freed.f-hlt (CCm.CallOut.fd CO)
              -- child 0's answer, read past the pointer's move
              ne-x : ¬ (TR.sym + TR.a₀ ≡ x)
              ne-x q′ = Data.Nat.Properties.<-irrefl (sym q′) (x<sym TR.a₀)
              vC : set (set e (TR.sym + i) cw) c0 aw (TR.sym + TR.a₀) ≡ just aw
              vC = subst (λ c → set (set e (TR.sym + i) cw) c0 aw c ≡ just aw) c0-eq (set-hit (set e (TR.sym + i) cw) c0 aw)
              AWe : set e₂ x xw (TR.sym + TR.a₀) ≡ just aw
              AWe = trans (set-miss e₂ x xw (TR.sym + TR.a₀) ne-x) (trans (set-miss (set (set e (TR.sym + i) cw) c0 aw) f0 xw (TR.sym + TR.a₀) nf0) vC)
              AO : A.AfterOut stF xw e₂ m₂ avs
              AO = A.afterCall stF xw aw avs e₂ m₂ (set-hit (set (set e (TR.sym + i) cw) c0 aw) f0 xw) xp AWe h₂ kidA rd0 symF faL
                     (λ jm → trans (Freed.f-miss (CCm.CallOut.fd CO) _ nk) (cwm jm)) ds pes res ok lt xt
              NK : ℕ
              NK = A.AfterOut.N AO
              σ2 = vstate frF blF rest0 e₂ m₂ stF
              -- (the one place `callRun`'s spelling of the state meets this one's)
              R0 : stepsS Pv (CCm.CallOut.N CO) σ0 ≡ σ2
              R0 = CCm.CallOut.run CO
              RUN : stepsS Pv (CCm.CallOut.N CO + suc NK) σ0 ≡ vstate frF blF (bodyAt 2) (A.AfterOut.e′ AO) (A.AfterOut.m′ AO) stF
              RUN = trans (steps-+ (CCm.CallOut.N CO) (suc NK) σ0) (trans (cong (stepsS Pv (suc NK)) R0) (A.AfterOut.run AO))
              TRR : Tr (CCm.CallOut.N CO + suc NK) σ0
              TRR = tr-+ {CCm.CallOut.N CO} {suc NK} {σ0} (CCm.CallOut.tr CO) (subst (Tr (suc NK)) (sym R0) (A.AfterOut.tr AO))
              FD : Freed m (A.AfterOut.m′ AO) is₀
              FD = subst (Freed m (A.AfterOut.m′ AO)) (Data.List.Properties.++-identityʳ is₀) (freed-trans (CCm.CallOut.fd CO) (ro-freed (A.AfterOut.ro AO) h₂))
              SKK : SK (cur m) m (A.AfterOut.m′ AO)
              SKK = sk-trans {cur m} {m} {m₂} {A.AfterOut.m′ AO} (CCm.CallOut.sk CO) (ro-sk (A.AfterOut.ro AO))
