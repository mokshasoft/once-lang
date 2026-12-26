-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2C1 — plan 0.159 arm 2 B (R4c): ★ CHILD 1'S CALL PATH into its join (block 3 to
-- 5): the held names `rn₀` kept, the child folded (its word already at `sym + l`: `by-env`), the held words popped
-- into fresh names `fs₁`, then `Body2J1.afterCall1`. The words' precondition is built here: child 1's answer at
-- `sym + a₀ + 1`, a held symbol's word in its fresh name (`gets-sets-rev`, `gets-par`); the node's cell is freed, so
-- these words read no field.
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
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Body2C1 (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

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
import Once.LinCore.VCode.Arm.Recursion.Body2J1
import Data.List.Relation.Unary.All.Properties
import Data.List.Relation.Unary.Any.Properties
import Data.Nat.Base

module B2C1 {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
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
  open Once.LinCore.VCode.Arm.Recursion.BodyBase.BB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-trans; gets-sets-rev; freshL-u)


  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (tl : Answer) (lok : LitOK) (oV : OpC) where
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR; module CCm; bel-env; env-mid; env-held; gets-par; ltb-1; x<sym)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (seqI; cellOff)

    module _ (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) where
      open C.At j₀ j₁ t cut1

      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))
      fr₁ : ℕ
      fr₁ = proj₂ (proj₂ (proj₂ (proj₂ j₀)))
      fs₁ : List ℕ
      fs₁ = TR.freshL fr₁ (length rn₀)

      module _ (e₁ : N2.J₁ cut1 j₀ ≡ just j₁) where
        module J = Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
                     (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁
        open J using (V; t1)
        open JNM.JoinV V

        module CallP1 (ci : Id) (fw : ℕ → W) (FA : List ℕ) (ss : Syms) (Rd : ℕ → Set) where
          module A = J.AfterP1 ci fw FA ss Rd
          open A using (rest1; module Wd; AfterOut1; module AfterOut1)

          -- (child 1's answer at `c1`)
          c1 : ℕ
          c1 = TR.sym + (TR.a₀ + 1 * 1 + 0)

          -- the call block's code, as `ChildCall.callRun` runs it
          call1 : VCode ℕ → VCode ℕ
          call1 = CCm.callC fG C.ansW own g rn₀ (not own) (TR.sym + l) x (cellOff wC l) c1 fs₁

          -- (L1) the child's word: owned, loaded already (before the node's free, `lastT`); lent, loaded here (`ldK`)
          ldE : ∀ o (k : VCode ℕ) → (if o then k else TR.ldK l k) ≡ CCm.ldIf fG C.ansW own g (not o) (TR.sym + l) x (cellOff wC l) k
          ldE true  k = refl
          ldE false k = refl

          -- (the one place the block is compared with it)
          code3 : bodyAt 3 ≡ call1 rest1
          code3 = cong (TR.keeps rn₀) (ldE own _)

          -- (the names past the load: the child's word's own aside)
          eL : Env → W → Env
          eL e cw = CCm.envL fG C.ansW own g (not own) e (TR.sym + l) cw

          eL-miss : ∀ o (e : Env) cw k → ¬ (TR.sym + l ≡ k) → CCm.envL fG C.ansW own g o e (TR.sym + l) cw k ≡ e k
          eL-miss true  e cw k ne = Once.LinCore.VCode.Sim.Names.N.set-miss fmt ans bw {FS} ldConst e (TR.sym + l) cw k (λ q → ne (sym q))
          eL-miss false e cw k ne = refl

          c1-eq : c1 ≡ TR.sym + (TR.a₀ + 1)
          c1-eq = cong (TR.sym +_) (Data.Nat.Properties.+-identityʳ (TR.a₀ + 1))

          private
            just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
            just-inj refl = refl

          -- ★ child 1 a node: the held names kept, its call, the held words popped, the cuts' words, to the join
          callRun1 : ∀ stF xw cw θ (eE : MV E) j q n avs hws (e : Env) m
            → e x ≡ just xw → xw ≡ cellPtr ci → CCm.LdPre fG C.ansW own g e m (TR.sym + l) x (cellOff wC l) cw (not own) → gets e rn₀ ≡ just hws
            → C.NRG.GAtS true j q
            → VV (θ , LocState.heapMem (Mem.loc m) , Mem.alloc m) (mmu {F = Kone ⊕f G} j (minr q)) (cw ∷ [])
            → C.FG.CellsO m θ (mmu {F = Kone ⊕f G} j (minr q))
            → LocState.halted (Mem.loc m) ≡ false
            → (∀ {j′} → j′ ∈ FA → ⊥)
            → (∀ {k b h} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ true → ⊥)
            → (∀ {k} → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → (k Data.Nat.<ᵇ TR.b₀) ≡ true → k ≡ TR.a₀ + 1)
            → (∀ {b h} → (TR.a₀ + 1 , (b , h)) ∈ ss → wordOf h ≡ C.ansW eE (mmu j (minr q)) n)
            → (∀ {k b h n₀} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → (k Data.Nat.<ᵇ TR.b₀) ≡ false
                → TR.heldAt rn₀ (k Data.Nat.∸ TR.b₀) ≡ just n₀ → e n₀ ≡ just (wordOf h))
            → TR.sym + TR.b₀ ≤ fr₁
            → Mts ss (map TR.fieldsLast (proj₂ cut1)) avs → All (λ e → plainE e ≡ true) (map TR.fieldsLast (proj₂ cut1))
            → All (λ e → ∀ {k} → k ∈ Lowering.readsF U ncty e [] → Rd k) (map TR.fieldsLast (proj₂ cut1))
            → movOK t1 cN ≡ true → length t1 ≡ length cN → ¬ (x ∈ t1)
            → AtJ (vstate frF blF (call1 rest1) e m stF) (bodyAt 5) stF xw m (C.FG.frees θ (mmu {F = Kone ⊕f G} j (minr q))) t1 avs
          callRun1 stF xw cw θ eE j q n avs hws e m ex xp ek eg ih vv C h noFA noF rd1 kidA heldW sb ds pes res ok lt xt = record
            { N = CCm.CallOut.N CO + NK ; e′ = AfterOut1.e′ AO ; m′ = AfterOut1.m′ AO ; run = RUN ; tr = TRR ; ptr = AfterOut1.ptr AO
            ; ws = AfterOut1.ws AO ; get = AfterOut1.get AO ; vals = AfterOut1.vals AO ; fd = FD ; sk = SKK }
            where
              open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; sets-miss; gets-len)
              is₀ = C.FG.frees θ (mmu {F = Kone ⊕f G} j (minr q))
              aw = C.ansW eE (mmu j (minr q)) n
              σ0 = vstate frF blF (call1 rest1) e m stF
              lf : length fs₁ ≡ length rn₀
              lf = trans (Data.List.Properties.length-map (λ j′ → fr₁ + j′) (Data.List.Base.upTo (length rn₀))) (Data.List.Properties.length-upTo (length rn₀))
              CO : CCm.CallOut fG C.ansW own g frF blF rest1 stF e m rn₀ hws fs₁ (not own) (TR.sym + l) x (cellOff wC l) c1 cw θ eE j q n
              CO = CCm.callRun fG C.ansW own g frF blF rest1 stF e m rn₀ hws fs₁ (not own) (TR.sym + l) x (cellOff wC l) c1 cw θ eE j q n
                     eg lf ek ih vv C h
              e₁′ = set (eL e cw) c1 aw
              e₂ = Step.sets {FS} {ℕ} Data.Nat._≟_ ldConst e₁′ (Data.List.Base.reverse fs₁) (Data.List.Base.reverse hws)
              m₂ = CCm.CallOut.m′ CO
              h₂ : LocState.halted (Mem.loc m₂) ≡ false
              h₂ = Freed.f-hlt (CCm.CallOut.fd CO)
              -- (the fresh names past `fr₁`)
              fs-ge : All (fr₁ ≤_) fs₁
              fs-ge = Data.List.Relation.Unary.All.Properties.map⁺ (Data.List.Relation.Unary.All.universal (λ j′ → Data.Nat.Properties.m≤m+n fr₁ j′) _)
              fs-lt : All (_< fr₁ + length rn₀) fs₁
              fs-lt = Data.List.Relation.Unary.All.Properties.map⁺
                        (Data.List.Relation.Unary.All.Properties.applyUpTo⁺₁ (λ j′ → j′) (length rn₀) (λ {j′} lt′ → Data.Nat.Properties.+-monoʳ-< fr₁ lt′))
              low : ∀ k → k < fr₁ → e₂ k ≡ e₁′ k
              low k kl = sets-miss e₁′ (Data.List.Base.reverse fs₁) (Data.List.Base.reverse hws) k
                           (Data.List.Relation.Unary.All.tabulate (λ {d} dm q′ → Data.Nat.Properties.<-irrefl q′
                              (Data.Nat.Properties.<-≤-trans kl (Data.List.Relation.Unary.All.lookup fs-ge (Data.List.Relation.Unary.Any.Properties.reverse⁻ dm)))))
              b≤ : TR.sym + TR.b₀ ≤ fr₁ + length rn₀
              b≤ = Data.Nat.Properties.≤-trans sb (Data.Nat.Properties.m≤m+n fr₁ (length rn₀))
              x<fr : x < fr₁
              x<fr = Data.Nat.Properties.<-≤-trans (x<sym TR.b₀) sb
              c1<fr : c1 < fr₁
              c1<fr = subst (_< fr₁) (sym c1-eq)
                        (Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< TR.sym (Data.Nat.Properties.+-monoʳ-< TR.a₀ (Data.Nat.Base.s≤s (Data.Nat.Base.s≤s Data.Nat.Base.z≤n)))) sb)
              ptr₂ : e₂ x ≡ just xw
              ptr₂ = trans (low x x<fr) (trans (set-miss (eL e cw) c1 aw x (λ q′ → Data.Nat.Properties.<-irrefl q′ (subst (x <_) (sym c1-eq) (x<sym (TR.a₀ + 1)))))
                       (trans (eL-miss (not own) e cw x (λ q′ → Data.Nat.Properties.<-irrefl (sym q′) (x<sym l))) ex))
              kid₂ : e₂ c1 ≡ just aw
              kid₂ = trans (low c1 c1<fr) (set-hit (eL e cw) c1 aw)
              fsG : gets e₂ fs₁ ≡ just hws
              fsG = gets-sets-rev e₁′ fs₁ hws (freshL-u fr₁ (length rn₀)) (trans lf (sym (gets-len e rn₀ eg)))
              symN : ∀ {k b h′ n′} → (k , (b , h′)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → TR.env TR.sym fs₁ k ≡ just n′
                   → (e₂ n′ ≡ just (wordOf h′)) × Wd.NFa n′
              symN {k} {b} {h′} {n′} mk rk kf en = by (k Data.Nat.<ᵇ TR.b₀) refl
                where
                  by : ∀ t → (k Data.Nat.<ᵇ TR.b₀) ≡ t → (e₂ n′ ≡ just (wordOf h′)) × Wd.NFa n′
                  by true kb =
                    let kq = rd1 rk kf kb
                        nq = just-inj (trans (sym en) (env-mid TR.sym fs₁ k kf kb))
                        nc = trans nq (trans (cong (TR.sym +_) kq) (sym c1-eq))
                    in subst (λ n″ → e₂ n″ ≡ just (wordOf h′)) (sym nc) (trans kid₂ (cong just (sym (kidA (subst (λ k′ → (k′ , (b , h′)) ∈ ss) kq mk)))))
                       , (λ jm _ → noFA jm)
                  by false kb =
                    let hp = trans (sym (env-held TR.sym fs₁ k kf kb)) en
                        GP = gets-par e e₂ rn₀ fs₁ eg fsG (k Data.Nat.∸ TR.b₀) hp
                    in trans (proj₂ (proj₂ GP)) (heldW mk rk kf kb (proj₁ (proj₂ GP))) , (λ jm _ → noFA jm)
              Pr : Wd.WPre e₂ m₂ (fr₁ + length rn₀) []
              Pr = record
                { hf = λ ()
                ; hFA = Data.List.Relation.Unary.All.[]
                ; sym-f = λ mk rk kt → ⊥-elim (noF mk rk kt)
                ; sym-n = symN
                ; bel = bel-env TR.sym fs₁ (fr₁ + length rn₀) (Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ TR.sym (Data.Nat.Properties.m≤m+n TR.a₀ 2)) b≤) b≤ fs-lt
                ; fbb = λ jm → ⊥-elim (noFA jm)
                ; ptr = trans ptr₂ (cong just xp)
                ; xnf = λ jm _ → noFA jm
                ; xlt = Data.Nat.Properties.<-≤-trans x<fr (Data.Nat.Properties.m≤m+n fr₁ (length rn₀))
                ; cw = λ jm → ⊥-elim (noFA jm)
                ; hlt = h₂ }
              AO : AfterOut1 stF xw e₂ m₂ avs
              AO = A.afterCall1 stF xw avs e₂ m₂ Pr ptr₂ ds pes res ok lt (Data.Nat.Properties.<-≤-trans x<fr (Data.Nat.Properties.m≤m+n fr₁ (length rn₀))) xt
              NK : ℕ
              NK = AfterOut1.N AO
              σ2 = vstate frF blF rest1 e₂ m₂ stF
              -- (the one place `callRun`'s spelling of the state meets this one's; met at `VState`, D870)
              R0 : stepsS Pv (CCm.CallOut.N CO) σ0 ≡ σ2
              R0 = CCm.CallOut.run CO
              Rg : ∀ σ → σ ≡ σ2 → stepsS Pv NK σ ≡ vstate frF blF (bodyAt 5) (AfterOut1.e′ AO) (AfterOut1.m′ AO) stF
              Rg σ refl = AfterOut1.run AO
              Tg : ∀ σ → σ ≡ σ2 → Tr NK σ
              Tg σ refl = AfterOut1.tr AO
              RUN : stepsS Pv (CCm.CallOut.N CO + NK) σ0 ≡ vstate frF blF (bodyAt 5) (AfterOut1.e′ AO) (AfterOut1.m′ AO) stF
              RUN = trans (steps-+ (CCm.CallOut.N CO) NK σ0) (Rg (stepsS Pv (CCm.CallOut.N CO) σ0) R0)
              TRR : Tr (CCm.CallOut.N CO + NK) σ0
              TRR = tr-+ {CCm.CallOut.N CO} {NK} {σ0} (CCm.CallOut.tr CO) (Tg (stepsS Pv (CCm.CallOut.N CO) σ0) R0)
              FD : Freed m (AfterOut1.m′ AO) is₀
              FD = subst (Freed m (AfterOut1.m′ AO)) (Data.List.Properties.++-identityʳ is₀) (freed-trans (CCm.CallOut.fd CO) (ro-freed (AfterOut1.ro AO) h₂))
              SKK : SK (cur m) m (AfterOut1.m′ AO)
              SKK = sk-trans {cur m} {m} {m₂} {AfterOut1.m′ AO} (CCm.CallOut.sk CO) (ro-sk (AfterOut1.ro AO))
