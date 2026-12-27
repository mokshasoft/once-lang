-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2Ret — plan 0.159 arm 2 B (R4c, assembly A3): ★ THE ANSWER, AT A NODE.
-- From block 5 (child 1's join reached, by either path: its `AtJ`) to the `ret` of the answer's names:
-- `Body2J1.retRun` with every hypothesis given by the join:
--   * the rest reads child 1's cut symbols only (from `b₀ + nR`): each is the join's word (`Body2.held-word` over the
--     join's `get`/`vals` at `t1`, the cuts' values `Body2Val.VC1`), found past the held names (`held-++`);
--   * the rest's values (`Body2Val.mts1`): the answer's.
-- The rest are decided on the code (`GatesR`, A1).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _*_; _<_; _≤_; _<ᵇ_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
import Data.Bool.Base
import Data.Unit
open import Data.List.Base using (List; []; _∷_; _++_; length; map; upTo)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-applyUpTo⁺; ∈-applyUpTo⁻)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.All.Properties
open import Data.List.Relation.Unary.Any using (Any)
import Data.List.Relation.Unary.Any
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Body2Ret (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mone; mbase; serial)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; sv-lit; envOf; normal)
import Data.Integer.Base
import Data.Maybe.Base
import Data.List.Base
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Machine; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; rinv; layered; nodeIn; w-bt; rec-run; module Induction; Syms; σS; atW; nil-mt)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts; Keyed; rngL; splitOK)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.Moves fmt ans bw using (movOK)
open import Once.LinCore.CoreOpt.Recognise.Recursion fmt using (Answer)
open import Once.LinCore.VCode.Arm.Recursion.NodeCode fmt bw using (module NC)
open import Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Recursion.SunkWords
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.Recursion.Slots
import Once.LinCore.VCode.Arm.Recursion.Join
import Once.LinCore.VCode.Arm.Recursion.Last
import Once.LinCore.VCode.Arm.Recursion.FoldFun
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.Body2
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI; module FoldI)
import Once.LinCore.VCode.Arm.Recursion.Body2J0
import Once.LinCore.VCode.Arm.Recursion.Body2C0
import Once.LinCore.VCode.Arm.Recursion.Body2Val
import Once.LinCore.VCode.Arm.Recursion.Body2Fld
import Once.LinCore.VCode.Arm.Recursion.Kids
import Once.LinCore.VCode.Arm.Recursion.KidCells
import Once.LinCore.VCode.Arm.Recursion.Sunk
open import Once.LinCore.VCode.Arm.Recursion.Decide using (∧-l; ∧-r; le-ok; lt-ok; allB; all-ok; all-true; rdAll; rd-ok)
import Once.LinCore.VCode.Arm.Recursion.Fold0
import Once.LinCore.VCode.Arm.Recursion.NodeRange
import Once.LinCore.VCode.Arm.Recursion.Body2S1C
import Once.LinCore.VCode.Arm.Recursion.Body2J1
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (cutSyms; BH)
import Data.Sum.Base
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
import Once.LinCore.VCode.Arm.Recursion.Sunk
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (mt-mono)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Data.Empty using (⊥; ⊥-elim)

module B2Ret {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellPtr; cellLoc)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; module Mem; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; Susp)
  open VRelW {FS} U wordOf using (VV; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC; plainE)
  open Once.LinCore.VCode.Arm.Recursion.Body2.B2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (NodeV; module NodeV)
  open Once.LinCore.VCode.Arm.Recursion.Sunk.SL fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (VWs)
  module JNM = Once.LinCore.VCode.Arm.Recursion.Join.JN fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (JoinV; module JoinV)
  open Once.LinCore.VCode.Arm.Recursion.Body2Fld.B2F fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module NF)

  module _ {G : LF} (fG : Flat G) {E : LTy} (FI : FoldI fG E) (own : Bool) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (tl : Answer) (lok : LitOK) (oV : OpC)
           (k2 : kidsOf G 0 ≡ i ∷ l ∷ []) where
    open FoldI FI using (z; c)
    module C = Once.LinCore.VCode.Arm.Recursion.Body2.B2.Code fmt ans bw {FS} U ncty wordOf ldConst fr Pv {G} fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    open C using (module N2; module TR)
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; wC)
    open Lowering U ncty using (readsF)

    private
      ltb : ∀ {m n} → (m <ᵇ n) ≡ true → m < n
      ltb {m} {n} q = Data.Nat.Properties.<ᵇ⇒< m n (subst Data.Bool.Base.T (sym q) _)

      ltb-f⁻ : ∀ {k a} → (k <ᵇ a) ≡ false → a ≤ k
      ltb-f⁻ {k} {a} q = Data.Nat.Properties.≮⇒≥ (λ lt → tf (trans (sym (lt-ltb lt)) q))
        where
          tf : true ≡ false → ⊥
          tf ()
          lt-ltb : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
          lt-ltb {m} {n} lt = by (m <ᵇ n) refl (Data.Nat.Properties.<⇒<ᵇ lt)
            where
              by : ∀ t → (m <ᵇ n) ≡ t → Data.Bool.Base.T (m <ᵇ n) → (m <ᵇ n) ≡ true
              by true  e _ = e
              by false e q′ = ⊥-elim (subst Data.Bool.Base.T e q′)

      ltb-f : ∀ {k a} → a ≤ k → (k <ᵇ a) ≡ false
      ltb-f {k} {a} le = by (k <ᵇ a) refl
        where
          by : ∀ t → (k <ᵇ a) ≡ t → (k <ᵇ a) ≡ false
          by true  e = ⊥-elim (Data.Nat.Properties.≤⇒≯ le (ltb e))
          by false e = e

      cut-in : ∀ bs us {k bh} → (k , bh) ∈ cutSyms bs us → bs ≤ k
      cut-in bs (u ∷ us) (Data.List.Relation.Unary.Any.here refl) = Data.Nat.Properties.≤-refl
      cut-in bs (u ∷ us) (Data.List.Relation.Unary.Any.there m) = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n bs) (cut-in (suc bs) us m)

      cut-lt : ∀ bs us {k bh} → (k , bh) ∈ cutSyms bs us → k < bs + length us
      cut-lt bs (u ∷ us) (Data.List.Relation.Unary.Any.here refl) =
        subst (bs <_) (sym (Data.Nat.Properties.+-suc bs (length us))) (Data.Nat.Properties.m≤m+n (suc bs) (length us))
      cut-lt bs (u ∷ us) {k} (Data.List.Relation.Unary.Any.there m) =
        subst (k <_) (sym (Data.Nat.Properties.+-suc bs (length us))) (cut-lt (suc bs) us m)

      mts-len : ∀ {ss cs avs} → Mts ss cs avs → length cs ≡ length avs
      mts-len Mts.[] = refl
      mts-len (d Mts.∷ ds) = cong suc (mts-len ds)

      avs-len : ∀ {avs us} → Once.LinCore.VCode.Arm.Recursion.Body2Val.AVs fmt ans bw avs us → length avs ≡ length us
      avs-len Once.LinCore.VCode.Arm.Recursion.Body2Val.AVs.[] = refl
      avs-len (q Once.LinCore.VCode.Arm.Recursion.Body2Val.AVs.∷ as) = cong suc (avs-len as)

      -- past the held names: the join's
      held-++ : ∀ hs t d → TR.heldAt (hs ++ t) (length hs + d) ≡ TR.heldAt t d
      held-++ []       t d = refl
      held-++ (h ∷ hs) t d = held-++ hs t d

      -- `k ∸ b` past `n` more
      sub-split : ∀ k b n → b + n ≤ k → k Data.Nat.∸ b ≡ n + (k Data.Nat.∸ (b + n))
      sub-split k b n le =
        trans (sym (Data.Nat.Properties.m+[n∸m]≡n {n} {k Data.Nat.∸ b}
                     (subst (_≤ k Data.Nat.∸ b) (Data.Nat.Properties.m+n∸m≡n b n) (Data.Nat.Properties.∸-monoˡ-≤ b le))))
              (cong (n +_) (Data.Nat.Properties.∸-+-assoc k b n))

    module _ (j₀ j₁ : N2.J) (t : N2.T) (cut1 : List SV × List SV) (e₁ : N2.J₁ cut1 j₀ ≡ just j₁)
             (R1P : ∀ (eE : MV E) → Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.R1F fmt ans bw U ncty fG FI eE own x wC i l g nils nodes cut1 (length (proj₁ (proj₂ (proj₂ (proj₂ j₀)))))) where
      open C.At j₀ j₁ t cut1

      rn₀ : List ℕ
      rn₀ = proj₁ (proj₂ (proj₂ (proj₂ j₀)))


      RdR : ℕ → Set
      RdR k = Any (λ e → k ∈ readsF e []) (proj₁ cut1)

      resR : All (λ e → ∀ {k} → k ∈ readsF e [] → RdR k) (proj₁ cut1)
      resR = Data.List.Relation.Unary.All.tabulate
               (λ {e} me {k} mk → Data.List.Relation.Unary.Any.map (λ {e′} q → subst (λ e″ → k ∈ readsF e″ []) q mk) me)

      open Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1 fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
             (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ using (V; t1)

      frn : ℕ
      frn = JNM.JoinV.frn V

      -- ★ the answer's facts on its code (A1 decides them)
      record GatesR : Set where
        field
          rdC  : ∀ {k} → RdR k → TR.b₀ + length rn₀ ≤ k
          lenH : length (proj₂ TR.split) ≤ length rn₀
          frnA : TR.sym + TR.b₀ ≤ frn
          nB   : All (_< frn) (rn₀ ++ t1)
          pesR : All (λ e → plainE e ≡ true) (proj₁ cut1)

      -- ★ (A1) decided
      gra grb grc grd gre : Bool
      gra = rdAll (λ e → readsF e []) (λ k → TR.b₀ + length rn₀ Data.Nat.≤ᵇ k) (proj₁ cut1)
      grb = length (proj₂ TR.split) Data.Nat.≤ᵇ length rn₀
      grc = TR.sym + TR.b₀ Data.Nat.≤ᵇ frn
      grd = allB (λ n′ → suc n′ Data.Nat.≤ᵇ frn) (rn₀ ++ t1)
      gre = allB plainE (proj₁ cut1)

      gatesR? : Bool
      gatesR? = gra Data.Bool.Base.∧ (grb Data.Bool.Base.∧ (grc Data.Bool.Base.∧ (grd Data.Bool.Base.∧ gre)))

      gatesR-ok : gatesR? ≡ true → GatesR
      gatesR-ok q = record
        { rdC  = λ {k} r → le-ok (TR.b₀ + length rn₀) k (rd-ok (λ e → readsF e []) (λ k → TR.b₀ + length rn₀ Data.Nat.≤ᵇ k) (proj₁ cut1) (∧-l gra q) r)
        ; lenH = le-ok (length (proj₂ TR.split)) (length rn₀) (∧-l grb q₁)
        ; frnA = le-ok (TR.sym + TR.b₀) frn (∧-l grc q₂)
        ; nB   = all-ok (λ n′ → suc n′ Data.Nat.≤ᵇ frn) (λ n′ → lt-ok n′ frn) (rn₀ ++ t1) (∧-l grd q₃)
        ; pesR = all-true plainE (proj₁ cut1) (∧-r grd q₃) }
        where
          q₁ : _ ≡ true
          q₁ = ∧-r gra q
          q₂ : _ ≡ true
          q₂ = ∧-r grb q₁
          q₃ : _ ≡ true
          q₃ = ∧-r grc q₂

      module SR (Gt : GatesR) (aEq : proj₂ (layIn G 0) ≡ TR.a₀) (eE : MV E) where
        open GatesR Gt
        open Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE using (nodeSyms)

        -- ★ block 5's words' precondition, for any reads past the held names (`Rd`: the `rets` answer's, `RdR`; a
        -- pick's test and sides)
        preR : ∀ (Rd : ℕ → Set) (rdC′ : ∀ {k} → Rd k → TR.b₀ + length rn₀ ≤ k) mE xw (θ : Id → ℕ) {ι p} (N : NodeV {G} (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) ι p xw) n
          → {avN : List (Σ LTy MV)} (eN : Mts (nodeSyms p n) nodes avN) (ky : Keyed (nodeSyms p n)) (rN : splitOK TR.const TR.early nodes ≡ true)
            (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
          → ∀ (e : Env) m → e x ≡ just xw → LocState.halted (Mem.loc m) ≡ false
          → ∀ {ws} → gets e t1 ≡ just ws
          → VWs (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1)))) ws
          → Once.LinCore.VCode.Arm.Recursion.SunkWords.SW.Words.WPre fmt ans bw {FS} U ncty wordOf ldConst fr Pv own x wC 1 (i ∷ l ∷ []) g nils nodes
              TR.sym (place θ ι) (NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw) [] lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
              ((nodeSyms p n ++ cutSyms TR.b₀ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.H fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1)) ++ cutSyms (TR.b₀ + length rn₀) (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.V1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))))
              (rn₀ ++ t1) Rd e m frn []
        preR Rd rdC′ mE xw θ {ι} {p} N n eN ky rN r0 r1 e m ex h {ws} gt vs =
          record
          { hf = λ ()
          ; hFA = Data.List.Relation.Unary.All.[]
          ; sym-f = λ _ rk lt → ⊥-elim (Data.Nat.Properties.≤⇒≯ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n wC 2) (Data.Nat.Properties.m≤m+n TR.b₀ nR)) (rdC′ rk)) (ltb lt))
          ; sym-n = λ {k} {b} {h} {n′} mk rk qa en →
              let le = rdC′ rk
                  qb = ltb-f (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n TR.b₀ nR) le)
                  hn = trans (sym (trans (C.env-held TR.sym (rn₀ ++ t1) k qa qb)
                                   (trans (cong (TR.heldAt (rn₀ ++ t1)) (sub-split k TR.b₀ nR le)) (held-++ rn₀ t1 (k Data.Nat.∸ (TR.b₀ + nR)))))) en
              in C.held-word e t1 ws (TR.b₀ + nR)
                   (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))))
                   V1s gt vs
                   (proj₂ (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1)))))
                   (cut1-of mk le) hn
              , (λ ())
          ; bel = C.bel-env TR.sym (rn₀ ++ t1) frn (Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ TR.sym (Data.Nat.Properties.m≤m+n wC 2)) frnA) frnA nB
          ; fbb = λ ()
          ; ptr = trans ex (cong just (NodeV.ex N))
          ; xnf = λ ()
          ; xlt = Data.Nat.Properties.<-≤-trans (C.x<sym TR.b₀) frnA
          ; cw = λ ()
          ; hlt = h }
          where
            ci : Id
            ci = place θ ι
            fw : ℕ → W
            fw = NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw
            nR : ℕ
            nR = length rn₀
            Hs : List BH
            Hs = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.H fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1
            V1s : List BH
            V1s = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.V1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))
            ss : Syms
            ss = (nodeSyms p n ++ cutSyms TR.b₀ Hs) ++ cutSyms (TR.b₀ + nR) V1s

            -- the held words' count: the split's
            lenEq : length (proj₂ TR.split) ≡ length Hs
            lenEq = trans (mts-len (proj₁ (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1)))) (avs-len (proj₂ (proj₂ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.VH fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1))))

            lenHs : length Hs ≤ nR
            lenHs = subst (_≤ nR) lenEq lenH

            -- a symbol the rest reads: child 1's cut's
            cut1-of : ∀ {k bh} → (k , bh) ∈ ss → TR.b₀ + nR ≤ k → (k , bh) ∈ cutSyms (TR.b₀ + nR) V1s
            cut1-of {k} {bh} mk le = by (∈-++⁻ (nodeSyms p n ++ cutSyms TR.b₀ Hs) mk)
              where
                by : ((k , bh) ∈ (nodeSyms p n ++ cutSyms TR.b₀ Hs)) Data.Sum.Base.⊎ ((k , bh) ∈ cutSyms (TR.b₀ + nR) V1s) → (k , bh) ∈ cutSyms (TR.b₀ + nR) V1s
                by (inj₂ m₂) = m₂
                by (inj₁ m₁) = ⊥-elim (by₁ (∈-++⁻ (nodeSyms p n) m₁))
                  where
                    by₁ : ((k , bh) ∈ nodeSyms p n) Data.Sum.Base.⊎ ((k , bh) ∈ cutSyms TR.b₀ Hs) → ⊥
                    by₁ (inj₁ mn) = Data.Nat.Properties.≤⇒≯ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.m≤m+n TR.b₀ nR) le)
                                      (NF.sym-lt fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw
                                        k2 mn)
                    by₁ (inj₂ mh) = Data.Nat.Properties.≤⇒≯ (Data.Nat.Properties.≤-trans (Data.Nat.Properties.+-monoʳ-≤ TR.b₀ lenHs) le) (cut-lt TR.b₀ Hs mh)

        -- ★ child 1's join reached: the answer's words, to the `ret` of their names
        stageR : ∀ mE stF xw (θ : Id → ℕ) {ι p} (N : NodeV {G} (θ , LocState.heapMem (Mem.loc mE) , Mem.alloc mE) ι p xw) n
          → {avN : List (Σ LTy MV)} (eN : Mts (nodeSyms p n) nodes avN) (ky : Keyed (nodeSyms p n)) (rN : splitOK TR.const TR.early nodes ≡ true)
            (r0 : rngL (proj₂ TR.split) ≡ true) (r1 : rngL (proj₁ TR.split) ≡ true)
          → ∀ (e : Env) m → e x ≡ just xw → LocState.halted (Mem.loc m) ≡ false
          → ∀ {ws} → gets e t1 ≡ just ws
          → VWs (proj₁ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.VC1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1)))) ws
          → Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.RetOut fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
              (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ (place θ ι)
              (NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw) []
              ((nodeSyms p n ++ cutSyms TR.b₀ (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.H fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1))
                ++ cutSyms (TR.b₀ + length rn₀) (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.V1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN (length rn₀) r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))))
              RdR stF e m (proj₁ (R1P eE ι p n eN ky rN r0 r1))
        stageR mE stF xw θ {ι} {p} N n eN ky rN r0 r1 e m ex h {ws} gt vs =
          Once.LinCore.VCode.Arm.Recursion.Body2J1.B2J1.J1.RetP.retRun fmt ans bw {FS} U ncty wordOf ldConst fr Pv fG FI own g x i l nils nodes tl lok
            (λ {s} {x} {y₀} → oV {s} {x} {y₀}) j₀ j₁ t cut1 e₁ ci fw [] ss RdR stF
            (proj₁ (R1P eE ι p n eN ky rN r0 r1))
            e m (preR RdR rdC mE xw θ N n eN ky rN r0 r1 e m ex h gt vs)
            (Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.mts1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1)))
            pesR resR
          where
            ci : Id
            ci = place θ ι
            fw : ℕ → W
            fw = NF.fw fG FI own g x i l nils nodes tl lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) eE aEq N n xw
            nR : ℕ
            nR = length rn₀
            Hs : List BH
            Hs = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.H fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1
            V1s : List BH
            V1s = Once.LinCore.VCode.Arm.Recursion.Body2Val.B2V.At.L1.V1 fmt ans bw U ncty fG FI eE own x wC i l g nils nodes ι p n eN ky rN nR r0 r1 cut1 (proj₂ (R1P eE ι p n eN ky rN r0 r1))
            ss : Syms
            ss = (nodeSyms p n ++ cutSyms TR.b₀ Hs) ++ cutSyms (TR.b₀ + nR) V1s
