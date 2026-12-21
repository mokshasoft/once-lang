-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Body2Fld — plan 0.159 arm 2 B (R4c, assembly A3): ★ THE NODE'S SYMBOLS' WORDS.
-- At a node seen (`Body2.NodeV`), a layer symbol (`NodeVal.nodeSyms`) below `a₀` is a field: its word is in the
-- node's cell at its offset (`fld`, through `fw`, the cell's words as a function); one from `a₀` on is a child's
-- answer (`kid`: the child `NodeVal.kidsN` names, its fold's answer). The layer's `a₀` (the slots) is the code's
-- (`TR.a₀`, the cell's width): `aEq`, decided on the layer.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Function.Base using (id)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Body2Fld (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; LTy; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; RecInv; nodeIn; w-bt; module Induction)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Machine.LoadCell fmt ans bw using (module L)
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (module EX)
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.Recursion.Slots
import Once.LinCore.VCode.Arm.Recursion.Body2

module B2F {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc)
  open VRelW {FS} U wordOf using (Rd; θR; hpR; place)
  open L {FS} U ncty wordOf ldConst fr Pv using (LitOK)
  open EX {FS} U ncty wordOf ldConst fr Pv using (OpC)
  module B2m = Once.LinCore.VCode.Arm.Recursion.Body2.B2 fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  module CA = Once.LinCore.VCode.Arm.Recursion.Slots.CellAt fmt ans bw {FS} U ncty wordOf

  module _ {G : LF} (fG : Flat G) {Γ′} (ds′ : Defs Γ′) {E : LTy} (pa : SrcPath) (alg : Tm Γ′ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (I : RecInv ds′ (Kone ⊕f G) alg) (g : CanonicalName) (x i l : ℕ) (nils nodes : List SV) (lok : LitOK) (oV : OpC)
           (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
           (nilS : normal ds′ alg (envOf E) (sv-inl sv-unit) ≡ just z)
           (nodeS : normal ds′ alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           (eE : MV E) where
    module C = B2m.Code {G} fG ds′ pa alg I g x i l nils nodes lok (λ {s} {x} {y₀} → oV {s} {x} {y₀})
    module TR = C.TR
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (wC)
    open Lowering U ncty using (cellOff)
    module NVm = Once.LinCore.VCode.Arm.Recursion.NodeVal.NV fmt ans bw ds′ pa alg fG kids nilS nodeS eE
    open Induction ds′ pa alg fG kids w-bt nilS nodeS eE using (fold)

    private
      ltb-add : ∀ a c → (a + c <ᵇ a) ≡ false
      ltb-add zero    c = refl
      ltb-add (suc a) c = ltb-add a c

      tf : true ≡ false → ⊥
      tf ()

      lt-ltb : ∀ {m n} → m < n → (m <ᵇ n) ≡ true
      lt-ltb {m} {n} lt = by (m <ᵇ n) refl (Data.Nat.Properties.<⇒<ᵇ lt)
        where
          by : ∀ t → (m <ᵇ n) ≡ t → Data.Bool.Base.T (m <ᵇ n) → (m <ᵇ n) ≡ true
          by true  e _ = e
          by false e q = ⊥-elim (subst Data.Bool.Base.T e q)

    -- ★ at one node seen, its symbols at `p`, `n`
    module NF (aEq : proj₂ (layIn G 0) ≡ TR.a₀) {R : Rd} {ι p xw} (N : B2m.NodeV {G} R ι p xw) (n : ℕ) (dw : W) where
      ci : Id
      ci = place (θR R) ι

      -- the cell's words
      fw : ℕ → W
      fw k = maybe′ id dw (hpR R (cellLoc ci (cellOff wC k)))

      -- a slot lies in the cell
      field-lt : ∀ {j s} → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (C.SO.slots fG p) j ≡ just s → j < wC
      field-lt {j} q =
        let (w , nw , sw) = C.SV′.sws-nth (C.SV′.vv-slots fG (B2m.NodeV.vp N)) q
            lt = Once.LinCore.VCode.Arm.Recursion.Slots.nth-len fmt ans bw (B2m.NodeV.wp N) nw
        in subst (j <_) (C.wp-wC N (Data.Nat.Properties.≤-trans (s≤s z≤n) lt)) lt

      -- (a slot: the cell has words)
      ne-of : ∀ {j s} → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (C.SO.slots fG p) j ≡ just s → 1 ≤ length (B2m.NodeV.wp N)
      ne-of q =
        let (w , nw , sw) = C.SV′.sws-nth (C.SV′.vv-slots fG (B2m.NodeV.vp N)) q
        in Data.Nat.Properties.≤-trans (s≤s z≤n) (Once.LinCore.VCode.Arm.Recursion.Slots.nth-len fmt ans bw (B2m.NodeV.wp N) nw)

      private
        nth-lt : ∀ {X : Set} (xs : List X) {j} → j < length xs → Σ X λ y → Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw xs j ≡ just y
        nth-lt (y ∷ ys) {zero}  _        = y , refl
        nth-lt (y ∷ ys) {suc j} (s≤s lt) = nth-lt ys lt

      -- ★ every offset of the cell holds its word
      cell-at : 1 ≤ length (B2m.NodeV.wp N) → ∀ {j} → j < wC → hpR R (cellLoc ci (cellOff wC j)) ≡ just (fw j)
      cell-at ne {j} lt =
        let e = C.wp-wC N ne
            (w , nw) = nth-lt (B2m.NodeV.wp N) (subst (j <_) (sym e) lt)
            hw = subst (λ c′ → hpR R (cellLoc ci (cellOff c′ j)) ≡ just w) e (CA.at-ord (B2m.NodeV.wp N) (B2m.NodeV.at N) nw)
        in trans hw (cong just (sym (cong (maybe′ id dw) hw)))

      -- ★ a field: its word in the cell
      fld : ∀ {k b} {h : ⟦ b ⟧b} → (k , (b , h)) ∈ NVm.nodeSyms p n → (k <ᵇ TR.a₀) ≡ true
          → (hpR R (cellLoc ci (cellOff wC k)) ≡ just (fw k)) × (fw k ≡ wordOf h)
      fld {k} m lt = by (NVm.ls-in fG 0 _ p n m)
        where
          by : ∀ {bh} → NVm.LS fG 0 (proj₂ (layIn G 0)) p n k bh → (hpR R (cellLoc ci (cellOff wC k)) ≡ just (fw k)) × (fw k ≡ wordOf (proj₂ bh))
          by (NVm.ls-field j h refl nj) =
            let (w , hw , sw) = C.field-at N nj
                fk = cong (maybe′ id dw) hw
            in trans hw (cong just (sym fk)) , trans fk sw
          by (NVm.ls-kid cn v nc ek nk) = ⊥-elim (tf (trans (sym lt) (subst (λ a → (k <ᵇ a) ≡ false) aEq (subst (λ q → (q <ᵇ proj₂ (layIn G 0)) ≡ false) (sym ek) (ltb-add (proj₂ (layIn G 0)) cn)))))

      -- ★ a child's answer
      kid : ∀ {k b} {h : ⟦ b ⟧b} → (k , (b , h)) ∈ NVm.nodeSyms p n → (k <ᵇ TR.a₀) ≡ false
          → Σ ℕ λ cn → Σ (MV (μt (Kone ⊕f G))) λ v → Σ ℕ λ nc → (k ≡ TR.a₀ + cn) × (Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (NVm.kidsN fG p n) cn ≡ just (v , nc))
              × (wordOf h ≡ wordOf {int} (er (RecOut.w (fold v nc))))
      kid {k} m ge = by (NVm.ls-in fG 0 _ p n m)
        where
          by : ∀ {bh} → NVm.LS fG 0 (proj₂ (layIn G 0)) p n k bh
             → Σ ℕ λ cn → Σ (MV (μt (Kone ⊕f G))) λ v → Σ ℕ λ nc → (k ≡ TR.a₀ + cn) × (Once.LinCore.VCode.Arm.Recursion.Slots.nth fmt ans bw (NVm.kidsN fG p n) cn ≡ just (v , nc))
                 × (wordOf (proj₂ bh) ≡ wordOf {int} (er (RecOut.w (fold v nc))))
          by (NVm.ls-field j h refl nj) = ⊥-elim (tf (trans (sym (lt-ltb (field-lt nj))) ge))
          by (NVm.ls-kid cn v nc ek nk) = cn , v , nc , trans ek (cong (_+ cn) aEq) , nk , refl

      -- ★ the layer's symbols lie below `b₀` (two children)
      sym-lt : kidsOf G 0 ≡ i ∷ l ∷ [] → ∀ {k bh} → (k , bh) ∈ NVm.nodeSyms p n → k < TR.b₀
      sym-lt k2 {k} m = by (NVm.ls-in fG 0 _ p n m)
        where
          by : ∀ {bh} → NVm.LS fG 0 (proj₂ (layIn G 0)) p n k bh → k < TR.b₀
          by (NVm.ls-field j h refl nj) = Data.Nat.Properties.<-≤-trans (field-lt nj) (Data.Nat.Properties.m≤m+n wC 2)
          by (NVm.ls-kid cn v nc ek nk) =
            subst (_< TR.b₀) (sym (trans ek (cong (_+ cn) aEq)))
              (Data.Nat.Properties.+-monoʳ-< TR.a₀
                (subst (cn <_) (trans (sym (NVm.kids-len fG 0 p n)) (cong length k2))
                  (Once.LinCore.VCode.Arm.Recursion.Slots.nth-len fmt ans bw (NVm.kidsN fG p n) nk)))
