-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.NodeRange — plan 0.159 arm 2 B (R4c, A3): ★ A TREE'S INTEGERS ARE WORDS, AND SO
-- ITS FOLD'S ANSWERS. `Once.Spec.Word`: an integer is a word, `[0, 2^bits)`; D822's nil fold (`x + 0 = x`,
-- `Fold0.nilOf-mt`) is exact only there (`Fold0.RS`). `Worded v`: every integer `v` holds is a word (its cells' and
-- closures' contents too). A worded tree's fold gives a word at every node (`ans-rv`), its normal forms being the
-- word ops' (`rngE`, decided on them): nil's answer is its normal form's, a node's its normal form's at the layer's
-- symbols, each a field (a word of the tree) or a child's answer (by the tree's induction). So the layer's
-- symbols are words (`rs-node`): what the node's nil paths ask.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; _<ᵇ_)
open import Data.Bool.Base using (Bool; true)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using ([_,_])
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int; float)

module Once.LinCore.VCode.Arm.Recursion.NodeRange (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LTy; LF∙; μt; Bt; Kone; _⊕f_; One; Zero; _⊗t_; _⊕t_; Ct; Fn; Nu)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mpair; mbase; mone; mct; mfn; mnu)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (layIn; kidsOf)
open import Once.LinCore.VCode.Arm.Recursion.Step fmt ans bw using (RecOut; module RecOut)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw
  using (Flat; f-id; f-one; f-b; f-pair; w-bt; Syms; σS; atW; nodeIn; rinv; layered; nil-mt; module Induction)
open import Once.LinCore.VCode.Arm.Recursion.Range fmt ans using (InR)
open import Once.LinCore.VCode.Arm.Recursion.Fold0 fmt ans bw using (RV; module F0; rngE)
open import Once.LinCore.VCode.Arm.Recursion.Slots fmt ans bw using (nth; module SlotsOf)
import Once.LinCore.VCode.Arm.Recursion.NodeVal

-- ★ every integer a value holds is a word
Worded : ∀ {A} → MV A → Set
Worded mone              = ⊤
Worded (mpair a b)       = Worded a × Worded b
Worded (minl a)          = Worded a
Worded (minr b)          = Worded b
Worded (mbase {int} u)   = InR u
Worded (mbase {float} x) = ⊤
Worded (mmu i v)         = Worded v
Worded (mct x)           = Worded x
Worded (mfn i c x)       = Worded x
Worded (mnu i p)         = Worded p

-- a base word's
rvb : ∀ {b} {h : ⟦ b ⟧b} → Worded (mbase h) → RV (Bt b) (mbase h)
rvb {int}   w = w
rvb {float} w = tt

rv-at : ∀ {b} (h : ⟦ b ⟧b) {A} (v : MV A) → atW h A (er v) → Worded (mbase h) → RV A v
rv-at h {Bt b′} (mbase u) refl w = rvb w
rv-at h {One} v () w
rv-at h {Zero} v () w
rv-at h {_ ⊗t _} v () w
rv-at h {_ ⊕t _} v () w
rv-at h {Ct _ _} v () w
rv-at h {Fn _ _ _ _} v () w
rv-at h {Nu _} v () w
rv-at h {μt _} v () w

-- ★ the symbols words, `Fold0.RS`
rs-of : ∀ (ss : Syms) → (∀ {k b} {h : ⟦ b ⟧b} → (k , (b , h)) ∈ ss → Worded (mbase h)) → F0.RS (σS ss)
rs-of ss hw (_ , (b , h) , m , q) = rv-at h _ q (hw m)

rv-er : ∀ (w : MV (Bt int)) → RV (Bt int) w → InR (er w)
rv-er (mbase u) r = r

nth-∈ : ∀ {X : Set} (xs : List X) {j a} → nth xs j ≡ just a → a ∈ xs
nth-∈ (x ∷ xs) {Data.Nat.Base.zero}  refl = here refl
nth-∈ (x ∷ xs) {Data.Nat.Base.suc j} q    = there (nth-∈ xs q)

module NRg {Γ} (ds : Defs Γ) {E G} (pa : SrcPath) (alg : Tm Γ E (LF∙ (Kone ⊕f G) (Bt int)) (Bt int))
           (fG : Flat G) (kids : (1 <ᵇ length (kidsOf G 0)) ≡ true) {z c : SV}
           (nilS : normal ds alg (envOf E) (sv-inl sv-unit) ≡ just z)
           (nodeS : normal ds alg (envOf E) (sv-inr (nodeIn (Bt int) G)) ≡ just c)
           (e : MV E) (rz : rngE z ≡ true) (rc : rngE c ≡ true) where
  module NVm = Once.LinCore.VCode.Arm.Recursion.NodeVal.NV fmt ans bw ds pa alg fG kids nilS nodeS e
  open NVm using (kidsN; nodeSyms; ls-in; LS; ls-field; ls-kid; node-mt)
  open Induction ds pa alg fG kids w-bt nilS nodeS e using (fold; mapL; module MapOut)
  open SlotsOf {G} using (T; Slot; sb; sk; slots)

  -- a worded payload's fields
  slot-w : ∀ {H} (fH : Flat H) (x : MV (LF∙ H T)) → Worded x → ∀ {b} {h : ⟦ b ⟧b} → sb h ∈ slots fH x → Worded (mbase h)
  slot-w f-id x w (here ())
  slot-w f-id x w (there ())
  slot-w f-one x w ()
  slot-w f-b (mbase h′) w (here refl) = w
  slot-w f-b (mbase h′) w (there ())
  slot-w (f-pair fa fb) (mpair x y) (wx , wy) m = [ slot-w fa x wx , slot-w fb y wy ] (∈-++⁻ (slots fa x) m)

  -- ★ a worded tree's answers are words
  mutual
    ans-rv : ∀ (v : MV T) n → Worded v → InR (er (RecOut.w (fold v n)))
    ans-rv (mmu i (minl mone)) n w =
      rv-er _ (proj₁ (F0.rng-of (σS []) (nil-mt ds pa alg (rinv (layered fG kids) w-bt nilS nodeS) e i n) (rs-of [] (λ ())) rz))
    ans-rv (mmu i (minr p)) n w =
      rv-er _ (proj₁ (F0.rng-of (σS (nodeSyms p n)) (node-mt i p n) (rs-of (nodeSyms p n) (λ m → sym-w p n w (ls-in fG 0 _ p n m))) rc))

    sym-w : ∀ p n → Worded p → ∀ {k bh} → LS fG 0 (proj₂ (layIn G 0)) p n k bh → Worded (mbase (proj₂ bh))
    sym-w p n w (ls-field j h _ nj) = slot-w fG p w (nth-∈ (slots fG p) nj)
    sym-w p n w (ls-kid cn v nc _ nk) = kids-rv fG p n w (nth-∈ (kidsN fG p n) nk)

    kids-rv : ∀ {H} (fH : Flat H) (x : MV (LF∙ H T)) n → Worded x → ∀ {v nc} → (v , nc) ∈ kidsN fH x n → InR (er (RecOut.w (fold v nc)))
    kids-rv f-id x n w (here refl) = ans-rv x n w
    kids-rv f-one x n w ()
    kids-rv f-b x n w ()
    kids-rv (f-pair fa fb) (mpair x y) n (wx , wy) m =
      [ kids-rv fa x n wx , kids-rv fb y (MapOut.n′ (mapL fa x n)) wy ]
        (∈-++⁻ (kidsN fa x n) m)

  -- ★ the layer's symbols are words, at a worded node
  rs-node : ∀ p n → Worded p → F0.RS (σS (nodeSyms p n))
  rs-node p n w = rs-of (nodeSyms p n) (λ m → sym-w p n w (ls-in fG 0 _ p n m))
