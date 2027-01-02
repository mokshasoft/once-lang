-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Kids — plan 0.159 arm 2 B (R4c, assembly A3): ★ A NODE'S CHILDREN. Its cells
-- (`TC.tids`) are its own and its children's (`NodeVal.kidsN`: `kids-tids⁻`, `kids-tids⁺`); a child that is a node
-- has the step's hypothesis (`NodeRun.KidsIH`: `kids-ih`). At two children (`kids2`), the cells a body frees in
-- order (child 0's, the node's, child 1's) are the node's (`freed-node`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _<ᵇ_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; concatMap)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻; ∈-map⁺; ∈-map⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂; [_,_])
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit; int)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Kids (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Defs; Tm; LF; LF∙; μt; Bt; Kone; _⊕f_)
open import Once.SourcePath using (SrcPath)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-inl; sv-inr; sv-unit; envOf; normal)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minl; minr; mpair; mone)
open import Once.LinCore.CoreOpt.Recognise.Tree fmt using (kidsOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module Step)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Flat; f-id; f-one; f-b; f-pair; RecInv; nodeIn; w-bt; module Induction)
open import Once.LinCore.VCode.Arm.Recursion.Cells fmt ans bw using (module TC)
import Once.LinCore.VCode.Arm.Recursion.NodeVal
import Once.LinCore.VCode.Arm.Recursion.FoldFun
open import Once.LinCore.VCode.Arm.Recursion.NodeVal fmt ans bw using (FoldI; module FoldI)
import Once.LinCore.VCode.Arm.Recursion.NodeRun
import Once.LinCore.VCode.Arm.Recursion.BodyBase
import Once.LinCore.VCode.Arm.Monoid.Loop
import Data.Nat
import Relation.Binary.PropositionalEquality.Core

module KD {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open VRelW {FS} U wordOf using (place)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Freed; serials)
  open Once.LinCore.VCode.Arm.Recursion.BodyBase.BB fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (freed-same)
  module NRm = Once.LinCore.VCode.Arm.Recursion.NodeRun.NR fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (module Gen)

  -- the serials of placed ids
  ser-map : ∀ (θ : Id → ℕ) (A : List Id) → serials (map (place θ) A) ≡ map θ A
  ser-map θ []      = refl
  ser-map θ (y ∷ A) = cong (θ y ∷_) (ser-map θ A)

  sub-ser : ∀ (θ : Id → ℕ) {A B : List Id} → (∀ {k} → k ∈ A → k ∈ B) → ∀ {s} → s ∈ serials (map (place θ) A) → s ∈ serials (map (place θ) B)
  sub-ser θ {A} {B} h {s} m =
    let (k , mk , es) = ∈-map⁻ θ (subst (s ∈_) (ser-map θ A) m)
    in subst (s ∈_) (sym (ser-map θ B)) (subst (_∈ map θ B) (sym es) (∈-map⁺ θ (h mk)))

  -- two children
  two : ∀ {a} {X : Set a} (xs : List X) → length xs ≡ 2 → Σ X λ u → Σ X λ v → xs ≡ u ∷ v ∷ []
  two (u ∷ v ∷ []) refl = u , v , refl

  -- (L1) over a fold (`FoldI`) and the mode (`own`)
  module _ {E G} (fG : Flat G) (FI : FoldI fG E) (eE : MV E) (own : Bool) (g : CanonicalName) where
    module NVm = Once.LinCore.VCode.Arm.Recursion.NodeVal.NVG fmt ans bw fG (FoldI.ansF FI) (FoldI.cntF FI) eE using (kids-len; kidsN; mapN)
    open NVm using (kidsN; kids-len)
    module NRG = NRm.Gen fG (Once.LinCore.VCode.Arm.Recursion.FoldFun.FF.ansWI fmt ans bw {FS} U ncty wordOf ldConst fr Pv FI) own g
    open TC {FS} U ncty wordOf ldConst fr Pv fG using (tids; tidsL)

    T : Set
    T = MV (μt (Kone ⊕f G))

    -- ★ a node's cells below: a child's
    kids-tids⁻ : ∀ {H} (fH : Flat H) (x : MV (LF∙ H (μt (Kone ⊕f G)))) n {k} → k ∈ tidsL fH x
               → Σ (T × ℕ) λ vn → vn ∈ kidsN fH x n × k ∈ tids (proj₁ vn)
    kids-tids⁻ f-id x n m = (x , n) , here refl , m
    kids-tids⁻ f-one x n ()
    kids-tids⁻ f-b x n ()
    kids-tids⁻ (f-pair fa fb) (mpair x y) n {k} m =
      [ (λ m₁ → let (vn , a , b) = kids-tids⁻ fa x n m₁ in vn , ∈-++⁺ˡ a , b)
      , (λ m₂ → let (vn , a , b) = kids-tids⁻ fb y (NVm.mapN fa x n) m₂ in vn , ∈-++⁺ʳ (kidsN fa x n) a , b)
      ] (∈-++⁻ (tidsL fa x) m)

    kids-tids⁺ : ∀ {H} (fH : Flat H) (x : MV (LF∙ H (μt (Kone ⊕f G)))) n {vn k} → vn ∈ kidsN fH x n → k ∈ tids (proj₁ vn) → k ∈ tidsL fH x
    kids-tids⁺ f-id x n (here refl) m = m
    kids-tids⁺ f-one x n () m
    kids-tids⁺ f-b x n () m
    kids-tids⁺ (f-pair fa fb) (mpair x y) n {vn} mv m =
      [ (λ m₁ → ∈-++⁺ˡ (kids-tids⁺ fa x n m₁ m))
      , (λ m₂ → ∈-++⁺ʳ (tidsL fa x) (kids-tids⁺ fb y (NVm.mapN fa x n) m₂ m))
      ] (∈-++⁻ (kidsN fa x n) mv)

    -- ★ a node's cells below: its children's, in order
    tidsL-kids : ∀ {H} (fH : Flat H) (x : MV (LF∙ H (μt (Kone ⊕f G)))) n → tidsL fH x ≡ concatMap (λ vn → tids (proj₁ vn)) (kidsN fH x n)
    tidsL-kids f-id x n = sym (Data.List.Properties.++-identityʳ (tids x))
    tidsL-kids f-one x n = refl
    tidsL-kids f-b x n = refl
    tidsL-kids (f-pair fa fb) (mpair x y) n =
      trans (Relation.Binary.PropositionalEquality.Core.cong₂ _++_ (tidsL-kids fa x n) (tidsL-kids fb y (NVm.mapN fa x n)))
            (sym (Data.List.Properties.concatMap-++ (λ vn → tids (proj₁ vn)) (kidsN fa x n) _))

    -- ★ a child that is a node has the step's hypothesis
    kids-ih : ∀ {H} (fH : Flat H) (x : MV (LF∙ H (μt (Kone ⊕f G)))) n → NRG.KidsIH fH x
            → ∀ {v nc} → (v , nc) ∈ kidsN fH x n → ∀ {j q} → v ≡ mmu j (minr q) → NRG.GAtS true j q
    kids-ih f-id (mmu i (minl _)) n ih (here refl) ()
    kids-ih f-id (mmu i (minr p)) n ih (here refl) refl = ih
    kids-ih f-one x n ih () eq
    kids-ih f-b x n ih () eq
    kids-ih (f-pair fa fb) (mpair x y) n (ih₁ , ih₂) mv eq =
      [ (λ m₁ → kids-ih fa x n ih₁ m₁ eq)
      , (λ m₂ → kids-ih fb y (NVm.mapN fa x n) ih₂ m₂ eq)
      ] (∈-++⁻ (kidsN fa x n) mv)

    ------------------------------------------------------------------
    -- ★ two children
    ------------------------------------------------------------------
    module Two (i₀ l₀ : ℕ) (k2 : kidsOf G 0 ≡ i₀ ∷ l₀ ∷ []) (p : MV (LF∙ G (μt (Kone ⊕f G)))) (n : ℕ) where
      kids2 : Σ (T × ℕ) λ vn₀ → Σ (T × ℕ) λ vn₁ → kidsN fG p n ≡ vn₀ ∷ vn₁ ∷ []
      kids2 = two (kidsN fG p n) (trans (sym (kids-len fG 0 p n)) (cong length k2))

      vn₀ vn₁ : T × ℕ
      vn₀ = proj₁ kids2
      vn₁ = proj₁ (proj₂ kids2)

      ek : kidsN fG p n ≡ vn₀ ∷ vn₁ ∷ []
      ek = proj₂ (proj₂ kids2)

      in₀ : vn₀ ∈ kidsN fG p n
      in₀ = subst (vn₀ ∈_) (sym ek) (here refl)

      in₁ : vn₁ ∈ kidsN fG p n
      in₁ = subst (vn₁ ∈_) (sym ek) (there (here refl))

      -- ★ the node's cells: its own, child 0's, child 1's
      tids-two : ∀ ι → tids (mmu ι (minr p)) ≡ ι ∷ (tids (proj₁ vn₀) ++ (tids (proj₁ vn₁) ++ []))
      tids-two ι = cong (ι ∷_) (trans (tidsL-kids fG p n) (cong (concatMap (λ vn → tids (proj₁ vn))) ek))

      -- the cells freed in order: child 0's, the node's, child 1's
      ord : Id → List Id
      ord ι = tids (proj₁ vn₀) ++ (ι ∷ (tids (proj₁ vn₁) ++ []))

      ord⊆ : ∀ ι {k} → k ∈ ord ι → k ∈ tids (mmu ι (minr p))
      ord⊆ ι {k} m =
        [ (λ m₀ → there (kids-tids⁺ fG p n in₀ m₀))
        , (λ { (here e) → here e
             ; (there m′) → there (kids-tids⁺ fG p n in₁ (subst (k ∈_) (Data.List.Properties.++-identityʳ (tids (proj₁ vn₁))) m′)) })
        ] (∈-++⁻ (tids (proj₁ vn₀)) m)

      ⊆ord : ∀ ι {k} → k ∈ tids (mmu ι (minr p)) → k ∈ ord ι
      ⊆ord ι (here e) = ∈-++⁺ʳ (tids (proj₁ vn₀)) (here e)
      ⊆ord ι {k} (there m) =
        let (vn , mv , mk) = kids-tids⁻ fG p n m
        in which vn (subst (vn ∈_) ek mv) mk
        where
          which : ∀ vn → vn ∈ vn₀ ∷ vn₁ ∷ [] → k ∈ tids (proj₁ vn) → k ∈ ord ι
          which vn (here refl) mk = ∈-++⁺ˡ mk
          which vn (there (here refl)) mk = ∈-++⁺ʳ (tids (proj₁ vn₀)) (there (∈-++⁺ˡ mk))

      -- ★ the body's frees, in order, are the node's
      freed-node : ∀ (θ : Id → ℕ) ι {m₀ m₁ : Mem}
        → Freed m₀ m₁ ([] ++ (map (place θ) (tids (proj₁ vn₀)) ++ ((place θ ι ∷ []) ++ (map (place θ) (tids (proj₁ vn₁)) ++ []))))
        → Freed m₀ m₁ (map (place θ) (tids (mmu ι (minr p))))
      freed-node θ ι F =
        freed-same (sub-ser θ (⊆ord ι)) (sub-ser θ (ord⊆ ι))
          (subst (Freed _ _) (sym (trans (Data.List.Properties.map-++ (place θ) (tids (proj₁ vn₀)) _)
                                        (cong (λ r → map (place θ) (tids (proj₁ vn₀)) ++ (place θ ι ∷ r))
                                              (Data.List.Properties.map-++ (place θ) (tids (proj₁ vn₁)) []))))
                 F)

      -- ★ (L1) in the mode: owned, the node's; lent, nothing freed
      freed-nodeO : ∀ o (θ : Id → ℕ) ι {m₀ m₁ : Mem}
        → Freed m₀ m₁ ([] ++ ((if o then map (place θ) (tids (proj₁ vn₀)) else [])
                             ++ (((if o then place θ ι ∷ [] else []) ++ (if o then map (place θ) (tids (proj₁ vn₁)) else [])) ++ [])))
        → Freed m₀ m₁ (if o then map (place θ) (tids (mmu ι (minr p))) else [])
      freed-nodeO true  θ ι F = freed-node θ ι F
      freed-nodeO false θ ι F = F
