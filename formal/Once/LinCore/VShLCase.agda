-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLCase — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ A CASE KEEPS `VShLBase`'s RUN INVARIANT (`case-ok`, `ecase-ok`),
-- given its arms' code does (the mutual induction's hypotheses). Each arm
-- is a block of no parameters, scoped by the names at the branch
-- (`arms-ok`: `Ss = D ∷ D ∷ …`); the branch reads the tag word.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLCase (fmt : TargetNum) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Maybe using (Maybe; just; nothing)
open import Data.Bool using (true)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.List.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (_⊕t_)
open import Once.LinCore.Code fmt bw using (Sh; _∣_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty; module In)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; VCode; brt)
open import Once.LinCore.VAlloc fmt using (memN)
open import Once.LinCore.VShScope fmt using (_⊆_)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VShLBase fmt bw {FSm}
open import Once.LinCore.VShLKit fmt bw {FSm}
open import Once.LinCore.VShLLoop fmt bw {FSm} using (module Lp)

module Cs (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty
  open Lp U ncty ldConst VP mr using (payload-len; payload-len′; payload-⊆)
  open In U using (CIn)

  -- ★ two arms, each a block of its own, after a branch on `t`
  arms-ok : ∀ {Ω D} t (f₁ f₂ : St → VCode ℕ × St) σ → memN t D ≡ true
          → (∀ σ′ → Run Ω (St.blks σ′) D (f₁ σ′)) → (∀ σ′ → Run Ω (St.blks σ′) D (f₂ σ′))
          → Run Ω (St.blks σ) D (brt t (proj₁ (reserve σ)) [] (proj₁ (reserve (proj₂ (reserve σ)))) []
                                , fill (proj₁ (reserve (proj₂ (reserve σ))))
                                       (vblock [] (proj₁ (f₂ (fill (proj₁ (reserve σ)) (vblock [] (proj₁ (f₁ (proj₂ (reserve (proj₂ (reserve σ))))))) (proj₂ (f₁ (proj₂ (reserve (proj₂ (reserve σ))))))))))
                                       (proj₂ (f₂ (fill (proj₁ (reserve σ)) (vblock [] (proj₁ (f₁ (proj₂ (reserve (proj₂ (reserve σ))))))) (proj₂ (f₁ (proj₂ (reserve (proj₂ (reserve σ))))))))))
  arms-ok {Ω} {D} t f₁ f₂ σ mt h₁ h₂ = run R Ss lnR efin ok
    where
      B = St.blks σ
      l₁ = length B
      σ₁ = proj₂ (reserve σ)
      l₂ = proj₁ (reserve σ₁)
      σ₂ = proj₂ (reserve σ₁)
      a₁ = f₁ σ₂
      H₁ = h₁ σ₂
      b₁ = vblock [] (proj₁ a₁)
      σ₃ = fill l₁ b₁ (proj₂ a₁)
      a₂ = f₂ σ₃
      H₂ = h₂ σ₃
      b₂ = vblock [] (proj₁ a₂)
      R₁ = Run.R H₁
      R₂ = Run.R H₂
      R = b₁ ∷ b₂ ∷ (R₁ ++ R₂)
      Ss = D ∷ D ∷ (Run.Ss H₁ ++ Run.Ss H₂)
      lnR : length Ss ≡ length R
      lnR = cong (λ n → suc (suc n)) (trans (Data.List.Properties.length-++ (Run.Ss H₁))
              (trans (cong₂ _+_ (Run.ln H₁) (Run.ln H₂)) (sym (Data.List.Properties.length-++ R₁))))
      e₁ : St.blks σ₁ ≡ B ++ (ph ∷ [])
      e₁ = res-fr {σ} {B} {[]} (fr-0 σ)
      e₂ : St.blks σ₂ ≡ B ++ (ph ∷ ph ∷ [])
      e₂ = res-fr {σ₁} {B} {ph ∷ []} e₁
      ea₁ : St.blks (proj₂ a₁) ≡ B ++ (ph ∷ ph ∷ R₁)
      ea₁ = fr-then {σ₂} {proj₂ a₁} {B} {ph ∷ ph ∷ []} {R₁} e₂ (Run.fr H₁)
      e₃ : St.blks σ₃ ≡ B ++ (b₁ ∷ ph ∷ R₁)
      e₃ = fill-at {proj₂ a₁} {B} {ph ∷ ph ∷ R₁} 0 b₁ l₁ ea₁ (+0 l₁)
      ea₂ : St.blks (proj₂ a₂) ≡ B ++ (b₁ ∷ ph ∷ (R₁ ++ R₂))
      ea₂ = fr-then {σ₃} {proj₂ a₂} {B} {b₁ ∷ ph ∷ R₁} {R₂} e₃ (Run.fr H₂)
      efin : St.blks (fill l₂ b₂ (proj₂ a₂)) ≡ B ++ R
      efin = fill-at {proj₂ a₂} {B} {b₁ ∷ ph ∷ (R₁ ++ R₂)} 1 b₂ l₂ ea₂ (len-fr {σ₁} {B} {ph ∷ []} e₁)
      ll₂ : l₂ ≡ suc l₁
      ll₂ = trans (len-fr {σ₁} {B} {ph ∷ []} e₁) (+1 l₁)
      ok : ∀ bs S → Ω bs S → AgB bs l₁ R → AgS S l₁ Ss → GoodC bs S D (brt t l₁ [] l₂ []) × GoodR bs S R Ss
      ok bs S w (eb₁ , eb₂ , aR) (s₁ , s₂ , sR) =
        gc (mt , (⊆-[] , sc-of {S = S} s₁) , (⊆-[] , sc-of {S = S} (scp-at {S = S} ll₂ s₂)))
           (∧-i (tgt-of bs l₁ [] eb₁ refl) (tgt-of bs l₂ [] (blk-at {bs = bs} ll₂ eb₂) refl)) (λ _ → refl) refl refl
        , ((refl , proj₁ G₁) ∷ (refl , proj₁ G₂) ∷ goodR-++ (proj₂ G₁) (proj₂ G₂))
        where
          G₁ = Run.ok H₁ bs S w
                 (agB-sub (b₁ ∷ b₂ ∷ []) R₁ R₂ (eb₁ , eb₂ , aR) refl (len-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂))
                 (agS-sub (D ∷ D ∷ []) (Run.Ss H₁) (Run.Ss H₂) (s₁ , s₂ , sR) refl (len-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂))
          G₂ = Run.ok H₂ bs S w
                 (agB-sub (b₁ ∷ b₂ ∷ R₁) R₂ [] (eb₁ , eb₂ , aR) (cong (λ z → b₁ ∷ b₂ ∷ (R₁ ++ z)) (sym (Data.List.Properties.++-identityʳ R₂)))
                    (len-fr {σ₃} {B} {b₁ ∷ ph ∷ R₁} e₃))
                 (agS-sub (D ∷ D ∷ Run.Ss H₁) (Run.Ss H₂) [] (s₁ , s₂ , sR) (cong (λ z → D ∷ D ∷ (Run.Ss H₁ ++ z)) (sym (Data.List.Properties.++-identityʳ (Run.Ss H₂))))
                    (trans (len-fr {σ₃} {B} {b₁ ∷ ph ∷ R₁} e₃) (cong (λ n → l₁ + suc (suc n)) (sym (Run.ln H₁)))))

  ----------------------------------------------------------------------
  -- ★★ the operand's case, the environment's
  ----------------------------------------------------------------------

  case-ok : ∀ {Ω Dk D Es A B S T} (nm : Nms (Es ∣ (A ⊕t B) ∷ S)) (c₁ : Codeᴵ (Es ∣ A ∷ S) T) (c₂ : Codeᴵ (Es ∣ B ∷ S) T) e₁ e₂ (k : Kont T) σ
          → (∀ nm′ σ′ D′ → OkN D′ nm′ → Dk ⊆ D′ → Run Ω (St.blks σ′) D′ (lowC nm′ c₁ e₁ k σ′))
          → (∀ nm′ σ′ D′ → OkN D′ nm′ → Dk ⊆ D′ → Run Ω (St.blks σ′) D′ (lowC nm′ c₂ e₂ k σ′))
          → OkN D nm → Dk ⊆ D → Run Ω (St.blks σ) D (lowC nm (case c₁ c₂) (e₁ , e₂) k σ)
  case-ok {Ω} {Dk} {D} {Es} {A} {B} {S} (v ∥ₙ (ab ∷ o)) c₁ c₂ e₁ e₂ k σ IH₁ IH₂ (ov , ((sab , lab) , oo)) dk =
    arms-ok (hd ab) (λ σ′ → lowC (v ∥ₙ (payload A ab ∷ o)) c₁ e₁ k σ′) (λ σ′ → lowC (v ∥ₙ (payload B ab ∷ o)) c₂ e₂ k σ′) σ (hd-in lab sab)
      (λ σ′ → IH₁ (v ∥ₙ (payload A ab ∷ o)) σ′ D (ov , ((payload-⊆ A sab , payload-len A B ab lab) , oo)) dk)
      (λ σ′ → IH₂ (v ∥ₙ (payload B ab ∷ o)) σ′ D (ov , ((payload-⊆ B sab , payload-len′ B A ab lab) , oo)) dk)

  ecase-ok : ∀ {Ω Dk D E₁ E₂ Es S T} (nm : Nms ((E₁ ⊕t E₂) ∷ Es ∣ S)) (c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T)
             (c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T) e₁ e₂ (k : Kont T) σ
           → (∀ nm′ σ′ D′ → OkN D′ nm′ → Dk ⊆ D′ → Run Ω (St.blks σ′) D′ (lowC nm′ c₁ e₁ k σ′))
           → (∀ nm′ σ′ D′ → OkN D′ nm′ → Dk ⊆ D′ → Run Ω (St.blks σ′) D′ (lowC nm′ c₂ e₂ k σ′))
           → OkN D nm → Dk ⊆ D → Run Ω (St.blks σ) D (lowC nm (ecase c₁ c₂) (e₁ , e₂) k σ)
  ecase-ok {Ω} {Dk} {D} {E₁} {E₂} ((e ∷ v) ∥ₙ o) c₁ c₂ e₁ e₂ k σ IH₁ IH₂ (((se , le) , ov) , oo) dk =
    arms-ok (hd e) (λ σ′ → lowC ((payload E₁ e ∷ e ∷ v) ∥ₙ o) c₁ e₁ k σ′) (λ σ′ → lowC ((payload E₂ e ∷ e ∷ v) ∥ₙ o) c₂ e₂ k σ′) σ (hd-in le se)
      (λ σ′ → IH₁ ((payload E₁ e ∷ e ∷ v) ∥ₙ o) σ′ D (((payload-⊆ E₁ se , payload-len E₁ E₂ e le) , ((se , le) , ov)) , oo) dk)
      (λ σ′ → IH₂ ((payload E₂ e ∷ e ∷ v) ∥ₙ o) σ′ D (((payload-⊆ E₂ se , payload-len′ E₂ E₁ e le) , ((se , le) , ov)) , oo) dk)
