-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLMu — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ THE BRANCH AND JOIN (`VLower.branchJ`) AND A NODE'S LAYOUT (`muIn`,
-- `muOut`, `xchgL`) KEEP `VShLBase`'s RUN INVARIANT. The branch reserves
-- its two sides and the join, each scoped by the names at the branch
-- (`Ss = D ∷ D ∷ D ∷ …`); a side's jump to the join is of the join's
-- arity, its scope there (`ΩJ`, from the final list's join block).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLMu (fmt : TargetNum) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; take; drop; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.List.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (LF; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; module VBlock; VIns; VCode; _⨾_; jmp; brt; leave; vtag; valloc)
open import Once.LinCore.VAlloc fmt using (memN; blockAt)
open import Once.LinCore.VShScope fmt using (_⊆_; ⟨_⟩; ⊆-++ˡ)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VShLBase fmt bw {FS}
open import Once.LinCore.VShLKit fmt bw {FS}

-- ★ a μ's layout, by its layer: `1 + G` null-nil, else a cell
data LayV : LF → MuLay → Set where
  v-null : ∀ G → LayV (Kone ⊕f G) lay-null
  v-cell : ∀ {F} → LayV F lay-cell

lay-v : ∀ F → LayV F (muLay F)
lay-v Idf              = v-cell
lay-v Kone             = v-cell
lay-v Kzero            = v-cell
lay-v (Kb b)           = v-cell
lay-v (Kμ F)           = v-cell
lay-v (F ⊗f G)         = v-cell
lay-v (Idf ⊕f G)       = v-cell
lay-v (Kone ⊕f G)      = v-null G
lay-v (Kzero ⊕f G)     = v-cell
lay-v (Kb b ⊕f G)      = v-cell
lay-v (Kμ F ⊕f G)      = v-cell
lay-v ((F ⊕f H) ⊕f G)  = v-cell
lay-v ((F ⊗f H) ⊕f G)  = v-cell

module Mu (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty

  -- the join block at `J`, of `w` parameters, its scope among `D`
  JoinAt : List (VBlock ℕ) → (ℕ → List ℕ) → ℕ → ℕ → List ℕ → Set
  JoinAt bs S J w D = (Σ (VBlock ℕ) λ b → blockAt bs J ≡ just b × length (VBlock.params b) ≡ w) × S J ⊆ D

  ΩJ : Wo → ℕ → ℕ → List ℕ → Wo
  ΩJ Ω J w D bs S = Ω bs S × JoinAt bs S J w D

  -- a side of the branch, given the join's label
  ZH : Wo → ℕ → List ℕ → (ℕ → St → VCode ℕ × St) → Set
  ZH Ω w D z = ∀ J σ → Run (ΩJ Ω J w D) (St.blks σ) D (z J σ)

  -- a jump to the join, its `w` names defined
  jmpJ-ok : ∀ {bs S} {Ω : Wo} J w D D′ r → ΩJ Ω J w D bs S → length r ≡ w → r ⊆ D′ → D ⊆ D′ → GoodC bs S D′ (jmp J r)
  jmpJ-ok {bs} J w D D′ r (_ , ((b , eb , lb) , sJ)) lr sr dd = gc (sr , ⊆-tr sJ dd) (tgt-of bs J r eb (trans lr (sym lb))) (λ _ → refl) refl refl

  ----------------------------------------------------------------------
  -- ★ the branch and join
  ----------------------------------------------------------------------

  branchJ-ok : ∀ {Ω Dk D} t w z nz k σ → memN t D ≡ true → Dk ⊆ D → ZH Ω w D z → ZH Ω w D nz → KN Ω Dk w k
             → Run Ω (St.blks σ) D (branchJ t w z nz k σ)
  branchJ-ok {Ω} {Dk} {D} t w z nz k σ mt dk zh nzh kn = run R Ss lnR efin ok
    where
      B = St.blks σ
      σ₁ = proj₂ (reserve σ)
      σ₂ = proj₂ (reserve σ₁)
      σ₃ = proj₂ (reserve σ₂)
      L0 = length B
      L1 = proj₁ (reserve σ₁)
      J  = proj₁ (reserve σ₂)
      js = proj₁ (freshN w σ₃)
      σ₄ = proj₂ (freshN w σ₃)
      rz = z J σ₄
      Hz = zh J σ₄
      b0 = vblock [] (proj₁ rz)
      σ₅ = fill L0 b0 (proj₂ rz)
      rnz = nz J σ₅
      Hnz = nzh J σ₅
      b1 = vblock [] (proj₁ rnz)
      σ₆ = fill L1 b1 (proj₂ rnz)
      rk = k js σ₆
      Hk = kn js σ₆ (js ++ D) (len-freshV w (St.fresh σ₃)) (⊆-++ˡ js) (⊆-pre js dk)
      bJ = vblock js (proj₁ rk)
      Rz = Run.R Hz
      Rnz = Run.R Hnz
      Rk = Run.R Hk
      Sz = Run.Ss Hz
      Snz = Run.Ss Hnz
      Sk = Run.Ss Hk
      R = b0 ∷ b1 ∷ bJ ∷ ((Rz ++ Rnz) ++ Rk)
      Ss = D ∷ D ∷ D ∷ ((Sz ++ Snz) ++ Sk)
      len3 : ∀ {A C : Set} (x y : List A) (u v : List C) → length x ≡ length u → length y ≡ length v → length (x ++ y) ≡ length (u ++ v)
      len3 x y u v p q = trans (Data.List.Properties.length-++ x) (trans (cong₂′ p q) (sym (Data.List.Properties.length-++ u)))
        where
          cong₂′ : ∀ {a b c d : ℕ} → a ≡ c → b ≡ d → a + b ≡ c + d
          cong₂′ refl refl = refl
      lnR : length Ss ≡ length R
      lnR = cong (λ n → suc (suc (suc n))) (len3 (Sz ++ Snz) Sk (Rz ++ Rnz) Rk (len3 Sz Snz Rz Rnz (Run.ln Hz) (Run.ln Hnz)) (Run.ln Hk))
      e₁ : St.blks σ₁ ≡ B ++ (ph ∷ [])
      e₁ = res-fr {σ} {B} {[]} (fr-0 σ)
      e₂ : St.blks σ₂ ≡ B ++ (ph ∷ ph ∷ [])
      e₂ = res-fr {σ₁} {B} {ph ∷ []} e₁
      e₃ : St.blks σ₃ ≡ B ++ (ph ∷ ph ∷ ph ∷ [])
      e₃ = res-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂
      ez : St.blks (proj₂ rz) ≡ B ++ (ph ∷ ph ∷ ph ∷ Rz)
      ez = fr-then {σ₄} {proj₂ rz} {B} {ph ∷ ph ∷ ph ∷ []} {Rz} e₃ (Run.fr Hz)
      e₅ : St.blks σ₅ ≡ B ++ (b0 ∷ ph ∷ ph ∷ Rz)
      e₅ = fill-at {proj₂ rz} {B} {ph ∷ ph ∷ ph ∷ Rz} 0 b0 L0 ez (+0 L0)
      enz : St.blks (proj₂ rnz) ≡ B ++ (b0 ∷ ph ∷ ph ∷ (Rz ++ Rnz))
      enz = fr-then {σ₅} {proj₂ rnz} {B} {b0 ∷ ph ∷ ph ∷ Rz} {Rnz} e₅ (Run.fr Hnz)
      e₆ : St.blks σ₆ ≡ B ++ (b0 ∷ b1 ∷ ph ∷ (Rz ++ Rnz))
      e₆ = fill-at {proj₂ rnz} {B} {b0 ∷ ph ∷ ph ∷ (Rz ++ Rnz)} 1 b1 L1 enz (len-fr {σ₁} {B} {ph ∷ []} e₁)
      ek : St.blks (proj₂ rk) ≡ B ++ (b0 ∷ b1 ∷ ph ∷ ((Rz ++ Rnz) ++ Rk))
      ek = fr-then {σ₆} {proj₂ rk} {B} {b0 ∷ b1 ∷ ph ∷ (Rz ++ Rnz)} {Rk} e₆ (Run.fr Hk)
      efin : St.blks (fill J bJ (proj₂ rk)) ≡ B ++ R
      efin = fill-at {proj₂ rk} {B} {b0 ∷ b1 ∷ ph ∷ ((Rz ++ Rnz) ++ Rk)} 2 bJ J ek (len-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂)
      l1 : L1 ≡ suc (length B)
      l1 = trans (len-fr {σ₁} {B} {ph ∷ []} e₁) (+1 (length B))
      lJ : J ≡ suc (suc (length B))
      lJ = trans (len-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂) (+2 (length B))
      eqA : ∀ {A : Set} (x y z : List A) → (x ++ y) ++ z ≡ x ++ (y ++ z)
      eqA x y z = Data.List.Properties.++-assoc x y z
      ok : ∀ bs S → Ω bs S → AgB bs (length B) R → AgS S (length B) Ss → GoodC bs S D (brt t L0 [] L1 []) × GoodR bs S R Ss
      ok bs S wΩ (eb0 , eb1 , ebJ , aR) (s0 , s1 , sJ , sR) =
        gc (mt , (⊆-[] , sc-of {S = S} s0) , (⊆-[] , sc-of {S = S} (scp-at {S = S} l1 s1))) (∧-i (tgt-of bs L0 [] eb0 refl) (tgt-of bs L1 [] (blk-at {bs = bs} l1 eb1) refl)) (λ _ → refl) refl refl
        , ((refl , proj₁ Gz) ∷ (refl , proj₁ Gnz) ∷ (uniq-freshV w (St.fresh σ₃) , proj₁ Gk) ∷ goodR-++ (goodR-++ (proj₂ Gz) (proj₂ Gnz)) (proj₂ Gk))
        where
          aB : AgB bs (length B) R
          aB = eb0 , eb1 , ebJ , aR
          aS : AgS S (length B) Ss
          aS = s0 , s1 , sJ , sR
          wJ : ΩJ Ω J w D bs S
          wJ = wΩ , ((bJ , blk-at {bs = bs} lJ ebJ , len-freshV w (St.fresh σ₃)) , sc-of {S = S} (scp-at {S = S} lJ sJ))
          Gz = Run.ok Hz bs S wJ
                 (agB-sub (b0 ∷ b1 ∷ bJ ∷ []) Rz (Rnz ++ Rk) aB (cong (λ x → b0 ∷ b1 ∷ bJ ∷ x) (eqA Rz Rnz Rk)) (len-fr {σ₃} {B} {ph ∷ ph ∷ ph ∷ []} e₃))
                 (agS-sub (D ∷ D ∷ D ∷ []) Sz (Snz ++ Sk) aS (cong (λ x → D ∷ D ∷ D ∷ x) (eqA Sz Snz Sk)) (len-fr {σ₃} {B} {ph ∷ ph ∷ ph ∷ []} e₃))
          Gnz = Run.ok Hnz bs S wJ
                 (agB-sub (b0 ∷ b1 ∷ bJ ∷ Rz) Rnz Rk aB (cong (λ x → b0 ∷ b1 ∷ bJ ∷ x) (eqA Rz Rnz Rk)) (len-fr {σ₅} {B} {b0 ∷ ph ∷ ph ∷ Rz} e₅))
                 (agS-sub (D ∷ D ∷ D ∷ Sz) Snz Sk aS (cong (λ x → D ∷ D ∷ D ∷ x) (eqA Sz Snz Sk))
                   (trans (len-fr {σ₅} {B} {b0 ∷ ph ∷ ph ∷ Rz} e₅) (cong (λ n → length B + suc (suc (suc n))) (sym (Run.ln Hz)))))
          Gk = Run.ok Hk bs S wΩ
                 (agB-sub (b0 ∷ b1 ∷ bJ ∷ (Rz ++ Rnz)) Rk [] aB (cong (λ x → b0 ∷ b1 ∷ bJ ∷ ((Rz ++ Rnz) ++ x)) (sym (Data.List.Properties.++-identityʳ Rk))) (len-fr {σ₆} {B} {b0 ∷ b1 ∷ ph ∷ (Rz ++ Rnz)} e₆))
                 (agS-sub (D ∷ D ∷ D ∷ (Sz ++ Snz)) Sk [] aS (cong (λ x → D ∷ D ∷ D ∷ ((Sz ++ Snz) ++ x)) (sym (Data.List.Properties.++-identityʳ Sk)))
                   (trans (len-fr {σ₆} {B} {b0 ∷ b1 ∷ ph ∷ (Rz ++ Rnz)} e₆) (cong (λ n → length B + suc (suc (suc n))) (sym (len3 Sz Snz Rz Rnz (Run.ln Hz) (Run.ln Hnz))))))

  ----------------------------------------------------------------------
  -- ★ a node's layer read (`fr`: its cell freed)
  ----------------------------------------------------------------------

  private
    mem-after : ∀ D is x → memN x D ≡ true → memN x (afterL D is) ≡ true
    mem-after D is x m = _⊆_.get (after-⊇ D is) x m

    -- loads then a maybe-free: the loads' names after
    ldf-def : ∀ D p r fr n → r ⊆ afterL D (ldN p 0 r ++ freeIf fr p n)
    ldf-def D p r fr n = subst (r ⊆_) (sym (trans (after-++ D (ldN p 0 r) (freeIf fr p n)) (freeIf-after (afterL D (ldN p 0 r)) fr p n))) (ldN-def D p 0 r)

    ldf-ok : ∀ D p r fr n → memN p D ≡ true → GoodL D (ldN p 0 r ++ freeIf fr p n)
    ldf-ok D p r fr n m = goodL-++ D (ldN p 0 r) (freeIf fr p n) (ldN-ok D p 0 r m) (freeIf-ok (afterL D (ldN p 0 r)) fr p n (mem-after D (ldN p 0 r) p m))

  muOut-cell : ∀ {Ω Dk D} w fr p kk σ → memN p D ≡ true → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (muOut lay-cell w fr p kk σ)
  muOut-cell {Ω} {Dk} {D} w fr p kk σ mp dk kn =
    run-pre is (kk r σ′) (ldf-ok D p r fr (cellW lay-cell w) mp)
            (kn r σ′ (afterL D is) (len-freshV w (St.fresh σ)) (ldf-def D p r fr (cellW lay-cell w)) (⊆-tr dk (after-⊇ D is)))
    where
      r = proj₁ (freshN w σ)
      σ′ = proj₂ (freshN w σ)
      is = ldN p 0 r ++ freeIf fr p (cellW lay-cell w)

  muOut-null : ∀ {Ω Dk D} w fr p kk σ → memN p D ≡ true → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (muOut lay-null w fr p kk σ)
  muOut-null {Ω} {Dk} {D} w fr p kk σ mp dk kn = branchJ-ok p w _ _ kk σ mp dk nilH consH kn
    where
      -- (the branch's two sides, spelled as `muOut`'s)
      muOut-nil : ℕ → Nm × St → VCode ℕ × St
      muOut-nil J (r , σ′) = seqI (map (λ n → vtag n nullTag) r) (jmp J r) , σ′
      muOut-cons : ℕ → Nm × St → VCode ℕ × St
      muOut-cons J (r , σ′) = seqI (vtag (hd r) consTag ∷ ldN p 0 (cellOrd (drop 1 r)) ++ freeIf fr p (cellW lay-null w)) (jmp J r) , σ′
      nilH : ZH Ω w D (λ J σ₁ → muOut-nil J (freshN w σ₁))
      nilH J σ₁ = run-none σ′ refl (λ bs S wJ → good-seqI D (map (λ n → vtag n nullTag) r) (jmp J r) (tags-ok D nullTag r)
                    (jmpJ-ok {Ω = Ω} J w D _ r wJ (len-freshV w (St.fresh σ₁)) (tags-def D nullTag r) (after-⊇ D (map (λ n → vtag n nullTag) r))))
        where
          r = proj₁ (freshN w σ₁)
          σ′ = proj₂ (freshN w σ₁)
      consH : ZH Ω w D (λ J σ₁ → muOut-cons J (freshN w σ₁))
      consH J σ₁ = run-none σ′ refl (λ bs S wJ → good-seqI D is (jmp J r) gl (jmpJ-ok {Ω = Ω} J w D _ r wJ (len-freshV w (St.fresh σ₁)) rin (after-⊇ D is)))
        where
          r = proj₁ (freshN w σ₁)
          σ′ = proj₂ (freshN w σ₁)
          xs = cellOrd (drop 1 r)
          n = cellW lay-null w
          D₁ = hd r ∷ D
          is = vtag (hd r) consTag ∷ (ldN p 0 xs ++ freeIf fr p n)
          gl : GoodL D is
          gl = (⊆-[] , (λ _ → refl) , refl) , ldf-ok D₁ p xs fr n (∨-r (p ≡ᵇ hd r) mp)
          rin : r ⊆ afterL D is
          rin = ⊆-tr (hd-drop r) (⊆-∷ (mem-after D₁ (ldN p 0 xs ++ freeIf fr p n) (hd r) (here-m (hd r) D))
                                       (⊆-tr (cellOrd-⊇ (drop 1 r)) (ldf-def D₁ p xs fr n)))

  ----------------------------------------------------------------------
  -- ★ a node from its layer's names
  ----------------------------------------------------------------------

  muIn-cell : ∀ {Ω Dk D} w ns kk σ → ns ⊆ D → Dk ⊆ D → KN Ω Dk 1 kk → Run Ω (St.blks σ) D (muIn lay-cell w ns kk σ)
  muIn-cell {Ω} {Dk} {D} w ns kk σ sn dk kn =
    run-pre is (kk r σ′) gl (subst (λ X → Run Ω (St.blks σ) X (kk r σ′)) (sym (stN-after (c ∷ D) c 0 ns))
                              (kn r σ′ (c ∷ D) refl (⊆-∷ (here-m c D) ⊆-[]) (⊆-pre (c ∷ []) dk)))
    where
      r = proj₁ (freshN 1 σ)
      σ′ = proj₂ (freshN 1 σ)
      c = hd r
      is = valloc c (cellW lay-cell w) ∷ stN c 0 ns
      gl : GoodL D is
      gl = (⊆-[] , (λ _ → refl) , refl) , stN-ok (c ∷ D) c 0 ns (here-m c D) (⊆-pre (c ∷ []) sn)

  muIn-null : ∀ {Ω Dk D} w′ ns kk σ → length ns ≡ suc w′ → ns ⊆ D → Dk ⊆ D → KN Ω Dk 1 kk → Run Ω (St.blks σ) D (muIn lay-null (suc w′) ns kk σ)
  muIn-null {Ω} {Dk} {D} w′ ns kk σ ln sn dk kn = branchJ-ok (hd ns) 1 _ _ kk σ (hd-in ln sn) dk nilH consH kn
    where
      muIn-nil : ℕ → Nm × St → VCode ℕ × St
      muIn-nil J (r , σ′) = vtag (hd r) nullTag ⨾ jmp J r , σ′
      muIn-cons : ℕ → Nm × St → VCode ℕ × St
      muIn-cons J (r , σ′) = seqI (valloc (hd r) (cellW lay-null (suc w′)) ∷ stN (hd r) 0 (cellOrd (take (suc w′ ∸ 1) (drop 1 ns)))) (jmp J r) , σ′
      nilH : ZH Ω 1 D (λ J σ₁ → muIn-nil J (freshN 1 σ₁))
      nilH J σ₁ = run-none σ′ refl (λ bs S wJ → good-seqI D (vtag c nullTag ∷ []) (jmp J r) ((⊆-[] , (λ _ → refl) , refl) , tt)
                    (jmpJ-ok {Ω = Ω} J 1 D (c ∷ D) r wJ refl (⊆-∷ (here-m c D) ⊆-[]) (⊆-pre (c ∷ []) ⊆-refl)))
        where
          r = proj₁ (freshN 1 σ₁)
          σ′ = proj₂ (freshN 1 σ₁)
          c = hd r
      consH : ZH Ω 1 D (λ J σ₁ → muIn-cons J (freshN 1 σ₁))
      consH J σ₁ = run-none σ′ refl (λ bs S wJ → good-seqI D is (jmp J r) gl
                    (jmpJ-ok {Ω = Ω} J 1 D (afterL D is) r wJ refl rin (after-⊇ D is)))
        where
          r = proj₁ (freshN 1 σ₁)
          σ′ = proj₂ (freshN 1 σ₁)
          c = hd r
          xs = cellOrd (take (suc w′ ∸ 1) (drop 1 ns))
          is = valloc c (cellW lay-null (suc w′)) ∷ stN c 0 xs
          gl : GoodL D is
          gl = (⊆-[] , (λ _ → refl) , refl)
             , stN-ok (c ∷ D) c 0 xs (here-m c D) (⊆-pre (c ∷ []) (⊆-tr (cellOrd-⊆ (take (suc w′ ∸ 1) (drop 1 ns))) (⊆-take (suc w′ ∸ 1) (⊆-drop 1 sn))))
          rin : r ⊆ afterL D is
          rin = subst (r ⊆_) (sym (stN-after (c ∷ D) c 0 xs)) (⊆-∷ (here-m c D) ⊆-[])
