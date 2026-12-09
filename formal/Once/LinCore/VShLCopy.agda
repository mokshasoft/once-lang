-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLCopy — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ A LIST'S COPY AT ITS NULL-NIL LAYOUT (`VLower.copyL lay-null`, the
-- one `lcopy` takes: a `LoopL` layer is `1 + G`) KEEPS `VShLBase`'s RUN
-- INVARIANT (`copyN-ok`). Its six blocks are scoped by the names at the
-- copy (`Ss = D ∷ …`); the loop's own state rides in parameters, fresh
-- consecutive names, so distinct (`uniq-freshV`). The payload is a word
-- or more (`w ∸ 1 ≡ suc m`: its link word read).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLCopy (fmt : TargetNum) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; replicate)
import Data.List
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.List.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; module VBlock; VIns; VCode; _⨾_; jmp; brt; leave; vtag; valloc; vst)
open import Once.LinCore.VAlloc fmt using (memN; blockAt)
open import Once.LinCore.VShScope fmt using (_⊆_)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VShLBase fmt bw {FSm}
open import Once.LinCore.VShLKit fmt bw {FSm}
open import Once.LinCore.VShLPrim fmt bw {FSm} using (len-take; len-drop)

-- `n` labels from `h`
upFrom : ℕ → ℕ → List ℕ
upFrom h zero    = []
upFrom h (suc n) = h ∷ upFrom (suc h) n

module Cp (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty

  -- `n` blocks reserved: the labels in a row, placeholders appended
  rsvN : ∀ n σ → proj₁ (reserveN n σ) ≡ upFrom (length (St.blks σ)) n × St.blks (proj₂ (reserveN n σ)) ≡ St.blks σ ++ replicate n ph
  rsvN zero    σ = refl , sym (Data.List.Properties.++-identityʳ (St.blks σ))
  rsvN (suc n) σ =
    cong (length (St.blks σ) ∷_) (trans (proj₁ ih) (cong (λ z → upFrom z n) (len-snoc (St.blks σ) ph)))
    , trans (proj₂ ih) (Data.List.Properties.++-assoc (St.blks σ) (ph ∷ []) (replicate n ph))
    where ih = rsvN n (proj₂ (reserve σ))

  -- a name list's first, when it has one
  nth0-in : ∀ {xs D m} → length xs ≡ suc m → xs ⊆ D → memN (nth xs 0) D ≡ true
  nth0-in {x ∷ xs} l s = mem-of s

  pref : ∀ P {D} → P ⊆ (P ++ D)
  pref P = ⊆-l P ⊆-refl

  mem-c : ∀ {x D} y → memN x D ≡ true → memN x (y ∷ D) ≡ true
  mem-c {x} {D} y m = mem-of (⊆-pre (y ∷ []) {x ∷ []} {D} (⊆-∷ m ⊆-[]))

  ----------------------------------------------------------------------
  -- ★★ THE COPY LOOP (null-nil)
  ----------------------------------------------------------------------

  copyN-ok : ∀ {Ω Dk D} e w m (k : Nm → St → VCode ℕ × St) σ → w ∸ 1 ≡ suc m → memN e D ≡ true → Dk ⊆ D
           → KN Ω Dk 1 k → Run Ω (St.blks σ) D (copyL lay-null e w k σ)
  copyN-ok {Ω} {Dk} {D} e w m k σ wm me dk kn = run R Ss lnR efin ok
    where
      wG = w ∸ 1
      cw = cellW lay-null w
      B = St.blks σ
      h = length B
      nsz = 11 + (wG + wG)
      ns = proj₁ (freshN nsz σ)
      σ₀ = proj₂ (freshN nsz σ)
      ls = proj₁ (reserveN 6 σ₀)
      σ₁ = proj₂ (reserveN 6 σ₀)
      rv = rsvN 6 σ₀
      r₀ = nth ns 0 ; c = nth ns 1 ; f = nth ns 2 ; pv = nth ns 3 ; s = nth ns 4
      f′ = nth ns 5 ; pv′ = nth ns 6 ; s′ = nth ns 7 ; c′ = nth ns 8 ; f″ = nth ns 9 ; x = nth ns 10
      xs = Data.List.take wG (Data.List.drop 11 ns)
      ys = Data.List.take wG (Data.List.drop (11 + wG) ns)
      L0 = nth ls 0 ; L1 = nth ls 1 ; L2 = nth ls 2 ; L3 = nth ls 3 ; L4 = nth ls 4 ; L5 = nth ls 5
      eq0 : L0 ≡ h
      eq0 = cong (λ z → nth z 0) (proj₁ rv)
      eq1 : L1 ≡ suc h
      eq1 = cong (λ z → nth z 1) (proj₁ rv)
      eq2 : L2 ≡ suc (suc h)
      eq2 = cong (λ z → nth z 2) (proj₁ rv)
      eq3 : L3 ≡ suc (suc (suc h))
      eq3 = cong (λ z → nth z 3) (proj₁ rv)
      eq4 : L4 ≡ suc (suc (suc (suc h)))
      eq4 = cong (λ z → nth z 4) (proj₁ rv)
      eq5 : L5 ≡ suc (suc (suc (suc (suc h))))
      eq5 = cong (λ z → nth z 5) (proj₁ rv)
      P  = f ∷ pv ∷ s ∷ []
      P′ = f′ ∷ pv′ ∷ s′ ∷ []
      IS₁ = ldN e 0 xs ++ valloc c cw ∷ stN c 0 xs
      IS₃ = ldN s′ 0 ys ++ valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []
      b0 = vblock [] (vtag r₀ nullTag ⨾ jmp L5 (r₀ ∷ []))
      b1 = vblock [] (seqI IS₁ (jmp L2 (c ∷ c ∷ nth xs cellLink ∷ [])))
      b2 = vblock P (brt s L4 (f ∷ []) L3 P)
      b3 = vblock P′ (seqI IS₃ (jmp L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ [])))
      b4 = vblock (f″ ∷ []) (jmp L5 (f″ ∷ []))
      σ₂ = fill L0 b0 σ₁
      σ₃ = fill L1 b1 σ₂
      σ₄ = fill L2 b2 σ₃
      σ₅ = fill L3 b3 σ₄
      σ₆ = fill L4 b4 σ₅
      H = kn (x ∷ []) σ₆ (x ∷ D) refl (pref (x ∷ [])) (⊆-pre (x ∷ []) dk)
      Rk = Run.R H
      b5 = vblock (x ∷ []) (proj₁ (k (x ∷ []) σ₆))
      R = b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ b5 ∷ Rk
      Ss = D ∷ D ∷ D ∷ D ∷ D ∷ D ∷ Run.Ss H
      lnR : length Ss ≡ length R
      lnR = cong (λ n → suc (suc (suc (suc (suc (suc n)))))) (Run.ln H)
      e₁ : St.blks σ₁ ≡ B ++ (ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ [])
      e₁ = proj₂ rv
      e₂ : St.blks σ₂ ≡ B ++ (b0 ∷ ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ [])
      e₂ = fill-at {σ₁} {B} {ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ []} 0 b0 L0 e₁ (trans eq0 (+0 h))
      e₃ : St.blks σ₃ ≡ B ++ (b0 ∷ b1 ∷ ph ∷ ph ∷ ph ∷ ph ∷ [])
      e₃ = fill-at {σ₂} {B} {b0 ∷ ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ []} 1 b1 L1 e₂ (trans eq1 (Data.Nat.Properties.+-comm 1 h))
      e₄ : St.blks σ₄ ≡ B ++ (b0 ∷ b1 ∷ b2 ∷ ph ∷ ph ∷ ph ∷ [])
      e₄ = fill-at {σ₃} {B} {b0 ∷ b1 ∷ ph ∷ ph ∷ ph ∷ ph ∷ []} 2 b2 L2 e₃ (trans eq2 (Data.Nat.Properties.+-comm 2 h))
      e₅ : St.blks σ₅ ≡ B ++ (b0 ∷ b1 ∷ b2 ∷ b3 ∷ ph ∷ ph ∷ [])
      e₅ = fill-at {σ₄} {B} {b0 ∷ b1 ∷ b2 ∷ ph ∷ ph ∷ ph ∷ []} 3 b3 L3 e₄ (trans eq3 (Data.Nat.Properties.+-comm 3 h))
      e₆ : St.blks σ₆ ≡ B ++ (b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ [])
      e₆ = fill-at {σ₅} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ ph ∷ ph ∷ []} 4 b4 L4 e₅ (trans eq4 (Data.Nat.Properties.+-comm 4 h))
      ek : St.blks (proj₂ (k (x ∷ []) σ₆)) ≡ B ++ (b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ Rk)
      ek = fr-then {σ₆} {proj₂ (k (x ∷ []) σ₆)} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ []} {Rk} e₆ (Run.fr H)
      efin : St.blks (fill L5 b5 (proj₂ (k (x ∷ []) σ₆))) ≡ B ++ R
      efin = fill-at {proj₂ (k (x ∷ []) σ₆)} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ Rk} 5 b5 L5 ek (trans eq5 (Data.Nat.Properties.+-comm 5 h))
      -- the payloads' widths
      lns : length ns ≡ 11 + (wG + wG)
      lns = len-freshV nsz (St.fresh σ)
      lxs : length xs ≡ suc m
      lxs = trans (len-take wG wG (Data.List.drop 11 ns) (len-drop 11 (wG + wG) ns lns)) wm
      lys : length ys ≡ suc m
      lys = trans (len-take wG 0 (Data.List.drop (11 + wG) ns)
                     (trans (len-drop (11 + wG) wG ns (trans lns (sym (Data.Nat.Properties.+-assoc 11 wG wG))))
                            (sym (Data.Nat.Properties.+-identityʳ wG))))
                  wm
      ok : ∀ bs S → Ω bs S → AgB bs h R → AgS S h Ss → GoodC bs S D (brt e L0 [] L1 []) × GoodR bs S R Ss
      ok bs S wΩ (eb0 , eb1 , eb2 , eb3 , eb4 , eb5 , aR) (s0 , s1 , s2 , s3 , s4 , s5 , sR) =
        gc (me , (⊆-[] , sc-of {S = S} (scp-at {S = S} eq0 s0)) , (⊆-[] , sc-of {S = S} (scp-at {S = S} eq1 s1)))
           (∧-i (tgt-of bs L0 [] (blk-at {bs = bs} eq0 eb0) refl) (tgt-of bs L1 [] (blk-at {bs = bs} eq1 eb1) refl)) (λ _ → refl) refl refl
        , ((refl , g0) ∷ (refl , g1) ∷ (uniq-freshV 3 (suc (suc (St.fresh σ))) , g2) ∷ (uniq-freshV 3 (5 + St.fresh σ) , g3)
           ∷ (refl , g4) ∷ (refl , proj₁ GH) ∷ proj₂ GH)
        where
          S2 : S L2 ⊆ D
          S2 = sc-of {S = S} (scp-at {S = S} eq2 s2)
          S5 : S L5 ⊆ D
          S5 = sc-of {S = S} (scp-at {S = S} eq5 s5)
          bt2 = blk-at {bs = bs} eq2 eb2
          bt5 = blk-at {bs = bs} eq5 eb5
          GH = Run.ok H bs S wΩ
                 (agB-sub (b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ b5 ∷ []) Rk [] (eb0 , eb1 , eb2 , eb3 , eb4 , eb5 , aR)
                    (cong (λ z → b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ b5 ∷ z) (sym (Data.List.Properties.++-identityʳ Rk)))
                    (len-fr {σ₆} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ []} e₆))
                 (agS-sub (D ∷ D ∷ D ∷ D ∷ D ∷ D ∷ []) (Run.Ss H) [] (s0 , s1 , s2 , s3 , s4 , s5 , sR)
                    (cong (λ z → D ∷ D ∷ D ∷ D ∷ D ∷ D ∷ z) (sym (Data.List.Properties.++-identityʳ (Run.Ss H))))
                    (len-fr {σ₆} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ []} e₆))
          -- Lnull
          g0 : GoodC bs S D (vtag r₀ nullTag ⨾ jmp L5 (r₀ ∷ []))
          g0 = gc (⊆-[] , (pref (r₀ ∷ []) , ⊆-pre (r₀ ∷ []) S5)) (tgt-of bs L5 (r₀ ∷ []) bt5 refl) (λ _ → refl) refl refl
          -- Lfirst
          D₁ = afterL D (ldN e 0 xs)
          j1 : GoodC bs S (c ∷ D₁) (jmp L2 (c ∷ c ∷ nth xs cellLink ∷ []))
          j1 = gc (⊆-∷ (here-m c D₁) (⊆-∷ (here-m c D₁) (⊆-∷ (mem-c {nth xs cellLink} {D₁} c (nth0-in lxs (ldN-def D e 0 xs))) ⊆-[]))
                  , ⊆-tr S2 (⊆-pre (c ∷ []) (after-⊇ D (ldN e 0 xs))))
                  (tgt-of bs L2 (c ∷ c ∷ nth xs cellLink ∷ []) bt2 refl) (λ _ → refl) refl refl
          a1 : afterL D IS₁ ≡ c ∷ D₁
          a1 = trans (after-++ D (ldN e 0 xs) (valloc c cw ∷ stN c 0 xs)) (stN-after (c ∷ D₁) c 0 xs)
          g1 : GoodC bs S D (seqI IS₁ (jmp L2 (c ∷ c ∷ nth xs cellLink ∷ [])))
          g1 = good-seqI D IS₁ _
                 (goodL-++ D (ldN e 0 xs) (valloc c cw ∷ stN c 0 xs) (ldN-ok D e 0 xs me)
                    ((⊆-[] , (λ _ → refl) , refl) , stN-ok (c ∷ D₁) c 0 xs (here-m c D₁) (⊆-pre (c ∷ []) (ldN-def D e 0 xs))))
                 (subst (λ Z → GoodC bs S Z (jmp L2 (c ∷ c ∷ nth xs cellLink ∷ []))) (sym a1) j1)
          -- L
          g2 : GoodC bs S (P ++ D) (brt s L4 (f ∷ []) L3 P)
          g2 = gc (mem-of (⊆-r (f ∷ pv ∷ []) (pref P {D}))
                  , (⊆-l (f ∷ []) (pref P {D}) , ⊆-pre P (sc-of {S = S} (scp-at {S = S} eq4 s4)))
                  , (pref P , ⊆-pre P (sc-of {S = S} (scp-at {S = S} eq3 s3))))
                  (∧-i (tgt-of bs L4 (f ∷ []) (blk-at {bs = bs} eq4 eb4) refl) (tgt-of bs L3 P (blk-at {bs = bs} eq3 eb3) refl)) (λ _ → refl) refl refl
          -- Lstep
          D₃ = P′ ++ D
          E₁ = afterL D₃ (ldN s′ 0 ys)
          ms′ : memN s′ D₃ ≡ true
          ms′ = mem-of (⊆-r (f′ ∷ pv′ ∷ []) (pref P′ {D}))
          mpv′ : memN pv′ E₁ ≡ true
          mpv′ = mem-of (⊆-tr (⊆-r (f′ ∷ []) (pref P′ {D})) (after-⊇ D₃ (ldN s′ 0 ys)))
          mf′ : memN f′ E₁ ≡ true
          mf′ = mem-of (⊆-tr (pref P′ {D}) (after-⊇ D₃ (ldN s′ 0 ys)))
          j3 : GoodC bs S (c′ ∷ E₁) (jmp L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ []))
          j3 = gc (⊆-∷ (mem-c {f′} {E₁} c′ mf′) (⊆-∷ (here-m c′ E₁) (⊆-∷ (mem-c {nth ys cellLink} {E₁} c′ (nth0-in lys (ldN-def D₃ s′ 0 ys))) ⊆-[]))
                  , ⊆-tr S2 (⊆-pre (c′ ∷ []) (⊆-tr (⊆-pre P′ ⊆-refl) (after-⊇ D₃ (ldN s′ 0 ys)))))
                  (tgt-of bs L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ []) bt2 refl) (λ _ → refl) refl refl
          a3 : afterL D₃ IS₃ ≡ c′ ∷ E₁
          a3 = trans (after-++ D₃ (ldN s′ 0 ys) (valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []))
                 (trans (after-++ (c′ ∷ E₁) (stN c′ 0 ys) (vst pv′ cellLink c′ ∷ [])) (stN-after (c′ ∷ E₁) c′ 0 ys))
          gv : GoodL (afterL (c′ ∷ E₁) (stN c′ 0 ys)) (vst pv′ cellLink c′ ∷ [])
          gv = subst (λ Z → GoodL Z (vst pv′ cellLink c′ ∷ [])) (sym (stN-after (c′ ∷ E₁) c′ 0 ys))
                 ((⊆-∷ (mem-c {pv′} {E₁} c′ mpv′) (⊆-∷ (here-m c′ E₁) ⊆-[]) , (λ _ → refl) , refl) , tt)
          g3 : GoodC bs S D₃ (seqI IS₃ (jmp L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ [])))
          g3 = good-seqI D₃ IS₃ _
                 (goodL-++ D₃ (ldN s′ 0 ys) (valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []) (ldN-ok D₃ s′ 0 ys ms′)
                    ((⊆-[] , (λ _ → refl) , refl)
                    , goodL-++ (c′ ∷ E₁) (stN c′ 0 ys) (vst pv′ cellLink c′ ∷ [])
                        (stN-ok (c′ ∷ E₁) c′ 0 ys (here-m c′ E₁) (⊆-pre (c′ ∷ []) (ldN-def D₃ s′ 0 ys))) gv))
                 (subst (λ Z → GoodC bs S Z (jmp L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ []))) (sym a3) j3)
          -- Lend
          g4 : GoodC bs S (f″ ∷ D) (jmp L5 (f″ ∷ []))
          g4 = gc (pref (f″ ∷ []) , ⊆-pre (f″ ∷ []) S5) (tgt-of bs L5 (f″ ∷ []) bt5 refl) (λ _ → refl) refl refl
