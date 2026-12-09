-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLPrim — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ A PRIM KEEPS `VShLBase`'s RUN INVARIANT (`prim-ok`): a renaming hands
-- its continuation names of the result's width among the argument's; a
-- prim with code emits good instructions (`vtag`, `vlit`, a sigop shaped
-- by `VShLOp`, a closure's header) and hands on fresh names it defined;
-- a node's construction and read are `VShLMu`'s, at the layer's layout
-- (`muIn-ok`, `muOut-ok`, and the exchange `xchgL-ok`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_; _⊔_; _⊓_; _≡ᵇ_; _≤_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLPrim (fmt : TargetNum) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; replicate)
import Data.List
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.List.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (Defs; LTm; Tm; LF∙; μt; Ct; Fn; many; Sig; sdom; scod; ⌜_⌝; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_; ρl; ρl⁻; lul; lul⁻; lassoc; lassoc⁻; drop; lclo; lswap; ldist; linl; linr; lconst; lop; lIn; lOutμ; llam; llamω; llamωᶜ; lunf; lid; _∘l_; _⊗l_; lcase; lzero; lcata; liter; lapp; dup; lev; levω; lout; blift; bcopy; lend)
open import Once.LinCore.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty; module In)
open import Once.LinCore.Lower fmt bw using (nameOf; tl; idx; lentW; cmpOf; opSig)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; VIns; VCode; _⨾_; jmp; vtag; valloc; vst; vcode; vlit; vop; vnz)
open import Once.LinCore.VAlloc fmt using (memN)
open import Once.LinCore.VShScope fmt using (_⊆_; ⟨_⟩; ⊆-++ˡ)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VShLBase fmt bw {FSm}
open import Once.LinCore.VShLKit fmt bw {FSm}
open import Once.LinCore.VShLMu fmt bw {FSm}
open import Once.LinCore.VShLOp fmt bw {FSm} using (cmp-w; module Op)
open import Once.SigOp.Info using (module SigOpInfo)

-- widths of a layer at two equally wide arguments
wsz-LF : ∀ F {X Y} → wsz X ≡ wsz Y → wsz (LF∙ F X) ≡ wsz (LF∙ F Y)
wsz-LF Idf      e = e
wsz-LF Kone     e = refl
wsz-LF Kzero    e = refl
wsz-LF (Kb b)   e = refl
wsz-LF (Kμ G)   e = refl
wsz-LF (F ⊕f G) e = cong suc (cong₂ _⊔_ (wsz-LF F e) (wsz-LF G e))
wsz-LF (F ⊗f G) e = cong₂ _+_ (wsz-LF F e) (wsz-LF G e)

len-take : ∀ a b (ns : List ℕ) → length ns ≡ a + b → length (Data.List.take a ns) ≡ a
len-take a b ns q = trans (Data.List.Properties.length-take a ns)
                          (trans (cong (a ⊓_) q) (Data.Nat.Properties.m≤n⇒m⊓n≡m (Data.Nat.Properties.m≤m+n a b)))

len-drop : ∀ a b (ns : List ℕ) → length ns ≡ a + b → length (Data.List.drop a ns) ≡ b
len-drop a b ns q = trans (Data.List.Properties.length-drop a ns) (trans (cong (_∸ a) q) (Data.Nat.Properties.m+n∸m≡n a b))

rep-⊆ : ∀ {t D} n → memN t D ≡ true → replicate n t ⊆ D
rep-⊆ zero    m = ⊆-[]
rep-⊆ (suc n) m = ⊆-∷ m (rep-⊆ n m)

-- a sum's names: the tag, the payload, the padding
sumN-len : ∀ t ns M → length ns ≤ M → length (sumN t ns M) ≡ suc M
sumN-len t ns M le = cong suc (trans (Data.List.Properties.length-++ ns)
                                     (trans (cong (length ns +_) (Data.List.Properties.length-replicate (M ∸ length ns))) (Data.Nat.Properties.m+[n∸m]≡n le)))

sumN-⊆ : ∀ t ns M {D} → ns ⊆ D → sumN t ns M ⊆ (t ∷ D)
sumN-⊆ t ns M {D} s = ⊆-∷ (here-m t D) (⊆-app (⊆-pre (t ∷ []) s) (rep-⊆ (M ∸ length ns) (here-m t D)))

module Pr (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Mu U ncty ldConst VP mr
  open Lowering U ncty
  open In U using (PrimIn; inCc; inFc; inO)
  open Op ldConst using (vop-ok; vop-cmp-ok)
  open Univ using (lct)

  ----------------------------------------------------------------------
  -- ★ a node's layout, dispatched
  ----------------------------------------------------------------------

  muIn-ok : ∀ {Ω Dk D} F ns kk σ → length ns ≡ wsz (LF∙ F (μt F)) → ns ⊆ D → Dk ⊆ D → KN Ω Dk 1 kk
          → Run Ω (St.blks σ) D (muIn (muLay F) (wsz (LF∙ F (μt F))) ns kk σ)
  muIn-ok {Ω} {Dk} {D} F ns kk σ ln sn dk kn = go F (muLay F) (lay-v F) ln
    where
      go : ∀ F′ lay → LayV F′ lay → length ns ≡ wsz (LF∙ F′ (μt F′)) → Run Ω (St.blks σ) D (muIn lay (wsz (LF∙ F′ (μt F′))) ns kk σ)
      go _  _ (v-null G) l = muIn-null (wsz (LF∙ G (μt (Kone ⊕f G)))) ns kk σ l sn dk kn
      go F′ _ v-cell     l = muIn-cell (wsz (LF∙ F′ (μt F′))) ns kk σ sn dk kn

  muOut-ok : ∀ {Ω Dk D} lay w fr p kk σ → memN p D ≡ true → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (muOut lay w fr p kk σ)
  muOut-ok lay-cell w fr p kk σ mp dk kn = muOut-cell w fr p kk σ mp dk kn
  muOut-ok lay-null w fr p kk σ mp dk kn = muOut-null w fr p kk σ mp dk kn

  -- a continuation on two name lists (the exchange's)
  KN2 : Wo → List ℕ → ℕ → ℕ → (Nm → Nm → St → VCode ℕ × St) → Set
  KN2 Ω Dk w₁ w₂ k = ∀ p r σ D → length p ≡ w₁ → length r ≡ w₂ → p ⊆ D → r ⊆ D → Dk ⊆ D → Run Ω (St.blks σ) D (k p r σ)

  private
    mem-after : ∀ D is x → memN x D ≡ true → memN x (afterL D is) ≡ true
    mem-after D is x m = _⊆_.get (after-⊇ D is) x m

  -- ★ D505's exchange, at the layer's layout
  xchgL-ok : ∀ {Ω Dk D} F p l k σ → length p ≡ 1 → p ⊆ D → length l ≡ wsz (LF∙ F (μt F)) → l ⊆ D → Dk ⊆ D
           → KN2 Ω Dk 1 (wsz (LF∙ F (μt F))) k → Run Ω (St.blks σ) D (xchgL (muLay F) (wsz (LF∙ F (μt F))) p l k σ)
  xchgL-ok {Ω} {Dk} {D} F p l k σ lp sp ll sl dk kn = go F (muLay F) (lay-v F) ll kn
    where
      mp : memN (hd p) D ≡ true
      mp = hd-in lp sp
      go : ∀ F′ lay → LayV F′ lay → length l ≡ wsz (LF∙ F′ (μt F′)) → KN2 Ω Dk 1 (wsz (LF∙ F′ (μt F′))) k
         → Run Ω (St.blks σ) D (xchgL lay (wsz (LF∙ F′ (μt F′))) p l k σ)
      go F′ _ v-cell l′ kn′ =
        run-pre is (k p r σ′) gl (kn′ p r σ′ D′ lp (len-freshV w (St.fresh σ)) (⊆-tr sp (after-⊇ D is)) rin (⊆-tr dk (after-⊇ D is)))
        where
          w = wsz (LF∙ F′ (μt F′))
          r = proj₁ (freshN w σ)
          σ′ = proj₂ (freshN w σ)
          ld = ldN (hd p) 0 r
          is = ld ++ stN (hd p) 0 l
          D′ = afterL D is
          gl : GoodL D is
          gl = goodL-++ D ld (stN (hd p) 0 l) (ldN-ok D (hd p) 0 r mp)
                 (stN-ok (afterL D ld) (hd p) 0 l (mem-after D ld (hd p) mp) (⊆-tr sl (after-⊇ D ld)))
          rin : r ⊆ D′
          rin = subst (r ⊆_) (sym (trans (after-++ D ld (stN (hd p) 0 l)) (stN-after (afterL D ld) (hd p) 0 l))) (ldN-def D (hd p) 0 r)
      go _ _ (v-null G) l′ kn′ =
        muOut-null w true (hd p) (λ old σ₁ → muIn lay-null w l (λ p′ σ₂ → k p′ old σ₂) σ₁) σ mp (⊆-app sl dk) outer
        where
          w′ = wsz (LF∙ G (μt (Kone ⊕f G)))
          w = suc w′
          outer : KN Ω (l ++ Dk) w (λ old σ₁ → muIn lay-null w l (λ p′ σ₂ → k p′ old σ₂) σ₁)
          outer old σ₁ D₁ lo so d₁ =
            muIn-null w′ l (λ p′ σ₂ → k p′ old σ₂) σ₁ l′ (⊆-l l d₁) (⊆-app so (⊆-r l d₁))
              (λ p′ σ₂ D₂ lp′ sp′ d₂ → kn′ p′ old σ₂ D₂ lp′ lo sp′ (⊆-l old d₂) (⊆-r old d₂))

  ----------------------------------------------------------------------
  -- ★ code before the continuation
  ----------------------------------------------------------------------

  prim-code : ∀ {Ω Dk D w} is r f kk σ → GoodL D is → r ⊆ afterL D is → length r ≡ w → Dk ⊆ D → KN Ω Dk w kk
            → Run Ω (St.blks σ) D (pre is (kk r (record σ { fresh = f })))
  prim-code {D = D} is r f kk σ g s l dk kn = run-pre is _ g (kn r (record σ { fresh = f }) (afterL D is) l s (⊆-tr dk (after-⊇ D is)))

  -- a closure's header: its instructions good, the cell defined
  header-ok : ∀ D c w jb jc jf jo xs f → xs ⊆ D
            → GoodL D (proj₁ (header c w jb jc jf jo xs f)) × (c ∷ []) ⊆ afterL D (proj₁ (header c w jb jc jf jo xs f))
  header-ok D c w jb jc jf jo xs f s =
    ( (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m1 (⊆-∷ m1 ⊆-[]) , (λ _ → refl) , refl)
    , (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m2 (⊆-∷ (here-m n₁ D1) ⊆-[]) , (λ _ → refl) , refl)
    , (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m3 (⊆-∷ (here-m n₂ D2) ⊆-[]) , (λ _ → refl) , refl)
    , (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m4 (⊆-∷ (here-m n₃ D3) ⊆-[]) , (λ _ → refl) , refl)
    , (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m5 (⊆-∷ (here-m n₄ D4) ⊆-[]) , (λ _ → refl) , refl)
    , stN-ok D5 c hdr xs m5 (⊆-pre (n₄ ∷ n₃ ∷ n₂ ∷ n₁ ∷ c ∷ []) s) )
    , subst (λ X → (c ∷ []) ⊆ X) (sym (stN-after D5 c hdr xs)) (⊆-∷ m5 ⊆-[])
    where
      ns = proj₁ (freshV 4 f)
      n₁ = hd ns
      n₂ = hd (Data.List.drop 1 ns)
      n₃ = hd (Data.List.drop 2 ns)
      n₄ = hd (Data.List.drop 3 ns)
      D1 = c ∷ D
      D2 = n₁ ∷ D1
      D3 = n₂ ∷ D2
      D4 = n₃ ∷ D3
      D5 = n₄ ∷ D4
      m1 : memN c D1 ≡ true
      m1 = here-m c D
      m2 : memN c D2 ≡ true
      m2 = ∨-r (c ≡ᵇ n₁) m1
      m3 : memN c D3 ≡ true
      m3 = ∨-r (c ≡ᵇ n₂) m2
      m4 : memN c D4 ≡ true
      m4 = ∨-r (c ≡ᵇ n₃) m3
      m5 : memN c D5 ≡ true
      m5 = ∨-r (c ≡ᵇ n₄) m4

  hdr-code : ∀ {Ω Dk D} c w jb jc jf jo xs f kk σ → xs ⊆ D → Dk ⊆ D → KN Ω Dk 1 kk
           → Run Ω (St.blks σ) D (pre (proj₁ (header c w jb jc jf jo xs f)) (kk (c ∷ []) (record σ { fresh = proj₂ (header c w jb jc jf jo xs f) })))
  hdr-code {D = D} c w jb jc jf jo xs f kk σ s dk kn =
    prim-code (proj₁ (header c w jb jc jf jo xs f)) (c ∷ []) _ kk σ (proj₁ h) (proj₂ h) refl dk kn
    where h = header-ok D c w jb jc jf jo xs f s

  -- a sigop's code, by what `cmpOf` read
  op-code : ∀ {Ω Dk D} s ns kk σ m → cmpOf s ≡ m → length ns ≡ wsz ⌜ sdom s ⌝ → ns ⊆ D → Dk ⊆ D → KN Ω Dk (wsz ⌜ scod s ⌝) kk
          → Run Ω (St.blks σ) D (pre (proj₁ (opCode s ns (St.fresh σ) m)) (kk (proj₁ (proj₂ (opCode s ns (St.fresh σ) m)))
                                                                            (record σ { fresh = proj₂ (proj₂ (opCode s ns (St.fresh σ) m)) })))
  op-code {D = D} s ns kk σ nothing e ln sn dk kn =
    prim-code (vop s ns rs ∷ []) rs _ kk σ ((sn , (λ _ → refl) , vop-ok s ns rs ln (len-freshV (wsz ⌜ scod s ⌝) (St.fresh σ))) , tt) (⊆-++ˡ rs)
              (len-freshV (wsz ⌜ scod s ⌝) (St.fresh σ)) dk kn
    where rs = proj₁ (freshV (wsz ⌜ scod s ⌝) (St.fresh σ))
  op-code {D = D} s ns kk σ (just o) e ln sn dk kn =
    prim-code (vop (opSig s (just o)) ns (a ∷ []) ∷ vnz t a ∷ []) (t ∷ []) _ kk σ
              ((sn , (λ _ → refl) , vop-cmp-ok s o ns a ln) , (⊆-∷ (here-m a D) ⊆-[] , (λ _ → refl) , refl) , tt)
              (⊆-∷ (here-m t (a ∷ D)) ⊆-[]) (sym (cmp-w (SigOpInfo.sem (Sig.info s)) (SigOpInfo.conB (Sig.info s)) e)) dk kn
    where
      r = proj₁ (freshV 2 (St.fresh σ))
      a = hd r
      t = hd (Data.List.drop 1 r)

  ----------------------------------------------------------------------
  -- ★★ A PRIM
  ----------------------------------------------------------------------

  prim-ok : ∀ {Ω Dk D Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (ev : PrimIn ds g) a kk σ → OkW D A a → Dk ⊆ D → KN Ω Dk (wsz B) kk
          → Run Ω (St.blks σ) D (primK ds g ev a kk σ (renP g a))
  -- renamings
  prim-ok {D = D} ds (ρl {A = A}) ev a kk σ (s , l) dk kn = kn a σ D (trans l (Data.Nat.Properties.+-identityʳ (wsz A))) s dk
  prim-ok {D = D} ds (ρl⁻ {A = A}) ev a kk σ (s , l) dk kn = kn a σ D (trans l (sym (Data.Nat.Properties.+-identityʳ (wsz A)))) s dk
  prim-ok {D = D} ds lul ev a kk σ (s , l) dk kn = kn a σ D l s dk
  prim-ok {D = D} ds lul⁻ ev a kk σ (s , l) dk kn = kn a σ D l s dk
  prim-ok {D = D} ds (lassoc {A = A} {B} {C}) ev a kk σ (s , l) dk kn = kn a σ D (trans l (Data.Nat.Properties.+-assoc (wsz A) (wsz B) (wsz C))) s dk
  prim-ok {D = D} ds (lassoc⁻ {A = A} {B} {C}) ev a kk σ (s , l) dk kn = kn a σ D (trans l (sym (Data.Nat.Properties.+-assoc (wsz A) (wsz B) (wsz C)))) s dk
  prim-ok {D = D} ds drop ev a kk σ (s , l) dk kn = kn [] σ D refl ⊆-[] dk
  prim-ok {D = D} ds (lclo F {l = l′} {X = X} p) ev a kk σ (s , l) dk kn = kn a σ D (trans l (wsz-LF F {X} {Ct l′ X} refl)) s dk
  prim-ok {D = D} ds (lswap {A = A} {B}) ev a kk σ (s , l) dk kn =
    kn (Data.List.drop (wsz A) a ++ Data.List.take (wsz A) a) σ D
       (trans (Data.List.Properties.length-++ (Data.List.drop (wsz A) a)) (cong₂ _+_ (len-drop (wsz A) (wsz B) a l) (len-take (wsz A) (wsz B) a l)))
       (⊆-app (⊆-drop (wsz A) s) (⊆-take (wsz A) s)) dk
  prim-ok {D = D} ds (ldist {X = X} {A} {B}) ev a kk σ (s , l) dk kn =
    kn (Data.List.take 1 (Data.List.drop wX a) ++ Data.List.take wX a ++ Data.List.drop (suc wX) a) σ D len
       (⊆-app (⊆-take 1 (⊆-drop wX s)) (⊆-app (⊆-take wX s) (⊆-drop (suc wX) s))) dk
    where
      wX = wsz X
      M = wsz A ⊔ wsz B
      l′ : length a ≡ suc wX + M
      l′ = trans l (Data.Nat.Properties.+-suc wX M)
      len : length (Data.List.take 1 (Data.List.drop wX a) ++ Data.List.take wX a ++ Data.List.drop (suc wX) a) ≡ suc ((wX + wsz A) ⊔ (wX + wsz B))
      len = trans (Data.List.Properties.length-++ (Data.List.take 1 (Data.List.drop wX a)))
                  (cong₂ _+_ (len-take 1 M (Data.List.drop wX a) (len-drop wX (suc M) a l))
                             (trans (Data.List.Properties.length-++ (Data.List.take wX a))
                                    (trans (cong₂ _+_ (len-take wX (suc M) a l) (len-drop (suc wX) M a l′))
                                           (Data.Nat.Properties.+-distribˡ-⊔ wX (wsz A) (wsz B)))))
  -- code
  prim-ok {D = D} ds (linl {A = A} {B}) ev a kk σ (s , l) dk kn =
    prim-code (vtag t 0 ∷ []) (sumN t a (wsz A ⊔ wsz B)) _ kk σ ((⊆-[] , (λ _ → refl) , refl) , tt) (sumN-⊆ t a _ s)
              (sumN-len t a _ (subst (_≤ (wsz A ⊔ wsz B)) (sym l) (Data.Nat.Properties.m≤m⊔n (wsz A) (wsz B)))) dk kn
    where t = hd (proj₁ (freshV 1 (St.fresh σ)))
  prim-ok {D = D} ds (linr {A = A} {B}) ev a kk σ (s , l) dk kn =
    prim-code (vtag t 1 ∷ []) (sumN t a (wsz A ⊔ wsz B)) _ kk σ ((⊆-[] , (λ _ → refl) , refl) , tt) (sumN-⊆ t a _ s)
              (sumN-len t a _ (subst (_≤ (wsz A ⊔ wsz B)) (sym l) (Data.Nat.Properties.m≤n⊔m (wsz A) (wsz B)))) dk kn
    where t = hd (proj₁ (freshV 1 (St.fresh σ)))
  prim-ok {D = D} ds (lconst v) ev a kk σ (s , l) dk kn =
    prim-code (vlit d v ∷ []) (d ∷ []) _ kk σ ((⊆-[] , (λ _ → refl) , refl) , tt) (⊆-∷ (here-m d D) ⊆-[]) refl dk kn
    where d = hd (proj₁ (freshV 1 (St.fresh σ)))
  prim-ok {D = D} ds (lop s) ev a kk σ (sa , l) dk kn = op-code s a kk σ (cmpOf s) refl l sa dk kn
  prim-ok {D = D} ds (lIn {F = F}) ev a kk σ (s , l) dk kn = muIn-ok F a kk σ l s dk kn
  prim-ok {D = D} ds (lOutμ {F = F}) ev a kk σ (s , l) dk kn = muOut-ok (muLay F) (wsz (LF∙ F (μt F))) true (hd a) kk σ (hd-in l s) dk kn
  prim-ok {D = D} ds (llam {X = X} b γ) (kb , x) a kk σ (s , l) dk kn =
    hdr-code c (wsz X) (idx kb) (idx (inCc x)) (idx (inFc x)) (idx kb) a (proj₂ r) kk σ s dk kn
    where
      r = freshV 1 (St.fresh σ)
      c = hd (proj₁ r)
  prim-ok {D = D} ds (llamω {g = g} {X = X} {A} {B} b γ) (kb , x , ko) a kk σ (s , l) dk kn =
    hdr-code c (wsz X) (lentW (lct U (Fn many g A B)) kb (idx ko)) (idx (inCc x)) (idx (inFc x)) (idx ko) a (proj₂ r) kk σ s dk kn
    where
      r = freshV 1 (St.fresh σ)
      c = hd (proj₁ r)
  prim-ok {D = D} ds (llamωᶜ {g = g} {X = X} {A} {B} b₀ γ) (kb , x , ko) a kk σ (s , l) dk kn =
    hdr-code c (wsz X) (lentW (lct U (Fn many g A B)) kb (idx ko)) (idx (inCc x)) (idx (inFc x)) (idx ko) a (proj₂ r) kk σ s dk kn
    where
      r = freshV 1 (St.fresh σ)
      c = hd (proj₁ r)
  prim-ok {D = D} ds (lunf {F = F} {S = S₀}) (n , o) a kk σ (s , l) dk kn =
    hdr-code c (wsz (cty (F , S₀))) (idx (inO o n)) (idx (inCc (ncty n))) (idx (inFc (ncty n))) (idx (inO o n)) a (proj₂ r) kk σ s dk kn
    where
      r = freshV 1 (St.fresh σ)
      c = hd (proj₁ r)
  -- not a prim
  prim-ok ds lid           () a kk σ o dk kn
  prim-ok ds (f ∘l g)      () a kk σ o dk kn
  prim-ok ds (f ⊗l g)      () a kk σ o dk kn
  prim-ok ds (lcase f g)   () a kk σ o dk kn
  prim-ok ds lzero         () a kk σ o dk kn
  prim-ok ds (lcata F w alg) () a kk σ o dk kn
  prim-ok ds (liter f φ)   () a kk σ o dk kn
  prim-ok ds (lapp p)      () a kk σ o dk kn
  prim-ok ds dup           () a kk σ o dk kn
  prim-ok ds lev           () a kk σ o dk kn
  prim-ok ds levω          () a kk σ o dk kn
  prim-ok ds lout          () a kk σ o dk kn
  prim-ok ds (blift f)     () a kk σ o dk kn
  prim-ok ds bcopy         () a kk σ o dk kn
  prim-ok ds (lend b)      () a kk σ o dk kn
