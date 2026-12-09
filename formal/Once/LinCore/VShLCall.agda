-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLCall — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ CALLS, A CELL'S CODE WORDS, A LIST'S COPY KEEP `VShLBase`'s RUN
-- INVARIANT: `callK-ok` (fresh result names, the call, the rest on them),
-- then each instruction (`call-ok` over `CallH`: a direct call of block
-- `idx p`, of its key's widths, passes the check — `VShProg.callOK-at`
-- with `VShBF.callee-all`; `icall-ok`, `icallω-ok`, `iobs-ok`, `ccopy-ok`,
-- `ncopy-ok`, `cfree-ok`, `nfree-ok`, `lcopy-ok`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLCall (fmt : TargetNum) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (Bool; true; false)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit using (⊤; tt)
import Data.List.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (LTy; One; μt; Nu; Fn; once; many; _⊗t_; Defs; LF∙; LoopL; l-list; l-nat)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Code fmt bw using (Sh; _∣_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty; allK; module In)
open import Once.LinCore.VCode fmt using (VFun; VIns; VCode; vcall; vcallc)
open import Once.LinCore.VAlloc fmt using (memN; useI; defI)
open import Once.LinCore.VCheckSound fmt using (callOK)
open import Once.LinCore.VShScope fmt using (_⊆_)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VShLBase fmt bw {FSm}
open import Once.LinCore.VShLKit fmt bw {FSm}
open import Once.LinCore.VShLCopy fmt bw {FSm} using (module Cp)

module Cl (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty
  open Cp U ncty ldConst VP mr using (copyN-ok; pref)
  open In U using (IIn)

  -- the rest on the top operand renamed
  kn-top : ∀ {Ω Dk D Es A B S} (nm : Nms (Es ∣ A ∷ S)) (k : Kont (Es ∣ B ∷ S)) → KH Ω Dk k → OkN D nm → Dk ⊆ D
         → KN Ω D (wsz B) (λ rs → k (withTop nm rs))
  kn-top (v ∥ₙ (a ∷ o)) k kh (ov , (_ , oo)) dk rs σ D′ lr sr dd =
    kh (v ∥ₙ (rs ∷ o)) σ D′ (okA-wk dd ov , ((sr , lr) , okA-wk dd oo)) (⊆-tr dk dd)

  ----------------------------------------------------------------------
  -- ★ a call's result: fresh names, the call, the rest on them
  ----------------------------------------------------------------------

  callK-ok : ∀ {Ω Dk D} (i : Nm → VIns ℕ) w kk σ
           → (∀ rs → length rs ≡ w → GoodI D (i rs)) → (∀ rs → defI (i rs) ≡ rs)
           → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (callK i w kk σ)
  callK-ok {Ω} {Dk} {D} i w kk σ gi di dk kn =
    run-pre (i rs ∷ []) (kk rs (proj₂ (freshN w σ))) (gi rs lr , tt)
      (subst (λ Z → Run Ω (St.blks σ) (Z ++ D) (kk rs (proj₂ (freshN w σ)))) (sym (di rs))
             (kn rs (proj₂ (freshN w σ)) (rs ++ D) lr (pref rs {D}) (⊆-pre rs dk)))
    where
      rs = proj₁ (freshN w σ)
      lr : length rs ≡ w
      lr = len-freshV w (St.fresh σ)

  ----------------------------------------------------------------------
  -- ★★ each call
  ----------------------------------------------------------------------

  call-ok : ∀ {Ω Dk D σ Es S} (κ : Key σ) (ev : IIn (call {σ} {Es} {S} κ)) (nm : Nms (BSig.top σ ⊳ Es ∣ BSig.dom σ ∷ S))
            (k : Kont (BSig.top σ ⊳ Es ∣ BSig.cod σ ∷ S)) σ₀ → OkN D nm → Dk ⊆ D → KH Ω Dk k
          → Run Ω (St.blks σ₀) D (lowI nm (call κ) ev k σ₀)
  call-ok {Ω} {Dk} {D} {bsig nothing A B} κ ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , ((sa , la) , oo)) dk kh =
    callK-ok (vcall (nameOf (idx ev)) a) (wsz B) _ σ₀
      (λ rs lr → sa , (λ ch → ch ev a rs la lr) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (ov , ((sa , la) , oo)) dk)
  call-ok {Ω} {Dk} {D} {bsig (just E) A B} κ ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    callK-ok (vcall (nameOf (idx ev)) (e ++ a)) (wsz B) _ σ₀
      (λ rs lr → ⊆-app se sa , (λ ch → ch ev (e ++ a) rs (trans (Data.List.Properties.length-++ e) (cong₂ _+_ le la)) lr) , refl)
      (λ _ → refl) ⊆-refl
      (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)

  icall-ok : ∀ {Ω Dk D Es g A B S} ev (nm : Nms (Es ∣ (Fn once g A B ⊗t A) ∷ S)) (k : Kont (Es ∣ B ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm icall ev k σ₀)
  icall-ok {B = B} ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd a) 4 a) (wsz B) _ σ₀ (λ rs lr → ⊆-∷ (hd-in la sa) sa , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (ov , ((sa , la) , oo)) dk)

  icallω-ok : ∀ {Ω Dk D Es g A B S} ev (nm : Nms (Fn many g A B ∷ Es ∣ A ∷ S)) (k : Kont (Fn many g A B ∷ Es ∣ B ∷ S)) σ₀
            → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm icallω ev k σ₀)
  icallω-ok {B = B} ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd e) 1 (e ++ a)) (wsz B) _ σ₀ (λ rs lr → ⊆-∷ (hd-in le se) (⊆-app se sa) , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)

  iobs-ok : ∀ {Ω Dk D Γ} (ds : Defs Γ) {Es F S} ev (nm : Nms (Es ∣ Nu F ∷ S)) (k : Kont (Es ∣ LF∙ F (Nu F) ∷ S)) σ₀
          → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm (iobs ds) ev k σ₀)
  iobs-ok ds {F = F} ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd a) 1 a) (wsz (LF∙ F (Nu F))) _ σ₀ (λ rs lr → ⊆-∷ (hd-in la sa) sa , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (ov , ((sa , la) , oo)) dk)

  ccopy-ok : ∀ {Ω Dk D Es κ g A B S} ev (nm : Nms (Fn κ g A B ∷ Es ∣ One ∷ S)) (k : Kont (Fn κ g A B ∷ Es ∣ Fn κ g A B ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm ccopy ev k σ₀)
  ccopy-ok ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd e) 2 e) 1 _ σ₀ (λ rs lr → ⊆-∷ (hd-in le se) se , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)

  ncopy-ok : ∀ {Ω Dk D Es F S} ev (nm : Nms (Nu F ∷ Es ∣ One ∷ S)) (k : Kont (Nu F ∷ Es ∣ Nu F ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm ncopy ev k σ₀)
  ncopy-ok ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd e) 2 e) 1 _ σ₀ (λ rs lr → ⊆-∷ (hd-in le se) se , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)

  -- a cell freed through its code word 3: nothing defined
  free-ok : ∀ {Ω Dk D Es X S} (v : All (λ _ → Nm) Es) a (o : All (λ _ → Nm) S) (k : Kont (Es ∣ One ∷ S)) σ₀
          → OkA D v → OkW D X a → wsz X ≡ 1 → OkA D o → Dk ⊆ D → KH Ω Dk k
          → Run Ω (St.blks σ₀) D (pre (vcallc (hd a) 3 a [] ∷ []) (k (v ∥ₙ ([] ∷ o)) σ₀))
  free-ok v a o k σ₀ ov (sa , la) w1 oo dk kh =
    run-pre (vcallc (hd a) 3 a [] ∷ []) (k (v ∥ₙ ([] ∷ o)) σ₀) ((⊆-∷ (hd-in (trans la w1) sa) sa , (λ _ → refl) , refl) , tt)
      (kh (v ∥ₙ ([] ∷ o)) σ₀ _ (ov , ((⊆-[] , refl) , oo)) dk)

  cfree-ok : ∀ {Ω Dk D Es κ g A B S} ev (nm : Nms (Es ∣ Fn κ g A B ∷ S)) (k : Kont (Es ∣ One ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm cfree ev k σ₀)
  cfree-ok {κ = κ} {g} {A} {B} ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , (oa , oo)) dk kh = free-ok {X = Fn κ g A B} v a o k σ₀ ov oa refl oo dk kh

  nfree-ok : ∀ {Ω Dk D Es F S} ev (nm : Nms (Es ∣ Nu F ∷ S)) (k : Kont (Es ∣ One ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm nfree ev k σ₀)
  nfree-ok {F = F} ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , (oa , oo)) dk kh = free-ok {X = Nu F} v a o k σ₀ ov oa refl oo dk kh

  ----------------------------------------------------------------------
  -- ★★ a list's copy (`LoopL`: the null-nil layout, a payload word or more)
  ----------------------------------------------------------------------

  lcopy-ok : ∀ {Ω Dk D Es F S} (l : LoopL F) ev (nm : Nms (μt F ∷ Es ∣ One ∷ S)) (k : Kont (μt F ∷ Es ∣ μt F ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm (lcopy l) ev k σ₀)
  lcopy-ok {F = F} l-list ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    copyN-ok (hd e) (wsz (LF∙ F (μt F))) 1 (λ rs → k (withTop nm rs)) σ₀ refl (hd-in le se) ⊆-refl (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)
  lcopy-ok {F = F} l-nat ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    copyN-ok (hd e) (wsz (LF∙ F (μt F))) 0 (λ rs → k (withTop nm rs)) σ₀ refl (hd-in le se) ⊆-refl (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)
