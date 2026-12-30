-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.SinkPlace — plan 0.159 ana B4: ★ THE SUNK STRETCH RUNS AS THE STRETCH LOWERED
-- (`sinkC-eqv`): `Compile.Sink.place` moves an instruction down by swaps, each one `Machine.SinkRun`'s (`eqv-swap`), so the
-- code with it placed runs as the code with it first, its stretch's steps (`place-eqv`); the sinking places each
-- instruction of the stretch so (`Sink.sinkC`), and the code from the stretch's end on is as it was.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.List.Base using (List)
import Data.List.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Machine.SinkPlace (fmt : TargetNum) where

open import Once.LinCore.VCode.Syntax fmt using (VIns; VCode; VFun; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI)
open import Once.LinCore.VCode.Compile.Sink fmt using (kindI; passK; anyIn; callI; place; placeIf; hops; keeps; trades; constI; sinkC)
open import Once.LinCore.VCode.Machine.SinkRun fmt using (∧-l; ∧-r; Passes; module Passes)
import Once.LinCore.VCode.Machine.SinkRun

module SP {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (P : List (VFun ℕ)) where
  open Once.LinCore.VCode.Machine.SinkRun.SR fmt {FS} ldConst using (sl; sl-cons; vopHd; HdOK; VopW; vopw; pure-vop; pass-pure; pass-of; pure-hd)
  open Once.LinCore.VCode.Machine.SinkRun.SR.Run fmt {FS} ldConst fr P using (Eqv; eqv-0; eqv-trans; eqv-cons; eqv-refl; eqv-swap; eqv-at)

  swap-v : ∀ i j c → VopW i → Passes i j → Eqv (suc (suc (sl c))) (i ⨾ j ⨾ c) (j ⨾ i ⨾ c)
  swap-v _ j c (vopw refl w) ps = eqv-swap _ _ _ j c w ps

  swap′ : ∀ i j c → passK (kindI i) i j ≡ true → Eqv (suc (suc (sl c))) (i ⨾ j ⨾ c) (j ⨾ i ⨾ c)
  swap′ i j c q = swap-v i j c (pure-vop i (pass-pure i j q)) (pass-of i j q)

  -- (`hops`: past a constant and the instruction reading it, both passed)
  hop-j : ∀ ks i j j′ → hops ks i j j′ ≡ true → passK (kindI i) i j ≡ true
  hop-j ks i j j′ h =
    ∧-l (passK (kindI i) i j) (passK (kindI i) i j′)
      (∧-r (anyIn (constI j) (useI j′)) (passK (kindI i) i j ∧ passK (kindI i) i j′)
        (∧-r (trades ks i ∨ not (Data.List.Base.null (constI i))) (anyIn (constI j) (useI j′) ∧ passK (kindI i) i j ∧ passK (kindI i) i j′) h))

  hop-j′ : ∀ ks i j j′ → hops ks i j j′ ≡ true → passK (kindI i) i j′ ≡ true
  hop-j′ ks i j j′ h =
    ∧-r (passK (kindI i) i j) (passK (kindI i) i j′)
      (∧-r (anyIn (constI j) (useI j′)) (passK (kindI i) i j ∧ passK (kindI i) i j′)
        (∧-r (trades ks i ∨ not (Data.List.Base.null (constI i))) (anyIn (constI j) (useI j′) ∧ passK (kindI i) i j ∧ passK (kindI i) i j′) h))

  -- (`place`'s choice: the instruction passed)
  pick : ∀ ks i j c → (passK (kindI i) i j ∧ (keeps ks i j c ∨ trades ks i) ∧ Data.List.Base.null (constI j)) ≡ true → passK (kindI i) i j ≡ true
  pick ks i j c e = ∧-l (passK (kindI i) i j) ((keeps ks i j c ∨ trades ks i) ∧ Data.List.Base.null (constI j)) e

  ncj : ∀ i j → passK (kindI i) i j ≡ true → callI j ≡ false
  ncj i j q = Passes.nc (pass-of i j q)

  ----------------------------------------------------------------------
  -- ★ one instruction placed
  ----------------------------------------------------------------------

  placeIf-eqv : ∀ ks b i j c → callI i ≡ false → (b ≡ true → passK (kindI i) i j ≡ true)
              → Eqv (suc (sl c)) (i ⨾ c) (place ks i c) → Eqv (suc (sl (j ⨾ c))) (i ⨾ j ⨾ c) (placeIf ks b i j c)
  placeIf-eqv ks false i j c nc bq IH = eqv-at (sl-cons i (j ⨾ c) nc) (eqv-refl (i ⨾ j ⨾ c))
  placeIf-eqv ks true  i j c nc bq IH =
    eqv-at (cong suc (sym (sl-cons j c (ncj i j (bq refl)))))
      (eqv-trans (suc (suc (sl c))) (i ⨾ j ⨾ c) (j ⨾ i ⨾ c) (j ⨾ place ks i c) (swap′ i j c (bq refl))
        (eqv-cons (suc (sl c)) j (i ⨾ c) (place ks i c) (ncj i j (bq refl)) (λ _ _ → pure-hd i c (pass-pure i j (bq refl))) IH))

  hops-eqv : ∀ ks i j j′ c → callI i ≡ false → hops ks i j j′ ≡ true → Eqv (suc (sl c)) (i ⨾ c) (place ks i c)
           → Eqv (suc (sl (j ⨾ (j′ ⨾ c)))) (i ⨾ j ⨾ j′ ⨾ c) (j ⨾ (j′ ⨾ place ks i c))
  hops-eqv ks i j j′ c nc h IH =
    let qj = hop-j ks i j j′ h ; qj′ = hop-j′ ks i j j′ h
        E12 = eqv-trans (suc (suc (sl c))) (i ⨾ j′ ⨾ c) (j′ ⨾ i ⨾ c) (j′ ⨾ place ks i c) (swap′ i j′ c qj′)
                (eqv-cons (suc (sl c)) j′ (i ⨾ c) (place ks i c) (ncj i j′ qj′) (λ _ _ → pure-hd i c (pass-pure i j qj)) IH)
        E34 = eqv-at (cong (λ n → suc (suc n)) (sl-cons j′ c (ncj i j′ qj′))) (swap′ i j (j′ ⨾ c) qj)
        E5  = eqv-cons (suc (suc (sl c))) j (i ⨾ j′ ⨾ c) (j′ ⨾ place ks i c) (ncj i j qj) (λ _ _ → pure-hd i (j′ ⨾ c) (pass-pure i j qj)) E12
    in eqv-at (sym (cong suc (trans (sl-cons j (j′ ⨾ c) (ncj i j qj)) (cong suc (sl-cons j′ c (ncj i j′ qj′))))))
         (eqv-trans (suc (suc (suc (sl c)))) (i ⨾ j ⨾ j′ ⨾ c) (j ⨾ i ⨾ j′ ⨾ c) (j ⨾ (j′ ⨾ place ks i c)) E34 E5)

  place-eqv : ∀ ks i c → callI i ≡ false → Eqv (suc (sl c)) (i ⨾ c) (place ks i c)
  place-eqv ks i (j ⨾ (j′ ⨾ c)) nc = go (hops ks i j j′) refl (place-eqv ks i c nc) (place-eqv ks i (j′ ⨾ c) nc)
    where
      go : (b : Bool) → hops ks i j j′ ≡ b → Eqv (suc (sl c)) (i ⨾ c) (place ks i c) → Eqv (suc (sl (j′ ⨾ c))) (i ⨾ j′ ⨾ c) (place ks i (j′ ⨾ c))
         → Eqv (suc (sl (j ⨾ (j′ ⨾ c)))) (i ⨾ j ⨾ j′ ⨾ c)
               (if b then j ⨾ (j′ ⨾ place ks i c)
                else placeIf ks (passK (kindI i) i j ∧ (keeps ks i j (j′ ⨾ c) ∨ trades ks i) ∧ Data.List.Base.null (constI j)) i j (j′ ⨾ c))
      go true  h I₁ I₂ = hops-eqv ks i j j′ c nc h I₁
      go false h I₁ I₂ = placeIf-eqv ks _ i j (j′ ⨾ c) nc (pick ks i j (j′ ⨾ c)) I₂
  place-eqv ks i (j ⨾ jmp l as) nc = placeIf-eqv ks _ i j (jmp l as) nc (pick ks i j (jmp l as)) (place-eqv ks i (jmp l as) nc)
  place-eqv ks i (j ⨾ brt t l₀ a₀ l₁ a₁) nc =
    placeIf-eqv ks _ i j (brt t l₀ a₀ l₁ a₁) nc (pick ks i j (brt t l₀ a₀ l₁ a₁)) (place-eqv ks i (brt t l₀ a₀ l₁ a₁) nc)
  place-eqv ks i (j ⨾ ret xs) nc = placeIf-eqv ks _ i j (ret xs) nc (pick ks i j (ret xs)) (place-eqv ks i (ret xs) nc)
  place-eqv ks i (j ⨾ leave) nc = placeIf-eqv ks _ i j leave nc (pick ks i j leave) (place-eqv ks i leave nc)
  place-eqv ks i (jmp l as) nc          = eqv-at (sl-cons i (jmp l as) nc) (eqv-refl (i ⨾ jmp l as))
  place-eqv ks i (brt t l₀ a₀ l₁ a₁) nc = eqv-at (sl-cons i (brt t l₀ a₀ l₁ a₁) nc) (eqv-refl (i ⨾ brt t l₀ a₀ l₁ a₁))
  place-eqv ks i (ret xs) nc            = eqv-at (sl-cons i (ret xs) nc) (eqv-refl (i ⨾ ret xs))
  place-eqv ks i leave nc               = eqv-at (sl-cons i leave nc) (eqv-refl (i ⨾ leave))

  ----------------------------------------------------------------------
  -- the placed code's stretch and head
  ----------------------------------------------------------------------

  sl-placeIf : ∀ ks b i j c → callI i ≡ false → (b ≡ true → passK (kindI i) i j ≡ true)
             → sl (place ks i c) ≡ suc (sl c) → sl (placeIf ks b i j c) ≡ suc (sl (j ⨾ c))
  sl-placeIf ks false i j c nc bq IH = sl-cons i (j ⨾ c) nc
  sl-placeIf ks true  i j c nc bq IH =
    trans (sl-cons j (place ks i c) (ncj i j (bq refl))) (trans (cong suc IH) (cong suc (sym (sl-cons j c (ncj i j (bq refl))))))

  sl-place : ∀ ks i c → callI i ≡ false → sl (place ks i c) ≡ suc (sl c)
  sl-place ks i (j ⨾ (j′ ⨾ c)) nc = go (hops ks i j j′) refl (sl-place ks i c nc) (sl-place ks i (j′ ⨾ c) nc)
    where
      go : (b : Bool) → hops ks i j j′ ≡ b → sl (place ks i c) ≡ suc (sl c) → sl (place ks i (j′ ⨾ c)) ≡ suc (sl (j′ ⨾ c))
         → sl (if b then j ⨾ (j′ ⨾ place ks i c)
               else placeIf ks (passK (kindI i) i j ∧ (keeps ks i j (j′ ⨾ c) ∨ trades ks i) ∧ Data.List.Base.null (constI j)) i j (j′ ⨾ c))
           ≡ suc (sl (j ⨾ (j′ ⨾ c)))
      go true  h I₁ I₂ =
        let n₁ = ncj i j (hop-j ks i j j′ h) ; n₂ = ncj i j′ (hop-j′ ks i j j′ h)
        in trans (sl-cons j (j′ ⨾ place ks i c) n₁) (trans (cong suc (sl-cons j′ (place ks i c) n₂)) (trans (cong (λ n → suc (suc n)) I₁)
             (sym (cong suc (trans (sl-cons j (j′ ⨾ c) n₁) (cong suc (sl-cons j′ c n₂)))))))
      go false h I₁ I₂ = sl-placeIf ks _ i j (j′ ⨾ c) nc (pick ks i j (j′ ⨾ c)) I₂
  sl-place ks i (j ⨾ jmp l as) nc = sl-placeIf ks _ i j (jmp l as) nc (pick ks i j (jmp l as)) (sl-place ks i (jmp l as) nc)
  sl-place ks i (j ⨾ brt t l₀ a₀ l₁ a₁) nc =
    sl-placeIf ks _ i j (brt t l₀ a₀ l₁ a₁) nc (pick ks i j (brt t l₀ a₀ l₁ a₁)) (sl-place ks i (brt t l₀ a₀ l₁ a₁) nc)
  sl-place ks i (j ⨾ ret xs) nc = sl-placeIf ks _ i j (ret xs) nc (pick ks i j (ret xs)) (sl-place ks i (ret xs) nc)
  sl-place ks i (j ⨾ leave) nc = sl-placeIf ks _ i j leave nc (pick ks i j leave) (sl-place ks i leave nc)
  sl-place ks i (jmp l as) nc          = sl-cons i (jmp l as) nc
  sl-place ks i (brt t l₀ a₀ l₁ a₁) nc = sl-cons i (brt t l₀ a₀ l₁ a₁) nc
  sl-place ks i (ret xs) nc            = sl-cons i (ret xs) nc
  sl-place ks i leave nc               = sl-cons i leave nc

  hd-placeIf : ∀ ks b i j c → (b ≡ true → passK (kindI i) i j ≡ true) → HdOK (i ⨾ j ⨾ c) (placeIf ks b i j c)
  hd-placeIf ks false i j c bq h = h
  hd-placeIf ks true  i j c bq h = pure-hd i (j ⨾ c) (pass-pure i j (bq refl))

  hd-place : ∀ ks i c → HdOK (i ⨾ c) (place ks i c)
  hd-place ks i (j ⨾ (j′ ⨾ c)) = go (hops ks i j j′) refl
    where
      go : (b : Bool) → hops ks i j j′ ≡ b
         → HdOK (i ⨾ j ⨾ j′ ⨾ c)
                (if b then j ⨾ (j′ ⨾ place ks i c)
                 else placeIf ks (passK (kindI i) i j ∧ (keeps ks i j (j′ ⨾ c) ∨ trades ks i) ∧ Data.List.Base.null (constI j)) i j (j′ ⨾ c))
      go true  h _ = pure-hd i (j ⨾ j′ ⨾ c) (pass-pure i j (hop-j ks i j j′ h))
      go false h   = hd-placeIf ks _ i j (j′ ⨾ c) (pick ks i j (j′ ⨾ c))
  hd-place ks i (j ⨾ jmp l as)          = hd-placeIf ks _ i j (jmp l as) (pick ks i j (jmp l as))
  hd-place ks i (j ⨾ brt t l₀ a₀ l₁ a₁) = hd-placeIf ks _ i j (brt t l₀ a₀ l₁ a₁) (pick ks i j (brt t l₀ a₀ l₁ a₁))
  hd-place ks i (j ⨾ ret xs)            = hd-placeIf ks _ i j (ret xs) (pick ks i j (ret xs))
  hd-place ks i (j ⨾ leave)             = hd-placeIf ks _ i j leave (pick ks i j leave)
  hd-place ks i (jmp l as)          h = h
  hd-place ks i (brt t l₀ a₀ l₁ a₁) h = h
  hd-place ks i (ret xs)            h = h
  hd-place ks i leave               h = h

  ----------------------------------------------------------------------
  -- ★ the stretch sunk
  ----------------------------------------------------------------------

  sl-sinkC : ∀ ks c → sl (sinkC ks c) ≡ sl c
  sl-sinkC ks (i ⨾ c) = go (callI i) refl (sl-sinkC ks c)
    where
      go : (b : Bool) → callI i ≡ b → sl (sinkC ks c) ≡ sl c → sl (if b then i ⨾ c else place ks i (sinkC ks c)) ≡ sl (i ⨾ c)
      go true  q I = refl
      go false q I = trans (sl-place ks i (sinkC ks c) q) (trans (cong suc I) (sym (sl-cons i c q)))
  sl-sinkC ks (jmp l as)          = refl
  sl-sinkC ks (brt t l₀ a₀ l₁ a₁) = refl
  sl-sinkC ks (ret xs)            = refl
  sl-sinkC ks leave               = refl

  hd-sinkC : ∀ ks c → HdOK c (sinkC ks c)
  hd-sinkC ks (i ⨾ c) = go (callI i) refl
    where
      go : (b : Bool) → callI i ≡ b → HdOK (i ⨾ c) (if b then i ⨾ c else place ks i (sinkC ks c))
      go true  q h = h
      go false q h = hd-place ks i (sinkC ks c) h
  hd-sinkC ks (jmp l as)          h = h
  hd-sinkC ks (brt t l₀ a₀ l₁ a₁) h = h
  hd-sinkC ks (ret xs)            h = h
  hd-sinkC ks leave               h = h

  -- ★★ the sunk code runs as the code lowered, over its stretch before its first call
  sinkC-eqv : ∀ ks c → Eqv (sl c) c (sinkC ks c)
  sinkC-eqv ks (i ⨾ c) = go (callI i) refl (sinkC-eqv ks c)
    where
      go : (b : Bool) → callI i ≡ b → Eqv (sl c) c (sinkC ks c) → Eqv (sl (i ⨾ c)) (i ⨾ c) (if b then i ⨾ c else place ks i (sinkC ks c))
      go true  q I = eqv-at (sym (cong (λ b → if b then 0 else suc (sl c)) q)) (eqv-0 (i ⨾ c))
      go false q I =
        eqv-at (sym (sl-cons i c q))
          (eqv-trans (suc (sl c)) (i ⨾ c) (i ⨾ sinkC ks c) (place ks i (sinkC ks c))
            (eqv-cons (sl c) i c (sinkC ks c) q (λ _ → hd-sinkC ks c) I)
            (eqv-at (cong suc (sl-sinkC ks c)) (place-eqv ks i (sinkC ks c) q)))
  sinkC-eqv ks (jmp l as)          = eqv-0 _
  sinkC-eqv ks (brt t l₀ a₀ l₁ a₁) = eqv-0 _
  sinkC-eqv ks (ret xs)            = eqv-0 _
  sinkC-eqv ks leave               = eqv-0 _
