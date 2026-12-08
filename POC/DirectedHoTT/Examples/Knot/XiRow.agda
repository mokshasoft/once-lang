-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.XiRow (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; cong₂ )
open import Agda.Builtin.Nat using ( zero; suc; _+_ ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢-cast; wk-cancel-tm )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( tag; v₀; _,ₚ_; conₗ; Cons; subC; Nth; nth-z; nth-s; AllD; []ᵈ; _∷ᵈ_ )
  renaming ( [] to []ᶜ; _∷_ to _∷ᶜ_ )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( nsucs; nsucs-sub; ⊢nsucs; SI; SD; Args; a[]; a-rec; a-nat; ⊢conSyn; ⊢SK→IMu; tag-sub )
open import DirectedHoTT.Lib.SynView 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf)
  using ( PayV; ⊢recFst; ⊢recSnd; ⊢natFst; ⊢natSnd; ⊢atDepthSK )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( Tel; tι; tσ; tρ; ⌜_⌝ᵗ; TelOK; ok-ι; ok-ρ; ⊢payσ; ⊢payρ; ⊢payι; ⊢tel )
open import DirectedHoTT.Examples.Knot.Sig 𝒮 wf using ( K; KSig; KOK; ⊢kix )
open import DirectedHoTT.Examples.Knot.JudgeIx 𝒮 wf using ( TelLaw )
open import DirectedHoTT.Examples.Knot.JudgeCase 𝒮 wf using ( w1; w1-sub; wkN; wkK; hereTm )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( srtK; kix; shOf; kshape; KPos; kpos; kg )
open import DirectedHoTT.Examples.Knot.RuleRead 𝒮 wf using ( nsucs-ren; ltK )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( ⌜S⌝; ⌜S⌝-sub; ⊢⌜S⌝; toS )
open import DirectedHoTT.Examples.Knot.RedIx 𝒮 wf using ( module Redₘ; ⊢toCR )
open import DirectedHoTT.Metatheory.BindPos using ( FldIx; fhere; fthere )

private
  variable
    Δ Θ : Cx

------------------------------------------------------------------------
-- 1. A recursive field's position, and the payload around it
------------------------------------------------------------------------

-- the position of a recursive field of sort `s` under `b` binders
FldK : List (G.Field Srt) → Srt → ℕ → Set
FldK = FldIx {KBSig}

-- the field at a position
fldAt : ∀ {fs s b} → FldK fs s b → RTm Δ → RTm Δ
fldAt fhere      p = fst p
fldAt (fthere i) p = fldAt i (snd p)

-- the payload, field by field
payOf : List (G.Field Srt) → RTm Δ → RTm Δ
payOf []       p = unit
payOf (_ ∷ fs) p = pair (fst p) (payOf fs (snd p))

-- the payload with the field at a position replaced
setAt : ∀ {fs s b} → FldK fs s b → RTm Δ → RTm Δ → RTm Δ
setAt {fs = _ ∷ fs} fhere p e = pair e (payOf fs (snd p))
setAt (fthere i)          p e = pair (fst p) (setAt i (snd p) e)

fldAt-sub : ∀ {fs s b} (σ : Sub Δ Θ) (i : FldK fs s b) (p : RTm Δ) → subTm σ (fldAt i p) ≡ fldAt i (subTm σ p)
fldAt-sub σ fhere      p = refl
fldAt-sub σ (fthere i) p = fldAt-sub σ i (snd p)

payOf-sub : (σ : Sub Δ Θ) (fs : List (G.Field Srt)) (p : RTm Δ) → subTm σ (payOf fs p) ≡ payOf fs (subTm σ p)
payOf-sub σ []       p = refl
payOf-sub σ (_ ∷ fs) p = cong (pair (fst (subTm σ p))) (payOf-sub σ fs (snd p))

setAt-sub : ∀ {fs s b} (σ : Sub Δ Θ) (i : FldK fs s b) (p e : RTm Δ) → subTm σ (setAt i p e) ≡ setAt i (subTm σ p) (subTm σ e)
setAt-sub {fs = _ ∷ fs} σ fhere p e = cong (pair (subTm σ e)) (payOf-sub σ fs (snd p))
setAt-sub σ (fthere i)          p e = cong (pair (fst (subTm σ p))) (setAt-sub σ i (snd p) e)

------------------------------------------------------------------------
-- 2. The reduction judgment's index, at either sort
------------------------------------------------------------------------

ixR : Srt → RTm Δ → RTm Δ → RTm Δ → RTm Δ
ixR s d t u = Redₘ.ixJ ((tag (srtK s)) ,ₚ d) t u

ixR-sub : (σ : Sub Δ Θ) (s : Srt) (d t u : RTm Δ) → subTm σ (ixR s d t u) ≡ ixR s (subTm σ d) (subTm σ t) (subTm σ u)
ixR-sub σ ty d t u = refl
ixR-sub σ tm d t u = refl

⊢ixR : {Ξ : Ctx} (s : Srt) {d t u : RTm ⌊ Ξ ⌋} → Ξ ⊢ d ∷ El ⌜Nat⌝ → Ξ ⊢ t ∷ K (srtK s) d → Ξ ⊢ u ∷ K (srtK s) d →
       Ξ ⊢ ixR s d t u ∷ El Redₘ.J
⊢ixR s dd dt du = Redₘ.⊢ixJ (⊢kix (ltK s) dd) (⊢SK→IMu {sg = KSig} dt) (⊢toCR du)

------------------------------------------------------------------------
-- 3. ★ THE ξ ROW of a former at a recursive field, once:
--      σ e (the field's reduct), ρ (field ⟶ e), σ (X ≡ c(…e…))
------------------------------------------------------------------------

module _ {s : Srt} (c : KCon s) where

  -- after the reduct `e`: the premise and the Ford
  xiBody : ∀ {s' b} → FldK (kfields c) s' b → RTm Δ → RTm Δ → RTm Δ → RTm Δ → Tel Δ
  xiBody {s' = s'} {b} i j p X e =
    tρ (ixR s' (nsucs b j) (fldAt i p) e) (tσ (⌜Id⌝ (⌜S⌝ s j) X (conₗ (kix c) (setAt i p e))) tι)

  xiRow : ∀ {s' b} → FldK (kfields c) s' b → RTm Δ → RTm Δ → RTm Δ → RTm Δ → Tel Δ
  xiRow {s' = s'} {b} i q j p X = tσ (⌜S⌝ s' (nsucs b j)) (xiBody i (w1 j) (w1 p) (w1 X) v₀)

  xiBody-sub : ∀ {s' b} (i : FldK (kfields c) s' b) (σ : Sub Δ Θ) (j p X e : RTm Δ) →
               subTm σ ⌜ xiBody i j p X e ⌝ᵗ ≡ ⌜ xiBody i (subTm σ j) (subTm σ p) (subTm σ X) (subTm σ e) ⌝ᵗ
  xiBody-sub {s' = s'} {b = b} i σ j p X e =
    cong₂ dρ
      (trans (ixR-sub σ s' (nsucs b j) (fldAt i p) e)
             (cong₂ (λ d t → ixR s' d t (subTm σ e)) (nsucs-sub σ b j) (fldAt-sub σ i p)))
      (cong (λ S → dσ S (lam dι))
        (cong₃ ⌜Id⌝ (⌜S⌝-sub σ s j) refl
                    (cong₂ (λ k x → con (pair k x)) (tag-sub σ (kix c)) (setAt-sub σ i p e))))

  xiRow-law : ∀ {s' b} (i : FldK (kfields c) s' b) → TelLaw (xiRow i)
  xiRow-law {s'} {b} i σ q j p X =
    cong₂ (λ S B → dσ S (lam B))
      (trans (⌜S⌝-sub σ s' (nsucs b j)) (cong (⌜S⌝ s') (nsucs-sub σ b j)))
      (trans (xiBody-sub i (extS σ) (w1 j) (w1 p) (w1 X) v₀)
             (cong₃ (λ j' p' X' → ⌜ xiBody i j' p' X' v₀ ⌝ᵗ) (w1-sub σ j) (w1-sub σ p) (w1-sub σ X)))

  -- the σ step's β: the body at the reduct
  βxi : ∀ {s' b} (i : FldK (kfields c) s' b) (j p X e : RTm Δ) →
        subTm (single e) ⌜ xiBody i (w1 j) (w1 p) (w1 X) v₀ ⌝ᵗ ≡ ⌜ xiBody i j p X e ⌝ᵗ
  βxi i j p X e =
    trans (xiBody-sub i (single e) (w1 j) (w1 p) (w1 X) v₀)
          (cong₃ (λ j' p' X' → ⌜ xiBody i j' p' X' e ⌝ᵗ) (wk-cancel-tm e j) (wk-cancel-tm e p) (wk-cancel-tm e X))

  ----------------------------------------------------------------------
  -- the ξ rows of the former, one per recursive field, before a tail
  ----------------------------------------------------------------------

  nrec : List (G.Field Srt) → ℕ
  nrec []              = zero
  nrec (G.fld _ _ ∷ fs) = suc (nrec fs)
  nrec (G.fnat ∷ fs)    = nrec fs

  xiCs : (fs : List (G.Field Srt)) → (∀ {s' b} → FldK fs s' b → FldK (kfields c) s' b) →
         RTm Δ → RTm Δ → RTm Δ → RTm Δ → ∀ {n} → Cons Δ n → Cons Δ (nrec fs + n)
  xiCs []               ιˣ q j p X tl = tl
  xiCs (G.fld _ _ ∷ fs) ιˣ q j p X tl = ⌜ xiRow (ιˣ fhere) q j p X ⌝ᵗ ∷ᶜ xiCs fs (λ i → ιˣ (fthere i)) q j p X tl
  xiCs (G.fnat ∷ fs)    ιˣ q j p X tl = xiCs fs (λ i → ιˣ (fthere i)) q j p X tl

  xiCs-sub : (fs : List (G.Field Srt)) (ιˣ : ∀ {s' b} → FldK fs s' b → FldK (kfields c) s' b)
             (σ : Sub Δ Θ) (q j p X : RTm Δ) {n : ℕ} {tl : Cons Δ n} {tl' : Cons Θ n} → subC σ tl ≡ tl' →
             subC σ (xiCs fs ιˣ q j p X tl) ≡ xiCs fs ιˣ (subTm σ q) (subTm σ j) (subTm σ p) (subTm σ X) tl'
  xiCs-sub []               ιˣ σ q j p X e = e
  xiCs-sub (G.fld _ _ ∷ fs) ιˣ σ q j p X e =
    cong₂ _∷ᶜ_ (xiRow-law (ιˣ fhere) σ q j p X) (xiCs-sub fs (λ i → ιˣ (fthere i)) σ q j p X e)
  xiCs-sub (G.fnat ∷ fs)    ιˣ σ q j p X e = xiCs-sub fs (λ i → ιˣ (fthere i)) σ q j p X e

  -- a field's position among the recursive ones
  xpos : ∀ {fs s' b} → FldK fs s' b → ℕ
  xpos fhere = zero
  xpos {fs = G.fld _ _ ∷ _} (fthere i) = suc (xpos i)
  xpos {fs = G.fnat ∷ _}    (fthere i) = xpos i

  nthXi : (fs : List (G.Field Srt)) (ιˣ : ∀ {s' b} → FldK fs s' b → FldK (kfields c) s' b)
          {s' : Srt} {b : ℕ} (i : FldK fs s' b) (q j p X : RTm Δ) {n : ℕ} {tl : Cons Δ n} →
          Nth (xiCs fs ιˣ q j p X tl) (xpos i) ⌜ xiRow (ιˣ i) q j p X ⌝ᵗ
  nthXi (G.fld _ _ ∷ fs) ιˣ fhere      q j p X = nth-z
  nthXi (G.fld _ _ ∷ fs) ιˣ (fthere i) q j p X = nth-s (nthXi fs (λ i' → ιˣ (fthere i')) i q j p X)
  nthXi (G.fnat ∷ fs)    ιˣ (fthere i) q j p X = nthXi fs (λ i' → ιˣ (fthere i')) i q j p X

------------------------------------------------------------------------
-- 4. ★ THE TYPING, once
------------------------------------------------------------------------

open import Agda.Builtin.Unit using ( ⊤; tt )
open import DirectedHoTT.Prelude using ( _×_; _,_ )
open import DirectedHoTT.Examples.Knot.RuleRow 𝒮 wf core using ( hereM )
open import DirectedHoTT.Spec.Rules using ( mt )

-- the payload's fields, each typed at its sort and depth
Flds⊢ : (Ξ : Ctx) → RTm ⌊ Ξ ⌋ → List (G.Field Srt) → RTm ⌊ Ξ ⌋ → Set
Flds⊢ Ξ j []               p = ⊤
Flds⊢ Ξ j (G.fld s b ∷ fs) p = (Ξ ⊢ fst p ∷ K (srtK s) (nsucs b j)) × Flds⊢ Ξ j fs (snd p)
Flds⊢ Ξ j (G.fnat ∷ fs)    p = (Ξ ⊢ fst p ∷ El ⌜Nat⌝) × Flds⊢ Ξ j fs (snd p)

module _ {Ξ : Ctx} {j : RTm ⌊ Ξ ⌋} where

  ⊢flds : (fs : List (G.Field Srt)) {a p : RTm ⌊ Ξ ⌋} →
          Ξ ⊢ p ∷ PayV (shOf fs) (a ,ₚ j) (SI 2) (SD KSig) → Flds⊢ Ξ j fs p
  ⊢flds []               dp = tt
  ⊢flds (G.fld s b ∷ fs) {a} dp =
    ⊢atDepthSK {sg = KSig} {a = a} {j = j} {s = srtK s} {k = b} (⊢recFst {sh = shOf fs} dp) , ⊢flds fs (⊢recSnd {sh = shOf fs} dp)
  ⊢flds (G.fnat ∷ fs)    dp = ⊢natFst {sh = shOf fs} dp , ⊢flds fs (⊢natSnd {sh = shOf fs} dp)

  ⊢fldAt : ∀ {fs s b} (i : FldK fs s b) {p : RTm ⌊ Ξ ⌋} → Flds⊢ Ξ j fs p → Ξ ⊢ fldAt i p ∷ K (srtK s) (nsucs b j)
  ⊢fldAt fhere                        (dx , _)  = dx
  ⊢fldAt {fs = G.fld _ _ ∷ _} (fthere i) (_ , dxs) = ⊢fldAt i dxs
  ⊢fldAt {fs = G.fnat ∷ _}    (fthere i) (_ , dxs) = ⊢fldAt i dxs

  ⊢payOf : (fs : List (G.Field Srt)) {p : RTm ⌊ Ξ ⌋} → Flds⊢ Ξ j fs p → Args Ξ 2 KSig j (shOf fs) (payOf fs p)
  ⊢payOf []               _          = a[]
  ⊢payOf (G.fld s b ∷ fs) (dx , dxs) = a-rec dx (⊢payOf fs dxs)
  ⊢payOf (G.fnat ∷ fs)    (dx , dxs) = a-nat dx (⊢payOf fs dxs)

  ⊢setAt : ∀ {fs s b} (i : FldK fs s b) {p e : RTm ⌊ Ξ ⌋} → Flds⊢ Ξ j fs p → Ξ ⊢ e ∷ K (srtK s) (nsucs b j) →
           Args Ξ 2 KSig j (shOf fs) (setAt i p e)
  ⊢setAt {fs = _ ∷ fs}        fhere      (_ , dxs)  de = a-rec de (⊢payOf fs dxs)
  ⊢setAt {fs = G.fld _ _ ∷ _} (fthere i) (dx , dxs) de = a-rec dx (⊢setAt i dxs de)
  ⊢setAt {fs = G.fnat ∷ _}    (fthere i) (dx , dxs) de = a-nat dx (⊢setAt i dxs de)

-- the fields, one binder deeper
wkFlds : {Ξ : Ctx} {B : RTy ⌊ Ξ ⌋} {j : RTm ⌊ Ξ ⌋} (fs : List (G.Field Srt)) {p : RTm ⌊ Ξ ⌋} →
         Flds⊢ Ξ j fs p → Flds⊢ (Ξ ▹ B) (w1 j) fs (w1 p)
wkFlds []               _          = tt
wkFlds {j = j} (G.fld s b ∷ fs) (dx , dxs) = ⊢-cast (cong (K (srtK s)) (nsucs-ren vs b j)) (wkK dx) , wkFlds fs dxs
wkFlds (G.fnat ∷ fs)    (dx , dxs) = wkN dx , wkFlds fs dxs

module _ {s : Srt} (c : KCon s) {s' : Srt} {b : ℕ} (i : FldK (kfields c) s' b) where

  okXiBody : {Ξ : Ctx} {j p X e : RTm ⌊ Ξ ⌋} → Ξ ⊢ j ∷ El ⌜Nat⌝ → Flds⊢ Ξ j (kfields c) p → Ξ ⊢ X ∷ K (srtK s) j →
             Ξ ⊢ e ∷ K (srtK s') (nsucs b j) → TelOK Ξ Redₘ.J (xiBody c i j p X e)
  okXiBody dj fl dX de =
    ok-ρ (⊢ixR s' (⊢nsucs b dj) (⊢fldAt i fl) de)
      (Redₘ.okσ (⊢⌜Id⌝ (⊢⌜S⌝ s dj) (toS s dX) (toS s (⊢conSyn KOK (kg s) (KPos.pos (kpos c)) dj (⊢setAt i fl de)))) ok-ι)

  -- ★ every ξ row is a well-formed telescope
  okXi : {Ξ : Ctx} {q j p X : RTm ⌊ Ξ ⌋} → Ξ ⊢ j ∷ El ⌜Nat⌝ → Flds⊢ Ξ j (kfields c) p → Ξ ⊢ X ∷ K (srtK s) j →
         TelOK Ξ Redₘ.J (xiRow c i q j p X)
  okXi {j = j} dj fl dX =
    Redₘ.okσ (⊢⌜S⌝ s' (⊢nsucs b dj)) (okXiBody (wkN dj) (wkFlds (kfields c) fl) (wkK dX) (hereM (mt s' b) {j}))

  -- ★ the ξ row's payload: the reduct, the field's step, the Ford
  ⊢xiPay : {Ξ : Ctx} {D q j p X e r w : RTm ⌊ Ξ ⌋} → Ξ ⊢ D ∷ DescF Redₘ.J →
           Ξ ⊢ j ∷ El ⌜Nat⌝ → Flds⊢ Ξ j (kfields c) p → Ξ ⊢ X ∷ K (srtK s) j →
           Ξ ⊢ e ∷ K (srtK s') (nsucs b j) → Ξ ⊢ r ∷ IMu Redₘ.J D (ixR s' (nsucs b j) (fldAt i p) e) →
           Ξ ⊢ w ∷ El (⌜Id⌝ (⌜S⌝ s j) X (conₗ (kix c) (setAt i p e))) →
           Ξ ⊢ pair e (pair r (pair w unit)) ∷ El (dpay Redₘ.J D ⌜ xiRow c i q j p X ⌝ᵗ)
  ⊢xiPay {D = D} {q} {j} {p} {X} {e} dD dj fl dX de dr dw =
    ⊢payσ Redₘ.⊢J dD (okXi {q = q} dj fl dX) (toS s' de)
      (⊢-cast (cong (λ Z → El (dpay Redₘ.J D Z)) (sym (βxi c i j p X e)))
        (⊢payρ Redₘ.⊢J dD (okXiBody dj fl dX de) dr
          (⊢payσ Redₘ.⊢J dD (Redₘ.okσ (⊢⌜Id⌝ (⊢⌜S⌝ s dj) (toS s dX) (toS s (⊢conSyn KOK (kg s) (KPos.pos (kpos c)) dj (⊢setAt i fl de)))) ok-ι) dw
            (⊢payι Redₘ.⊢J dD ⊢unit))))

-- the ξ rows before a tail, all well-formed
xiAll : ∀ {s} (c : KCon s) (fs : List (G.Field Srt)) (ιˣ : ∀ {s' b} → FldK fs s' b → FldK (kfields c) s' b)
        {Ξ : Ctx} {q j p X : RTm ⌊ Ξ ⌋} → Ξ ⊢ j ∷ El ⌜Nat⌝ → Flds⊢ Ξ j (kfields c) p → Ξ ⊢ X ∷ K (srtK s) j →
        {n : ℕ} {tl : Cons ⌊ Ξ ⌋ n} → AllD Ξ Redₘ.J tl → AllD Ξ Redₘ.J (xiCs c fs ιˣ q j p X tl)
xiAll c []               ιˣ dj fl dX dtl = dtl
xiAll c (G.fld _ _ ∷ fs) ιˣ {q = q} {j} {p} {X} dj fl dX dtl =
  ⊢tel {T = xiRow c (ιˣ fhere) q j p X} Redₘ.⊢J (okXi c (ιˣ fhere) {q = q} dj fl dX) ∷ᵈ xiAll c fs (λ i → ιˣ (fthere i)) {q = q} dj fl dX dtl
xiAll c (G.fnat ∷ fs)    ιˣ {q = q} dj fl dX dtl = xiAll c fs (λ i → ιˣ (fthere i)) {q = q} dj fl dX dtl
