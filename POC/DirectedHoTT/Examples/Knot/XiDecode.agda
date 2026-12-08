-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --safe #-}
open import DirectedHoTT.Spec.Syntax using ( Defs )
open import DirectedHoTT.Spec.SigWf using ( WfK )
import DirectedHoTT.Metatheory.Entries as Entries
open import DirectedHoTT.Spec.SigExtend using ( _⊑ᴰ_ )
import DirectedHoTT.Examples.PredsCore as Core₀
open import DirectedHoTT.Spec.Base hiding ( _,,_; _×_ )
module DirectedHoTT.Examples.Knot.XiDecode (𝒮 : Defs) (wf : WfK 𝒮) (core : Core₀.Kc ⊑ᴰ 𝒮) where
open import DirectedHoTT.Prelude using ( _≡_; refl; sym; trans; cong; subst; Σ; _,_; _×_ )
open import Agda.Builtin.Nat using ( zero; suc ) renaming ( Nat to ℕ )
open import Agda.Builtin.List using ( List; []; _∷_ )
open import DirectedHoTT.Spec.Scope
open import DirectedHoTT.Spec.Syntax
import DirectedHoTT.Spec.Bind as G
open G using ( _⋯_; ⟨⟩; _,ᶠ_ )
open import DirectedHoTT.Spec.Typing 𝒮 (Defs.size 𝒮)
open import DirectedHoTT.Metatheory.RedCong 𝒮
  using ( ⟶*-trans; ⟶*-pairˡ; ⟶*-pairʳ; ⟶*-fst; ⟶*-snd; ⟶*-con; ⟶*-dpayᶜ; ⟶ᵀ*-El; ⟶ᵀ*-IMu; red→≅ᵀ )
open import DirectedHoTT.Metatheory.TySub 𝒮 (Defs.size 𝒮) using ( ⊢-cast )
open import DirectedHoTT.Metatheory.LogicalRelation 𝒮 using ( IsNormal )
open import DirectedHoTT.Metatheory.Canonicity 𝒮 wf using ( sz )
open import DirectedHoTT.Lib.Decode 𝒮 wf using ( pay-σ; pay-ρ; idrefl-decᶜ; _▷_ )
open import DirectedHoTT.Lib.Size 𝒮 wf using ( _<_; <ˡ; <ʳ )
open import DirectedHoTT.Lib.Tel 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( ⌜_⌝ᵗ )
open import DirectedHoTT.Lib.Sugar 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( tag; _,ₚ_; conₗ; Cons )
open import DirectedHoTT.Lib.RowsElim 𝒮 wf using ( Handlers< )
open import DirectedHoTT.Lib.Syn 𝒮 (Defs.size 𝒮) (Entries.okᵂ 𝒮 wf) using ( nsucs )
open import DirectedHoTT.Examples.Knot.Quote 𝒮 wf using ( dep; dep-⋯; quoteᴷ; quoteᴷᶠ; quoteℕ )
open import DirectedHoTT.Examples.Knot.ConTags 𝒮 wf using ( kix; srtK )
open import DirectedHoTT.Examples.Knot.RedIx 𝒮 wf using ( module Redₘ )
open import DirectedHoTT.Examples.Knot.RuleDecode 𝒮 wf core (Defs.size 𝒮) using ( unqS; agree-eq )
open import DirectedHoTT.Metatheory.BindPos using ( FldIx; fhere; fthere; hdF; setHd; tlF; setTl; getF; setF; stepAt )
open import DirectedHoTT.Examples.Knot.XiRow 𝒮 wf core using ( FldK; fldAt; payOf; setAt; ixR; xiRow; xiBody; βxi; xiCs )

private
  variable
    Θ : Cx

------------------------------------------------------------------------
-- 1. The payload's projections on a quotation
------------------------------------------------------------------------

private
  fstβ : {a b P : RTm Θ} → P ⟶* pair a b → fst P ⟶* a
  fstβ rP = ⟶*-trans (⟶*-fst rP) (step (βfst _ _) done)

  sndβ : {a b P : RTm Θ} → P ⟶* pair a b → snd P ⟶* b
  sndβ rP = ⟶*-trans (⟶*-snd rP) (step (βsnd _ _) done)

  ≡→⟶* : {a b : RTm Θ} → a ≡ b → a ⟶* b
  ≡→⟶* refl = done

qhd : ∀ {s b fs Γ} (xs : G.⟦_⟧ KBSig (G.fld s b ∷ fs) Γ) {P : RTm Θ} → P ⟶* quoteᴷᶠ (G.fld s b ∷ fs) xs → fst P ⟶* quoteᴷ (hdF xs)
qhd {b = zero}              (_ ,ᶠ _) rP = fstβ rP
qhd {b = suc zero}          (_ ,ᶠ _) rP = fstβ rP
qhd {b = suc (suc zero)}    (_ ,ᶠ _) rP = fstβ rP
qhd {b = suc (suc (suc _))} (_ ,ᶠ _) rP = fstβ rP

qtl : ∀ {f fs Γ} (xs : G.⟦_⟧ KBSig (f ∷ fs) Γ) {P : RTm Θ} → P ⟶* quoteᴷᶠ (f ∷ fs) xs → snd P ⟶* quoteᴷᶠ fs (tlF xs)
qtl {f = G.fld _ zero}              (_ ,ᶠ _) rP = sndβ rP
qtl {f = G.fld _ (suc zero)}        (_ ,ᶠ _) rP = sndβ rP
qtl {f = G.fld _ (suc (suc zero))}  (_ ,ᶠ _) rP = sndβ rP
qtl {f = G.fld _ (suc (suc (suc _)))} (_ ,ᶠ _) rP = sndβ rP
qtl {f = G.fnat}                    (_ ,ᶠ _) rP = sndβ rP

payOf-q : ∀ {Γ} (fs : List (G.Field Srt)) (xs : G.⟦_⟧ KBSig fs Γ) {P : RTm Θ} → P ⟶* quoteᴷᶠ fs xs → payOf fs P ⟶* quoteᴷᶠ fs xs
payOf-q []                                ⟨⟩       rP = done
payOf-q (G.fld _ zero ∷ fs)               (a ,ᶠ xs) rP = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))
payOf-q (G.fld _ (suc zero) ∷ fs)         (a ,ᶠ xs) rP = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))
payOf-q (G.fld _ (suc (suc zero)) ∷ fs)   (a ,ᶠ xs) rP = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))
payOf-q (G.fld _ (suc (suc (suc _))) ∷ fs) (a ,ᶠ xs) rP = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))
payOf-q (G.fnat ∷ fs)                     (n ,ᶠ xs) rP = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))

-- the field at a position, read off the quoted payload
fldAt-q : ∀ {fs s b Γ} (i : FldK fs s b) (xs : G.⟦_⟧ KBSig fs Γ) {P : RTm Θ} → P ⟶* quoteᴷᶠ fs xs → fldAt i P ⟶* quoteᴷ (getF i xs)
fldAt-q fhere      xs rP = qhd xs rP
fldAt-q (fthere i) xs rP = fldAt-q i (tlF xs) (qtl xs rP)

-- the payload with a field replaced is the quotation with it replaced
setAt-q : ∀ {fs s b Γ} (i : FldK fs s b) (xs : G.⟦_⟧ KBSig fs Γ) (E : G.Tm KBSig s (Γ ⋯ b)) {P e : RTm Θ} →
          P ⟶* quoteᴷᶠ fs xs → e ⟶* quoteᴷ E → setAt i P e ⟶* quoteᴷᶠ fs (setF i xs E)
setAt-q {fs = G.fld _ zero ∷ fs}               fhere (a ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ re) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))
setAt-q {fs = G.fld _ (suc zero) ∷ fs}         fhere (a ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ re) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))
setAt-q {fs = G.fld _ (suc (suc zero)) ∷ fs}   fhere (a ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ re) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))
setAt-q {fs = G.fld _ (suc (suc (suc _))) ∷ fs} fhere (a ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ re) (⟶*-pairʳ (payOf-q fs xs (sndβ rP)))
setAt-q {fs = G.fld _ zero ∷ fs}               (fthere i) (a ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (setAt-q i xs E (sndβ rP) re))
setAt-q {fs = G.fld _ (suc zero) ∷ fs}         (fthere i) (a ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (setAt-q i xs E (sndβ rP) re))
setAt-q {fs = G.fld _ (suc (suc zero)) ∷ fs}   (fthere i) (a ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (setAt-q i xs E (sndβ rP) re))
setAt-q {fs = G.fld _ (suc (suc (suc _))) ∷ fs} (fthere i) (a ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (setAt-q i xs E (sndβ rP) re))
setAt-q {fs = G.fnat ∷ fs}                     (fthere i) (n ,ᶠ xs) E rP re = ⟶*-trans (⟶*-pairˡ (fstβ rP)) (⟶*-pairʳ (setAt-q i xs E (sndβ rP) re))

------------------------------------------------------------------------
-- 2. ★ A ξ row decodes to a congruence step at its field
------------------------------------------------------------------------

module _ (D : RTm ε) where

  -- the reduction judgment, decoded below a size
  IHR : ℕ → Set
  IHR N = ∀ (s : Srt) {Γ : Cx} (t : G.Tm KBSig s Γ) {u : G.Tm KBSig s Γ} {r : RTm ε} → sz r < N →
          ◇ ⊢ r ∷ IMu Redₘ.J D (ixR s (dep Γ) (quoteᴷ t) (quoteᴷ u)) → IsNormal r → t ⟶ᴳ u

  private
    castD : {w T T' : RTm ε} → T ≡ T' → ◇ ⊢ w ∷ El (dpay Redₘ.J D T) → ◇ ⊢ w ∷ El (dpay Redₘ.J D T')
    castD e d = ⊢-cast (cong (λ Z → El (dpay Redₘ.J D Z)) e) d

    βD : {w a : RTm ε} {f : RTm (ε ∙)} → ◇ ⊢ w ∷ El (dpay Redₘ.J D (app (lam f) a)) → ◇ ⊢ w ∷ El (dpay Redₘ.J D (subTm (single a) f))
    βD d = ⊢conv d (red→≅ᵀ (⟶ᵀ*-El (⟶*-dpayᶜ (step (β _ _) done))))

    -- the premise's index, at the quoted field and reduct
    premX : (s : Srt) (b : ℕ) (Γ : Cx) {t t' e e' : RTm ε} → t ⟶* t' → e ≡ e' →
            IMu Redₘ.J D (ixR s (nsucs b (dep Γ)) t e) ≅ᵀ IMu Redₘ.J D (ixR s (dep (Γ ⋯ b)) t' e')
    premX s b Γ {t} {e = e} rt refl =
      subst (λ d → IMu Redₘ.J D (ixR s (nsucs b (dep Γ)) t e) ≅ᵀ IMu Redₘ.J D (ixR s d _ e)) (sym (dep-⋯ Γ b))
            (red→≅ᵀ (⟶ᵀ*-IMu (⟶*-pairʳ (⟶*-pairˡ rt))))

  decXi : {N : ℕ} → IHR N → ∀ {s} (c : KCon s) {s' b} (i : FldK (kfields c) s' b) {Γ : Cx}
          (xs : G.⟦_⟧ KBSig (kfields c) Γ) (u : G.Tm KBSig s Γ) {q w : RTm ε} → sz w < N →
          ◇ ⊢ w ∷ El (dpay Redₘ.J D ⌜ xiRow c i q (dep Γ) (quoteᴷᶠ (kfields c) xs) (quoteᴷ u) ⌝ᵗ) → IsNormal w →
          G.node c xs ⟶ᴳ u
  decXi ih {s} c {s'} {b} i {Γ} xs u hw dw nw =
    pay-σ dw done nw ▷ λ { (e , (w₁ , (eq , ((de , dw₁) , (ne , nw₁))))) →
    unqS s' b Γ de ne ▷ λ { (E , eE) →
    pay-ρ (castD (βxi c i (dep Γ) (quoteᴷᶠ (kfields c) xs) (quoteᴷ u) e) (βD dw₁)) done nw₁
    ▷ λ { (r , (w₂ , (eq₂ , ((dr , dw₂) , (nr , nw₂))))) →
    pay-σ dw₂ done nw₂ ▷ λ { (v , (_ , (_ , ((dv , _) , (nv , _))))) →
    subst (G.node c xs ⟶ᴳ_)
      (sym (agree-eq s u (G.node c (setF i xs E)) (idrefl-decᶜ dv nv) done
                     (⟶*-con (⟶*-pairʳ (setAt-q i xs E done (≡→⟶* eE))))))
      (RedK.⟶cong (stepAt _⊳_ i
        (ih s' (getF i xs) {E} (<ˡ eq₂ (<ʳ eq hw)) (⊢conv dr (premX s' b Γ (fldAt-q i xs done) eE)) nr))) } } } }

  -- ★ the handlers of a former's ξ rows, before those of a tail
  xiH : {N : ℕ} → IHR N → ∀ {s} (c : KCon s) (fs : List (G.Field Srt)) (ιˣ : ∀ {s' b} → FldK fs s' b → FldK (kfields c) s' b)
        {Γ : Cx} (xs : G.⟦_⟧ KBSig (kfields c) Γ) (u : G.Tm KBSig s Γ) {q : RTm ε} {n : ℕ} {tl : Cons ε n} →
        Handlers< N Redₘ.J D tl (G.node c xs ⟶ᴳ u) →
        Handlers< N Redₘ.J D (xiCs c fs ιˣ q (dep Γ) (quoteᴷᶠ (kfields c) xs) (quoteᴷ u) tl) (G.node c xs ⟶ᴳ u)
  xiH ih c []               ιˣ xs u         hs = hs
  xiH ih c (G.fld _ _ ∷ fs) ιˣ xs u {q = q} hs =
    (λ hw dw nw → decXi ih c (ιˣ fhere) xs u {q = q} hw dw nw) , xiH ih c fs (λ i → ιˣ (fthere i)) xs u {q = q} hs
  xiH ih c (G.fnat ∷ fs)    ιˣ xs u {q = q} hs = xiH ih c fs (λ i → ιˣ (fthere i)) xs u {q = q} hs
