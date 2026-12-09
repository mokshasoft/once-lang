-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.PrimRenaming (was `VPrimRen`, T4b) — plan 0.159 R2b (D618): ★ THE RENAMING PRIMS.
-- VLower lowers ρ, λ, α (and inverses), a swap, a distribution, a drop and a
-- closure's tag to a renaming (`renP g ns ≡ ren r`): the moved value's words
-- are at the renamed names, and those stay below the counter.
--
-- (The word lemmas `ρ-W`…`tag-W` are `StepPrim.PrimW`'s, restated here so
-- the register path does not load the slot path, which is to be removed.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _⊔_)
import Data.Nat
import Data.Nat.Properties
open import Data.List.Base using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Properties using (length-++; ++-identityʳ; ++-assoc)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (take⁺; drop⁺; ++⁺)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Sim.PrimRenaming
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt using (Tm; Defs; _⊗t_; One; Ct; LF∙; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_)
open import Once.LinCore.Core.Values fmt bw using (MV; mone; mpair; minl; minr; wsz; tag)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module In)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Sim.Words fmt ans bw using (module VRelW)
import Once.LinCore.Events.Semantics
module Events = Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Events.Semantics fmt ans bw using (Run; gives; r-move; r-tmp; r-op; r-∘; r-⊗; r-cata; r-cata-reuse; r-lend; r-iter; r-drop; r-In; r-Outμ; r-lam; r-lamω; r-lamωᶜ; r-unf; r-dup; r-copy; r-case₁; r-case₂; r-app; r-lift; r-ev; r-evωᶜ; r-evω; r-nout; Move; mv-ρ; mv-ρ⁻; mv-λ; mv-λ⁻; mv-α; mv-α⁻; mv-swap; mv-dist₁; mv-dist₂; mv-clo)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (Nm; ren; renP)
import Once.LinCore.VCode.Sim.Names
open import Once.LinCore.VCode.Syntax fmt using (module Step)

module PR {FS : FrameSemantics} (U : Univ) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Rel {FS} U wordOf using (W)
  open VRelW {FS} U wordOf using (VV; vone; vpair; vinl; vinr; vct; vv-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (gets)
  open In U using (PrimIn)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (Below; gets-take; gets-drop; gets-++⁺)
  open Once.LinCore.VCode.Sim.Names.V fmt ans bw {FS} U wordOf ldConst using (ValN; valN-fst; valN-snd; valN-pair)

  ----------------------------------------------------------------------
  -- 1. the words moved
  ----------------------------------------------------------------------

  ρ-W : ∀ {rd A} {x : MV A} {w} → VV rd (mpair x mone) w → VV rd x w
  ρ-W {rd} {x = x} (vpair {wa = wa} p vone) = subst (VV rd x) (sym (++-identityʳ wa)) p

  ρ⁻-W : ∀ {rd A} {x : MV A} {w} → VV rd x w → VV rd (mpair x mone) w
  ρ⁻-W {rd} {x = x} {w} p = subst (VV rd (mpair x mone)) (++-identityʳ w) (vpair p vone)

  λ-W : ∀ {rd A} {x : MV A} {w} → VV rd (mpair mone x) w → VV rd x w
  λ-W (vpair vone p) = p

  λ⁻-W : ∀ {rd A} {x : MV A} {w} → VV rd x w → VV rd (mpair mone x) w
  λ⁻-W p = vpair vone p

  α-W : ∀ {rd A B C} {a : MV A} {b : MV B} {c : MV C} {w} → VV rd (mpair (mpair a b) c) w → VV rd (mpair a (mpair b c)) w
  α-W {rd} {a = a} {b} {c} (vpair {wb = wc} (vpair {wa = wa} {wb} pa pb) pc) =
    subst (VV rd (mpair a (mpair b c))) (sym (++-assoc wa wb wc)) (vpair pa (vpair pb pc))

  α⁻-W : ∀ {rd A B C} {a : MV A} {b : MV B} {c : MV C} {w} → VV rd (mpair a (mpair b c)) w → VV rd (mpair (mpair a b) c) w
  α⁻-W {rd} {a = a} {b} {c} (vpair {wa = wa} pa (vpair {wa = wb} {wc} pb pc)) =
    subst (VV rd (mpair (mpair a b) c)) (++-assoc wa wb wc) (vpair (vpair pa pb) pc)

  wsz-tag : ∀ F {l X} → wsz (LF∙ F X) ≡ wsz (LF∙ F (Ct l X))
  wsz-tag Idf      = refl
  wsz-tag Kone     = refl
  wsz-tag Kzero    = refl
  wsz-tag (Kb b)   = refl
  wsz-tag (Kμ G)   = refl
  wsz-tag (G ⊕f H) = cong suc (cong₂ _⊔_ (wsz-tag G) (wsz-tag H))
  wsz-tag (G ⊗f H) = cong₂ _+_ (wsz-tag G) (wsz-tag H)

  tag-W : ∀ F {l X rd} {x : MV (LF∙ F X)} {w} → VV rd x w → VV rd (tag {l} F x) w
  tag-W Idf      p           = vct p
  tag-W Kone     p           = p
  tag-W Kzero    {x = ()}    p
  tag-W (Kb b)   p           = p
  tag-W (Kμ G)   p           = p
  tag-W (G ⊕f H) (vinl p e)  = vinl (tag-W G p) (trans e (cong₂ _⊔_ (wsz-tag G) (wsz-tag H)))
  tag-W (G ⊕f H) (vinr p e)  = vinr (tag-W H p) (trans e (cong₂ _⊔_ (wsz-tag G) (wsz-tag H)))
  tag-W (G ⊗f H) (vpair p q) = vpair (tag-W G p) (tag-W H q)

  ----------------------------------------------------------------------
  -- 2. ★ distribution: `X`'s words swapped with the sum's tag
  ----------------------------------------------------------------------

  private
    drop-suc : ∀ {X : Set} k (ns : List X) → drop (suc k) ns ≡ drop 1 (drop k ns)
    drop-suc zero    ns       = refl
    drop-suc (suc k) []       = refl
    drop-suc (suc k) (n ∷ ns) = drop-suc k ns

    -- the pair's length after the swap, by the sum's
    dist-len : ∀ {X A B} (wx wa pad : List W) → length wx ≡ wsz X → length (wa ++ pad) ≡ wsz A ⊔ wsz B
             → length ((wx ++ wa) ++ pad) ≡ wsz (X ⊗t A) ⊔ wsz (X ⊗t B)
    dist-len {X} {A} {B} wx wa pad lx l =
      trans (cong length (++-assoc wx wa pad))
        (trans (length-++ wx)
          (trans (cong₂ _+_ lx l) (Data.Nat.Properties.+-distribˡ-⊔ (wsz X) (wsz A) (wsz B))))

  -- the distributed names
  distN : ℕ → Nm → Nm
  distN k ns = take 1 (drop k ns) ++ take k ns ++ drop (suc k) ns

  dist-gets : ∀ e k ns {wx t wb} → gets e (take k ns) ≡ just wx
            → gets e (drop k ns) ≡ just (t ∷ wb)
            → gets e (distN k ns) ≡ just (t ∷ wx ++ wb)
  dist-gets e k ns gx gs =
    gets-++⁺ e (take 1 (drop k ns)) _ (gets-take e 1 (drop k ns) gs)
      (gets-++⁺ e (take k ns) _ gx (trans (cong (gets e) (drop-suc k ns))
                                          (gets-drop e 1 (drop k ns) gs)))

  dist₁-V : ∀ {rd e X A B} {x : MV X} {a : MV A} ns → ValN rd e ns (mpair x (minl {B = B} a))
          → ValN rd e (distN (wsz X) ns) (minl {B = X ⊗t B} (mpair x a))
  dist₁-V {X = X} ns pv =
    let (wx , gx , px) = valN-fst ns pv
    in go {ns = ns} wx gx px (valN-snd ns pv)
    where
      go : ∀ {rd e X A B} {x : MV X} {a : MV A} {ns} wx → gets e (take (wsz X) ns) ≡ just wx → VV rd x wx → ValN rd e (drop (wsz X) ns) (minl {B = B} a)
         → ValN rd e (distN (wsz X) ns) (minl {B = X ⊗t B} (mpair x a))
      go {e = e} {X} {A} {B} {ns = ns} wx gx px (_ , gs , vinl {wa = wa} {pad} pa l) =
        _ , trans (dist-gets e (wsz X) ns gx gs) (cong (λ z → just (_ ∷ z)) (sym (++-assoc wx wa pad)))
          , vinl (vpair px pa) (dist-len {X} {A} {B} wx wa pad (vv-len px) l)

  dist₂-V : ∀ {rd e X A B} {x : MV X} {b : MV B} ns → ValN rd e ns (mpair x (minr {A = A} b))
          → ValN rd e (distN (wsz X) ns) (minr {A = X ⊗t A} (mpair x b))
  dist₂-V {X = X} ns pv =
    let (wx , gx , px) = valN-fst ns pv
    in go {ns = ns} wx gx px (valN-snd ns pv)
    where
      go : ∀ {rd e X A B} {x : MV X} {b : MV B} {ns} wx → gets e (take (wsz X) ns) ≡ just wx → VV rd x wx → ValN rd e (drop (wsz X) ns) (minr {A = A} b)
         → ValN rd e (distN (wsz X) ns) (minr {A = X ⊗t A} (mpair x b))
      go {e = e} {X} {A} {B} {ns = ns} wx gx px (_ , gs , vinr {wb = wb} {pad} pb l) =
        _ , trans (dist-gets e (wsz X) ns gx gs) (cong (λ z → just (_ ∷ z)) (sym (++-assoc wx wb pad)))
          , vinr (vpair px pb) (dist-len {X} {A} {B} wx wb pad (vv-len px) l)

  ----------------------------------------------------------------------
  -- 3. ★ A MOVE LOWERED TO A RENAMING: the value at the renamed names, which
  -- stay below the counter
  ----------------------------------------------------------------------

  move-ren : ∀ {Γ} {A B} {g : Tm Γ One A B} {v : MV A} {w : MV B} {rd e} ns {r}
           → Move g v w → renP g ns ≡ ren r → ValN rd e ns v → ValN rd e r w
  move-ren ns mv-ρ     refl (w , g , p) = w , g , ρ-W p
  move-ren ns mv-ρ⁻    refl (w , g , p) = w , g , ρ⁻-W p
  move-ren ns mv-λ     refl (w , g , p) = w , g , λ-W p
  move-ren ns mv-λ⁻    refl (w , g , p) = w , g , λ⁻-W p
  move-ren ns mv-α     refl (w , g , p) = w , g , α-W p
  move-ren ns mv-α⁻    refl (w , g , p) = w , g , α⁻-W p
  move-ren ns (mv-swap {A = A}) refl p = valN-pair (drop (wsz A) ns) (take (wsz A) ns) (valN-snd ns p) (valN-fst ns p)
  move-ren ns mv-dist₁ refl p = dist₁-V ns p
  move-ren ns mv-dist₂ refl p = dist₂-V ns p
  move-ren ns (mv-clo {F = F}) refl (w , g , p) = w , g , tag-W F p
  move-ren ns Events.mv-id    () p
  move-ren ns Events.mv-inl   () p
  move-ren ns Events.mv-inr   () p
  move-ren ns Events.mv-const () p

  move-below : ∀ {Γ} {A B} {g : Tm Γ One A B} {v : MV A} {w : MV B} {c} ns {r}
             → Move g v w → renP g ns ≡ ren r → Below c ns → Below c r
  move-below ns mv-ρ     refl b = b
  move-below ns mv-ρ⁻    refl b = b
  move-below ns mv-λ     refl b = b
  move-below ns mv-λ⁻    refl b = b
  move-below ns mv-α     refl b = b
  move-below ns mv-α⁻    refl b = b
  move-below ns (mv-swap {A = A}) refl b = ++⁺ (drop⁺ (wsz A) b) (take⁺ (wsz A) b)
  move-below ns (mv-dist₁ {X = X}) refl b = ++⁺ (take⁺ 1 (drop⁺ (wsz X) b)) (++⁺ (take⁺ (wsz X) b) (drop⁺ (suc (wsz X)) b))
  move-below ns (mv-dist₂ {X = X}) refl b = ++⁺ (take⁺ 1 (drop⁺ (wsz X) b)) (++⁺ (take⁺ (wsz X) b) (drop⁺ (suc (wsz X)) b))
  move-below ns mv-clo   refl b = b
  move-below ns Events.mv-id    () b
  move-below ns Events.mv-inl   () b
  move-below ns Events.mv-inr   () b
  move-below ns Events.mv-const () b

  -- a drop: no names
  drop-ren : ∀ {rd e} → ValN rd e [] mone
  drop-ren = [] , refl , vone

  ----------------------------------------------------------------------
  -- 4. ★ A RUN OF A RENAMING PRIM: by its run (a move, a drop, or one with
  -- temporaries woven in); a prim with code has no renaming, and a term that
  -- is no prim no lowering evidence
  ----------------------------------------------------------------------

  ren-vals : ∀ {Γ} {ds : Defs Γ} {A B} {g : Tm Γ One A B} {v : MV A} {w : MV B} {n n′ t rd e c}
           → Run ds g mone v n (gives w n′) t → PrimIn ds g → ∀ a {rn} → renP g a ≡ ren rn
           → ValN rd e a v → Below c a → ValN rd e rn w × Below c rn × n′ ≡ n
  ren-vals (r-move mv) pi a eq p b = move-ren a mv eq p , move-below a mv eq b , refl
  ren-vals {rd = rd} {e} r-drop pi a refl p b = drop-ren {rd} {e} , [] , refl
  ren-vals (r-tmp R _ _) pi a eq p b = ren-vals R pi a eq p b
  ren-vals r-In        pi a () p b
  ren-vals r-Outμ      pi a () p b
  ren-vals r-lam       pi a () p b
  ren-vals r-lamω      pi a () p b
  ren-vals r-lamωᶜ     pi a () p b
  ren-vals r-unf       pi a () p b
  ren-vals (r-op _)    pi a () p b
  ren-vals r-dup              () a eq p b
  ren-vals r-copy             () a eq p b
  ren-vals (r-∘ _ _)          () a eq p b
  ren-vals (r-⊗ _ _)          () a eq p b
  ren-vals (r-case₁ _)        () a eq p b
  ren-vals (r-case₂ _)        () a eq p b
  ren-vals (r-app _ _)        () a eq p b
  ren-vals (r-cata _ _ _)     () a eq p b
  ren-vals (r-cata-reuse _ _) () a eq p b
  ren-vals (r-lend _)         () a eq p b
  ren-vals (r-lift _)         () a eq p b
  ren-vals (r-ev _)           () a eq p b
  ren-vals (r-evωᶜ _)         () a eq p b
  ren-vals (r-evω _)          () a eq p b
  ren-vals (r-nout _)         () a eq p b
  ren-vals (r-iter _ _)       () a eq p b
