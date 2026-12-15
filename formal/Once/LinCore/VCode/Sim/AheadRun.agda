-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Sim.AheadRun (was `VAhead`, T4b) — plan 0.159 R2b (D673 (c), D679, D682): ★ THE
-- MACHINE AHEAD OF THE IMAGE. When VCode has run a block whole (the sum
-- fold's loop) while the image is still to walk it, the relation holds a
-- PREDICTED image path to where they meet again: io-free, ending at no
-- `halted`. Any step the image actually takes from a point of that path is
-- the path's next step (`ahead-step`: its target, by `Image.StepFunction.step-det`
-- under `PrimOK`, read from the keys invariant and the predicted step), and
-- shows the world nothing (`Image.StepFunction.step-ios`). The machine stays where it
-- is; the path's loop entries are paid from the credit (D679).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.List.Base using ([]; _++_)
open import Data.List.Properties using (++-conicalˡ; ++-conicalʳ)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; trans)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.VCode.Sim.AheadRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw using (Trace)
open import Once.LinCore.Events.Semantics fmt ans bw using (ios; ios-++)
open import Once.LinCore.Image.Configurations fmt bw using (Cfg)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; halted; _⨾_; prim)
open import Once.LinCore.Image.Run fmt ans bw using (Ret; StepI; Shuffle; halted-stuck;
  i-shuffle; i-xchg; i-prim; i-opend; i-case₁; i-case₂; i-ecase₁; i-ecase₂; i-call; i-ret; i-reti; i-loop; i-icall;
  i-oncify; i-icallω; i-iobs; i-ccopy; i-ncopy; i-lcopy; i-cfree; i-nfree; i-open1; i-nopen; i-reclose; i-recloseν;
  i-fopen; i-fopenν;
  sh-unpair; sh-pair; sh-swap; sh-unit; sh-untag; sh-untag₁; sh-tag₁; sh-elend; sh-eunlend; sh-elift; sh-efst; sh-esnd;
  sh-epair; sh-eout; sh-eoutq; sh-eapp; sh-epop; sh-eword; sh-openω; sh-copen; sh-copenν)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; _⟫_; loops)
open import Once.LinCore.Image.Universe fmt bw using (Univ; module In)
open import Once.LinCore.Image.PrimShallow fmt ans bw using (PrimG; pg-ρ; pg-ρ⁻; pg-λ; pg-λ⁻; pg-α; pg-α⁻; pg-swap; pg-inl; pg-inr;
  pg-dist; pg-In; pg-Outμ; pg-drop; pg-clo; pg-const; pg-op; pg-lam; pg-lamω; pg-lamωᶜ; pg-unf; PrimI; pi-g; pi-bsw)
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV; isSwap; is-inr; is-inl)
import Data.Bool
open import Once.LinCore.Image.StepFunction fmt ans bw using (PrimOK; conf; step-det; step-ios; run-opOK)

------------------------------------------------------------------------
-- 1. An io-free trace, split
------------------------------------------------------------------------

nio-split : ∀ t₁ t₂ → ios (t₁ ++ t₂) ≡ [] → ios t₁ ≡ [] × ios t₂ ≡ []
nio-split t₁ t₂ e = let e′ = trans (Relation.Binary.PropositionalEquality.sym (ios-++ t₁ t₂)) e
                    in ++-conicalˡ (ios t₁) (ios t₂) e′ , ++-conicalʳ (ios t₁) (ios t₂) e′

-- a path that ends at no `halted` passes through none
path-nh : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
        → StepsI c r m n t c′ r′ m′ n′ → (c′ ≡ halted → ⊥) → c ≡ halted → ⊥
path-nh done nh e        = nh e
path-nh (st ⟫ _) nh e    = halted-stuck e st

module _ (U : Univ) where
  open In U using (PrimIn; CIn)

  ----------------------------------------------------------------------
  -- 2. PrimOK at a point of the path
  ----------------------------------------------------------------------

  -- ★ the keys invariant's prims are the image's generators
  -- the one case a prim: the braiding of a sum
  bswI : ∀ {Γ E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} (s : SwapV f g) → Data.Bool.T (isSwap s) → PrimI (lcase f g)
  bswI (sw is-inr is-inl) _ = pi-bsw
  bswI nsw ()

  primIn-G : ∀ {Γ} {ds : Defs Γ} {E A B} (g : Tm Γ E A B) → PrimIn ds g → PrimI g
  primIn-G ρl p          = pi-g pg-ρ
  primIn-G ρl⁻ p         = pi-g pg-ρ⁻
  primIn-G lul p         = pi-g pg-λ
  primIn-G lul⁻ p        = pi-g pg-λ⁻
  primIn-G lassoc p      = pi-g pg-α
  primIn-G lassoc⁻ p     = pi-g pg-α⁻
  primIn-G lswap p       = pi-g pg-swap
  primIn-G linl p        = pi-g pg-inl
  primIn-G linr p        = pi-g pg-inr
  primIn-G ldist p       = pi-g pg-dist
  primIn-G lIn p         = pi-g pg-In
  primIn-G lOutμ p       = pi-g pg-Outμ
  primIn-G drop p        = pi-g pg-drop
  primIn-G (lclo F q) p  = pi-g pg-clo
  primIn-G (lconst v) p  = pi-g pg-const
  primIn-G (lop s) p     = pi-g pg-op
  primIn-G (llam b γ) p  = pi-g pg-lam
  primIn-G (llamω b γ) p = pi-g pg-lamω
  primIn-G (llamωᶜ b γ) p = pi-g pg-lamωᶜ
  primIn-G lunf p        = pi-g pg-unf
  primIn-G lid ()
  primIn-G (f ∘l g) ()
  primIn-G (f ⊗l g) ()
  primIn-G dup ()
  primIn-G (lcase f g) p  = bswI (swapV f g) p
  primIn-G lzero ()
  primIn-G (lcata F w a) ()
  primIn-G (lapp q) ()
  primIn-G (lend b) ()
  primIn-G (blift f) ()
  primIn-G (bfst f) ()
  primIn-G (bsnd f) ()
  primIn-G (bcaseE f g) ()
  primIn-G (bout f) ()
  primIn-G bcopy ()
  primIn-G (bapp q) ()
  primIn-G lev ()
  primIn-G bev ()
  primIn-G levω ()
  primIn-G lout ()
  primIn-G (liter f β) ()

  private
    -- a shuffle's instruction is no prim
    shuffle-ok : ∀ {sh sh′ U′} {ins} {k : Codeᴵ sh′ U′} {m : Cfg sh} {m′ t₀} → Shuffle ins m m′ t₀ → PrimOK (ins ⨾ k) m
    shuffle-ok sh-unpair      = tt
    shuffle-ok sh-pair        = tt
    shuffle-ok sh-swap        = tt
    shuffle-ok sh-unit        = tt
    shuffle-ok sh-untag       = tt
    shuffle-ok sh-untag₁      = tt
    shuffle-ok sh-tag₁        = tt
    shuffle-ok sh-elend       = tt
    shuffle-ok sh-eunlend     = tt
    shuffle-ok sh-elift       = tt
    shuffle-ok (sh-epair _)   = tt
    shuffle-ok (sh-efst _)    = tt
    shuffle-ok (sh-esnd _)    = tt
    shuffle-ok (sh-eout _)    = tt
    shuffle-ok (sh-eoutq _)   = tt
    shuffle-ok (sh-eapp _)    = tt
    shuffle-ok sh-epop        = tt
    shuffle-ok (sh-eword _)   = tt
    shuffle-ok (sh-openω _)   = tt
    shuffle-ok (sh-copen _)   = tt
    shuffle-ok (sh-copenν _)  = tt

  -- ★ PrimOK where a predicted step that shows nothing and does not halt starts
  ok-of : ∀ {T sh U′ sh₁ U₁} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t₀} {c₁ : Codeᴵ sh₁ U₁} {r₁ m₁ n₁}
        → CIn c → StepI c r m n t₀ c₁ r₁ m₁ n₁ → ios t₀ ≡ [] → (c₁ ≡ halted → ⊥) → PrimOK c m
  ok-of C (i-shuffle s) e nh             = shuffle-ok s
  ok-of {c = prim ds g ⨾ k} (p , _) (i-prim rn) e nh = let pg = primIn-G g p in pg , run-opOK pg rn e
  ok-of C (i-opend q) e nh               = ⊥-elim (nh refl)
  ok-of C (i-xchg _) e nh                = tt
  ok-of C i-case₁ e nh                   = tt
  ok-of C i-case₂ e nh                   = tt
  ok-of C (i-ecase₁ _) e nh              = tt
  ok-of C (i-ecase₂ _) e nh              = tt
  ok-of C i-call e nh                    = tt
  ok-of C i-ret e nh                     = tt
  ok-of C i-reti e nh                    = tt
  ok-of C i-loop e nh                    = tt
  ok-of C i-icall e nh                   = tt
  ok-of C i-oncify e nh                  = tt
  ok-of C (i-icallω _) e nh              = tt
  ok-of C i-iobs e nh                    = tt
  ok-of C (i-ccopy _) e nh               = tt
  ok-of C (i-ncopy _) e nh               = tt
  ok-of C (i-lcopy _) e nh               = tt
  ok-of C i-cfree e nh                   = tt
  ok-of C i-nfree e nh                   = tt
  ok-of C i-open1 e nh                   = tt
  ok-of C i-nopen e nh                   = tt
  ok-of C (i-reclose _) e nh             = tt
  ok-of C (i-recloseν _) e nh            = tt
  ok-of C i-fopen e nh                   = tt
  ok-of C i-fopenν e nh                  = tt

  ----------------------------------------------------------------------
  -- 3. ★ The step the image takes from a point of the path
  ----------------------------------------------------------------------

  private
    land : ∀ {T sh₁ U₁ sh′ U″ sh* U*} {c₁ : Codeᴵ sh₁ U₁} {r₁ : Ret U₁ T} {m₁ n₁} {c′ : Codeᴵ sh′ U″} {r′ m′ n′}
             {t₂} {c* : Codeᴵ sh* U*} {r* m* n*}
         → conf c′ r′ m′ n′ ≡ conf c₁ r₁ m₁ n₁ → StepsI c₁ r₁ m₁ n₁ t₂ c* r* m* n* → StepsI c′ r′ m′ n′ t₂ c* r* m* n*
    land refl rest = rest

    land-loops : ∀ {T sh₁ U₁ sh′ U″ sh* U*} {c₁ : Codeᴵ sh₁ U₁} {r₁ : Ret U₁ T} {m₁ n₁} {c′ : Codeᴵ sh′ U″} {r′ m′ n′}
                   {t₂} {c* : Codeᴵ sh* U*} {r* m* n*}
               → (eq : conf c′ r′ m′ n′ ≡ conf c₁ r₁ m₁ n₁) (rest : StepsI c₁ r₁ m₁ n₁ t₂ c* r* m* n*) → loops (land eq rest) ≡ loops rest
    land-loops refl rest = refl

    land-nh : ∀ {T sh₁ U₁ sh′ U″} {c₁ : Codeᴵ sh₁ U₁} {r₁ : Ret U₁ T} {m₁ n₁} {c′ : Codeᴵ sh′ U″} {r′ m′ n′}
            → conf c′ r′ m′ n′ ≡ conf c₁ r₁ m₁ n₁ → (c₁ ≡ halted → ⊥) → c′ ≡ halted → ⊥
    land-nh refl nh = nh

  -- ★ any step from a point of an io-free path ending at no `halted`: the path's own (its target),
  -- showing nothing
  ahead-step : ∀ {T sh U′ sh₁ U₁ sh′ U″ sh* U*} {c : Codeᴵ sh U′} {r : Ret U′ T} {m n t₀ t₂}
                 {c₁ : Codeᴵ sh₁ U₁} {r₁ m₁ n₁} {c* : Codeᴵ sh* U*} {r* m* n*} {t} {c′ : Codeᴵ sh′ U″} {r′ m′ n′}
             → CIn c → (st₀ : StepI c r m n t₀ c₁ r₁ m₁ n₁) → (rest : StepsI c₁ r₁ m₁ n₁ t₂ c* r* m* n*)
             → ios (t₀ ++ t₂) ≡ [] → (c* ≡ halted → ⊥)
             → (st : StepI c r m n t c′ r′ m′ n′)
             → Σ (StepsI c′ r′ m′ n′ t₂ c* r* m* n*) λ rest′ → loops rest′ ≡ loops rest × ios t₂ ≡ [] × ios t ≡ []
  ahead-step {t₀ = t₀} {t₂ = t₂} C st₀ rest e nh st =
    let (e₀ , e₂) = nio-split t₀ t₂ e
        nh₁ = path-nh rest nh
        ok  = ok-of C st₀ e₀ nh₁
        eq  = step-det ok st st₀
    in land eq rest , land-loops eq rest , e₂ , step-ios ok st (land-nh eq nh₁)

