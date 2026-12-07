-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShuffle — plan 0.159 R2b (D614): ★ A PLUMBING SHUFFLE IS
-- A RENAMING. The image's shuffles that VLower lowers to no code (pairs,
-- swaps, tags, lends, views) take no VCode step: the names after them
-- (`nextAt`'s next point) hold the shuffled configuration's words.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc)
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
import Data.List.Relation.Unary.Any
open import Data.List.Relation.Unary.All.Properties using (take⁺; drop⁺; ++⁺)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Unit using (⊤; tt)
open import Data.Empty using (⊥)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Flat using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
import Data.Nat

module Once.LinCore.VShuffle
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core fmt using (LTy)
open import Once.LinCore.Code fmt bw using (Sh; _∣_; Stk; []ˢ; _∷ˢ_; Slots; []ᵉ; vw; ln; see; tailˢ; seeAt; Cfg; _∥_)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.ImageRun fmt ans bw using (Shuffle; sh-unpair; sh-pair; sh-swap; sh-unit; sh-untag; sh-untag₁;
  sh-tag₁; sh-elend; sh-eunlend; sh-elift; sh-efst; sh-esnd; sh-epair; sh-eout; sh-eoutq; sh-eapp; sh-epop; sh-eword;
  sh-openω; sh-copen; sh-copenν)
open import Once.LinCore.Keys fmt bw
open import Once.LinCore.Values fmt bw using (MV; mpair; mct; mone; wsz)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VWords fmt ans bw using (module VRelW)
open import Once.LinCore.VCode fmt using (VCode; module Step)
open import Once.LinCore.VLower fmt bw
open import Once.LinCore.VLowBlocks fmt bw
open import Once.LinCore.VLowAt fmt bw
import Once.LinCore.VNames

-- the shuffles lowered to names only
Plumb : ∀ {sh sh′} → Insᴵ sh sh′ → Set
Plumb eout   = ⊥
Plumb eoutq  = ⊥
Plumb openω  = ⊥
Plumb copen  = ⊥
{-# CATCHALL #-}
Plumb _      = ⊤

module S (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (F : St)
         {FS : FrameSemantics} (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Lowering U ncty
  open At U ncty F
  open VRelW {FS} U wordOf using (VV; Rd; vpair; vct; vone)
  open Once.LinCore.VNames.V fmt ans bw {FS} U wordOf ldConst
  open Once.LinCore.VNames.N fmt ans bw {FS} ldConst using (Below)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env)

  -- a tag inside a pair is no word either
  valN-untag : ∀ {rd e l X A} {x : MV X} {a : MV A} ns → ValN rd e ns (mpair (mct {l = l} x) a) → ValN rd e ns (mpair x a)
  valN-untag ns (w , g , vpair (vct p) q) = w , g , vpair p q

  -- ★ the next point's names hold the shuffled configuration
  shuffle-names : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} {m m′ t} {rd : Rd} {e : Env}
                → Shuffle i m m′ t → (L : VLow (i ⨾ c)) (sg : Straight i) → Plumb i
                → CfgN rd e (VLow.nm L) m → CfgN rd e (VLow.nm (Next.L′ (nextAt L sg))) m′
  shuffle-names sh-unpair (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl (pe , pa , po) =
    pe , valN-fst a pa , valN-snd a pa , po
  shuffle-names sh-pair (vlow (v ∥ₙ (a ∷ b ∷ o)) (_ , _) k kg σ fi) sg pl (pe , pa , pb , po) =
    pe , valN-pair a b pa pb , po
  shuffle-names sh-swap (vlow (v ∥ₙ (a ∷ b ∷ o)) (_ , _) k kg σ fi) sg pl (pe , pa , pb , po) =
    pe , pb , pa , po
  shuffle-names sh-unit (vlow (v ∥ₙ o) (_ , _) k kg σ fi) sg pl (pe , po) =
    pe , ([] , refl , vone) , po
  shuffle-names sh-untag (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl (pe , pa , po) =
    pe , valN-untag a pa , po
  shuffle-names sh-untag₁ (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl (pe , pa , po) =
    pe , valN-ct⁻ a pa , po
  shuffle-names sh-tag₁ (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl (pe , pa , po) =
    pe , valN-ct⁺ a pa , po
  shuffle-names (sh-elend {es = es}) (vlow ((n ∷ v) ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl (pe , pa , po) =
    (valN-pair n _ (envN-see n v es pe) (valN-fst a pa) , pe) , valN-snd a pa , po
  shuffle-names (sh-eunlend {E = E}) (vlow ((n ∷ v) ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl ((pn , pv) , pa , po) =
    pv , valN-pair (drop (wsz E) n) a (valN-snd n pn) pa , po
  shuffle-names sh-elift (vlow (v ∥ₙ o) (_ , _) k kg σ fi) sg pl (pe , po) =
    (([] , refl , vone) , pe) , po
  shuffle-names (sh-efst {es = es} eq) (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl (pe , po) =
    (valN-fst n (subst (ValN _ _ n) eq (envN-see n v es pe)) , pe) , po
  shuffle-names (sh-esnd {es = es} eq) (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl (pe , po) =
    (valN-snd n (subst (ValN _ _ n) eq (envN-see n v es pe)) , pe) , po
  shuffle-names (sh-epair {q = q} {es = es} eq) (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl (pe , po) =
    (valN-pair n _ (envN-see n v es pe)
       (valN-snd (Data.List.Relation.Unary.All.lookup v q)
         (subst (ValN _ _ (Data.List.Relation.Unary.All.lookup v q)) eq (envN-seeAt v q (tailˢ es) (envN-tail n v es pe))))
     , pe) , po
  shuffle-names (sh-eapp {es = es} eq) (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl (pe , po) =
    (valN-ct⁻ n (subst (ValN _ _ n) eq (envN-see n v es pe)) , pe) , po
  shuffle-names sh-epop (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl ((_ , pe) , po) =
    pe , po
  shuffle-names (sh-eword {es = es} eq) (vlow ((n ∷ v) ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl (pe , pa , po) =
    pe , subst (ValN _ _ n) eq (envN-see n v es pe) , po
  shuffle-names (sh-eout _) L sg ()
  shuffle-names (sh-eoutq _) L sg ()
  shuffle-names (sh-openω _) L sg ()
  shuffle-names (sh-copen _) L sg ()
  shuffle-names (sh-copenν _) L sg ()

  -- an entry's names below, by its place
  belowA-lookup : ∀ {c Es T} (ns : All (λ _ → Nm) Es) (q : T ∈ Es) → BelowA c ns → Below c (Data.List.Relation.Unary.All.lookup ns q)
  belowA-lookup (n ∷ ns) (Data.List.Relation.Unary.Any.here refl) (b , _)  = b
  belowA-lookup (n ∷ ns) (Data.List.Relation.Unary.Any.there q)   (_ , bs) = belowA-lookup ns q bs

  -- ★ the next point's names stay below the counter (a plumbing shuffle takes none)
  shuffle-below : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} {m m′ t}
                → Shuffle i m m′ t → (L : VLow (i ⨾ c)) (sg : Straight i) → Plumb i
                → BelowN (St.fresh (VLow.σ L)) (VLow.nm L)
                → BelowN (St.fresh (VLow.σ (Next.L′ (nextAt L sg)))) (VLow.nm (Next.L′ (nextAt L sg)))
  shuffle-below (sh-unpair {A = A}) (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl (be , ba , bo) =
    be , take⁺ (wsz A) ba , drop⁺ (wsz A) ba , bo
  shuffle-below sh-pair (vlow (v ∥ₙ (a ∷ b ∷ o)) (_ , _) k kg σ fi) sg pl (be , ba , bb , bo) = be , ++⁺ ba bb , bo
  shuffle-below sh-swap (vlow (v ∥ₙ (a ∷ b ∷ o)) (_ , _) k kg σ fi) sg pl (be , ba , bb , bo) = be , bb , ba , bo
  shuffle-below sh-unit (vlow (v ∥ₙ o) (_ , _) k kg σ fi) sg pl (be , bo) = be , [] , bo
  shuffle-below sh-untag (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl b = b
  shuffle-below sh-untag₁ (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl b = b
  shuffle-below sh-tag₁ (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl b = b
  shuffle-below (sh-elend {X = X}) (vlow ((n ∷ v) ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl ((bn , bv) , ba , bo) =
    (++⁺ bn (take⁺ (wsz X) ba) , bn , bv) , drop⁺ (wsz X) ba , bo
  shuffle-below (sh-eunlend {E = E}) (vlow ((n ∷ v) ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl ((bn , bv) , ba , bo) =
    bv , ++⁺ (drop⁺ (wsz E) bn) ba , bo
  shuffle-below sh-elift (vlow (v ∥ₙ o) (_ , _) k kg σ fi) sg pl (be , bo) = ([] , be) , bo
  shuffle-below (sh-efst {E₁ = E₁} _) (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl ((bn , bv) , bo) =
    (take⁺ (wsz E₁) bn , bn , bv) , bo
  shuffle-below (sh-esnd {E₁ = E₁} _) (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl ((bn , bv) , bo) =
    (drop⁺ (wsz E₁) bn , bn , bv) , bo
  shuffle-below (sh-epair {Y = Y} {q = q} _) (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl ((bn , bv) , bo) =
    (++⁺ bn (drop⁺ (wsz Y) (belowA-lookup v q bv)) , bn , bv) , bo
  shuffle-below (sh-eapp _) (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl ((bn , bv) , bo) = (bn , bn , bv) , bo
  shuffle-below sh-epop (vlow ((n ∷ v) ∥ₙ o) (_ , _) k kg σ fi) sg pl ((_ , bv) , bo) = bv , bo
  shuffle-below (sh-eword _) (vlow ((n ∷ v) ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl ((bn , bv) , ba , bo) = (bn , bv) , bn , bo
  shuffle-below (sh-eout _) L sg ()
  shuffle-below (sh-eoutq _) L sg ()
  shuffle-below (sh-openω _) L sg ()
  shuffle-below (sh-copen _) L sg ()
  shuffle-below (sh-copenν _) L sg ()

  -- ★ a plumbing shuffle emits nothing
  shuffle-ins : ∀ {sh sh′ T} {i : Insᴵ sh sh′} {c : Codeᴵ sh′ T} {m m′ t}
              → Shuffle i m m′ t → (L : VLow (i ⨾ c)) (sg : Straight i) → Plumb i → Next.ins (nextAt L sg) ≡ []
  shuffle-ins sh-unpair      (vlow (v ∥ₙ (a ∷ o)) (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-pair        (vlow (v ∥ₙ (a ∷ b ∷ o)) (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-swap        (vlow (v ∥ₙ (a ∷ b ∷ o)) (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-unit        (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-untag       (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-untag₁      (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-tag₁        (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-elend       (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-eunlend     (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-elift       (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins (sh-efst _)    (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins (sh-esnd _)    (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins (sh-epair _)   (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins (sh-eapp _)    (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins sh-epop        (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins (sh-eword _)   (vlow nm (_ , _) k kg σ fi) sg pl = refl
  shuffle-ins (sh-eout _)    L sg ()
  shuffle-ins (sh-eoutq _)   L sg ()
  shuffle-ins (sh-openω _)   L sg ()
  shuffle-ins (sh-copen _)   L sg ()
  shuffle-ins (sh-copenν _)  L sg ()
