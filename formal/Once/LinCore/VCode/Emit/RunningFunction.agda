-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.RunningFunction — plan 0.159 step 4a (3e): ★ WHICH FUNCTION A VCODE STATE RUNS (`RunsAt G F`): it is
-- placed in `F`, in `F`'s frame, and each suspended caller in a function of `G`, in its frame. `Placed.Placed` says the places alone.
-- A step that is no call and no return stays in `F` (`stay`), a return goes to a caller (`back`), a call to a function found (`into`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)
import Once.LinCore.VCode.Syntax

module Once.LinCore.VCode.Emit.RunningFunction (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
  (fr : Once.LinCore.VCode.Syntax.VFun fmt ℕ → ℕ) (VP : List (Once.LinCore.VCode.Syntax.VFun fmt ℕ)) where

import Data.Nat
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (EntryId; e-fn)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; module VBlock; VIns; VCode; _⨾_; jmp; brt; ret; leave; module Step; module Machine)
open import Once.LinCore.VCode.Machine.Straight fmt using (module Straight; Headed; hd-call; hd-callt; hd-callc; hd-straight; headed)
import Once.LinCore.VCode.Emit.Placed
open Once.LinCore.VCode.Emit.Placed fmt using (PlacedIn; Pos; pos-tail; here)
open Once.LinCore.VCode.Emit.Placed.Placed fmt {FS} {ℕ} Data.Nat._≟_ ldConst fr VP using (At; Stays; stayS)
open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; module Mem; gets; run; withI)
open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; Susp; susp; module Susp; stepS; jumpS; callS; faultS; findFn; blockAt; codeEntry)

module _ (G : VFun ℕ → Set) where

  Caller : Susp → Set
  Caller sp = Σ (VFun ℕ) λ F → G F × PlacedIn F (Susp.sblocks sp) (Susp.scode sp) × (Susp.sframe sp ≡ fr F)

  -- ★ `F` runs, called from functions of `G`
  record RunsAt (F : VFun ℕ) (σ : VState) : Set where
    constructor runs-at
    field
      at    : At F σ
      frm   : VState.frame σ ≡ fr F
      stk   : All Caller (VState.stack σ)

  private
    ifP : ∀ (Q : VState → Set) (b : Bool) {x y : VState} → Q x → Q y → Q (if b then x else y)
    ifP Q true  p q = p
    ifP Q false p q = q

    mayP : ∀ {A : Set} (Q : VState → Set) (o : Maybe A) {f : A → VState} {d} → (∀ a → o ≡ just a → Q (f a)) → Q d → Q (maybe′ f d o)
    mayP Q (just a) p q = p a refl
    mayP Q nothing  p q = q

    hlt : VState → Bool
    hlt σ = LocState.halted (Mem.loc (VState.vmem σ))

    Framed : ℕ → VState → Set
    Framed b σ = VState.frame σ ≡ b

    jumpF : ∀ σ l as → Framed (VState.frame σ) (jumpS σ l as)
    jumpF σ l as = mayP (Framed (VState.frame σ)) (blockAt (VState.blocks σ) l)
      (λ b _ → mayP (Framed (VState.frame σ)) (gets (VState.env σ) as) (λ _ _ → refl) refl) refl

    -- a step that is no call and no return keeps the frame
    stayF : ∀ σ → Stays (VState.code σ) → Framed (VState.frame σ) (stepS VP σ)
    stayF (vstate f bl (i ⨾ c) e m st) = go (headed i)
      where
        go : ∀ {i} → Headed i → Stays (i ⨾ c) → Framed f (stepS VP (vstate f bl (i ⨾ c) e m st))
        go hd-call  ()
        go hd-callt ()
        go hd-callc ()
        go (hd-straight s) _ = subst (Framed f) (sym (Straight.steps s Data.Nat._≟_ ldConst fr VP f bl c e m st)) (ifP (Framed f) (LocState.halted (Mem.loc m)) refl refl)
    stayF (vstate f bl (ret xs) e m st) ()
    stayF σ@(vstate f bl (jmp l as) e m st) _ = ifP (Framed f) (hlt σ) refl (jumpF σ l as)
    stayF σ@(vstate f bl (brt t l₀ a₀ l₁ a₁) e m st) _ =
      ifP (Framed f) (hlt σ) refl (mayP (Framed f) (e t)
        (λ x _ → mayP (Framed f) (FlatMachine.tag-test {FS} (just x)) (λ z _ → ifP (Framed f) z (jumpF σ l₀ a₀) (jumpF σ l₁ a₁)) refl) refl)
    stayF σ@(vstate f bl leave e m st) _ = ifP (Framed f) (hlt σ) refl refl

  -- ★ no call and no return: in `F` still
  stay : ∀ {F σ} → RunsAt F σ → Stays (VState.code σ) → RunsAt F (stepS VP σ)
  stay {F} {σ} (runs-at a f s) t =
    let (a′ , q) = stayS F σ a t in runs-at a′ (trans (stayF σ t) f) (subst (All Caller) (sym q) s)

  -- ★ a return: in the caller, or stopped
  back : ∀ {F frm bl xs e m st} → RunsAt F (vstate frm bl (ret xs) e m st)
       → let σ′ = stepS VP (vstate frm bl (ret xs) e m st) in Σ (VFun ℕ) λ F′ → RunsAt F′ σ′ × (G F′ × (Σ Susp λ sp → st ≡ sp ∷ VState.stack σ′) ⊎ (F′ ≡ F) × (hlt σ′ ≡ true))
  back {F} {frm} {bl} {xs} {e} {m} {st} R = go (LocState.halted (Mem.loc m)) refl
    where
      σ = vstate frm bl (ret xs) e m st
      P : VState → Set
      P σ′ = Σ (VFun ℕ) λ F′ → RunsAt F′ σ′ × (G F′ × (Σ Susp λ sp → st ≡ sp ∷ VState.stack σ′) ⊎ (F′ ≡ F) × (hlt σ′ ≡ true))
      stopped : ∀ {m′} → LocState.halted (Mem.loc m′) ≡ true → P (record σ { vmem = m′ })
      stopped h = F , runs-at (RunsAt.at R) (RunsAt.frm R) (RunsAt.stk R) , inj₂ (refl , h)
      to : ∀ st′ → st ≡ st′ → All Caller st′ → ∀ o → P (Machine.retS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ st′ o)
      to []                     _ _                     o         = stopped refl
      to (susp b bl′ e′ c rs ∷ _) _ _                   nothing   = stopped refl
      to (susp b bl′ e′ c rs ∷ _) z ((F′ , g , p , q) ∷ s) (just ws) = F′ , runs-at p q s , inj₁ (g , _ , z)
      go : ∀ b → LocState.halted (Mem.loc m) ≡ b → P (if b then σ else Machine.retS {FS} {ℕ} Data.Nat._≟_ ldConst fr σ st (gets e xs))
      go true  h = stopped h
      go false h = to st refl (RunsAt.stk R) (gets e xs)

  -- ★ a call: in the function found, or stopped in `F`; `F` itself a caller
  Called : VFun ℕ → VState → Set
  Called F σ′ = Σ (VFun ℕ) λ F′ → RunsAt F′ σ′ × ((Σ EntryId λ q → findFn VP q ≡ just F′) ⊎ (F′ ≡ F))

  into : ∀ {F} → G F → ∀ {i c frm bl e m st} → RunsAt F (vstate frm bl (i ⨾ c) e m st)
       → RunsAt F (stepS VP (vstate frm bl (i ⨾ c) e m st)) ⊎ Called F (stepS VP (vstate frm bl (i ⨾ c) e m st))
  into {F} g {i} {c} {frm} {bl} {e} {m} {st} R@(runs-at (q , p) f s) = by (headed i) p
    where
      halt = LocState.halted (Mem.loc m)
      -- where it is, whatever the memory
      still : ∀ {i m′} → Pos F (i ⨾ c) → Called F (vstate frm bl (i ⨾ c) e m′ st)
      still p = F , runs-at (q , p) f s , inj₂ refl
      call : ∀ {i m′} → Pos F (i ⨾ c) → ∀ x ws rs → Called F (callS (vstate frm bl (i ⨾ c) e m′ st) (findFn VP x) ws c rs)
      call {i} {m′} p x ws rs = to (findFn VP x) refl
        where
          to : ∀ o → findFn VP x ≡ o → Called F (callS (vstate frm bl (i ⨾ c) e m′ st) o ws c rs)
          to (just h) e′ = h , runs-at (refl , inj₁ here) refl ((F , g , (q , pos-tail {F = F} p) , f) ∷ s) , inj₁ (x , e′)
          to nothing  e′ = still p
      by : ∀ {i} → Headed i → Pos F (i ⨾ c) → RunsAt F (stepS VP (vstate frm bl (i ⨾ c) e m st)) ⊎ Called F (stepS VP (vstate frm bl (i ⨾ c) e m st))
      by (hd-call {g′} {as} {rs})  p = inj₂ (ifP (Called F) halt (still p) (mayP (Called F) (gets e as) (λ ws _ → call p (e-fn g′) ws rs) (still p)))
      by (hd-callt {g′} {as} {rs}) p = inj₂ (ifP (Called F) halt (still p) (mayP (Called F) (gets e as) (λ ws _ → call p (e-fn g′) ws rs) (still p)))
      by (hd-callc {x} {w} {as} {rs}) p = inj₂ (ifP (Called F) halt (still p) (mayP (Called F) (e x)
        (λ u _ → mayP (Called F) (gets e as) (λ ws _ → mayP (Called F) (codeEntry (run (load-at w) (withI u m))) (λ y _ → call p y ws rs) (still p)) (still p)) (still p)))
      by (hd-straight {i} z) p = inj₁ (subst (RunsAt F) (sym (Straight.steps z Data.Nat._≟_ ldConst fr VP frm bl c e m st))
        (ifP (RunsAt F) halt (runs-at (q , p) f s) (runs-at (q , pos-tail {F = F} p) f s)))

  -- ★★ any step, the functions found and the callers among `Q`
  module _ (Q : VFun ℕ → Set) (found : ∀ q {F} → findFn VP q ≡ just F → Q F) (up : ∀ {F} → G F → Q F) where
    Runs : VState → Set
    Runs σ = Σ (VFun ℕ) λ F → Q F × RunsAt F σ

    private
      off : ∀ {F σ′} → Q F → Called F σ′ → Runs σ′
      off q (F′ , R , inj₁ (x , e)) = F′ , found x e , R
      off q (F′ , R , inj₂ refl)    = F′ , q , R

    step : (∀ {F} → Q F → G F) → ∀ {σ} → Runs σ → Runs (stepS VP σ)
    step dn {vstate f bl (i ⨾ c) e m st} (F , q , R) = by (into (dn q) R)
      where
        by : RunsAt F (stepS VP (vstate f bl (i ⨾ c) e m st)) ⊎ Called F (stepS VP (vstate f bl (i ⨾ c) e m st)) → Runs (stepS VP (vstate f bl (i ⨾ c) e m st))
        by (inj₁ R′) = F , q , R′
        by (inj₂ C)  = off q C
    step dn {vstate f bl (ret xs) e m st} (F , q , R) = by (back R)
      where
        by : (Σ (VFun ℕ) λ F′ → RunsAt F′ (stepS VP (vstate f bl (ret xs) e m st)) × (G F′ × _ ⊎ (F′ ≡ F) × _)) → Runs (stepS VP (vstate f bl (ret xs) e m st))
        by (F′ , R′ , inj₁ (g , _))    = F′ , up g , R′
        by (F′ , R′ , inj₂ (refl , _)) = F′ , q , R′
    step dn {vstate f bl (jmp l as) e m st}          (F , q , R) = F , q , stay R _
    step dn {vstate f bl (brt t l₀ a₀ l₁ a₁) e m st} (F , q , R) = F , q , stay R _
    step dn {vstate f bl leave e m st}               (F , q , R) = F , q , stay R _
