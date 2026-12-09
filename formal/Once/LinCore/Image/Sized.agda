-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

{-# OPTIONS --guardedness #-}

------------------------------------------------------------------------
-- Once.LinCore.Image.Sized (was `SizedI`, T4b)
--
-- ★ D471 on the image: every cell a configuration and its saved frames hold
-- is well-sized (`Events.Semantics.Sized`), step by step (`ws-stepI`): a step moves values
-- (or views them), runs a primitive (`sized`), or builds a cell of its
-- type's size (`i-reclose`).
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.Image.Sized
  (fmt : TargetNum)
  (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Data.Maybe.Base using (just; nothing)
open import Data.List.Base using (_∷_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym)
open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Image.Configurations fmt bw using (Stk; Slots; see; Cfg; start)
open import Once.LinCore.Image.Machine fmt bw using (Codeᴵ; topv; _⊳_)
open import Once.LinCore.Image.Run fmt ans bw
open import Once.LinCore.Image.Pointwise fmt ans bw using (PwE; PwS; PwC; PwR; pw-see; pw-seen; pw-shuffle)

-- ★ D510 (b): well-sized is pointwise (`Events.Semantics.sizedAt`), lifted by `Image.Pointwise`
WSE : ∀ {Es} → Slots Es → Set
WSE = PwE sizedAt

WSS : ∀ {S} → Stk S → Set
WSS = PwS sizedAt

WSC : ∀ {sh} → Cfg sh → Set
WSC = PwC sizedAt

WSR : ∀ {U T} → Ret U T → Set
WSR = PwR sizedAt

-- (D505: an exchange keeps the node's id and its functor, so its size)
ws-subst : ∀ {A B} (e : A ≡ B) (x : MV A) → Sized x → Sized (subst MV e x)
ws-subst refl x p = p

ws-xchg : ∀ {F L} {e : LF∙ F (μt F) ≡ L} {x x′ : MV (μt F)} {a a′ : MV L} → Xchg e x a x′ a′ → Sized x → Sized a → Sized x′ × Sized a′
ws-xchg {e = e} (xg {v = v} {w = w}) (sz , wv) wa = (sz , ws-subst (sym e) w wa) , ws-subst e v wv

ws-see : ∀ {E Es} (es : Slots (E ∷ Es)) → WSE es → Sized (see es)
ws-see = pw-see sizedAt

seen : ∀ {E Es} (es : Slots (E ∷ Es)) {v : MV E} → see es ≡ v → WSE es → Sized v
seen es eq w = pw-seen sizedAt {es = es} eq w

ws-topv : ∀ t {Es} (es : Slots (t ⊳ Es)) → WSE es → WSE (topv t es)
ws-topv nothing  es w = tt
ws-topv (just E) es w = ws-see es w , tt

-- the start: nothing held
ws-start : WSC start
ws-start = (tt , tt) , (tt , tt)

-- ★ a step keeps every held cell well-sized
ws-stepI : ∀ {T sh U sh′ U′} {c : Codeᴵ sh U} {r : Ret U T} {m n t} {c′ : Codeᴵ sh′ U′} {r′ : Ret U′ T} {m′ n′}
         → StepI c r m n t c′ r′ m′ n′ → WSC m → WSR r → WSC m′ × WSR r′
ws-stepI (i-shuffle s) c wr = pw-shuffle sizedAt s c , wr
ws-stepI (i-xchg g) (we , (wa , (wb , wo))) wr = (we , (proj₁ (ws-xchg g wa wb) , (proj₂ (ws-xchg g wa wb) , wo))) , wr
ws-stepI (i-prim run) (we , (wv , wo)) wr = (we , (sized run tt wv , wo)) , wr
ws-stepI (i-opend _) (we , (_ , wo)) wr = (we , wo) , wr
ws-stepI i-oncify c wr = c , wr
ws-stepI i-case₁ c wr = c , wr
ws-stepI i-case₂ c wr = c , wr
ws-stepI (i-ecase₁ {es = es} eq) (we , wo) wr = ((seen es eq we , we) , wo) , wr
ws-stepI (i-ecase₂ {es = es} eq) (we , wo) wr = ((seen es eq we , we) , wo) , wr
ws-stepI (i-call {es = es}) (we , (wa , wo)) wr = (ws-topv _ es we , (wa , tt)) , (we , (wo , wr))
ws-stepI i-ret (_ , (wb , _)) (we , (wo , wr)) = (we , (wb , wo)) , wr
ws-stepI i-reti c wr = c , wr
ws-stepI i-loop c wr = c , wr
ws-stepI i-icall (we , (wf , wo)) wr = (tt , (wf , tt)) , (we , (wo , wr))
ws-stepI (i-icallω {es = es} _) (we , (wa , wo)) wr = ((ws-see es we , tt) , (wa , tt)) , (we , (wo , wr))
ws-stepI i-iobs (we , (wn , wo)) wr = (tt , (wn , tt)) , (we , (wo , wr))
ws-stepI (i-ccopy {es = es} _) (we , (_ , wo)) wr = ((ws-see es we , tt) , (tt , tt)) , (we , (wo , wr))
ws-stepI (i-lcopy {es = es} {n = n} _) (we , (_ , wo)) wr =
  (we , (sized (r-leaf {ds = ε} (lf-copy {e = see es} {n = n})) (ws-see es we) tt , wo)) , wr
ws-stepI (i-ncopy {es = es} _) (we , (_ , wo)) wr = ((ws-see es we , tt) , (tt , tt)) , (we , (wo , wr))
ws-stepI i-cfree (we , (wf , wo)) wr = (tt , (wf , tt)) , (we , (wo , wr))
ws-stepI i-nfree (we , (wn , wo)) wr = (tt , (wn , tt)) , (we , (wo , wr))
ws-stepI i-open1 (we , (((_ , wx) , wa) , wo)) wr = (we , ((wx , wa) , wo)) , wr
ws-stepI i-nopen (we , ((_ , wp) , wo)) wr = (we , (wp , wo)) , wr
ws-stepI (i-reclose _) (we , (wx , wo)) wr = (we , ((refl , wx) , wo)) , wr
ws-stepI (i-recloseν _) (we , (wp , wo)) wr = (we , ((refl , wp) , wo)) , wr
ws-stepI i-fopen (we , ((_ , wx) , wo)) wr = (we , (wx , wo)) , wr
ws-stepI i-fopenν (we , ((_ , wp) , wo)) wr = (we , (wp , wo)) , wr
