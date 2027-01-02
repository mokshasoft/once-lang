-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.FramedVia — plan 0.159 step 4a (3g): THE PROGRAM'S TWO IMAGES ARE ONE THROUGH THE REGISTER
-- (`Image.ThroughRegister.Via`): of a list of pieces, the framed ones' bodies checked (`FramedTwin.bodyB`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Image.FramedVia (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
  (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) where

open import Data.Nat.Base using (zero; suc)
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; concatMap)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_,_; proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; subst)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open import Once.LinCore.VCode.Emit.FramedMap fmt {FS} ldConst k ro H using (Piece; pl; fr; plainP; emitP; code; emit; Ok)
import Once.LinCore.VCode.Emit.FramedTwin
import Once.LinCore.VCode.Emit.FramedCode
open EmitAt ldConst k ro H using (viaF; rF)
open import Once.LinCore.VCode.Image.ThroughRegister {FS} rF using (Sw; same; sw-ld; sw-st; sw-ad₀; Via; []; _∷_; via-refl; via-++)
open FlatMachine {FS} using (fetch)

private
  module FT (n : ℕ) = Once.LinCore.VCode.Emit.FramedTwin fmt {FS} ldConst k ro H n using (Form; body-ok; s-br; s-jmp; s-lab; s-mv; s-one)
  module FC (n : ℕ) = Once.LinCore.VCode.Emit.FramedCode fmt {FS} ldConst k ro H n using (Move; One; call-one; m-at; m-keep; m-pop; m-push; m-ret; o-addr; o-alloc; o-bit; o-bumpt; o-call; o-chain; o-code; o-const; o-fits; o-get; o-ld; o-put; o-reg; o-room; o-sig; o-slot₀; o-st; o-tag; o-z)

  -- one instruction for one, through the register
  Thru : AbstractInstr → Set
  Thru i = Via (i ∷ []) (viaF i)

  thru-one : ∀ n {i} → FC.One n i → Thru i
  thru-one n (FC.o-get j r _ _)   = sw-ld j r ∷ []
  thru-one n (FC.o-put r j _)     = sw-st r j ∷ []
  thru-one n (FC.o-reg _ _ _)     = same ∷ []
  thru-one n (FC.o-tag _ _ _)     = same ∷ []
  thru-one n (FC.o-const _ _ _ _) = same ∷ []
  thru-one n (FC.o-code _ _ _)    = same ∷ []
  thru-one n (FC.o-addr _ _ _ _)  = same ∷ []
  thru-one n (FC.o-ld _ _ _ _)    = same ∷ []
  thru-one n (FC.o-st _ _ _)      = same ∷ []
  thru-one n (FC.o-alloc _ _ _)   = same ∷ []
  thru-one n (FC.o-bumpt _ _ _)   = same ∷ []
  thru-one n (FC.o-chain _ _ _)   = same ∷ []
  thru-one n FC.o-z               = same ∷ []
  thru-one n FC.o-fits            = same ∷ []
  thru-one n (FC.o-room _)        = same ∷ []
  thru-one n (FC.o-bit _ _)       = same ∷ []
  thru-one n (FC.o-sig _ _ _ _)   = same ∷ []
  thru-one n (FC.o-slot₀ r _ _)   = sw-ad₀ r ∷ []
  thru-one n {i} (FC.o-call si _ _ q) = subst (Via (i ∷ [])) (sym (FC.call-one n si q)) (same ∷ [])

  thru-move : ∀ n {i} → FC.Move n i → Thru i
  thru-move n (FC.m-push _)  = same ∷ []
  thru-move n (FC.m-keep _)  = same ∷ []
  thru-move n (FC.m-at _ _)  = same ∷ []
  thru-move n (FC.m-pop _ _) = same ∷ []
  thru-move n (FC.m-ret _)   = same ∷ []

  thru : ∀ n {t i} → FT.Form n t i → Thru i
  thru n (FT.s-one o)      = thru-one n o
  thru n (FT.s-lab _)      = same ∷ []
  thru n (FT.s-jmp _ _)    = same ∷ []
  thru n (FT.s-br _ _ _ _) = same ∷ []
  thru n (FT.s-mv m)       = thru-move n m

  body : ∀ n t v → (∀ j {i} → fetch v j ≡ just i → FT.Form n t i) → Via v (concatMap viaF v)
  body n t []      f = []
  body n t (i ∷ v) f = via-++ (thru n (f zero refl)) (body n t v (λ j → f (suc j)))

-- ★ a piece
piece : ∀ {C} p → Ok C p → Via (plainP p) (emitP p)
piece (pl t)        _           = via-refl t
piece (fr e n hd t) (_ , b , _) = same ∷ via-++ (via-refl hd) (same ∷ body n t t (proj₁ (FT.body-ok n t b)))

-- ★★ the program
via : ∀ {C} ps → All (Ok C) ps → Via (code ps) (emit ps)
via []       []       = []
via (p ∷ ps) (o ∷ os) = via-++ (piece p o) (via ps os)
