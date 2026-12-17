-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Compile.High — plan 0.159 C12 (2026-12-17), unproved: HOW MANY REGISTERS A FUNCTION MAY WRITE.
--
-- The register file is global and a callee writes it (D537), but it writes only the registers its own names have, those
-- the convention passes its words in, and those of the functions it calls. A function's bound is the first register above
-- all of these; a name live across its call takes a register from there on (`Emit.EmitAt.writesAt`, as one live across a
-- SigOp does, D785), and only where there is none a slot of the frame.
--
-- The callees first, each function allocated once for it: its bound rests on its callees'. One whose bound is still being
-- found (a recursion) counts as writing every register, and so does every function on the way round to it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _⊔_; _⊓_; _<ᵇ_)
open import Data.Bool using (Bool; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; foldr; length; concatMap; map)
open import Data.Maybe using (Maybe; just; nothing; maybe′)
open import Data.Product using (_×_; _,_; proj₁; proj₂)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (e-fn)
open import Once.CCC.Machine.SMCore using (AbstractInstr; AbstractTrace; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Compile.High (fmt : TargetNum) where

open import Once.CCC.Label using (EntryId)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (defI)
open import Once.LinCore.VCode.Compile.FreeFunctions fmt using (eqName)
import Once.LinCore.VCode.Compile.Emit

-- the functions a code calls by name
calleesK : VCode ℕ → List CanonicalName
calleesK (vcall f as rs ⨾ c)  = f ∷ calleesK c
calleesK (vcallt f as rs ⨾ c) = f ∷ calleesK c
{-# CATCHALL #-}
calleesK (i ⨾ c)              = calleesK c
{-# CATCHALL #-}
calleesK c                    = []

bodies : VFun ℕ → List (VCode ℕ)
bodies f = VFun.entry f ∷ map VBlock.body (VFun.blocks f)

callees : VFun ℕ → List CanonicalName
callees f = concatMap calleesK (bodies f)

funAt : List (VFun ℕ) → CanonicalName → Maybe (VFun ℕ)
funAt []       g = nothing
funAt (f ∷ fs) g = if eqName (VFun.name f) (e-fn g) then just f else funAt fs g

-- the bounds found
Found : Set
Found = List (CanonicalName × ℕ)

boundOf : Found → CanonicalName → Maybe ℕ
boundOf []             g = nothing
boundOf ((f , h) ∷ bs) g = if eqName (e-fn f) (e-fn g) then just h else boundOf bs g

module Search (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where

  -- (one not found yet: all)
  look : Found → CanonicalName → ℕ
  look bs g = maybe′ (λ h → h) k (boundOf bs g)

  -- ★ a function's bound, given its callees' (`H`)
  module Top (H : CanonicalName → ℕ) where
    open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (usesF; quiet)
    open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (allocOf; writesAt)

    maxL : List ℕ → ℕ
    maxL = foldr _⊔_ 0

    top : VFun ℕ → ℕ
    top f = at (allocOf f) (usesF f)
      where
        at : (ℕ → ℕ) × ℕ → List ℕ → ℕ
        at (col , m) us = k ⊓ (length (VFun.params f) ⊔ regs (VFun.params f) ⊔ maxL (map (λ c → code nothing c) (bodies f))
                              ⊔ maxL (map (λ b → regs (VBlock.params b)) (VFun.blocks f)))
          where
            -- the registers of names written
            regs : List ℕ → ℕ
            regs ns = maxL (map (λ n → if col n <ᵇ k then suc (col n) else 0) ns)
            -- the words passed in registers at a call
            conv : VIns ℕ → ℕ
            conv (vcall f as rs)    = length as ⊔ length rs
            conv (vcallt f as rs)   = length as ⊔ length rs
            {-# CATCHALL #-}
            conv i                  = 0
            code : Maybe (VIns ℕ) → VCode ℕ → ℕ
            code p (i ⨾ c)    = regs (defI i) ⊔ conv i ⊔ writesAt (quiet us (λ n → col n <ᵇ k)) p (i ⨾ c) ⊔ code (just i) c
            code p (ret xs)   = length xs
            {-# CATCHALL #-}
            code p c          = 0

  visit  : ℕ → List (VFun ℕ) → CanonicalName → Found → Found
  visits : ℕ → List (VFun ℕ) → List CanonicalName → Found → Found
  new    : ℕ → List (VFun ℕ) → CanonicalName → Maybe ℕ → Maybe (VFun ℕ) → Found → Found
  close  : CanonicalName → VFun ℕ → Found → Found

  visit n fs g bs = new n fs g (boundOf bs g) (funAt fs g) bs

  new n       fs g (just h) m        bs = bs
  new n       fs g nothing  nothing  bs = (g , k) ∷ bs
  new zero    fs g nothing  (just f) bs = (g , k) ∷ bs
  new (suc n) fs g nothing  (just f) bs = close g f (visits n fs (callees f) ((g , k) ∷ bs))

  close g f bs = (g , Top.top (look bs) f) ∷ bs

  visits n fs []       bs = bs
  visits n fs (g ∷ gs) bs = visits n fs gs (visit n fs g bs)

  -- ★ the program's bounds (a function nothing calls by name needs none)
  found : VFun ℕ → List (VFun ℕ) → Found
  found mainF fs = visits (suc (length fs)) fs (concatMap callees (mainF ∷ fs)) []

  -- ★ the program emitted at them
  progH : (EntryId → Bool) → VFun ℕ → List (VFun ℕ) → AbstractTrace
  progH free mainF fs = at (found mainF fs)
    where
      at : Found → AbstractTrace
      at bs = Once.LinCore.VCode.Compile.Emit.EmitAt.Prog.progC fmt ldConst k ro (look bs) free mainF fs
