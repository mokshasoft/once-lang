-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Show — a function's VCode as text (debug: `--report`, plan 0.159 prototype)
------------------------------------------------------------------------

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Show (fmt : TargetNum) where

open import Data.Nat using (ℕ; suc)
open import Data.Nat.Show using (show)
open import Data.String using (String; _++_; intersperse)
open import Data.List using (List; []; _∷_; map; foldr)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.Core.Syntax fmt using (Sig; module Sig)
open import Once.SigOp.Info using (module SigOpInfo)
open import Once.Spec.Name using (module CanonicalName)

nm : ℕ → String
nm n = "v" ++ show n

nms : List ℕ → String
nms xs = "(" ++ intersperse "," (map nm xs) ++ ")"

opName : Sig → String
opName s = intersperse "." (CanonicalName.parts (SigOpInfo.name (Sig.info s)))

showI : VIns ℕ → String
showI (vmov d s)         = nm d ++ " := " ++ nm s
showI (vld d p k)        = nm d ++ " := [" ++ nm p ++ "+" ++ show k ++ "]"
showI (vst p k s)        = "[" ++ nm p ++ "+" ++ show k ++ "] := " ++ nm s
showI (vaddr d p k)      = nm d ++ " := &[" ++ nm p ++ "+" ++ show k ++ "]"
showI (valloc d k)       = nm d ++ " := alloc " ++ show k
showI (vfree p k)        = "free " ++ nm p ++ " " ++ show k
showI (vlit d v)         = nm d ++ " := lit"
showI (vtag d t)         = nm d ++ " := tag " ++ show t
showI (vcode d ℓ)        = nm d ++ " := code"
showI (vop s as rs)      = nms rs ++ " := " ++ opName s ++ nms as
showI (vnz d s)          = nm d ++ " := nz " ++ nm s
showI (vz d s)           = nm d ++ " := z " ++ nm s
showI (vcall f as rs)    = nms rs ++ " := call" ++ nms as
showI (vcallc c w as rs) = nms rs ++ " := callc " ++ nm c ++ nms as
showI (vfreec f l k)     = "freec " ++ nm f ++ " " ++ nm l ++ " " ++ show k
showI (vpush s)          = "push " ++ nm s
showI (vpop d)           = nm d ++ " := pop"
showI (vtake d k)        = nm d ++ " := head " ++ show k
showI (vgive s k)        = "head " ++ show k ++ " := " ++ nm s
showI (vbump d k)        = nm d ++ " := bump " ++ show k
showI (vbumpt d k)       = nm d ++ " := bump-top " ++ show k
showI vfits              = "fits"
showI (vroom n)          = "room " ++ show n
showI (vkeep s)          = "keep " ++ nm s
showI (vcallt f as rs)   = nms rs ++ " := call-top" ++ nms as
showI (vpushz p k)       = "pushz " ++ nm p ++ "[" ++ show k ++ "]"

showK : VCode ℕ → String
showK (i ⨾ c)             = "    " ++ showI i ++ "\n" ++ showK c
showK (jmp l as)          = "    jmp B" ++ show l ++ nms as ++ "\n"
showK (brt t l₀ a₀ l₁ a₁) = "    brt " ++ nm t ++ " zero:B" ++ show l₀ ++ nms a₀ ++ " else:B" ++ show l₁ ++ nms a₁ ++ "\n"
showK (ret xs)            = "    ret" ++ nms xs ++ "\n"
showK leave               = "    leave\n"

showBs : ℕ → List (VBlock ℕ) → String
showBs l []       = ""
showBs l (b ∷ bs) = "  B" ++ show l ++ nms (VBlock.params b) ++ ":\n" ++ showK (VBlock.body b) ++ showBs (suc l) bs

showF : VFun ℕ → String
showF f = "fun" ++ nms (VFun.params f) ++ ":\n" ++ showK (VFun.entry f) ++ showBs 0 (VFun.blocks f) ++ "\n"
