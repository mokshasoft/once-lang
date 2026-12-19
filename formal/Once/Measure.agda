-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Measure — `once stats`: what the emitted code costs, statically
-- (MERGE.md §1 "Emitted code and its cost"; run-time counts are plan 0.130).
--
-- A tool beside the compiler, as `Once.Format` is: it reads the program image
-- the build emits (the register lowering's at the default setting, per arch, plan 0.159 T5; a library has
-- none) and counts it (`Measure.Image`). The compiler does not import it.
------------------------------------------------------------------------

module Once.Measure where

open import Data.Bool using (Bool; false)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _,_)
open import Data.String using (String)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Once.IR using (Heap)
open import Once.Spec.Type using (Type)
open import Once.Spec.Sub using (_<:_)
open import Once.Compile.Main using (EffUU)
open import Once.CompileSrc using (srcModule; mainOf)
open import Once.Compile.Source using (CompiledSrc)
open import Once.Target.Arch using (Arch; arch-numerics; arch-gp)
open import Once.Target.Backends using (backend)
open import Once.Target.Backend using (Backend; module Backend)
open import Once.CCC.Codegen.RoomChecks using (checks; module Rooms)
open import Once.CCC.Codegen.StackDepth
  using (Depths; module Depths; Owner; o-start; o-entry; own; ok-at; kind; Kind; k-call; k-clo; k-sig; k-entry
        ; k-label; k-jump; k-branch; k-ret; k-start; k-none; k-top; consistent?; cost; pastO; extra-k; chk)
open import Once.Spec.Name using (CanonicalName)
import Data.Nat.Base

-- the report's room at an external call: a fixed 64 words for every name (the former window, D776). A
-- report, not a build: a build's rooms are its callees' declared words (`Driver`, D797)
report-rooms : CanonicalName → Data.Nat.Base.ℕ
report-rooms _ = 64

open Rooms report-rooms using (room-checks)
open import Once.CCC.Codegen.StackDepthTable using (table)
open import Once.CCC.Machine.SMCore using (AbstractTrace)
open import Data.Nat using (ℕ; zero; suc)
open import Data.Bool using (true; if_then_else_)
import Data.Nat.Show
import Data.String
open import Once.Parser.Module.Core using (Resolved)
open import Once.Measure.Image using (image-stats; show-stats)
import Once.LinCore.Bridge.Program.Build
import Once.LinCore.Compile.ImageAndFile
import Once.CCC.Codegen.AllocExpandClasses
import Once.Measure.Copies
import Once.LinCore.Compile.Driver

-- plan 0.159 T5: the image the compiler emits at the arch (the register lowering's at the default setting,
-- `Driver.settingImage`, room-checked); a library has none
private
  -- D490: the depth table's certificate on this image — held, or the first instruction it fails at
  kind-name : Kind → String
  kind-name (k-call _)    = "call"
  kind-name k-clo         = "closure-call"
  kind-name (k-sig _)     = "sigop"
  kind-name (k-entry _ _) = "entry"
  kind-name (k-label _)   = "label"
  kind-name (k-jump _)    = "jump"
  kind-name (k-branch _)  = "branch"
  kind-name k-ret         = "return"
  kind-name (k-start _)   = "start"
  kind-name k-none        = "other"
  kind-name k-top         = "top-call"

  first-fail : Depths → Owner → ℕ → AbstractTrace → String
  first-fail T o n []      = "none"
  first-fail T o n (i ∷ r) =
    if ok-at T (own o i) i then first-fail T (own o i) (suc n) r
    else (Data.Nat.Show.show n Data.String.++ " " Data.String.++ kind-name (kind i)
          Data.String.++ " cost=" Data.String.++ Data.Nat.Show.show (cost T (own o i) i)
          Data.String.++ " past=" Data.String.++ Data.Nat.Show.show (pastO T (own o i)))

  -- (entries not bounded; direct calls checked; direct calls)
  counts : Depths → Owner → AbstractTrace → ℕ → ℕ → ℕ → String
  counts T o []      u c n = "unbounded-entries=" Data.String.++ Data.Nat.Show.show u
                             Data.String.++ " checked-calls=" Data.String.++ Data.Nat.Show.show c
                             Data.String.++ " calls=" Data.String.++ Data.Nat.Show.show n
  counts T o (i ∷ r) u c n = go (kind i)
    where
      o′ = own o i
      go : Kind → String
      go (k-entry e _) = counts T o′ r (if Depths.bnd T e then u else suc u) c n
      go (k-call g)    = counts T o′ r u (if chk T o′ g then suc c else c) (suc n)
      go k-clo         = counts T o′ r u (if Depths.clo-chk T o′ then suc c else c) (suc n)
      {-# CATCHALL #-}
      go _             = counts T o′ r u c n

  depth-diag : AbstractTrace → String
  depth-diag t = go (table report-rooms t)
    where
      go : Depths → String
      go T = "depth-table: " Data.String.++ (if consistent? T P then "certified" else "FALLBACK")
             Data.String.++ " past0=" Data.String.++ Data.Nat.Show.show (Depths.past₀ T)
             Data.String.++ " " Data.String.++ counts T o-start t 0 0 0
             Data.String.++ " first-fail=" Data.String.++ first-fail T o-start 0 P
        where P = checks T o-start t

  at : Arch → List CompiledSrc → Maybe (Σ Type (λ T → T <: EffUU)) → String ⊎ String
  at arch srcs nothing         = inj₂ (show-stats (image-stats []))
  at arch srcs (just (T , pm)) =
    inj₂ (show-stats (image-stats (room-checks im)) Data.String.++ "\n" Data.String.++ depth-diag im
          Data.String.++ "\n(built) " Data.String.++ depth-diag imc
          Data.String.++ "\n" Data.String.++ Once.Measure.Copies.show-copies fmt (Once.Measure.Copies.defs fmt tbl)
          Data.String.++ "\n" Data.String.++ Once.Measure.Copies.show-sites fmt (Once.Measure.Copies.clo-sites fmt tbl)
          Data.String.++ "\n" Data.String.++ Once.Measure.Copies.lent-reach fmt tbl
          Data.String.++ Data.List.foldr (λ s acc → "\nnot linear: " Data.String.++ s Data.String.++ acc) ""
               (Once.LinCore.Compile.ImageAndFile.linearSites fmt (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []) pm))
    where fmt = arch-numerics arch
          dflt = Once.LinCore.Compile.Driver.setting (Once.LinCore.Compile.Driver.vcode false) Once.CCC.Codegen.AllocExpandClasses.alloc-slab false
          tbl = Once.LinCore.Bridge.Program.Build.ETProg.defs (Once.LinCore.Bridge.Program.Build.exprTable fmt
                  (Once.LinCore.Bridge.Program.Build.srcOrder fmt srcs []))
          im = Once.LinCore.Compile.Driver.settingImage dflt fmt (Backend.reg-ops (backend arch)) (arch-gp arch) srcs pm
          imc = Once.LinCore.Compile.ImageAndFile.expandV fmt false Once.CCC.Codegen.AllocExpandClasses.alloc-pool im

  stats-src : Arch → String ⊎ List CompiledSrc → String ⊎ String
  stats-src arch (inj₁ err)  = inj₁ err
  stats-src arch (inj₂ srcs) = at arch srcs (mainOf srcs)

statsOf : Bool → Arch → Resolved → String ⊎ String
statsOf doOpt arch mod = stats-src arch (srcModule Heap false mod)
