-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep — plan 0.159 (decision c): THE IMAGE'S COMPARES FIT,
-- AND SO DO ITS FILES' IMAGES. An image whose compare-and-branches read operands the target reads
-- (`SMCore.CmpFit`, owed by the emitter as `Apex.ImageInterface.ImageCore.core-fit`) keeps that through the
-- passes before the file: the room checks (they add room checks and set the start's reserve), the
-- allocator's expansion (its own code has no compare: `AllocExpandEmitted.Gen`) and the outlining (its
-- routines have none, a site call is no compare). What `Interface.file-wf` reads at each file.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.Adequacy.ArchCorrectness.FlatCore.CmpFitKeep {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥)
open import Data.List using (List; []; _∷_; _++_; map)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_; tabulate; lookup)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Nat using (ℕ)
open import Data.Unit using (tt; ⊤)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; subst)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Footprint using (HeapOp; h-alloc; h-free; h-chain; heap-of)
open import Once.CCC.Codegen.StackDepth using (Depths; Owner; own; o-start)
open import Once.CCC.Codegen.RoomChecks using (checks; boundary?; stretch; module Rooms)
open import Once.CCC.Codegen.RoomReserve using (∈-reserve-back)
open import Once.CCC.Codegen.AllocExpand using (outline; site-at; site-call; prim-routines)
open import Once.CCC.Codegen.AllocExpandEmitted {FS}
  using (Gen; g-out; g-in; g-srec; g-lrec; g-lat0; g-sat0; g-tag0; g-alloc; g-room; g-bumpt; g-fits; g-lrecᵣ; g-srecᵣ; g-list; g-link; g-mov; g-dead; g-ctrl; gc-br; gc-jmp; gc-lbl)

private
  nothing≢just : ∀ {A : Set} {y : A} → nothing ≡ just y → ⊥
  nothing≢just ()

-- a compare is no start
cmp-no-start : ∀ {i y} → cmp-opnd i ≡ just y → ∀ b r → i ≡ instr-ctrl (c-start b r) → ⊥
cmp-no-start e b r refl = nothing≢just e

-- ★ a list whose compares are members of `t` keeps `t`'s fit
private
  fit-one : ∀ {m mi} {t u : AbstractTrace} i (q : Maybe ROpnd) → cmp-opnd i ≡ q → i ∈ u
          → (∀ {j y} → j ∈ u → cmp-opnd j ≡ just y → j ∈ t) → All (CmpFit m mi) t → FitAt m mi (cmp-opnd i)
  fit-one {m} {mi} i nothing  e mem back ft = subst (FitAt m mi) (sym e) tt
  fit-one     i (just y) e mem back ft = lookup ft (back mem e)

fit-back : ∀ {m mi} (t u : AbstractTrace) → (∀ {j y} → j ∈ u → cmp-opnd j ≡ just y → j ∈ t) → All (CmpFit m mi) t → All (CmpFit m mi) u
fit-back t u back ft = tabulate (λ {i} mem → fit-one i (cmp-opnd i) refl mem back ft)

------------------------------------------------------------------------
-- the room checks: a compare of the checked image is the image's
------------------------------------------------------------------------
checks-cmp : ∀ (T : Depths) (o : Owner) t {i y} → i ∈ checks T o t → cmp-opnd i ≡ just y → i ∈ t
checks-by  : ∀ (T : Depths) (o : Owner) x t (b : Bool) {i y}
           → i ∈ (if b then instr-room (stretch T (own o x) t) ∷ checks T (own o x) t else checks T (own o x) t)
           → cmp-opnd i ≡ just y → i ∈ t
checks-cmp T o []      ()       c
checks-cmp T o (x ∷ t) (here e)  c = here e
checks-cmp T o (x ∷ t) (there m) c = there (checks-by T o x t (boundary? x) m c)
checks-by T o x t true  (here refl) ()
checks-by T o x t true  (there m)   c = checks-cmp T (own o x) t m c
checks-by T o x t false m           c = checks-cmp T (own o x) t m c

room-cmp : ∀ (rooms : CanonicalName → ℕ) t {i y} → i ∈ Rooms.room-checks rooms t → cmp-opnd i ≡ just y → i ∈ t
room-cmp rooms t m c =
  checks-cmp (Rooms.pick rooms t) o-start t
    (∈-reserve-back (Rooms.rsv-of rooms t) (checks (Rooms.pick rooms t) o-start t) (cmp-no-start c)
       (subst (_ ∈_) (Rooms.room-checks-def rooms t) m)) c

room-fit : ∀ {m mi} (rooms : CanonicalName → ℕ) t → All (CmpFit m mi) t → All (CmpFit m mi) (Rooms.room-checks rooms t)
room-fit rooms t ft = fit-back t (Rooms.room-checks rooms t) (room-cmp rooms t) ft

------------------------------------------------------------------------
-- the allocator's expansion: its own code has no compare (`AllocExpandEmitted.Code.exp-all` at it)
------------------------------------------------------------------------
gen-fit : ∀ {m mi j} → Gen ⊤ j → CmpFit m mi j
gen-fit g-out                  = tt
gen-fit g-in                   = tt
gen-fit (g-srec w _)           = tt
gen-fit (g-lrec w _)           = tt
gen-fit g-lat0                 = tt
gen-fit g-sat0                 = tt
gen-fit g-tag0                 = tt
gen-fit (g-alloc d n _)        = tt
gen-fit (g-lrecᵣ w d _)        = tt
gen-fit (g-srecᵣ w r _)        = tt
gen-fit (g-list _ o _)           = tt
gen-fit (g-room _)               = tt
gen-fit (g-bumpt _ _ _)          = tt
gen-fit g-fits                   = tt
gen-fit (g-link r w _)         = tt
gen-fit (g-mov d)              = tt
gen-fit (g-dead d)             = tt
gen-fit (g-ctrl _ (gc-br s))   = tt
gen-fit (g-ctrl _ (gc-jmp s))  = tt
gen-fit (g-ctrl _ (gc-lbl l))  = tt

------------------------------------------------------------------------
-- the outlining: the routines have no compare, a site's call is none
------------------------------------------------------------------------
site-fit : ∀ {m mi} (h : Maybe HeapOp) i → CmpFit m mi i → CmpFit m mi (site-at h i)
site-fit (just (h-alloc k)) i f = tt
site-fit (just (h-free k))  i f = tt
site-fit (just (h-chain k)) i f = f
site-fit nothing            i f = f

routines-fit : ∀ {m mi} ks → All (CmpFit m mi) (prim-routines ks)
routines-fit []       = []
routines-fit (k ∷ ks) = tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ tt ∷ routines-fit ks

map-fit : ∀ {m mi} (T : AbstractTrace) → All (CmpFit m mi) T → All (CmpFit m mi) (map site-call T)
map-fit []      []       = []
map-fit (x ∷ T) (f ∷ fs) = site-fit (heap-of x) x f ∷ map-fit T fs

outline-fit : ∀ {m mi} ks (P : AbstractTrace) → All (CmpFit m mi) P → All (CmpFit m mi) (outline ks P)
outline-fit ks []      []       = []
outline-fit ks (i ∷ T) (f ∷ fs) = f ∷ ++⁺ (tt ∷ ++⁺ (routines-fit ks) (tt ∷ [])) (map-fit T fs)
