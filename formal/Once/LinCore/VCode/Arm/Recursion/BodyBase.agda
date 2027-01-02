-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.BodyBase — plan 0.159 arm 2 B (R4c): THE NODE BODY'S MACHINE STEPS. The room
-- check (`vroom`: nothing changes), the node's one cell freed (`vfreec x x wC`, a chain of one: `freeOne`), frees
-- composed (`freed-trans`), and the node's cell read from its value (`node-of`: its words, at their offsets).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
import Relation.Nullary
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Memory.HeapAddress using (HeapLocation)

module Once.LinCore.VCode.Arm.Recursion.BodyBase (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (LF; LF∙; μt; Kone; _⊕f_)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Core.Values fmt bw using (MV; Id; mmu; minr; serial)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VCode; _⨾_; vroom; vfreec; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Machine.LoadCell
import Once.CCC.Codegen.ChainFreeOk
import Once.CCC.Codegen.AllocExpandRen
import Once.LinCore.VCode.Sim.Names
open import Data.List.Relation.Unary.Unique.Propositional using (Unique)
import Data.List.Relation.Unary.AllPairs
import Data.List.Relation.Unary.Unique.Propositional.Properties
import Data.List.Base
import Data.Maybe.Base
import Relation.Binary.PropositionalEquality.Core

module BB {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; At)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; run; withI; withO; set; sets; gets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate; stepS; stepsS)
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (step-run)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (Freed; module Freed; Cells; module Cells; freec-step; chain-run; serials)

  -- ★ the room check: nothing changes
  room-step : ∀ frm bl c st n (e : Env) m → LocState.halted (Mem.loc m) ≡ false
            → stepS Pv (vstate frm bl (vroom n ⨾ c) e m st) ≡ vstate frm bl c e m st
  room-step frm bl c st n e m h = step-run refl h

  -- ★ a chain of one cell freed (the node's own: its link not read)
  freeOne : ∀ frm bl st (wC f l : ℕ) (k : VCode ℕ) (e : Env) m i → e f ≡ just (cellPtr i) → e l ≡ just (cellPtr i)
          → Cells wC (Mem.alloc m) (i ∷ []) → LocState.halted (Mem.loc m) ≡ false
          → Σ Mem λ m′ → stepS Pv (vstate frm bl (vfreec f l wC ⨾ k) e m st) ≡ vstate frm bl k e m′ st × Freed m m′ (i ∷ [])
            × (∀ fm k′ → LocState.stackMem (Mem.loc m′) fm k′ ≡ LocState.stackMem (Mem.loc m) fm k′)
  freeOne frm bl st wC f l k e m i ef el C hm =
    m₁
    , trans (freec-step frm bl k st f l wC e m ef el hm) (cong (λ q → vstate frm bl k e q st) cr)
    , record { f-miss = λ hl nes → freeAll-miss (b ∷ []) s′ (Mem.alloc m) hl nes
             ; f-hit = λ hl m′ → freeAll-hit (b ∷ []) s′ (Mem.alloc m) hl m′
             ; f-M = proj₁ AL ; f-al = proj₂ AL
             ; f-M-miss = λ x nes → trans (sym (cong (λ a → AllocState.freed a x) (proj₂ AL))) (freeAll-mark-miss (b ∷ []) s′ (Mem.alloc m) x nes)
             ; f-hlt = trans (cong LocState.halted (proj₂ HL)) hm
             ; f-log = cong LocState.ev-log (proj₂ HL) }
    , (λ fm k′ → cong (λ L → LocState.stackMem L fm k′) (proj₂ HL))
    where
      open Once.CCC.Codegen.ChainFreeOk {FS} using (freeAll-loc; freeAll-al; freeAll-miss; freeAll-hit; freeAll-mark-miss; freeAll)
      b = serial i
      s′ = Mem.loc (withI (cellPtr i) (withO (cellPtr i) m))
      FA = freeAll (b ∷ []) s′ (Mem.alloc m)
      m₁ = mem (proj₁ FA) (proj₂ FA)
      cr : run (instr-free-chain wC Output Input1) (withI (cellPtr i) (withO (cellPtr i) m)) ≡ m₁
      cr = chain-run wC m b [] b refl (Cells.c-live C) (Cells.c-pos C) (Cells.c-uniq C) (Cells.c-below C)
      HL = freeAll-loc (b ∷ []) s′ (Mem.alloc m)
      AL = freeAll-al (b ∷ []) s′ (Mem.alloc m)

  ----------------------------------------------------------------------
  -- ★ frees composed
  ----------------------------------------------------------------------

  private
    ser-++ : ∀ is js → serials (is ++ js) ≡ serials is ++ serials js
    ser-++ []       js = refl
    ser-++ (i ∷ is) js = cong (serial i ∷_) (ser-++ is js)

    all-++ˡ : ∀ {P : ℕ → Set} xs ys → All P (xs ++ ys) → All P xs
    all-++ˡ []       ys a        = []
    all-++ˡ (x ∷ xs) ys (p ∷ a) = p ∷ all-++ˡ xs ys a

    all-++ʳ : ∀ {P : ℕ → Set} xs ys → All P (xs ++ ys) → All P ys
    all-++ʳ []       ys a        = a
    all-++ʳ (x ∷ xs) ys (p ∷ a) = all-++ʳ xs ys a

    -- a number on a list, or unequal to each of it
    mem? : ∀ x ys → (x ∈ ys) ⊎ All (λ b → ¬ x ≡ b) ys
    mem? x []       = inj₂ []
    mem? x (y ∷ ys) = by (x Data.Nat.≟ y) (mem? x ys)
      where
        by : Relation.Nullary.Dec (x ≡ y) → (x ∈ ys) ⊎ All (λ b → ¬ x ≡ b) ys → (x ∈ y ∷ ys) ⊎ All (λ b → ¬ x ≡ b) (y ∷ ys)
        by (Relation.Nullary.yes p) _          = inj₁ (here p)
        by (Relation.Nullary.no ¬p) (inj₁ m)   = inj₁ (there m)
        by (Relation.Nullary.no ¬p) (inj₂ a)   = inj₂ (¬p ∷ a)

  freed-trans : ∀ {m₀ m₁ m₂ is js} → Freed m₀ m₁ is → Freed m₁ m₂ js → Freed m₀ m₂ (is ++ js)
  freed-trans {m₀} {m₁} {m₂} {is} {js} F₁ F₂ = record
    { f-miss = λ hl a → let a′ = subst (All (λ b → ¬ Once.CCC.Codegen.AllocExpandRen.ref-of {FS} hl ≡ b)) (ser-++ is js) a
                        in trans (Freed.f-miss F₂ hl (all-++ʳ (serials is) (serials js) a′)) (Freed.f-miss F₁ hl (all-++ˡ (serials is) (serials js) a′))
    ; f-hit = λ hl m → hit hl (∈-++⁻ (serials is) (subst (Once.CCC.Codegen.AllocExpandRen.ref-of {FS} hl ∈_) (ser-++ is js) m))
    ; f-M = Freed.f-M F₂
    ; f-al = trans (Freed.f-al F₂) (cong (λ a → record a { freed = Freed.f-M F₂ }) (Freed.f-al F₁))
    ; f-M-miss = λ x a → let a′ = subst (All (λ b → ¬ x ≡ b)) (ser-++ is js) a
                         in trans (Freed.f-M-miss F₂ x (all-++ʳ (serials is) (serials js) a′))
                                  (trans (cong (λ al → AllocState.freed al x) (Freed.f-al F₁)) (Freed.f-M-miss F₁ x (all-++ˡ (serials is) (serials js) a′)))
    ; f-hlt = Freed.f-hlt F₂
    ; f-log = trans (Freed.f-log F₂) (Freed.f-log F₁) }
    where
      R = Once.CCC.Codegen.AllocExpandRen.ref-of {FS}
      hit : ∀ hl → (R hl ∈ serials is) ⊎ (R hl ∈ serials js) → LocState.heapMem (Mem.loc m₂) hl ≡ nothing
      hit hl (inj₂ m) = Freed.f-hit F₂ hl m
      hit hl (inj₁ m) = by (mem? (R hl) (serials js))
        where
          by : (R hl ∈ serials js) ⊎ All (λ b → ¬ R hl ≡ b) (serials js) → LocState.heapMem (Mem.loc m₂) hl ≡ nothing
          by (inj₁ m′) = Freed.f-hit F₂ hl m′
          by (inj₂ a)  = trans (Freed.f-miss F₂ hl a) (Freed.f-hit F₁ hl m)

  -- ★ frees of the same cells, in any order
  freed-same : ∀ {m₀ m is js} → (∀ {x} → x ∈ serials js → x ∈ serials is) → (∀ {x} → x ∈ serials is → x ∈ serials js)
             → Freed m₀ m is → Freed m₀ m js
  freed-same {is = is} {js} sub sup F = record
    { f-miss = λ hl a → Freed.f-miss F hl (allSub a)
    ; f-hit = λ hl m → Freed.f-hit F hl (sub m)
    ; f-M = Freed.f-M F
    ; f-al = Freed.f-al F
    ; f-M-miss = λ x a → Freed.f-M-miss F x (allSub a)
    ; f-hlt = Freed.f-hlt F
    ; f-log = Freed.f-log F }
    where
      allSub : ∀ {P : ℕ → Set} → All P (serials js) → All P (serials is)
      allSub a = Data.List.Relation.Unary.All.tabulate (λ m → Data.List.Relation.Unary.All.lookup a (sup m))

  ----------------------------------------------------------------------
  -- ★ held words popped into distinct names read back (a call's `popsC (reverse fs)`)
  ----------------------------------------------------------------------

  gets-sets-rev : ∀ (e : Env) fs ws → Unique fs → length fs ≡ length ws → gets (sets e (Data.List.Base.reverse fs) (Data.List.Base.reverse ws)) fs ≡ just ws
  gets-sets-rev e []       []       _ _ = refl
  gets-sets-rev e []       (_ ∷ _)  _ ()
  gets-sets-rev e (_ ∷ _)  []       _ ()
  gets-sets-rev e (f ∷ fs) (w ∷ ws) (Data.List.Relation.Unary.AllPairs._∷_ f∉ u) eq =
    subst (λ e″ → gets e″ (f ∷ fs) ≡ just (w ∷ ws)) (sym S)
      (trans (cong (λ mw → Data.Maybe.Base.maybe′ (λ w′ → Data.Maybe.Base.maybe′ (λ ws′ → just (w′ ∷ ws′)) nothing (gets (set e′ f w) fs)) nothing mw) (set-hit e′ f w))
             (cong (Data.Maybe.Base.maybe′ (λ ws′ → just (w ∷ ws′)) nothing)
                   (trans (gets-cong e′ (set e′ f w) fs (Data.List.Relation.Unary.All.map (λ {n} ne → set-miss e′ f w n (λ q → ne (sym q))) f∉))
                          (gets-sets-rev e fs ws u (Data.Nat.Properties.suc-injective eq)))))
    where
      open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; gets-cong; sets-++)
      e′ = sets e (Data.List.Base.reverse fs) (Data.List.Base.reverse ws)
      lr : length (Data.List.Base.reverse fs) ≡ length (Data.List.Base.reverse ws)
      lr = trans (Data.List.Properties.length-reverse fs) (trans (Data.Nat.Properties.suc-injective eq) (sym (Data.List.Properties.length-reverse ws)))
      S : sets e (Data.List.Base.reverse (f ∷ fs)) (Data.List.Base.reverse (w ∷ ws)) ≡ set e′ f w
      S = trans (Relation.Binary.PropositionalEquality.Core.cong₂ (sets e) (Data.List.Properties.unfold-reverse f fs) (Data.List.Properties.unfold-reverse w ws))
                (sets-++ e (Data.List.Base.reverse fs) (f ∷ []) (Data.List.Base.reverse ws) (w ∷ []) lr)

  -- (fresh names are distinct)
  freshL-u : ∀ fr n → Unique (Data.List.Base.map (λ j → fr + j) (Data.List.Base.upTo n))
  freshL-u fr n = Data.List.Relation.Unary.Unique.Propositional.Properties.map⁺ (Data.Nat.Properties.+-cancelˡ-≡ fr _ _)
                    (Data.List.Relation.Unary.Unique.Propositional.Properties.upTo⁺ n)
