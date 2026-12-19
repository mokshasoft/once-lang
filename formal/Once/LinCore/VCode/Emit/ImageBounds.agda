-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.ImageBounds — plan 0.159 C12.4 (2026-12-17): ★ EACH FUNCTION'S CODE WITHIN ITS BOUND.
--
-- The program's image checked (`Compile.Bounds.heldT`): main's body, and each function's code past its entry, writes
-- below that function's bound and calls within it.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)

module Once.LinCore.VCode.Emit.ImageBounds (fmt : TargetNum) {FS : FrameSemantics} where

open import Data.Nat using (ℕ; _≤_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_; _∧_)
open import Data.List.Base using (List; []; _∷_; drop; _++_)
open import Data.List.Relation.Unary.All using (All)
open import Data.List.Relation.Unary.All.Properties using (++⁻ʳ)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary using (does)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; subst₂; trans; sym; cong)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId; _≟ᴱ_)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; module VFun)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (LdC)
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (module Bounded)
import Once.LinCore.VCode.Emit.BoundsHeld
import Once.LinCore.VCode.Emit.ImageFacts
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Bounds
import Once.LinCore.VCode.Compile.High
import Once.LinCore.VCode.Compile.Alloc
import Once.LinCore.VCode.Compile.FrameSize
import Data.Bool.ListAction
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)

module ImageHeld (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (free : EntryId → Bool)
                 (fr : VFun ℕ → ℕ) (sclob : FrameSemantics.fs-sclob FS ≤ RegOps.sig-clob ro) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (inRegsN; argsInRegs; retsF; saveIf; bufOf; usesF; module InFun; wordC; wordB)
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (colOf; allocOf; bareAt)
  open Once.LinCore.VCode.Compile.Emit.EmitAt.Prog fmt ldConst k ro H free using (funC; funsC; progC; frOf; alignOf; bare)
  open Once.LinCore.VCode.Compile.Bounds.Held H k using (boundE; heldT; instrᵇ; enter)
  open Once.LinCore.VCode.Emit.BoundsHeld.Sound {FS} H k (RegOps.sig-clob ro) sclob using (held-run; held-past)
  open Once.LinCore.VCode.Emit.ImageFacts.Entries fmt {FS} ldConst ld k ro H free fr using (bodyNE; restNE)
  open Once.LinCore.VCode.Compile.High.Search fmt ldConst k ro using (heldP)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (findFn)

  cs : ℕ
  cs = RegOps.sig-clob ro

  -- the code of `f` past its entry, its body
  rest body : VFun ℕ → AbstractTrace
  rest f = drop 1 (funC f)
  body f = InFun.bodyC (VFun.name f) (bufOf f) (frOf f) (colOf f) (usesF f) f

  Within : VFun ℕ → AbstractTrace → Set
  Within f = All (Bounded.Bl H k (boundE (VFun.name f)))

  private
    ∧-r : ∀ a {b} → (a Data.Bool.∧ b) ≡ true → b ≡ true
    ∧-r true e = e

    ∧-l : ∀ a {b} → (a Data.Bool.∧ b) ≡ true → a ≡ true
    ∧-l true e = refl

    -- past one instruction
    tl : ∀ h i t → heldT cs h (i ∷ t) ≡ true → heldT cs (enter h i) t ≡ true
    tl h i t = ∧-r ((k Data.Nat.≤ᵇ enter h i) ∨ instrᵇ cs (enter h i) i)

  ----------------------------------------------------------------------
  -- ★ (D812) A FRAME OF 0 is a bare function's (`Prog.bare`): its code past the entry, the code `bareAt` checked,
  -- reaches no frame, and its colours are registers
  ----------------------------------------------------------------------

  private
    no-suc : ∀ {n} → Data.Nat.suc n ≤ 0 → ⊥
    no-suc ()

    Fz : AbstractInstr → Set
    Fz i = Once.LinCore.VCode.Compile.Bounds.frameless i ≡ true

    -- the code past the entry, at a frame `φ` and the two choices the entry makes
    restB : VFun ℕ → Bool → Bool → ℕ → AbstractTrace
    restB f r a φ = saveIf r (bufOf f)
                  ++ ((if a then InFun.regsToNames (VFun.name f) (bufOf f) φ (colOf f) [] (Once.LinCore.VCode.Compile.Alloc.argBase fmt) (VFun.params f)
                       else InFun.paramsIn (VFun.name f) (bufOf f) φ (colOf f) [] 0 (VFun.params f))
                  ++ InFun.bodyC (VFun.name f) (bufOf f) φ (colOf f) (usesF f) f)

  bare-of : ∀ f → frOf f ≡ 0 → bare f ≡ true
  bare-of f z = go (bare f) refl
    where
      need : ℕ
      need = Data.Nat.suc (bufOf f) Data.Nat.+ ((proj₂ (allocOf f) Data.Nat.⊔ (1 Data.Nat.∸ k)) Data.Nat.∸ k)
      full : ℕ
      full = Once.LinCore.VCode.Compile.FrameSize.round (alignOf f) (VFun.retw f) need
      go : ∀ b → bare f ≡ b → bare f ≡ true
      go true  d = d
      go false d = ⊥-elim (no-suc (subst (need ≤_) (trans (sym (cong (λ b → if b then 0 else full) d)) z)
                                                   (Once.LinCore.VCode.Compile.FrameSize.round-≥ (alignOf f) (VFun.retw f) need)))

  bare-at : ∀ f → bare f ≡ true → bareAt f ≡ true
  bare-at f q = ∧-r (free (VFun.name f)) q

  bare-rets : ∀ f → bareAt f ≡ true → inRegsN (retsF f) ≡ true
  bare-rets f q = ∧-l (inRegsN (retsF f)) q

  bare-args : ∀ f → bareAt f ≡ true → argsInRegs (Data.List.Base.length (VFun.params f)) ≡ true
  bare-args f q = ∧-l (argsInRegs (Data.List.Base.length (VFun.params f))) (∧-r (inRegsN (retsF f)) q)

  bare-cols : ∀ f → bareAt f ≡ true → ((proj₂ (allocOf f) Data.Nat.⊔ (1 Data.Nat.∸ k)) Data.Nat.≤ᵇ k) ≡ true
  bare-cols f q = ∧-l ((proj₂ (allocOf f) Data.Nat.⊔ (1 Data.Nat.∸ k)) Data.Nat.≤ᵇ k)
                      (∧-r (argsInRegs (Data.List.Base.length (VFun.params f))) (∧-r (inRegsN (retsF f)) q))

  rest-bare : ∀ f → frOf f ≡ 0 → All Fz (rest f)
  rest-bare f z =
    subst (λ φ → All Fz (restB f (inRegsN (retsF f)) (argsInRegs (Data.List.Base.length (VFun.params f))) φ)) (sym z)
      (subst₂ (λ r a → All Fz (restB f r a 0)) (sym (bare-rets f q)) (sym (bare-args f q))
        (Once.LinCore.VCode.Compile.Bounds.frameless-all _
          (∧-r (wordC (VFun.entry f) ∧ wordB (VFun.blocks f))
            (∧-r ((proj₂ (allocOf f) Data.Nat.⊔ (1 Data.Nat.∸ k)) Data.Nat.≤ᵇ k)
              (∧-r (argsInRegs (Data.List.Base.length (VFun.params f))) (∧-r (inRegsN (retsF f)) q))))))
    where
      q = bare-at f (bare-of f z)

  body-bare : ∀ f → frOf f ≡ 0 → All Fz (body f)
  body-bare f z =
    ++⁻ʳ (if argsInRegs (Data.List.Base.length (VFun.params f))
          then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] (Once.LinCore.VCode.Compile.Alloc.argBase fmt) (VFun.params f)
          else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f))
      (++⁻ʳ (saveIf (inRegsN (retsF f)) (bufOf f)) (rest-bare f z))

  -- ★ the functions: the one `findFn` finds
  funs-held : ∀ h fs q {F} → heldT cs h (funsC fs) ≡ true → findFn fs q ≡ just F → Within F (rest F)
  funs-held h (f ∷ fs) q {F} hd e = go (does (VFun.name f ≟ᴱ q)) e
    where
      hd₁ : heldT cs (boundE (VFun.name f)) (rest f ++ funsC fs) ≡ true
      hd₁ = tl h (instr-ctrl (c-entry (VFun.name f) (frOf f))) (rest f ++ funsC fs) hd
      go : ∀ b → (if b then just f else findFn fs q) ≡ just F → Within F (rest F)
      go true  refl = held-run (boundE (VFun.name f)) (rest f) (funsC fs) (restNE f) hd₁
      go false e′   = let p = held-past (boundE (VFun.name f)) (rest f) (funsC fs) hd₁ in funs-held (proj₁ p) fs q (proj₂ p) e′

  -- ★ the bounds checked (`Compile.High.heldP`), at any code: each function's parameters (D814: from `Gp argBase`), and the code itself
  fits : VFun ℕ → Bool
  fits f = ((Once.LinCore.VCode.Compile.Alloc.argBase fmt Data.Nat.+ Data.List.Base.length (VFun.params f)) Data.Nat.⊓ k) Data.Nat.≤ᵇ boundE (VFun.name f)

  params-of : ∀ mainF VP p → heldP H mainF VP p ≡ true → Data.Bool.ListAction.all fits VP ≡ true
  params-of mainF VP p = ∧-l (Data.Bool.ListAction.all fits VP)

  code-of : ∀ mainF VP p → heldP H mainF VP p ≡ true → heldT cs (boundE (VFun.name mainF)) p ≡ true
  code-of mainF VP p = ∧-r (Data.Bool.ListAction.all fits VP)

  -- ★★ the program, an image and its equation: main's body, and a function's code
  module At (mainF : VFun ℕ) (VP : List (VFun ℕ)) (img : AbstractTrace) (eq : img ≡ progC mainF VP) (hp : heldP H mainF VP img ≡ true) where
    private
      hd : heldT cs (boundE (VFun.name mainF)) (progC mainF VP) ≡ true
      hd = subst (λ p → heldT cs (boundE (VFun.name mainF)) p ≡ true) eq (code-of mainF VP img hp)
      hd₁ : heldT cs (boundE (VFun.name mainF)) (body mainF ++ funsC VP) ≡ true
      hd₁ = tl (boundE (VFun.name mainF)) (instr-ctrl (c-start (frOf mainF) start-stack-words)) (body mainF ++ funsC VP) hd

    main-held : Within mainF (body mainF)
    main-held = held-run (boundE (VFun.name mainF)) (body mainF) (funsC VP) (bodyNE mainF) hd₁

    fun-held : ∀ q {F} → findFn VP q ≡ just F → Within F (rest F)
    fun-held q e = let p = held-past (boundE (VFun.name mainF)) (body mainF) (funsC VP) hd₁ in funs-held (proj₁ p) VP q (proj₂ p) e

    body-held : ∀ q {F} → findFn VP q ≡ just F → Within F (body F)
    body-held q {F} e =
      ++⁻ʳ (if Once.LinCore.VCode.Compile.Emit.Emit.argsInRegs fmt ldConst k ro (Data.List.Base.length (VFun.params F))
            then InFun.regsToNames (VFun.name F) (bufOf F) (frOf F) (colOf F) [] (Once.LinCore.VCode.Compile.Alloc.argBase fmt) (VFun.params F)
            else InFun.paramsIn (VFun.name F) (bufOf F) (frOf F) (colOf F) [] 0 (VFun.params F))
        (++⁻ʳ (saveIf (inRegsN (retsF F)) (bufOf F)) (fun-held q e))

  -- ★ the same facts opaque, as `ImageFacts.LabelIn`: compared by the function, never by its code
  opaque
    BodyIn RestIn : VFun ℕ → Set
    BodyIn f = Within f (body f)
    RestIn f = Within f (rest f)

    bodyIn : ∀ f → BodyIn f → Within f (body f)
    bodyIn f w = w

    restIn : ∀ f → RestIn f → Within f (rest f)
    restIn f w = w

    -- where the image holds a function: main's body first, the called ones after (main named apart)
    body-home : ∀ mainF VP img → img ≡ progC mainF VP → heldP H mainF VP img ≡ true → ∀ F
              → F ≡ mainF ⊎ ((VFun.name mainF ≡ VFun.name F → ⊥) × findFn VP (VFun.name F) ≡ just F) → BodyIn F
    body-home mainF VP img eq hp F (inj₁ refl)     = At.main-held mainF VP img eq hp
    body-home mainF VP img eq hp F (inj₂ (_ , fe)) = At.body-held mainF VP img eq hp (VFun.name F) {F} fe

    rest-found : ∀ mainF VP img → img ≡ progC mainF VP → heldP H mainF VP img ≡ true → ∀ q F → findFn VP q ≡ just F → RestIn F
    rest-found mainF VP img eq hp q F fe = At.fun-held mainF VP img eq hp q {F} fe
