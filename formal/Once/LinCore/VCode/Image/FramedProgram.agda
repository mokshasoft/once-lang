-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Image.FramedProgram — plan 0.159 step 4a (3e): THE PLAIN PROGRAM AND THE ONE EMITTED, AS PIECES.
-- `progC` is `FramedMap.code` of main and the functions, `progR` is `FramedMap.emit` of them: a function that pushes and has a
-- frame (`regFramed`) a framed piece, any other a plain one. Each piece is as the map asks (`oks`): a plain one's jumps go to
-- its own labels (`SymbolsAny.funCl`), a framed one's body is checked (`FramedTwin.bodyB`, the one thing asked of it), every label
-- stands once (the names unique).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

import Once.Spec.Name
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base; Lit)
open import Data.Nat.Base using (ℕ)

module Once.LinCore.VCode.Image.FramedProgram (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Nat.Base using (zero; suc; _≤_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map)
open import Data.List.Properties using (++-assoc)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Label using (LabelId; EntryId)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Machine.JumpOf using (jump-of)
open import Once.LinCore.Machine.LabelCount {FS} using (cnt)
open import Once.LinCore.Jumps fmt ans bw using (jmp; Jmps)
open import Once.LinCore.LabelsC fmt ans bw using (module LabsC)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun)
open import Once.LinCore.VCode.Compile.Alloc fmt using (argBase)
open import Once.LinCore.VCode.Compile.Emit fmt using (labOf; module Emit; module EmitAt)
open import Once.LinCore.VCode.Check.Soundness fmt using (targetsF)
open import Once.LinCore.VCode.Emit.ImageFacts fmt {FS} using (NamesU; module ImageCnt)
open import Once.LinCore.VCode.Emit.Straight {FS} using (Straight)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (Keeps; kp-load; kp-store; keeps-of)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.RegPass fmt {FS} using (module RegForms)
open import Once.LinCore.VCode.Emit.ParamsIn fmt {FS} using (module EnterStep)
open import Once.LinCore.VCode.Image.EveryInstruction fmt {FS} using (LdC)
open import Once.LinCore.VCode.Image.SymbolsAny fmt ans bw {FS} using (OwnL; module OwnL; noneO; module F)
import Once.LinCore.VCode.Emit.FramedTwin
import Once.LinCore.VCode.Emit.FramedMap
open FlatMachine {FS} using (fetch; label-of?; lab-eq)
open LabsC {FS} using (Labs; lab)

private
  -- a jump's label is listed; a label listed stands
  jmp-in : ∀ t j {i l} → fetch t j ≡ just i → jump-of i ≡ just l → l ∈ Jmps t
  jmp-in (x ∷ t) zero    refl e = subst (λ m → _ ∈ jmp m (Jmps t)) (sym e) (here refl)
  jmp-in (x ∷ t) (suc j) f    e = later (jump-of x) (jmp-in t j f e)
    where
      later : ∀ m {l} → l ∈ Jmps t → l ∈ jmp m (Jmps t)
      later (just _) p = there p
      later nothing  p = p

  lab-has : ∀ t {l} → l ∈ Labs t → Σ ℕ λ p → fetch t p ≡ just (instr-ctrl (c-label l))
  lab-has (x ∷ t) {l} m = by (label-of? x) refl m
    where
      up : (Σ ℕ λ p → fetch t p ≡ just (instr-ctrl (c-label l))) → Σ ℕ λ p → fetch (x ∷ t) p ≡ just (instr-ctrl (c-label l))
      up (p , q) = suc p , q
      by : ∀ o → label-of? x ≡ o → l ∈ lab o (Labs t) → Σ ℕ λ p → fetch (x ∷ t) p ≡ just (instr-ctrl (c-label l))
      by (just _) e (here refl) = 0 , cong just (lab-eq x _ e)
      by (just _) e (there m′)  = up (lab-has t m′)
      by nothing  e m′          = up (lab-has t m′)

  all-in : ∀ {P : LabelId → Set} {ls l} → All P ls → l ∈ ls → P l
  all-in (p ∷ _)  (here refl) = p
  all-in (_ ∷ ps) (there m)   = all-in ps m

  -- its own label
  owned : ∀ {o t} → All (OwnL o) t → ∀ p {l} → fetch t p ≡ just (instr-ctrl (c-label l)) → Σ ℕ λ s → l ≡ labOf o s
  owned (q ∷ _)  zero    refl = OwnL.own-f q _ refl
  owned (_ ∷ qs) (suc p) e    = owned qs p e

module FramedProgram (ldConst : ∀ {b} → Lit b → AbstractInstr) (ld : LdC ldConst) (k : ℕ) (ro : RegOps)
                     (H : Once.Spec.Name.CanonicalName → ℕ) (free : EntryId → Bool) where
  open Once.LinCore.VCode.Emit.FramedMap fmt {FS} ldConst k ro H using (Piece; pl; fr; plainP; emitP; code; emit; Ok)
  open Emit ldConst k ro using (module InFun; bufOf; inRegsN; argsInRegs; retsF; saveIf)
  open EmitAt ldConst k ro H using (colOf; regFramed; setF)
  open EmitAt.Prog ldConst k ro H free using (funC; funsC; progC; funR; funsR; progR; frOf; bodyR)
  private
    module S = F ldConst ld k ro H free
    module FT (n : ℕ) = Once.LinCore.VCode.Emit.FramedTwin fmt {FS} ldConst k ro H n
  open S using (bodyF; saveF; bodyOwn; funOwn; funCl; module IF)

  -- a function's parameters in, from registers or the area
  inF : VFun ℕ → AbstractTrace
  inF f = if argsInRegs (length (VFun.params f))
          then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] argBase (VFun.params f)
          else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f)

  -- ★ a function, by whether it has a frame register
  pieceOf : VFun ℕ → Bool → Piece
  pieceOf f true  = fr (VFun.name f) (frOf f) (saveF f ++ inF f) (bodyF f)
  pieceOf f false = pl (instr-ctrl (c-entry (VFun.name f) (frOf f)) ∷ saveF f ++ (inF f ++ []) ++ bodyF f)

  pieces : VFun ℕ → List (VFun ℕ) → List Piece
  pieces mainF VP = pl (instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ bodyF mainF) ∷ map (λ f → pieceOf f (regFramed f)) VP

  private
    shift : ∀ (a b c d : AbstractTrace) → (a ++ b) ++ (c ++ d) ≡ a ++ (b ++ c) ++ d
    shift a b c d = trans (++-assoc a b (c ++ d)) (cong (a ++_) (sym (++-assoc b c d)))

    plain-of : ∀ f b → plainP (pieceOf f b) ≡ instr-ctrl (c-entry (VFun.name f) (frOf f)) ∷ saveF f ++ (inF f ++ setF b) ++ bodyF f
    plain-of f true  = cong (instr-ctrl (c-entry (VFun.name f) (frOf f)) ∷_) (shift (saveF f) (inF f) (setF true) (bodyF f))
    plain-of f false = refl

    emit-of : ∀ f b → emitP (pieceOf f b) ≡ instr-ctrl (c-entry (VFun.name f) (frOf f)) ∷ saveF f ++ (inF f ++ setF b) ++ bodyR b (bodyF f)
    emit-of f true  = cong (instr-ctrl (c-entry (VFun.name f) (frOf f)) ∷_) (shift (saveF f) (inF f) (setF true) (bodyR true (bodyF f)))
    emit-of f false = refl

    funs-code : ∀ VP → code (map (λ f → pieceOf f (regFramed f)) VP) ≡ funsC VP
    funs-code []       = refl
    funs-code (f ∷ fs) = cong₂ _++_ (plain-of f (regFramed f)) (funs-code fs)

    funs-emit : ∀ VP → emit (map (λ f → pieceOf f (regFramed f)) VP) ≡ funsR VP
    funs-emit []       = refl
    funs-emit (f ∷ fs) = cong₂ _++_ (emit-of f (regFramed f)) (funs-emit fs)

  -- ★ the two programs
  code≡ : ∀ mainF VP → code (pieces mainF VP) ≡ progC mainF VP
  code≡ mainF VP = cong (λ t → instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ bodyF mainF ++ t) (funs-code VP)

  emit≡ : ∀ mainF VP → emit (pieces mainF VP) ≡ progR mainF VP
  emit≡ mainF VP = cong (λ t → instr-ctrl (c-start (frOf mainF) start-stack-words) ∷ bodyF mainF ++ t) (funs-emit VP)

  -- what is asked of a function with a frame register
  Checked : VFun ℕ → Set
  Checked f = regFramed f ≡ true → FT.bodyB (frOf f) (bodyF f) ≡ true

  private
    Entry : AbstractInstr → Set
    Entry i = Straight i × Keeps i

    e-ld : ∀ s r → Entry (instr-load s r)
    e-ld s r = record { s-exec = λ _ _ → refl ; s-ctrl = refl } , kp-load s r

    e-st : ∀ r p → Entry (instr-store r p)
    e-st r p = record { s-exec = λ _ _ → refl ; s-ctrl = refl } , kp-store r p

    save-ok : ∀ b n → All Entry (saveIf b n)
    save-ok true  n = []
    save-ok false n = e-ld _ _ ∷ e-st _ _ ∷ []

    in-ok : ∀ f → All Entry (inF f)
    in-ok f = by (argsInRegs (length (VFun.params f)))
      where
        by : ∀ b → All Entry (if b then InFun.regsToNames (VFun.name f) (bufOf f) (frOf f) (colOf f) [] argBase (VFun.params f)
                              else InFun.paramsIn (VFun.name f) (bufOf f) (frOf f) (colOf f) [] 0 (VFun.params f))
        by true  = RegForms.fromRegs-all ldConst k ro (bufOf f) (VFun.name f) (frOf f) (colOf f) []
                     (record { q-ld = e-ld ; q-st = e-st ; q-sig = λ si → record { s-exec = λ _ _ → refl ; s-ctrl = refl } , keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) })
                     argBase (VFun.params f)
        by false = EnterStep.paramsIn-all ldConst k ro (bufOf f) (VFun.name f) (frOf f) (colOf f) [] e-ld e-st 0 (VFun.params f)

  module _ {C : AbstractTrace} (once : ∀ o t → cnt (labOf o t) C ≤ 1) where
    private
      -- a stretch whose jumps and labels are its owner's
      closed : ∀ o t → All (λ l → l ∈ Labs t) (Jmps t) → All (OwnL o) t → Ok C (pl t)
      closed o t js os j f e =
        let h = lab-has t (all-in js (jmp-in t j f e))
            (s , q) = owned os (proj₁ h) (proj₂ h)
        in h , subst (λ l → cnt l C ≤ 1) (sym q) (once o s)

      fun-ok : ∀ f b → regFramed f ≡ b → targetsF f ≡ true → Checked f → Ok C (pieceOf f b)
      fun-ok f true  q tg ch = ++⁺ (save-ok (inRegsN (retsF f)) (bufOf f)) (in-ok f) , ch q
                             , λ l h → let (s , e) = owned (bodyOwn f) (proj₁ h) (proj₂ h) in subst (λ z → cnt z C ≤ 1) (sym e) (once (VFun.name f) s)
      fun-ok f false q tg ch =
        closed (VFun.name f) _
          (subst (λ b → All (λ l → l ∈ Labs (T b)) (Jmps (T b))) q (funCl f tg))
          (subst (λ b → All (OwnL (VFun.name f)) (T b)) q (funOwn f))
        where
          T : Bool → AbstractTrace
          T b = instr-ctrl (c-entry (VFun.name f) (frOf f)) ∷ saveF f ++ (inF f ++ setF b) ++ bodyF f

      funs-ok : ∀ VP → All (λ f → targetsF f ≡ true) VP → All Checked VP → All (Ok C) (map (λ f → pieceOf f (regFramed f)) VP)
      funs-ok []       []       []       = []
      funs-ok (f ∷ fs) (t ∷ ts) (c ∷ cs) = fun-ok f (regFramed f) refl t c ∷ funs-ok fs ts cs

    pieces-ok : ∀ mainF VP → targetsF mainF ≡ true → All (λ f → targetsF f ≡ true) VP → All Checked VP → All (Ok C) (pieces mainF VP)
    pieces-ok mainF VP tm ts cs =
      closed (VFun.name mainF) _ (IF.bodyCl mainF mainF tm) (noneO refl ∷ bodyOwn mainF) ∷ funs-ok VP ts cs

  -- ★★ the pieces are as the map asks
  oks : ∀ mainF VP → NamesU (mainF ∷ VP) → targetsF mainF ≡ true → All (λ f → targetsF f ≡ true) VP → All Checked VP
      → All (Ok (code (pieces mainF VP))) (pieces mainF VP)
  oks mainF VP nu = pieces-ok (λ o t → subst (λ C → cnt (labOf o t) C ≤ 1) (sym (code≡ mainF VP)) (ImageCnt.imageCnt ldConst ld k ro H free VFun.frame mainF VP o t nu)) mainF VP
