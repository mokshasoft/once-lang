-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitCall — plan 0.159 R4 (g) (D572): ★ THE SUSPENDED
-- CALLERS — the stack part of the joint's relation (D568 (1)).
--
-- `Run σ fs` relates the running frame. Beside it, `Frames`: for each
-- `Susp` of the VCode machine's stack, at the same depth, a saved flat frame
-- and a return address (`SavedAt`, under the caller's own emission
-- parameters `FunP`): the code at the return address is the call's tail
-- (`fromBuf 0 rs`) then the caller's rest; the caller's names live after the
-- call (`cross` names: slots, D537) hold their words in the saved frame's
-- slots. The frames link (`Chain`): each frame's slot `B` holds its caller's
-- buffer address (`store-at-slot B` at the callee's entry), and each saved
-- frame is strictly further than the one below (`≺`), so a frame below never
-- is one above.
--
-- A body's straight steps keep it (`chain-keep`, `frames-straight`): they
-- keep the current frame, the saved frames and the return stack (D570), every
-- other frame's cells (`EmitFrames.Other`) and the current frame's slot `B`
-- (`EmitFrames.SlotKept`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Bool using (Bool; true; false)
open import Data.List using (List; []; _∷_; _++_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; subst)
import Data.Nat
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.EmitCall (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VEmit
open import Once.LinCore.VCode fmt using (module Step; module Machine; VFun; VBlock; VCode)
open import Once.LinCore.VCheck fmt using (apart; module Defd)
open import Once.LinCore.VAlloc fmt using (memN; minusN; unionN; module Walk)
open import Once.LinCore.EmitStop fmt {FS} using (NS)
open import Once.LinCore.EmitFlat {FS} using (At)
open import Once.LinCore.EmitFrames {FS} using (Other; SlotKept)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (floc; falloc; fpc; fret)
open LocState using (stackMem)
open AllocState using (current-frame; saved-frames)
open FrameSemantics FS using (Frame; _≺_; ≺-trans; ≺-irrefl)

module Calls (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (k : ℕ) (image : AbstractTrace) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; susp; module Susp)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)

  W = StoredValue FS

  -- ★ one function's emission parameters (`Joint`'s, but the program's)
  record FunP : Set where
    field
      B fb FR  : ℕ
      owner    : EntryId
      col      : ℕ → ℕ
      LI Pm ps : ℕ → List ℕ

  -- ★ a suspended caller, at a saved frame `f` (its reservation `sl`) and a return address `rpc`
  record SavedAt (P : FunP) (sp : Susp) (f : Frame) (sl rpc : ℕ) (fs : FlatState) : Set where
    open FunP P
    open InFun owner B fb col using (fromBuf; codeC)
    open Walk LI Pm using (walk)
    open Defd LI Pm using (codeD)
    open Susp sp
    field
      fr-eq  : sframe ≡ FR
      sl-eq  : sl ≡ FR
      lab    : ℕ
      at     : At image rpc (fromBuf 0 sres ++ proj₁ (codeC ps lab scode))
      -- the names live after the call, but its results: in slots, their words in the saved frame
      cross  : ∀ n → memN n (minusN (proj₁ (walk scode)) sres) ≡ true → (col n <ᵇ k) ≡ false
      names  : ∀ n → memN n (minusN (proj₁ (walk scode)) sres) ≡ true → ∀ w → senv n ≡ just w
             → stackMem (floc fs) f (suc (B + col n)) ≡ just w
      apartC : apart col (proj₂ (walk scode)) ≡ true
      D      : List ℕ
      defd   : codeD (unionN sres D) scode ≡ true
      dfn    : ∀ n → memN n D ≡ true → Σ W λ w → senv n ≡ just w
      ns     : ∀ n w → senv n ≡ just w → NS w

  -- ★ the frames from `g` (its slot `b` the address of the next caller's buffer) up
  data Chain : Frame → ℕ → List Susp → List (Frame × ℕ) → List ℕ → FlatState → Set where
    bottom : ∀ g b sv fs → Chain g b [] sv [] fs
    above  : ∀ {g b sp st f sl sv rpc rets fs} (P : FunP)
           → g ≺ f
           → stackMem (floc fs) g b ≡ just (SV-Ptr (AtStack f 0))
           → SavedAt P sp f sl rpc fs
           → Chain f (FunP.B P) st sv rets fs
           → Chain g b (sp ∷ st) ((f , sl) ∷ sv) (rpc ∷ rets) fs

  -- ★ the VCode machine's stack against the flat state, from its current frame (slot `b` its own `B`)
  Frames : ℕ → List Susp → FlatState → Set
  Frames b st fs = Chain (current-frame (falloc fs)) b st (saved-frames (falloc fs)) (fret fs) fs

  ----------------------------------------------------------------------
  -- ★ kept by what keeps its cells
  ----------------------------------------------------------------------

  saved-keep : ∀ {P sp f sl rpc fs fs′} → (∀ j → stackMem (floc fs′) f j ≡ stackMem (floc fs) f j)
             → SavedAt P sp f sl rpc fs → SavedAt P sp f sl rpc fs′
  saved-keep {P} {sp} {f} e S = record
    { fr-eq = fr-eq ; sl-eq = sl-eq ; lab = lab ; at = at ; cross = cross
    ; names = λ n m w q → trans (e (suc (FunP.B P + FunP.col P n))) (names n m w q)
    ; apartC = apartC ; D = D ; defd = defd ; dfn = dfn ; ns = ns }
    where open SavedAt S

  chain-keep : ∀ {g b st sv rets fs fs′}
             → stackMem (floc fs′) g b ≡ stackMem (floc fs) g b
             → (∀ f j → g ≺ f → stackMem (floc fs′) f j ≡ stackMem (floc fs) f j)
             → Chain g b st sv rets fs → Chain g b st sv rets fs′
  chain-keep eb ea (bottom g b sv fs) = bottom g b sv _
  chain-keep eb ea (above P lt sb S C) =
    above P lt (trans eb sb) (saved-keep (λ j → ea _ j lt) S)
         (chain-keep (ea _ _ lt) (λ f′ j lt′ → ea f′ j (≺-trans lt lt′)) C)

  private
    ≺-≢ : ∀ {f g} → f ≺ g → f ≢ g
    ≺-≢ lt refl = ≺-irrefl lt

  -- ★ a body's straight run keeps the frames: the current frame, the saved ones and the returns kept, every
  -- other frame's cells and the current one's slot `b`
  frames-straight : ∀ {b st fs fs′}
                  → current-frame (falloc fs′) ≡ current-frame (falloc fs)
                  → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
                  → fret fs′ ≡ fret fs
                  → Other (current-frame (falloc fs)) (floc fs) (floc fs′)
                  → SlotKept (current-frame (falloc fs)) b (floc fs) (floc fs′)
                  → Frames b st fs → Frames b st fs′
  frames-straight {b} {st} {fs} {fs′} ec es er O K F =
    subst (λ g → Chain g b st (saved-frames (falloc fs′)) (fret fs′) fs′) (sym ec)
      (subst (λ sv → Chain (current-frame (falloc fs)) b st sv (fret fs′) fs′) (sym es)
        (subst (λ rs → Chain (current-frame (falloc fs)) b st (saved-frames (falloc fs)) rs fs′) (sym er)
          (chain-keep K (λ f j lt → O f j (≺-≢ lt)) F)))
