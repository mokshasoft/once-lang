-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.SuspendedCallers (was `EmitCall`, T4b) — plan 0.159 R4 (g) (D572): ★ THE SUSPENDED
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
-- other frame's cells (`VCode.Emit.Frames.Other`) and the current frame's slot `B`
-- (`VCode.Emit.Frames.SlotKept`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_; _<_; _≤_)
open import Data.Bool.Base using (Bool; true; false)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; subst)
import Data.Nat
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId; e-fn)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.LinCore.Core.FlatTypes using (Lit)

import Once.LinCore.VCode.Compile.Slot

module Once.LinCore.VCode.Emit.SuspendedCallers (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Jump
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.Machine.LabelCount
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Emit.Joint
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; module VFun; _⨾_; vcall; vcallc; vop)
open import Once.LinCore.VCode.Emit.Placed fmt using (Pos)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; module Defd)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; unionN; loud; module Walk; lookupL; livesF; paramsOf)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Other; SlotKept)
open FlatMachine {FS} using (FlatState; module FlatState; fetch)
open FlatState using (floc; falloc; fpc; fret)
open LocState using (stackMem)
open AllocState using (current-frame; saved-frames)
open FrameSemantics FS using (Frame; _≺_; ≺-trans; ≺-irrefl)

module Calls (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (image : AbstractTrace) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; susp; module Susp)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; inRegsN; retsF; usesF)

  W = StoredValue FS

  -- ★ one function's emission parameters (`Joint`'s, but the program's)
  record FunP : Set where
    field
      B fb FR  : ℕ
      owner    : EntryId
      col      : ℕ → ℕ
      -- (D635) the names' uses, as VEmit counts them (`usesF fn`)
      us       : List ℕ
      LI Pm ps : ℕ → List ℕ
      -- (D627) the blocks' count: a block below it follows the one before in the image
      nb       : ℕ
      -- the layout: a register colour is the target's, a slot inside the reservation, the buffer too
      gpfit    : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true
      slfit    : ∀ n → (col n <ᵇ k) ≡ false → (Once.LinCore.VCode.Compile.Slot.slot k B (col n) <ᵇ FR) ≡ true
      bufit    : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true
      -- (D778) the words passed in registers: `Gp j` for `j < k`, a register of the target
      kgp      : k ≤ FrameSemantics.fs-gp FS
      -- (D581) the frame its code shifts by is its reservation (both `frOf f`)
      fbfr     : fb ≡ FR
      -- (D587) the function it runs, its buffer within the reserved one
      fn       : VFun ℕ
      fnbuf    : bufOf fn ≤ B
      -- (D598) its blocks, each placed in the image and checked (a jump's target)
      blk      : ∀ l {b} → Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr (VFun.blocks fn) l ≡ just b
               → Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro B owner fb col us LI Pm ps nb image l b
      -- (D599) its jumps' and branches' targets there, of their arity
      tgts     : Once.LinCore.VCode.Check.Soundness.targetsF fmt fn ≡ true
      -- (D602) each of its labels once at most in the image (where the branch's scan lands)
      labU     : ∀ j → Once.LinCore.Machine.LabelCount.cnt {FS} (Once.LinCore.VCode.Compile.Emit.labOf fmt owner j) image ≤ 1
      -- (D603) at each of its calls, the names live across in slots (the checker's cross colours)
      crossC   : ∀ {g as rs c} → Pos fn (vcall g as rs ⨾ c) → ∀ n → memN n (minusN (proj₁ (Walk.walk loud LI Pm c)) rs) ≡ true → (col n <ᵇ k) ≡ false
      -- (D604) its direct calls' targets among the program's functions, of their arity
      callT    : ∀ {g as rs c} → Pos fn (vcall g as rs ⨾ c)
               → Σ (VFun ℕ) λ F → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr VP (e-fn g) ≡ just F × length as ≡ length (VFun.params F)
                                × Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true
      -- (D608) its vops' shapes checked
      vopT     : Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) fn ≡ true
      crossCc  : ∀ {x w as rs c} → Pos fn (vcallc x w as rs ⨾ c) → ∀ n → memN n (minusN (proj₁ (Walk.walk loud LI Pm c)) rs) ≡ true → (col n <ᵇ k) ≡ false
      -- plan 0.166 (D788) at each of its vops, a name live across in a register keeps it: above the block the
      -- machine's buffer SigOp clears (the checker's `cross-sig` and the arch's `Inst.sclob`)
      crossS   : ∀ {s as rs c} → Pos fn (vop s as rs ⨾ c) → ∀ n → memN n (minusN (proj₁ (Walk.walk loud LI Pm c)) rs) ≡ true
               → (col n <ᵇ k) ≡ true → (FrameSemantics.fs-sclob FS Data.Nat.≤ᵇ col n) ≡ true
      -- (D653) a fused load's name dead after its SigOp
      fzT      : Once.LinCore.VCode.Check.Soundness.allSF fmt (Once.LinCore.VCode.Emit.Joint.FuseCheck.fzDeadI fmt {FS} ldConst k ro owner B fb col us LI Pm) fn ≡ true
      -- (plan 0.159) the uses, the live-in names and the parameters are the function's own: what
      -- `VCode.Check.UsedOnce` counts and walks (a name used once, right after its definition, dead past it)
      usE      : us ≡ usesF fn
      liE      : LI ≡ lookupL (livesF fn)
      pmE      : Pm ≡ paramsOf (VFun.blocks fn)

  -- ★ a suspended caller, at a saved frame `f` (its reservation `sl`) and a return address `rpc`
  record SavedAt (P : FunP) (sp : Susp) (f : Frame) (sl rpc : ℕ) (fs : FlatState) : Set where
    open FunP P
    open InFun owner B fb col us using (callBack; codeC)
    open Walk loud LI Pm using (walk)
    open Defd LI Pm using (codeD)
    open Susp sp
    field
      fr-eq  : sframe ≡ FR
      sl-eq  : sl ≡ FR
      -- (D627) the block laid out after the caller's; the code falls into it
      nx     : ℕ
      lab    : ℕ
      at     : At image rpc (callBack sres ++ proj₁ (codeC ps nx lab scode))
      fall   : nx < nb → fetch image (rpc + length (callBack sres ++ proj₁ (codeC ps nx lab scode)))
                         ≡ just (instr-ctrl (c-label (InFun.lab owner B fb col us nx)))
      -- the names live after the call, but its results: in slots, their words in the saved frame
      cross  : ∀ n → memN n (minusN (proj₁ (walk scode)) sres) ≡ true → (col n <ᵇ k) ≡ false
      names  : ∀ n → memN n (minusN (proj₁ (walk scode)) sres) ≡ true → ∀ w → senv n ≡ just w
             → stackMem (floc fs) f (Once.LinCore.VCode.Compile.Slot.slot k B (col n)) ≡ just w
      apartC : apart col (proj₂ (walk scode)) ≡ true
      -- the results' colours: off every name live after the call, and apart (the call's edges)
      rsep   : ∀ n → memN n (proj₁ (walk scode)) ≡ true → memN n sres ≡ false → ∀ d → memN d sres ≡ true → col n ≢ col d
      rdist  : ∀ d d′ → memN d sres ≡ true → memN d′ sres ≡ true → d′ ≢ d → col d′ ≢ col d
      D      : List ℕ
      defd   : codeD (unionN sres D) scode ≡ true
      dfn    : ∀ n → memN n D ≡ true → Σ W λ w → senv n ≡ just w
      ns     : ∀ n w → senv n ≡ just w → NS w
      -- (D587) the caller's place in its function, its results' words within its buffer
      sblk   : sblocks ≡ VFun.blocks (FunP.fn P)
      spos   : Pos (FunP.fn P) scode
      rbuf   : length sres ≤ B

  -- ★ the frames from `g` (its slot `b` the address of the next caller's buffer) up
  -- (D606) a function's returns against the stack: of the top frame's result count, or none on an empty stack
  arOf : List Susp → Maybe ℕ
  arOf []       = nothing
  arOf (sp ∷ _) = just (length (Susp.sres sp))

  RetOK : VFun ℕ → List Susp → Set
  RetOK f st = Once.LinCore.VCode.Check.Soundness.retF fmt (arOf st) f ≡ true

  -- (D778 stage B) the callee's slot `b` holds the caller's area when it kept it (`a`, its returns' largest count
  -- fits: false) and the call's results go through the area: a return through the area has both
  SlotAt : Frame → ℕ → Bool → Susp → Frame → FlatState → Set
  SlotAt g b a sp f fs = a ≡ false → inRegsN (length (Susp.sres sp)) ≡ false → stackMem (floc fs) g b ≡ just (SV-Ptr (AtStack f 0))

  -- (a frame's `a`: its function's returns fit in the registers)
  keepsA : FunP → Bool
  keepsA P = inRegsN (retsF (FunP.fn P))

  data Chain : Frame → ℕ → Bool → List Susp → List (Frame × ℕ) → List ℕ → FlatState → Set where
    bottom : ∀ g b a sv fs → Chain g b a [] sv [] fs
    above  : ∀ {g b a sp st f sl sv rpc rets fs} (P : FunP)
           → g ≺ f
           → SlotAt g b a sp f fs
           → SavedAt P sp f sl rpc fs
           → RetOK (FunP.fn P) st
           → Chain f (FunP.B P) (keepsA P) st sv rets fs
           → Chain g b a (sp ∷ st) ((f , sl) ∷ sv) (rpc ∷ rets) fs

  -- ★ the VCode machine's stack against the flat state, from its current frame (slot `b` its own `B`, `a` whether
  -- its returns fit)
  Frames : ℕ → Bool → List Susp → FlatState → Set
  Frames b a st fs = Chain (current-frame (falloc fs)) b a st (saved-frames (falloc fs)) (fret fs) fs

  ----------------------------------------------------------------------
  -- ★ kept by what keeps its cells
  ----------------------------------------------------------------------

  saved-keep : ∀ {P sp f sl rpc fs fs′} → (∀ j → stackMem (floc fs′) f j ≡ stackMem (floc fs) f j)
             → SavedAt P sp f sl rpc fs → SavedAt P sp f sl rpc fs′
  saved-keep {P} {sp} {f} e S = record
    { fr-eq = fr-eq ; sl-eq = sl-eq ; nx = nx ; lab = lab ; at = at ; fall = fall ; cross = cross
    ; names = λ n m w q → trans (e (Once.LinCore.VCode.Compile.Slot.slot k (FunP.B P) (FunP.col P n))) (names n m w q)
    ; apartC = apartC ; rsep = rsep ; rdist = rdist ; D = D ; defd = defd ; dfn = dfn ; ns = ns
    ; sblk = sblk ; spos = spos ; rbuf = rbuf }
    where open SavedAt S

  chain-keep : ∀ {g b a st sv rets fs fs′}
             → stackMem (floc fs′) g b ≡ stackMem (floc fs) g b
             → (∀ f j → g ≺ f → stackMem (floc fs′) f j ≡ stackMem (floc fs) f j)
             → Chain g b a st sv rets fs → Chain g b a st sv rets fs′
  chain-keep eb ea (bottom g b a sv fs) = bottom g b a sv _
  chain-keep eb ea (above P lt sb S rk C) =
    above P lt (λ x y → trans eb (sb x y)) (saved-keep (λ j → ea _ j lt) S) rk
         (chain-keep (ea _ _ lt) (λ f′ j lt′ → ea f′ j (≺-trans lt lt′)) C)

  private
    ≺-≢ : ∀ {f g} → f ≺ g → f ≢ g
    ≺-≢ lt refl = ≺-irrefl lt

  -- ★ a body's straight run keeps the frames: the current frame, the saved ones and the returns kept, every
  -- other frame's cells and the current one's slot `b`
  frames-straight : ∀ {b a st fs fs′}
                  → current-frame (falloc fs′) ≡ current-frame (falloc fs)
                  → saved-frames (falloc fs′) ≡ saved-frames (falloc fs)
                  → fret fs′ ≡ fret fs
                  → Other (current-frame (falloc fs)) (floc fs) (floc fs′)
                  → SlotKept (current-frame (falloc fs)) b (floc fs) (floc fs′)
                  → Frames b a st fs → Frames b a st fs′
  frames-straight {b} {a} {st} {fs} {fs′} ec es er O K F =
    subst (λ g → Chain g b a st (saved-frames (falloc fs′)) (fret fs′) fs′) (sym ec)
      (subst (λ sv → Chain (current-frame (falloc fs)) b a st sv (fret fs′) fs′) (sym es)
        (subst (λ rs → Chain (current-frame (falloc fs)) b a st (saved-frames (falloc fs)) rs fs′) (sym er)
          (chain-keep K (λ f j lt → O f j (≺-≢ lt)) F)))

  -- ★ a chain above a suspended caller, taken apart (its indices are no constructors in `Frames`)
  record Top (g : Frame) (b : ℕ) (a : Bool) (sp : Susp) (st : List Susp) (sv : List (Frame × ℕ)) (rets : List ℕ) (fs : FlatState) : Set where
    field
      P     : FunP
      f     : Frame
      sl    : ℕ
      sv′   : List (Frame × ℕ)
      rpc   : ℕ
      rets′ : List ℕ
      sv-eq : sv ≡ (f , sl) ∷ sv′
      rt-eq : rets ≡ rpc ∷ rets′
      lt    : g ≺ f
      slot  : SlotAt g b a sp f fs
      saved : SavedAt P sp f sl rpc fs
      rok   : RetOK (FunP.fn P) st
      rest  : Chain f (FunP.B P) (keepsA P) st sv′ rets′ fs

  chain-inv : ∀ {g b a sp st sv rets fs} → Chain g b a (sp ∷ st) sv rets fs → Top g b a sp st sv rets fs
  chain-inv (above P lt sb S rk C) = record
    { P = P ; f = _ ; sl = _ ; sv′ = _ ; rpc = _ ; rets′ = _ ; sv-eq = refl ; rt-eq = refl ; lt = lt ; slot = sb ; saved = S ; rok = rk ; rest = C }
