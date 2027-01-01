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

import Once.Spec.Name
open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_; _<_; _≤_; _⊓_)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong₂; subst)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Nat
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId; e-fn; e-thunk)
open import Once.CCC.FrameSemantics using (FrameSemantics; module FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack)
open import Once.LinCore.Core.FlatTypes using (Lit)

import Once.LinCore.VCode.Compile.Slot

module Once.LinCore.VCode.Emit.SuspendedCallers (fmt : TargetNum) {FS : FrameSemantics} where

import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Bounds
import Once.LinCore.VCode.Emit.Jump
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.Machine.LabelCount
import Once.LinCore.VCode.Emit.Vop
import Once.LinCore.VCode.Emit.Joint
open Once.LinCore.VCode.Emit.Joint fmt {FS} using (anyPush)
open import Once.LinCore.VCode.Syntax fmt using (module Step; module Machine; VFun; module VFun; VCode; VIns; _⨾_; vcall; vcallc; vcallt; vop)
open import Once.LinCore.VCode.Emit.Placed fmt using (Pos; prevP)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; module Defd)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; unionN; none; module Walk; lookupL; livesF; paramsOf)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Other; SlotKept)
import Once.LinCore.VCode.Compile.Bounds
import Once.LinCore.VCode.Check.QuietOps
open import Once.LinCore.VCode.Emit.RegsKept {FS} using (Kept; Within; kept-up; reg-kept; module Bounded)
open FlatMachine {FS} using (FlatState; module FlatState; fetch; by-push)
open FlatState using (floc; falloc; fpc; fret)
open LocState using (stackMem)
open AllocState using (current-frame)
open import Once.CCC.Machine.SavedFrames {FS} using (Saved; savedOf; callOver; pushOver)
open FrameSemantics FS using (Frame; _≺_; ≺-trans; ≺-irrefl)

module Calls (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ)) (k : ℕ) (ro : RegOps) (H : Once.Spec.Name.CanonicalName → ℕ) (image : AbstractTrace) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (Susp; susp; module Susp)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; bufOf; inRegsN; retsF; usesF)
  open Once.LinCore.VCode.Compile.Bounds using (frameless)

  W = StoredValue FS

  -- ★ the names live across a call of `q`: at or above its bound, or in a slot
  Across : (LI Pm : ℕ → List ℕ) (col : ℕ → ℕ) (q : EntryId) → VCode ℕ → List ℕ → Set
  Across LI Pm col q c rs = ∀ n → memN n (minusN (proj₁ (Walk.walk none LI Pm c)) rs) ≡ true → Once.LinCore.VCode.Compile.Bounds.Held.boundE H k q ⊓ k ≤ col n

  -- ★ what a colour's location holds, in the frame `f`: its register, or the slot
  rdIn : ℕ → Frame → ℕ → FlatState → Maybe W
  rdIn B f c fs = if c <ᵇ k then (if reg-ok (LocState.regs (floc fs)) (Gp c) then just (readReg (LocState.regs (floc fs)) (Gp c)) else nothing)
                  else stackMem (floc fs) f (Once.LinCore.VCode.Compile.Slot.slot k B c)

  -- ★ kept by what keeps its own cell and the registers from `h` up
  rdIn-keep : ∀ {h} B f c {fs fs′} → h ⊓ k ≤ c → Kept k h (LocState.regs (floc fs)) (LocState.regs (floc fs′))
            → stackMem (floc fs′) f (Once.LinCore.VCode.Compile.Slot.slot k B c) ≡ stackMem (floc fs) f (Once.LinCore.VCode.Compile.Slot.slot k B c)
            → rdIn B f c fs′ ≡ rdIn B f c fs
  rdIn-keep {h} B f c {fs} {fs′} le ab e = go (c <ᵇ k) refl
    where
      go : ∀ b → (c <ᵇ k) ≡ b
         → (if b then (if reg-ok (LocState.regs (floc fs′)) (Gp c) then just (readReg (LocState.regs (floc fs′)) (Gp c)) else nothing)
            else stackMem (floc fs′) f (Once.LinCore.VCode.Compile.Slot.slot k B c))
           ≡ (if b then (if reg-ok (LocState.regs (floc fs)) (Gp c) then just (readReg (LocState.regs (floc fs)) (Gp c)) else nothing)
              else stackMem (floc fs) f (Once.LinCore.VCode.Compile.Slot.slot k B c))
      go true  q = let a = reg-kept (LocState.regs (floc fs)) (LocState.regs (floc fs′)) le q ab in cong₂ (λ t w → if t then just w else nothing) (proj₂ a) (proj₁ a)
      go false q = e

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
      -- (D778) the words passed in registers: `Gp j` for `j < k`, a register of the target
      kgp      : k ≤ FrameSemantics.fs-gp FS
      -- (D581) the frame its code shifts by is its reservation (both `frOf f`)
      fbfr     : fb ≡ FR
      -- (D587) the function it runs, its buffer within the reserved one
      fn       : VFun ℕ
      fnbuf    : bufOf fn ≤ B
      -- plan 0.159 C12.4: how many registers, from the first, it may write with those it calls
      h        : ℕ
      -- plan 0.159 step 4a (3d): whether it has a frame register (`Emit.EmitAt.regFramed`), `Gp (k ∸ 1)`; the target has
      -- another, and no name is coloured in it
      setr     : Bool
      setE     : setr ≡ Once.LinCore.VCode.Compile.Emit.EmitAt.regFramed fmt ldConst k ro H fn
      setk     : setr ≡ true → 1 < k
      offr     : setr ≡ true → ∀ n → col n ≢ k Data.Nat.∸ 1
    -- … what each instruction of its code is checked for (D812: at a frame of 0 — a bare function — it reaches no slot)
    Bl : AbstractInstr → Set
    Bl = Bounded.Fl H k h FR
    field
      -- the buffer inside the reservation, where the code reaches the frame (`i`, of its code)
      bufit    : ∀ {i} → Bl i → frameless i ≡ false → ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true
      -- (D598) its blocks, each placed in the image and checked (a jump's target)
      blk      : ∀ l {b} → Machine.blockAt {FS} {ℕ} Data.Nat._≟_ ldConst fr (VFun.blocks fn) l ≡ just b
               → Once.LinCore.VCode.Emit.Jump.JumpBlock.BlockAt fmt {FS} ldConst k ro B owner fb col us LI Pm ps nb image Bl l b
      -- (D599) its jumps' and branches' targets there, of their arity
      tgts     : Once.LinCore.VCode.Check.Soundness.targetsF fmt fn ≡ true
      -- (D602) each of its labels once at most in the image (where the branch's scan lands)
      labU     : ∀ j → Once.LinCore.Machine.LabelCount.cnt {FS} (Once.LinCore.VCode.Compile.Emit.labOf fmt owner j) image ≤ 1
      -- at each of its calls, a name live across sits above all the callee writes, or in a slot (`Soundness.across`)
      crossC   : ∀ {g as rs c} → Pos fn (vcall g as rs ⨾ c) → Across LI Pm col (e-fn g) c rs
      -- (D604) its direct calls' targets among the program's functions, of their arity
      callT    : ∀ {g as rs c} → Pos fn (vcall g as rs ⨾ c)
               → Σ (VFun ℕ) λ F → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr VP (e-fn g) ≡ just F × length as ≡ length (VFun.params F)
                                × Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) F ≡ true
      -- (plan 0.159 arm 2, the top call) its top calls: itself (`Vop.pushOK`), of its arity, and the names across them
      callTT   : ∀ {g as rs c} → Pos fn (vcallt g as rs ⨾ c)
               → Machine.findFn {FS} {ℕ} Data.Nat._≟_ ldConst fr VP (e-fn g) ≡ just fn × length as ≡ length (VFun.params fn)
                 × Once.LinCore.VCode.Check.Soundness.retF fmt (just (length rs)) fn ≡ true
      crossT   : ∀ {g as rs c} → Pos fn (vcallt g as rs ⨾ c) → Across LI Pm col (e-fn g) c rs
      -- (D608) its vops' shapes checked
      vopT     : Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopP fmt {FS} ldConst) fn ≡ true
      -- (plan 0.159 arm 2) one with a push instruction and no frame register is bare: no frame (`Vop.PushCover.CovF`)
      pushFR   : Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) fn ≡ false → setr ≡ false → FR ≡ 0
      -- plan 0.159 step 4a (3e): … and none has a frame register, as long as the check takes only bare ones (`cvPush`); `Step`
      -- alone reads it, until the relation with the pushed frames on takes those with one
      pushN    : Once.LinCore.VCode.Check.Soundness.allIF fmt (Once.LinCore.VCode.Emit.Vop.VopShape.vopI fmt {FS} ldConst) fn ≡ false → setr ≡ false
      crossCc  : ∀ {x w as rs c ℓ} → Pos fn (vcallc x w as rs ⨾ c) → Across LI Pm col (e-thunk ℓ) c rs
      -- plan 0.166 (D788) at each of its vops that is called, not in line by itself nor with a literal before it
      -- (`QuietOps.absorbed`), a name live across in a register keeps it: above the block the machine's buffer SigOp clears
      crossS   : ∀ {s as rs c} (p : Pos fn (vop s as rs ⨾ c))
               → Once.LinCore.VCode.Compile.Emit.Emit.quiet fmt ldConst k ro us (λ n → col n <ᵇ k) nothing (vop s as rs ⨾ c) ≡ false
               → Once.LinCore.VCode.Check.QuietOps.Regs.absorbed fmt ldConst k ro H us (λ n → col n <ᵇ k) (prevP {F = fn} p) (vop s as rs ⨾ c) ≡ false
               → ∀ n → memN n (minusN (proj₁ (Walk.walk none LI Pm c)) rs) ≡ true
               → (col n <ᵇ k) ≡ true → (FrameSemantics.fs-sclob FS Data.Nat.≤ᵇ col n) ≡ true
      -- (plan 0.159) the uses, the live-in names and the parameters are the function's own: what
      -- `VCode.Check.UsedOnce` counts and walks (a name used once, right after its definition, dead past it)
      usE      : us ≡ usesF fn
      liE      : LI ≡ lookupL (livesF fn)
      pmE      : Pm ≡ paramsOf (VFun.blocks fn)

  -- ★ where a step of `P` may start, after `q`: the op there is no part of a literal before it (`QuietOps.absorbed`)
  OwnP : FunP → Maybe (VIns ℕ) → VCode ℕ → Set
  OwnP P q c = Once.LinCore.VCode.Check.QuietOps.Regs.absorbed fmt ldConst k ro H (FunP.us P) (λ n → FunP.col P n <ᵇ k) q c ≡ false

  -- ★ a suspended caller, at a saved frame `f` (its reservation `sl`) and a return address `rpc`
  -- (`h`: the bound of the function it called, and so of everything that runs before it is resumed)
  record SavedAt (P : FunP) (h : ℕ) (sp : Susp) (f : Frame) (sl rpc : ℕ) (fs : FlatState) : Set where
    open FunP P hiding (h)
    open InFun owner B fb col us using (callBack; codeC)
    open Walk none LI Pm using (walk)
    open Defd LI Pm using (codeD)
    open Susp sp
    field
      fr-eq  : sframe ≡ FR
      -- (D627) the block laid out after the caller's; the code falls into it
      nx     : ℕ
      lab    : ℕ
      at     : At image rpc (callBack sres ++ proj₁ (codeC ps nx lab scode))
      bel    : All Bl (callBack sres ++ proj₁ (codeC ps nx lab scode))
      fall   : nx < nb → fetch image (rpc + length (callBack sres ++ proj₁ (codeC ps nx lab scode)))
                         ≡ just (instr-ctrl (c-label (InFun.lab owner B fb col us nx)))
      -- the names live after the call, but its results: above that bound or in slots, their words there
      cross  : ∀ n → memN n (minusN (proj₁ (walk scode)) sres) ≡ true → h ⊓ k ≤ col n
      names  : ∀ n → memN n (minusN (proj₁ (walk scode)) sres) ≡ true → ∀ w → senv n ≡ just w
             → rdIn B f (col n) fs ≡ just w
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
      sown   : OwnP P (prevP {F = FunP.fn P} spos) scode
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

  -- (the saved frames with their marks: a suspended caller's frame is under a call's)
  -- (`h`: the running function's bound; each caller's is as large, where it says something, so what runs writes below every one of them)
  -- (plan 0.159 arm 2) the top frame a pushed one: the saved frames' top mark not a call (`Flat.by-push`)
  PushedTop : Saved → Set
  PushedTop sv = by-push (proj₁ sv) (proj₂ sv) ≡ true

  -- the pushed frames of the stack: the current one while its mark is a push's (`by-push`), then each saved one under
  -- it whose mark is (frames move with the stack pointer, so only these hold a pushed word: no stale cell is read).
  -- (the top call) Past a call's mark too: a push function calls itself from a pushed state (`Vop.pushOK`), its words
  -- under the callee's frame
  PushedIn : Frame → List (Frame × ℕ) → List Bool → Frame → Set
  PushedIn cur ((f , _) ∷ svs) (false ∷ ms) g = g ≡ cur ⊎ PushedIn f svs ms g
  PushedIn cur ((f , _) ∷ svs) (true ∷ ms)  g = PushedIn f svs ms g
  PushedIn cur ((f , _) ∷ svs) []           g = ⊥
  PushedIn cur []              ms           g = ⊥

  -- only where a frame is pushed
  pushed-in-any : ∀ cur svs ms g → PushedIn cur svs ms g → anyPush svs ms ≡ true
  pushed-in-any cur ((f , _) ∷ svs) (false ∷ ms) g p = refl
  pushed-in-any cur ((f , _) ∷ svs) (true ∷ ms)  g p = pushed-in-any f svs ms g p

  -- (plan 0.159 arm 2) a suspended caller's reservation `sl`: its own, the mark under it a call's or the bottom; or
  -- (the top call) a pushed word's, of a push function (bare) that called itself from its pushed state
  record SlotsSaved (P : FunP) (sl : ℕ) (sv : Saved) : Set where
    constructor slotsSaved
    field
      own   : by-push (proj₁ sv) (proj₂ sv) ≡ false → sl ≡ FunP.FR P
      one   : PushedTop sv → sl ≡ 1
      bareS : anyPush (proj₁ sv) (proj₂ sv) ≡ true → FunP.FR P ≡ 0

  data Chain : Frame → ℕ → Bool → ℕ → List Susp → Saved → List ℕ → FlatState → Set where
    bottom : ∀ g b a h sv fs → (anyPush (proj₁ sv) (proj₂ sv) ≡ true → ⊥) → Chain g b a h [] sv [] fs
    above  : ∀ {g b a h sp st f sl sv rpc rets fs} (P : FunP)
           → Within k h (FunP.h P)
           → g ≺ f
           → SlotAt g b a sp f fs
           → SavedAt P h sp f sl rpc fs
           → RetOK (FunP.fn P) st
           → SlotsSaved P sl sv
           → Chain f (FunP.B P) (keepsA P) (FunP.h P) st sv rets fs
           → Chain g b a h (sp ∷ st) (callOver f sl sv) (rpc ∷ rets) fs
    -- (plan 0.159 arm 2, the push mode) a frame the running function pushed, above its own (its `b`, `a`, `h` below
    -- it); the word in its slot 0 the same in both memories is `Live`'s (`PushedIn`, D825); the frame under it of one
    -- slot when pushed too, else the bare function's own, of none
    pushed : ∀ {g b a h st f sl sv rets fs}
           → g ≺ f
           → sl ≡ (if by-push (proj₁ sv) (proj₂ sv) then 1 else 0)
           → Chain f b a h st sv rets fs
           → Chain g b a h st (pushOver f sl sv) rets fs

  -- ★ the VCode machine's stack against the flat state, from its current frame (slot `b` its own `B`, `a` whether
  -- its returns fit, `h` its bound)
  Frames : ℕ → Bool → ℕ → List Susp → FlatState → Set
  Frames b a h st fs = Chain (current-frame (falloc fs)) b a h st (savedOf (falloc fs)) (fret fs) fs

  -- (the top call) a pushed frame of the stack: the chain's own frame, or one above it
  pushed-up : ∀ {g b a h st sv rets fs x} → Chain g b a h st sv rets fs → PushedIn g (proj₁ sv) (proj₂ sv) x → x ≡ g ⊎ g ≺ x
  pushed-up {x = x} (bottom g b a h sv fs np) p = ⊥-elim (np (pushed-in-any g (proj₁ sv) (proj₂ sv) x p))
  pushed-up (above P le lt sb S rk pb C) p = inj₂ (up (pushed-up C p))
    where up : _ → _
          up (inj₁ refl) = lt
          up (inj₂ lt′)  = ≺-trans lt lt′
  pushed-up (pushed lt e C) (inj₁ q) = inj₁ q
  pushed-up (pushed lt e C) (inj₂ p) = inj₂ (up (pushed-up C p))
    where up : _ → _
          up (inj₁ refl) = lt
          up (inj₂ lt′)  = ≺-trans lt lt′

  -- (the top call) a call's or a return's next state: its pushed frames the state's before, their slot 0 as it was
  PKept : FlatState → FlatState → Set
  PKept fs fs′ = ∀ g → PushedIn (current-frame (falloc fs′)) (proj₁ (savedOf (falloc fs′))) (proj₂ (savedOf (falloc fs′))) g
                 → PushedIn (current-frame (falloc fs)) (proj₁ (savedOf (falloc fs))) (proj₂ (savedOf (falloc fs))) g
                   × stackMem (floc fs′) g 0 ≡ stackMem (floc fs) g 0

  ----------------------------------------------------------------------
  -- ★ kept by what keeps its cells
  ----------------------------------------------------------------------

  saved-keep : ∀ {P h sp f sl rpc fs fs′} → Kept k h (LocState.regs (floc fs)) (LocState.regs (floc fs′))
             → (∀ j → stackMem (floc fs′) f j ≡ stackMem (floc fs) f j)
             → SavedAt P h sp f sl rpc fs → SavedAt P h sp f sl rpc fs′
  saved-keep {P} {h} {sp} {f} {fs = fs} {fs′} ab e S = record
    { fr-eq = fr-eq ; nx = nx ; lab = lab ; at = at ; bel = bel ; fall = fall ; cross = cross
    ; names = λ n m w q → trans (rdIn-keep {h} (FunP.B P) f (FunP.col P n) {fs} {fs′} (cross n m) ab (e _)) (names n m w q)
    ; apartC = apartC ; rsep = rsep ; rdist = rdist ; D = D ; defd = defd ; dfn = dfn ; ns = ns
    ; sblk = sblk ; spos = spos ; sown = sown ; rbuf = rbuf }
    where open SavedAt S

  chain-keep : ∀ {g b a h st sv rets fs fs′}
             → Kept k h (LocState.regs (floc fs)) (LocState.regs (floc fs′))
             → stackMem (floc fs′) g b ≡ stackMem (floc fs) g b
             → (∀ f j → g ≺ f → stackMem (floc fs′) f j ≡ stackMem (floc fs) f j)
             → Chain g b a h st sv rets fs → Chain g b a h st sv rets fs′
  chain-keep ab eb ea (bottom g b a h sv fs np) = bottom g b a h sv _ np
  chain-keep {fs = fs} {fs′} ab eb ea (above P le lt sb S rk pb C) =
    above P le lt (λ x y → trans eb (sb x y)) (saved-keep ab (λ j → ea _ j lt) S) rk pb
         (chain-keep (kept-up (LocState.regs (floc fs)) (LocState.regs (floc fs′)) le ab) (ea _ _ lt) (λ f′ j lt′ → ea f′ j (≺-trans lt lt′)) C)
  chain-keep ab eb ea (pushed lt e C) =
    pushed lt e (chain-keep ab (ea _ _ lt) (λ f′ j lt′ → ea f′ j (≺-trans lt lt′)) C)

  private
    ≺-≢ : ∀ {f g} → f ≺ g → f ≢ g
    ≺-≢ lt refl = ≺-irrefl lt

  -- ★ a body's straight run keeps the frames: the current frame, the saved ones and the returns kept, every
  -- other frame's cells and the current one's slot `b`
  frames-straight : ∀ {b a h st fs fs′}
                  → Kept k h (LocState.regs (floc fs)) (LocState.regs (floc fs′))
                  → current-frame (falloc fs′) ≡ current-frame (falloc fs)
                  → savedOf (falloc fs′) ≡ savedOf (falloc fs)
                  → fret fs′ ≡ fret fs
                  → Other (current-frame (falloc fs)) (floc fs) (floc fs′)
                  → SlotKept (current-frame (falloc fs)) b (floc fs) (floc fs′)
                  → Frames b a h st fs → Frames b a h st fs′
  frames-straight {b} {a} {h} {st} {fs} {fs′} ab ec es er O K F =
    subst (λ g → Chain g b a h st (savedOf (falloc fs′)) (fret fs′) fs′) (sym ec)
      (subst (λ sv → Chain (current-frame (falloc fs)) b a h st sv (fret fs′) fs′) (sym es)
        (subst (λ rs → Chain (current-frame (falloc fs)) b a h st (savedOf (falloc fs)) rs fs′) (sym er)
          (chain-keep ab K (λ f j lt → O f j (≺-≢ lt)) F)))

  -- ★ a chain above a suspended caller, taken apart (its indices are no constructors in `Frames`)
  record Top (g : Frame) (b : ℕ) (a : Bool) (h : ℕ) (sp : Susp) (st : List Susp) (sv : Saved) (rets : List ℕ) (fs : FlatState) : Set where
    field
      P     : FunP
      f     : Frame
      sl    : ℕ
      sv′   : Saved
      rpc   : ℕ
      rets′ : List ℕ
      sv-eq : sv ≡ callOver f sl sv′
      rt-eq : rets ≡ rpc ∷ rets′
      lt    : g ≺ f
      hle   : Within k h (FunP.h P)
      slot  : SlotAt g b a sp f fs
      saved : SavedAt P h sp f sl rpc fs
      rok   : RetOK (FunP.fn P) st
      -- (plan 0.159 arm 2) the caller's own pushed frames only under a bare caller (`FR ≡ 0`)
      rsl   : SlotsSaved P sl sv′
      rest  : Chain f (FunP.B P) (keepsA P) (FunP.h P) st sv′ rets′ fs

  -- (a pushed top has none: the return over it faults on both machines, `by-call`)
  chain-inv : ∀ {g b a h sp st sv rets fs} → Chain g b a h (sp ∷ st) sv rets fs → (PushedTop sv → ⊥) → Top g b a h sp st sv rets fs
  chain-inv (pushed _ _ _) np = ⊥-elim (np refl)
  chain-inv (above P le lt sb S rk pb C) np = record
    { P = P ; f = _ ; sl = _ ; sv′ = _ ; rpc = _ ; rets′ = _ ; sv-eq = refl ; rt-eq = refl ; lt = lt ; hle = le ; slot = sb ; saved = S ; rok = rk ; rsl = pb ; rest = C }
