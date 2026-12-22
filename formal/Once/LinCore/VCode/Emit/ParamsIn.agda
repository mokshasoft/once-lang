-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.ParamsIn (of `VCode.Emit.Enter`, D769) — plan 0.159 R4 (g) (D574): ★ A CALL'S ENTRY,
-- against the flat machine — the callee's parameters in.
--
-- A call writes its arguments into the caller's buffer (`toBuf 0 as`), puts
-- the buffer's address in `Input1` and calls. The callee's entry keeps that
-- address (`mov-to-output`, `store-at-slot B`) and loads each parameter's word
-- through `Input1` (`paramsIn 0 ps`): a load of the caller's frame — the saved
-- frame on top, inside the window (`VCode.Emit.Return.win-saved`) — into the
-- parameter's colour (a register, or a slot of the callee's frame through
-- `Output`). `param1-core` is one such load, `paramsIn-core` all of them: the
-- names' chain (`Sets.Chain`, as `fromBuf-core` gives it), the relation, the
-- allocator and `Input1` kept, and every frame but the callee's kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past)

module Once.LinCore.VCode.Emit.ParamsIn (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.Jump
import Once.LinCore.VCode.Check.Soundness
import Once.LinCore.Machine.LabelCount
import Once.LinCore.VCode.Emit.Vop
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel; stack-same)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (∧-t; module P)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (Holds)
open import Once.LinCore.VCode.Emit.Names fmt using (module Sets)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Other; Free; FreeB; NoPtrStore)
open import Once.LinCore.Moves {FS} using (store-frame)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open ExecFinal {FS} using (in-window; live-frames; exec-load-with-value; exec-load-at-resolved; frame-gate; stack-gate)
open AbstractExec {FS} using (load-src; reg-guard)
open FrameSemantics FS using (Frame)

module EnterStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs; module At; Post)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (paramsIn)
  open Sets {FlatState} {StoredValue FS} rdC col using (Chain)

  W = StoredValue FS

  -- ★ one parameter in: its word, from the caller's frame `f` through `Input1`
  record ParW (m : Mem) (fs fs′ : FlatState) (n : ℕ) (x : W) : Set where
    field
      post  : Post m fs fs′ n x
      in1   : Registers.input1 (LocState.regs (floc fs′)) ≡ Registers.input1 (LocState.regs (floc fs))
      in1ok : Registers.in1-ok (LocState.regs (floc fs′)) ≡ Registers.in1-ok (LocState.regs (floc fs))
      other : Other (cur (falloc fs)) (floc fs) (floc fs′)
      alloc : falloc fs′ ≡ falloc fs

  -- the load through `Input1` (its word the area's address): the word at `f`'s `j`
  thru-ld : ∀ (s : LocState FS) al f j r → Registers.input1 (LocState.regs s) ≡ SV-Ptr (AtStack f 0)
          → in-window (live-frames al) f (j + 0) ≡ true
          → load-src (s-word (p-at Input1 j)) r s al ≡ exec-load-with-value r (readLoc s (AtStack f (j + 0))) s
  thru-ld s al f j r ip win =
    trans (cong (λ w → exec-load-at-resolved j r (frame-gate al j (sv-as-loc w)) s) ip)
          (cong (λ G → exec-load-at-resolved j r (stack-gate G (AtStack f 0)) s) win)

  param1-core : ∀ n j x m fs (f : Frame) → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col n) fs
              → Registers.input1 (LocState.regs (floc fs)) ≡ SV-Ptr (AtStack f 0)
              → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
              → in-window (live-frames (falloc fs)) f (j + 0) ≡ true
              → readLoc (floc fs) (AtStack f j) ≡ just x
              → ParW m fs (runS (InFun.into owner B fb col us n (s-word (p-at Input1 j))) fs) n x
  param1-core n j x m fs f R h Fn ip io win rx = go (col n <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cn = col n
      jn = slot k B cn
      open At m fs R h n x using (postGp; postSl)
      rx′ : readLoc s₀ (AtStack f (j + 0)) ≡ just x
      rx′ = subst (λ q → readLoc s₀ (AtStack f q) ≡ just x) (sym (Data.Nat.Properties.+-identityʳ j)) rx
      iR : AbstractInstr
      iR = instr-load (s-word (p-at Input1 j)) (Gp cn)
      iL : AbstractInstr
      iL = instr-load (s-word (p-at Input1 j)) Output
      iO : AbstractInstr
      iO = instr-store Output (p-slot jn)
      go : ∀ b → (cn <ᵇ k) ≡ b → ParW m fs (runS (if b then iR ∷ [] else iL ∷ iO ∷ []) fs) n x
      go true en =
        subst (λ b′ → ParW m fs (if b′ then fs else flat-step-straight iR fs) n x) (sym h)
          (subst (λ Y → ParW m fs (record fs { floc = reg-guard Y s₀ (load-src (s-word (p-at Input1 j)) (Gp cn) s₀ al) ; fpc = suc (fpc fs) }) n x)
                 (sym (∧-t io (proj₁ Fn en)))
            (subst (λ z → ParW m fs (record fs { floc = z ; fpc = suc (fpc fs) }) n x) (sym (thru-ld s₀ al f j (Gp cn) ip win))
              (subst (λ mv → ParW m fs (record fs { floc = exec-load-with-value (Gp cn) mv s₀ ; fpc = suc (fpc fs) }) n x) (sym rx′)
                     (record { post = postGp x refl en (suc (fpc fs))
                             ; in1 = refl ; in1ok = refl
                             ; other = λ g j′ _ → refl
                             ; alloc = refl }))))
      go false en =
        subst (λ b′ → ParW m fs (if b′ then fs else runS (iO ∷ []) (flat-step-straight iL fs)) n x) (sym h)
          (subst (λ Y → ParW m fs (runS (iO ∷ []) (record fs { floc = reg-guard Y s₀ (load-src (s-word (p-at Input1 j)) Output s₀ al) ; fpc = suc (fpc fs) })) n x) (sym (∧-t io refl))
          (subst (λ z → ParW m fs (runS (iO ∷ []) (record fs { floc = z ; fpc = suc (fpc fs) })) n x) (sym (thru-ld s₀ al f j Output ip win))
            (subst (λ mv → ParW m fs (runS (iO ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) n x) (sym rx′)
              (subst (λ b′ → ParW m fs (if b′ then fs₁ else flat-step-straight iO fs₁) n x) (sym h)
                (subst (λ G → ParW m fs (straight-at G iO fs₁) n x) (sym (proj₂ Fn en))
                  (record { post = postSl (writeReg rg Output x) refl refl x refl en (suc (suc (fpc fs)))
                          ; in1 = refl ; in1ok = refl
                          ; other = λ g j′ ng → store-frame sB (cur al) jn x g j′ ng
                          ; alloc = refl }))))))
        where
          sB = record s₀ { regs = writeReg rg Output x }
          fs₁ : FlatState
          fs₁ = record fs { floc = sB ; fpc = suc (fpc fs) }

  -- what holds at another frame is kept by what keeps it
  holds-other : ∀ {s₁ s₂ : LocState FS} {g f} j ws → Other g s₁ s₂ → ¬ g ≡ f → Holds s₁ f j ws → Holds s₂ f j ws
  holds-other j []       O ne H        = tt
  holds-other j (w ∷ ws) O ne (h₁ , H) = trans (O _ j ne) h₁ , holds-other (suc j) ws O ne H

  -- ★ the parameters in, from word `j` of the caller's frame `f`
  paramsIn-core : ∀ ps xs j m fs (f : Frame) → length ps ≡ length xs → MemRel B m fs → LocState.halted (floc fs) ≡ false
                → (∀ n → FitsC (col n) fs)
                → Registers.input1 (LocState.regs (floc fs)) ≡ SV-Ptr (AtStack f 0)
                → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
                → (∀ j′ → j′ < j + length xs → in-window (live-frames (falloc fs)) f (j′ + 0) ≡ true)
                → ¬ cur (falloc fs) ≡ f
                → Holds (floc fs) f j xs
                → Chain fs ps xs (runS (paramsIn j ps) fs) × MemRel B m (runS (paramsIn j ps) fs)
                  × LocState.halted (floc (runS (paramsIn j ps) fs)) ≡ false × falloc (runS (paramsIn j ps) fs) ≡ falloc fs
                  × Registers.input1 (LocState.regs (floc (runS (paramsIn j ps) fs))) ≡ Registers.input1 (LocState.regs (floc fs))
  paramsIn-core []       []       j m fs f ln R h F ip io win ne H = (λ c → refl) , R , h , refl , refl
  paramsIn-core (p ∷ ps) (x ∷ xs) j m fs f ln R h F ip io win ne (hx , H) =
    subst (λ z → Chain fs (p ∷ ps) (x ∷ xs) z × MemRel B m z × LocState.halted (floc z) ≡ false × falloc z ≡ falloc fs
                 × Registers.input1 (LocState.regs (floc z)) ≡ Registers.input1 (LocState.regs (floc fs)))
          (sym (runS-++ (InFun.into owner B fb col us p (s-word (p-at Input1 j))) (paramsIn (suc j) ps) fs))
          ((fs₁ , (Post.at-d (ParW.post Wp) , Post.others (ParW.post Wp)) , proj₁ IH)
           , proj₁ (proj₂ IH) , proj₁ (proj₂ (proj₂ IH)) , trans (proj₁ (proj₂ (proj₂ (proj₂ IH)))) ea
           , trans (proj₂ (proj₂ (proj₂ (proj₂ IH)))) (ParW.in1 Wp))
    where
      lt₀ : j < j + length (x ∷ xs)
      lt₀ = subst (j <_) (sym (Data.Nat.Properties.+-suc j (length xs))) (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length xs)))
      Wp = param1-core p j x m fs f R h (F p) ip io (win j lt₀) hx
      fs₁ = runS (InFun.into owner B fb col us p (s-word (p-at Input1 j))) fs
      ea : falloc fs₁ ≡ falloc fs
      ea = ParW.alloc Wp
      F₁ : ∀ n → FitsC (col n) fs₁
      F₁ n = subst (λ q → FitsC (col n) (record fs₁ { falloc = q })) (sym ea) (F n)
      IH = paramsIn-core ps xs (suc j) m fs₁ f (Data.Nat.Properties.suc-injective ln) (Post.rel (ParW.post Wp)) (Post.runs (ParW.post Wp)) F₁
             (trans (ParW.in1 Wp) ip) (trans (ParW.in1ok Wp) io)
             (λ j′ lt → subst (λ q → in-window (live-frames q) f (j′ + 0) ≡ true) (sym ea)
                              (win j′ (subst (j′ <_) (sym (Data.Nat.Properties.+-suc j (length xs))) lt)))
             (λ q → ne (trans (cong cur (sym ea)) q))
             (holds-other {floc fs} {floc fs₁} (suc j) xs (ParW.other Wp) ne H)

  -- the entry's loads and stores: their forms, the frames they keep
  module _ {Q : AbstractInstr → Set} (q-ld : ∀ src r → Q (instr-load src r)) (q-st : ∀ r p → Q (instr-store r p)) where
    paramsIn-all : ∀ j ns → All Q (paramsIn j ns)
    paramsIn-all j []       = []
    paramsIn-all j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (paramsIn-all (suc j) ns)
      where
        go : ∀ b → All Q (if b then instr-load (s-word (p-at Input1 j)) (Gp (col n)) ∷ []
                          else instr-load (s-word (p-at Input1 j)) Output ∷ instr-store Output (p-slot (slot k B (col n))) ∷ [])
        go true  = q-ld _ _ ∷ []
        go false = q-ld _ _ ∷ q-st _ _ ∷ []

  paramsIn-free : ∀ j ns → All Free (paramsIn j ns)
  paramsIn-free j []       = []
  paramsIn-free j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (paramsIn-free (suc j) ns)
    where
      go : ∀ b → All Free (if b then instr-load (s-word (p-at Input1 j)) (Gp (col n)) ∷ []
                           else instr-load (s-word (p-at Input1 j)) Output ∷ instr-store Output (p-slot (slot k B (col n))) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → tt) ∷ []

  paramsIn-freeB : ∀ j ns → All (FreeB B) (paramsIn j ns)
  paramsIn-freeB j []       = []
  paramsIn-freeB j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (paramsIn-freeB (suc j) ns)
    where
      ne-B : ¬ slot k B (col n) ≡ B
      ne-B e = slot-past k B (col n) (Data.Nat.Properties.n<1+n B) (sym e)
      go : ∀ b → All (FreeB B) (if b then instr-load (s-word (p-at Input1 j)) (Gp (col n)) ∷ []
                                else instr-load (s-word (p-at Input1 j)) Output ∷ instr-store Output (p-slot (slot k B (col n))) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → ne-B) ∷ []

-- ★ a caller's arguments out, into its buffer below its slot `B`: the frames above it and its slot `B` kept
module ToBufFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (toBuf)

  toBuf-free : ∀ j ns → All Free (toBuf j ns)
  toBuf-free j []       = []
  toBuf-free j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (toBuf-free (suc j) ns)
    where
      go : ∀ b → All Free (if b then instr-store (Gp (col n)) (p-slot j) ∷ []
                           else instr-load (s-word (p-slot (slot k B (col n)))) Output ∷ instr-store Output (p-slot j) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → tt) ∷ []

  -- (plan 0.159 arm 2) stores at slots only
  toBuf-nps : ∀ j ns → All NoPtrStore (toBuf j ns)
  toBuf-nps j []       = []
  toBuf-nps j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (toBuf-nps (suc j) ns)
    where
      go : ∀ b → All NoPtrStore (if b then instr-store (Gp (col n)) (p-slot j) ∷ []
                           else instr-load (s-word (p-slot (slot k B (col n)))) Output ∷ instr-store Output (p-slot j) ∷ [])
      go true  = tt ∷ []
      go false = tt ∷ tt ∷ []

  toBuf-freeB : ∀ j ns → j + length ns ≤ B → All (FreeB B) (toBuf j ns)
  toBuf-freeB j []       le = []
  toBuf-freeB j (n ∷ ns) le = ++⁺ (go (col n <ᵇ k)) (toBuf-freeB (suc j) ns le′)
    where
      le′ : suc j + length ns ≤ B
      le′ = subst (_≤ B) (Data.Nat.Properties.+-suc j (length ns)) le
      ne-B : ¬ j ≡ B
      ne-B e = Data.Nat.Properties.<-irrefl e (Data.Nat.Properties.<-≤-trans (Data.Nat.s≤s (Data.Nat.Properties.m≤m+n j (length ns))) le′)
      go : ∀ b → All (FreeB B) (if b then instr-store (Gp (col n)) (p-slot j) ∷ []
                                else instr-load (s-word (p-slot (slot k B (col n)))) Output ∷ instr-store Output (p-slot j) ∷ [])
      go true  = (λ _ _ → ne-B) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → ne-B) ∷ []
