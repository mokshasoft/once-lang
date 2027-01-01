-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedJoint — plan 0.159 step 4a (3e): A PUSH AND A POP, THE PUSHED FRAMES OFF. In a framed function the run is
-- related with the pushed words' frames taken off (`FramedStep.onto`). A push there is no step of the function's own frame: the
-- word goes into a frame below it, so the states without the pushed frames run past the instruction (`Joint.past`) with that
-- cell written on both sides, every name as it was (`push-off`). A pop reads that cell into its name, a register (`pop-off-reg`) or a
-- slot of the function's frame (`pop-off-slot`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore

module Once.LinCore.VCode.Emit.FramedJoint (fmt : TargetNum) {FS : FrameSemantics} where

import Data.Nat
open import Data.Nat.Base using (ℕ; _+_; _<ᵇ_)
open import Data.Bool.Base using (true; false; if_then_else_)
open import Data.List.Base using (List; []; _∷_; length)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (proj₁)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.Label using (EntryId)
open import Once.LinCore.VCode.Compile.Slot using (slot; slot-apart)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VIns; _⨾_; module Step; module Machine)
open import Once.LinCore.VCode.Compile.Alloc fmt using (defI; copyOf; module Walk; none)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel; Pub; stack-frame; stack-other; stack-same)
open import Once.LinCore.VCode.Emit.Stop fmt {FS} using (NS)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint)
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Emit.View
open import Once.CCC.Machine.Locations using (AtDynamic; AtStack)
open FrameSemantics FS using (Frame)
open FlatMachine {FS} using (FlatState; module FlatState; pop-mem)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)

module FramedJoint (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
             (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
             (image : AbstractTrace) (FR : ℕ) (Bl : AbstractInstr → Set)
             (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
             (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; set)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (vstate)
  open Rel ldConst using (MemRel; module MemRel; module Names)
  open Names k B using (rdC)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR Bl gpfit slfit using (Run; module Run; past; past-def; slots-al; keep-live)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (insC)
  open Once.LinCore.VCode.Emit.View.View fmt ldConst k ro owner B fb col us using (seqI)
  open Walk none LI Pm using (walk)

  -- `x` in the word of the frame `g`
  put : Frame → StoredValue FS → LocState FS → LocState FS
  put g x s = writeLocToStack s g 0 x

  -- the states past the push, `s₁` the flat state's registers as the code before the push left them (a word out of a slot goes
  -- through `Output`)
  offM : Frame → StoredValue FS → Mem → Mem
  offM g x (mem s al) = mem (put g x s) al

  offF : Frame → StoredValue FS → Registers FS → ℕ → FlatState → FlatState
  offF g x r n fs = record fs { floc = put g x (record (floc fs) { regs = r }) ; fpc = fpc fs + n }

  -- the names' registers as they were
  GpKept : Registers FS → Registers FS → Set
  GpKept r′ r = ∀ c → (if reg-ok r′ (Gp c) then just (readReg r′ (Gp c)) else nothing) ≡ (if reg-ok r (Gp c) then just (readReg r (Gp c)) else nothing)

  -- a colour reads as it did, the word written in another frame
  rd-off : ∀ g x r n fs → g ≢ AllocState.current-frame (falloc fs) → GpKept r (LocState.regs (floc fs)) → ∀ c → rdC (offF g x r n fs) c ≡ rdC fs c
  rd-off g x r n fs ne K c = go (c <ᵇ k)
    where
      j = slot k B c
      cu = AllocState.current-frame (falloc fs)
      go : ∀ b → (if b then (if reg-ok r (Gp c) then just (readReg r (Gp c)) else nothing) else readLoc (floc (offF g x r n fs)) (AtStack cu j))
               ≡ (if b then (if reg-ok (LocState.regs (floc fs)) (Gp c) then just (readReg (LocState.regs (floc fs)) (Gp c)) else nothing) else readLoc (floc fs) (AtStack cu j))
      go true  = K c
      go false = stack-frame (record (floc fs) { regs = r }) g 0 x cu j ne

  -- ★ THE PUSH
  push-off : ∀ (i : VIns ℕ) c frm bl e m st fs g x r → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true → defI i ≡ []
           → g ≢ AllocState.current-frame (falloc fs) → GpKept r (LocState.regs (floc fs))
           → Run (vstate frm bl c e (offM g x m) st) (offF g x r (length (insC i)) fs)
  push-off i c frm bl e m st fs g x r Rn q d ne K =
    past i c frm bl e m st fs (offM g x m) fs′ Rn q d refl rel′ (Run.runs Rn) (slots-al refl (Run.slots Rn)) names′ (Run.hns Rn)
    where
      fs′ = offF g x r (length (insC i)) fs
      R = Run.rel Rn
      pub′ : ∀ l → Pub l → readLoc (Mem.loc (offM g x m)) l ≡ readLoc (floc fs′) l
      pub′ (AtDynamic hl) p = MemRel.pub R (AtDynamic hl) p
      rel′ : MemRel B (offM g x m) fs′
      rel′ = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                    ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = pub′ }
      names′ : ∀ n → _ → ∀ w → e n ≡ just w → rdC fs′ (col n) ≡ just w
      names′ n mn w en = trans (rd-off g x r (length (insC i)) fs ne K (col n)) (Run.names Rn n (keep-live i c d n mn) w en)

  -- ★ … nothing pushed (`vpushz` of a null)
  skip-off : ∀ (i : VIns ℕ) c frm bl e m st fs r → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true → defI i ≡ []
           → GpKept r (LocState.regs (floc fs))
           → Run (vstate frm bl c e m st) (record fs { floc = record (floc fs) { regs = r } ; fpc = fpc fs + length (insC i) })
  skip-off i c frm bl e m st fs r Rn q d K =
    past i c frm bl e m st fs m fs′ Rn q d refl rel′ (Run.runs Rn) (slots-al refl (Run.slots Rn)) names′ (Run.hns Rn)
    where
      fs′ = record fs { floc = record (floc fs) { regs = r } ; fpc = fpc fs + length (insC i) }
      R = Run.rel Rn
      pub′ : ∀ l → Pub l → readLoc (Mem.loc m) l ≡ readLoc (floc fs′) l
      pub′ (AtDynamic hl) p = MemRel.pub R (AtDynamic hl) p
      rel′ : MemRel B m fs′
      rel′ = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                    ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = pub′ }
      same-rd : ∀ c′ → rdC fs′ c′ ≡ rdC fs c′
      same-rd c′ = go (c′ <ᵇ k)
        where
          at = readLoc (floc fs) (AtStack (AllocState.current-frame (falloc fs)) (slot k B c′))
          go : ∀ b → (if b then (if reg-ok r (Gp c′) then just (readReg r (Gp c′)) else nothing) else at)
                   ≡ (if b then (if reg-ok (LocState.regs (floc fs)) (Gp c′) then just (readReg (LocState.regs (floc fs)) (Gp c′)) else nothing) else at)
          go true  = K c′
          go false = refl
      names′ : ∀ n → _ → ∀ w → e n ≡ just w → rdC fs′ (col n) ≡ just w
      names′ n mn w en = trans (same-rd (col n)) (Run.names Rn n (keep-live i c d n mn) w en)

  ----------------------------------------------------------------------
  -- ★ THE POP, its word `v` read on both sides
  ----------------------------------------------------------------------

  popM′ : StoredValue FS → Mem → Mem
  popM′ v (mem s al) = mem (pop-mem Output (just v) s) al

  private
    if-t : ∀ {X : Set} {b} {x y : X} → b ≡ true → (if b then x else y) ≡ x
    if-t refl = refl

    if-f : ∀ {X : Set} {b} {x y : X} → b ≡ false → (if b then x else y) ≡ y
    if-f refl = refl

    branch : ∀ {X : Set} b {x x′ y y′ : X} → (b ≡ true → x ≡ x′) → (b ≡ false → y ≡ y′) → (if b then x else y) ≡ (if b then x′ else y′)
    branch true  t f = t refl
    branch false t f = f refl

  -- into a register
  popR : StoredValue FS → ℕ → ℕ → FlatState → FlatState
  popR v cd n fs = record fs { floc = pop-mem (Gp cd) (just v) (floc fs) ; fpc = fpc fs + n }

  pop-off-reg : ∀ (i : VIns ℕ) d v c frm bl e m st fs → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true → defI i ≡ d ∷ [] → copyOf i ≡ []
              → (col d <ᵇ k) ≡ true → NS v → Run (vstate frm bl c (set e d v) (popM′ v m) st) (popR v (col d) (length (insC i)) fs)
  pop-off-reg i d v c frm bl e m st fs Rn q df cp rk nv =
    past-def i d v c frm bl e m st fs (popM′ v m) fs′ Rn q df cp refl rel′ (Run.runs Rn) (slots-al refl (Run.slots Rn)) nv (Run.hns Rn) new other
    where
      cd = col d
      fs′ = popR v cd (length (insC i)) fs
      rgs = LocState.regs (floc fs)
      R = Run.rel Rn
      pub′ : ∀ l → Pub l → readLoc (Mem.loc (popM′ v m)) l ≡ readLoc (floc fs′) l
      pub′ (AtDynamic hl) p = MemRel.pub R (AtDynamic hl) p
      rel′ : MemRel B (popM′ v m) fs′
      rel′ = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                    ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = pub′ }
      new : rdC fs′ cd ≡ just v
      new = trans (if-t rk) (trans (cong (λ o → if o then just (readReg (writeReg rgs (Gp cd) v) (Gp cd)) else nothing) (gp-upd-same cd true (Registers.gp-ok rgs)))
                                   (cong just (writeReg-same rgs (Gp cd) v)))
      other : ∀ n → col n ≢ cd → rdC fs′ (col n) ≡ rdC fs (col n)
      other n ne = branch (col n <ᵇ k)
        (λ _ → cong₂ (λ o w → if o then just w else nothing) (gp-upd-other cd (col n) true (Registers.gp-ok rgs) ne)
                     (writeReg-preserves rgs (Gp cd) (Gp (col n)) v (λ e′ → ne (gp-inj′ e′))))
        (λ _ → refl)
        where
          gp-inj′ : ∀ {a b} → Gp a ≡ Gp b → a ≡ b
          gp-inj′ refl = refl

  -- into a slot, through `Output`
  popS : StoredValue FS → ℕ → ℕ → FlatState → FlatState
  popS v j n fs = record fs { floc = writeLocToStack (pop-mem Output (just v) (floc fs)) (AllocState.current-frame (falloc fs)) j v ; fpc = fpc fs + n }

  pop-off-slot : ∀ (i : VIns ℕ) d v c frm bl e m st fs → Run (vstate frm bl (i ⨾ c) e m st) fs → seqI i c ≡ true → defI i ≡ d ∷ [] → copyOf i ≡ []
               → (col d <ᵇ k) ≡ false → NS v → Run (vstate frm bl c (set e d v) (popM′ v m) st) (popS v (slot k B (col d)) (length (insC i)) fs)
  pop-off-slot i d v c frm bl e m st fs Rn q df cp sk nv =
    past-def i d v c frm bl e m st fs (popM′ v m) fs′ Rn q df cp refl rel′ (Run.runs Rn) (slots-al refl (Run.slots Rn)) nv (Run.hns Rn) new other
    where
      cd = col d
      j  = slot k B cd
      cu = AllocState.current-frame (falloc fs)
      s₁ = pop-mem Output (just v) (floc fs)
      fs′ = popS v j (length (insC i)) fs
      R = Run.rel Rn
      pub′ : ∀ l → Pub l → readLoc (Mem.loc (popM′ v m)) l ≡ readLoc (floc fs′) l
      pub′ (AtDynamic hl) p = MemRel.pub R (AtDynamic hl) p
      rel′ : MemRel B (popM′ v m) fs′
      rel′ = record { al-eq = MemRel.al-eq R ; hlt-eq = MemRel.hlt-eq R ; flt-eq = MemRel.flt-eq R
                    ; lft-eq = MemRel.lft-eq R ; log-eq = MemRel.log-eq R ; pub = pub′ }
      new : rdC fs′ cd ≡ just v
      new = trans (if-f sk) (stack-same s₁ cu j v)
      other : ∀ n → col n ≢ cd → rdC fs′ (col n) ≡ rdC fs (col n)
      other n ne = branch (col n <ᵇ k) (λ _ → refl) (λ nk → stack-other s₁ cu j v cu (slot k B (col n)) (slot-apart k B sk nk ne))
