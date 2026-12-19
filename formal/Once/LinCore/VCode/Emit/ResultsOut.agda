-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.ResultsOut — plan 0.159 R4 (g) (D573): ★ THE RETURN'S
-- RESULTS, OUT THROUGH THE CALLER'S AREA.
--
-- A `ret xs` emits `restore-input B` (the caller's buffer address, kept in
-- the callee's slot `B`, into `Input1`), `retOut 0 xs` (each result's word
-- to word `j` of that buffer: `p-at Input1 j`), then `c-ret`. Here the
-- middle part, against the flat machine: one result (`out1-core`: from its
-- register, or its slot through `Output`) and all of them (`retOut-core`):
-- the caller's frame `f` (a saved frame, inside its window) holds the words
-- from word `j`, every other word of `f` and every other frame as it was,
-- every colour's location as it was (`f` is not the current frame), `Input1`
-- kept, the relation kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; suc; _+_; _<_; _≤_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
import Data.Bool
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.List using (List; []; _∷_; length)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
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

open import Once.LinCore.VCode.Compile.Slot using (slot)

module Once.LinCore.VCode.Emit.ResultsOut (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel; stack-same; stack-other)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t; module P)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (Holds; module BufStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Other)
open import Once.LinCore.Moves {FS} using (store-frame)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open ExecFinal {FS} using (in-window; live-frames; exec-load-with-value; live-size)

private
  tb : ∀ b → Data.Bool.T b → b ≡ true
  tb true _ = refl

-- ★ the saved frame on top: inside the window, its slots below its reservation
win-saved : ∀ (al : AllocState {FS}) f sl sv j → AllocState.saved-frames al ≡ (f , sl) ∷ sv
          → ¬ AllocState.current-frame al ≡ f → j < sl → in-window (live-frames al) f j ≡ true
win-saved al f sl sv j e ne lt = go₁ (FrameSemantics._≟F_ FS (AllocState.current-frame al) f)
  where
    go₂ : (d : Dec (f ≡ f)) → win-pick d (j Data.Nat.<ᵇ sl) (in-window sv f j) ≡ true
    go₂ (yes _) = cong (_∨ in-window sv f j) (tb _ (Data.Nat.Properties.<⇒<ᵇ lt))
    go₂ (no n)  = ⊥-elim (n refl)
    go₁ : (d : Dec (AllocState.current-frame al ≡ f))
        → win-pick d (j Data.Nat.<ᵇ AllocState.frame-slots al) (in-window (AllocState.saved-frames al) f j) ≡ true
    go₁ (yes p) = ⊥-elim (ne p)
    go₁ (no _)  = trans (cong (λ x → in-window x f j) e) (go₂ (FrameSemantics._≟F_ FS f f))

module RetStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC; rd-regs; module At)
  open BufStep ldConst k ro B owner fb col us using (Rd; rd-same; fits-al)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (retOut)
  open OpStep ldConst k ro B owner fb col us using (LSQ; module LSQ)

  -- the return's code is straight-line (its forms)
  retOut-all : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ j ns → All Q (retOut j ns)
  retOut-all L j []       = []
  retOut-all {Q} L j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (retOut-all L (suc j) ns)
    where
      go : ∀ b → All Q (if b then instr-store (Gp (col n)) (p-at Input1 j) ∷ []
                        else instr-load (s-word (p-slot (slot k B (col n)))) Output ∷ instr-store Output (p-at Input1 j) ∷ [])
      go true  = LSQ.q-st L _ _ ∷ []
      go false = LSQ.q-ld L _ _ ∷ LSQ.q-st L _ _ ∷ []

  -- ★ `restore-input B`: the word of the frame's slot `B` into `Input1`, all else kept
  restore-core : ∀ m fs (v : StoredValue FS) → MemRel B m fs → LocState.halted (floc fs) ≡ false
               → (B <ᵇ AllocState.frame-slots (falloc fs)) ≡ true
               → readLoc (floc fs) (AtStack (cur (falloc fs)) B) ≡ just v
               → runS (instr-load (s-word (p-slot B)) Input1 ∷ []) fs
                 ≡ record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Input1 v } ; fpc = suc (fpc fs) }
  restore-core m fs v R h g rv =
    trans (cong (λ b′ → if b′ then fs else flat-step-straight iR fs) h)
      (trans (cong (λ G → straight-at G iR fs) g)
             (cong (λ mv → record fs { floc = exec-load-with-value Input1 mv (floc fs) ; fpc = suc (fpc fs) }) rv))
    where
      iR = instr-load (s-word (p-slot B)) Input1

  -- …and there: related, the colours and the stack as they were
  restore-keeps : ∀ m fs (v : StoredValue FS) → MemRel B m fs → LocState.halted (floc fs) ≡ false
                → let fs′ = record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Input1 v } ; fpc = suc (fpc fs) } in
                  MemRel B m fs′ × (∀ c → rdC fs′ c ≡ rdC fs c)
  restore-keeps m fs v R h =
    rel-keep fs′ refl refl refl refl refl (λ l _ → rd-regs (floc fs) (writeReg (LocState.regs (floc fs)) Input1 v) l) , λ c → rdC-eq fs′ c refl refl refl (λ _ → rd-regs (floc fs) (writeReg (LocState.regs (floc fs)) Input1 v) (AtStack (cur (falloc fs)) (slot k B c)))
    where
      open At m fs R h 0 v using (rel-keep; rdC-eq)
      fs′ = record fs { floc = record (floc fs) { regs = writeReg (LocState.regs (floc fs)) Input1 v } ; fpc = suc (fpc fs) }

  W = StoredValue FS
  Frame = FrameSemantics.Frame FS

  -- one result's code (`retOut`'s step)
  outOne : ℕ → ℕ → AbstractTrace
  outOne n j = if col n <ᵇ k then instr-store (Gp (col n)) (p-at Input1 j) ∷ []
               else instr-load (s-word (p-slot (slot k B (col n)))) Output ∷ instr-store Output (p-at Input1 j) ∷ []

  -- ★ one result out: word `j` of the frame `f`
  record OutW (m : Mem) (fs fs′ : FlatState) (f : Frame) (j : ℕ) (x : W) : Set where
    field
      rel    : MemRel B m fs′
      at-j   : readLoc (floc fs′) (AtStack f j) ≡ just x
      keep   : ∀ j′ → j′ ≢ j → readLoc (floc fs′) (AtStack f j′) ≡ readLoc (floc fs) (AtStack f j′)
      other  : Other f (floc fs) (floc fs′)
      others : ∀ c → rdC fs′ c ≡ rdC fs c
      in1    : readReg (LocState.regs (floc fs′)) Input1 ≡ readReg (LocState.regs (floc fs)) Input1
      in1ok  : Registers.in1-ok (LocState.regs (floc fs′)) ≡ Registers.in1-ok (LocState.regs (floc fs))
      alloc  : falloc fs′ ≡ falloc fs
      runs   : LocState.halted (floc fs′) ≡ false

  out1-core : ∀ n j x m fs (f : Frame) → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col n) fs
            → readReg (LocState.regs (floc fs)) Input1 ≡ SV-Ptr (AtStack f 0)
            → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
            → in-window (live-frames (falloc fs)) f (j + 0) ≡ true
            → ¬ f ≡ cur (falloc fs)
            → rdC fs (col n) ≡ just x → OutW m fs (runS (outOne n j) fs) f j x
  out1-core n j x m fs f R h Fn ip io win ne rn = go (col n <ᵇ k) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cn = col n
      jn = slot k B cn
      open At m fs R h n x using (rel-keep; rdC-eq)
      open ExecFinal {FS} using (exec-store-at-resolved; frame-gate; stack-gate)
      open AbstractExec {FS} using (reg-guard; store-ok?)

      -- the word written at `f`'s word `j` from registers `rgB` (as `rg` but for `Output`)
      outW : ∀ rgB → Registers.gp rgB ≡ Registers.gp rg → Registers.gp-ok rgB ≡ Registers.gp-ok rg
           → Registers.input1 rgB ≡ Registers.input1 rg
           → Registers.in1-ok rgB ≡ Registers.in1-ok rg
           → ∀ x′ → x′ ≡ x → ∀ p → OutW m fs (record fs { floc = writeLocToStack (record s₀ { regs = rgB }) f (j + 0) x′ ; fpc = p }) f j x
      outW rgB eg eo ei eb x′ xe p = record
        { rel    = rel-keep fS refl refl refl refl refl (λ l pl → trans (pub-write l pl) (rd-regs s₀ rgB l))
        ; at-j   = trans (subst (λ q → readLoc (writeLocToStack sB f (j + 0) x′) (AtStack f q) ≡ just x′) (Data.Nat.Properties.+-identityʳ j)
                                (stack-same sB f (j + 0) x′))
                         (cong just xe)
        ; keep   = λ j′ nj → trans (stack-other sB f (j + 0) x′ f j′ (λ e → nj (trans (sym e) (Data.Nat.Properties.+-identityʳ j))))
                                   (rd-regs s₀ rgB (AtStack f j′))
        ; other  = λ g j′ ng → store-frame sB f (j + 0) x′ g j′ ng
        ; others = λ c → rdC-eq fS c refl (cong (λ o → o c) eo) (cong (λ g → g c) eg)
                           (λ _ → trans (store-frame sB f (j + 0) x′ (cur al) (slot k B c) ne) (rd-regs s₀ rgB (AtStack (cur al) (slot k B c))))
        ; in1    = ei
        ; in1ok  = eb
        ; alloc  = refl
        ; runs   = h }
        where
          sB = record s₀ { regs = rgB }
          fS : FlatState
          fS = record fs { floc = writeLocToStack sB f (j + 0) x′ ; fpc = p }
          pub-write : ∀ l → Pub l → readLoc (writeLocToStack sB f (j + 0) x′) l ≡ readLoc sB l
          pub-write (AtStack g j′) ()
          pub-write (AtDynamic hl) _ = refl

      rd : ∀ b → (cn <ᵇ k) ≡ b → (if b then (if Registers.gp-ok rg cn then just (Registers.gp rg cn) else nothing)
                                   else readLoc s₀ (AtStack (cur al) jn)) ≡ just x
      rd b en = subst (λ b′ → (if b′ then (if Registers.gp-ok rg cn then just (Registers.gp rg cn) else nothing)
                                 else readLoc s₀ (AtStack (cur al) jn)) ≡ just x) en rn

      -- the store through `Input1`, from registers `rgB` (its `Input1` the area's address): the word at `f`'s `j`
      thru : ∀ (rgB : Registers FS) → Registers.input1 rgB ≡ SV-Ptr (AtStack f 0) → ∀ v →
             exec-store-at-resolved (live-size al) j (frame-gate al j (sv-as-loc (Registers.input1 rgB))) v (record s₀ { regs = rgB })
             ≡ writeLocToStack (record s₀ { regs = rgB }) f (j + 0) v
      thru rgB e v =
        trans (cong (λ w → exec-store-at-resolved (live-size al) j (frame-gate al j (sv-as-loc w)) v (record s₀ { regs = rgB })) e)
              (cong (λ G → exec-store-at-resolved (live-size al) j (stack-gate G (AtStack f 0)) v (record s₀ { regs = rgB })) win)

      iS : AbstractInstr
      iS = instr-store (Gp cn) (p-at Input1 j)
      iL : AbstractInstr
      iL = instr-load (s-word (p-slot jn)) Output
      iO : AbstractInstr
      iO = instr-store Output (p-at Input1 j)

      go : ∀ b → (cn <ᵇ k) ≡ b
         → OutW m fs (runS (if b then iS ∷ [] else iL ∷ iO ∷ []) fs) f j x
      go true en =
        let ov = okval (Registers.gp-ok rg cn) (Registers.gp rg cn) x (rd true en) in
        subst (λ b′ → OutW m fs (if b′ then fs else flat-step-straight iS fs) f j x) (sym h)
          (subst (λ Y → OutW m fs (record fs { floc = reg-guard Y s₀ (exec-store-at-resolved (live-size al) j (frame-gate al j (sv-as-loc (Registers.input1 rg))) (Registers.gp rg cn) s₀) ; fpc = suc (fpc fs) }) f j x)
                 (sym (∧-t (∧-t (proj₁ Fn en) (proj₁ ov)) io))
            (subst (λ z → OutW m fs (record fs { floc = reg-guard true s₀ z ; fpc = suc (fpc fs) }) f j x)
                   (sym (thru rg ip (Registers.gp rg cn)))
              (outW rg refl refl refl refl (Registers.gp rg cn) (proj₂ ov) (suc (fpc fs)))))
      go false en =
        subst (λ b′ → OutW m fs (if b′ then fs else runS (iO ∷ []) (flat-step-straight iL fs)) f j x) (sym h)
          (subst (λ G → OutW m fs (runS (iO ∷ []) (straight-at G iL fs)) f j x) (sym (proj₂ Fn en))
            (subst (λ mv → OutW m fs (runS (iO ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) f j x)
                   (sym (rd false en))
              (subst (λ b′ → OutW m fs (if b′ then fs₁ else flat-step-straight iO fs₁) f j x) (sym h)
                (subst (λ Y → OutW m fs (record fs₁ { floc = reg-guard Y s₁ (exec-store-at-resolved (live-size al) j (frame-gate al j (sv-as-loc (Registers.input1 rg))) x s₁) ; fpc = suc (suc (fpc fs)) }) f j x) (sym io)
                (subst (λ z → OutW m fs (record fs₁ { floc = reg-guard true s₁ z ; fpc = suc (suc (fpc fs)) }) f j x)
                       (sym (thru rgO ip x))
                  (outW rgO refl refl refl refl x refl (suc (suc (fpc fs)))))))))
        where
          rgO = writeReg rg Output x
          s₁ = record s₀ { regs = rgO }
          fs₁ : FlatState
          fs₁ = record fs { floc = s₁ ; fpc = suc (fpc fs) }

  -- ★ the results from word `j`: the frame `f`'s words `j …` the results'; its others, the other frames, the colours, `Input1`, the relation kept
  record RetW (m : Mem) (fs fs′ : FlatState) (f : Frame) (j : ℕ) (ws : List W) : Set where
    field
      rel    : MemRel B m fs′
      holds  : Holds (floc fs′) f j ws
      keep   : ∀ j′ → (j′ < j ⊎ j + length ws ≤ j′) → readLoc (floc fs′) (AtStack f j′) ≡ readLoc (floc fs) (AtStack f j′)
      other  : Other f (floc fs) (floc fs′)
      others : ∀ c → rdC fs′ c ≡ rdC fs c
      in1    : readReg (LocState.regs (floc fs′)) Input1 ≡ readReg (LocState.regs (floc fs)) Input1
      in1ok  : Registers.in1-ok (LocState.regs (floc fs′)) ≡ Registers.in1-ok (LocState.regs (floc fs))
      alloc  : falloc fs′ ≡ falloc fs
      runs   : LocState.halted (floc fs′) ≡ false

  retOut-core : ∀ j ns ws m fs (f : Frame) (sl : ℕ) → MemRel B m fs → LocState.halted (floc fs) ≡ false → (∀ n → FitsC (col n) fs)
              → readReg (LocState.regs (floc fs)) Input1 ≡ SV-Ptr (AtStack f 0)
              → Registers.in1-ok (LocState.regs (floc fs)) ≡ true
              → (∀ j′ → j′ < sl → in-window (live-frames (falloc fs)) f (j′ + 0) ≡ true) → j + length ns ≤ sl
              → ¬ f ≡ cur (falloc fs)
              → Rd fs ns ws → RetW m fs (runS (retOut j ns) fs) f j ws
  retOut-core j []       []       m fs f sl R h F ip io win le ne r = record
    { rel = R ; holds = tt ; keep = λ _ _ → refl ; other = λ _ _ _ → refl ; others = λ _ → refl ; in1 = refl ; in1ok = refl ; alloc = refl ; runs = h }
  retOut-core j []       (_ ∷ _)  m fs f sl R h F ip io win le ne ()
  retOut-core j (_ ∷ _)  []       m fs f sl R h F ip io win le ne ()
  retOut-core j (n ∷ ns) (w ∷ ws) m fs f sl R h F ip io win le ne (r₁ , r) =
    subst (λ z → RetW m fs z f j (w ∷ ws)) (sym (runS-++ (outOne n j) (retOut (suc j) ns) fs)) rw
    where
      open Data.Nat.Properties using (≤-trans; <-trans; n≤1+n; +-suc; m≤m+n; <-irrefl; ≤-refl)
      jlt : j < sl
      jlt = ≤-trans (subst (λ q → suc j Data.Nat.≤ q) (sym (+-suc j (length ns))) (Data.Nat.s≤s (m≤m+n j (length ns)))) le
      S = out1-core n j w m fs f R h (F n) ip io (win j jlt) ne r₁
      fs₁ = runS (outOne n j) fs
      ea = OutW.alloc S
      T = retOut-core (suc j) ns ws m fs₁ f sl (OutW.rel S) (OutW.runs S) (λ c → fits-al {fs} {fs₁} (col c) ea (F c))
                      (trans (OutW.in1 S) ip) (trans (OutW.in1ok S) io) (λ j′ lt → subst (λ a → in-window (live-frames a) f (j′ + 0) ≡ true) (sym ea) (win j′ lt))
                      (subst (_≤ sl) (+-suc j (length ns)) le)
                      (λ e → ne (trans e (cong cur ea)))
                      (rd-same ns ws (OutW.others S) r)
      fs₂ = runS (retOut (suc j) ns) fs₁
      rw : RetW m fs fs₂ f j (w ∷ ws)
      rw = record
        { rel    = RetW.rel T
        ; holds  = trans (RetW.keep T j (inj₁ (Data.Nat.Properties.n<1+n j))) (OutW.at-j S) , RetW.holds T
        ; keep   = kp
        ; other  = λ g j′ ng → trans (RetW.other T g j′ ng) (OutW.other S g j′ ng)
        ; others = λ c → trans (RetW.others T c) (OutW.others S c)
        ; in1    = trans (RetW.in1 T) (OutW.in1 S)
        ; in1ok  = trans (RetW.in1ok T) (OutW.in1ok S)
        ; alloc  = trans (RetW.alloc T) ea
        ; runs   = RetW.runs T }
        where
          kp : ∀ j′ → (j′ < j ⊎ j + length (w ∷ ws) ≤ j′) → readLoc (floc fs₂) (AtStack f j′) ≡ readLoc (floc fs) (AtStack f j′)
          kp j′ (inj₁ lt) = trans (RetW.keep T j′ (inj₁ (<-trans lt (Data.Nat.Properties.n<1+n j))))
                                  (OutW.keep S j′ (λ e → <-irrefl e lt))
          kp j′ (inj₂ le′) = trans (RetW.keep T j′ (inj₂ (subst (_≤ j′) (+-suc j (length ws)) le′)))
                                   (OutW.keep S j′ (λ e → <-irrefl (sym e) (≤-trans (Data.Nat.s≤s (m≤m+n j (length ws))) (subst (_≤ j′) (+-suc j (length ws)) le′))))
