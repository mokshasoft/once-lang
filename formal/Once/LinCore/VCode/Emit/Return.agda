-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Return (was `EmitRet`, T4b) — plan 0.159 R4 (g) (D573): ★ THE RETURN'S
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
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥-elim)
open import Relation.Nullary using (¬_; Dec; yes; no)
import Data.Nat
import Data.Nat.Properties
import Data.List.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-past; slot-above)

module Once.LinCore.VCode.Emit.Return (fmt : TargetNum) {FS : FrameSemantics} where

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

----------------------------------------------------------------------
-- ★★★ (D573) `ret` IN THE JOINT: the callee's frame left, the caller's `Run` and the frames above it
----------------------------------------------------------------------

open import Once.LinCore.VCode.Syntax fmt using (module Machine; VFun; VCode; ret)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN; unionN; loud; module Walk)
open import Once.LinCore.VCode.Compile.Check fmt using (module Defd)
open import Once.LinCore.VCode.Emit.Names fmt using (module Sets; mem-minus)
open import Once.LinCore.VCode.Emit.Joint fmt {FS} using (module Joint; Keeps; kp-load; kp-store; keeps-of; mem-union)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At; At-++ˡ; At-++ʳ; At-∷; Straight; st-load; st-store; st-sigop)
open import Once.LinCore.VCode.Emit.Vop fmt {FS} using (module VopStep)
open import Once.LinCore.VCode.Emit.SuspendedCallers fmt {FS} using (module Calls)
open import Once.LinCore.VCode.Emit.Frames {FS} using (KeepsCur; runS-other; runS-slot; runS-fret; Free; FreeB; free-run; freeB-run)
open import Once.LinCore.VCode.Emit.RegPass fmt {FS} using (RegsHold; regs-hold; module RegStep; module RegForms)
open import Once.LinCore.VCode.Emit.ParamsIn fmt {FS} using (module ToBufFrames)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)
open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++)
open FlatEventTrace {FS} using (chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (fetch; flat-exec-instr; do-ret; ret-pass; leave-frame; leave-frame-aux)

-- the frame left: the saved one on top the current
leave-∷ : ∀ (al : AllocState {FS}) f sl sv → AllocState.saved-frames al ≡ (f , sl) ∷ sv
        → leave-frame al ≡ record al { current-frame = f ; frame-slots = sl ; saved-frames = sv }
leave-∷ al f sl sv e = cong (λ l → leave-frame-aux l al) e

-- ★ a caller's code after the call: its results in, from its buffer — the forms keep the frames above and its slot `B`
module FromBufFrames (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun)
  open InFun owner B fb col us using (fromBuf)

  private
    ne-B : ∀ c → ¬ slot k B c ≡ B
    ne-B c e = slot-past k B c (Data.Nat.Properties.n<1+n B) (sym e)

  fromBuf-free : ∀ j ns → All Free (fromBuf j ns)
  fromBuf-free j []       = []
  fromBuf-free j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (fromBuf-free (suc j) ns)
    where
      go : ∀ b → All Free (if b then instr-load (s-word (p-slot j)) (Gp (col n)) ∷ []
                          else instr-load (s-word (p-slot j)) Output ∷ instr-store Output (p-slot (slot k B (col n))) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → tt) ∷ []

  fromBuf-freeB : ∀ j ns → All (FreeB B) (fromBuf j ns)
  fromBuf-freeB j []       = []
  fromBuf-freeB j (n ∷ ns) = ++⁺ (go (col n <ᵇ k)) (fromBuf-freeB (suc j) ns)
    where
      go : ∀ b → All (FreeB B) (if b then instr-load (s-word (p-slot j)) (Gp (col n)) ∷ []
                               else instr-load (s-word (p-slot j)) Output ∷ instr-store Output (p-slot (slot k B (col n))) ∷ [])
      go true  = (λ _ _ → tt) ∷ []
      go false = (λ _ _ → tt) ∷ (λ _ _ → ne-B (col n)) ∷ []

-- Keeps, as the frames' module asks it
keeps-cur : ∀ {t} → All Keeps t → All KeepsCur t
keeps-cur []       = []
keeps-cur (K ∷ Ks) = Keeps.k-cur K ∷ keeps-cur Ks

module JointRet (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) (VP : List (VFun ℕ))
                (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) (LI Pm ps : ℕ → List ℕ) (nb : ℕ)
                (image : AbstractTrace) (FR : ℕ)
                (gpfit : ∀ n → (col n <ᵇ k) ≡ true → (col n <ᵇ FrameSemantics.fs-gp FS) ≡ true)
                (slfit : ∀ n → (col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ FR) ≡ true)
                (bufit : ∀ j′ → j′ < suc B → (j′ <ᵇ FR) ≡ true) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem; mem; module Mem; Env; gets; sets)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; module VState; stepS; retS; Susp; module Susp; leaveM)
  open Joint ldConst fr VP k ro B owner fb col us LI Pm ps nb image FR gpfit slfit
    using (Run; module Run; fits; straight-flat; Flat; module Flat; flat-++; step-eq; vm-runs)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open RetStep ldConst k ro B owner fb col us using (RetW; module RetW; retOut-core; retOut-all; restore-core; restore-keeps)
  open OpStep ldConst k ro B owner fb col us using (LSQ; gets-rd; gets-len)
  open VopStep ldConst k ro B owner fb col us using (gets-ns)
  open BufStep ldConst k ro B owner fb col us using (Rd; rd-same)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (module InFun; inRegsN)
  open InFun owner B fb col us using (retOut; namesToRegs)
  open Calls ldConst fr VP k ro image using (FunP; module FunP; SavedAt; module SavedAt; Chain; Frames; keepsA; Top; module Top; chain-inv; chain-keep)
  open FrameSemantics FS using (_≺_; ≺-irrefl; ≺-trans)
  open FlatStepsAPI {FS} using ([]; _∷_)
  open FlatState using (fret)

  LS : LSQ Straight
  LS = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }

  LK : LSQ Keeps
  LK = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }

  -- the caller's side, under its own parameters
  module CJ (P : FunP) = Joint ldConst fr VP k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (FunP.LI P) (FunP.Pm P) (FunP.ps P) (FunP.nb P) image (FunP.FR P) (FunP.gpfit P) (FunP.slfit P)
  private
    module CO (P : FunP) = OpStep ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CN (P : FunP) = Names k (FunP.B P)
    module CF (P : FunP) = FromBufFrames ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P)
    module CS (P : FunP) = Sets {FlatState} {StoredValue FS} (CN.rdC P) (FunP.col P)
  module CE (P : FunP) = InFun (FunP.owner P) (FunP.B P) (FunP.fb P) (FunP.col P) (FunP.us P)
  private
    module CW (P : FunP) = Walk loud (FunP.LI P) (FunP.Pm P)

  private
    tb′ : ∀ b → Data.Bool.T b → b ≡ true
    tb′ true _ = refl

    bt : ∀ m n → (m <ᵇ n) ≡ true → m < n
    bt m n e = Data.Nat.Properties.<ᵇ⇒< m n (subst Data.Bool.T (sym e) tt)

  -- the state the VCode machine returns to
  back : Susp → List (StoredValue FS) → Mem → List Susp → VState
  back sp ws m st = vstate (Susp.sframe sp) (Susp.sblocks sp) (Susp.scode sp) (sets (Susp.senv sp) (Susp.sres sp) ws)
                           (mem (Mem.loc m) (leave-frame (Mem.alloc m))) st

  ----------------------------------------------------------------------
  -- ★ (D778) the results in registers: the callee's `namesToRegs`, `c-ret`, the caller's `regsToNames`
  ----------------------------------------------------------------------

  private
    module TB = ToBufFrames ldConst k ro B owner fb col us

  -- ★ the VCode step of a return
  ret-veq : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) → gets e xs ≡ just ws → frm ≡ FR
          → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
  ret-veq xs frm bl e m sp st fs {ws} Rn g fq =
    trans (step-eq {vstate frm bl (ret xs) e m (sp ∷ st)} {retS (vstate frm bl (ret xs) e m (sp ∷ st)) (sp ∷ st) (gets e xs)} refl (vm-runs Rn))
      (trans (cong (retS (vstate frm bl (ret xs) e m (sp ∷ st)) (sp ∷ st)) g)
        (cong (λ m′ → vstate (Susp.sframe sp) (Susp.sblocks sp) (Susp.scode sp) (sets (Susp.senv sp) (Susp.sres sp) ws) m′ st)
          (cong (λ b′ → if b′ then mem (Mem.loc m) (leave-frame (Mem.alloc m)) else Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst (mem (Mem.loc m) (Mem.alloc m)))
                (tb′ _ (Data.Nat.Properties.≡⇒≡ᵇ frm _ (trans fq (sym (trans (cong AllocState.frame-slots (MemRel.al-eq (Run.rel Rn))) (Run.slots Rn)))))))))

  -- the caller's definedness after the results bound
  dfn-go : ∀ (P : FunP) (e′ : Env) rs ws n → length rs ≤ length ws → Σ (StoredValue FS) (λ w → e′ n ≡ just w)
         → ∀ x → memN n rs ≡ x → Σ (StoredValue FS) λ w → sets e′ rs ws n ≡ just w
  dfn-go P e′ rs ws n lpw d true  p = CO.sets-def P e′ rs ws n lpw p
  dfn-go P e′ rs ws n lpw d false p = proj₁ d , trans (CO.sets-other P e′ rs ws n p) (proj₂ d)

  dfn-by : ∀ (P : FunP) (e′ : Env) rs ws D n → length rs ≤ length ws → (∀ n → memN n D ≡ true → Σ (StoredValue FS) λ w → e′ n ≡ just w)
         → (memN n rs ≡ true) ⊎ (memN n D ≡ true) → Σ (StoredValue FS) λ w → sets e′ rs ws n ≡ just w
  dfn-by P e′ rs ws D n lpw dD (inj₁ p) = CO.sets-def P e′ rs ws n lpw p
  dfn-by P e′ rs ws D n lpw dD (inj₂ q) = dfn-go P e′ rs ws n lpw (dD n q) (memN n rs) refl

  -- ★ the caller resumed after its results' code `t₄`: its run, and the frames from it
  caller-back : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs)
                {a : Bool} (T : Top (cur (falloc fs)) B a sp st (AllocState.saved-frames (falloc fs)) (fret fs) fs)
              → gets e xs ≡ just ws → length (Susp.sres sp) ≡ length ws
              → ∀ (t₄ : AbstractTrace) fs₃ fs₄ → fpc fs₃ ≡ Top.rpc T
              → At image (Top.rpc T) (t₄ ++ proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp)))
              → CJ.FallAt (Top.P T) (Top.rpc T) (SavedAt.nx (Top.saved T))
                          (t₄ ++ proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp)))
              → (F₄ : CJ.Flat (Top.P T) fs₃ fs₄ (length t₄))
              → MemRel (FunP.B (Top.P T)) (mem (Mem.loc m) (leave-frame (Mem.alloc m))) fs₄ → LocState.halted (floc fs₄) ≡ false
              → cur (falloc fs₄) ≡ Top.f T → AllocState.saved-frames (falloc fs₄) ≡ Top.sv′ T
              → AllocState.frame-slots (falloc fs₄) ≡ FunP.FR (Top.P T) → fret fs₄ ≡ Top.rets′ T
              → (∀ n → memN n (proj₁ (CW.walk (Top.P T) (Susp.scode sp))) ≡ true → ∀ w → CS.setsE (Top.P T) (Susp.senv sp) (Susp.sres sp) ws n ≡ just w
                 → CN.rdC (Top.P T) fs₄ (FunP.col (Top.P T) n) ≡ just w)
              → LocState.stackMem (floc fs₄) (Top.f T) (FunP.B (Top.P T)) ≡ LocState.stackMem (floc fs) (Top.f T) (FunP.B (Top.P T))
              → (∀ g′ j → Top.f T ≺ g′ → LocState.stackMem (floc fs₄) g′ j ≡ LocState.stackMem (floc fs) g′ j)
              → CJ.Run (Top.P T) (back sp ws m st) fs₄ × Frames (FunP.B (Top.P T)) (keepsA (Top.P T)) st fs₄
  caller-back xs frm bl e m sp st fs {ws} Rn T g lr t₄ fs₃ fs₄ pc₃ at₃ fall₃ F₄ R₄ h₄ cur₄ sv₄ slt₄ rt₄ NE eb ea =
    record
      { rel    = R₄
      ; runs   = h₄
      ; slots  = slt₄
      ; names  = λ n mn w en → NE n mn w (trans (sym (cong (λ z → z n) (CO.sets-eq (Top.P T) (Susp.senv sp) (Susp.sres sp) ws))) en)
      ; apartC = SavedAt.apartC (Top.saved T)
      ; D      = unionN (Susp.sres sp) (SavedAt.D (Top.saved T))
      ; defd   = SavedAt.defd (Top.saved T)
      ; dfn    = λ n mn → dfn-by (Top.P T) (Susp.senv sp) (Susp.sres sp) ws (SavedAt.D (Top.saved T)) n (Data.Nat.Properties.≤-reflexive lr)
                                 (SavedAt.dfn (Top.saved T)) (mem-union n (Susp.sres sp) (SavedAt.D (Top.saved T)) mn)
      ; ns     = CO.sets-ns (Top.P T) (Susp.senv sp) (Susp.sres sp) ws (SavedAt.ns (Top.saved T)) (gets-ns e xs g (Run.ns Rn))
      ; hns    = Run.hns Rn
      ; nx     = SavedAt.nx (Top.saved T)
      ; lab    = SavedAt.lab (Top.saved T)
      ; at     = subst (λ p → At image p (proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp))))
                       (sym (trans (CJ.Flat.e-pc {Top.P T} F₄ h₄) (cong (_+ length t₄) pc₃)))
                       (At-++ʳ image (Top.rpc T) t₄ _ at₃)
      ; fall   = subst (λ p → CJ.FallAt (Top.P T) p (SavedAt.nx (Top.saved T))
                                (proj₁ (CE.codeC (Top.P T) (FunP.ps (Top.P T)) (SavedAt.nx (Top.saved T)) (SavedAt.lab (Top.saved T)) (Susp.scode sp))))
                       (sym (trans (CJ.Flat.e-pc {Top.P T} F₄ h₄) (cong (_+ length t₄) pc₃)))
                       (CJ.fall-++ (Top.P T) (Top.rpc T) (SavedAt.nx (Top.saved T)) t₄ _ fall₃) }
    , subst (λ q → Chain q (FunP.B (Top.P T)) (keepsA (Top.P T)) st (AllocState.saved-frames (falloc fs₄)) (fret fs₄) fs₄) (sym cur₄)
        (subst (λ sv → Chain (Top.f T) (FunP.B (Top.P T)) (keepsA (Top.P T)) st sv (fret fs₄) fs₄) (sym sv₄)
          (subst (λ rr → Chain (Top.f T) (FunP.B (Top.P T)) (keepsA (Top.P T)) st (Top.sv′ T) rr fs₄) (sym rt₄)
            (chain-keep eb ea (Top.rest T))))

  -- the caller's code after the call, of its results' count
  callBack-eq : ∀ (P : FunP) rs b → inRegsN (length rs) ≡ b
              → CE.callBack P rs ≡ (if b then CE.regsToNames P rs else CE.fromBuf P 0 rs)
  callBack-eq P rs b q = cong (λ c → if c then CE.regsToNames P rs else CE.fromBuf P 0 rs) q

  ≤ᵇ-≤ : ∀ a b → (a Data.Nat.≤ᵇ b) ≡ true → a ≤ b
  ≤ᵇ-≤ a b q = Data.Nat.Properties.≤ᵇ⇒≤ a b (subst Data.Bool.T (sym q) tt)

  -- ★★ a return in registers
  joint-ret-reg : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) {a : Bool} (Fr : Frames B a (sp ∷ st) fs)
            → gets e xs ≡ just ws → frm ≡ FR → fb ≡ FR
            → length (Susp.sres sp) ≡ length ws → length ws ≤ FunP.B (Top.P (chain-inv Fr))
            → length xs ≤ B → 0 < FunP.B (Top.P (chain-inv Fr)) → inRegsN (length xs) ≡ true
            → At image (fpc fs) (namesToRegs xs ++ instr-ctrl (c-ret fb) ∷ [])
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
                × CJ.Run (Top.P (chain-inv Fr)) (back sp ws m st) fs′ × Frames (FunP.B (Top.P (chain-inv Fr))) (keepsA (Top.P (chain-inv Fr))) st fs′
                × 1 ≤ chain-ctrls ch
  joint-ret-reg xs frm bl e m sp st fs {ws} Rn Fr g fq fbq lr lB lxB bpP rq at₀ =
    Flat.e-M F₂ + (1 + CJ.Flat.e-M {P} F₄) , fs₄ , chain , ret-veq xs frm bl e m sp st fs Rn g fq , proj₁ CB , proj₂ CB , ctl
    where
      T = chain-inv Fr
      open Top T using (P; f; sl; sv′; rpc; rets′)
      S = Top.saved T
      rs = Susp.sres sp
      c = Susp.scode sp
      e′ = Susp.senv sp
      BP = FunP.B P
      al = falloc fs
      cr = instr-ctrl (c-ret fb)
      t₂ = namesToRegs xs
      lw : length xs ≡ length ws
      lw = gets-len e xs g
      bf : ∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots al) ≡ true
      bf j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym (Run.slots Rn)) (bufit j′ lt)
      TR = RegStep.toRegs-core ldConst k ro B owner fb col us xs ws m fs (Run.rel Rn) (Run.runs Rn) (fits fs (Run.slots Rn)) bf lxB (≤ᵇ-≤ (length xs) k rq) (FunP.kgp P)
                          (gets-rd e xs {ws} {fs} {xs} g (λ n mn → mn) (Run.names Rn))
      fs₂ = runS t₂ fs
      F₂ : Flat fs fs₂ (length t₂)
      F₂ = straight-flat t₂ fs (λ _ → At-++ˡ image (fpc fs) t₂ (cr ∷ []) at₀) (RegForms.toRegs-all ldConst k ro B owner fb col us LS xs) (RegForms.toRegs-all ldConst k ro B owner fb col us LK xs)
      h₂ = RegStep.ToRegs.runs TR
      al₂ : falloc fs₂ ≡ al
      al₂ = RegStep.ToRegs.alloc TR
      ne′ : ¬ cur al ≡ f
      ne′ q = ≺-irrefl (subst (cur al ≺_) (sym q) (Top.lt T))
      oth₂ : Other (cur al) (floc fs) (floc fs₂)
      oth₂ = runS-other t₂ fs (keeps-cur (RegForms.toRegs-all ldConst k ro B owner fb col us LK xs)) (free-run t₂ (RegStep.toRegs-free ldConst k ro B owner fb col us (TB.toBuf-free 0) xs) fs)
      -- ★ the return
      fetch-ret : fetch image (fpc fs₂) ≡ just cr
      fetch-ret = subst (λ p → fetch image p ≡ just cr) (trans (Data.Nat.Properties.+-identityʳ _) (sym (Flat.e-pc F₂ h₂)))
                        (At-++ʳ image (fpc fs) t₂ (cr ∷ []) at₀ 0 cr refl)
      fr₂ : fret fs₂ ≡ rpc ∷ rets′
      fr₂ = trans (runS-fret t₂ fs) (Top.rt-eq T)
      fb₂ : fb ≡ AllocState.frame-slots (falloc fs₂)
      fb₂ = trans fbq (sym (trans (cong AllocState.frame-slots al₂) (Run.slots Rn)))
      fs₃ : FlatState
      fs₃ = record fs₂ { falloc = leave-frame (falloc fs₂) ; fpc = rpc ; fret = rets′ }
      ch₃ : FlatSteps image 1 fs₂ fs₃
      ch₃ = (h₂ , fetch-ret) ∷ subst (λ z → FlatSteps image 0 z fs₃) (sym (ret-pass fb fs₂ rpc rets′ fr₂ fb₂)) []
      lf : leave-frame (falloc fs₂) ≡ record (falloc fs₂) { current-frame = f ; frame-slots = sl ; saved-frames = sv′ }
      lf = leave-∷ (falloc fs₂) f sl sv′ (trans (cong AllocState.saved-frames al₂) (Top.sv-eq T))
      cur₃ : cur (falloc fs₃) ≡ f
      cur₃ = cong AllocState.current-frame lf
      slt₃ : AllocState.frame-slots (falloc fs₃) ≡ FunP.FR P
      slt₃ = trans (cong AllocState.frame-slots lf) (SavedAt.sl-eq S)
      -- ★ the caller: the results in from the registers
      m″ = mem (Mem.loc m) (leave-frame (Mem.alloc m))
      R₂ = RegStep.ToRegs.rel TR
      R₃ : MemRel BP m″ fs₃
      R₃ = record { al-eq = cong leave-frame (MemRel.al-eq R₂) ; hlt-eq = MemRel.hlt-eq R₂ ; flt-eq = MemRel.flt-eq R₂
                  ; lft-eq = MemRel.lft-eq R₂ ; log-eq = MemRel.log-eq R₂ ; pub = MemRel.pub R₂ }
      bf₃ : ∀ j′ → j′ < suc BP → (j′ <ᵇ AllocState.frame-slots (falloc fs₃)) ≡ true
      bf₃ j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym slt₃) (FunP.bufit P j′ lt)
      lrw : length rs ≡ length xs
      lrw = trans lr (sym lw)
      rq′ : inRegsN (length rs) ≡ true
      rq′ = trans (cong inRegsN lrw) rq
      lrB : length rs ≤ BP
      lrB = subst (_≤ BP) (sym lr) lB
      -- the caller's frame: untouched by the callee's moves
      wkf : ∀ j → LocState.stackMem (floc fs₃) f j ≡ LocState.stackMem (floc fs) f j
      wkf j = oth₂ f j ne′
      nmC : ∀ n → memN n (minusN (proj₁ (CW.walk P c)) rs) ≡ true → ∀ w → e′ n ≡ just w → CN.rdC P fs₃ (FunP.col P n) ≡ just w
      nmC n mn w en =
        trans (cong (λ b′ → if b′ then (if reg-ok (LocState.regs (floc fs₃)) (Gp (FunP.col P n)) then just (readReg (LocState.regs (floc fs₃)) (Gp (FunP.col P n))) else nothing)
                             else readLoc (floc fs₃) (AtStack (cur (falloc fs₃)) (slot k BP (FunP.col P n)))) (SavedAt.cross S n mn))
              (trans (cong (λ q → readLoc (floc fs₃) (AtStack q (slot k BP (FunP.col P n)))) cur₃)
                     (trans (wkf (slot k BP (FunP.col P n))) (SavedAt.names S n mn w en)))
      FR′ = RegStep.fromRegs-core ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) rs ws m″ fs₃ e′ (minusN (proj₁ (CW.walk P c)) rs) (proj₁ (CW.walk P c)) R₃ h₂ (CJ.fits P fs₃ slt₃) bf₃
              lrB (subst (_≤ k) (sym lrw) (≤ᵇ-≤ (length xs) k rq)) (FunP.kgp P) lr (regs-hold fs₂ fs₃ refl 0 ws (RegStep.ToRegs.held TR)) nmC
              (λ n m₁ nd → mem-minus n (proj₁ (CW.walk P c)) rs m₁ nd) (SavedAt.rsep S) (SavedAt.rdist S)
      t₄ = CE.regsToNames P rs
      fs₄ = runS t₄ fs₃
      code = proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c)
      at₃ : At image rpc (t₄ ++ code)
      at₃ = subst (λ t → At image rpc (t ++ code)) (callBack-eq P rs true rq′) (SavedAt.at S)
      fall₃ : CJ.FallAt P rpc (SavedAt.nx S) (t₄ ++ code)
      fall₃ = subst (λ t → CJ.FallAt P rpc (SavedAt.nx S) (t ++ code)) (callBack-eq P rs true rq′) (SavedAt.fall S)
      LSP : CO.LSQ P Straight
      LSP = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }
      LKP : CO.LSQ P Keeps
      LKP = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }
      F₄ : CJ.Flat P fs₃ fs₄ (length t₄)
      F₄ = CJ.straight-flat P t₄ fs₃ (λ _ → At-++ˡ image rpc t₄ _ at₃) (RegForms.fromRegs-all ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) LSP rs) (RegForms.fromRegs-all ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) LKP rs)
      h₄ = RegStep.FromRegs.runs FR′
      al₄ : falloc fs₄ ≡ falloc fs₃
      al₄ = RegStep.FromRegs.alloc FR′
      Kc = keeps-cur (RegForms.fromRegs-all ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) LKP rs)
      eb : LocState.stackMem (floc fs₄) f BP ≡ LocState.stackMem (floc fs) f BP
      eb = trans (subst (λ q → LocState.stackMem (floc fs₄) q BP ≡ LocState.stackMem (floc fs₃) q BP) cur₃
                        (runS-slot BP t₄ fs₃ Kc (freeB-run BP t₄ (RegStep.fromRegs-freeB ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) bpP rs lrB (CF.fromBuf-freeB P 0 rs)) fs₃)))
                 (wkf BP)
      ea : ∀ g′ j → f ≺ g′ → LocState.stackMem (floc fs₄) g′ j ≡ LocState.stackMem (floc fs) g′ j
      ea g′ j lt = trans (runS-other t₄ fs₃ Kc (free-run t₄ (RegStep.fromRegs-free ldConst k ro (FunP.B P) (FunP.owner P) (FunP.fb P) (FunP.col P) (FunP.us P) (CF.fromBuf-free P 0) rs) fs₃) g′ j
                                     (λ q → ≺-irrefl (subst (_≺ g′) (trans (sym cur₃) q) lt)))
                         (oth₂ g′ j (λ q → ≺-irrefl (subst (_≺ g′) q (≺-trans (Top.lt T) lt))))
      CB = caller-back xs frm bl e m sp st fs Rn T g lr t₄ fs₃ fs₄ refl at₃ fall₃ F₄ (RegStep.FromRegs.rel FR′) h₄
             (trans (cong cur al₄) cur₃) (trans (cong AllocState.saved-frames al₄) (cong AllocState.saved-frames lf))
             (trans (cong AllocState.frame-slots al₄) slt₃) (runS-fret t₄ fs₃) (RegStep.FromRegs.names FR′) eb ea
      chain = FlatSteps-++ (Flat.e-chain F₂) (FlatSteps-++ ch₃ (CJ.Flat.e-chain {P} F₄))
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (Flat.e-chain F₂) (FlatSteps-++ ch₃ (CJ.Flat.e-chain {P} F₄))))
              (Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (chain-ctrls-++ ch₃ (CJ.Flat.e-chain {P} F₄))) (Data.Nat.s≤s Data.Nat.z≤n))
                                           (Data.Nat.Properties.m≤n+m _ (chain-ctrls (Flat.e-chain F₂))))

  -- ★★ a return through the caller's buffer (the results more than the registers)
  joint-ret-area : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) {a : Bool} (Fr : Frames B a (sp ∷ st) fs)
            → gets e xs ≡ just ws → frm ≡ FR → fb ≡ FR
            → length (Susp.sres sp) ≡ length ws → length ws ≤ FunP.B (Top.P (chain-inv Fr))
            → inRegsN (length xs) ≡ false → a ≡ false → At image (fpc fs) (instr-load (s-word (p-slot B)) Input1 ∷ retOut 0 xs ++ instr-ctrl (c-ret fb) ∷ [])
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
                × CJ.Run (Top.P (chain-inv Fr)) (back sp ws m st) fs′ × Frames (FunP.B (Top.P (chain-inv Fr))) (keepsA (Top.P (chain-inv Fr))) st fs′
                × 1 ≤ chain-ctrls ch
  joint-ret-area xs frm bl e m sp st fs {ws} Rn Fr g fq fbq lr lB rq ka at₀ =
    Flat.e-M F₁₂ + (1 + CJ.Flat.e-M {P} F₄) , fs₄ , chain , v-eq , run′ , frames′ , ctl
    where
      σ = vstate frm bl (ret xs) e m (sp ∷ st)
      T = chain-inv Fr
      open Top T using (P; f; sl; sv′; rpc; rets′)
      S = Top.saved T
      rs = Susp.sres sp
      c = Susp.scode sp
      e′ = Susp.senv sp
      BP = FunP.B P
      R = Run.rel Rn
      h = Run.runs Rn
      s₀ = floc fs
      al = falloc fs
      iR = instr-load (s-word (p-slot B)) Input1
      cr = instr-ctrl (c-ret fb)
      -- ★ the VCode step: the results bound in the caller, the frame left
      cond : (frm Data.Nat.≡ᵇ AllocState.frame-slots (Mem.alloc m)) ≡ true
      cond = tb′ _ (Data.Nat.Properties.≡⇒≡ᵇ frm _ (trans fq (sym (trans (cong AllocState.frame-slots (MemRel.al-eq R)) (Run.slots Rn)))))
      v-eq : stepS VP σ ≡ back sp ws m st
      v-eq = trans (step-eq {σ} {retS σ (sp ∷ st) (gets e xs)} refl (vm-runs Rn))
                   (trans (cong (retS σ (sp ∷ st)) g)
                          (cong (λ m′ → vstate (Susp.sframe sp) (Susp.sblocks sp) c (sets e′ rs ws) m′ st)
                                (cong (λ b′ → if b′ then mem (Mem.loc m) (leave-frame (Mem.alloc m)) else Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst (mem (Mem.loc m) (Mem.alloc m))) cond)))
      -- ★ `restore-input B`: the caller's buffer address
      gB : (B <ᵇ AllocState.frame-slots al) ≡ true
      gB = subst (λ z → (B <ᵇ z) ≡ true) (sym (Run.slots Rn)) (bufit B (Data.Nat.Properties.n<1+n B))
      v₁ = SV-Ptr (AtStack f 0)
      fs₁ : FlatState
      fs₁ = record fs { floc = record s₀ { regs = writeReg (LocState.regs s₀) Input1 v₁ } ; fpc = suc (fpc fs) }
      F₁ : Flat fs fs₁ 1
      F₁ = subst (λ z → Flat fs z 1) (restore-core m fs v₁ R h gB (Top.slot T ka (subst (λ z → inRegsN z ≡ false) (trans (gets-len e xs g) (sym lr)) rq)))
                 (straight-flat (iR ∷ []) fs (λ _ → At-++ˡ image (fpc fs) (iR ∷ []) (retOut 0 xs ++ cr ∷ []) at₀) (LSQ.q-ld LS _ _ ∷ []) (LSQ.q-ld LK _ _ ∷ []))
      RK = restore-keeps m fs v₁ R h
      -- ★ the results out, into the caller's buffer
      ne′ : ¬ cur al ≡ f
      ne′ q = ≺-irrefl (subst (cur al ≺_) (sym q) (Top.lt T))
      ne : ¬ f ≡ cur al
      ne q = ne′ (sym q)
      BP<FRP : BP < FunP.FR P
      BP<FRP = bt BP (FunP.FR P) (FunP.bufit P BP (Data.Nat.Properties.n<1+n BP))
      lw : length xs ≡ length ws
      lw = gets-len e xs g
      lsl : length ws ≤ sl
      lsl = subst (length ws ≤_) (sym (SavedAt.sl-eq S)) (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.<⇒≤ BP<FRP))
      win : ∀ j′ → j′ < sl → in-window (live-frames (falloc fs₁)) f (j′ + 0) ≡ true
      win j′ lt = win-saved al f sl sv′ (j′ + 0) (Top.sv-eq T) ne′ (subst (_< sl) (sym (Data.Nat.Properties.+-identityʳ j′)) lt)
      rd₁ : Rd fs₁ xs ws
      rd₁ = rd-same xs ws (proj₂ RK) (gets-rd e xs {ws} {fs} {xs} g (λ n mn → mn) (Run.names Rn))
      RW : RetW m fs₁ (runS (retOut 0 xs) fs₁) f 0 ws
      RW = retOut-core 0 xs ws m fs₁ f sl (proj₁ RK) h (fits fs₁ (Run.slots Rn)) refl refl win (subst (_≤ sl) (sym lw) lsl) ne rd₁
      fs₂ = runS (retOut 0 xs) fs₁
      F₂ : Flat fs₁ fs₂ (length (retOut 0 xs))
      F₂ = straight-flat (retOut 0 xs) fs₁ (λ _ → At-++ˡ image (suc (fpc fs)) (retOut 0 xs) (cr ∷ []) (At-∷ image (fpc fs) iR _ at₀))
                         (retOut-all LS 0 xs) (retOut-all LK 0 xs)
      F₁₂ = flat-++ F₁ F₂
      h₂ = RetW.runs RW
      -- ★ the return
      fetch-ret : fetch image (fpc fs₂) ≡ just cr
      fetch-ret = subst (λ p → fetch image p ≡ just cr) (trans (Data.Nat.Properties.+-identityʳ _) (sym (Flat.e-pc F₂ h₂)))
                        (At-++ʳ image (suc (fpc fs)) (retOut 0 xs) (cr ∷ []) (At-∷ image (fpc fs) iR _ at₀) 0 cr refl)
      al₂ : falloc fs₂ ≡ al
      al₂ = RetW.alloc RW
      fr₂ : fret fs₂ ≡ rpc ∷ rets′
      fr₂ = trans (runS-fret (retOut 0 xs) fs₁) (Top.rt-eq T)
      fb₂ : fb ≡ AllocState.frame-slots (falloc fs₂)
      fb₂ = trans fbq (sym (trans (cong AllocState.frame-slots al₂) (Run.slots Rn)))
      fs₃ : FlatState
      fs₃ = record fs₂ { falloc = leave-frame (falloc fs₂) ; fpc = rpc ; fret = rets′ }
      ch₃ : FlatSteps image 1 fs₂ fs₃
      ch₃ = (h₂ , fetch-ret) ∷ subst (λ z → FlatSteps image 0 z fs₃) (sym (ret-pass fb fs₂ rpc rets′ fr₂ fb₂)) []
      lf : leave-frame (falloc fs₂) ≡ record (falloc fs₂) { current-frame = f ; frame-slots = sl ; saved-frames = sv′ }
      lf = leave-∷ (falloc fs₂) f sl sv′ (trans (cong AllocState.saved-frames al₂) (Top.sv-eq T))
      cur₃ : cur (falloc fs₃) ≡ f
      cur₃ = cong AllocState.current-frame lf
      slt₃ : AllocState.frame-slots (falloc fs₃) ≡ FunP.FR P
      slt₃ = trans (cong AllocState.frame-slots lf) (SavedAt.sl-eq S)
      -- ★ the caller: the results in from its buffer
      m″ = mem (Mem.loc m) (leave-frame (Mem.alloc m))
      R₂ = RetW.rel RW
      R₃ : MemRel BP m″ fs₃
      R₃ = record { al-eq = cong leave-frame (MemRel.al-eq R₂) ; hlt-eq = MemRel.hlt-eq R₂ ; flt-eq = MemRel.flt-eq R₂
                  ; lft-eq = MemRel.lft-eq R₂ ; log-eq = MemRel.log-eq R₂ ; pub = MemRel.pub R₂ }
      bf₃ : ∀ j′ → j′ < suc BP → (j′ <ᵇ AllocState.frame-slots (falloc fs₃)) ≡ true
      bf₃ j′ lt = subst (λ z → (j′ <ᵇ z) ≡ true) (sym slt₃) (FunP.bufit P j′ lt)
      H₃ : Holds (floc fs₃) (cur (falloc fs₃)) 0 ws
      H₃ = subst (λ q → Holds (floc fs₂) q 0 ws) (sym cur₃) (RetW.holds RW)
      FB = CO.fromBuf-core P rs ws 0 m″ fs₃ lr R₃ h₂ (CJ.fits P fs₃ slt₃) bf₃
                           (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.n≤1+n BP)) H₃
      t₄ = CE.fromBuf P 0 rs
      fs₄ = runS t₄ fs₃
      at₃ : At image rpc (t₄ ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))
      at₃ = subst (λ t → At image rpc (t ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c)))
                  (callBack-eq P rs false (trans (cong inRegsN (trans lr (sym lw))) rq)) (SavedAt.at S)
      LSP : CO.LSQ P Straight
      LSP = record { q-ld = st-load ; q-st = st-store ; q-sig = st-sigop }
      LKP : CO.LSQ P Keeps
      LKP = record { q-ld = kp-load ; q-st = kp-store ; q-sig = λ si → keeps-of (instr-sigop si) (λ _ _ → refl) (λ _ _ → refl) }
      F₄ : CJ.Flat P fs₃ fs₄ (length t₄)
      F₄ = CJ.straight-flat P t₄ fs₃ (λ _ → At-++ˡ image rpc t₄ _ at₃) (CO.fromBuf-all P LSP 0 rs) (CO.fromBuf-all P LKP 0 rs)
      h₄ : LocState.halted (floc fs₄) ≡ false
      h₄ = proj₁ (proj₂ (proj₂ FB))
      al₄ : falloc fs₄ ≡ falloc fs₃
      al₄ = proj₂ (proj₂ (proj₂ FB))
      chain = FlatSteps-++ (Flat.e-chain F₁₂) (FlatSteps-++ ch₃ (CJ.Flat.e-chain {P} F₄))
      ctl : 1 ≤ chain-ctrls chain
      ctl = subst (1 ≤_) (sym (chain-ctrls-++ (Flat.e-chain F₁₂) (FlatSteps-++ ch₃ (CJ.Flat.e-chain {P} F₄))))
              (Data.Nat.Properties.≤-trans (subst (1 ≤_) (sym (chain-ctrls-++ ch₃ (CJ.Flat.e-chain {P} F₄))) (Data.Nat.s≤s Data.Nat.z≤n))
                                           (Data.Nat.Properties.m≤n+m _ (chain-ctrls (Flat.e-chain F₁₂))))
      -- the caller's names live after the call: in its frame's slots, kept since the call
      wk : ∀ j → length ws ≤ j → readLoc (floc fs₃) (AtStack f j) ≡ readLoc (floc fs) (AtStack f j)
      wk j le = RetW.keep RW j (inj₂ le)
      nmC : ∀ n → memN n (minusN (proj₁ (CW.walk P c)) rs) ≡ true → ∀ w → e′ n ≡ just w → CN.rdC P fs₃ (FunP.col P n) ≡ just w
      nmC n mn w en =
        trans (cong (λ b′ → if b′ then (if reg-ok (LocState.regs (floc fs₃)) (Gp (FunP.col P n)) then just (readReg (LocState.regs (floc fs₃)) (Gp (FunP.col P n))) else nothing)
                             else readLoc (floc fs₃) (AtStack (cur (falloc fs₃)) (slot k BP (FunP.col P n)))) (SavedAt.cross S n mn))
              (trans (cong (λ q → readLoc (floc fs₃) (AtStack q (slot k BP (FunP.col P n)))) cur₃)
                     (trans (wk (slot k BP (FunP.col P n)) (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n BP) (slot-above k BP (FunP.col P n)))))
                            (SavedAt.names S n mn w en)))
      NE = CS.sets-step P rs ws {e′} {fs₃} {fs₄} {minusN (proj₁ (CW.walk P c)) rs} {proj₁ (CW.walk P c)} (proj₁ FB) nmC
             (λ n m₁ nd → mem-minus n (proj₁ (CW.walk P c)) rs m₁ nd) (SavedAt.rsep S) (SavedAt.rdist S)
      lpw : length rs Data.Nat.≤ length ws
      lpw = Data.Nat.Properties.≤-reflexive lr
      dfn : ∀ n → memN n (unionN rs (SavedAt.D S)) ≡ true → Σ (StoredValue FS) λ w → sets e′ rs ws n ≡ just w
      dfn n mn = by (mem-union n rs (SavedAt.D S) mn)
        where
          by : (memN n rs ≡ true) ⊎ (memN n (SavedAt.D S) ≡ true) → Σ (StoredValue FS) λ w → sets e′ rs ws n ≡ just w
          by (inj₁ p) = CO.sets-def P e′ rs ws n lpw p
          by (inj₂ q) = go (memN n rs) refl
            where
              go : ∀ x → memN n rs ≡ x → Σ (StoredValue FS) λ w → sets e′ rs ws n ≡ just w
              go true  p = CO.sets-def P e′ rs ws n lpw p
              go false p = proj₁ (SavedAt.dfn S n q) , trans (CO.sets-other P e′ rs ws n p) (proj₂ (SavedAt.dfn S n q))
      run′ : CJ.Run P (back sp ws m st) fs₄
      run′ = record
        { rel    = proj₁ (proj₂ FB)
        ; runs   = h₄
        ; slots  = trans (cong AllocState.frame-slots al₄) slt₃
        ; names  = λ n mn w en → NE n mn w (trans (sym (cong (λ z → z n) (CO.sets-eq P e′ rs ws))) en)
        ; apartC = SavedAt.apartC S
        ; D      = unionN rs (SavedAt.D S)
        ; defd   = SavedAt.defd S
        ; dfn    = dfn
        ; ns     = CO.sets-ns P e′ rs ws (SavedAt.ns S) (gets-ns e xs g (Run.ns Rn))
        ; hns    = Run.hns Rn
        ; nx     = SavedAt.nx S
        ; lab    = SavedAt.lab S
        ; at     = subst (λ p → At image p (proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))) (sym (CJ.Flat.e-pc {P} F₄ h₄))
                         (At-++ʳ image rpc t₄ _ at₃)
        ; fall   = λ lt → subst (λ p → fetch image p ≡ just (instr-ctrl (c-label (CE.lab P (SavedAt.nx S)))))
                                (trans (cong (rpc +_) (Data.List.Properties.length-++ t₄))
                                       (trans (sym (Data.Nat.Properties.+-assoc rpc (length t₄) _))
                                              (cong (_+ length (proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c))) (sym (CJ.Flat.e-pc {P} F₄ h₄)))))
                                (subst (λ t → CJ.FallAt P rpc (SavedAt.nx S) (t ++ proj₁ (CE.codeC P (FunP.ps P) (SavedAt.nx S) (SavedAt.lab S) c)))
                                       (callBack-eq P rs false (trans (cong inRegsN (trans lr (sym lw))) rq)) (SavedAt.fall S) lt) }
      -- ★ the frames above the caller, kept: its slot `B` and every frame further
      Kc = keeps-cur (CO.fromBuf-all P LKP 0 rs)
      eb : LocState.stackMem (floc fs₄) f BP ≡ LocState.stackMem (floc fs) f BP
      eb = trans (subst (λ q → LocState.stackMem (floc fs₄) q BP ≡ LocState.stackMem (floc fs₃) q BP) cur₃
                        (runS-slot BP t₄ fs₃ Kc (freeB-run BP t₄ (CF.fromBuf-freeB P 0 rs) fs₃)))
                 (wk BP lB)
      ea : ∀ g′ j → f ≺ g′ → LocState.stackMem (floc fs₄) g′ j ≡ LocState.stackMem (floc fs) g′ j
      ea g′ j lt = trans (runS-other t₄ fs₃ Kc (free-run t₄ (CF.fromBuf-free P 0 rs) fs₃) g′ j
                                     (λ q → ≺-irrefl (subst (_≺ g′) (trans (sym cur₃) q) lt)))
                         (RetW.other RW g′ j (λ q → ≺-irrefl (subst (_≺ g′) q lt)))
      frames′ : Frames BP (keepsA P) st fs₄
      frames′ = subst (λ q → Chain q BP (keepsA P) st (AllocState.saved-frames (falloc fs₄)) (fret fs₄) fs₄) (sym (trans (cong cur al₄) cur₃))
                  (subst (λ sv → Chain f BP (keepsA P) st sv (fret fs₄) fs₄) (sym (trans (cong AllocState.saved-frames al₄) (cong AllocState.saved-frames lf)))
                    (subst (λ rr → Chain f BP (keepsA P) st sv′ rr fs₄) (sym (runS-fret t₄ fs₃))
                      (chain-keep eb ea (Top.rest T))))

  ret-case : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) {a : Bool} (Fr : Frames B a (sp ∷ st) fs)
           → gets e xs ≡ just ws → frm ≡ FR → fb ≡ FR
           → length (Susp.sres sp) ≡ length ws → length ws ≤ FunP.B (Top.P (chain-inv Fr))
           → length xs ≤ B → 0 < FunP.B (Top.P (chain-inv Fr)) → (inRegsN (length xs) ≡ false → a ≡ false)
           → ∀ b → inRegsN (length xs) ≡ b
           → At image (fpc fs) ((if b then namesToRegs xs else instr-load (s-word (p-slot B)) Input1 ∷ retOut 0 xs) ++ instr-ctrl (c-ret fb) ∷ [])
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
                × CJ.Run (Top.P (chain-inv Fr)) (back sp ws m st) fs′ × Frames (FunP.B (Top.P (chain-inv Fr))) (keepsA (Top.P (chain-inv Fr))) st fs′
                × 1 ≤ chain-ctrls ch
  ret-case xs frm bl e m sp st fs Rn Fr g fq fbq lr lB lxB bpP ka true  q at = joint-ret-reg xs frm bl e m sp st fs Rn Fr g fq fbq lr lB lxB bpP q at
  ret-case xs frm bl e m sp st fs Rn Fr g fq fbq lr lB lxB bpP ka false q at = joint-ret-area xs frm bl e m sp st fs Rn Fr g fq fbq lr lB q (ka q) at

  -- ★★ A RETURN: the results in registers when they fit (D778), else through the caller's buffer
  joint-ret : ∀ xs frm bl e m sp st fs {ws} (Rn : Run (vstate frm bl (ret xs) e m (sp ∷ st)) fs) {a : Bool} (Fr : Frames B a (sp ∷ st) fs)
            → gets e xs ≡ just ws → frm ≡ FR → fb ≡ FR
            → length (Susp.sres sp) ≡ length ws → length ws ≤ FunP.B (Top.P (chain-inv Fr))
            → length xs ≤ B → 0 < FunP.B (Top.P (chain-inv Fr)) → (inRegsN (length xs) ≡ false → a ≡ false)
            → Σ ℕ λ M → Σ FlatState λ fs′ → Σ (FlatSteps image M fs fs′) λ ch
              → stepS VP (vstate frm bl (ret xs) e m (sp ∷ st)) ≡ back sp ws m st
                × CJ.Run (Top.P (chain-inv Fr)) (back sp ws m st) fs′ × Frames (FunP.B (Top.P (chain-inv Fr))) (keepsA (Top.P (chain-inv Fr))) st fs′
                × 1 ≤ chain-ctrls ch
  joint-ret xs frm bl e m sp st fs Rn Fr g fq fbq lr lB lxB bpP ka =
    ret-case xs frm bl e m sp st fs Rn Fr g fq fbq lr lB lxB bpP ka (inRegsN (length xs)) refl (Run.at Rn)
