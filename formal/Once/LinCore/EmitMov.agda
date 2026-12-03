-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.EmitMov — plan 0.159 R4 (g) (D546): ★ `vmov d s`, THE
-- VCODE STEP AGAINST ITS CODE.
--
-- The emission writes a move as no code when the two names share a
-- location (`locN s ≡ᵇ locN d`: the colouring merged them — the walk draws
-- no edge between a move's two names), else one of four copies (register or
-- slot, to register or slot; slot to slot through `Output`). From a related
-- running state with `s`'s colour holding its word, each leaves the VCode
-- memory's relation, `d`'s colour holding that word, every other colour as it
-- was — what `EmitNames.Def.copy-step` asks.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_)
open import Data.List using (List; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Maybe
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
import Data.Nat
import Data.Nat.Properties
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (ValueLocation; AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Flat using (Lit)

module Once.LinCore.EmitMov (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode fmt using (module Step; vmov)
import Once.LinCore.VEmit
open import Once.LinCore.EmitFlat {FS} using (runS)
open import Once.LinCore.EmitLit fmt {FS} using (Pub; module Rel; stack-other; stack-same; pub-not-name; slot-apart)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (load-src; reg-guard)
open ExecFinal {FS} using (exec-load-with-value)

-- a register read that gave a word: the register valid, holding it
okval : ∀ {X : Set} b (v x : X) → (if b then just v else nothing) ≡ just x → (b ≡ true) × (v ≡ x)
okval true  v x refl = refl , refl
okval false v x ()

∧-t : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-t refl refl = refl

module MovStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k B : ℕ) (owner : CanonicalName) (fb : ℕ) (col : ℕ → ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  open Once.LinCore.VEmit.Emit fmt ldConst k using (module InFun)
  open InFun owner B fb col using (insC; locN)

  gpN = FrameSemantics.fs-gp FS

  record Post (m : Mem) (fs fs′ : FlatState) (d : ℕ) (x : StoredValue FS) : Set where
    field
      rel    : MemRel B m fs′
      at-d   : rdC fs′ (col d) ≡ just x
      others : ∀ c → c ≢ col d → rdC fs′ c ≡ rdC fs c
      runs   : LocState.halted (floc fs′) ≡ false

  -- the layout at a colour: a register of the target, or a slot inside the reservation
  FitsC : ℕ → FlatState → Set
  FitsC c fs = ((c <ᵇ k) ≡ true → (c <ᵇ gpN) ≡ true)
             × ((c <ᵇ k) ≡ false → (suc (B + c) <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)

  -- two names at one location have one colour
  locN-col : ∀ s d → (locN s ≡ᵇ locN d) ≡ true → col s ≡ col d
  locN-col s d e = go (col s <ᵇ k) refl (col d <ᵇ k) refl
    where
      eqN : ∀ {a b} → (a ≡ᵇ b) ≡ true → a ≡ b
      eqN {a} {b} q = Data.Nat.Properties.≡ᵇ⇒≡ a b (subst Data.Bool.T (sym q) _)
        where import Data.Bool
      L : ℕ → Bool → ℕ
      L n b = if b then col n else k + suc (B + col n)
      lt : ∀ {a} → (a <ᵇ k) ≡ true → a < k
      lt {a} q = Data.Nat.Properties.<ᵇ⇒< a k (subst Data.Bool.T (sym q) _)
        where import Data.Bool
      no-mix : ∀ a b → (a <ᵇ k) ≡ true → a ≢ k + suc (B + b)
      no-mix a b q r = Data.Nat.Properties.<-irrefl refl
                         (Data.Nat.Properties.<-≤-trans (lt q) (subst (k Data.Nat.≤_) (sym r) (Data.Nat.Properties.m≤m+n k _)))
      go : ∀ bs → (col s <ᵇ k) ≡ bs → ∀ bd → (col d <ᵇ k) ≡ bd → col s ≡ col d
      go true  es true  ed = eqN (subst (λ z → z ≡ true) (cong₂ (λ u v → L s u ≡ᵇ L d v) es ed) e)
      go false es false ed = Data.Nat.Properties.+-cancelˡ-≡ B _ _ (Data.Nat.Properties.suc-injective
                               (Data.Nat.Properties.+-cancelˡ-≡ k _ _ (eqN (subst (λ z → z ≡ true) (cong₂ (λ u v → L s u ≡ᵇ L d v) es ed) e))))
      go true  es false ed = ⊥-elim (no-mix (col s) (col d) es (eqN (subst (λ z → z ≡ true) (cong₂ (λ u v → L s u ≡ᵇ L d v) es ed) e)))
      go false es true  ed = ⊥-elim (no-mix (col d) (col s) ed (sym (eqN (subst (λ z → z ≡ true) (cong₂ (λ u v → L s u ≡ᵇ L d v) es ed) e))))

  ----------------------------------------------------------------------
  -- ★★ THE MOVE'S CODE, from a related running state with `s`'s colour holding `x`
  ----------------------------------------------------------------------

  core : ∀ d s x m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col s) fs
       → rdC fs (col s) ≡ just x → Post m fs (runS (insC (vmov d s)) fs) d x
  core d s x m fs R h Fd Fs rs = top (locN s ≡ᵇ locN d) refl
    where
      s₀ = floc fs
      rg = LocState.regs s₀
      al = falloc fs
      cs = col s
      cd = col d
      js = suc (B + cs)
      jd = suc (B + cd)

      rd-regs : ∀ (s′ : LocState FS) rg′ l → readLoc (record s′ { regs = rg′ }) l ≡ readLoc s′ l
      rd-regs s′ rg′ (AtStack f j)  = refl
      rd-regs s′ rg′ (AtDynamic hl) = refl

      rel-keep : ∀ (fs′ : FlatState) → falloc fs′ ≡ al
               → LocState.halted (floc fs′) ≡ LocState.halted s₀ → LocState.faulted (floc fs′) ≡ LocState.faulted s₀
               → LocState.left (floc fs′) ≡ LocState.left s₀ → LocState.ev-log (floc fs′) ≡ LocState.ev-log s₀
               → (∀ l → Pub B (cur al) l → readLoc (floc fs′) l ≡ readLoc s₀ l)
               → MemRel B m fs′
      rel-keep fs′ ea eh ef el eg ep = record
        { al-eq  = trans (MemRel.al-eq R) (sym ea)
        ; hlt-eq = trans (MemRel.hlt-eq R) (sym eh)
        ; flt-eq = trans (MemRel.flt-eq R) (sym ef)
        ; lft-eq = trans (MemRel.lft-eq R) (sym el)
        ; log-eq = trans (MemRel.log-eq R) (sym eg)
        ; pub    = λ l pl → trans (MemRel.pub R l (subst (λ a → Pub B (cur a) l) ea pl)) (sym (ep l (subst (λ a → Pub B (cur a) l) ea pl))) }

      rdC-eq : ∀ (fs′ : FlatState) c′ → falloc fs′ ≡ al
             → reg-ok (LocState.regs (floc fs′)) (Gp c′) ≡ reg-ok rg (Gp c′)
             → readReg (LocState.regs (floc fs′)) (Gp c′) ≡ readReg rg (Gp c′)
             → readLoc (floc fs′) (AtStack (cur al) (suc (B + c′))) ≡ readLoc s₀ (AtStack (cur al) (suc (B + c′)))
             → rdC fs′ c′ ≡ rdC fs c′
      rdC-eq fs′ c′ ea eo er el =
        trans (cong (λ a → if c′ <ᵇ k then (if reg-ok (LocState.regs (floc fs′)) (Gp c′) then just (readReg (LocState.regs (floc fs′)) (Gp c′)) else nothing)
                             else readLoc (floc fs′) (AtStack (cur a) (suc (B + c′)))) ea)
              (cong₃ (λ o r l → if c′ <ᵇ k then (if o then just r else nothing) else l) eo er el)
        where
          cong₃ : ∀ {X Y Z Q : Set} (f : X → Y → Z → Q) {x x′ y y′ z z′} → x ≡ x′ → y ≡ y′ → z ≡ z′ → f x y z ≡ f x′ y′ z′
          cong₃ f refl refl refl = refl

      -- ★ `d` a register: `Gp cd` written
      postGp : ∀ x′ → x′ ≡ x → (cd <ᵇ k) ≡ true → ∀ n → Post m fs (record fs { floc = record s₀ { regs = writeReg rg (Gp cd) x′ } ; fpc = n }) d x
      postGp x′ xe ed n = record
        { rel    = rel-keep fG refl refl refl refl refl (λ l _ → rd-regs s₀ _ l)
        ; at-d   = subst (λ b → (if b then (if reg-ok (writeReg rg (Gp cd) x′) (Gp cd) then just (readReg (writeReg rg (Gp cd) x′) (Gp cd)) else nothing)
                                  else readLoc (record s₀ { regs = writeReg rg (Gp cd) x′ }) (AtStack (cur al) jd)) ≡ just x) (sym ed)
                     (trans (cong (λ b → if b then just (readReg (writeReg rg (Gp cd) x′) (Gp cd)) else nothing) (gp-upd-same cd true (Registers.gp-ok rg)))
                            (cong just (trans (gp-upd-same cd x′ (Registers.gp rg)) xe)))
        ; others = λ c′ ne → rdC-eq fG c′ refl (gp-upd-other cd c′ true (Registers.gp-ok rg) ne) (gp-upd-other cd c′ x′ (Registers.gp rg) ne) refl
        ; runs   = h }
        where
          fG : FlatState
          fG = record fs { floc = record s₀ { regs = writeReg rg (Gp cd) x′ } ; fpc = n }

      -- ★ `d` a slot: slot `jd` written, the registers `rgB` (as `rg` but for `Output`)
      postSl : ∀ rgB → Registers.gp rgB ≡ Registers.gp rg → Registers.gp-ok rgB ≡ Registers.gp-ok rg
             → ∀ x′ → x′ ≡ x → (cd <ᵇ k) ≡ false → ∀ n
             → Post m fs (record fs { floc = writeLocToStack (record s₀ { regs = rgB }) (cur al) jd x′ ; fpc = n }) d x
      postSl rgB eg eo x′ xe ed n = record
        { rel    = rel-keep fS refl refl refl refl refl (λ l pl → trans (pub-write l pl) (rd-regs s₀ rgB l))
        ; at-d   = subst (λ b → (if b then (if reg-ok rgB (Gp cd) then just (readReg rgB (Gp cd)) else nothing)
                                  else readLoc (writeLocToStack sB (cur al) jd x′) (AtStack (cur al) jd)) ≡ just x) (sym ed)
                     (trans (stack-same sB (cur al) jd x′) (cong just xe))
        ; others = λ c′ ne → rdC-eq fS c′ refl (cong (λ f → f c′) eo) (cong (λ f → f c′) eg)
                               (trans (stack-other sB (cur al) jd x′ (cur al) (suc (B + c′)) (slot-apart B cd c′ ne)) (rd-regs s₀ rgB (AtStack (cur al) (suc (B + c′)))))
        ; runs   = h }
        where
          sB = record s₀ { regs = rgB }
          fS : FlatState
          fS = record fs { floc = writeLocToStack sB (cur al) jd x′ ; fpc = n }
          pub-write : ∀ l → Pub B (cur al) l → readLoc (writeLocToStack sB (cur al) jd x′) l ≡ readLoc sB l
          pub-write (AtStack f j′) (_ , lt) = stack-other sB (cur al) jd x′ f j′ (pub-not-name B cd j′ lt)
          pub-write (AtDynamic hl) _        = refl

      -- what `s`'s colour holding `x` says: a valid register holding it, or a slot holding it
      regS : (cs <ᵇ k) ≡ true → (Registers.gp-ok rg cs ≡ true) × (Registers.gp rg cs ≡ x)
      regS es = okval (Registers.gp-ok rg cs) (Registers.gp rg cs) x
                  (subst (λ b → (if b then (if Registers.gp-ok rg cs then just (Registers.gp rg cs) else nothing) else readLoc s₀ (AtStack (cur al) js)) ≡ just x) es rs)

      slotS : (cs <ᵇ k) ≡ false → readLoc s₀ (AtStack (cur al) js) ≡ just x
      slotS es = subst (λ b → (if b then (if Registers.gp-ok rg cs then just (Registers.gp rg cs) else nothing) else readLoc s₀ (AtStack (cur al) js)) ≡ just x) es rs

      RR RS SR SS REST : AbstractTrace
      RR = instr-load (s-reg (Gp cs)) (Gp cd) ∷ []
      RS = instr-store (Gp cs) (p-slot jd) ∷ []
      SR = instr-load (s-word (p-slot js)) (Gp cd) ∷ []
      SS = instr-load (s-word (p-slot js)) Output ∷ store-at-slot jd ∷ []
      REST = if cs <ᵇ k then (if cd <ᵇ k then RR else RS) else (if cd <ᵇ k then SR else SS)

      mid : ∀ bs → (cs <ᵇ k) ≡ bs → ∀ bd → (cd <ᵇ k) ≡ bd → Post m fs (runS (if bs then (if bd then RR else RS) else (if bd then SR else SS)) fs) d x
      mid true es true ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (instr-load (s-reg (Gp cs)) (Gp cd)) fs) d x) (sym h)
          (subst (λ Y → Post m fs (record fs { floc = reg-guard Y s₀ (load-src (s-reg (Gp cs)) (Gp cd) s₀ al) ; fpc = suc (fpc fs) }) d x)
                 (sym (∧-t (∧-t (proj₁ Fs es) (proj₁ (regS es))) (proj₁ Fd ed)))
                 (postGp (Registers.gp rg cs) (proj₂ (regS es)) ed (suc (fpc fs))))
      mid true es false ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (instr-store (Gp cs) (p-slot jd)) fs) d x) (sym h)
          (subst (λ G → Post m fs (straight-at G (instr-store (Gp cs) (p-slot jd)) fs) d x) (sym (proj₂ Fd ed))
            (subst (λ Y → Post m fs (record fs { floc = reg-guard Y s₀ (writeLocToStack s₀ (cur al) jd (Registers.gp rg cs)) ; fpc = suc (fpc fs) }) d x)
                   (sym (∧-t (∧-t (proj₁ Fs es) (proj₁ (regS es))) refl))
                   (postSl rg refl refl (Registers.gp rg cs) (proj₂ (regS es)) ed (suc (fpc fs)))))
      mid false es true ed =
        subst (λ b′ → Post m fs (if b′ then fs else flat-step-straight (instr-load (s-word (p-slot js)) (Gp cd)) fs) d x) (sym h)
          (subst (λ G → Post m fs (straight-at G (instr-load (s-word (p-slot js)) (Gp cd)) fs) d x) (sym (proj₂ Fs es))
            (subst (λ Y → Post m fs (record fs { floc = reg-guard Y s₀ (exec-load-with-value (Gp cd) (readLoc s₀ (AtStack (cur al) js)) s₀) ; fpc = suc (fpc fs) }) d x)
                   (sym (proj₁ Fd ed))
                   (subst (λ mv → Post m fs (record fs { floc = exec-load-with-value (Gp cd) mv s₀ ; fpc = suc (fpc fs) }) d x) (sym (slotS es))
                          (postGp x refl ed (suc (fpc fs))))))
      mid false es false ed =
        subst (λ b′ → Post m fs (if b′ then fs else runS (store-at-slot jd ∷ []) (flat-step-straight (instr-load (s-word (p-slot js)) Output) fs)) d x) (sym h)
          (subst (λ G → Post m fs (runS (store-at-slot jd ∷ []) (straight-at G (instr-load (s-word (p-slot js)) Output) fs)) d x) (sym (proj₂ Fs es))
            (subst (λ mv → Post m fs (runS (store-at-slot jd ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) d x) (sym (slotS es))
              (subst (λ b′ → Post m fs (if b′ then f₁ else flat-step-straight (store-at-slot jd) f₁) d x) (sym h)
                (subst (λ G → Post m fs (straight-at G (store-at-slot jd) f₁) d x) (sym (proj₂ Fd ed))
                   (postSl (writeReg rg Output x) refl refl x refl ed (suc (suc (fpc fs))))))))
        where
          f₁ : FlatState
          f₁ = record fs { floc = record s₀ { regs = writeReg rg Output x } ; fpc = suc (fpc fs) }

      top : ∀ b → (locN s ≡ᵇ locN d) ≡ b → Post m fs (runS (if b then [] else REST) fs) d x
      top true  e = record
        { rel = R
        ; at-d = trans (cong (rdC fs) (sym (locN-col s d e))) rs
        ; others = λ _ _ → refl
        ; runs = h }
      top false e = mid (cs <ᵇ k) refl (cd <ᵇ k) refl

  ----------------------------------------------------------------------
  -- ★★ `vmov d s`: the VCode step against its code, the names kept
  ----------------------------------------------------------------------

  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (stepI; set; Env)
  open import Once.LinCore.EmitNames fmt using (module Def)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; copy-step)
  open import Once.LinCore.VAlloc fmt using (memN)

  vmov-step : ∀ d s (e : Env) m fs {Lin out : List ℕ} {x} → e s ≡ just x → memN s Lin ≡ true
            → MemRel B m fs → LocState.halted (floc fs) ≡ false → FitsC (col d) fs → FitsC (col s) fs
            → NamesAt e fs Lin
            → (∀ n → memN n out ≡ true → n ≢ d → memN n Lin ≡ true)
            → (∀ n → memN n out ≡ true → n ≢ d → n ≢ s → col n ≢ col d)
            → let r = stepI (vmov d s) e m ; fs′ = runS (insC (vmov d s)) fs in
              MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false
  vmov-step d s e m fs {Lin} {out} {x} es sL R h Fd Fs nm live sep =
    subst (λ o → let r = Data.Maybe.maybe′ (λ w → set e d w , m) (e , Step.faultM {FS} {ℕ} Data.Nat._≟_ ldConst m) o in
                 MemRel B (proj₂ r) fs′ × NamesAt (proj₁ r) fs′ out × LocState.halted (floc fs′) ≡ false)
          (sym es)
          (Post.rel P , copy-step {e} {fs} {fs′} {d} {s} {x} {Lin} {out} nm es (Post.at-d P) (Post.others P) live sep , Post.runs P)
    where
      fs′ = runS (insC (vmov d s)) fs
      P = core d s x m fs R h Fd Fs (nm s sL x es)
