-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.ParallelMove (was `EmitPMove`, T4b) — plan 0.159 T3 (D627, D648): a jump's parallel
-- move, location to location, as the checked sequence runs it.
--
-- `rdL`: a location's word (a register `Gp i`, a frame slot `j`); a colour
-- reads its location (`rdC-L`). One move (`mv1`): its target holds the
-- source's word, every other location as it was, the relation kept. The
-- sequence (`mvSeq`): after it each location `y` holds the word the
-- location `backL q y` held before, each read defined (`rdOK`: a word that
-- was at a source of the parallel move, each defined).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Unit using (⊤; tt)
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-inj; slot-past; slot-nz)

module Once.LinCore.VCode.Emit.ParallelMove (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (Pub; module Rel; stack-other; stack-same)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (okval; ∧-t)
open import Once.LinCore.VCode.Emit.Names fmt using (refl-ᵇ; ≡ᵇ⇒≡′; ∧-l; ∧-r; ∨-l)
open FlatMachine {FS} using (FlatState; module FlatState; flat-step-straight; straight-at)
open FlatState using (floc; falloc; fpc)
open MemOps {FS} using (readLoc; writeLocToStack)
open AbstractExec {FS} using (load-src; reg-guard)
open ExecFinal {FS} using (exec-load-with-value)

module PMove (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open Rel ldConst using (MemRel; module MemRel; cur; module Names)
  open Names k B using (rdC)
  module E = Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro
  open E using (lr; ls; lo; isLo; loOK; eqLoc; moveL; movesL; stepB; backL; srcOf; rdOK)

  W = StoredValue FS
  gpN = FrameSemantics.fs-gp FS

  private
    t≢f : true ≡ false → ⊥
    t≢f ()

  ----------------------------------------------------------------------
  -- ★ a location's word; a colour's location
  ----------------------------------------------------------------------

  rdL : FlatState → E.Loc → Maybe W
  rdL fs (lr i) = if reg-ok (LocState.regs (floc fs)) (Gp i) then just (readReg (LocState.regs (floc fs)) (Gp i)) else nothing
  rdL fs (ls j) = readLoc (floc fs) (AtStack (cur (falloc fs)) j)
  rdL fs lo     = if reg-ok (LocState.regs (floc fs)) Output then just (readReg (LocState.regs (floc fs)) Output) else nothing

  locC : ℕ → E.Loc
  locC c = if c <ᵇ k then lr c else ls (slot k B c)

  rdL-if : ∀ fs b i j → rdL fs (if b then lr i else ls j) ≡ (if b then rdL fs (lr i) else rdL fs (ls j))
  rdL-if fs true  i j = refl
  rdL-if fs false i j = refl

  rdC-L : ∀ fs c → rdC fs c ≡ rdL fs (locC c)
  rdC-L fs c = sym (rdL-if fs (c <ᵇ k) c (slot k B c))

  -- a location fits the frame: a register of the target, a slot inside the reservation
  FitsL : E.Loc → AllocState {FS} → Set
  FitsL (lr i) al = (i <ᵇ gpN) ≡ true
  FitsL (ls j) al = (j <ᵇ AllocState.frame-slots al) ≡ true
  FitsL lo     al = ⊤

  -- a name's location: not `Output`
  NL : E.Loc → Set
  NL lo     = ⊥
  NL (lr _) = ⊤
  NL (ls _) = ⊤

  locC-nl : ∀ c → NL (locC c)
  locC-nl c = go (c <ᵇ k)
    where
      go : ∀ b → NL (if b then lr c else ls (slot k B c))
      go true  = tt
      go false = tt

  -- a move from a slot to a slot loses `Output`'s word
  lost : E.Loc → E.Loc → E.Loc → Bool
  lost lo (ls _) (ls _) = true
  {-# CATCHALL #-}
  lost _  _      _      = false

  -- what a sequence follows: every location, or (`false`) every one but `Output`
  trk : Bool → E.Loc → Bool
  trk true  y = true
  trk false y = Data.Bool.not (isLo y)

  nl-trk : ∀ t y → NL y → trk t y ≡ true
  nl-trk true  y      n = refl
  nl-trk false (lr _) n = refl
  nl-trk false (ls _) n = refl
  nl-trk false lo     ()

  trk-src : ∀ t s d → loOK t (s , d) ≡ true → trk t s ≡ true
  trk-src true  s d c = refl
  trk-src false s d c = ∧-l (Data.Bool.not (isLo s)) c

  trk-kept : ∀ t y s d → loOK t (s , d) ≡ true → trk t y ≡ true → lost y s d ≡ false
  trk-kept t     (lr _) s      d      c e = refl
  trk-kept t     (ls _) s      d      c e = refl
  trk-kept false lo     s      d      c ()
  trk-kept true  lo     (lr _) d      c e = refl
  trk-kept true  lo     lo     d      c e = refl
  trk-kept true  lo     (ls _) (lr _) c e = refl
  trk-kept true  lo     (ls _) lo     c e = refl
  trk-kept true  lo     (ls _) (ls _) () e

  eqLoc-refl : ∀ x → eqLoc x x ≡ true
  eqLoc-refl (lr i) = refl-ᵇ i
  eqLoc-refl (ls j) = refl-ᵇ j
  eqLoc-refl lo     = refl

  eqLoc-eq : ∀ x y → eqLoc x y ≡ true → x ≡ y
  eqLoc-eq (lr i) (lr j) e = cong lr (≡ᵇ⇒≡′ e)
  eqLoc-eq (ls i) (ls j) e = cong ls (≡ᵇ⇒≡′ e)
  eqLoc-eq (lr i) (ls j) ()
  eqLoc-eq (ls i) (lr j) ()
  eqLoc-eq lo     lo     e = refl
  eqLoc-eq lo     (lr j) ()
  eqLoc-eq lo     (ls j) ()
  eqLoc-eq (lr i) lo     ()
  eqLoc-eq (ls i) lo     ()

  -- two indices told apart by `eqLoc`
  ne-r : ∀ i j → eqLoc (lr i) (lr j) ≡ false → i ≡ j → ⊥
  ne-r i j e refl = t≢f (trans (sym (refl-ᵇ i)) e)

  ne-s : ∀ i j → eqLoc (ls i) (ls j) ≡ false → j ≢ i
  ne-s i j e refl = t≢f (trans (sym (refl-ᵇ i)) e)

  ----------------------------------------------------------------------
  -- ★ what one move leaves
  ----------------------------------------------------------------------

  record PostL (m : Mem) (fs fs′ : FlatState) (s d : E.Loc) (x : W) : Set where
    field
      rel    : MemRel B m fs′
      at-d   : rdL fs′ d ≡ just x
      others : ∀ y → eqLoc y d ≡ false → lost y s d ≡ false → rdL fs′ y ≡ rdL fs y
      runs   : LocState.halted (floc fs′) ≡ false
      alloc  : falloc fs′ ≡ falloc fs

  -- registers rewritten: memory as it was
  rd-regs : ∀ (s′ : LocState FS) rg′ l → readLoc (record s′ { regs = rg′ }) l ≡ readLoc s′ l
  rd-regs s′ rg′ (AtStack f j)  = refl
  rd-regs s′ rg′ (AtDynamic hl) = refl

  module Wr (m : Mem) (fs : FlatState) (R : MemRel B m fs) (h : LocState.halted (floc fs) ≡ false) where
    s₀ = floc fs
    rg = LocState.regs s₀
    al = falloc fs

    rel-keep : ∀ (fs′ : FlatState) → falloc fs′ ≡ al
             → LocState.halted (floc fs′) ≡ LocState.halted s₀ → LocState.faulted (floc fs′) ≡ LocState.faulted s₀
             → LocState.left (floc fs′) ≡ LocState.left s₀ → LocState.ev-log (floc fs′) ≡ LocState.ev-log s₀
             → (∀ l → Pub l → readLoc (floc fs′) l ≡ readLoc s₀ l)
             → MemRel B m fs′
    rel-keep fs′ ea eh ef el eg ep = record
      { al-eq  = trans (MemRel.al-eq R) (sym ea)
      ; hlt-eq = trans (MemRel.hlt-eq R) (sym eh)
      ; flt-eq = trans (MemRel.flt-eq R) (sym ef)
      ; lft-eq = trans (MemRel.lft-eq R) (sym el)
      ; log-eq = trans (MemRel.log-eq R) (sym eg)
      ; pub    = λ l pl → trans (MemRel.pub R l pl) (sym (ep l pl)) }

    -- ★ register `Gp j` written
    postGpL : ∀ s j x′ x → x′ ≡ x → ∀ n → PostL m fs (record fs { floc = record s₀ { regs = writeReg rg (Gp j) x′ } ; fpc = n }) s (lr j) x
    postGpL s j x′ x xe n = record
      { rel    = rel-keep fG refl refl refl refl refl (λ l _ → rd-regs s₀ (writeReg rg (Gp j) x′) l)
      ; at-d   = trans (cong (λ b → if b then just (readReg (writeReg rg (Gp j) x′) (Gp j)) else nothing) (gp-upd-same j true (Registers.gp-ok rg)))
                       (cong just (trans (gp-upd-same j x′ (Registers.gp rg)) xe))
      ; others = oth
      ; runs   = h
      ; alloc  = refl }
      where
        fG : FlatState
        fG = record fs { floc = record s₀ { regs = writeReg rg (Gp j) x′ } ; fpc = n }
        oth : ∀ y → eqLoc y (lr j) ≡ false → lost y s (lr j) ≡ false → rdL fG y ≡ rdL fs y
        oth lo     ne _ = refl
        oth (lr i) ne _ = cong₂ (λ o r → if o then just r else nothing)
                              (gp-upd-other j i true (Registers.gp-ok rg) (ne-r i j ne)) (gp-upd-other j i x′ (Registers.gp rg) (ne-r i j ne))
        oth (ls j′) ne _ = rd-regs s₀ (writeReg rg (Gp j) x′) (AtStack (cur al) j′)

    -- ★ `Output` written
    postOutL : ∀ s x′ x → x′ ≡ x → ∀ n → PostL m fs (record fs { floc = record s₀ { regs = writeReg rg Output x′ } ; fpc = n }) s lo x
    postOutL s x′ x xe n = record
      { rel    = rel-keep fO refl refl refl refl refl (λ l _ → rd-regs s₀ (writeReg rg Output x′) l)
      ; at-d   = cong just xe
      ; others = oth
      ; runs   = h
      ; alloc  = refl }
      where
        fO : FlatState
        fO = record fs { floc = record s₀ { regs = writeReg rg Output x′ } ; fpc = n }
        oth : ∀ y → eqLoc y lo ≡ false → lost y s lo ≡ false → rdL fO y ≡ rdL fs y
        oth lo      () _
        oth (lr i)  ne _ = refl
        oth (ls j′) ne _ = rd-regs s₀ (writeReg rg Output x′) (AtStack (cur al) j′)

    -- ★ slot `j` written, from the registers `rgB` (as `rg` but for `Output`, where its word is lost)
    postSlL : ∀ rgB → Registers.gp rgB ≡ Registers.gp rg → Registers.gp-ok rgB ≡ Registers.gp-ok rg
            → ∀ s j → (lost lo s (ls j) ≡ false → (reg-ok rgB Output ≡ reg-ok rg Output) × (readReg rgB Output ≡ readReg rg Output))
            → ∀ x′ x → x′ ≡ x → ∀ n
            → PostL m fs (record fs { floc = writeLocToStack (record s₀ { regs = rgB }) (cur al) j x′ ; fpc = n }) s (ls j) x
    postSlL rgB eg eo s j kl x′ x xe n = record
      { rel    = rel-keep fS refl refl refl refl refl (λ l pl → trans (pub-write l pl) (rd-regs s₀ rgB l))
      ; at-d   = trans (stack-same sB (cur al) j x′) (cong just xe)
      ; others = oth
      ; runs   = h
      ; alloc  = refl }
      where
        sB = record s₀ { regs = rgB }
        fS : FlatState
        fS = record fs { floc = writeLocToStack sB (cur al) j x′ ; fpc = n }
        pub-write : ∀ l → Pub l → readLoc (writeLocToStack sB (cur al) j x′) l ≡ readLoc sB l
        pub-write (AtStack f j′) ()
        pub-write (AtDynamic hl) _ = refl
        oth : ∀ y → eqLoc y (ls j) ≡ false → lost y s (ls j) ≡ false → rdL fS y ≡ rdL fs y
        oth lo     ne q = cong₂ (λ o r → if o then just r else nothing) (proj₁ (kl q)) (proj₂ (kl q))
        oth (lr i) ne _ = cong₂ (λ o r → if o then just r else nothing) (cong (λ f → f i) eo) (cong (λ f → f i) eg)
        oth (ls j′) ne _ = trans (stack-other sB (cur al) j x′ (cur al) j′ (ne-s j′ j ne)) (rd-regs s₀ rgB (AtStack (cur al) j′))

  ----------------------------------------------------------------------
  -- ★★ ONE MOVE, from a related running state whose source holds `x`
  ----------------------------------------------------------------------

  mv1 : ∀ m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → ∀ s d x
      → FitsL s (falloc fs) → FitsL d (falloc fs) → rdL fs s ≡ just x
      → PostL m fs (runS (moveL (s , d)) fs) s d x
  mv1 m fs R h (lr i) (lr j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-load (s-reg (Gp i)) (Gp j)) fs) (lr i) (lr j) x) (sym h)
      (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (load-src (s-reg (Gp i)) (Gp j) s₀ al) ; fpc = suc (fpc fs) }) (lr i) (lr j) x)
             (sym (∧-t (∧-t Fs (proj₁ ok)) Fd))
             (postGpL (lr i) j (Registers.gp rg i) x (proj₂ ok) (suc (fpc fs))))
    where
      open Wr m fs R h
      ok = okval (Registers.gp-ok rg i) (Registers.gp rg i) x rs
  mv1 m fs R h (lr i) (ls j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-store (Gp i) (p-slot j)) fs) (lr i) (ls j) x) (sym h)
      (subst (λ G → PostL m fs (straight-at G (instr-store (Gp i) (p-slot j)) fs) (lr i) (ls j) x) (sym Fd)
        (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (writeLocToStack s₀ (cur al) j (Registers.gp rg i)) ; fpc = suc (fpc fs) }) (lr i) (ls j) x)
               (sym (∧-t (∧-t Fs (proj₁ ok)) refl))
               (postSlL rg refl refl (lr i) j (λ _ → refl , refl) (Registers.gp rg i) x (proj₂ ok) (suc (fpc fs)))))
    where
      open Wr m fs R h
      ok = okval (Registers.gp-ok rg i) (Registers.gp rg i) x rs
  mv1 m fs R h (ls i) (lr j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-load (s-word (p-slot i)) (Gp j)) fs) (ls i) (lr j) x) (sym h)
      (subst (λ G → PostL m fs (straight-at G (instr-load (s-word (p-slot i)) (Gp j)) fs) (ls i) (lr j) x) (sym Fs)
        (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (exec-load-with-value (Gp j) (readLoc s₀ (AtStack (cur al) i)) s₀) ; fpc = suc (fpc fs) }) (ls i) (lr j) x)
               (sym Fd)
               (subst (λ mv → PostL m fs (record fs { floc = exec-load-with-value (Gp j) mv s₀ ; fpc = suc (fpc fs) }) (ls i) (lr j) x) (sym rs)
                      (postGpL (ls i) j x x refl (suc (fpc fs))))))
    where
      open Wr m fs R h
  mv1 m fs R h (ls i) (ls j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else runS (store-at-slot j ∷ []) (flat-step-straight (instr-load (s-word (p-slot i)) Output) fs)) (ls i) (ls j) x) (sym h)
      (subst (λ G → PostL m fs (runS (store-at-slot j ∷ []) (straight-at G (instr-load (s-word (p-slot i)) Output) fs)) (ls i) (ls j) x) (sym Fs)
        (subst (λ mv → PostL m fs (runS (store-at-slot j ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) (ls i) (ls j) x) (sym rs)
          (subst (λ b′ → PostL m fs (if b′ then f₁ else flat-step-straight (store-at-slot j) f₁) (ls i) (ls j) x) (sym h)
            (subst (λ G → PostL m fs (straight-at G (store-at-slot j) f₁) (ls i) (ls j) x) (sym Fd)
               (postSlL (writeReg rg Output x) refl refl (ls i) j (λ ()) x x refl (suc (suc (fpc fs))))))))
    where
      open Wr m fs R h
      f₁ : FlatState
      f₁ = record fs { floc = record s₀ { regs = writeReg rg Output x } ; fpc = suc (fpc fs) }
  mv1 m fs R h (lr i) lo x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-load (s-reg (Gp i)) Output) fs) (lr i) lo x) (sym h)
      (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (load-src (s-reg (Gp i)) Output s₀ al) ; fpc = suc (fpc fs) }) (lr i) lo x)
             (sym (∧-t (∧-t Fs (proj₁ ok)) refl))
             (postOutL (lr i) (Registers.gp rg i) x (proj₂ ok) (suc (fpc fs))))
    where
      open Wr m fs R h
      ok = okval (Registers.gp-ok rg i) (Registers.gp rg i) x rs
  mv1 m fs R h (ls i) lo x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-load (s-word (p-slot i)) Output) fs) (ls i) lo x) (sym h)
      (subst (λ G → PostL m fs (straight-at G (instr-load (s-word (p-slot i)) Output) fs) (ls i) lo x) (sym Fs)
        (subst (λ mv → PostL m fs (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) }) (ls i) lo x) (sym rs)
               (postOutL (ls i) x x refl (suc (fpc fs)))))
    where
      open Wr m fs R h
  mv1 m fs R h lo (lr j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-load (s-reg Output) (Gp j)) fs) lo (lr j) x) (sym h)
      (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (load-src (s-reg Output) (Gp j) s₀ al) ; fpc = suc (fpc fs) }) lo (lr j) x)
             (sym (∧-t (proj₁ ok) Fd))
             (postGpL lo j (readReg rg Output) x (proj₂ ok) (suc (fpc fs))))
    where
      open Wr m fs R h
      ok = okval (reg-ok rg Output) (readReg rg Output) x rs
  mv1 m fs R h lo (ls j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (store-at-slot j) fs) lo (ls j) x) (sym h)
      (subst (λ G → PostL m fs (straight-at G (store-at-slot j) fs) lo (ls j) x) (sym Fd)
        (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (writeLocToStack s₀ (cur al) j (readReg rg Output)) ; fpc = suc (fpc fs) }) lo (ls j) x)
               (sym (∧-t (proj₁ ok) refl))
               (postSlL rg refl refl lo j (λ _ → refl , refl) (readReg rg Output) x (proj₂ ok) (suc (fpc fs)))))
    where
      open Wr m fs R h
      ok = okval (reg-ok rg Output) (readReg rg Output) x rs
  mv1 m fs R h lo lo x Fs Fd rs = record { rel = R ; at-d = rs ; others = λ _ _ _ → refl ; runs = h ; alloc = refl }

  ----------------------------------------------------------------------
  -- ★★ THE SEQUENCE
  ----------------------------------------------------------------------

  -- every location of the sequence fits
  AllF : List (E.Loc × E.Loc) → AllocState {FS} → Set
  AllF []            al = Data.Unit.⊤
    where import Data.Unit
  AllF ((s , d) ∷ q) al = FitsL s al × FitsL d al × AllF q al

  -- each source of `ms` holds a word under `V`
  Defd : (E.Loc → Maybe W) → List (E.Loc × E.Loc) → Set
  Defd V ms = ∀ z → srcOf z ms ≡ true → Σ W λ x → V z ≡ just x

  record PostS (m : Mem) (fs fs′ : FlatState) (V : E.Loc → Maybe W) (g : E.Loc → E.Loc) : Set where
    field
      rel   : MemRel B m fs′
      runs  : LocState.halted (floc fs′) ≡ false
      alloc : falloc fs′ ≡ falloc fs
      val   : ∀ y → NL y → rdL fs′ y ≡ V (g y)

  -- (`f`: the location each held its word at, before the moves already made)
  -- (`t`: whether `Output` is followed too, `loOK`)
  mvSeq : ∀ t q ms m fs (V : E.Loc → Maybe W) (f : E.Loc → E.Loc) → MemRel B m fs → LocState.halted (floc fs) ≡ false
        → AllF q (falloc fs) → (∀ y → trk t y ≡ true → rdL fs y ≡ V (f y)) → Defd V ms → rdOK f q ms ≡ true
        → E.allM (loOK t) q ≡ true
        → PostS m fs (runS (movesL q) fs) V (λ y → f (backL q y))
  mvSeq t []            ms m fs V f R h F I D ok lk = record { rel = R ; runs = h ; alloc = refl ; val = λ y n → I y (nl-trk t y n) }
  mvSeq t ((s , d) ∷ q) ms m fs V f R h (Fs , Fd , Fq) I D ok lk =
    subst (λ z → PostS m fs z V (λ y → f (stepB s d (backL q y)))) (sym (runS-++ (moveL (s , d)) (movesL q) fs))
      (record { rel = PostS.rel IH ; runs = PostS.runs IH ; alloc = trans (PostS.alloc IH) (PostL.alloc P₁) ; val = PostS.val IH })
    where
      l₀ = ∧-l (loOK t (s , d)) lk
      Dx = D (f s) (∧-l (srcOf (f s) ms) ok)
      x = proj₁ Dx
      P₁ = mv1 m fs R h s d x Fs Fd (trans (I s (trk-src t s d l₀)) (proj₂ Dx))
      fs₁ = runS (moveL (s , d)) fs
      I₁ : ∀ y → trk t y ≡ true → rdL fs₁ y ≡ V (f (stepB s d y))
      I₁ y ty = by (eqLoc y d) refl
        where
          by : ∀ b → eqLoc y d ≡ b → rdL fs₁ y ≡ V (f (stepB s d y))
          by true  e = trans (subst (λ z → rdL fs₁ z ≡ just x) (sym (eqLoc-eq y d e)) (PostL.at-d P₁))
                             (trans (sym (proj₂ Dx)) (cong (λ b → V (f (if b then s else y))) (sym e)))
          by false e = trans (PostL.others P₁ y e (trk-kept t y s d l₀ ty)) (trans (I y ty) (cong (λ b → V (f (if b then s else y))) (sym e)))
      IH = mvSeq t q ms m fs₁ V (λ y → f (stepB s d y)) (PostL.rel P₁) (PostL.runs P₁)
                 (subst (AllF q) (sym (PostL.alloc P₁)) Fq) I₁ D (∧-r (srcOf (f s) ms) ok) (∧-r (loOK t (s , d)) lk)

  -- the sequence's code: loads and stores
  moveL-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ r p → Q (instr-store r p)) → ∀ mv → All Q (moveL mv)
  moveL-all L S (lr i , lr j) = L _ _ ∷ []
  moveL-all L S (lr i , ls j) = S _ _ ∷ []
  moveL-all L S (ls i , lr j) = L _ _ ∷ []
  moveL-all L S (ls i , ls j) = L _ _ ∷ S _ _ ∷ []
  moveL-all L S (lr i , lo)   = L _ _ ∷ []
  moveL-all L S (ls i , lo)   = L _ _ ∷ []
  moveL-all L S (lo , lr j)   = L _ _ ∷ []
  moveL-all L S (lo , ls j)   = S _ _ ∷ []
  moveL-all L S (lo , lo)     = []

  movesL-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ r p → Q (instr-store r p)) → ∀ q → All Q (movesL q)
  movesL-all L S []       = []
  movesL-all L S (m ∷ q) = ++⁺ (moveL-all L S m) (movesL-all L S q)

  ----------------------------------------------------------------------
  -- ★ the check's facts, location by location
  ----------------------------------------------------------------------

  private
    lr≢ls : ∀ {i j} → lr i ≡ ls j → ⊥
    lr≢ls ()

    lr-inj : ∀ {i j} → lr i ≡ lr j → i ≡ j
    lr-inj refl = refl

    ls-inj : ∀ {i j} → ls i ≡ ls j → i ≡ j
    ls-inj refl = refl

  -- the breaker is `Output` or the buffer's first slot
  data Brk : E.Loc → Set where
    b-out : Brk lo
    b-buf : Brk (ls 0)

  tmpL-brk : ∀ al → Brk (E.tmpL al)
  tmpL-brk []                   = b-out
  tmpL-brk ((lr _ , _)    ∷ ms) = tmpL-brk ms
  tmpL-brk ((lo   , _)    ∷ ms) = tmpL-brk ms
  tmpL-brk ((ls _ , lr _) ∷ ms) = tmpL-brk ms
  tmpL-brk ((ls _ , lo)   ∷ ms) = tmpL-brk ms
  tmpL-brk ((ls i , ls j) ∷ ms) = go (i Data.Nat.≡ᵇ j)
    where
      go : ∀ b → Brk (if b then E.tmpL ms else ls 0)
      go true  = tmpL-brk ms
      go false = b-buf

  -- it fits the frame where the buffer's first slot does
  brk-fits : ∀ al (a : AllocState {FS}) → (0 <ᵇ AllocState.frame-slots a) ≡ true → FitsL (E.tmpL al) a
  brk-fits al a f = go (tmpL-brk al)
    where
      go : ∀ {z} → Brk z → FitsL z a
      go b-out = tt
      go b-buf = f

  -- D812: …or where a slot source does — the first slot is the breaker only beside a pair of slots, and below any
  -- slot (so a function with no slot source needs no frame for it: a bare one has none)
  zero-fits : ∀ i n → (i <ᵇ n) ≡ true → (0 <ᵇ n) ≡ true
  zero-fits i zero    ()
  zero-fits i (suc n) e = refl

  brk-src : ∀ al (a : AllocState {FS}) → (∀ z → srcOf z al ≡ true → FitsL z a) → FitsL (E.tmpL al) a
  brk-src []                   a f = tt
  brk-src ((lr i , d)    ∷ ms) a f = brk-src ms a (λ z s → f z (∨-l (eqLoc z (lr i)) s))
  brk-src ((lo   , d)    ∷ ms) a f = brk-src ms a (λ z s → f z (∨-l (eqLoc z lo) s))
  brk-src ((ls i , lr j) ∷ ms) a f = brk-src ms a (λ z s → f z (∨-l (eqLoc z (ls i)) s))
  brk-src ((ls i , lo)   ∷ ms) a f = brk-src ms a (λ z s → f z (∨-l (eqLoc z (ls i)) s))
  brk-src ((ls i , ls j) ∷ ms) a f = go (i Data.Nat.≡ᵇ j)
    where
      go : ∀ b → FitsL (if b then E.tmpL ms else ls 0) a
      go true  = brk-src ms a (λ z s → f z (∨-l (eqLoc z (ls i)) s))
      go false = zero-fits i (AllocState.frame-slots a) (f (ls i) (cong (_∨ srcOf (ls i) ms) (refl-ᵇ i)))

  -- a colour's location: told apart from the breaker, one per colour
  locC-tmp : ∀ al c → eqLoc (locC c) (E.tmpL al) ≡ false
  locC-tmp al c = go (c <ᵇ k) (tmpL-brk al)
    where
      go : ∀ b {z} → Brk z → eqLoc (if b then lr c else ls (slot k B c)) z ≡ false
      go true  b-out = refl
      go true  b-buf = refl
      go false b-out = refl
      go false b-buf = slot-nz k B c

  locC-inj : ∀ c c′ → locC c ≡ locC c′ → c ≡ c′
  locC-inj c c′ e = go (c <ᵇ k) refl (c′ <ᵇ k) refl
    where
      L : ℕ → Bool → E.Loc
      L x b = if b then lr x else ls (slot k B x)
      e′ : ∀ b b′ → (c <ᵇ k) ≡ b → (c′ <ᵇ k) ≡ b′ → L c b ≡ L c′ b′
      e′ b b′ x y = trans (cong (L c) (sym x)) (trans e (cong (L c′) y))
      go : ∀ b → (c <ᵇ k) ≡ b → ∀ b′ → (c′ <ᵇ k) ≡ b′ → c ≡ c′
      go true  x true  y = lr-inj (e′ true true x y)
      go false x false y = slot-inj k B x y (ls-inj (e′ false false x y))
      go true  x false y = ⊥-elim (lr≢ls (e′ true false x y))
      go false x true  y = ⊥-elim (lr≢ls (sym (e′ false true x y)))

  -- a colour that fits the frame: its location fits
  fitC : ∀ c (a : AllocState {FS}) → ((c <ᵇ k) ≡ true → (c <ᵇ gpN) ≡ true)
       → ((c <ᵇ k) ≡ false → (slot k B c <ᵇ AllocState.frame-slots a) ≡ true) → FitsL (locC c) a
  fitC c a fr fs′ = go (c <ᵇ k) refl
    where
      go : ∀ b → (c <ᵇ k) ≡ b → FitsL (locC c) a
      go true  e = subst (λ b → FitsL (if b then lr c else ls (slot k B c)) a) (sym e) (fr e)
      go false e = subst (λ b → FitsL (if b then lr c else ls (slot k B c)) a) (sym e) (fs′ e)

  -- every location of the sequence one that fits
  allF : ∀ al q (a : AllocState {FS}) → (∀ z → E.inMs al z ≡ true → FitsL z a)
       → E.allM (λ m → E.inMs al (proj₁ m) ∧ E.inMs al (proj₂ m)) q ≡ true → AllF q a
  allF al []            a f c = Data.Unit.tt
    where import Data.Unit
  allF al ((s , d) ∷ q) a f c =
    f s (∧-l (E.inMs al s) c₀) , f d (∧-r (E.inMs al s) c₀) , allF al q a f (∧-r (E.inMs al s ∧ E.inMs al d) c)
    where
      c₀ = ∧-l (E.inMs al s ∧ E.inMs al d) c

  -- a location neither the breaker nor a target: the sequence leaves it
  back-unw : ∀ al q y → E.allM (λ m → eqLoc (proj₂ m) (E.tmpL al) ∨ E.tgtOf (proj₂ m) al) q ≡ true
           → eqLoc y (E.tmpL al) ≡ false → E.tgtOf y al ≡ false → backL q y ≡ y
  back-unw al []            y c et ea = refl
  back-unw al ((s , d) ∷ q) y c et ea =
    trans (cong (stepB s d) (back-unw al q y (∧-r (eqLoc d (E.tmpL al) ∨ E.tgtOf d al) c) et ea)) (go (eqLoc y d) refl)
    where
      go : ∀ b → eqLoc y d ≡ b → stepB s d y ≡ y
      go false e = cong (λ b → if b then s else y) e
      go true  e = ⊥-elim (t≢f (trans (sym (subst (λ z → eqLoc z (E.tmpL al) ∨ E.tgtOf z al ≡ true) (sym (eqLoc-eq y d e))
                                                   (∧-l (eqLoc d (E.tmpL al) ∨ E.tgtOf d al) c)))
                                      (cong₂ _∨_ et ea)))

  ----------------------------------------------------------------------
  -- ★ a move stores only into its target
  ----------------------------------------------------------------------

  AllT : (E.Loc → Set) → List (E.Loc × E.Loc) → Set
  AllT T []            = ⊤
  AllT T ((s , d) ∷ q) = T d × AllT T q

  moveL-to : ∀ {Q : AbstractInstr → Set} (T : E.Loc → Set) → (∀ src r → Q (instr-load src r))
           → (∀ r j → T (ls j) → Q (instr-store r (p-slot j))) → ∀ s d → T d → All Q (moveL (s , d))
  moveL-to T L S (lr i) (lr j) t = L _ _ ∷ []
  moveL-to T L S (lr i) (ls j) t = S _ _ t ∷ []
  moveL-to T L S (ls i) (lr j) t = L _ _ ∷ []
  moveL-to T L S (ls i) (ls j) t = L _ _ ∷ S _ _ t ∷ []
  moveL-to T L S (lr i) lo     t = L _ _ ∷ []
  moveL-to T L S (ls i) lo     t = L _ _ ∷ []
  moveL-to T L S lo     (lr j) t = L _ _ ∷ []
  moveL-to T L S lo     (ls j) t = S _ _ t ∷ []
  moveL-to T L S lo     lo     t = []

  movesL-to : ∀ {Q : AbstractInstr → Set} (T : E.Loc → Set) → (∀ src r → Q (instr-load src r))
            → (∀ r j → T (ls j) → Q (instr-store r (p-slot j))) → ∀ q → AllT T q → All Q (movesL q)
  movesL-to T L S []            _       = []
  movesL-to T L S ((s , d) ∷ q) (t , A) = ++⁺ (moveL-to T L S s d t) (movesL-to T L S q A)

  allT⊤ : ∀ q → AllT (λ _ → ⊤) q
  allT⊤ []            = tt
  allT⊤ ((s , d) ∷ q) = tt , allT⊤ q

  -- a colour's location is not slot `B` (the caller's area address)
  locC-notB : ∀ c → locC c ≢ ls B
  locC-notB c = go (c <ᵇ k)
    where
      go : ∀ b → (if b then lr c else ls (slot k B c)) ≢ ls B
      go true  ()
      go false e = slot-past k B c (Data.Nat.Properties.n<1+n B) (sym (ls-inj e))

  -- the breaker and the targets: not slot `B`
  tgt-notB : Data.Nat._<_ 0 B → ∀ al q → E.allM (λ m → eqLoc (proj₂ m) (E.tmpL al) ∨ E.tgtOf (proj₂ m) al) q ≡ true
           → (∀ z → E.tgtOf z al ≡ true → z ≢ ls B) → AllT (λ d → d ≢ ls B) q
  tgt-notB bp al []            c T = tt
  tgt-notB bp al ((s , d) ∷ q) c T = go (eqLoc d (E.tmpL al)) refl , tgt-notB bp al q (∧-r (eqLoc d (E.tmpL al) ∨ E.tgtOf d al) c) T
    where
      c₀ = ∧-l (eqLoc d (E.tmpL al) ∨ E.tgtOf d al) c
      go : ∀ b → eqLoc d (E.tmpL al) ≡ b → d ≢ ls B
      go true  e = λ e′ → brk (tmpL-brk al) (trans (sym (eqLoc-eq d (E.tmpL al) e)) e′)
        where
          brk : ∀ {z} → Brk z → z ≢ ls B
          brk b-out ()
          brk b-buf e″ = Data.Nat.Properties.<-irrefl (ls-inj e″) bp
      go false e = T d (subst (λ b → b ∨ E.tgtOf d al ≡ true) e c₀)
