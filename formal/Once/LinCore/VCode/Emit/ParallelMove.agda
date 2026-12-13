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

open import Data.Nat using (ℕ; suc; _+_; _<ᵇ_)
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
open import Once.LinCore.VCode.Emit.Names fmt using (refl-ᵇ; ≡ᵇ⇒≡′; ∧-l; ∧-r)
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
  open E using (lr; ls; eqLoc; moveL; movesL; stepB; backL; srcOf; rdOK)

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

  eqLoc-refl : ∀ x → eqLoc x x ≡ true
  eqLoc-refl (lr i) = refl-ᵇ i
  eqLoc-refl (ls j) = refl-ᵇ j

  eqLoc-eq : ∀ x y → eqLoc x y ≡ true → x ≡ y
  eqLoc-eq (lr i) (lr j) e = cong lr (≡ᵇ⇒≡′ e)
  eqLoc-eq (ls i) (ls j) e = cong ls (≡ᵇ⇒≡′ e)
  eqLoc-eq (lr i) (ls j) ()
  eqLoc-eq (ls i) (lr j) ()

  -- two indices told apart by `eqLoc`
  ne-r : ∀ i j → eqLoc (lr i) (lr j) ≡ false → i ≡ j → ⊥
  ne-r i j e refl = t≢f (trans (sym (refl-ᵇ i)) e)

  ne-s : ∀ i j → eqLoc (ls i) (ls j) ≡ false → j ≢ i
  ne-s i j e refl = t≢f (trans (sym (refl-ᵇ i)) e)

  ----------------------------------------------------------------------
  -- ★ what one move leaves
  ----------------------------------------------------------------------

  record PostL (m : Mem) (fs fs′ : FlatState) (d : E.Loc) (x : W) : Set where
    field
      rel    : MemRel B m fs′
      at-d   : rdL fs′ d ≡ just x
      others : ∀ y → eqLoc y d ≡ false → rdL fs′ y ≡ rdL fs y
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
    postGpL : ∀ j x′ x → x′ ≡ x → ∀ n → PostL m fs (record fs { floc = record s₀ { regs = writeReg rg (Gp j) x′ } ; fpc = n }) (lr j) x
    postGpL j x′ x xe n = record
      { rel    = rel-keep fG refl refl refl refl refl (λ l _ → rd-regs s₀ (writeReg rg (Gp j) x′) l)
      ; at-d   = trans (cong (λ b → if b then just (readReg (writeReg rg (Gp j) x′) (Gp j)) else nothing) (gp-upd-same j true (Registers.gp-ok rg)))
                       (cong just (trans (gp-upd-same j x′ (Registers.gp rg)) xe))
      ; others = oth
      ; runs   = h
      ; alloc  = refl }
      where
        fG : FlatState
        fG = record fs { floc = record s₀ { regs = writeReg rg (Gp j) x′ } ; fpc = n }
        oth : ∀ y → eqLoc y (lr j) ≡ false → rdL fG y ≡ rdL fs y
        oth (lr i) ne = cong₂ (λ o r → if o then just r else nothing)
                              (gp-upd-other j i true (Registers.gp-ok rg) (ne-r i j ne)) (gp-upd-other j i x′ (Registers.gp rg) (ne-r i j ne))
        oth (ls j′) ne = rd-regs s₀ (writeReg rg (Gp j) x′) (AtStack (cur al) j′)

    -- ★ slot `j` written, from the registers `rgB` (as `rg` but for `Output`)
    postSlL : ∀ rgB → Registers.gp rgB ≡ Registers.gp rg → Registers.gp-ok rgB ≡ Registers.gp-ok rg
            → ∀ j x′ x → x′ ≡ x → ∀ n
            → PostL m fs (record fs { floc = writeLocToStack (record s₀ { regs = rgB }) (cur al) j x′ ; fpc = n }) (ls j) x
    postSlL rgB eg eo j x′ x xe n = record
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
        oth : ∀ y → eqLoc y (ls j) ≡ false → rdL fS y ≡ rdL fs y
        oth (lr i) ne = cong₂ (λ o r → if o then just r else nothing) (cong (λ f → f i) eo) (cong (λ f → f i) eg)
        oth (ls j′) ne = trans (stack-other sB (cur al) j x′ (cur al) j′ (ne-s j′ j ne)) (rd-regs s₀ rgB (AtStack (cur al) j′))

  ----------------------------------------------------------------------
  -- ★★ ONE MOVE, from a related running state whose source holds `x`
  ----------------------------------------------------------------------

  mv1 : ∀ m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → ∀ s d x
      → FitsL s (falloc fs) → FitsL d (falloc fs) → rdL fs s ≡ just x
      → PostL m fs (runS (moveL (s , d)) fs) d x
  mv1 m fs R h (lr i) (lr j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-load (s-reg (Gp i)) (Gp j)) fs) (lr j) x) (sym h)
      (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (load-src (s-reg (Gp i)) (Gp j) s₀ al) ; fpc = suc (fpc fs) }) (lr j) x)
             (sym (∧-t (∧-t Fs (proj₁ ok)) Fd))
             (postGpL j (Registers.gp rg i) x (proj₂ ok) (suc (fpc fs))))
    where
      open Wr m fs R h
      ok = okval (Registers.gp-ok rg i) (Registers.gp rg i) x rs
  mv1 m fs R h (lr i) (ls j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-store (Gp i) (p-slot j)) fs) (ls j) x) (sym h)
      (subst (λ G → PostL m fs (straight-at G (instr-store (Gp i) (p-slot j)) fs) (ls j) x) (sym Fd)
        (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (writeLocToStack s₀ (cur al) j (Registers.gp rg i)) ; fpc = suc (fpc fs) }) (ls j) x)
               (sym (∧-t (∧-t Fs (proj₁ ok)) refl))
               (postSlL rg refl refl j (Registers.gp rg i) x (proj₂ ok) (suc (fpc fs)))))
    where
      open Wr m fs R h
      ok = okval (Registers.gp-ok rg i) (Registers.gp rg i) x rs
  mv1 m fs R h (ls i) (lr j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else flat-step-straight (instr-load (s-word (p-slot i)) (Gp j)) fs) (lr j) x) (sym h)
      (subst (λ G → PostL m fs (straight-at G (instr-load (s-word (p-slot i)) (Gp j)) fs) (lr j) x) (sym Fs)
        (subst (λ Y → PostL m fs (record fs { floc = reg-guard Y s₀ (exec-load-with-value (Gp j) (readLoc s₀ (AtStack (cur al) i)) s₀) ; fpc = suc (fpc fs) }) (lr j) x)
               (sym Fd)
               (subst (λ mv → PostL m fs (record fs { floc = exec-load-with-value (Gp j) mv s₀ ; fpc = suc (fpc fs) }) (lr j) x) (sym rs)
                      (postGpL j x x refl (suc (fpc fs))))))
    where
      open Wr m fs R h
  mv1 m fs R h (ls i) (ls j) x Fs Fd rs =
    subst (λ b′ → PostL m fs (if b′ then fs else runS (store-at-slot j ∷ []) (flat-step-straight (instr-load (s-word (p-slot i)) Output) fs)) (ls j) x) (sym h)
      (subst (λ G → PostL m fs (runS (store-at-slot j ∷ []) (straight-at G (instr-load (s-word (p-slot i)) Output) fs)) (ls j) x) (sym Fs)
        (subst (λ mv → PostL m fs (runS (store-at-slot j ∷ []) (record fs { floc = exec-load-with-value Output mv s₀ ; fpc = suc (fpc fs) })) (ls j) x) (sym rs)
          (subst (λ b′ → PostL m fs (if b′ then f₁ else flat-step-straight (store-at-slot j) f₁) (ls j) x) (sym h)
            (subst (λ G → PostL m fs (straight-at G (store-at-slot j) f₁) (ls j) x) (sym Fd)
               (postSlL (writeReg rg Output x) refl refl j x x refl (suc (suc (fpc fs))))))))
    where
      open Wr m fs R h
      f₁ : FlatState
      f₁ = record fs { floc = record s₀ { regs = writeReg rg Output x } ; fpc = suc (fpc fs) }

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
      val   : ∀ y → rdL fs′ y ≡ V (g y)

  -- (`f`: the location each held its word at, before the moves already made)
  mvSeq : ∀ q ms m fs (V : E.Loc → Maybe W) (f : E.Loc → E.Loc) → MemRel B m fs → LocState.halted (floc fs) ≡ false
        → AllF q (falloc fs) → (∀ y → rdL fs y ≡ V (f y)) → Defd V ms → rdOK f q ms ≡ true
        → PostS m fs (runS (movesL q) fs) V (λ y → f (backL q y))
  mvSeq []            ms m fs V f R h F I D ok = record { rel = R ; runs = h ; alloc = refl ; val = I }
  mvSeq ((s , d) ∷ q) ms m fs V f R h (Fs , Fd , Fq) I D ok =
    subst (λ z → PostS m fs z V (λ y → f (stepB s d (backL q y)))) (sym (runS-++ (moveL (s , d)) (movesL q) fs))
      (record { rel = PostS.rel IH ; runs = PostS.runs IH ; alloc = trans (PostS.alloc IH) (PostL.alloc P₁) ; val = PostS.val IH })
    where
      Dx = D (f s) (∧-l (srcOf (f s) ms) ok)
      x = proj₁ Dx
      P₁ = mv1 m fs R h s d x Fs Fd (trans (I s) (proj₂ Dx))
      fs₁ = runS (moveL (s , d)) fs
      I₁ : ∀ y → rdL fs₁ y ≡ V (f (stepB s d y))
      I₁ y = by (eqLoc y d) refl
        where
          by : ∀ b → eqLoc y d ≡ b → rdL fs₁ y ≡ V (f (stepB s d y))
          by true  e = trans (subst (λ z → rdL fs₁ z ≡ just x) (sym (eqLoc-eq y d e)) (PostL.at-d P₁))
                             (trans (sym (proj₂ Dx)) (cong (λ b → V (f (if b then s else y))) (sym e)))
          by false e = trans (PostL.others P₁ y e) (trans (I y) (cong (λ b → V (f (if b then s else y))) (sym e)))
      IH = mvSeq q ms m fs₁ V (λ y → f (stepB s d y)) (PostL.rel P₁) (PostL.runs P₁)
                 (subst (AllF q) (sym (PostL.alloc P₁)) Fq) I₁ D (∧-r (srcOf (f s) ms) ok)

  -- the sequence's code: loads and stores
  moveL-all : ∀ {Q : AbstractInstr → Set} → (∀ src r → Q (instr-load src r)) → (∀ r p → Q (instr-store r p)) → ∀ mv → All Q (moveL mv)
  moveL-all L S (lr i , lr j) = L _ _ ∷ []
  moveL-all L S (lr i , ls j) = S _ _ ∷ []
  moveL-all L S (ls i , lr j) = L _ _ ∷ []
  moveL-all L S (ls i , ls j) = L _ _ ∷ S _ _ ∷ []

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

  -- a colour's location: told apart from the breaker, one per colour
  locC-tmp : ∀ c → eqLoc (locC c) E.tmpL ≡ false
  locC-tmp c = go (c <ᵇ k)
    where
      go : ∀ b → eqLoc (if b then lr c else ls (slot k B c)) (ls 0) ≡ false
      go true  = refl
      go false = slot-nz k B c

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
  back-unw : ∀ al q y → E.allM (λ m → eqLoc (proj₂ m) E.tmpL ∨ E.tgtOf (proj₂ m) al) q ≡ true
           → eqLoc y E.tmpL ≡ false → E.tgtOf y al ≡ false → backL q y ≡ y
  back-unw al []            y c et ea = refl
  back-unw al ((s , d) ∷ q) y c et ea =
    trans (cong (stepB s d) (back-unw al q y (∧-r (eqLoc d E.tmpL ∨ E.tgtOf d al) c) et ea)) (go (eqLoc y d) refl)
    where
      go : ∀ b → eqLoc y d ≡ b → stepB s d y ≡ y
      go false e = cong (λ b → if b then s else y) e
      go true  e = ⊥-elim (t≢f (trans (sym (subst (λ z → eqLoc z E.tmpL ∨ E.tgtOf z al ≡ true) (sym (eqLoc-eq y d e))
                                                   (∧-l (eqLoc d E.tmpL ∨ E.tgtOf d al) c)))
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
  tgt-notB : Data.Nat._<_ 0 B → ∀ al q → E.allM (λ m → eqLoc (proj₂ m) E.tmpL ∨ E.tgtOf (proj₂ m) al) q ≡ true
           → (∀ z → E.tgtOf z al ≡ true → z ≢ ls B) → AllT (λ d → d ≢ ls B) q
  tgt-notB bp al []            c T = tt
  tgt-notB bp al ((s , d) ∷ q) c T = go (eqLoc d E.tmpL) refl , tgt-notB bp al q (∧-r (eqLoc d E.tmpL ∨ E.tgtOf d al) c) T
    where
      c₀ = ∧-l (eqLoc d E.tmpL ∨ E.tgtOf d al) c
      go : ∀ b → eqLoc d E.tmpL ≡ b → d ≢ ls B
      go true  e = λ e′ → Data.Nat.Properties.<-irrefl (ls-inj (trans (sym (eqLoc-eq d E.tmpL e)) e′)) bp
      go false e = T d (subst (λ b → b ∨ E.tgtOf d al ≡ true) e c₀)
