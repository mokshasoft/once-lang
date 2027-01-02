-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.RegPass — plan 0.166 (D779): ★ WORDS PASSED IN REGISTERS, against the flat machine.
--
-- A call whose arguments fit passes them in `Gp 0 …` (`namesToRegs`), a return whose results fit returns them
-- there, and the other side moves them into its names (`regsToNames`). Each is the jump's parallel move over
-- fixed pairs (`toRegsP`, `fromRegsP`), checked like a jump's (D649); when the check fails, through the buffer
-- (`toBuf` then `bufPairs`; `regPairs` then `fromBuf`), whose register moves are `movesL` over fixed pairs too,
-- so `ParallelMove.mvSeq` runs every case.
--
-- `toRegs-core`: after `namesToRegs ns`, `Gp j` holds the `j`-th name's word, every colour past them keeps its
-- word. `fromRegs-core`: after `regsToNames rs` from registers holding `ws`, the names are bound (`setsE`), every
-- other live name kept.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _<_; _≤_; _<ᵇ_; _≡ᵇ_)
open import Data.Bool using (Bool; true; false; if_then_else_; _∧_; _∨_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Relation.Unary.All.Properties using (++⁺)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (Dec; yes; no)
import Data.Bool
import Data.Sum
import Data.Nat
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.Label using (EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Machine.Locations using (AtStack; AtDynamic)
open import Once.LinCore.Core.FlatTypes using (Lit)

open import Once.LinCore.VCode.Compile.Slot using (slot; slot-above)
open import Once.LinCore.VCode.Compile.Bounds using (frameless; fr-++ˡ; fr-if)
open import Data.Bool.ListAction using (all)

module Once.LinCore.VCode.Emit.RegPass (fmt : TargetNum) {FS : FrameSemantics} where

open import Once.LinCore.VCode.Syntax fmt using (module Step)
import Once.LinCore.VCode.Compile.Emit
open import Once.LinCore.VCode.Emit.Straight {FS} using (runS; runS-++)
open import Once.LinCore.VCode.Emit.Lit fmt {FS} using (module Rel)
open import Once.LinCore.VCode.Emit.StraightPost fmt {FS} using (module P)
open import Once.LinCore.VCode.Emit.Buffer fmt {FS} using (Holds; module BufStep)
open import Once.LinCore.VCode.Emit.Names fmt using (module Def; module Sets; refl-ᵇ; ≢⇒≡ᵇ; ∨-l; ∧-l; ∧-r; minus-mem; mem-minus)
open import Once.LinCore.VCode.Emit.ParallelMove fmt {FS} using (module PMove)
open import Once.LinCore.VCode.Emit.Jump fmt {FS} using (module JumpStep)
open import Once.LinCore.VCode.Emit.Op fmt {FS} using (module OpStep)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; minusN)
open import Once.LinCore.VCode.Emit.Frames {FS} using (Free; FreeB; NoPtrStore)
open FlatMachine {FS} using (FlatState; module FlatState)
open FlatState using (floc; falloc)
open MemOps {FS} using (readLoc)

private
  tb : ∀ b → Data.Bool.T b → b ≡ true
  tb true _ = refl

  -- `i < j + suc n` from `i < suc j + n`
  lt-suc : ∀ i j n → i < suc j + n → i < j + suc n
  lt-suc i j n lt = subst (i <_) (sym (Data.Nat.Properties.+-suc j n)) lt

  le-suc : ∀ j i → suc j ≤ i → j ≤ i
  le-suc j i le = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n j) le

  lt-head : ∀ j n → j < j + suc n
  lt-head j n = Data.Nat.Properties.m<m+n j (Data.Nat.s≤s Data.Nat.z≤n)

  -- `j + suc n ≤ N` gives `suc j + n ≤ N`
  le-tl : ∀ j n N → j + suc n ≤ N → suc j + n ≤ N
  le-tl j n N le = subst (_≤ N) (Data.Nat.Properties.+-suc j n) le

  -- no `i` with `j ≤ i < j + 0`
  none-in : ∀ j i → j ≤ i → i < j + zero → ⊥
  none-in j i le lt = Data.Nat.Properties.<-irrefl refl (Data.Nat.Properties.≤-<-trans le (subst (i <_) (Data.Nat.Properties.+-identityʳ j) lt))

-- the word register `Gp i` holds (`PMove.rdL` at `lr i`, of no module parameter)
rdG : FlatMachine.FlatState {FS} → ℕ → Maybe (StoredValue FS)
rdG fs i = if reg-ok (LocState.regs (floc fs)) (Gp i) then just (readReg (LocState.regs (floc fs)) (Gp i)) else nothing

-- ★ registers `Gp j …` hold `ws`
RegsHold : FlatMachine.FlatState {FS} → ℕ → List (StoredValue FS) → Set
RegsHold fs j []       = ⊤
RegsHold fs j (w ∷ ws) = rdG fs j ≡ just w × RegsHold fs (suc j) ws

-- of the registers' words alone
regs-hold-pt : ∀ (a b : FlatMachine.FlatState {FS}) → (∀ i → rdG b i ≡ rdG a i) → ∀ j ws → RegsHold a j ws → RegsHold b j ws
regs-hold-pt a b e j []       H       = tt
regs-hold-pt a b e j (w ∷ ws) (h , H) = trans (e j) h , regs-hold-pt a b e (suc j) ws H

-- of the registers alone
regs-hold : ∀ (a b : FlatMachine.FlatState {FS}) → LocState.regs (floc b) ≡ LocState.regs (floc a) → ∀ j ws → RegsHold a j ws → RegsHold b j ws
regs-hold a b e j []       H       = tt
regs-hold a b e j (w ∷ ws) (h , H) =
  trans (cong (λ r → if reg-ok r (Gp j) then just (readReg r (Gp j)) else nothing) e) h , regs-hold a b e (suc j) ws H

-- ★ the forms of the register moves: a property of every load and store holds of each instruction (small, so
-- the image walkers apply it without copying RegStep)
module RegForms (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  open OpStep ldConst k ro B owner fb col us using (LSQ; module LSQ; toBuf-all; fromBuf-all)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (movesL; pmSeq; pmOK)
  open Once.LinCore.VCode.Compile.Emit.Emit.InFun fmt ldConst k ro owner B fb col us
    using (toRegsP; fromRegsP; dropSame; bufPairs; regPairs; namesToRegs; regsToNames; toBuf; fromBuf)
  private
    module PM = PMove ldConst k ro B using (movesL-all)

  toRegs-allg : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ o ns c
              → All Q (if c then movesL (pmSeq (dropSame (toRegsP o ns))) else (toBuf 0 ns ++ movesL (bufPairs o 0 (length ns))))
  toRegs-allg L o ns true  = PM.movesL-all (LSQ.q-ld L) (LSQ.q-st L) (pmSeq (dropSame (toRegsP o ns)))
  toRegs-allg L o ns false = ++⁺ (toBuf-all L 0 ns) (PM.movesL-all (LSQ.q-ld L) (LSQ.q-st L) (bufPairs o 0 (length ns)))

  toRegs-all : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ o ns → All Q (namesToRegs o ns)
  toRegs-all L o ns = toRegs-allg L o ns (pmOK (toRegsP o ns) (pmSeq (dropSame (toRegsP o ns))))

  fromRegs-allg : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ o rs c
                → All Q (if c then movesL (pmSeq (dropSame (fromRegsP o rs))) else (movesL (regPairs o 0 (length rs)) ++ fromBuf 0 rs))
  fromRegs-allg L o rs true  = PM.movesL-all (LSQ.q-ld L) (LSQ.q-st L) (pmSeq (dropSame (fromRegsP o rs)))
  fromRegs-allg L o rs false = ++⁺ (PM.movesL-all (LSQ.q-ld L) (LSQ.q-st L) (regPairs o 0 (length rs))) (fromBuf-all L 0 rs)

  fromRegs-all : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ o rs → All Q (regsToNames o rs)
  fromRegs-all L o rs = fromRegs-allg L o rs (pmOK (fromRegsP o rs) (pmSeq (dropSame (fromRegsP o rs))))

module RegStep (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (B : ℕ) (owner : EntryId) (fb : ℕ) (col : ℕ → ℕ) (us : List ℕ) where
  private
    module RF = RegForms ldConst k ro B owner fb col us using (fromRegs-all; toRegs-all)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Mem)
  open Rel ldConst using (MemRel; cur; module Names)
  open Names k B using (rdC)
  open P ldConst k ro B col using (FitsC)
  open BufStep ldConst k ro B owner fb col us using (Rd; BufW; module BufW; toBuf-core; fits-al)
  open OpStep ldConst k ro B owner fb col us using (LSQ; module LSQ; toBuf-all; fromBuf-all; fromBuf-core)
  open Def {FlatState} {StoredValue FS} rdC col using (NamesAt; keep-step)
  open Sets {FlatState} {StoredValue FS} rdC col using (setsE; sets-step)
  module E = Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (Loc; allM; backL; eqLoc; inMs; isLo; lo; loOK; lr; ls; movesL; pmOK; pmSeq; rdOK; srcOf; stepB; tgtOf; tmpL; module InFun)
  open E using (lr; ls; eqLoc; movesL; pmSeq; pmOK; backL; stepB; tgtOf; srcOf; tmpL; allM; inMs; rdOK; loOK; isLo)
  open E.InFun owner B fb col us using (toRegsP; fromRegsP; dropSame; bufPairs; regPairs; namesToRegs; regsToNames; locOf; toBuf; fromBuf; toSlot; inReg)
  private
    module PM = PMove ldConst k ro B using (AllF; AllT; Defd; FitsL; NL; PostS; allF; allT⊤; back-unw; eqLoc-eq; fitC; locC; locC-inj; locC-nl; locC-notB; locC-tmp; movesL-to; mvSeq; rdC-L; rdL; tgt-notB; module PostS)
  open JumpStep ldConst k ro B owner fb col us using (rd-mem; PVal; bindAll)

  W = StoredValue FS
  gpN = FrameSemantics.fs-gp FS


  -- the check's five facts
  A1 A2 A3 A4 A5 : List (E.Loc × E.Loc) → List (E.Loc × E.Loc) → Bool
  A1 al q = allM (λ m′ → eqLoc (backL q (proj₂ m′)) (proj₁ m′)) al
  A2 al q = allM (λ m′ → eqLoc (proj₂ m′) (tmpL al) ∨ tgtOf (proj₂ m′) al) q
  A3 al q = rdOK (λ y → y) q al
  A4 al q = allM (λ m′ → inMs al (proj₁ m′) ∧ inMs al (proj₂ m′)) q
  A5 al q = allM (loOK (isLo (tmpL al))) q

  c1 : ∀ al q → pmOK al q ≡ true → A1 al q ≡ true
  c1 al q ok = ∧-l (A1 al q) ok

  c2 : ∀ al q → pmOK al q ≡ true → A2 al q ≡ true
  c2 al q ok = ∧-l (A2 al q) (∧-r (A1 al q) ok)

  c3 : ∀ al q → pmOK al q ≡ true → A3 al q ≡ true
  c3 al q ok = ∧-l (A3 al q) (∧-r (A2 al q) (∧-r (A1 al q) ok))

  c4 : ∀ al q → pmOK al q ≡ true → A4 al q ≡ true
  c4 al q ok = ∧-l (A4 al q) (∧-r (A3 al q) (∧-r (A2 al q) (∧-r (A1 al q) ok)))

  c5 : ∀ al q → pmOK al q ≡ true → A5 al q ≡ true
  c5 al q ok = ∧-r (A4 al q) (∧-r (A3 al q) (∧-r (A2 al q) (∧-r (A1 al q) ok)))

  ----------------------------------------------------------------------
  -- the pairs' sources and targets
  ----------------------------------------------------------------------

  -- a location `ls i` / `lr i` with `j ≤ i < j + n`
  InR : ℕ → ℕ → E.Loc → Set
  InR j n z = Σ ℕ λ i → j ≤ i × i < j + n × z ≡ lr i

  InS : ℕ → ℕ → E.Loc → Set
  InS j n z = Σ ℕ λ i → j ≤ i × i < j + n × z ≡ ls i

  inR-tl : ∀ j n z → InR (suc j) n z → InR j (suc n) z
  inR-tl j n z (i , le , lt , e) = i , le-suc j i le , lt-suc i j n lt , e

  inS-tl : ∀ j n z → InS (suc j) n z → InS j (suc n) z
  inS-tl j n z (i , le , lt , e) = i , le-suc j i le , lt-suc i j n lt , e

  -- a name of the list, at its location
  InN : List ℕ → E.Loc → Set
  InN ns z = Σ ℕ λ n → memN n ns ≡ true × z ≡ locOf n

  inN-tl : ∀ n ns z → InN ns z → InN (n ∷ ns) z
  inN-tl n ns z (n′ , m , e) = n′ , ∨-l (n′ ≡ᵇ n) m , e

  srcTR  : ∀ z j ns → srcOf z (toRegsP j ns) ≡ true → InN ns z
  srcTRg : ∀ z j n ns c → eqLoc z (locOf n) ≡ c → c ∨ srcOf z (toRegsP (suc j) ns) ≡ true → InN (n ∷ ns) z
  srcTR z j []       ()
  srcTR z j (n ∷ ns) e = srcTRg z j n ns (eqLoc z (locOf n)) refl e
  srcTRg z j n ns true  q e = n , cong (_∨ memN n ns) (refl-ᵇ n) , PM.eqLoc-eq z (locOf n) q
  srcTRg z j n ns false q e = inN-tl n ns z (srcTR z (suc j) ns e)

  tgtTR  : ∀ z j ns → tgtOf z (toRegsP j ns) ≡ true → InR j (length ns) z
  tgtTRg : ∀ z j ns c → eqLoc z (lr j) ≡ c → c ∨ tgtOf z (toRegsP (suc j) ns) ≡ true → InR j (suc (length ns)) z
  tgtTR z j []       ()
  tgtTR z j (n ∷ ns) e = tgtTRg z j ns (eqLoc z (lr j)) refl e
  tgtTRg z j ns true  q e = j , Data.Nat.Properties.≤-refl , lt-head j (length ns) , PM.eqLoc-eq z (lr j) q
  tgtTRg z j ns false q e = inR-tl j (length ns) z (tgtTR z (suc j) ns e)

  tgtTR-ls : ∀ x j ns → tgtOf (ls x) (toRegsP j ns) ≡ false
  tgtTR-ls x j []       = refl
  tgtTR-ls x j (n ∷ ns) = tgtTR-ls x (suc j) ns

  srcB  : ∀ z o j n → srcOf z (bufPairs o j n) ≡ true → InS j n z
  srcBg : ∀ z o j n c → eqLoc z (ls j) ≡ c → c ∨ srcOf z (bufPairs o (suc j) n) ≡ true → InS j (suc n) z
  srcB z o j zero    ()
  srcB z o j (suc n) e = srcBg z o j n (eqLoc z (ls j)) refl e
  srcBg z o j n true  q e = j , Data.Nat.Properties.≤-refl , lt-head j n , PM.eqLoc-eq z (ls j) q
  srcBg z o j n false q e = inS-tl j n z (srcB z o (suc j) n e)

  ----------------------------------------------------------------------
  -- the fallback's pairs, traced back
  ----------------------------------------------------------------------

  back-buf-ls : ∀ o j n x → backL (bufPairs o j n) (ls x) ≡ ls x
  back-buf-ls o j zero    x = refl
  back-buf-ls o j (suc n) x = cong (stepB (ls j) (lr (o + j))) (back-buf-ls o (suc j) n x)

  -- (D815) a register none of the pairs targets
  back-buf-off : ∀ o j n r → (∀ i → j ≤ i → i < j + n → r ≢ o + i) → backL (bufPairs o j n) (lr r) ≡ lr r
  back-buf-off o j zero    r ne = refl
  back-buf-off o j (suc n) r ne =
    trans (cong (stepB (ls j) (lr (o + j))) (back-buf-off o (suc j) n r (λ i le lt → ne i (le-suc j i le) (lt-suc i j n lt))))
          (cong (λ b → if b then ls j else lr r) (≢⇒≡ᵇ (ne j Data.Nat.Properties.≤-refl (lt-head j n))))

  back-buf-in  : ∀ o j n i → j ≤ i → i < j + n → backL (bufPairs o j n) (lr (o + i)) ≡ ls i
  back-buf-ing : ∀ o j n i → j ≤ i → i < j + suc n → Dec (i ≡ j) → backL (bufPairs o j (suc n)) (lr (o + i)) ≡ ls i
  back-buf-in o j zero    i le lt = ⊥-elim (none-in j i le lt)
  back-buf-in o j (suc n) i le lt = back-buf-ing o j n i le lt (i Data.Nat.≟ j)
  back-buf-ing o j n .j le lt (yes refl) =
    trans (cong (stepB (ls j) (lr (o + j)))
                (back-buf-off o (suc j) n (o + j)
                   (λ i le′ _ e → Data.Nat.Properties.<-irrefl (Data.Nat.Properties.+-cancelˡ-≡ o j i e) le′)))
          (cong (λ b → if b then ls j else lr (o + j)) (refl-ᵇ (o + j)))
  back-buf-ing o j n i le lt (no ne) =
    cong (stepB (ls j) (lr (o + j)))
         (back-buf-in o (suc j) n i (Data.Nat.Properties.≤∧≢⇒< le (λ e → ne (sym e)))
                      (subst (i <_) (Data.Nat.Properties.+-suc j n) lt))

  -- the moves read only buffer slots, which no move writes
  rdOK-buf : ∀ (f : E.Loc → E.Loc) o j n ms → (∀ i → f (ls i) ≡ ls i) → (∀ i → j ≤ i → i < j + n → srcOf (ls i) ms ≡ true)
           → rdOK f (bufPairs o j n) ms ≡ true
  rdOK-buf f o j zero    ms fl sm = refl
  rdOK-buf f o j (suc n) ms fl sm =
    cong₂ _∧_ (trans (cong (λ z → srcOf z ms) (fl j)) (sm j Data.Nat.Properties.≤-refl (lt-head j n)))
              (rdOK-buf (λ y → f (stepB (ls j) (lr (o + j)) y)) o (suc j) n ms fl
                        (λ i le lt → sm i (le-suc j i le) (lt-suc i j n lt)))

  -- neither run of moves goes slot to slot
  loOK-buf : ∀ o j n → allM (loOK true) (bufPairs o j n) ≡ true
  loOK-buf o j zero    = refl
  loOK-buf o j (suc n) = loOK-buf o (suc j) n

  loOK-reg : ∀ o j n → allM (loOK true) (regPairs o j n) ≡ true
  loOK-reg o j zero    = refl
  loOK-reg o j (suc n) = loOK-reg o (suc j) n

  allF-buf : ∀ (a : AllocState {FS}) o j n → (∀ i → j ≤ i → i < j + n → (i <ᵇ AllocState.frame-slots a) ≡ true)
           → (∀ i → j ≤ i → i < j + n → (o + i <ᵇ gpN) ≡ true) → PM.AllF (bufPairs o j n) a
  allF-buf a o j zero    S G = tt
  allF-buf a o j (suc n) S G =
    S j Data.Nat.Properties.≤-refl (lt-head j n) , G j Data.Nat.Properties.≤-refl (lt-head j n)
    , allF-buf a o (suc j) n (λ i le lt → S i (le-suc j i le) (lt-suc i j n lt)) (λ i le lt → G i (le-suc j i le) (lt-suc i j n lt))

  -- a word held at slot `i` of a run of slots
  holds-at : ∀ s fr j ws i → Holds s fr j ws → j ≤ i → i < j + length ws → Σ W λ w → readLoc s (AtStack fr i) ≡ just w
  holds-atg : ∀ s fr j w ws i → Holds s fr j (w ∷ ws) → j ≤ i → i < j + suc (length ws) → Dec (i ≡ j)
            → Σ W λ w′ → readLoc s (AtStack fr i) ≡ just w′
  holds-at s fr j []       i H le lt = ⊥-elim (none-in j i le lt)
  holds-at s fr j (w ∷ ws) i H le lt = holds-atg s fr j w ws i H le lt (i Data.Nat.≟ j)
  holds-atg s fr j w ws .j (h , H) le lt (yes refl) = w , h
  holds-atg s fr j w ws i (h , H) le lt (no ne) =
    holds-at s fr (suc j) ws i H (Data.Nat.Properties.≤∧≢⇒< le (λ e → ne (sym e))) (subst (i <_) (Data.Nat.Properties.+-suc j (length ws)) lt)

  ----------------------------------------------------------------------
  -- ★★ NAMES INTO REGISTERS
  ----------------------------------------------------------------------

  -- (D815) the words passed from `Gp o`
  record ToRegs (m : Mem) (fs fs′ : FlatState) (o : ℕ) (ws : List W) : Set where
    field
      rel   : MemRel B m fs′
      runs  : LocState.halted (floc fs′) ≡ false
      alloc : falloc fs′ ≡ falloc fs
      held  : RegsHold fs′ o ws
      -- (plan 0.159 C12.4) every colour past the words passed: a register or a slot
      slots : ∀ c → o + length ws ≤ c → rdC fs′ c ≡ rdC fs c

  alT qT : ℕ → List ℕ → List (E.Loc × E.Loc)
  alT o ns = toRegsP o ns
  qT o ns = pmSeq (dropSame (toRegsP o ns))

  -- (the checked sequence) each register its name's word
  heldQ : ∀ (fs fs′ : FlatState) q → (∀ y → PM.NL y → PM.rdL fs′ y ≡ PM.rdL fs (backL q y)) → ∀ j ns ws → Rd fs ns ws
        → allM (λ m′ → eqLoc (backL q (proj₂ m′)) (proj₁ m′)) (toRegsP j ns) ≡ true → RegsHold fs′ j ws
  heldQ fs fs′ q val j []       []       r c = tt
  heldQ fs fs′ q val j []       (_ ∷ _)  () c
  heldQ fs fs′ q val j (_ ∷ _)  []       () c
  heldQ fs fs′ q val j (n ∷ ns) (w ∷ ws) (rn , r) c =
    trans (val (lr j) tt)
          (trans (cong (PM.rdL fs) (PM.eqLoc-eq (backL q (lr j)) (locOf n) (∧-l (eqLoc (backL q (lr j)) (locOf n)) c)))
                 (trans (sym (PM.rdC-L fs (col n))) rn))
    , heldQ fs fs′ q val (suc j) ns ws r (∧-r (eqLoc (backL q (lr j)) (locOf n)) c)

  len-rd : ∀ (fs : FlatState) xs vs → Rd fs xs vs → length xs ≡ length vs
  len-rd fs []       []       _       = refl
  len-rd fs []       (_ ∷ _)  ()
  len-rd fs (_ ∷ _)  []       ()
  len-rd fs (x ∷ xs) (v ∷ vs) (_ , q) = cong suc (len-rd fs xs vs q)

  -- a colour past the words passed is no target
  tgt-off : ∀ c o ns → o + length ns ≤ c → tgtOf (PM.locC c) (toRegsP o ns) ≡ false
  tgt-off c o ns le = go (c <ᵇ k)
    where
      reg : ∀ b → tgtOf (lr c) (toRegsP o ns) ≡ b → b ≡ false
      reg false e = refl
      reg true  e = out (tgtTR (lr c) o ns e)
        where
          out : InR o (length ns) (lr c) → true ≡ false
          out (.c , _ , lt , refl) = ⊥-elim (Data.Nat.Properties.<⇒≱ lt le)
      go : ∀ b → tgtOf (if b then lr c else ls (slot k B c)) (toRegsP o ns) ≡ false
      go true  = reg _ refl
      go false = tgtTR-ls (slot k B c) o ns

  -- … and keeps its word: not the breaker
  slotQ : ∀ (fs fs′ : FlatState) o ns q → (∀ y → PM.NL y → PM.rdL fs′ y ≡ PM.rdL fs (backL q y)) → A2 (alT o ns) q ≡ true
        → ∀ c → o + length ns ≤ c → rdC fs′ c ≡ rdC fs c
  slotQ fs fs′ o ns q val a2 c le =
    trans (PM.rdC-L fs′ c)
      (trans (val (PM.locC c) (PM.locC-nl c))
        (trans (cong (PM.rdL fs) (PM.back-unw (alT o ns) q (PM.locC c) a2 (PM.locC-tmp (alT o ns) c) (tgt-off c o ns le)))
               (sym (PM.rdC-L fs c))))

  -- a name's location fits; a register below `n ≤ gpN` fits
  fitN-at : ∀ (a : AllocState {FS}) ns → (∀ n → ((col n <ᵇ k) ≡ true → (col n <ᵇ gpN) ≡ true)
                                              × ((col n <ᵇ k) ≡ false → (slot k B (col n) <ᵇ AllocState.frame-slots a) ≡ true))
          → ∀ z → InN ns z → PM.FitsL z a
  fitN-at a ns F z (n , mn , e) = subst (λ y → PM.FitsL y a) (sym e) (PM.fitC (col n) a (proj₁ (F n)) (proj₂ (F n)))

  fitR-at : ∀ (a : AllocState {FS}) o n → o + n ≤ gpN → ∀ z → InR o n z → PM.FitsL z a
  fitR-at a o n le z (i , _ , lt , e) = subst (λ y → PM.FitsL y a) (sym e) (tb _ (Data.Nat.Properties.<⇒<ᵇ (Data.Nat.Properties.<-≤-trans lt le)))

  -- every location of the checked sequence fits
  -- D813: a pass's pairs end (`toRegsP`) or start (`fromRegsP`) in a register, so its breaker is `Output`: the
  -- checked sequence reaches no slot (a bare function has none)
  tmp-to : ∀ s j ms → tmpL ((s , lr j) ∷ ms) ≡ tmpL ms
  tmp-to (lr _) j ms = refl
  tmp-to (ls _) j ms = refl
  tmp-to E.lo   j ms = refl

  tmpT : ∀ j ns → tmpL (toRegsP j ns) ≡ E.lo
  tmpT j []       = refl
  tmpT j (n ∷ ns) = trans (tmp-to (locOf n) j (toRegsP (suc j) ns)) (tmpT (suc j) ns)

  tmpF : ∀ j rs → tmpL (fromRegsP j rs) ≡ E.lo
  tmpF j []       = refl
  tmpF j (n ∷ rs) = tmpF (suc j) rs

  fitTRg : ∀ (fs : FlatState) o ns → (∀ n → FitsC (col n) fs)
         → o + length ns ≤ k → k ≤ gpN → ∀ z b₁ b₂ b₃ → eqLoc z (tmpL (alT o ns)) ≡ b₁ → srcOf z (alT o ns) ≡ b₂ → tgtOf z (alT o ns) ≡ b₃
         → b₁ ∨ (b₂ ∨ b₃) ≡ true → PM.FitsL z (falloc fs)
  fitTRg fs o ns F lk kg z true  b₂ b₃ e₁ e₂ e₃ c =
    subst (λ y → PM.FitsL y (falloc fs)) (sym (trans (PM.eqLoc-eq z (tmpL (alT o ns)) e₁) (tmpT o ns))) tt
  fitTRg fs o ns F lk kg z false true b₃ e₁ e₂ e₃ c = fitN-at (falloc fs) ns F z (srcTR z o ns e₂)
  fitTRg fs o ns F lk kg z false false true e₁ e₂ e₃ c =
    fitR-at (falloc fs) o (length ns) (Data.Nat.Properties.≤-trans lk kg) z (tgtTR z o ns e₃)
  fitTRg fs o ns F lk kg z false false false e₁ e₂ e₃ ()

  -- each source of the checked sequence holds its name's word
  ddTR-at : ∀ (fs : FlatState) ns ws → Rd fs ns ws → ∀ z → InN ns z → Σ W λ x → PM.rdL fs z ≡ just x
  ddTR-at fs ns ws r z (n , mn , e) =
    proj₁ (rd-mem ns ws n r mn)
    , subst (λ y → PM.rdL fs y ≡ just (proj₁ (rd-mem ns ws n r mn))) (sym e)
            (trans (sym (PM.rdC-L fs (col n))) (proj₂ (rd-mem ns ws n r mn)))

  ddTR : ∀ (fs : FlatState) o ns ws → Rd fs ns ws → PM.Defd (PM.rdL fs) (alT o ns)
  ddTR fs o ns ws r z sz = ddTR-at fs ns ws r z (srcTR z o ns sz)

  toRegs-seqP : ∀ o ns ws m fs → Rd fs ns ws → (ok : pmOK (alT o ns) (qT o ns) ≡ true)
              → PM.PostS m fs (runS (movesL (qT o ns)) fs) (PM.rdL fs) (λ y → backL (qT o ns) y)
              → ToRegs m fs (runS (movesL (qT o ns)) fs) o ws
  toRegs-seqP o ns ws m fs r ok PS = record
    { rel = PM.PostS.rel PS ; runs = PM.PostS.runs PS ; alloc = PM.PostS.alloc PS
    ; held = heldQ fs (runS (movesL (qT o ns)) fs) (qT o ns) (PM.PostS.val PS) o ns ws r (c1 (alT o ns) (qT o ns) ok)
    ; slots = λ c le → slotQ fs (runS (movesL (qT o ns)) fs) o ns (qT o ns) (PM.PostS.val PS) (c2 (alT o ns) (qT o ns) ok) c
                         (subst (λ x → o + x ≤ c) (sym (len-rd fs ns ws r)) le) }

  toRegs-seq : ∀ o ns ws m fs → (R : MemRel B m fs) → (h : LocState.halted (floc fs) ≡ false) → (∀ n → FitsC (col n) fs)
             → o + length ns ≤ k → k ≤ gpN → Rd fs ns ws
             → (ok : pmOK (alT o ns) (qT o ns) ≡ true) → ToRegs m fs (runS (movesL (qT o ns)) fs) o ws
  toRegs-seq o ns ws m fs R h F lk kg r ok =
    toRegs-seqP o ns ws m fs r ok
      (PM.mvSeq (isLo (tmpL (alT o ns))) (qT o ns) (alT o ns) m fs (PM.rdL fs) (λ y → y) R h
         (PM.allF (alT o ns) (qT o ns) (falloc fs)
            (λ z c → fitTRg fs o ns F lk kg z (eqLoc z (tmpL (alT o ns))) (srcOf z (alT o ns)) (tgtOf z (alT o ns)) refl refl refl c)
            (c4 (alT o ns) (qT o ns) ok))
         (λ y _ → refl) (ddTR fs o ns ws r) (c3 (alT o ns) (qT o ns) ok) (c5 (alT o ns) (qT o ns) ok))

  -- (the fallback) the registers from the buffer: slot `j`'s word into `Gp (o + j)`
  heldB : ∀ (fs₁ fs₂ : FlatState) Q o N → (∀ y → PM.NL y → PM.rdL fs₂ y ≡ PM.rdL fs₁ (backL Q y)) → (∀ i → i < N → backL Q (lr (o + i)) ≡ ls i)
        → ∀ j ws → j + length ws ≤ N → Holds (floc fs₁) (cur (falloc fs₁)) j ws → RegsHold fs₂ (o + j) ws
  heldB fs₁ fs₂ Q o N val bk j []       le H = tt
  heldB fs₁ fs₂ Q o N val bk j (w ∷ ws) le (hw , H) =
    trans (val (lr (o + j)) tt) (trans (cong (PM.rdL fs₁) (bk j (Data.Nat.Properties.<-≤-trans (lt-head j (length ws)) le))) hw)
    , subst (λ x → RegsHold fs₂ x ws) (Data.Nat.Properties.+-suc o j) (heldB fs₁ fs₂ Q o N val bk (suc j) ws (le-tl j (length ws) N le) H)

  src-buf  : ∀ o j n i → j ≤ i → i < j + n → srcOf (ls i) (bufPairs o j n) ≡ true
  src-bufg : ∀ o j n i → j ≤ i → i < j + suc n → Dec (i ≡ j) → srcOf (ls i) (bufPairs o j (suc n)) ≡ true
  src-buf o j zero    i le lt = ⊥-elim (none-in j i le lt)
  src-buf o j (suc n) i le lt = src-bufg o j n i le lt (i Data.Nat.≟ j)
  src-bufg o j n .j le lt (yes refl) = cong (_∨ srcOf (ls j) (bufPairs o (suc j) n)) (refl-ᵇ j)
  src-bufg o j n i le lt (no ne) =
    ∨-l (i ≡ᵇ j) (src-buf o (suc j) n i (Data.Nat.Properties.≤∧≢⇒< le (λ e → ne (sym e)))
                          (subst (i <_) (Data.Nat.Properties.+-suc j n) lt))

  -- the run `0 … n-1` lies in the frame and in the registers
  slotF-at : ∀ (a : AllocState {FS}) n → n ≤ B → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots a) ≡ true)
           → ∀ i → 0 ≤ i → i < 0 + n → (i <ᵇ AllocState.frame-slots a) ≡ true
  slotF-at a n lB bf i _ lt = bf i (Data.Nat.Properties.≤-trans lt (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.n≤1+n B)))

  regF-at : ∀ o n → o + n ≤ gpN → ∀ i → 0 ≤ i → i < 0 + n → (o + i <ᵇ gpN) ≡ true
  regF-at o n le i _ lt = tb _ (Data.Nat.Properties.<⇒<ᵇ (Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< o lt) le))

  slotF-al : ∀ (a a′ : AllocState {FS}) n → a′ ≡ a → (∀ i → 0 ≤ i → i < 0 + n → (i <ᵇ AllocState.frame-slots a) ≡ true)
           → ∀ i → 0 ≤ i → i < 0 + n → (i <ᵇ AllocState.frame-slots a′) ≡ true
  slotF-al a a′ n ea S i z lt = subst (λ x → (i <ᵇ AllocState.frame-slots x) ≡ true) (sym ea) (S i z lt)

  ddS-at : ∀ (fs₁ : FlatState) ws n → n ≡ length ws → Holds (floc fs₁) (cur (falloc fs₁)) 0 ws
         → ∀ z → InS 0 n z → Σ W λ x → PM.rdL fs₁ z ≡ just x
  ddS-at fs₁ ws n lw H z (i , le , lt , e) =
    subst (λ y → Σ W λ x → PM.rdL fs₁ y ≡ just x) (sym e) (holds-at (floc fs₁) (cur (falloc fs₁)) 0 ws i H le (subst (i <_) lw lt))

  holds1 : ∀ m fs fs₁ ws → BufW m fs fs₁ 0 ws → Holds (floc fs₁) (cur (falloc fs₁)) 0 ws
  holds1 m fs fs₁ ws BW = subst (λ a → Holds (floc fs₁) (cur a) 0 ws) (sym (BufW.alloc BW)) (BufW.holds BW)

  -- the buffer's register moves keep every colour past the words passed
  buf-off : ∀ c o n → o + n ≤ c → backL (bufPairs o 0 n) (PM.locC c) ≡ PM.locC c
  buf-off c o n le = go (c <ᵇ k)
    where
      go : ∀ b → backL (bufPairs o 0 n) (if b then lr c else ls (slot k B c)) ≡ (if b then lr c else ls (slot k B c))
      go true  = back-buf-off o 0 n c (λ i _ lt e → Data.Nat.Properties.<-irrefl refl
                   (Data.Nat.Properties.<-≤-trans (Data.Nat.Properties.+-monoʳ-< o lt) (subst (o + n ≤_) e le)))
      go false = back-buf-ls o 0 n (slot k B c)

  keepB : ∀ (fs fs₁ fs₂ : FlatState) o n → (∀ y → PM.NL y → PM.rdL fs₂ y ≡ PM.rdL fs₁ (backL (bufPairs o 0 n) y)) → (∀ c → rdC fs₁ c ≡ rdC fs c)
        → ∀ c → o + n ≤ c → rdC fs₂ c ≡ rdC fs c
  keepB fs fs₁ fs₂ o n val oth c le =
    trans (PM.rdC-L fs₂ c)
      (trans (val (PM.locC c) (PM.locC-nl c))
        (trans (cong (PM.rdL fs₁) (buf-off c o n le)) (trans (sym (PM.rdC-L fs₁ c)) (oth c))))

  toRegs-bufP : ∀ o ns ws m fs → length ns ≡ length ws → (BW : BufW m fs (runS (toBuf 0 ns) fs) 0 ws)
              → PM.PostS m (runS (toBuf 0 ns) fs) (runS (movesL (bufPairs o 0 (length ns))) (runS (toBuf 0 ns) fs))
                         (PM.rdL (runS (toBuf 0 ns) fs)) (λ y → backL (bufPairs o 0 (length ns)) y)
              → ToRegs m fs (runS (toBuf 0 ns ++ movesL (bufPairs o 0 (length ns))) fs) o ws
  toRegs-bufP o ns ws m fs lw BW PS =
    subst (λ z → ToRegs m fs z o ws) (sym (runS-++ (toBuf 0 ns) (movesL (bufPairs o 0 (length ns))) fs)) record
      { rel = PM.PostS.rel PS ; runs = PM.PostS.runs PS ; alloc = trans (PM.PostS.alloc PS) (BufW.alloc BW)
      ; held = subst (λ x → RegsHold (runS (movesL (bufPairs o 0 (length ns))) (runS (toBuf 0 ns) fs)) x ws) (Data.Nat.Properties.+-identityʳ o)
                 (heldB (runS (toBuf 0 ns) fs) _ (bufPairs o 0 (length ns)) o (length ns) (PM.PostS.val PS)
                     (λ i lt → back-buf-in o 0 (length ns) i Data.Nat.z≤n lt) 0 ws (Data.Nat.Properties.≤-reflexive (sym lw))
                     (holds1 m fs (runS (toBuf 0 ns) fs) ws BW))
      ; slots = λ c le → keepB fs (runS (toBuf 0 ns) fs) _ o (length ns) (PM.PostS.val PS) (BufW.others BW) c (subst (λ x → o + x ≤ c) (sym lw) le) }

  toRegs-bufW : ∀ o ns ws m fs → length ns ≤ B → o + length ns ≤ k → k ≤ gpN
              → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
              → length ns ≡ length ws → BufW m fs (runS (toBuf 0 ns) fs) 0 ws
              → ToRegs m fs (runS (toBuf 0 ns ++ movesL (bufPairs o 0 (length ns))) fs) o ws
  toRegs-bufW o ns ws m fs lB lk kg bf lw BW =
    toRegs-bufP o ns ws m fs lw BW
      (PM.mvSeq true (bufPairs o 0 (length ns)) (bufPairs o 0 (length ns)) m (runS (toBuf 0 ns) fs) (PM.rdL (runS (toBuf 0 ns) fs)) (λ y → y)
         (BufW.rel BW) (BufW.runs BW)
         (allF-buf (falloc (runS (toBuf 0 ns) fs)) o 0 (length ns)
            (slotF-al (falloc fs) (falloc (runS (toBuf 0 ns) fs)) (length ns) (BufW.alloc BW) (slotF-at (falloc fs) (length ns) lB bf))
            (regF-at o (length ns) (Data.Nat.Properties.≤-trans lk kg)))
         (λ y _ → refl)
         (λ z sz → ddS-at (runS (toBuf 0 ns) fs) ws (length ns) lw (holds1 m fs (runS (toBuf 0 ns) fs) ws BW) z (srcB z o 0 (length ns) sz))
         (rdOK-buf (λ y → y) o 0 (length ns) (bufPairs o 0 (length ns)) (λ _ → refl) (src-buf o 0 (length ns)))
         (loOK-buf o 0 (length ns)))

  -- D813: the buffer's code reaches the frame (a pass that fails the check has a name, so a slot to write)
  toBuf-fr : ∀ o ns → pmOK (alT o ns) (qT o ns) ≡ false → all frameless (namesToRegs o ns) ≡ false
  toBuf-fr o []       ()
  toBuf-fr o (n ∷ ns) nk =
    subst (λ b → all frameless (if b then movesL (qT o (n ∷ ns)) else (toBuf 0 (n ∷ ns) ++ movesL (bufPairs o 0 (length (n ∷ ns))))) ≡ false) (sym nk)
      (fr-++ˡ (toBuf 0 (n ∷ ns)) _ (fr-++ˡ (toSlot n 0) (toBuf 1 ns) (fr-if (inReg n) refl refl)))

  toRegs-buf : ∀ o ns ws m fs → (R : MemRel B m fs) → (h : LocState.halted (floc fs) ≡ false) → (∀ n → FitsC (col n) fs)
             → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
             → length ns ≤ B → o + length ns ≤ k → k ≤ gpN → Rd fs ns ws
             → ToRegs m fs (runS (toBuf 0 ns ++ movesL (bufPairs o 0 (length ns))) fs) o ws
  toRegs-buf o ns ws m fs R h F bf lB lk kg r =
    toRegs-bufW o ns ws m fs lB lk kg bf (len-rd fs ns ws r) (toBuf-core 0 ns ws m fs R h F (λ j′ lt → bf j′ (Data.Nat.Properties.<-≤-trans lt (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.n≤1+n B)))) (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.n≤1+n B)) r)

  toRegs-case : ∀ o ns ws m fs → (R : MemRel B m fs) → (h : LocState.halted (floc fs) ≡ false) → (∀ n → FitsC (col n) fs)
              → (pmOK (alT o ns) (qT o ns) ≡ false → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true))
              → length ns ≤ B → o + length ns ≤ k → k ≤ gpN → Rd fs ns ws
              → ∀ c → pmOK (alT o ns) (qT o ns) ≡ c
              → ToRegs m fs (runS (if c then movesL (qT o ns) else (toBuf 0 ns ++ movesL (bufPairs o 0 (length ns)))) fs) o ws
  toRegs-case o ns ws m fs R h F bf lB lk kg r true  ok = toRegs-seq o ns ws m fs R h F lk kg r ok
  toRegs-case o ns ws m fs R h F bf lB lk kg r false nk = toRegs-buf o ns ws m fs R h F (bf nk) lB lk kg r

  -- ★ `namesToRegs o`: `Gp (o + j)` holds the `j`-th name's word, every colour past them kept (D815: `o` is `argBase`
  -- for a call's arguments, 0 for a return's results)
  -- (D813: the buffer only where the code reaches the frame — a bare function's code does not)
  toRegs-core : ∀ o ns ws m fs → MemRel B m fs → LocState.halted (floc fs) ≡ false → (∀ n → FitsC (col n) fs)
              → (all frameless (namesToRegs o ns) ≡ false → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true))
              → length ns ≤ B → o + length ns ≤ k → k ≤ gpN → Rd fs ns ws
              → ToRegs m fs (runS (namesToRegs o ns) fs) o ws
  toRegs-core o ns ws m fs R h F bf lB lk kg r = toRegs-case o ns ws m fs R h F (λ nk → bf (toBuf-fr o ns nk)) lB lk kg r (pmOK (alT o ns) (qT o ns)) refl

  ----------------------------------------------------------------------
  -- ★★ REGISTERS INTO NAMES
  ----------------------------------------------------------------------

  regs-at : ∀ (fs : FlatState) j ws i → RegsHold fs j ws → j ≤ i → i < j + length ws → Σ W λ w → PM.rdL fs (lr i) ≡ just w
  regs-atg : ∀ (fs : FlatState) j w ws i → RegsHold fs j (w ∷ ws) → j ≤ i → i < j + suc (length ws) → Dec (i ≡ j)
           → Σ W λ w′ → PM.rdL fs (lr i) ≡ just w′
  regs-at fs j []       i H le lt = ⊥-elim (none-in j i le lt)
  regs-at fs j (w ∷ ws) i H le lt = regs-atg fs j w ws i H le lt (i Data.Nat.≟ j)
  regs-atg fs j w ws .j (h , H) le lt (yes refl) = w , h
  regs-atg fs j w ws i (h , H) le lt (no ne) =
    regs-at fs (suc j) ws i H (Data.Nat.Properties.≤∧≢⇒< le (λ e → ne (sym e))) (subst (i <_) (Data.Nat.Properties.+-suc j (length ws)) lt)

  srcFR  : ∀ z j rs → srcOf z (fromRegsP j rs) ≡ true → InR j (length rs) z
  srcFRg : ∀ z j rs c → eqLoc z (lr j) ≡ c → c ∨ srcOf z (fromRegsP (suc j) rs) ≡ true → InR j (suc (length rs)) z
  srcFR z j []       ()
  srcFR z j (r ∷ rs) e = srcFRg z j rs (eqLoc z (lr j)) refl e
  srcFRg z j rs true  q e = j , Data.Nat.Properties.≤-refl , lt-head j (length rs) , PM.eqLoc-eq z (lr j) q
  srcFRg z j rs false q e = inR-tl j (length rs) z (srcFR z (suc j) rs e)

  tgtFR  : ∀ z j rs → tgtOf z (fromRegsP j rs) ≡ true → InN rs z
  tgtFRg : ∀ z j r rs c → eqLoc z (locOf r) ≡ c → c ∨ tgtOf z (fromRegsP (suc j) rs) ≡ true → InN (r ∷ rs) z
  tgtFR z j []       ()
  tgtFR z j (r ∷ rs) e = tgtFRg z j r rs (eqLoc z (locOf r)) refl e
  tgtFRg z j r rs true  q e = r , cong (_∨ memN r rs) (refl-ᵇ r) , PM.eqLoc-eq z (locOf r) q
  tgtFRg z j r rs false q e = inN-tl r rs z (tgtFR z (suc j) rs e)

  srcRg  : ∀ z o j n → srcOf z (regPairs o j n) ≡ true → InR (o + j) n z
  srcRgg : ∀ z o j n c → eqLoc z (lr (o + j)) ≡ c → c ∨ srcOf z (regPairs o (suc j) n) ≡ true → InR (o + j) (suc n) z
  srcRg z o j zero    ()
  srcRg z o j (suc n) e = srcRgg z o j n (eqLoc z (lr (o + j))) refl e
  srcRgg z o j n true  q e = o + j , Data.Nat.Properties.≤-refl , lt-head (o + j) n , PM.eqLoc-eq z (lr (o + j)) q
  srcRgg z o j n false q e = inR-tl (o + j) n z (subst (λ x → InR x n z) (Data.Nat.Properties.+-suc o j) (srcRg z o (suc j) n e))

  src-reg  : ∀ o j n i → j ≤ i → i < j + n → srcOf (lr (o + i)) (regPairs o j n) ≡ true
  src-regg : ∀ o j n i → j ≤ i → i < j + suc n → Dec (i ≡ j) → srcOf (lr (o + i)) (regPairs o j (suc n)) ≡ true
  src-reg o j zero    i le lt = ⊥-elim (none-in j i le lt)
  src-reg o j (suc n) i le lt = src-regg o j n i le lt (i Data.Nat.≟ j)
  src-regg o j n .j le lt (yes refl) = cong (_∨ srcOf (lr (o + j)) (regPairs o (suc j) n)) (refl-ᵇ (o + j))
  src-regg o j n i le lt (no ne) =
    ∨-l ((o + i) ≡ᵇ (o + j)) (src-reg o (suc j) n i (Data.Nat.Properties.≤∧≢⇒< le (λ e → ne (sym e))) (subst (i <_) (Data.Nat.Properties.+-suc j n) lt))

  back-reg-lr : ∀ o j n x → backL (regPairs o j n) (lr x) ≡ lr x
  back-reg-lr o j zero    x = refl
  back-reg-lr o j (suc n) x = cong (stepB (lr (o + j)) (ls j)) (back-reg-lr o (suc j) n x)

  -- a slot outside the run: the fallback's moves leave it
  out-tl : ∀ j n i → (i < j) Data.Sum.⊎ (j + suc n ≤ i) → (i < suc j) Data.Sum.⊎ (suc j + n ≤ i)
  out-tl j n i (Data.Sum.inj₁ lt) = Data.Sum.inj₁ (Data.Nat.Properties.<-trans lt (Data.Nat.Properties.n<1+n j))
  out-tl j n i (Data.Sum.inj₂ le) = Data.Sum.inj₂ (le-tl j n i le)

  out-ne : ∀ j n i → (i < j) Data.Sum.⊎ (j + suc n ≤ i) → i ≢ j
  out-ne j n i (Data.Sum.inj₁ lt) = Data.Nat.Properties.<⇒≢ lt
  out-ne j n i (Data.Sum.inj₂ le) e = Data.Nat.Properties.<-irrefl (sym e) (Data.Nat.Properties.<-≤-trans (lt-head j n) le)

  back-reg-out : ∀ o j n i → (i < j) Data.Sum.⊎ (j + n ≤ i) → backL (regPairs o j n) (ls i) ≡ ls i
  back-reg-out o j zero    i q = refl
  back-reg-out o j (suc n) i q =
    trans (cong (stepB (lr (o + j)) (ls j)) (back-reg-out o (suc j) n i (out-tl j n i q)))
          (cong (λ b → if b then lr (o + j) else ls i) (≢⇒≡ᵇ (out-ne j n i q)))

  back-reg-in  : ∀ o j n i → j ≤ i → i < j + n → backL (regPairs o j n) (ls i) ≡ lr (o + i)
  back-reg-ing : ∀ o j n i → j ≤ i → i < j + suc n → Dec (i ≡ j) → backL (regPairs o j (suc n)) (ls i) ≡ lr (o + i)
  back-reg-in o j zero    i le lt = ⊥-elim (none-in j i le lt)
  back-reg-in o j (suc n) i le lt = back-reg-ing o j n i le lt (i Data.Nat.≟ j)
  back-reg-ing o j n .j le lt (yes refl) =
    trans (cong (stepB (lr (o + j)) (ls j)) (back-reg-out o (suc j) n j (Data.Sum.inj₁ (Data.Nat.Properties.n<1+n j))))
          (cong (λ b → if b then lr (o + j) else ls j) (refl-ᵇ j))
  back-reg-ing o j n i le lt (no ne) =
    cong (stepB (lr (o + j)) (ls j))
         (back-reg-in o (suc j) n i (Data.Nat.Properties.≤∧≢⇒< le (λ e → ne (sym e))) (subst (i <_) (Data.Nat.Properties.+-suc j n) lt))

  rdOK-reg : ∀ (f : E.Loc → E.Loc) o j n ms → (∀ i → f (lr i) ≡ lr i) → (∀ i → j ≤ i → i < j + n → srcOf (lr (o + i)) ms ≡ true)
           → rdOK f (regPairs o j n) ms ≡ true
  rdOK-reg f o j zero    ms fl sm = refl
  rdOK-reg f o j (suc n) ms fl sm =
    cong₂ _∧_ (trans (cong (λ z → srcOf z ms) (fl (o + j))) (sm j Data.Nat.Properties.≤-refl (lt-head j n)))
              (rdOK-reg (λ y → f (stepB (lr (o + j)) (ls j) y)) o (suc j) n ms fl (λ i le lt → sm i (le-suc j i le) (lt-suc i j n lt)))

  allF-reg : ∀ (a : AllocState {FS}) o j n → (∀ i → j ≤ i → i < j + n → (i <ᵇ AllocState.frame-slots a) ≡ true)
           → (∀ i → j ≤ i → i < j + n → (o + i <ᵇ gpN) ≡ true) → PM.AllF (regPairs o j n) a
  allF-reg a o j zero    S G = tt
  allF-reg a o j (suc n) S G =
    G j Data.Nat.Properties.≤-refl (lt-head j n) , S j Data.Nat.Properties.≤-refl (lt-head j n)
    , allF-reg a o (suc j) n (λ i le lt → S i (le-suc j i le) (lt-suc i j n lt)) (λ i le lt → G i (le-suc j i le) (lt-suc i j n lt))

  record FromRegs (m : Mem) (fs fs′ : FlatState) (e : ℕ → Maybe W) (rs : List ℕ) (ws : List W) (out : List ℕ) : Set where
    field
      rel   : MemRel B m fs′
      runs  : LocState.halted (floc fs′) ≡ false
      alloc : falloc fs′ ≡ falloc fs
      names : NamesAt (setsE e rs ws) fs′ out

  alF qF : ℕ → List ℕ → List (E.Loc × E.Loc)
  alF o rs = fromRegsP o rs
  qF o rs = pmSeq (dropSame (fromRegsP o rs))

  -- (the checked sequence) each name its register's word
  pvQ : ∀ (fs fs′ : FlatState) q out → (∀ y → PM.NL y → PM.rdL fs′ y ≡ PM.rdL fs (backL q y)) → ∀ j rs ws → RegsHold fs j ws
      → allM (λ m′ → eqLoc (backL q (proj₂ m′)) (proj₁ m′)) (fromRegsP j rs) ≡ true → PVal out fs′ rs ws
  pvQ fs fs′ q out val j []       ws       H c = tt
  pvQ fs fs′ q out val j (r ∷ rs) []       H c = tt
  pvQ fs fs′ q out val j (r ∷ rs) (w ∷ ws) (h , H) c =
    (λ _ → trans (PM.rdC-L fs′ (col r))
             (trans (val (locOf r) (PM.locC-nl (col r)))
               (trans (cong (PM.rdL fs) (PM.eqLoc-eq (backL q (locOf r)) (lr j) (∧-l (eqLoc (backL q (locOf r)) (lr j)) c))) h)))
    , pvQ fs fs′ q out val (suc j) rs ws H (∧-r (eqLoc (backL q (locOf r)) (lr j)) c)

  fitFRg : ∀ (fs : FlatState) o rs → (∀ n → FitsC (col n) fs)
         → o + length rs ≤ k → k ≤ gpN → ∀ z b₁ b₂ b₃ → eqLoc z (tmpL (alF o rs)) ≡ b₁ → srcOf z (alF o rs) ≡ b₂ → tgtOf z (alF o rs) ≡ b₃
         → b₁ ∨ (b₂ ∨ b₃) ≡ true → PM.FitsL z (falloc fs)
  fitFRg fs o rs F lk kg z true  b₂ b₃ e₁ e₂ e₃ c = subst (λ y → PM.FitsL y (falloc fs)) (sym (trans (PM.eqLoc-eq z (tmpL (alF o rs)) e₁) (tmpF o rs))) tt
  fitFRg fs o rs F lk kg z false true b₃ e₁ e₂ e₃ c =
    fitR-at (falloc fs) o (length rs) (Data.Nat.Properties.≤-trans lk kg) z (srcFR z o rs e₂)
  fitFRg fs o rs F lk kg z false false true e₁ e₂ e₃ c = fitN-at (falloc fs) rs F z (tgtFR z o rs e₃)
  fitFRg fs o rs F lk kg z false false false e₁ e₂ e₃ ()

  SepO : List ℕ → List ℕ → Set
  SepO out rs = ∀ n → memN n out ≡ true → memN n rs ≡ false → ∀ d → memN d rs ≡ true → col n ≢ col d

  LiveR : List ℕ → List ℕ → List ℕ → Set
  LiveR out rs Lin = ∀ n → memN n out ≡ true → memN n rs ≡ false → memN n Lin ≡ true

  SepD : List ℕ → Set
  SepD rs = ∀ d d′ → memN d rs ≡ true → memN d′ rs ≡ true → d′ ≢ d → col d′ ≢ col d

  notTgt-by : ∀ rs out n → memN n out ≡ true → memN n rs ≡ false → SepO out rs → InN rs (locOf n) → ⊥
  notTgt-by rs out n mo nr sepO (d , md , e) = sepO n mo nr d md (PM.locC-inj (col n) (col d) e)

  -- a live name not among the results: of another colour, so no target
  notTgtF : ∀ o rs out n → memN n out ≡ true → memN n rs ≡ false → SepO out rs
          → ∀ b → tgtOf (locOf n) (alF o rs) ≡ b → tgtOf (locOf n) (alF o rs) ≡ false
  notTgtF o rs out n mo nr sepO false t = t
  notTgtF o rs out n mo nr sepO true  t = ⊥-elim (notTgt-by rs out n mo nr sepO (tgtFR (locOf n) o rs t))

  ddR-at : ∀ (fs : FlatState) o ws n → n ≡ length ws → RegsHold fs o ws → ∀ z → InR o n z → Σ W λ x → PM.rdL fs z ≡ just x
  ddR-at fs o ws n lw H z (i , le , lt , q) = subst (λ y → Σ W λ x → PM.rdL fs y ≡ just x) (sym q) (regs-at fs o ws i H le (subst (λ x → i < o + x) lw lt))

  -- a live name not among the results keeps its word through the checked moves
  nmA-one : ∀ o rs out (fs fs′ : FlatState) (e : ℕ → Maybe W) Lin q → (∀ y → PM.NL y → PM.rdL fs′ y ≡ PM.rdL fs (backL q y)) → A2 (alF o rs) q ≡ true
          → NamesAt e fs Lin → LiveR out rs Lin → SepO out rs
          → ∀ n w → e n ≡ just w → memN n out ≡ true → memN n rs ≡ false → rdC fs′ (col n) ≡ just w
  nmA-one o rs out fs fs′ e Lin q val a2 nm live sepO n w en mo nr =
    trans (PM.rdC-L fs′ (col n))
      (trans (val (locOf n) (PM.locC-nl (col n)))
        (trans (cong (PM.rdL fs) (PM.back-unw (alF o rs) q (locOf n) a2 (PM.locC-tmp (alF o rs) (col n))
                                    (notTgtF o rs out n mo nr sepO (tgtOf (locOf n) (alF o rs)) refl)))
          (trans (sym (PM.rdC-L fs (col n))) (nm n (live n mo nr) w en))))

  nmA-at : ∀ o rs out (fs fs′ : FlatState) (e : ℕ → Maybe W) Lin q → (∀ y → PM.NL y → PM.rdL fs′ y ≡ PM.rdL fs (backL q y)) → A2 (alF o rs) q ≡ true
         → NamesAt e fs Lin → LiveR out rs Lin → SepO out rs → NamesAt e fs′ (minusN out rs)
  nmA-at o rs out fs fs′ e Lin q val a2 nm live sepO n mn w en =
    nmA-one o rs out fs fs′ e Lin q val a2 nm live sepO n w en (proj₁ (minus-mem n out rs mn)) (proj₂ (minus-mem n out rs mn))

  fromRegs-seqP : ∀ o rs ws m fs (e : ℕ → Maybe W) Lin out → length rs ≡ length ws → RegsHold fs o ws → NamesAt e fs Lin
                → LiveR out rs Lin → SepO out rs → (ok : pmOK (alF o rs) (qF o rs) ≡ true)
                → PM.PostS m fs (runS (movesL (qF o rs)) fs) (PM.rdL fs) (λ y → backL (qF o rs) y)
                → FromRegs m fs (runS (movesL (qF o rs)) fs) e rs ws out
  fromRegs-seqP o rs ws m fs e Lin out lw H nm live sepO ok PS = record
    { rel = PM.PostS.rel PS ; runs = PM.PostS.runs PS ; alloc = PM.PostS.alloc PS
    ; names = bindAll out rs ws {e} {runS (movesL (qF o rs)) fs} lw
                (pvQ fs (runS (movesL (qF o rs)) fs) (qF o rs) out (PM.PostS.val PS) o rs ws H (c1 (alF o rs) (qF o rs) ok))
                (nmA-at o rs out fs (runS (movesL (qF o rs)) fs) e Lin (qF o rs) (PM.PostS.val PS) (c2 (alF o rs) (qF o rs) ok) nm live sepO) }

  fromRegs-seq : ∀ o rs ws m fs (e : ℕ → Maybe W) Lin out → (R : MemRel B m fs) → (h : LocState.halted (floc fs) ≡ false)
               → (∀ n → FitsC (col n) fs) → o + length rs ≤ k → k ≤ gpN
               → length rs ≡ length ws → RegsHold fs o ws → NamesAt e fs Lin → LiveR out rs Lin → SepO out rs
               → (ok : pmOK (alF o rs) (qF o rs) ≡ true) → FromRegs m fs (runS (movesL (qF o rs)) fs) e rs ws out
  fromRegs-seq o rs ws m fs e Lin out R h F lk kg lw H nm live sepO ok =
    fromRegs-seqP o rs ws m fs e Lin out lw H nm live sepO ok
      (PM.mvSeq (isLo (tmpL (alF o rs))) (qF o rs) (alF o rs) m fs (PM.rdL fs) (λ y → y) R h
         (PM.allF (alF o rs) (qF o rs) (falloc fs)
            (λ z c → fitFRg fs o rs F lk kg z (eqLoc z (tmpL (alF o rs))) (srcOf z (alF o rs)) (tgtOf z (alF o rs)) refl refl refl c)
            (c4 (alF o rs) (qF o rs) ok))
         (λ y _ → refl) (λ z sz → ddR-at fs o ws (length rs) lw H z (srcFR z o rs sz)) (c3 (alF o rs) (qF o rs) ok) (c5 (alF o rs) (qF o rs) ok))

  -- (the fallback) the registers into the buffer, the buffer into the names
  holdsR : ∀ (fs fs₁ : FlatState) Q o N → (∀ y → PM.NL y → PM.rdL fs₁ y ≡ PM.rdL fs (backL Q y)) → (∀ i → i < N → backL Q (ls i) ≡ lr (o + i))
         → ∀ j ws → j + length ws ≤ N → RegsHold fs (o + j) ws → Holds (floc fs₁) (cur (falloc fs₁)) j ws
  holdsR fs fs₁ Q o N val bk j []       le H = tt
  holdsR fs fs₁ Q o N val bk j (w ∷ ws) le (h , H) =
    trans (val (ls j) tt) (trans (cong (PM.rdL fs) (bk j (Data.Nat.Properties.<-≤-trans (lt-head j (length ws)) le))) h)
    , holdsR fs fs₁ Q o N val bk (suc j) ws (le-tl j (length ws) N le) (subst (λ x → RegsHold fs x ws) (sym (Data.Nat.Properties.+-suc o j)) H)

  keepR-b : ∀ o n c → n ≤ B → ∀ b → backL (regPairs o 0 n) (if b then lr c else ls (slot k B c)) ≡ (if b then lr c else ls (slot k B c))
  keepR-b o n c lB true  = back-reg-lr o 0 n c
  keepR-b o n c lB false = back-reg-out o 0 n (slot k B c)
    (Data.Sum.inj₂ (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n B) (slot-above k B c))))

  -- every colour kept: the fallback's register moves write only the buffer
  keepR : ∀ (fs fs₁ : FlatState) o n → n ≤ B → (∀ y → PM.NL y → PM.rdL fs₁ y ≡ PM.rdL fs (backL (regPairs o 0 n) y)) → ∀ c → rdC fs₁ c ≡ rdC fs c
  keepR fs fs₁ o n lB val c =
    trans (PM.rdC-L fs₁ c) (trans (val (PM.locC c) (PM.locC-nl c)) (trans (cong (PM.rdL fs) (keepR-b o n c lB (c <ᵇ k))) (sym (PM.rdC-L fs c))))

  Fb : ℕ → List ℕ → FlatState → FlatState
  Fb o rs fs = runS (movesL (regPairs o 0 (length rs))) fs

  fromRegs-bufF : ∀ o rs ws m fs (e : ℕ → Maybe W) Lin out → NamesAt e fs Lin → LiveR out rs Lin → SepO out rs → SepD rs
                → (∀ c → rdC (Fb o rs fs) c ≡ rdC fs c) → falloc (Fb o rs fs) ≡ falloc fs
                → Sets.Chain {FlatState} {StoredValue FS} rdC col (Fb o rs fs) rs ws (runS (fromBuf 0 rs) (Fb o rs fs))
                  × MemRel B m (runS (fromBuf 0 rs) (Fb o rs fs))
                  × LocState.halted (floc (runS (fromBuf 0 rs) (Fb o rs fs))) ≡ false × falloc (runS (fromBuf 0 rs) (Fb o rs fs)) ≡ falloc (Fb o rs fs)
                → FromRegs m fs (runS (movesL (regPairs o 0 (length rs)) ++ fromBuf 0 rs) fs) e rs ws out
  fromRegs-bufF o rs ws m fs e Lin out nm live sepO sepD keepC al₁ (ch , R₂ , h₂ , al₂) =
    subst (λ z → FromRegs m fs z e rs ws out) (sym (runS-++ (movesL (regPairs o 0 (length rs))) (fromBuf 0 rs) fs)) record
      { rel = R₂ ; runs = h₂ ; alloc = trans al₂ al₁
      ; names = sets-step rs ws {e} {Fb o rs fs} {runS (fromBuf 0 rs) (Fb o rs fs)} {Lin} {out} ch
                          (keep-step {e} {fs} {Fb o rs fs} {Lin} {Lin} nm keepC (λ _ m′ → m′)) live sepO sepD }

  fromRegs-bufP : ∀ o rs ws m fs (e : ℕ → Maybe W) Lin out → (∀ n → FitsC (col n) fs)
                → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true) → length rs ≤ B
                → length rs ≡ length ws → RegsHold fs o ws → NamesAt e fs Lin → LiveR out rs Lin → SepO out rs → SepD rs
                → PM.PostS m fs (Fb o rs fs) (PM.rdL fs) (λ y → backL (regPairs o 0 (length rs)) y)
                → FromRegs m fs (runS (movesL (regPairs o 0 (length rs)) ++ fromBuf 0 rs) fs) e rs ws out
  fromRegs-bufP o rs ws m fs e Lin out F bf lB lw H nm live sepO sepD PS =
    fromRegs-bufF o rs ws m fs e Lin out nm live sepO sepD (keepR fs (Fb o rs fs) o (length rs) lB (PM.PostS.val PS)) (PM.PostS.alloc PS)
      (fromBuf-core rs ws 0 m (Fb o rs fs) lw (PM.PostS.rel PS) (PM.PostS.runs PS)
         (λ n → fits-al {fs} {Fb o rs fs} (col n) (PM.PostS.alloc PS) (F n))
         (λ j′ lt → subst (λ a → (j′ <ᵇ AllocState.frame-slots a) ≡ true) (sym (PM.PostS.alloc PS))
                       (bf j′ (Data.Nat.Properties.<-≤-trans lt (subst (_≤ suc B) lw (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.n≤1+n B))))))
         (subst (_≤ suc B) lw (Data.Nat.Properties.≤-trans lB (Data.Nat.Properties.n≤1+n B)))
         (holdsR fs (Fb o rs fs) (regPairs o 0 (length rs)) o (length rs) (PM.PostS.val PS)
                 (λ i lt → back-reg-in o 0 (length rs) i Data.Nat.z≤n lt) 0 ws (Data.Nat.Properties.≤-reflexive (sym lw))
                 (subst (λ x → RegsHold fs x ws) (sym (Data.Nat.Properties.+-identityʳ o)) H)))

  -- D813: the buffer's code reaches the frame (a pass that fails the check has a name, so a slot to read)
  fromBuf-fr : ∀ o rs → pmOK (alF o rs) (qF o rs) ≡ false → all frameless (regsToNames o rs) ≡ false
  fromBuf-fr o []       ()
  fromBuf-fr o (n ∷ rs) nk =
    subst (λ b → all frameless (if b then movesL (qF o (n ∷ rs)) else (movesL (regPairs o 0 (length (n ∷ rs))) ++ fromBuf 0 (n ∷ rs))) ≡ false) (sym nk) refl

  fromRegs-buf : ∀ o rs ws m fs (e : ℕ → Maybe W) Lin out → (R : MemRel B m fs) → (h : LocState.halted (floc fs) ≡ false)
               → (∀ n → FitsC (col n) fs) → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true)
               → length rs ≤ B → o + length rs ≤ k → k ≤ gpN
               → length rs ≡ length ws → RegsHold fs o ws → NamesAt e fs Lin → LiveR out rs Lin → SepO out rs → SepD rs
               → FromRegs m fs (runS (movesL (regPairs o 0 (length rs)) ++ fromBuf 0 rs) fs) e rs ws out
  fromRegs-buf o rs ws m fs e Lin out R h F bf lB lk kg lw H nm live sepO sepD =
    fromRegs-bufP o rs ws m fs e Lin out F bf lB lw H nm live sepO sepD
      (PM.mvSeq true (regPairs o 0 (length rs)) (regPairs o 0 (length rs)) m fs (PM.rdL fs) (λ y → y) R h
         (allF-reg (falloc fs) o 0 (length rs) (slotF-at (falloc fs) (length rs) lB bf) (regF-at o (length rs) (Data.Nat.Properties.≤-trans lk kg)))
         (λ y _ → refl) (λ z sz → ddR-at fs o ws (length rs) lw H z (subst (λ x → InR x (length rs) z) (Data.Nat.Properties.+-identityʳ o) (srcRg z o 0 (length rs) sz)))
         (rdOK-reg (λ y → y) o 0 (length rs) (regPairs o 0 (length rs)) (λ _ → refl) (src-reg o 0 (length rs)))
         (loOK-reg o 0 (length rs)))

  fromRegs-case : ∀ o rs ws m fs (e : ℕ → Maybe W) Lin out → (R : MemRel B m fs) → (h : LocState.halted (floc fs) ≡ false)
                → (∀ n → FitsC (col n) fs) → (pmOK (alF o rs) (qF o rs) ≡ false → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true))
                → length rs ≤ B → o + length rs ≤ k → k ≤ gpN
                → length rs ≡ length ws → RegsHold fs o ws → NamesAt e fs Lin
                → (∀ n → memN n out ≡ true → memN n rs ≡ false → memN n Lin ≡ true)
                → (∀ n → memN n out ≡ true → memN n rs ≡ false → ∀ d → memN d rs ≡ true → col n ≢ col d)
                → (∀ d d′ → memN d rs ≡ true → memN d′ rs ≡ true → d′ ≢ d → col d′ ≢ col d)
                → ∀ c → pmOK (alF o rs) (qF o rs) ≡ c
                → FromRegs m fs (runS (if c then movesL (qF o rs) else (movesL (regPairs o 0 (length rs)) ++ fromBuf 0 rs)) fs) e rs ws out
  fromRegs-case o rs ws m fs e Lin out R h F bf lB lk kg lw H nm live sepO sepD true  ok =
    fromRegs-seq o rs ws m fs e Lin out R h F lk kg lw H nm live sepO ok
  fromRegs-case o rs ws m fs e Lin out R h F bf lB lk kg lw H nm live sepO sepD false nk =
    fromRegs-buf o rs ws m fs e Lin out R h F (bf nk) lB lk kg lw H nm live sepO sepD

  -- ★ `regsToNames`: from registers holding `ws`, the names bound, every other live name kept
  fromRegs-core : ∀ o rs ws m fs (e : ℕ → Maybe W) Lin out → MemRel B m fs → LocState.halted (floc fs) ≡ false
                → (∀ n → FitsC (col n) fs) → (all frameless (regsToNames o rs) ≡ false → (∀ j′ → j′ < suc B → (j′ <ᵇ AllocState.frame-slots (falloc fs)) ≡ true))
                → length rs ≤ B → o + length rs ≤ k → k ≤ gpN
                → length rs ≡ length ws → RegsHold fs o ws → NamesAt e fs Lin
                → (∀ n → memN n out ≡ true → memN n rs ≡ false → memN n Lin ≡ true)
                → (∀ n → memN n out ≡ true → memN n rs ≡ false → ∀ d → memN d rs ≡ true → col n ≢ col d)
                → (∀ d d′ → memN d rs ≡ true → memN d′ rs ≡ true → d′ ≢ d → col d′ ≢ col d)
                → FromRegs m fs (runS (regsToNames o rs) fs) e rs ws out
  fromRegs-core o rs ws m fs e Lin out R h F bf lB lk kg lw H nm live sepO sepD =
    fromRegs-case o rs ws m fs e Lin out R h F (λ nk → bf (fromBuf-fr o rs nk)) lB lk kg lw H nm live sepO sepD (pmOK (alF o rs) (qF o rs)) refl

  ----------------------------------------------------------------------
  -- ★ the forms: loads and stores, into the current frame (never its slot `B`)
  ----------------------------------------------------------------------

  toRegs-all : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ o ns → All Q (namesToRegs o ns)
  toRegs-all = RF.toRegs-all

  fromRegs-all : ∀ {Q : AbstractInstr → Set} → LSQ Q → ∀ o rs → All Q (regsToNames o rs)
  fromRegs-all = RF.fromRegs-all

  ----------------------------------------------------------------------
  -- ★ the frames' facts: no store through a pointer; slot `B` written by neither
  ----------------------------------------------------------------------

  movesL-free : ∀ q → All Free (movesL q)
  movesL-free q = PM.movesL-to (λ _ → ⊤) (λ _ _ _ _ → tt) (λ _ _ _ _ _ → tt) q (PM.allT⊤ q)

  toRegs-free : (∀ ns → All Free (toBuf 0 ns)) → ∀ o ns → All Free (namesToRegs o ns)
  toRegs-freeg : (∀ ns → All Free (toBuf 0 ns)) → ∀ o ns c
               → All Free (if c then movesL (qT o ns) else (toBuf 0 ns ++ movesL (bufPairs o 0 (length ns))))
  toRegs-free tb o ns = toRegs-freeg tb o ns (pmOK (alT o ns) (qT o ns))
  toRegs-freeg tb o ns true  = movesL-free (qT o ns)
  toRegs-freeg tb o ns false = ++⁺ (tb ns) (movesL-free (bufPairs o 0 (length ns)))

  fromRegs-free : (∀ rs → All Free (fromBuf 0 rs)) → ∀ o rs → All Free (regsToNames o rs)
  fromRegs-freeg : (∀ rs → All Free (fromBuf 0 rs)) → ∀ o rs c
                 → All Free (if c then movesL (qF o rs) else (movesL (regPairs o 0 (length rs)) ++ fromBuf 0 rs))
  fromRegs-free fb o rs = fromRegs-freeg fb o rs (pmOK (alF o rs) (qF o rs))
  fromRegs-freeg fb o rs true  = movesL-free (qF o rs)
  fromRegs-freeg fb o rs false = ++⁺ (movesL-free (regPairs o 0 (length rs))) (fb rs)

  -- (plan 0.159 arm 2, the top call) stores at slots only
  movesL-nps : ∀ q → All NoPtrStore (movesL q)
  movesL-nps q = PM.movesL-to (λ _ → ⊤) (λ _ _ → tt) (λ _ _ _ → tt) q (PM.allT⊤ q)

  toRegs-nps : ∀ o ns → All NoPtrStore (toBuf 0 ns) → All NoPtrStore (namesToRegs o ns)
  toRegs-npsg : ∀ o ns → All NoPtrStore (toBuf 0 ns) → ∀ c
              → All NoPtrStore (if c then movesL (qT o ns) else (toBuf 0 ns ++ movesL (bufPairs o 0 (length ns))))
  toRegs-nps o ns tb = toRegs-npsg o ns tb (pmOK (alT o ns) (qT o ns))
  toRegs-npsg o ns tb true  = movesL-nps (qT o ns)
  toRegs-npsg o ns tb false = ++⁺ tb (movesL-nps (bufPairs o 0 (length ns)))

  fromRegs-nps : ∀ o rs → All NoPtrStore (fromBuf 0 rs) → All NoPtrStore (regsToNames o rs)
  fromRegs-npsg : ∀ o rs → All NoPtrStore (fromBuf 0 rs) → ∀ c
                → All NoPtrStore (if c then movesL (qF o rs) else (movesL (regPairs o 0 (length rs)) ++ fromBuf 0 rs))
  fromRegs-nps o rs fb = fromRegs-npsg o rs fb (pmOK (alF o rs) (qF o rs))
  fromRegs-npsg o rs fb true  = movesL-nps (qF o rs)
  fromRegs-npsg o rs fb false = ++⁺ (movesL-nps (regPairs o 0 (length rs))) fb

  lsInj : ∀ {i j} → ls i ≡ ls j → i ≡ j
  lsInj refl = refl

  -- the fallback's buffer moves: below `n ≤ B`
  allT-reg : ∀ o j n → j + n ≤ B → PM.AllT (λ d → d ≢ ls B) (regPairs o j n)
  allT-reg o j zero    le = tt
  allT-reg o j (suc n) le =
    (λ e → Data.Nat.Properties.<-irrefl (lsInj e) (Data.Nat.Properties.<-≤-trans (lt-head j n) le))
    , allT-reg o (suc j) n (le-tl j n B le)

  notB-at : ∀ rs z → InN rs z → z ≢ ls B
  notB-at rs z (n , _ , e) e′ = PM.locC-notB (col n) (trans (sym e) e′)

  -- a checked sequence's targets: the results' locations, or the breaker
  tgtF-notB : ∀ o rs → ∀ z → tgtOf z (alF o rs) ≡ true → z ≢ ls B
  tgtF-notB o rs z tz = notB-at rs z (tgtFR z o rs tz)

  freeB-moves : ∀ q → PM.AllT (λ d → d ≢ ls B) q → All (FreeB B) (movesL q)
  freeB-moves q A = PM.movesL-to (λ d → d ≢ ls B) (λ _ _ _ _ → tt) (λ _ j ne _ _ e′ → ne (cong ls e′)) q A

  fromRegs-freeB : 0 < B → ∀ o rs → length rs ≤ B → All (FreeB B) (fromBuf 0 rs) → All (FreeB B) (regsToNames o rs)
  fromRegs-freeBg : 0 < B → ∀ o rs → length rs ≤ B → All (FreeB B) (fromBuf 0 rs) → ∀ c → pmOK (alF o rs) (qF o rs) ≡ c
                  → All (FreeB B) (if c then movesL (qF o rs) else (movesL (regPairs o 0 (length rs)) ++ fromBuf 0 rs))
  fromRegs-freeB bp o rs le fb = fromRegs-freeBg bp o rs le fb (pmOK (alF o rs) (qF o rs)) refl
  fromRegs-freeBg bp o rs le fb true  ok = freeB-moves (qF o rs) (PM.tgt-notB bp (alF o rs) (qF o rs) (c2 (alF o rs) (qF o rs) ok) (tgtF-notB o rs))
  fromRegs-freeBg bp o rs le fb false _  = ++⁺ (freeB-moves (regPairs o 0 (length rs)) (allT-reg o 0 (length rs) le)) fb

  lr≢ls : ∀ {a b} → lr a ≢ ls b
  lr≢ls ()

  -- a checked sequence into the registers: its targets registers, or the breaker
  inR-notB : ∀ j n z → InR j n z → z ≢ ls B
  inR-notB j n z (i , _ , _ , e) e′ = lr≢ls (trans (sym e) e′)

  allT-buf : ∀ o j n → PM.AllT (λ d → d ≢ ls B) (bufPairs o j n)
  allT-buf o j zero    = tt
  allT-buf o j (suc n) = (λ ()) , allT-buf o (suc j) n

  toRegs-freeB : 0 < B → ∀ o ns → All (FreeB B) (toBuf 0 ns) → All (FreeB B) (namesToRegs o ns)
  toRegs-freeBg : 0 < B → ∀ o ns → All (FreeB B) (toBuf 0 ns) → ∀ c → pmOK (alT o ns) (qT o ns) ≡ c
                → All (FreeB B) (if c then movesL (qT o ns) else (toBuf 0 ns ++ movesL (bufPairs o 0 (length ns))))
  toRegs-freeB bp o ns tb = toRegs-freeBg bp o ns tb (pmOK (alT o ns) (qT o ns)) refl
  toRegs-freeBg bp o ns tb true  ok =
    freeB-moves (qT o ns) (PM.tgt-notB bp (alT o ns) (qT o ns) (c2 (alT o ns) (qT o ns) ok) (λ z tz → inR-notB o (length ns) z (tgtTR z o ns tz)))
  toRegs-freeBg bp o ns tb false _  = ++⁺ tb (freeB-moves (bufPairs o 0 (length ns)) (allT-buf o 0 (length ns)))
