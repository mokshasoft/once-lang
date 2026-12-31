-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.DropScratch — what dropping the scratch registers keeps (plan 0.159).
--
-- `SMCore.dropScratch d` clears the validity bits of the scratch registers
-- (Input1, Output) other than `d`, the allocation's contract and the ghost
-- `r-dead d`'s step. It changes no register's word, no general register's
-- bit, and leaves `d`'s bit alone.
------------------------------------------------------------------------

module Once.CCC.Machine.DropScratch where

open import Data.Bool using (Bool; true; false)
open import Data.Nat using (ℕ)
open import Data.Empty using (⊥-elim)
open import Data.Product using (_×_; _,_; Σ)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Relation.Nullary using (¬_; Dec; yes; no)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
  using (Registers; StoredValue; AbstractReg; Input1; Output; Gp; readReg; writeReg; reg-ok; dropScratch; drop-bit
        ; mv-reg; gp-upd-same; gp-upd-other; _≟R_)

-- ★ a word read is the word that was there
drop-read : ∀ {FS : FrameSemantics} d (rg : Registers FS) y → readReg (dropScratch d rg) y ≡ readReg rg y
drop-read Input1 rg Input1 = refl
drop-read Input1 rg Output = refl
drop-read Input1 rg (Gp i) = refl
drop-read Output rg Input1 = refl
drop-read Output rg Output = refl
drop-read Output rg (Gp i) = refl
drop-read (Gp j) rg Input1 = refl
drop-read (Gp j) rg Output = refl
drop-read (Gp j) rg (Gp i) = refl

-- a general register's bit is kept
drop-gp-ok : ∀ {FS : FrameSemantics} d (rg : Registers FS) i → reg-ok (dropScratch d rg) (Gp i) ≡ reg-ok rg (Gp i)
drop-gp-ok Input1 rg i = refl
drop-gp-ok Output rg i = refl
drop-gp-ok (Gp j) rg i = refl

-- the destination's bit is kept
drop-own-ok : ∀ {FS : FrameSemantics} d (rg : Registers FS) → reg-ok (dropScratch d rg) d ≡ reg-ok rg d
drop-own-ok Input1 rg = refl
drop-own-ok Output rg = refl
drop-own-ok (Gp j) rg = refl

------------------------------------------------------------------------
-- ★ After an allocation: `d` holds the block (its bit set), the other scratch
-- registers dropped, the general registers other than `d` as they were. The
-- primitive leaves its registers so, and so do both paths of its inline code,
-- whatever else they did to the scratch registers on the way.
------------------------------------------------------------------------

record After {FS : FrameSemantics} (d : AbstractReg) (v : StoredValue FS) (rg rg′ : Registers FS) : Set where
  field
    a-read : readReg rg′ d ≡ v
    a-ok   : reg-ok rg′ d ≡ true
    a-in1  : ¬ Input1 ≡ d → reg-ok rg′ Input1 ≡ false
    a-out  : ¬ Output ≡ d → reg-ok rg′ Output ≡ false
    a-gp   : ∀ i → ¬ Gp i ≡ d → readReg rg′ (Gp i) ≡ readReg rg (Gp i)
    a-gpok : ∀ i → ¬ Gp i ≡ d → reg-ok rg′ (Gp i) ≡ reg-ok rg (Gp i)

private
  gp≢ : ∀ {i j} → ¬ Gp i ≡ Gp j → ¬ i ≡ j
  gp≢ ne e = ne (cong Gp e)

-- the primitive: drop, then write `d`
after-alloc : ∀ {FS : FrameSemantics} d (v : StoredValue FS) rg → After d v rg (writeReg (dropScratch d rg) d v)
after-alloc Input1 v rg = record { a-read = refl ; a-ok = refl ; a-in1 = λ ne → ⊥-elim (ne refl) ; a-out = λ _ → refl
                                 ; a-gp = λ i _ → refl ; a-gpok = λ i _ → refl }
after-alloc Output v rg = record { a-read = refl ; a-ok = refl ; a-in1 = λ _ → refl ; a-out = λ ne → ⊥-elim (ne refl)
                                 ; a-gp = λ i _ → refl ; a-gpok = λ i _ → refl }
after-alloc (Gp j) v rg = record { a-read = gp-upd-same j v (Registers.gp rg) ; a-ok = gp-upd-same j true (Registers.gp-ok rg)
                                 ; a-in1 = λ _ → refl ; a-out = λ _ → refl
                                 ; a-gp = λ i ne → gp-upd-other j i v (Registers.gp rg) (gp≢ ne)
                                 ; a-gpok = λ i ne → gp-upd-other j i true (Registers.gp-ok rg) (gp≢ ne) }

-- the pop path: d := the block, the ghost drop
after-pop : ∀ {FS : FrameSemantics} d (x : StoredValue FS) rg → After d x rg (dropScratch d (writeReg rg d x))
after-pop Input1 x rg = record { a-read = refl ; a-ok = refl ; a-in1 = λ ne → ⊥-elim (ne refl) ; a-out = λ _ → refl
                               ; a-gp = λ i _ → refl ; a-gpok = λ i _ → refl }
after-pop Output x rg = record { a-read = refl ; a-ok = refl ; a-in1 = λ _ → refl ; a-out = λ ne → ⊥-elim (ne refl)
                               ; a-gp = λ i _ → refl ; a-gpok = λ i _ → refl }
after-pop (Gp j) x rg = record { a-read = gp-upd-same j x (Registers.gp rg) ; a-ok = gp-upd-same j true (Registers.gp-ok rg)
                               ; a-in1 = λ _ → refl ; a-out = λ _ → refl
                               ; a-gp = λ i ne → gp-upd-other j i x (Registers.gp rg) (gp≢ ne)
                               ; a-gpok = λ i ne → gp-upd-other j i true (Registers.gp-ok rg) (gp≢ ne) }

-- a register written: its word, its bit
wr-read : ∀ {FS : FrameSemantics} d (x : StoredValue FS) rg → readReg (writeReg rg d x) d ≡ x
wr-read Input1 x rg = refl
wr-read Output x rg = refl
wr-read (Gp j) x rg = gp-upd-same j x (Registers.gp rg)

wr-ok : ∀ {FS : FrameSemantics} d (x : StoredValue FS) rg → reg-ok (writeReg rg d x) d ≡ true
wr-ok Input1 x rg = refl
wr-ok Output x rg = refl
wr-ok (Gp j) x rg = gp-upd-same j true (Registers.gp-ok rg)

-- …and the general registers off it, as they were
private
  wr-gp : ∀ {FS : FrameSemantics} d (x : StoredValue FS) rg i → ¬ Gp i ≡ d → readReg (writeReg rg d x) (Gp i) ≡ readReg rg (Gp i)
  wr-gp Input1 x rg i ne = refl
  wr-gp Output x rg i ne = refl
  wr-gp (Gp j) x rg i ne = gp-upd-other j i x (Registers.gp rg) (gp≢ ne)

  wr-gpok : ∀ {FS : FrameSemantics} d (x : StoredValue FS) rg i → ¬ Gp i ≡ d → reg-ok (writeReg rg d x) (Gp i) ≡ reg-ok rg (Gp i)
  wr-gpok Input1 x rg i ne = refl
  wr-gpok Output x rg i ne = refl
  wr-gpok (Gp j) x rg i ne = gp-upd-other j i true (Registers.gp-ok rg) (gp≢ ne)

-- the bump path: d := the empty list's head, then the primitive
after-bump : ∀ {FS : FrameSemantics} d (x v : StoredValue FS) rg → After d v rg (writeReg (dropScratch d (writeReg rg d x)) d v)
after-bump d x v rg =
  record { a-read = After.a-read A ; a-ok = After.a-ok A ; a-in1 = After.a-in1 A ; a-out = After.a-out A
         ; a-gp = λ i ne → trans (After.a-gp A i ne) (wr-gp d x rg i ne)
         ; a-gpok = λ i ne → trans (After.a-gpok A i ne) (wr-gpok d x rg i ne) }
  where A = after-alloc d v (writeReg rg d x)

private
  f≢t : ¬ false ≡ true
  f≢t ()

module _ {FS : FrameSemantics} {d} {vA vG : StoredValue FS} {rgA rgG RA RG : Registers FS} (f : StoredValue FS → StoredValue FS)
         (A : After d vA rgA RA) (G : After d vG rgG RG) where

  -- off `d`: a dropped scratch register has no bit; a general register is as it was
  rd-off : (∀ i → ¬ Gp i ≡ d → reg-ok rgA (Gp i) ≡ true → readReg rgG (Gp i) ≡ f (readReg rgA (Gp i)))
         → ∀ r → ¬ r ≡ d → reg-ok RA r ≡ true → readReg RG r ≡ f (readReg RA r)
  rd-off gv Input1 ne t = ⊥-elim (f≢t (trans (sym (After.a-in1 A ne)) t))
  rd-off gv Output ne t = ⊥-elim (f≢t (trans (sym (After.a-out A ne)) t))
  rd-off gv (Gp i) ne t = trans (After.a-gp G i ne) (trans (gv i ne (trans (sym (After.a-gpok A i ne)) t)) (cong f (sym (After.a-gp A i ne))))

  rd-by : vG ≡ f vA → (∀ i → ¬ Gp i ≡ d → reg-ok rgA (Gp i) ≡ true → readReg rgG (Gp i) ≡ f (readReg rgA (Gp i)))
        → ∀ r → reg-ok RA r ≡ true → Dec (r ≡ d) → readReg RG r ≡ f (readReg RA r)
  rd-by ev gv r t (yes refl) = trans (After.a-read G) (trans ev (cong f (sym (After.a-read A))))
  rd-by ev gv r t (no ne)    = rd-off gv r ne t

  ok-off : (∀ i → ¬ Gp i ≡ d → reg-ok rgG (Gp i) ≡ reg-ok rgA (Gp i)) → ∀ r → ¬ r ≡ d → reg-ok RG r ≡ reg-ok RA r
  ok-off gk Input1 ne = trans (After.a-in1 G ne) (sym (After.a-in1 A ne))
  ok-off gk Output ne = trans (After.a-out G ne) (sym (After.a-out A ne))
  ok-off gk (Gp i) ne = trans (After.a-gpok G i ne) (trans (gk i ne) (sym (After.a-gpok A i ne)))

  ok-by : (∀ i → ¬ Gp i ≡ d → reg-ok rgG (Gp i) ≡ reg-ok rgA (Gp i)) → ∀ r → Dec (r ≡ d) → reg-ok RG r ≡ reg-ok RA r
  ok-by gk r (yes refl) = trans (After.a-ok G) (sym (After.a-ok A))
  ok-by gk r (no ne)    = ok-off gk r ne

  -- ★ two files so, related by `f` at `d` and on the general registers before: related after
  -- (where the first's bit is set, the second's word is `f` of the first's; the bits agree)
  after-rel : vG ≡ f vA
            → (∀ i → ¬ Gp i ≡ d → reg-ok rgA (Gp i) ≡ true → readReg rgG (Gp i) ≡ f (readReg rgA (Gp i)))
            → (∀ i → ¬ Gp i ≡ d → reg-ok rgG (Gp i) ≡ reg-ok rgA (Gp i))
            → (∀ r → reg-ok RA r ≡ true → readReg RG r ≡ f (readReg RA r)) × (∀ r → reg-ok RG r ≡ reg-ok RA r)
  after-rel ev gv gk = (λ r t → rd-by ev gv r t (r ≟R d)) , (λ r → ok-by gk r (r ≟R d))

-- a bit after the drop: set only where it was set
drop-ok-true : ∀ {FS : FrameSemantics} d (rg : Registers FS) r → reg-ok (dropScratch d rg) r ≡ true → reg-ok rg r ≡ true
drop-ok-true Input1 rg Input1 e = e
drop-ok-true Input1 rg Output ()
drop-ok-true Input1 rg (Gp i) e = e
drop-ok-true Output rg Input1 ()
drop-ok-true Output rg Output e = e
drop-ok-true Output rg (Gp i) e = e
drop-ok-true (Gp j) rg Input1 ()
drop-ok-true (Gp j) rg Output ()
drop-ok-true (Gp j) rg (Gp i) e = e

-- two files whose bits agree agree after the same drop
drop-ok-cong : ∀ {FS : FrameSemantics} d (a b : Registers FS) → (∀ r → reg-ok a r ≡ reg-ok b r) → ∀ r → reg-ok (dropScratch d a) r ≡ reg-ok (dropScratch d b) r
drop-ok-cong Input1 a b e Input1 = e Input1
drop-ok-cong Input1 a b e Output = refl
drop-ok-cong Input1 a b e (Gp i) = e (Gp i)
drop-ok-cong Output a b e Input1 = refl
drop-ok-cong Output a b e Output = e Output
drop-ok-cong Output a b e (Gp i) = e (Gp i)
drop-ok-cong (Gp j) a b e Input1 = refl
drop-ok-cong (Gp j) a b e Output = refl
drop-ok-cong (Gp j) a b e (Gp i) = e (Gp i)

-- ★ a register valid after: the destination, or a general register other than it (the scratch ones dropped)
private
  t≢f : ¬ (true ≡ false)
  t≢f ()

  valid-by : ∀ {FS : FrameSemantics} {d} {v : StoredValue FS} {rg rg′} → After d v rg rg′ → ∀ r → reg-ok rg′ r ≡ true → Dec (r ≡ d)
           → (r ≡ d) ⊎ Σ ℕ λ i → (r ≡ Gp i) × ¬ (Gp i ≡ d)
  valid-by A r      ok (yes e) = inj₁ e
  valid-by A Input1 ok (no ne) = ⊥-elim (t≢f (trans (sym ok) (After.a-in1 A ne)))
  valid-by A Output ok (no ne) = ⊥-elim (t≢f (trans (sym ok) (After.a-out A ne)))
  valid-by A (Gp i) ok (no ne) = inj₂ (i , refl , ne)

after-valid : ∀ {FS : FrameSemantics} {d} {v : StoredValue FS} {rg rg′} → After d v rg rg′ → ∀ r → reg-ok rg′ r ≡ true
            → (r ≡ d) ⊎ Σ ℕ λ i → (r ≡ Gp i) × ¬ (Gp i ≡ d)
after-valid {d = d} A r ok = valid-by A r ok (r ≟R d)
