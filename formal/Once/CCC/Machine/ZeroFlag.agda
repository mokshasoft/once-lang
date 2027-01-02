-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Machine.ZeroFlag — plan 0.159, decision B: THE REGISTER WHOSE ZERO TEST THE FLAGS HOLD, read off an image.
--
-- A walk of the image's instructions (`after`): a subtraction into `Gp g` (`SMCore.ZfWriter`) leaves `Gp g`'s zero test
-- in the flags; a move between registers keeps it, unless it writes `Gp g`; past anything else nothing is known.
--
--   * the pass that turns a compare of `Gp g` with 0 into the branch on the flags alone walks with it (`VCode.Compile.ZfJoin`);
--   * `ZfGuard`: in an image each such branch is of the register the walk knows there. A condition on the list, so a pass
--     that inserts code keeps it by one induction: past the code it knows no more than nothing (`guard-any`);
--   * a target's proof carries it along a run (`FlatCore.ZfArrive`, `FlatCore.EventEngine.FlagsAt`).
------------------------------------------------------------------------

module Once.CCC.Machine.ZeroFlag where

open import Data.Bool.Base using (Bool; true; false; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_; _++_)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_)
open import Data.Product.Base using (_×_; _,_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; subst; cong)
open import Once.CCC.Machine.SMCore
  using (AbstractInstr; AbstractTrace; AbstractReg; Input1; Output; Gp; instr-load; s-reg; instr-store; instr-reg-op; r-sigop; instr-ctrl
        ; c-branch-reg; cd-zf; ropndLits; zfRoot; ZfWriter; zw)
open import Once.SigOp.Info using (module SigOpInfo)

isGp : ℕ → AbstractReg → Bool
isGp g (Gp h)  = g ≡ᵇ h
isGp g Input1  = false
isGp g Output  = false

-- the register an instruction leaves the test of; whether it keeps that of `Gp g`
sets : AbstractInstr → Maybe ℕ
sets (instr-reg-op (r-sigop si as (Gp g))) = if zfRoot (SigOpInfo.sem si) (ropndLits as) then just g else nothing
{-# CATCHALL #-}
sets _                                     = nothing

keeps : ℕ → AbstractInstr → Bool
keeps g (instr-load (s-reg a) d) = not (isGp g d)
-- (a store writes memory alone: x86's `mov` to memory, which writes no flag)
keeps g (instr-store r p)        = true
{-# CATCHALL #-}
keeps g _                        = false

step : Maybe ℕ → Maybe ℕ → AbstractInstr → Maybe ℕ
step (just g) z        i = just g
step nothing  (just g) i = if keeps g i then just g else nothing
step nothing  nothing  i = nothing

-- ★ what is known past an instruction
after : Maybe ℕ → AbstractInstr → Maybe ℕ
after z i = step (sets i) z i

------------------------------------------------------------------------
-- ★ THE GUARD
------------------------------------------------------------------------

-- the register a branch on the zero flag alone is of
zfBranch : AbstractInstr → Maybe AbstractReg
zfBranch (instr-ctrl (c-branch-reg (cd-zf r) _ _)) = just r
{-# CATCHALL #-}
zfBranch _                                         = nothing

-- such a branch is of the register known there
Knows : Maybe ℕ → Maybe AbstractReg → Set
Knows z        nothing  = ⊤
Knows (just g) (just r) = r ≡ Gp g
Knows nothing  (just r) = ⊥

Guard : Maybe ℕ → AbstractTrace → Set
Guard z []      = ⊤
Guard z (i ∷ t) = Knows z (zfBranch i) × Guard (after z i) t

ZfGuard : AbstractTrace → Set
ZfGuard t = Guard nothing t

------------------------------------------------------------------------
-- What holds of an image when nothing is known holds whatever is; so code with no such branch may stand before it
------------------------------------------------------------------------

knows-any : ∀ z b → Knows nothing b → Knows z b
knows-any z nothing  q = tt
knows-any z (just r) ()

after-any : ∀ z i → (after z i ≡ after nothing i) ⊎ (after nothing i ≡ nothing)
after-any z i = go (sets i)
  where
    go : ∀ m → (step m z i ≡ step m nothing i) ⊎ (step m nothing i ≡ nothing)
    go (just g) = inj₁ refl
    go nothing  = inj₂ refl

guard-any : ∀ z t → Guard nothing t → Guard z t
guard-any z []      g       = tt
guard-any z (i ∷ t) (k , g) = knows-any z (zfBranch i) k , rest (after-any z i)
  where
    rest : (after z i ≡ after nothing i) ⊎ (after nothing i ≡ nothing) → Guard (after z i) t
    rest (inj₁ e) = subst (λ m → Guard m t) (sym e) g
    rest (inj₂ e) = guard-any (after z i) t (subst (λ m → Guard m t) e g)

NoZf : AbstractInstr → Set
NoZf i = zfBranch i ≡ nothing

knows-none : ∀ z {i} → NoZf i → Knows z (zfBranch i)
knows-none z e = subst (Knows z) (sym e) tt

guard-++ : ∀ z xs t → All NoZf xs → Guard nothing t → Guard z (xs ++ t)
guard-++ z []       t []       g = guard-any z t g
guard-++ z (x ∷ xs) t (n ∷ ns) g = knows-none z {x} n , guard-++ (after z x) xs t ns g

guard-none : ∀ z xs → All NoZf xs → Guard z xs
guard-none z []       []       = tt
guard-none z (x ∷ xs) (n ∷ ns) = knows-none z {x} n , guard-none (after z x) xs ns

-- an instruction past which nothing is known, whatever was before
Forgets : AbstractInstr → Set
Forgets i = ∀ z → after z i ≡ nothing

forgets : ∀ i → sets i ≡ nothing → (∀ g → keeps g i ≡ false) → Forgets i
forgets i s k z = trans (cong (λ m → step m z i) s) (go z)
  where
    go : ∀ z → step nothing z i ≡ nothing
    go nothing  = refl
    go (just g) = cong (λ b → if b then just g else nothing) (k g)

------------------------------------------------------------------------
-- Past an instruction something is known: it wrote it, or kept it
------------------------------------------------------------------------

data ZfKeep : AbstractInstr → ℕ → Set where
  zk    : ∀ a d g → isGp g d ≡ false → ZfKeep (instr-load (s-reg a) d) g
  zk-st : ∀ r p g → ZfKeep (instr-store r p) g

data Known (z : Maybe ℕ) (i : AbstractInstr) (g : ℕ) : Set where
  kn-set  : ZfWriter i (Gp g) → Known z i g
  kn-keep : z ≡ just g → ZfKeep i g → Known z i g

private
  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  set-view : ∀ i {g} → sets i ≡ just g → ZfWriter i (Gp g)
  set-view (instr-reg-op (r-sigop si as (Gp h))) e = go (zfRoot (SigOpInfo.sem si) (ropndLits as)) refl e
    where
      go : ∀ b → zfRoot (SigOpInfo.sem si) (ropndLits as) ≡ b → ∀ {g} → (if b then just h else nothing) ≡ just g
         → ZfWriter (instr-reg-op (r-sigop si as (Gp h))) (Gp g)
      go true  r refl = zw si as h r
      go false r ()

  keep-view : ∀ g i → keeps g i ≡ true → ZfKeep i g
  keep-view g (instr-store r p)        e = zk-st r p g
  keep-view g (instr-load (s-reg a) d) e = zk a d g (not-f (isGp g d) e)
    where
      not-f : ∀ b → not b ≡ true → b ≡ false
      not-f false _  = refl
      not-f true  ()

known : ∀ z i g → after z i ≡ just g → Known z i g
known z i g e = go (sets i) refl e
  where
    kept : ∀ h b → keeps h i ≡ b → (if b then just h else nothing) ≡ just g → Known (just h) i g
    kept h true  k refl = kn-keep refl (keep-view h i k)
    kept h false k ()

    nothing-set : ∀ z → step nothing z i ≡ just g → Known z i g
    nothing-set (just h) e′ = kept h (keeps h i) refl e′
    nothing-set nothing  ()

    go : ∀ m → sets i ≡ m → step m z i ≡ just g → Known z i g
    go (just h) s e′ = kn-set (subst (λ x → ZfWriter i (Gp x)) (just-inj e′) (set-view i s))
    go nothing  s e′ = nothing-set z e′

------------------------------------------------------------------------
-- What is known at a position of an image
------------------------------------------------------------------------

at : Maybe ℕ → AbstractTrace → ℕ → Maybe ℕ
at z t       zero    = z
at z []      (suc p) = nothing
at z (i ∷ t) (suc p) = at (after z i) t p
