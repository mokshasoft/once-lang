-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.QuietOps — plan 0.159 C6: ★ THE OPS COMPUTED IN LINE, AND THE ALLOCATOR'S WALK.
-- The walk (`Compile.Alloc.Walk`) is given which ops are computed in line (`Quiet`); only the names it keeps
-- above the caller-saved block (`xcross`) depend on that. The more ops are in line the fewer those names
-- (`xs-mono`), and the more names lie in registers the more ops are in line (`quiet-mono`): so a check made
-- with the allocator's colours holds with the emitted ones.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Check.QuietOps (fmt : TargetNum) where

open import Data.Nat.Base using (ℕ; _≤_; _≤ᵇ_; _≡ᵇ_; _<ᵇ_)
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_; T)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Integer
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; cong; subst)
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; namesC; Quiet; loud; module Walk)
import Once.LinCore.VCode.Compile.Emit

private
  no : false ≡ true → ∀ {A : Set} → A
  no ()

------------------------------------------------------------------------
-- 1. The walk
------------------------------------------------------------------------

module _ {Q : Quiet} {LI P : ℕ → List ℕ} where
  open Walk Q LI P using (atCall; atSig)

  -- the names kept at an instruction: none, or the live ones but its results
  atCall-sel : ∀ (X : List ℕ → Set) i out → X [] → (∀ rs → X (minusN out rs)) → X (atCall i out)
  atCall-sel X (vmov _ _) out z m = z
  atCall-sel X (vld _ _ _) out z m = z
  atCall-sel X (vst _ _ _) out z m = z
  atCall-sel X (vaddr _ _ _) out z m = z
  atCall-sel X (valloc _ _) out z m = z
  atCall-sel X (vfree _ _) out z m = z
  atCall-sel X (vfreec _ _ _) out z m = z
  atCall-sel X (vpush _) out z m = z
  atCall-sel X (vpop _) out z m = z
  atCall-sel X (vpushz _ _) out z m = z
  atCall-sel X (vtake _ _) out z m = z
  atCall-sel X (vgive _ _) out z m = z
  atCall-sel X (vbump _ _) out z m = z
  atCall-sel X (vbumpt _ _) out z m = z
  atCall-sel X vfits out z m = z
  atCall-sel X (vroom _) out z m = z
  atCall-sel X (vkeep _) out z m = z
  atCall-sel X (vtag _ _) out z m = z
  atCall-sel X (vcode _ _) out z m = z
  atCall-sel X (vnz _ _) out z m = z
  atCall-sel X (vz _ _) out z m = z
  atCall-sel X (vlit _ _) out z m = z
  atCall-sel X (vop _ _ _) out z m = z
  atCall-sel X (vcall _ _ rs) out z m = m rs
  atCall-sel X (vcallt _ _ rs) out z m = m rs
  atCall-sel X (vcallc _ _ _ rs) out z m = m rs

  atSig-sel : ∀ (X : List ℕ → Set) q i out → X [] → (∀ rs → X (minusN out rs)) → X (atSig q i out)
  atSig-sel X true  i out z m = z
  atSig-sel X false (vmov _ _) out z m = z
  atSig-sel X false (vld _ _ _) out z m = z
  atSig-sel X false (vst _ _ _) out z m = z
  atSig-sel X false (vaddr _ _ _) out z m = z
  atSig-sel X false (valloc _ _) out z m = z
  atSig-sel X false (vfree _ _) out z m = z
  atSig-sel X false (vfreec _ _ _) out z m = z
  atSig-sel X false (vpush _) out z m = z
  atSig-sel X false (vpop _) out z m = z
  atSig-sel X false (vpushz _ _) out z m = z
  atSig-sel X false (vtake _ _) out z m = z
  atSig-sel X false (vgive _ _) out z m = z
  atSig-sel X false (vbump _ _) out z m = z
  atSig-sel X false (vbumpt _ _) out z m = z
  atSig-sel X false vfits out z m = z
  atSig-sel X false (vroom _) out z m = z
  atSig-sel X false (vkeep _) out z m = z
  atSig-sel X false (vcallt _ _ _) out z m = z
  atSig-sel X false (vtag _ _) out z m = z
  atSig-sel X false (vcode _ _) out z m = z
  atSig-sel X false (vnz _ _) out z m = z
  atSig-sel X false (vz _ _) out z m = z
  atSig-sel X false (vcall _ _ _) out z m = z
  atSig-sel X false (vcallc _ _ _ _) out z m = z
  atSig-sel X false (vlit _ _) out z m = z
  atSig-sel X false (vop _ _ rs) out z m = m rs

-- the live names do not depend on the ops in line
live-any : ∀ Q Q′ LI P q q′ c → proj₁ (Walk.walkQ Q LI P q c) ≡ proj₁ (Walk.walkQ Q′ LI P q′ c)
live-any Q Q′ LI P q q′ (i ⨾ c)             = cong (λ out → unionN (useI i) (minusN out (defI i))) (live-any Q Q′ LI P (Q (just i) c) (Q′ (just i) c) c)
live-any Q Q′ LI P q q′ (jmp l as)          = refl
live-any Q Q′ LI P q q′ (brt t l₀ a₀ l₁ a₁) = refl
live-any Q Q′ LI P q q′ (ret xs)            = refl
live-any Q Q′ LI P q q′ leave               = refl

-- the names live across an op not in line
xs : Quiet → (ℕ → List ℕ) → (ℕ → List ℕ) → Bool → VCode ℕ → List ℕ
xs Q LI P q c = proj₂ (proj₂ (proj₂ (Walk.walkQ Q LI P q c)))

-- ★ more ops in line, at the codes `C` holds of: fewer such names
Le : (VCode ℕ → Set) → Quiet → Quiet → Set
Le C Q Q′ = ∀ p c → C c → Q p c ≡ true → Q′ p c ≡ true

private
  atSig-mono : ∀ {Q Q′ LI P} n q q′ i {out out′} → (q ≡ true → q′ ≡ true) → out ≡ out′
             → memN n (Walk.atSig Q′ LI P q′ i out′) ≡ true → memN n (Walk.atSig Q LI P q i out) ≡ true
  atSig-mono n q     true  i h e ()
  atSig-mono {Q} {Q′} {LI} {P} n false false i {out} h refl m = same i m
    where
      same : ∀ i → memN n (Walk.atSig Q′ LI P false i out) ≡ true → memN n (Walk.atSig Q LI P false i out) ≡ true
      same (vop s as rs) m = m
      same (vmov _ _) ()
      same (vld _ _ _) ()
      same (vst _ _ _) ()
      same (vaddr _ _ _) ()
      same (valloc _ _) ()
      same (vfree _ _) ()
      same (vfreec _ _ _) ()
      same (vpush _) ()
      same (vpop _) ()
      same (vpushz _ _) ()
      same (vtake _ _) ()
      same (vgive _ _) ()
      same (vbump _ _) ()
      same (vbumpt _ _) ()
      same vfits ()
      same (vroom _) ()
      same (vkeep _) ()
      same (vcallt _ _ _) ()
      same (vtag _ _) ()
      same (vcode _ _) ()
      same (vnz _ _) ()
      same (vz _ _) ()
      same (vcall _ _ _) ()
      same (vcallc _ _ _ _) ()
      same (vlit _ _) ()
  atSig-mono n true false i h e m = no (h refl)

xs-mono : ∀ (mem-union′ : ∀ n xs ys → memN n (unionN xs ys) ≡ true → (memN n xs ≡ true) ⊎ (memN n ys ≡ true))
            (unionˡ : ∀ n xs ys → memN n xs ≡ true → memN n (unionN xs ys) ≡ true)
            (unionʳ : ∀ n xs ys → memN n ys ≡ true → memN n (unionN xs ys) ≡ true)
            {C : VCode ℕ → Set} (tl : ∀ i c → C (i ⨾ c) → C c) {Q Q′} → Le C Q Q′ → ∀ LI P n q q′ c → (q ≡ true → q′ ≡ true) → C c
        → memN n (xs Q′ LI P q′ c) ≡ true → memN n (xs Q LI P q c) ≡ true
xs-mono mu ul ur tl {Q} {Q′} le LI P n q q′ (i ⨾ c) h cc m = side (mu n A′ R′ m)
  where
    A  = Walk.atSig Q LI P q i (proj₁ (Walk.walkQ Q LI P (Q (just i) c) c))
    R  = xs Q LI P (Q (just i) c) c
    A′ = Walk.atSig Q′ LI P q′ i (proj₁ (Walk.walkQ Q′ LI P (Q′ (just i) c) c))
    R′ = xs Q′ LI P (Q′ (just i) c) c
    side : (memN n A′ ≡ true) ⊎ (memN n R′ ≡ true) → memN n (unionN A R) ≡ true
    side (inj₁ a) = ul n A R (atSig-mono {Q} {Q′} {LI} {P} n q q′ i h (live-any Q Q′ LI P (Q (just i) c) (Q′ (just i) c) c) a)
    side (inj₂ r) = ur n A R (xs-mono mu ul ur tl le LI P n (Q (just i) c) (Q′ (just i) c) c (le (just i) c (tl i c cc)) (tl i c cc) r)
xs-mono mu ul ur tl le LI P n q q′ (jmp l as) h cc ()
xs-mono mu ul ur tl le LI P n q q′ (brt t l₀ a₀ l₁ a₁) h cc ()
xs-mono mu ul ur tl le LI P n q q′ (ret xs) h cc ()
xs-mono mu ul ur tl le LI P n q q′ leave h cc ()

------------------------------------------------------------------------
-- 2. The emitter's ops in line (`Emit.quiet`)
------------------------------------------------------------------------

module Regs (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (quiet; quietL; placed; slots; regSig; countN; brNext; regSigL; litAt)

  -- a code starting with an op of one result, or never in line
  data OpV : VCode ℕ → Set where
    an-op : ∀ {s as r c} → OpV (vop s as (r ∷ []) ⨾ c)
    no-op : ∀ {c} → (∀ us reg p → quiet us reg p c ≡ false) → OpV c

  opV : ∀ c → OpV c
  opV (vop s as (r ∷ []) ⨾ c)       = an-op
  opV (vop s as [] ⨾ c)             = no-op λ _ _ _ → refl
  opV (vop s as (_ ∷ _ ∷ _) ⨾ c)    = no-op λ _ _ _ → refl
  opV (vmov _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vld _ _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vst _ _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vaddr _ _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (valloc _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vfree _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vfreec _ _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vpush _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vpop _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vpushz _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vtake _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vgive _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vbump _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vbumpt _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vfits ⨾ c) = no-op λ _ _ _ → refl
  opV (vroom _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vkeep _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vcallt _ _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vtag _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vcode _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vnz _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vz _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vcall _ _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vcallc _ _ _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (vlit _ _ ⨾ c) = no-op λ _ _ _ → refl
  opV (jmp _ _)          = no-op λ _ _ _ → refl
  opV (brt _ _ _ _ _)    = no-op λ _ _ _ → refl
  opV (ret _)            = no-op λ _ _ _ → refl
  opV leave              = no-op λ _ _ _ → refl

  -- what came before: a literal an op may take as its immediate, or not
  data LitV : Maybe (VIns ℕ) → Set where
    a-lit  : ∀ {d n} → LitV (just (vlit {b = int} d (Data.Integer.+ n)))
    no-lit : ∀ {p} → (∀ us reg s as c → quietL us reg p s as c ≡ false) → LitV p

  litV : ∀ p → LitV p
  litV nothing = no-lit λ _ _ _ _ _ → refl
  litV (just (vlit {b = int} d (Data.Integer.+ n))) = a-lit
  litV (just (vlit {b = int} d (Data.Integer.-[1+ n ]))) = no-lit λ _ _ _ _ _ → refl
  litV (just (vlit {b = float} d v)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vop _ _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vmov _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vld _ _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vst _ _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vaddr _ _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (valloc _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vfree _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vfreec _ _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vpush _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vpop _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vpushz _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vtake _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vgive _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vbump _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vbumpt _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just vfits) = no-lit λ _ _ _ _ _ → refl
  litV (just (vroom _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vkeep _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vcallt _ _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vtag _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vcode _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vnz _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vz _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vcall _ _ _)) = no-lit λ _ _ _ _ _ → refl
  litV (just (vcallc _ _ _ _)) = no-lit λ _ _ _ _ _ → refl

  private
    ∧-up : ∀ a {b b′} → (b ≡ true → b′ ≡ true) → a ∧ b ≡ true → a ∧ b′ ≡ true
    ∧-up true  h e = h e
    ∧-up false h ()

    ∨-up : ∀ a a′ {b b′} → (a ≡ true → a′ ≡ true) → (b ≡ true → b′ ≡ true) → a ∨ b ≡ true → a′ ∨ b′ ≡ true
    ∨-up true  true  h g e = refl
    ∨-up true  false h g e = no (h refl)
    ∨-up false true  h g e = refl
    ∨-up false false h g e = g e

  -- more names in registers: fewer read from slots
  slots-le : ∀ (reg reg′ : ℕ → Bool) as → (∀ a → memN a as ≡ true → reg a ≡ true → reg′ a ≡ true) → slots reg′ as ≤ slots reg as
  slots-le reg reg′ []       h = Data.Nat.Base.z≤n
  slots-le reg reg′ (a ∷ as) h =
    Data.Nat.Properties.+-mono-≤ (one (reg a) (reg′ a) (h a (hd a as))) (slots-le reg reg′ as (λ a′ m → h a′ (tlm a′ a as m)))
    where
      ra : ∀ a → (a ≡ᵇ a) ≡ true
      ra Data.Nat.Base.zero    = refl
      ra (Data.Nat.Base.suc a) = ra a
      hd : ∀ a as → memN a (a ∷ as) ≡ true
      hd a as = subst (λ b → b ∨ memN a as ≡ true) (sym (ra a)) refl
      tlm : ∀ a′ a as → memN a′ as ≡ true → memN a′ (a ∷ as) ≡ true
      tlm a′ a as m = or (a′ ≡ᵇ a) m
        where
          or : ∀ b {d} → d ≡ true → b ∨ d ≡ true
          or true  _ = refl
          or false e = e
      one : ∀ b b′ → (b ≡ true → b′ ≡ true) → (if b′ then 0 else 1) ≤ (if b then 0 else 1)
      one b     true  g = Data.Nat.Base.z≤n
      one false false g = Data.Nat.Properties.≤-refl
      one true  false g = no (g refl)

  placed-up : ∀ (reg reg′ : ℕ → Bool) s lm as → (∀ a → memN a as ≡ true → reg a ≡ true → reg′ a ≡ true)
            → placed reg s lm as ≡ true → placed reg′ s lm as ≡ true
  placed-up reg reg′ s lm as h e =
    tb (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-trans (slots-le reg reg′ as h) (Data.Nat.Properties.≤ᵇ⇒≤ (slots reg as) _ (subst T (sym e) tt))))
    where
      tb : ∀ {b} → T b → b ≡ true
      tb {true} _ = refl

  -- ★ the more names in registers, the more ops in line
  quiet-mono : ∀ us (reg reg′ : ℕ → Bool) (C : VCode ℕ → Set) → (∀ s as rs c → C (vop s as rs ⨾ c) → ∀ a → memN a as ≡ true → reg a ≡ true → reg′ a ≡ true)
             → Le C (quiet us reg) (quiet us reg′)
  quiet-mono us reg reg′ C up p c cc e = go p c (opV c) cc e
    where
      lit : ∀ p {s as c} → LitV p → (∀ a → memN a as ≡ true → reg a ≡ true → reg′ a ≡ true) → quietL us reg p s as c ≡ true → quietL us reg′ p s as c ≡ true
      lit _ {s} {as} {c} (a-lit {d} {n}) h e =
        ∧-up (countN d us ≡ᵇ 1) (∧-up (memN d as) (∧-up (n <ᵇ 2147483648) (∧-up (Data.Bool.not (brNext c)) (∧-up (RegOps.imm-opnd ro)
          (∧-up (regSigL s (litAt d n as)) (placed-up _ _ s (litAt d n as) as (λ a m → ∨-up (a ≡ᵇ d) (a ≡ᵇ d) (λ z → z) (h a m)))))))) e
      lit p (no-lit q) h e = no (subst (_≡ true) (q us reg _ _ _) e)
      go : ∀ p c → OpV c → C c → quiet us reg p c ≡ true → quiet us reg′ p c ≡ true
      go p _ (an-op {s} {as} {r} {c}) cc e =
        ∨-up (regSig s ∧ placed reg s (λ _ → nothing) as) (regSig s ∧ placed reg′ s (λ _ → nothing) as)
             (∧-up (regSig s) (placed-up reg reg′ s (λ _ → nothing) as (up _ _ _ _ cc))) (lit p (litV p) (up _ _ _ _ cc)) e
      go p c (no-op q) cc e = no (subst (_≡ true) (q us reg p) e)
