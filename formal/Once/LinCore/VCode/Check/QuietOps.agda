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

open import Data.Nat.Base using (ℕ; _≤_; _≤ᵇ_; _≡ᵇ_; _<ᵇ_; _⊔_)
import Data.Nat.Properties
open import Data.Bool using (Bool; true; false; _∧_; _∨_; if_then_else_; T)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (tt)
import Data.Integer
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst; subst₂)
open import Once.Spec.Name using (CanonicalName)
open import Once.LinCore.Core.FlatTypes using (Lit; int; float)
open import Once.CCC.Machine.SMCore using (AbstractInstr; RegOps)
open import Once.LinCore.Core.Syntax fmt using (Sig)
open import Once.LinCore.VCode.Syntax fmt
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; useI; defI; namesC; Edges; Writes; module Walk)
open import Once.LinCore.VCode.Check.Bounds fmt using (on; bnd; bnd-walk)
import Once.LinCore.VCode.Compile.Emit

private
  no : false ≡ true → ∀ {A : Set} → A
  no ()

------------------------------------------------------------------------
-- 1. The walk
------------------------------------------------------------------------

-- the live names do not depend on what is written
live-any : ∀ Q Q′ LI P w w′ c → proj₁ (Walk.walkQ Q LI P w c) ≡ proj₁ (Walk.walkQ Q′ LI P w′ c)
live-any Q Q′ LI P w w′ (i ⨾ c)             = cong (λ out → unionN (useI i) (minusN out (defI i))) (live-any Q Q′ LI P (Q (just i) c) (Q′ (just i) c) c)
live-any Q Q′ LI P w w′ (jmp l as)          = refl
live-any Q Q′ LI P w w′ (brt t l₀ a₀ l₁ a₁) = refl
live-any Q Q′ LI P w w′ (ret xs)            = refl
live-any Q Q′ LI P w w′ leave               = refl

-- what the walk records of the names live across the instructions that write (`w`: the first one's)
crossW : Writes → (ℕ → List ℕ) → (ℕ → List ℕ) → ℕ → VCode ℕ → Edges
crossW Q LI P w c = proj₂ (proj₂ (Walk.walkQ Q LI P w c))

-- ★ less written, at the codes `C` holds of
Le : (VCode ℕ → Set) → Writes → Writes → Set
Le C Q Q′ = ∀ p c → C c → Q′ p c ≤ Q p c

private
  on-mono : ∀ t {v w} → v ≤ w → on t v ≤ on t w
  on-mono true  le = le
  on-mono false le = Data.Nat.Base.z≤n

-- ★ and each name's bound is less
cross-mono : ∀ {C : VCode ℕ → Set} (tl : ∀ i c → C (i ⨾ c) → C c) {Q Q′} → Le C Q Q′ → ∀ LI P n w w′ c → w′ ≤ w → C c
           → bnd n (crossW Q′ LI P w′ c) ≤ bnd n (crossW Q LI P w c)
cross-mono tl {Q} {Q′} le LI P n w w′ (i ⨾ c) h cc =
  subst₂ _≤_ (sym (trans (bnd-walk Q′ LI P n w′ i c) (cong (λ l → on (memN n (minusN l (defI i))) w′ ⊔ _) (live-any Q′ Q LI P (Q′ (just i) c) (Q (just i) c) c))))
             (sym (bnd-walk Q LI P n w i c))
    (Data.Nat.Properties.⊔-mono-≤ (on-mono (memN n (minusN (proj₁ (Walk.walkQ Q LI P (Q (just i) c) c)) (defI i))) h)
                                  (cross-mono tl le LI P n (Q (just i) c) (Q′ (just i) c) c (le (just i) c (tl i c cc)) (tl i c cc)))
cross-mono tl le LI P n w w′ (jmp l as) h cc = Data.Nat.Base.z≤n
cross-mono tl le LI P n w w′ (brt t l₀ a₀ l₁ a₁) h cc = Data.Nat.Base.z≤n
cross-mono tl le LI P n w w′ (ret xs) h cc = Data.Nat.Base.z≤n
cross-mono tl le LI P n w w′ leave h cc = Data.Nat.Base.z≤n

------------------------------------------------------------------------
-- 2. The emitter's ops in line (`Emit.quiet`)
------------------------------------------------------------------------

module Regs (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) where
  open Once.LinCore.VCode.Compile.Emit.EmitAt fmt ldConst k ro H using (writesAt)
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (quiet; quietL; placed; slots; regSig; countN; brNext; regSigL; litAt)

  -- the op of one result a code starts with
  opOf : VCode ℕ → Maybe (Sig × List ℕ × VCode ℕ)
  opOf (vop s as (r ∷ []) ⨾ c) = just (s , as , c)
  {-# CATCHALL #-}
  opOf c                       = nothing

  -- in line with what comes before it
  absorbed : List ℕ → (ℕ → Bool) → Maybe (VIns ℕ) → VCode ℕ → Bool
  absorbed us reg p c = maybe′ (λ o → quietL us reg p (proj₁ o) (proj₁ (proj₂ o)) (proj₂ (proj₂ o))) false (opOf c)

  -- after anything but a literal, nothing is
  after-none : ∀ us reg p → (∀ s as c → quietL us reg p s as c ≡ false) → ∀ c → absorbed us reg p c ≡ false
  after-none us reg p h c = go (opOf c)
    where
      go : ∀ o → maybe′ (λ o → quietL us reg p (proj₁ o) (proj₁ (proj₂ o)) (proj₂ (proj₂ o))) false o ≡ false
      go (just (s , as , c′)) = h s as c′
      go nothing              = refl

  -- a code starting with an op of one result, or never in line
  data OpV : VCode ℕ → Set where
    an-op : ∀ {s as r c} → OpV (vop s as (r ∷ []) ⨾ c)
    no-op : ∀ {c} → (∀ us reg p → quiet us reg p c ≡ false) → opOf c ≡ nothing → OpV c

  opV : ∀ c → OpV c
  opV (vop s as (r ∷ []) ⨾ c)       = an-op
  opV (vop s as [] ⨾ c)             = no-op (λ _ _ _ → refl) refl
  opV (vop s as (_ ∷ _ ∷ _) ⨾ c)    = no-op (λ _ _ _ → refl) refl
  opV (vmov _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vld _ _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vst _ _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vaddr _ _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (valloc _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vfree _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vfreec _ _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vpush _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vpop _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vpushz _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vtake _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vgive _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vbump _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vbumpt _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vfits ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vroom _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vkeep _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vcallt _ _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vtag _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vcode _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vnz _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vz _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vcall _ _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vcallc _ _ _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (vlit _ _ ⨾ c) = no-op (λ _ _ _ → refl) refl
  opV (jmp _ _)          = no-op (λ _ _ _ → refl) refl
  opV (brt _ _ _ _ _)    = no-op (λ _ _ _ → refl) refl
  opV (ret _)            = no-op (λ _ _ _ → refl) refl
  opV leave              = no-op (λ _ _ _ → refl) refl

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
             → ∀ p c → C c → quiet us reg p c ≡ true → quiet us reg′ p c ≡ true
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
      go p c (no-op q _) cc e = no (subst (_≡ true) (q us reg p) e)

  -- ★ and the less is written
  writes-le : ∀ (q q′ : Maybe (VIns ℕ) → VCode ℕ → Bool) p c → (q p c ≡ true → q′ p c ≡ true) → writesAt q′ p c ≤ writesAt q p c
  writes-le q q′ p = go
    where
      less : ∀ b b′ w → (b ≡ true → b′ ≡ true) → (if b′ then 0 else w) ≤ (if b then 0 else w)
      less b     true  w h = Data.Nat.Base.z≤n
      less false false w h = Data.Nat.Properties.≤-refl
      less true  false w h = no (h refl)
      go : ∀ c → (q p c ≡ true → q′ p c ≡ true) → writesAt q′ p c ≤ writesAt q p c
      go (vop s as rs ⨾ c)      h = less (q p (vop s as rs ⨾ c)) (q′ p (vop s as rs ⨾ c)) (RegOps.sig-clob ro) h
      go (vmov _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vld _ _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vst _ _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vaddr _ _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (valloc _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vfree _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vfreec _ _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vpush _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vpop _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vpushz _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vtake _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vgive _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vbump _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vbumpt _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vfits ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vroom _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vkeep _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vcallt _ _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vtag _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vcode _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vnz _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vz _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vcall _ _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vcallc _ _ _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (vlit _ _ ⨾ c) h = Data.Nat.Properties.≤-refl
      go (jmp _ _) h = Data.Nat.Properties.≤-refl
      go (brt _ _ _ _ _) h = Data.Nat.Properties.≤-refl
      go (ret _) h = Data.Nat.Properties.≤-refl
      go leave h = Data.Nat.Properties.≤-refl

  writes-mono : ∀ us (reg reg′ : ℕ → Bool) (C : VCode ℕ → Set) → (∀ s as rs c → C (vop s as rs ⨾ c) → ∀ a → memN a as ≡ true → reg a ≡ true → reg′ a ≡ true)
              → Le C (writesAt (quiet us reg)) (writesAt (quiet us reg′))
  writes-mono us reg reg′ C up p c cc = writes-le (quiet us reg) (quiet us reg′) p c (quiet-mono us reg reg′ C up p c cc)

  -- every op taken for a call: the most
  writes-most : ∀ q (C : VCode ℕ → Set) → Le C (writesAt (λ _ _ → false)) (writesAt q)
  writes-most q C p c cc = writes-le (λ _ _ → false) q p c (λ ())
