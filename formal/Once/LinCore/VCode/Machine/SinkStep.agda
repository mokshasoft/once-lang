-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Machine.SinkStep — plan 0.159 ana B4: ★ A STEP READS THE ENVIRONMENT AT ITS OPERANDS AND WRITES
-- IT AT ITS DEFINITIONS (`Compile.Alloc.useI`/`defI`), for every instruction (`Step.stepI`):
--   * `frameI`: a name it does not define keeps its word;
--   * `ptI`:    two environments agreeing at its operands give results agreeing wherever the two agreed before;
--   * `memI`:   …and the same memory.
-- What the sinking's pass (plan 0.159 B4 RULES REVISED) carries a pending instruction past: the memory equal, the
-- environments equal off the pending names.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _≡ᵇ_)
import Data.Nat
open import Data.Bool using (Bool; true; false; if_then_else_; _∨_)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Relation.Nullary.Decidable.Core using (does)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Machine.SinkStep (fmt : TargetNum) where

open import Once.LinCore.VCode.Syntax fmt using (VIns; module Step;
                                          vmov; vld; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vnz; vz; vst; vop; vcall; vcallt; vcallc;
                                          vpush; vpop; vpushz; vtake; vgive; vbump; vbumpt; vfits; vroom; vkeep)
open import Once.LinCore.VCode.Compile.Alloc fmt using (useI; defI; memN)

------------------------------------------------------------------------
-- names
------------------------------------------------------------------------

ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
ᵇ-refl zero    = refl
ᵇ-refl (suc n) = ᵇ-refl n

-- (`Data.Nat._≟_` decides by `_≡ᵇ_`)
does-ᵇ : ∀ m n → does (m Data.Nat.≟ n) ≡ (m ≡ᵇ n)
does-ᵇ m n = refl

∨-t : ∀ a → (a ∨ true) ≡ true
∨-t false = refl
∨-t true  = refl

∨-l : ∀ a b → (a ∨ b) ≡ false → a ≡ false
∨-l false b q = refl

∨-r : ∀ a b → (a ∨ b) ≡ false → b ≡ false
∨-r false b q = q

module SS {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; W; set; sets; gets; use; named; stepI; faultM; outOf)

  -- two environments agree at these names
  record Agree (xs : List ℕ) (e e′ : Env) : Set where
    constructor agree
    field at : ∀ x → memN x xs ≡ true → e x ≡ e′ x

  agree-hd : ∀ {x xs e e′} → Agree (x ∷ xs) e e′ → e x ≡ e′ x
  agree-hd {x} {xs} (agree a) = a x (cong (λ b → b ∨ memN x xs) (ᵇ-refl x))

  agree-tl : ∀ {x xs e e′} → Agree (x ∷ xs) e e′ → Agree xs e e′
  agree-tl {x} (agree a) = agree (λ y q → a y (trans (cong ((y ≡ᵇ x) ∨_) q) (∨-t (y ≡ᵇ x))))

  ----------------------------------------------------------------------
  -- the environment's writes
  ----------------------------------------------------------------------

  set-pt : ∀ e e′ d w y → e y ≡ e′ y → set e d w y ≡ set e′ d w y
  set-pt e e′ d w y q = cong (λ v → if does (y Data.Nat.≟ d) then just w else v) q

  set-miss : ∀ e d w y → (y ≡ᵇ d) ≡ false → set e d w y ≡ e y
  set-miss e d w y q = cong (λ b → if b then just w else e y) q

  sets-pt : ∀ e e′ rs ws y → e y ≡ e′ y → sets e rs ws y ≡ sets e′ rs ws y
  sets-pt e e′ []       ws       y q = q
  sets-pt e e′ (r ∷ rs) []       y q = q
  sets-pt e e′ (r ∷ rs) (w ∷ ws) y q = sets-pt (set e r w) (set e′ r w) rs ws y (set-pt e e′ r w y q)

  sets-miss : ∀ e rs ws y → memN y rs ≡ false → sets e rs ws y ≡ e y
  sets-miss e []       ws       y q = refl
  sets-miss e (r ∷ rs) []       y q = refl
  sets-miss e (r ∷ rs) (w ∷ ws) y q =
    trans (sets-miss (set e r w) rs ws y (∨-r (y ≡ᵇ r) _ q)) (set-miss e r w y (∨-l (y ≡ᵇ r) _ q))

  ----------------------------------------------------------------------
  -- an operand's read: by its word alone
  ----------------------------------------------------------------------

  -- (the fault's branch keeps the environment)
  mb-pt : ∀ {A : Set} (k k′ : A → Env × Mem) (e e′ : Env) (f : Mem) y → e y ≡ e′ y
        → (∀ x → proj₁ (k x) y ≡ proj₁ (k′ x) y) → ∀ mx → proj₁ (maybe′ k (e , f) mx) y ≡ proj₁ (maybe′ k′ (e′ , f) mx) y
  mb-pt k k′ e e′ f y q kq (just x) = kq x
  mb-pt k k′ e e′ f y q kq nothing  = q

  mb-mem : ∀ {A : Set} (k k′ : A → Env × Mem) (e e′ : Env) (f : Mem)
         → (∀ x → proj₂ (k x) ≡ proj₂ (k′ x)) → ∀ mx → proj₂ (maybe′ k (e , f) mx) ≡ proj₂ (maybe′ k′ (e′ , f) mx)
  mb-mem k k′ e e′ f kq (just x) = kq x
  mb-mem k k′ e e′ f kq nothing  = refl

  mb-frame : ∀ {A : Set} (k : A → Env × Mem) (e : Env) (f : Mem) y
           → (∀ x → proj₁ (k x) y ≡ e y) → ∀ mx → proj₁ (maybe′ k (e , f) mx) y ≡ e y
  mb-frame k e f y kq (just x) = kq x
  mb-frame k e f y kq nothing  = refl

  -- at two reads of one word
  at-pt : ∀ {A : Set} (k k′ : A → Env × Mem) (e e′ : Env) (f : Mem) y {mx my : Maybe A} → mx ≡ my → e y ≡ e′ y
        → (∀ x → proj₁ (k x) y ≡ proj₁ (k′ x) y) → proj₁ (maybe′ k (e , f) mx) y ≡ proj₁ (maybe′ k′ (e′ , f) my) y
  at-pt k k′ e e′ f y {mx} q yq kq = subst (λ my → proj₁ (maybe′ k (e , f) mx) y ≡ proj₁ (maybe′ k′ (e′ , f) my) y) q (mb-pt k k′ e e′ f y yq kq mx)

  at-mem : ∀ {A : Set} (k k′ : A → Env × Mem) (e e′ : Env) (f : Mem) {mx my : Maybe A} → mx ≡ my
         → (∀ x → proj₂ (k x) ≡ proj₂ (k′ x)) → proj₂ (maybe′ k (e , f) mx) ≡ proj₂ (maybe′ k′ (e′ , f) my)
  at-mem k k′ e e′ f {mx} q kq = subst (λ my → proj₂ (maybe′ k (e , f) mx) ≡ proj₂ (maybe′ k′ (e′ , f) my)) q (mb-mem k k′ e e′ f kq mx)

  gets-agree : ∀ {e e′} as → Agree as e e′ → gets e as ≡ gets e′ as
  gets-agree []       a = refl
  gets-agree {e} {e′} (n ∷ ns) a =
    trans (cong (λ mx → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing (gets e ns)) nothing mx) (agree-hd a))
          (cong (λ g → maybe′ (λ w → maybe′ (λ ws → just (w ∷ ws)) nothing g) nothing (e′ n)) (gets-agree ns (agree-tl a)))

  ----------------------------------------------------------------------
  -- the steps' forms: an operand read then a name written (`u1`), an operand read (`u0`), two (`u00`), a name written
  -- (`n`), nothing read or written (`k`)
  ----------------------------------------------------------------------

  u1-mem : ∀ e e′ m d s (g : W → Mem) → e s ≡ e′ s
         → proj₂ (use e s m (λ x → named d e (g x)) (e ,_)) ≡ proj₂ (use e′ s m (λ x → named d e′ (g x)) (e′ ,_))
  u1-mem e e′ m d s g sq = at-mem (λ x → named d e (g x)) (λ x → named d e′ (g x)) e e′ (faultM m) sq (λ x → refl)

  u0-mem : ∀ e e′ m s (g : W → Mem) → e s ≡ e′ s
         → proj₂ (use e s m (λ x → e , g x) (e ,_)) ≡ proj₂ (use e′ s m (λ x → e′ , g x) (e′ ,_))
  u0-mem e e′ m s g sq = at-mem (λ x → e , g x) (λ x → e′ , g x) e e′ (faultM m) sq (λ x → refl)

  u00-mem : ∀ e e′ m s t (g : W → W → Mem) → e s ≡ e′ s → e t ≡ e′ t
          → proj₂ (use e s m (λ x → use e t m (λ z → e , g x z) (e ,_)) (e ,_))
            ≡ proj₂ (use e′ s m (λ x → use e′ t m (λ z → e′ , g x z) (e′ ,_)) (e′ ,_))
  u00-mem e e′ m s t g sq tq =
    at-mem (λ x → use e t m (λ z → e , g x z) (e ,_)) (λ x → use e′ t m (λ z → e′ , g x z) (e′ ,_)) e e′ (faultM m) sq
           (λ x → u0-mem e e′ m t (g x) tq)

  ----------------------------------------------------------------------
  -- ★ every instruction
  ----------------------------------------------------------------------

  frameI : ∀ j e m y → memN y (defI j) ≡ false → proj₁ (stepI j e m) y ≡ e y
  frameI (vmov d s)     e m y q = mb-frame (λ x → set e d x , m) e (faultM m) y (λ x → set-miss e d x y (∨-l (y ≡ᵇ d) false q)) (e s)
  frameI (vld d p k)    e m y q = mb-frame _ e (faultM m) y (λ x → set-miss e d _ y (∨-l (y ≡ᵇ d) false q)) (e p)
  frameI (vst p k s)    e m y q = mb-frame _ e (faultM m) y (λ x → mb-frame _ e (faultM m) y (λ z → refl) (e s)) (e p)
  frameI (vaddr d p k)  e m y q = mb-frame _ e (faultM m) y (λ x → set-miss e d _ y (∨-l (y ≡ᵇ d) false q)) (e p)
  frameI (valloc d k)   e m y q = set-miss e d _ y (∨-l (y ≡ᵇ d) false q)
  frameI (vfree p k)    e m y q = mb-frame _ e (faultM m) y (λ x → refl) (e p)
  frameI (vfreec f l k) e m y q = mb-frame _ e (faultM m) y (λ x → mb-frame _ e (faultM m) y (λ z → refl) (e l)) (e f)
  frameI (vpush s)      e m y q = mb-frame _ e (faultM m) y (λ x → refl) (e s)
  frameI (vpop d)       e m y q = set-miss e d _ y (∨-l (y ≡ᵇ d) false q)
  frameI (vpushz p k)   e m y q = mb-frame _ e (faultM m) y (λ x → refl) (e p)
  frameI (vtake d k)    e m y q = set-miss e d _ y (∨-l (y ≡ᵇ d) false q)
  frameI (vgive s k)    e m y q = mb-frame _ e (faultM m) y (λ x → refl) (e s)
  frameI (vbump d k)    e m y q = set-miss e d _ y (∨-l (y ≡ᵇ d) false q)
  frameI (vbumpt d k)   e m y q = set-miss e d _ y (∨-l (y ≡ᵇ d) false q)
  frameI vfits          e m y q = refl
  frameI (vroom n)      e m y q = refl
  frameI (vkeep s)      e m y q = mb-frame _ e (faultM m) y (λ x → refl) (e s)
  frameI (vlit d v)     e m y q = set-miss e d _ y (∨-l (y ≡ᵇ d) false q)
  frameI (vtag d t)     e m y q = set-miss e d _ y (∨-l (y ≡ᵇ d) false q)
  frameI (vcode d ℓ)    e m y q = set-miss e d _ y (∨-l (y ≡ᵇ d) false q)
  frameI (vop s as rs)  e m y q = mb-frame _ e (faultM m) y (λ ws → sets-miss e rs _ y q) (gets e as)
  frameI (vnz d s)      e m y q = mb-frame _ e (faultM m) y (λ x → set-miss e d _ y (∨-l (y ≡ᵇ d) false q)) (e s)
  frameI (vz d s)       e m y q = mb-frame _ e (faultM m) y (λ x → set-miss e d _ y (∨-l (y ≡ᵇ d) false q)) (e s)
  frameI (vcall f as rs)    e m y q = refl
  frameI (vcallt f as rs)   e m y q = refl
  frameI (vcallc c w as rs) e m y q = refl

  ptI : ∀ j e e′ m → Agree (useI j) e e′ → ∀ y → e y ≡ e′ y → proj₁ (stepI j e m) y ≡ proj₁ (stepI j e′ m) y
  ptI (vmov d s)     e e′ m a y yq = at-pt (λ x → set e d x , m) (λ x → set e′ d x , m) e e′ (faultM m) y (agree-hd a) yq (λ x → set-pt e e′ d x y yq)
  ptI (vld d p k)    e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → set-pt e e′ d _ y yq)
  ptI (vst p k s)    e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → at-pt _ _ e e′ (faultM m) y (agree-hd (agree-tl a)) yq (λ z → yq))
  ptI (vaddr d p k)  e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → set-pt e e′ d _ y yq)
  ptI (valloc d k)   e e′ m a y yq = set-pt e e′ d _ y yq
  ptI (vfree p k)    e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → yq)
  ptI (vfreec f l k) e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → at-pt _ _ e e′ (faultM m) y (agree-hd (agree-tl a)) yq (λ z → yq))
  ptI (vpush s)      e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → yq)
  ptI (vpop d)       e e′ m a y yq = set-pt e e′ d _ y yq
  ptI (vpushz p k)   e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → yq)
  ptI (vtake d k)    e e′ m a y yq = set-pt e e′ d _ y yq
  ptI (vgive s k)    e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → yq)
  ptI (vbump d k)    e e′ m a y yq = set-pt e e′ d _ y yq
  ptI (vbumpt d k)   e e′ m a y yq = set-pt e e′ d _ y yq
  ptI vfits          e e′ m a y yq = yq
  ptI (vroom n)      e e′ m a y yq = yq
  ptI (vkeep s)      e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → yq)
  ptI (vlit d v)     e e′ m a y yq = set-pt e e′ d _ y yq
  ptI (vtag d t)     e e′ m a y yq = set-pt e e′ d _ y yq
  ptI (vcode d ℓ)    e e′ m a y yq = set-pt e e′ d _ y yq
  ptI (vop s as rs)  e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (gets-agree as a) yq (λ ws → sets-pt e e′ rs _ y yq)
  ptI (vnz d s)      e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → set-pt e e′ d _ y yq)
  ptI (vz d s)       e e′ m a y yq = at-pt _ _ e e′ (faultM m) y (agree-hd a) yq (λ x → set-pt e e′ d _ y yq)
  ptI (vcall f as rs)    e e′ m a y yq = yq
  ptI (vcallt f as rs)   e e′ m a y yq = yq
  ptI (vcallc c w as rs) e e′ m a y yq = yq

  memI : ∀ j e e′ m → Agree (useI j) e e′ → proj₂ (stepI j e m) ≡ proj₂ (stepI j e′ m)
  memI (vmov d s)     e e′ m a = at-mem (λ x → set e d x , m) (λ x → set e′ d x , m) e e′ (faultM m) (agree-hd a) (λ x → refl)
  memI (vld d p k)    e e′ m a = u1-mem e e′ m d p _ (agree-hd a)
  memI (vst p k s)    e e′ m a = u00-mem e e′ m p s _ (agree-hd a) (agree-hd (agree-tl a))
  memI (vaddr d p k)  e e′ m a = u1-mem e e′ m d p _ (agree-hd a)
  memI (valloc d k)   e e′ m a = refl
  memI (vfree p k)    e e′ m a = u0-mem e e′ m p _ (agree-hd a)
  memI (vfreec f l k) e e′ m a = u00-mem e e′ m f l _ (agree-hd a) (agree-hd (agree-tl a))
  memI (vpush s)      e e′ m a = u0-mem e e′ m s _ (agree-hd a)
  memI (vpop d)       e e′ m a = refl
  memI (vpushz p k)   e e′ m a = u0-mem e e′ m p _ (agree-hd a)
  memI (vtake d k)    e e′ m a = refl
  memI (vgive s k)    e e′ m a = u0-mem e e′ m s _ (agree-hd a)
  memI (vbump d k)    e e′ m a = refl
  memI (vbumpt d k)   e e′ m a = refl
  memI vfits          e e′ m a = refl
  memI (vroom n)      e e′ m a = refl
  memI (vkeep s)      e e′ m a = u0-mem e e′ m s _ (agree-hd a)
  memI (vlit d v)     e e′ m a = refl
  memI (vtag d t)     e e′ m a = refl
  memI (vcode d ℓ)    e e′ m a = refl
  memI (vop s as rs)  e e′ m a = at-mem _ _ e e′ (faultM m) (gets-agree as a) (λ ws → refl)
  memI (vnz d s)      e e′ m a = u1-mem e e′ m d s _ (agree-hd a)
  memI (vz d s)       e e′ m a = u1-mem e e′ m d s _ (agree-hd a)
  memI (vcall f as rs)    e e′ m a = refl
  memI (vcallt f as rs)   e e′ m a = refl
  memI (vcallc c w as rs) e e′ m a = refl
