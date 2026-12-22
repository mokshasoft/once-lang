-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.Image.UniverseRun (was `KeysRun`, T4b) — plan 0.146 B1.4b, part 1 (the run): the image of a
-- program STAYS INSIDE its finite universe (`Keys`).
--
-- A cell's code word is its `Lam`; a ν's cell holds its coalgebra and seed.
-- What the image will call through them (`icall`, `ccopy`, `cfree`, `iobs`,
-- …) is named by the cell, not by the code, so the invariant is on values
-- too: every closure's body and environment type, every ν's seed, are in the
-- universe. Every step keeps it (`keep`): the code, the return stack and the
-- configuration. So the lowering may number `allK` into labels and every
-- call it ever makes lands on a block it emitted.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ)
open import Data.List.Base using (List; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Maybe.Base using (just; nothing)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; subst; sym)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base)

module Once.LinCore.Image.UniverseRun
  (fmt : TargetNum) (ans : FFIAnswers)
  (bw : Base → ℕ)
  where

open import Once.LinCore.Core.Syntax fmt
open import Once.LinCore.Core.FlatTypes using (funit; fvoid; fw; _f*_; _f+_; Base)
open import Once.LinCore.Core.Meaning fmt ans
open import Once.LinCore.Events.Semantics fmt ans bw
open import Once.LinCore.Core.Values fmt bw
open import Once.LinCore.Image.Configurations fmt bw using (_∣_; Stk; Slots; see; Cfg; start)
open import Once.LinCore.Image.Machine fmt bw
open BSig using (top)
open import Once.LinCore.Image.Run fmt ans bw
open import Once.LinCore.Image.Pointwise fmt ans bw using (PwE; PwS; PwC; pw-see; pw-shuffle)
open import Once.LinCore.Image.Simulation fmt ans bw using (StepsI; done; _⟫_)
open import Once.LinCore.Image.Universe fmt bw
open Univ using (tys; nus; cts; lct)
open import Data.Bool.Base using (true; T)
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV; isSwap; is-inr; is-inl)

module Keep (U : Univ) where
  open In U

  ----------------------------------------------------------------------
  -- 1. VALUES INSIDE: their closures' code and environment types, their
  -- ν's seeds.
  ----------------------------------------------------------------------

  LamIn : ∀ {k g X A B} → Lam k g X A B → Set
  LamIn (c1 {X = X} ds b γ) = (_ , kbody1 ds b γ) ∈ allK U × X ∈ cts U
  LamIn (cω {g = g} {X = X} {A} {B} ds b γ) =
    (lct U (Fn many g A B) ≡ true → (_ , kbodyω ds b γ) ∈ allK U) × X ∈ cts U × (_ , kbody1 ds (ownω b) (own-gdb b γ)) ∈ allK U
  LamIn (cωᶜ {g = g} {X = X} {A} {B} ds b₀ γ) =
    (lct U (Fn many g A B) ≡ true → (_ , kbodyω ds (cin b₀) (cin-gd b₀ γ)) ∈ allK U) × X ∈ cts U × (_ , kbody1 ds b₀ γ) ∈ allK U

  lam-X : ∀ {k g X A B} (lam : Lam k g X A B) → LamIn lam → X ∈ cts U
  lam-X (c1 ds b γ) (_ , x) = x
  lam-X (cω ds b γ) (_ , x , _) = x
  lam-X (cωᶜ ds b₀ γ) (_ , x , _) = x

  vinAt : PwAt
  vinAt = record { atμ = λ F i P → P ; atfn = λ i c P → LamIn c × P ; atν = λ F S i P → (F , S) ∈ nus U × P
                 ; unμ = λ p → p ; unfn = λ (_ , p) → p ; unν = λ (_ , p) → p 
                 ; atb = λ _ → ⊤ ; atlit = λ _ → tt }

  VIn : ∀ {A} → MV A → Set
  VIn = Pw vinAt

  -- ★ D510 (b): the value half, pointwise (`Image.Pointwise`); a saved frame's code is the code half
  SIn : ∀ {S} → Stk S → Set
  SIn = PwS vinAt

  EIn : ∀ {Es} → Slots Es → Set
  EIn = PwE vinAt

  MIn : ∀ {sh} → Cfg sh → Set
  MIn = PwC vinAt

  -- a saved frame: its continuation and its configuration
  RIn : ∀ {U′ T} → Ret U′ T → Set
  RIn []ʳ             = ⊤
  RIn (frm k es os r) = CIn k × EIn es × SIn os × RIn r
  RIn (k ∷ⁱ r)        = CIn k × RIn r

  see-in : ∀ {E Es} (es : Slots (E ∷ Es)) → EIn es → VIn (see es)
  see-in = pw-see vinAt

  -- a called block's frame sees the caller's top view
  topv-in : ∀ t {Es} (es : Slots (t ⊳ Es)) → EIn es → EIn (topv t es)
  topv-in nothing  es E = tt
  topv-in (just X) es E = see-in es E , tt

  -- what a view sees, through an equation
  seen : ∀ {E Es} {es : Slots (E ∷ Es)} {v : MV E} → see es ≡ v → EIn es → VIn v
  seen {es = es} eq E = subst VIn eq (see-in es E)

  tag-in : ∀ {l X} F (x : MV (LF∙ F X)) → VIn x → VIn (tag {l = l} F x)
  tag-in = pw-tag vinAt

  -- (D505: a value moved across its layer's equation is as inside)
  vin-subst : ∀ {A B} (e : A ≡ B) (x : MV A) → VIn x → VIn (subst MV e x)
  vin-subst refl x p = p

  mvF-in : ∀ a (y : ⟦ a ⟧f) → VIn (mvF a y)
  mvF-in funit    y        = tt
  mvF-in fvoid    ()
  mvF-in (fw b)   y        = tt
  mvF-in (a f* b) (x , y)  = mvF-in a x , mvF-in b y
  mvF-in (a f+ b) (inj₁ x) = mvF-in a x
  mvF-in (a f+ b) (inj₂ y) = mvF-in b y

  -- ★ a `prim` keeps its operand inside: a closure or a ν it builds is named
  -- ★ D513: a copy's cells are the original's but their ids (keys are by type and term)
  vin-copy : ∀ {A} (v : MV A) n → VIn v → VIn (proj₁ (copy v n))
  vin-copy mone          n p        = tt
  vin-copy (mpair a b)   n (pa , pb) = vin-copy a n pa , vin-copy b (proj₁ (proj₂ (copy a n))) pb
  vin-copy (minl a)      n p        = vin-copy a n p
  vin-copy (minr b)      n p        = vin-copy b n p
  vin-copy (mbase x)     n p        = tt
  vin-copy (mmu i v)     n p        = vin-copy v n p
  vin-copy (mct x)       n p        = vin-copy x n p
  vin-copy (mfn i c x)   n (lc , p) = lc , vin-copy x n p
  vin-copy (mnu i q)     n (m , p)  = m , vin-copy q n p

  -- a case in the universe is Bool's braiding: its arms are the injections
  swap-arms : ∀ {Γ} {ds : Defs Γ} {E A B C} {f : Tm Γ E A C} {g : Tm Γ E B C} (s : SwapV f g) → T (isSwap s)
            → PrimIn ds f × PrimIn ds g
  swap-arms (sw is-inr is-inl) _ = tt , tt
  swap-arms nsw ()

  prim-in : ∀ {Γ} {ds : Defs Γ} {E A B} {g : Tm Γ E A B} {e v w n n′ t}
          → Run ds g e v n (gives w n′) t → PrimIn ds g → VIn v → VIn w
  prim-in (r-tmp run _ _) p v = prim-in run p v
  prim-in (r-move π) p v = pw-mv vinAt π v
  prim-in r-drop p v             = tt
  prim-in r-In  p v              = v
  prim-in r-Outμ p v             = v
  prim-in r-lam  p v             = p , v
  prim-in r-lamω p v             = p , v
  prim-in r-lamωᶜ p v            = p , v
  prim-in r-unf  p v             = proj₁ p , v
  prim-in (r-op {s = s} {y = y} _) p v = mvF-in (scod s) y
  prim-in (r-∘ _ _) () v
  prim-in (r-⊗ _ _) () v
  prim-in r-dup () v
  prim-in {ds = ds} {g = lcase f g} (r-case₁ r) p v = prim-in r (proj₁ (swap-arms {ds = ds} (swapV f g) p)) v
  prim-in {ds = ds} {g = lcase f g} (r-case₂ r) p v = prim-in r (proj₂ (swap-arms {ds = ds} (swapV f g) p)) v
  prim-in (r-app _ _) () v
  prim-in (r-cata _ _ _) () v
  prim-in (r-cata-reuse _ _) () v
  prim-in (r-lend _) () v
  prim-in (r-lift _) () v
  prim-in (r-fst _) () v
  prim-in (r-snd _) () v
  prim-in (r-caseE₁ _) () v
  prim-in (r-caseE₂ _) () v
  prim-in (r-out _) () v
  prim-in r-copy () v
  prim-in (r-bapp _ _) () v
  prim-in (r-ev _) () v
  prim-in (r-bev _) () v
  prim-in (r-nout _) () v
  prim-in (r-iter _ _) () v

  ----------------------------------------------------------------------
  -- 2. ★ EVERY STEP STAYS INSIDE (given the universe's blocks are, and a
  -- ν's cell type is among its types).
  ----------------------------------------------------------------------

  module Steps (blk : ∀ {κ} → κ ∈ allK U → BIn κ)
               (ncty : ∀ {F S} → (F , S) ∈ nus U → cty (F , S) ∈ cts U) where

    keep : ∀ {T sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m m′ n n′ t}
         → StepI c r m n t c′ r′ m′ n′ → CIn c → RIn r → MIn m → CIn c′ × RIn r′ × MIn m′
    keep (i-shuffle s) (_ , ck) R M = ck , R , pw-shuffle vinAt s M
    keep (i-xchg {e = e} (xg {v = v} {w = w})) (_ , ck) R (E , a , b , os) = ck , R , E , vin-subst (sym e) w b , vin-subst e v a , os
    keep (i-lcopy {es = es} {n = n} _) (_ , ck) R (E , _ , os) = ck , R , E , vin-copy (see es) n (see-in es E) , os
    keep (i-prim run) (p , ck) R (E , v , os)   = ck , R , E , prim-in run p v , os
    keep (i-opend _) (_ , ck) R (E , v , os)    = tt , R , E , os
    -- (D480: the one-shot closure of the owned body: its body's key, the owned one)
    keep (i-oncify {lam = cω ds b γ}) (_ , ck) R (E , (((kb , xt , ko) , vx) , va) , os) = ck , R , E , (((ko , xt) , vx) , va) , os
    keep (i-oncify {lam = cωᶜ ds b₀ γ}) (_ , ck) R (E , (((kb , xt , ko) , vx) , va) , os) = ck , R , E , (((ko , xt) , vx) , va) , os
    keep i-case₁  (c₁ , _) R (E , a , os)       = c₁ , R , E , a , os
    keep i-case₂  (_ , c₂) R (E , b , os)       = c₂ , R , E , b , os
    keep (i-ecase₁ eq) (c₁ , _) R (E , os)      = c₁ , R , (seen eq E , E) , os
    keep (i-ecase₂ eq) (_ , c₂) R (E , os)      = c₂ , R , (seen eq E , E) , os
    keep (i-call {σ = σ} {es = es}) (κ , ck) R (E , a , os) = blk κ , (ck , E , os , R) , topv-in (top σ) es E , a , tt
    keep i-ret    _ (ck , E , os , R) (_ , b , _) = ck , R , E , b , os
    keep i-reti   _ (ck , R) M                  = ck , R , M
    keep i-loop   (cb , ck) R M                 = cb , ((ck , cb , ck) , R) , M
    -- ★ a dispatch: the trampoline the cell names (D436) calls a block the
    -- cell's values name
    keep (i-icall {lam = c1 ds b γ}) (_ , ck) R (E , ((l , x) , a) , os) =
      (tt , proj₁ l , tt) , (ck , E , os , R) , tt , ((l , x) , a) , tt
    keep (i-icallω {lam = cω ds b γ} {es = es} eq) (lc , ck) R (E , a , os) =
      (tt , proj₁ (proj₁ (seen eq E)) lc , tt , tt) , (ck , E , os , R) , (see-in es E , tt) , a , tt
    keep (i-icallω {lam = cωᶜ ds b₀ γ} {es = es} eq) (lc , ck) R (E , a , os) =
      (tt , proj₁ (proj₁ (seen eq E)) lc , tt , tt) , (ck , E , os , R) , (see-in es E , tt) , a , tt
    keep i-iobs (o , ck) R (E , (n , p) , os) = (tt , inO o n , tt) , (ck , E , os , R) , tt , (n , p) , tt
    keep (i-ccopy {lam = lam} {es = es} eq) (_ , ck) R (E , _ , os) =
      (tt , inCc (lam-X lam (proj₁ (seen eq E))) , tt , tt , tt) , (ck , E , os , R) , (see-in es E , tt) , tt , tt
    keep (i-ncopy {es = es} eq) (_ , ck) R (E , _ , os) =
      (tt , inCc (ncty (proj₁ (seen eq E))) , tt , tt , tt) , (ck , E , os , R) , (see-in es E , tt) , tt , tt
    keep (i-cfree {lam = lam}) (_ , ck) R (E , (l , x) , os) = (tt , inFc (lam-X lam l) , tt) , (ck , E , os , R) , tt , (l , x) , tt
    keep i-nfree  (_ , ck) R (E , (n , p) , os) = (tt , inFc (ncty n) , tt) , (ck , E , os , R) , tt , (n , p) , tt
    -- a trampoline's cell part
    keep i-open1  (_ , ck) R (E , ((l , x) , a) , os) = ck , R , E , (x , a) , os
    keep i-nopen  (_ , ck) R (E , (n , p) , os) = ck , R , E , p , os
    keep (i-reclose eq) (_ , ck) R (E , x′ , os)  = ck , R , E , (proj₁ (seen eq E) , x′) , os
    keep (i-recloseν eq) (_ , ck) R (E , p′ , os) = ck , R , E , (proj₁ (seen eq E) , p′) , os
    keep i-fopen  (_ , ck) R (E , (l , x) , os) = ck , R , E , x , os
    keep i-fopenν (_ , ck) R (E , (n , p) , os) = ck , R , E , p , os

    keeps : ∀ {T sh U′ sh′ U″} {c : Codeᴵ sh U′} {r : Ret U′ T} {c′ : Codeᴵ sh′ U″} {r′ : Ret U″ T} {m m′ n n′ t}
          → StepsI c r m n t c′ r′ m′ n′ → CIn c → RIn r → MIn m → CIn c′ × RIn r′ × MIn m′
    keeps done C R M = C , R , M
    keeps (s ⟫ st) C R M = let (C′ , R′ , M′) = keep s C R M in keeps st C′ R′ M′

------------------------------------------------------------------------
-- 3. ★ A PROGRAM'S IMAGE STAYS INSIDE ITS UNIVERSE, at every configuration
-- it reaches: the code, the return stack and every value.
------------------------------------------------------------------------

module ProgramRun {Γ} (ds : Defs Γ) (f : LTm Γ One One) where
  open Program ds f
  open In U using (CIn)
  open Keep U

  open Steps blocks-in ncty

  inside : ∀ {sh U′} {c′ : Codeᴵ sh U′} {r′ : Ret U′ (One ∷ [] ∣ One ∷ [])} {m′ n′ mt}
         → StepsI (compᴵ ds f end) ([]ʳ {T = One ∷ [] ∣ One ∷ []}) start 0 mt c′ r′ m′ n′
         → CIn c′ × RIn r′ × MIn m′
  inside st = keeps st (start-in tt) tt ((tt , tt) , tt , tt)
