-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedTwin — plan 0.159 step 4a (3e): THE EMITTED PROGRAM AND THE PLAIN ONE, INSTRUCTION FOR
-- INSTRUCTION. `FramedChain.carry` takes a chain of the plain program `P` to the emitted one `R` where, at each pc of the
-- function, `R` has the instruction that fits `P`'s and the run stays in the function (`Twin`). Here `Twin` of a function's body
-- `t`, at the same pcs in both, from a check of the code emitted (`bodyB`, as `bareAt` and `FramedCheck.oneB` are): every
-- instruction of a form `viaF` turns into one, every jump to a label of the body, and no running off its end.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedTwin (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                          (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) (FR : ℕ) where

open import Data.Nat.Properties using (+-suc)
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not)
open import Data.Bool.ListAction using (all)
open import Data.List.Base using ([]; _∷_; _++_; length; concatMap)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (LabelId; _≡ᵇᴵ_; ≡ᵇᴵ-true)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Machine.LabelCount {FS} using (cnt; cnt-find)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames)
open import Once.LinCore.VCode.Emit.FramedCode fmt {FS} ldConst k ro H FR using (One; o-get; o-put; o-reg; o-tag; o-const; o-code; o-addr; o-ld; o-st; o-alloc; o-bumpt; o-chain; o-z; o-bit; o-sig)
open import Once.LinCore.VCode.Emit.FramedCheck fmt {FS} ldConst k ro H FR using (oneB; one-ok)
import Once.LinCore.VCode.Emit.FramedChain
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (viaF)
open FlatMachine {FS} using (fetch; find-label; fl-go; fl-at; label-of?; lab-eq)

----------------------------------------------------------------------
-- ★ the labels: where the two programs agree on them, instruction for instruction, a jump lands at the same pc
----------------------------------------------------------------------

data Mates : AbstractTrace → AbstractTrace → Set where
  []  : Mates [] []
  _∷_ : ∀ {i i′ P R} → label-of? i′ ≡ label-of? i → Mates P R → Mates (i ∷ P) (i′ ∷ R)

mates-refl : ∀ t → Mates t t
mates-refl []      = []
mates-refl (i ∷ t) = refl ∷ mates-refl t

mates-++ : ∀ {P R Q S} → Mates P R → Mates Q S → Mates (P ++ Q) (R ++ S)
mates-++ []       n = n
mates-++ (e ∷ m) n = e ∷ mates-++ m n

scan-eq : ∀ {P R} → Mates P R → ∀ l n → fl-go R l n ≡ fl-go P l n
scan-eq []                          l n = refl
scan-eq (_∷_ {i} {i′} {P} {R} e m) l n = trans (cong (λ x → fl-at x R l n) e) (at (label-of? i))
  where
    at : ∀ x → fl-at x R l n ≡ fl-at x P l n
    at (just h) = match (h ≡ᵇᴵ l)
      where
        match : ∀ b → FlatMachine.fl-label-match {FS} b R l n ≡ FlatMachine.fl-label-match {FS} b P l n
        match true  = refl
        match false = scan-eq m l (suc n)
    at nothing  = scan-eq m l (suc n)

find-eq : ∀ {P R} → Mates P R → ∀ l → find-label R l ≡ find-label P l
find-eq m l = scan-eq m l 0

----------------------------------------------------------------------
-- ★ the body's forms, decided on the code emitted
----------------------------------------------------------------------

-- a push, a pop, the return: no step of a chain carried (`FramedPush` steps them)
data Move : AbstractInstr → Set where
  m-push : ∀ r   → Move (instr-ctrl (c-push r))
  m-keep : ∀ r   → Move (instr-ctrl (c-keep r))
  m-at   : ∀ r j → Move (instr-ctrl (c-push-at r j))
  m-pop  : ∀ r   → Move (instr-ctrl (c-pop r))
  m-ret  : ∀ b   → Move (instr-ctrl (c-ret b))

Has : AbstractTrace → LabelId → Set
Has t l = Σ ℕ λ p → fetch t p ≡ just (instr-ctrl (c-label l))

data Form (t : AbstractTrace) : AbstractInstr → Set where
  s-one : ∀ {i} → One i → Form t i
  s-lab : ∀ l → Form t (instr-ctrl (c-label l))
  s-jmp : ∀ l → Has t l → Form t (instr-ctrl (c-jmp l))
  s-br  : ∀ c z l → Has t l → Form t (instr-ctrl (c-branch-reg c z l))
  s-mv  : ∀ {i} → Move i → Form t i

-- an instruction past which the next one runs
flows : AbstractInstr → Bool
flows (instr-ctrl (c-jmp _))       = false
flows (instr-ctrl (c-ret _))       = false
{-# CATCHALL #-}
flows _                            = true

-- the body's last runs on to none
stops : AbstractTrace → Bool
stops []          = true
stops (i ∷ [])    = not (flows i)
stops (i ∷ j ∷ t) = stops (j ∷ t)

on : ∀ t → stops t ≡ true → ∀ j {i} → fetch t j ≡ just i → flows i ≡ true → suc j < length t
on (i ∷ [])    s zero    refl f = f≢t (trans (sym s) (cong not f))
  where
    f≢t : true ≡ false → 1 < 1
    f≢t ()
on (i ∷ [])    s (suc j) ()   f
on (i ∷ x ∷ t) s zero    e    f = s≤s (s≤s z≤n)
on (i ∷ x ∷ t) s (suc j) e    f = s≤s (on (x ∷ t) s j e f)

-- each form is one instruction emitted, its label kept
single : ∀ {t i} → Form t i → Σ AbstractInstr λ i′ → (viaF i ≡ i′ ∷ []) × (label-of? i′ ≡ label-of? i)
single (s-one (o-get j r _ _))     = _ , refl , refl
single (s-one (o-put r j _))       = _ , refl , refl
single (s-one (o-reg r′ r _))      = _ , refl , refl
single (s-one (o-tag n r _))       = _ , refl , refl
single (s-one (o-const p v r _))   = _ , refl , refl
single (s-one (o-code ℓ r _))      = _ , refl , refl
single (s-one (o-addr r′ j r _))   = _ , refl , refl
single (s-one (o-ld r′ j r _))     = _ , refl , refl
single (s-one (o-st r r′ j))       = _ , refl , refl
single (s-one (o-alloc r n _))     = _ , refl , refl
single (s-one (o-bumpt r n _))     = _ , refl , refl
single (s-one (o-chain n f l))     = _ , refl , refl
single (s-one o-z)                 = _ , refl , refl
single (s-one (o-bit d _))         = _ , refl , refl
single (s-one (o-sig si as d _))   = _ , refl , refl
single (s-lab l)                   = _ , refl , refl
single (s-jmp l _)                 = _ , refl , refl
single (s-br c z l _)              = _ , refl , refl
single (s-mv (m-push r))           = _ , refl , refl
single (s-mv (m-keep r))           = _ , refl , refl
single (s-mv (m-at r j))           = _ , refl , refl
single (s-mv (m-pop r))            = _ , refl , refl
single (s-mv (m-ret b))            = _ , refl , refl

-- ★ a body of these forms, its jumps to labels of `u` (the whole body)
Forms : AbstractTrace → AbstractTrace → Set
Forms u t = ∀ j {i} → fetch t j ≡ just i → Form u i

-- …decided
isL : Maybe LabelId → LabelId → Bool
isL nothing  l = false
isL (just m) l = m ≡ᵇᴵ l

hasB : AbstractTrace → LabelId → Bool
hasB []      l = false
hasB (x ∷ t) l = isL (label-of? x) l ∨ hasB t l

formB : AbstractTrace → AbstractInstr → Bool
formB u (instr-ctrl (c-label l))          = true
formB u (instr-ctrl (c-jmp l))            = hasB u l
formB u (instr-ctrl (c-branch-reg c z l)) = hasB u l
formB u (instr-ctrl (c-push r))           = true
formB u (instr-ctrl (c-keep r))           = true
formB u (instr-ctrl (c-push-at r j))      = true
formB u (instr-ctrl (c-pop r))            = true
formB u (instr-ctrl (c-ret b))            = true
{-# CATCHALL #-}
formB u i                                 = oneB i

-- ★ the check of a body
bodyB : AbstractTrace → Bool
bodyB t = all (formB t) t ∧ stops t

has-ok : ∀ t l → hasB t l ≡ true → Has t l
has-ok (x ∷ t) l e = at (label-of? x) refl e
  where
    later : Has t l → Has (x ∷ t) l
    later (p , q) = suc p , q
    at : ∀ o → label-of? x ≡ o → (isL o l ∨ hasB t l) ≡ true → Has (x ∷ t) l
    at nothing  q e′ = later (has-ok t l e′)
    at (just m) q e′ = here (m ≡ᵇᴵ l) refl e′
      where
        here : ∀ b → (m ≡ᵇᴵ l) ≡ b → (b ∨ hasB t l) ≡ true → Has (x ∷ t) l
        here true  d _  = 0 , cong just (trans (lab-eq x m q) (cong (λ z → instr-ctrl (c-label z)) (≡ᵇᴵ-true m l d)))
        here false d e″ = later (has-ok t l e″)

form-ok : ∀ u i → formB u i ≡ true → Form u i
form-ok u (instr-ctrl (c-label l))          e = s-lab l
form-ok u (instr-ctrl (c-jmp l))            e = s-jmp l (has-ok u l e)
form-ok u (instr-ctrl (c-branch-reg c z l)) e = s-br c z l (has-ok u l e)
form-ok u (instr-ctrl (c-push r))           e = s-mv (m-push r)
form-ok u (instr-ctrl (c-keep r))           e = s-mv (m-keep r)
form-ok u (instr-ctrl (c-push-at r j))      e = s-mv (m-at r j)
form-ok u (instr-ctrl (c-pop r))            e = s-mv (m-pop r)
form-ok u (instr-ctrl (c-ret b))            e = s-mv (m-ret b)
form-ok u (instr-load s r)                  e = s-one (one-ok _ e)
form-ok u (instr-store r p)                 e = s-one (one-ok _ e)
form-ok u (instr-alloc-heap r n)            e = s-one (one-ok _ e)
form-ok u (instr-reg-op o)                  e = s-one (one-ok _ e)
form-ok u (instr-free-chain n f l)          e = s-one (one-ok _ e)
form-ok u (instr-list o)                    e = s-one (one-ok _ e)

body-ok : ∀ t → bodyB t ≡ true → Forms t t × stops t ≡ true
body-ok t e = at t (∧-l e) , ∧-r (all (formB t) t) e
  where
    ∧-l : ∀ {a b} → (a ∧ b) ≡ true → a ≡ true
    ∧-l {true} _ = refl
    ∧-r : ∀ a {b} → (a ∧ b) ≡ true → b ≡ true
    ∧-r true q = q
    at : ∀ v → all (formB t) v ≡ true → Forms t v
    at (i ∷ v) q zero    refl = form-ok t i (∧-l q)
    at (i ∷ v) q (suc j) f    = at v (∧-r (formB t i) q) j f

private
  tail : ∀ {u i t} → Forms u (i ∷ t) → Forms u t
  tail F j = F (suc j)

body-mates : ∀ {u} t → Forms u t → Mates t (concatMap viaF t)
body-mates []      F = []
body-mates (i ∷ t) F = subst (λ v → Mates (i ∷ t) (v ++ concatMap viaF t)) (sym (proj₁ (proj₂ (single (F 0 refl)))))
                         (proj₂ (proj₂ (single (F 0 refl))) ∷ body-mates t (tail F))

-- the instruction emitted for the one at `j`, at `j`
via-at : ∀ {u} t → Forms u t → ∀ j {i i′} → fetch t j ≡ just i → viaF i ≡ i′ ∷ [] → fetch (concatMap viaF t) j ≡ just i′
via-at (i ∷ t) F zero    refl v = cong (λ w → fetch (w ++ concatMap viaF t) 0) v
via-at (i ∷ t) F (suc j) e    v =
  trans (cong (λ w → fetch (w ++ concatMap viaF t) (suc j)) (proj₁ (proj₂ (single (F 0 refl))))) (via-at t (tail F) j e v)

----------------------------------------------------------------------
-- ★★ THE TWIN
----------------------------------------------------------------------

-- the pcs of a stretch of `n` from `a`
In : ℕ → ℕ → ℕ → Set
In a n pc = Σ ℕ λ j → (j < n) × (pc ≡ a + j)

module _ (A : Frames) (P R : AbstractTrace) (a : ℕ) (t : AbstractTrace) where
  open Once.LinCore.VCode.Emit.FramedChain fmt {FS} ldConst k ro H FR A P R (In a (length t)) using (Fit; f-one; f-label; f-jmp; f-br; f-move; Twin)

  private
    fetched : ∀ t′ p {i} → fetch t′ p ≡ just i → p < length t′
    fetched (x ∷ t′) zero    e = s≤s z≤n
    fetched (x ∷ t′) (suc p) e = s≤s (fetched t′ p e)

    just-inj : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
    just-inj refl = refl

  twin : Mates P R → At P a t → At R a (concatMap viaF t) → Forms t t → stops t ≡ true
       → (∀ l → Has t l → cnt l P ≤ 1) → Twin
  twin m p r F s u .(a + j) {i} (j , j< , refl) e = by (get t j j<)
    where
      get : ∀ t′ j′ → j′ < length t′ → Σ AbstractInstr λ x → fetch t′ j′ ≡ just x
      get (x ∷ t′) zero     _       = x , refl
      get (x ∷ t′) (suc j′) (s≤s l) = get t′ j′ l

      next : ∀ {x} → fetch t j ≡ just x → flows x ≡ true → In a (length t) (suc (a + j))
      next q f = suc j , on t s j q f , sym (+-suc a j)

      lands : ∀ l → Has t l → ∀ q → find-label P l ≡ just q → In a (length t) q
      lands l h@(x , g) q w = x , fetched t x g , just-inj (trans (sym w) (cnt-find l P 0 (a + x) (u l h) (p x _ g)))

      at-R : ∀ {x x′} → fetch t j ≡ just x → viaF x ≡ x′ ∷ [] → fetch R (a + j) ≡ just x′
      at-R q v = r j _ (via-at t F j q v)

      fit : ∀ {x} → fetch t j ≡ just x → Form t x → Fit (a + j) x
      fit q (s-one o)       = f-one o (proj₁ (proj₂ S)) (at-R q (proj₁ (proj₂ S))) (next q (flow o))
        where
          S = single {t} (s-one o)
          flow : ∀ {x} → One x → flows x ≡ true
          flow (o-get j r _ _)   = refl
          flow (o-put r j _)     = refl
          flow (o-reg r′ r _)    = refl
          flow (o-tag n r _)     = refl
          flow (o-const p v r _) = refl
          flow (o-code ℓ r _)    = refl
          flow (o-addr r′ j r _) = refl
          flow (o-ld r′ j r _)   = refl
          flow (o-st r r′ j)     = refl
          flow (o-alloc r n _)   = refl
          flow (o-bumpt r n _)   = refl
          flow (o-chain n f l)   = refl
          flow o-z               = refl
          flow (o-bit d _)       = refl
          flow (o-sig si as d _) = refl
      fit q (s-lab l)        = f-label (at-R q refl) (next q refl)
      fit q (s-jmp l h)      = f-jmp (at-R q refl) (find-eq m l) (lands l h)
      fit q (s-br c z l h)   = f-br (at-R q refl) (find-eq m l) (lands l h) (next q refl)
      fit q (s-mv (m-push r)) = f-move refl
      fit q (s-mv (m-keep r)) = f-move refl
      fit q (s-mv (m-at r j)) = f-move refl
      fit q (s-mv (m-pop r))  = f-move refl
      fit q (s-mv (m-ret b))  = f-move refl

      by : Σ AbstractInstr (λ x → fetch t j ≡ just x) → Fit (a + j) i
      by (x , q) = subst (Fit (a + j)) (just-inj (trans (sym (p j x q)) e)) (fit q (F j q))

  -- ★ a push, a pop, the return: in the emitted program as they are
  twin-move : At P a t → At R a (concatMap viaF t) → Forms t t → ∀ {pc i} → In a (length t) pc → fetch P pc ≡ just i → Move i → fetch R pc ≡ just i
  twin-move p r F {i = i} (j , j< , refl) e mv = r j _ (via-at t F j at-t (as-is mv))
    where
      as-is : ∀ {x} → Move x → viaF x ≡ x ∷ []
      as-is (m-push r)  = refl
      as-is (m-keep r)  = refl
      as-is (m-at r j)  = refl
      as-is (m-pop r)   = refl
      as-is (m-ret b)   = refl
      get : ∀ t′ j′ → j′ < length t′ → Σ AbstractInstr λ x → fetch t′ j′ ≡ just x
      get (x ∷ t′) zero     _       = x , refl
      get (x ∷ t′) (suc j′) (s≤s l) = get t′ j′ l
      at-t : fetch t j ≡ just i
      at-t = trans (proj₂ (get t j j<)) (trans (sym (p j _ (proj₂ (get t j j<)))) e)

  -- past an instruction that runs on, the run is still in the body
  twin-next : At P a t → stops t ≡ true → ∀ {pc i} → In a (length t) pc → fetch P pc ≡ just i → flows i ≡ true → In a (length t) (suc pc)
  twin-next p s {i = i} (j , j< , refl) e fl = suc j , on t s j at-t fl , sym (+-suc a j)
    where
      get : ∀ t′ j′ → j′ < length t′ → Σ AbstractInstr λ x → fetch t′ j′ ≡ just x
      get (x ∷ t′) zero     _       = x , refl
      get (x ∷ t′) (suc j′) (s≤s l) = get t′ j′ l
      at-t : fetch t j ≡ just i
      at-t = trans (proj₂ (get t j j<)) (trans (sym (p j _ (proj₂ (get t j j<)))) e)
