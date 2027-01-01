-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.Steady — plan 0.159 step 4a (3b) (x86-32's tree walks): ★ THE STEPS OF A CHAIN THAT MOVE THE
-- FRAMES. A call, an entry, a return, a push, a pop change which frame is the current one; every other instruction keeps it.
-- `shifts` counts them in a chain; it is at most the chain's control steps, so a straight run's has none (`straight-steady`).
-- `pushes` counts the pushes and the pops alone: a call's and a return's chain has none (`Crossed`),
-- any step's chain none once it went into another function (`Tame`). `enters` counts the entries: a call's chain alone has one.
-- A jump's and a branch's chain takes a control step and moves no frame (`Turn`), put together of pieces that move none (`Still`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Nat.Properties using (+-assoc; +-mono-≤; n≤0⇒n≡0; ≤-trans; m≤n+m; m≤m+n)
open import Data.Bool.Base using (Bool; true; false; if_then_else_)
open import Data.Unit.Base using (⊤; tt)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.VCode.Emit.StepKind using (Kind; still; words; back; into)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.FlatStepLemmas using (module FlatStepsAPI)
open import Once.Adequacy.FlatEvents using (module FlatEventTrace)

module Once.LinCore.VCode.Emit.Steady {FS : FrameSemantics} where

open FlatStepsAPI {FS} using (FlatSteps; FlatSteps-++; []; _∷_)
open FlatEventTrace {FS} using (ctrl-of; chain-ctrls; chain-ctrls-++)
open FlatMachine {FS} using (FlatState; module FlatState; flat-exec-instr; fetch)
open FlatState using (floc; fpc)
open LocState using (halted)

shift-of : AbstractInstr → ℕ
shift-of (instr-ctrl (c-label _))           = 0
shift-of (instr-ctrl (c-jmp _))             = 0
shift-of (instr-ctrl (c-branch-tag-zero _)) = 0
shift-of (instr-ctrl (c-branch-reg _ _ _))  = 0
{-# CATCHALL #-}
shift-of (instr-ctrl _)                     = 1
{-# CATCHALL #-}
shift-of _                                  = 0

shifts : ∀ {prog k fs fs′} → FlatSteps prog k fs fs′ → ℕ
shifts []                   = 0
shifts (_∷_ {i = i} _ rest) = shift-of i + shifts rest

shifts-++ : ∀ {prog k₁ k₂ fs₁ fs₂ fs₃} (xs : FlatSteps prog k₁ fs₁ fs₂) (ys : FlatSteps prog k₂ fs₂ fs₃)
          → shifts (FlatSteps-++ xs ys) ≡ shifts xs + shifts ys
shifts-++ []                   ys = refl
shifts-++ (_∷_ {i = i} _ xs) ys =
  trans (cong (shift-of i +_) (shifts-++ xs ys)) (sym (+-assoc (shift-of i) (shifts xs) (shifts ys)))

-- two that move none, one after the other
steady-++ : ∀ {prog k₁ k₂ fs₁ fs₂ fs₃} (xs : FlatSteps prog k₁ fs₁ fs₂) (ys : FlatSteps prog k₂ fs₂ fs₃)
          → shifts xs ≡ 0 → shifts ys ≡ 0 → shifts (FlatSteps-++ xs ys) ≡ 0
steady-++ xs ys p q = trans (shifts-++ xs ys) (cong₂ _+_ p q)

shift-≤ : ∀ i → shift-of i ≤ ctrl-of i
shift-≤ (instr-load _ _)                     = z≤n
shift-≤ (instr-store _ _)                    = z≤n
shift-≤ instr-call-closure                   = z≤n
shift-≤ (instr-sigop _)                      = z≤n
shift-≤ instr-save-closure-reg               = z≤n
shift-≤ (instr-alloc-heap _ _)               = z≤n
shift-≤ (instr-reg-op _)                     = z≤n
shift-≤ (instr-free-heap _)                  = z≤n
shift-≤ (instr-free-chain _ _ _)             = z≤n
shift-≤ (instr-room _)                       = z≤n
shift-≤ (instr-list _)                       = z≤n
shift-≤ (instr-ctrl (c-label _))             = z≤n
shift-≤ (instr-ctrl (c-jmp _))               = z≤n
shift-≤ (instr-ctrl (c-branch-tag-zero _))   = z≤n
shift-≤ (instr-ctrl (c-branch-reg _ _ _))    = z≤n
shift-≤ (instr-ctrl (c-entry _ _))           = s≤s z≤n
shift-≤ (instr-ctrl (c-start _ _))           = s≤s z≤n
shift-≤ (instr-ctrl c-leave)                 = s≤s z≤n
shift-≤ (instr-ctrl (c-call-fn _))           = s≤s z≤n
shift-≤ (instr-ctrl (c-ret _))               = s≤s z≤n
shift-≤ (instr-ctrl (c-push _))              = s≤s z≤n
shift-≤ (instr-ctrl (c-pop _))               = s≤s z≤n
shift-≤ (instr-ctrl (c-push-at _ _))         = s≤s z≤n
shift-≤ (instr-ctrl (c-keep _))              = s≤s z≤n
shift-≤ (instr-ctrl (c-call-top _))          = s≤s z≤n

shifts-≤ : ∀ {prog k fs fs′} (ch : FlatSteps prog k fs fs′) → shifts ch ≤ chain-ctrls ch
shifts-≤ []                   = z≤n
shifts-≤ (_∷_ {i = i} _ rest) = +-mono-≤ (shift-≤ i) (shifts-≤ rest)

-- ★ a run with no control step moves none
straight-steady : ∀ {prog k fs fs′} (ch : FlatSteps prog k fs fs′) → chain-ctrls ch ≡ 0 → shifts ch ≡ 0
straight-steady ch z = n≤0⇒n≡0 (subst (shifts ch ≤_) z (shifts-≤ ch))

-- ★ a chain that moves no frame
Still : AbstractTrace → ℕ → FlatState → FlatState → Set
Still prog n a b = Σ (FlatSteps prog n a b) λ ch → shifts ch ≡ 0

still-++ : ∀ {prog n m a b c} → Still prog n a b → Still prog m b c → Still prog (n + m) a c
still-++ (xs , p) (ys , q) = FlatSteps-++ xs ys , steady-++ xs ys p q

-- one step, its end given
still-step : ∀ {prog a b i} → halted (floc a) ≡ false → fetch prog (fpc a) ≡ just i → shift-of i ≡ 0
           → flat-exec-instr i prog a ≡ b → Still prog 1 a b
still-step h f z refl = (h , f) ∷ [] , trans (cong (_+ 0) z) refl

-- ★ … that takes a control step (a jump's, a branch's)
Turn : ∀ {prog n a b} → FlatSteps prog n a b → Set
Turn ch = (1 ≤ chain-ctrls ch) × (shifts ch ≡ 0)

turn-++ : ∀ {prog n m a b c} (s : Still prog n a b) {ys : FlatSteps prog m b c} → Turn ys → Turn (FlatSteps-++ (proj₁ s) ys)
turn-++ (xs , p) {ys} (le , q) =
  subst (1 ≤_) (sym (chain-ctrls-++ xs ys)) (≤-trans le (m≤n+m (chain-ctrls ys) (chain-ctrls xs))) , steady-++ xs ys p q

----------------------------------------------------------------------
-- ★ the pushes and the pops: what a call's and a return's chain has none of
----------------------------------------------------------------------

push-of : AbstractInstr → ℕ
push-of (instr-ctrl (c-push _))      = 1
push-of (instr-ctrl (c-pop _))       = 1
push-of (instr-ctrl (c-push-at _ _)) = 1
push-of (instr-ctrl (c-keep _))      = 1
{-# CATCHALL #-}
push-of _                            = 0

pushes : ∀ {prog k fs fs′} → FlatSteps prog k fs fs′ → ℕ
pushes []                   = 0
pushes (_∷_ {i = i} _ rest) = push-of i + pushes rest

pushes-++ : ∀ {prog k₁ k₂ fs₁ fs₂ fs₃} (xs : FlatSteps prog k₁ fs₁ fs₂) (ys : FlatSteps prog k₂ fs₂ fs₃)
          → pushes (FlatSteps-++ xs ys) ≡ pushes xs + pushes ys
pushes-++ []                   ys = refl
pushes-++ (_∷_ {i = i} _ xs) ys =
  trans (cong (push-of i +_) (pushes-++ xs ys)) (sym (+-assoc (push-of i) (pushes xs) (pushes ys)))

push-≤ : ∀ i → push-of i ≤ ctrl-of i
push-≤ (instr-ctrl (c-push _))              = s≤s z≤n
push-≤ (instr-ctrl (c-pop _))               = s≤s z≤n
push-≤ (instr-ctrl (c-push-at _ _))         = s≤s z≤n
push-≤ (instr-ctrl (c-keep _))              = s≤s z≤n
push-≤ (instr-load _ _)                     = z≤n
push-≤ (instr-store _ _)                    = z≤n
push-≤ instr-call-closure                   = z≤n
push-≤ (instr-sigop _)                      = z≤n
push-≤ instr-save-closure-reg               = z≤n
push-≤ (instr-alloc-heap _ _)               = z≤n
push-≤ (instr-reg-op _)                     = z≤n
push-≤ (instr-free-heap _)                  = z≤n
push-≤ (instr-free-chain _ _ _)             = z≤n
push-≤ (instr-room _)                       = z≤n
push-≤ (instr-list _)                       = z≤n
push-≤ (instr-ctrl (c-label _))             = z≤n
push-≤ (instr-ctrl (c-jmp _))               = z≤n
push-≤ (instr-ctrl (c-branch-tag-zero _))   = z≤n
push-≤ (instr-ctrl (c-branch-reg _ _ _))    = z≤n
push-≤ (instr-ctrl (c-entry _ _))           = z≤n
push-≤ (instr-ctrl (c-start _ _))           = z≤n
push-≤ (instr-ctrl c-leave)                 = z≤n
push-≤ (instr-ctrl (c-call-fn _))           = z≤n
push-≤ (instr-ctrl (c-ret _))               = z≤n
push-≤ (instr-ctrl (c-call-top _))          = z≤n

pushes-≤ : ∀ {prog k fs fs′} (ch : FlatSteps prog k fs fs′) → pushes ch ≤ chain-ctrls ch
pushes-≤ []                   = z≤n
pushes-≤ (_∷_ {i = i} _ rest) = +-mono-≤ (push-≤ i) (pushes-≤ rest)

straight-unpushed : ∀ {prog k fs fs′} (ch : FlatSteps prog k fs fs′) → chain-ctrls ch ≡ 0 → pushes ch ≡ 0
straight-unpushed ch z = n≤0⇒n≡0 (subst (pushes ch ≤_) z (pushes-≤ ch))

-- a chain moved to an equal start counts alike
pushes-subst : ∀ {prog n x y z} (eq : x ≡ y) (c : FlatSteps prog n x z) → pushes (subst (λ w → FlatSteps prog n w z) eq c) ≡ pushes c
pushes-subst refl c = refl

-- ★ a call's chain, a return's, the leave: a control step taken, nothing pushed or popped
Crossed : ∀ {prog n a b} → FlatSteps prog n a b → Set
Crossed ch = (1 ≤ chain-ctrls ch) × (pushes ch ≡ 0)

cross-after : ∀ {prog n m a b c} (xs : FlatSteps prog n a b) {ys : FlatSteps prog m b c} → chain-ctrls xs ≡ 0 → Crossed ys → Crossed (FlatSteps-++ xs ys)
cross-after xs {ys} z (le , p) =
  subst (1 ≤_) (sym (chain-ctrls-++ xs ys)) (≤-trans le (m≤n+m (chain-ctrls ys) (chain-ctrls xs)))
  , trans (pushes-++ xs ys) (cong₂ _+_ (straight-unpushed xs z) p)

cross-before : ∀ {prog n m a b c} (xs : FlatSteps prog n a b) {ys : FlatSteps prog m b c} → Crossed xs → chain-ctrls ys ≡ 0 → Crossed (FlatSteps-++ xs ys)
cross-before xs {ys} (le , p) z =
  subst (1 ≤_) (sym (chain-ctrls-++ xs ys)) (≤-trans le (m≤m+n (chain-ctrls xs) (chain-ctrls ys)))
  , trans (pushes-++ xs ys) (cong₂ _+_ p (straight-unpushed ys z))

-- ★ into another function: its entry (every call's next step)
crosses : AbstractInstr → Bool
crosses (instr-ctrl (c-entry _ _))    = true
{-# CATCHALL #-}
crosses _                             = false

-- ★ no push or pop after one
Tame : ∀ {prog n a b} → FlatSteps prog n a b → Set
Tame []                   = ⊤
Tame (_∷_ {i = i} _ rest) = if crosses i then pushes rest ≡ 0 else Tame rest

-- … of no push at all, of one step, of steps that move no frame and then such a chain, or after one step
private
  tail-0 : ∀ {m n} → m + n ≡ 0 → n ≡ 0
  tail-0 {zero} e = e

  head-0 : ∀ {m n} → m + n ≡ 0 → m ≡ 0
  head-0 {zero} e = refl

  by-cross : ∀ {X Y : Set} b → X → Y → if b then X else Y
  by-cross true  x y = x
  by-cross false x y = y


-- an instruction that moves no frame is neither
push-shift : ∀ i → shift-of i ≡ 0 → (push-of i ≡ 0) × (crosses i ≡ false)
push-shift (instr-ctrl (c-push _))              ()
push-shift (instr-ctrl (c-pop _))               ()
push-shift (instr-ctrl (c-push-at _ _))         ()
push-shift (instr-ctrl (c-keep _))              ()
push-shift (instr-load _ _)                     z = refl , refl
push-shift (instr-store _ _)                    z = refl , refl
push-shift instr-call-closure                   z = refl , refl
push-shift (instr-sigop _)                      z = refl , refl
push-shift instr-save-closure-reg               z = refl , refl
push-shift (instr-alloc-heap _ _)               z = refl , refl
push-shift (instr-reg-op _)                     z = refl , refl
push-shift (instr-free-heap _)                  z = refl , refl
push-shift (instr-free-chain _ _ _)             z = refl , refl
push-shift (instr-room _)                       z = refl , refl
push-shift (instr-list _)                       z = refl , refl
push-shift (instr-ctrl (c-label _))             z = refl , refl
push-shift (instr-ctrl (c-jmp _))               z = refl , refl
push-shift (instr-ctrl (c-branch-tag-zero _))   z = refl , refl
push-shift (instr-ctrl (c-branch-reg _ _ _))    z = refl , refl
push-shift (instr-ctrl (c-entry _ _))           ()
push-shift (instr-ctrl (c-start _ _))           ()
push-shift (instr-ctrl c-leave)                 ()
push-shift (instr-ctrl (c-call-fn _))           ()
push-shift (instr-ctrl (c-ret _))               ()
push-shift (instr-ctrl (c-call-top _))          ()

straight-out : ∀ i → ctrl-of i ≡ 0 → crosses i ≡ false
straight-out i z = proj₂ (push-shift i (n≤0⇒n≡0 (subst (shift-of i ≤_) z (shift-≤ i))))

unpushed-tame : ∀ {prog n a b} (ch : FlatSteps prog n a b) → pushes ch ≡ 0 → Tame ch
unpushed-tame []                   z = tt
unpushed-tame (_∷_ {i = i} _ rest) z = by-cross (crosses i) (tail-0 {push-of i} z) (unpushed-tame rest (tail-0 {push-of i} z))

steady-unpushed : ∀ {prog n a b} (ch : FlatSteps prog n a b) → shifts ch ≡ 0 → pushes ch ≡ 0
steady-unpushed []                   z = refl
steady-unpushed (_∷_ {i = i} _ rest) z = cong₂ _+_ (proj₁ (push-shift i (head-0 z))) (steady-unpushed rest (tail-0 {shift-of i} z))

steady-tame : ∀ {prog n a b} (ch : FlatSteps prog n a b) → shifts ch ≡ 0 → Tame ch
steady-tame ch z = unpushed-tame ch (steady-unpushed ch z)

tame-one-then : ∀ {prog n a b c} (xs : FlatSteps prog 1 a b) {ys : FlatSteps prog n b c} → shifts ys ≡ 0 → Tame (FlatSteps-++ xs ys)
tame-one-then (_∷_ {i = i} _ []) {ys} z = by-cross (crosses i) (steady-unpushed ys z) (steady-tame ys z)

tame-one : ∀ {prog a b} (ch : FlatSteps prog 1 a b) → Tame ch
tame-one (_∷_ {i = i} _ []) = by-cross (crosses i) refl tt

tame-after : ∀ {prog n m a b c} (xs : FlatSteps prog n a b) {ys : FlatSteps prog m b c} → shifts xs ≡ 0 → Tame ys → Tame (FlatSteps-++ xs ys)
tame-after []                   z t = t
tame-after (_∷_ {i = i} _ rest) {ys} z t =
  subst (λ b → if b then pushes (FlatSteps-++ rest ys) ≡ 0 else Tame (FlatSteps-++ rest ys)) (sym (proj₂ (push-shift i (head-0 z)))) (tame-after rest (tail-0 {shift-of i} z) t)

----------------------------------------------------------------------
-- ★ the entries: a call's chain has one, no other step's any
----------------------------------------------------------------------

enter-of : AbstractInstr → ℕ
enter-of i = if crosses i then 1 else 0

enters : ∀ {prog k fs fs′} → FlatSteps prog k fs fs′ → ℕ
enters []                   = 0
enters (_∷_ {i = i} _ rest) = enter-of i + enters rest

enters-++ : ∀ {prog k₁ k₂ fs₁ fs₂ fs₃} (xs : FlatSteps prog k₁ fs₁ fs₂) (ys : FlatSteps prog k₂ fs₂ fs₃)
          → enters (FlatSteps-++ xs ys) ≡ enters xs + enters ys
enters-++ []                   ys = refl
enters-++ (_∷_ {i = i} _ xs) ys =
  trans (cong (enter-of i +_) (enters-++ xs ys)) (sym (+-assoc (enter-of i) (enters xs) (enters ys)))

enters-subst : ∀ {prog n x y z} (eq : x ≡ y) (c : FlatSteps prog n x z) → enters (subst (λ w → FlatSteps prog n w z) eq c) ≡ enters c
enters-subst refl c = refl

-- a step that moves no frame is no entry
steady-in : ∀ {prog n a b} (ch : FlatSteps prog n a b) → shifts ch ≡ 0 → enters ch ≡ 0
steady-in []                   z = refl
steady-in (_∷_ {i = i} _ rest) z =
  cong₂ _+_ (cong (λ b → if b then 1 else 0) (proj₂ (push-shift i (head-0 z)))) (steady-in rest (tail-0 {shift-of i} z))

straight-in : ∀ {prog n a b} (ch : FlatSteps prog n a b) → chain-ctrls ch ≡ 0 → enters ch ≡ 0
straight-in ch z = steady-in ch (straight-steady ch z)

-- with no entry, no push after one
in-tame : ∀ {prog n a b} (ch : FlatSteps prog n a b) → enters ch ≡ 0 → Tame ch
in-tame []                   z = tt
in-tame (_∷_ {i = i} _ rest) z = by (crosses i) z
  where
    by : ∀ b → (if b then 1 else 0) + enters rest ≡ 0 → if b then pushes rest ≡ 0 else Tame rest
    by true  ()
    by false z = in-tame rest z

-- ★ a return's chain, the leave's: a control step taken, nothing pushed or popped, no function entered
Back : ∀ {prog n a b} → FlatSteps prog n a b → Set
Back ch = Crossed ch × (enters ch ≡ 0)

back-after : ∀ {prog n m a b c} (xs : FlatSteps prog n a b) {ys : FlatSteps prog m b c} → chain-ctrls xs ≡ 0 → Back ys → Back (FlatSteps-++ xs ys)
back-after xs {ys} z (c , e) = cross-after xs z c , trans (enters-++ xs ys) (cong₂ _+_ (straight-in xs z) e)

back-before : ∀ {prog n m a b c} (xs : FlatSteps prog n a b) {ys : FlatSteps prog m b c} → Back xs → chain-ctrls ys ≡ 0 → Back (FlatSteps-++ xs ys)
back-before xs {ys} (c , e) z = cross-before xs c z , trans (enters-++ xs ys) (cong₂ _+_ e (straight-in ys z))

-- ★ a call's chain: … and its end is past the entry at `j`, no other entry between
Past : AbstractTrace → ℕ → ℕ → Set
Past prog j pc = (j < pc) × (∀ i {x} → j < i → i < pc → fetch prog i ≡ just x → crosses x ≡ false)

Into : ∀ {prog n a b} → ℕ → FlatSteps prog n a b → Set
Into {prog} {b = b} j ch = Crossed ch × Past prog j (fpc b)

into-after : ∀ {prog n m a b c j} (xs : FlatSteps prog n a b) {ys : FlatSteps prog m b c} → chain-ctrls xs ≡ 0 → Into j ys → Into j (FlatSteps-++ xs ys)
into-after xs z (c , p) = cross-after xs z c , p

-- one step of an instruction that is no entry; two chains, one after the other
in-one : ∀ {prog a b i} (ch : FlatSteps prog 1 a b) → fetch prog (fpc a) ≡ just i → crosses i ≡ false → enters ch ≡ 0
in-one ((_ , g) ∷ []) f z = by (trans (sym g) f) z
  where
    by : ∀ {i j} → just i ≡ just j → crosses j ≡ false → enter-of i + 0 ≡ 0
    by refl z = cong (λ b → (if b then 1 else 0) + 0) z

in-++ : ∀ {prog n m a b c} (xs : FlatSteps prog n a b) (ys : FlatSteps prog m b c) → enters xs ≡ 0 → enters ys ≡ 0 → enters (FlatSteps-++ xs ys) ≡ 0
in-++ xs ys p q = trans (enters-++ xs ys) (cong₂ _+_ p q)

----------------------------------------------------------------------
-- ★ what a step's chain is, by its code's kind (`StepSimulation.kindC`): it moves no frame; it pushes or pops; it returns or
-- leaves; it calls
----------------------------------------------------------------------

Mv : ∀ {prog n a b} → Kind → FlatSteps prog n a b → Set
Mv still ch = shifts ch ≡ 0
Mv words ch = enters ch ≡ 0
Mv back  ch = (pushes ch ≡ 0) × (enters ch ≡ 0)
Mv into  ch = pushes ch ≡ 0

steady-mv : ∀ {prog n a b} (ch : FlatSteps prog n a b) u → shifts ch ≡ 0 → Mv u ch
steady-mv ch still z = z
steady-mv ch words z = steady-in ch z
steady-mv ch back  z = steady-unpushed ch z , steady-in ch z
steady-mv ch into  z = steady-unpushed ch z

moved-mv : ∀ {prog n a b} {ch : FlatSteps prog n a b} {u} v → u ≡ v → Mv v ch → Mv u ch
moved-mv v refl m = m

-- a step that moves no frame is no call
not-into : ∀ {u} {X : Set} → u ≡ still → u ≡ into → X
not-into refl ()

-- … never a push once in another function
mv-tame : ∀ {prog n a b} (ch : FlatSteps prog n a b) u → Mv u ch → Tame ch
mv-tame ch still z       = steady-tame ch z
mv-tame ch words z       = in-tame ch z
mv-tame ch back  (z , _) = unpushed-tame ch z
mv-tame ch into  z       = unpushed-tame ch z
