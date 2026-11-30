-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.StackTag — plan 0.157 S2 step 8 (D514): what `StackBound.Seg`
-- asks of a program, from facts about its code, and across the room checks.
--
--   * TAGS: a label, a jump or a branch names a label OF A BLOCK `j` (`Lab l j`,
--     a label of one block only), and where it stands the segment's budget is
--     `Bud j`. Then a jump lands in its own segment (`jumps-of-tags`): its
--     label's place and its own both have `G` = `Bud j`. Tags compose over `++`
--     (`tag-++`), a segment (an opener, then code with no opener) has them when
--     its code's names are its block's (`tag-seg`), and code that names nothing
--     has them (`tag-free`).
--   * THE ROOM CHECKS: the pass inserts checks, sets the start's reserve, and
--     keeps everything else in order (`RoomChecksFacts`); a check opens no
--     segment and names no label, so `G`, the tags, the start's place, the
--     frame-free code and the guard cross it (`G-room`, `tag-room`, `start-room`,
--     `keep-room`, `guard-ff` + `FF-room`).
------------------------------------------------------------------------

open import Data.Nat using (ℕ; zero; suc; _+_)
open import Data.List using (List; []; _∷_; _++_; length)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Bool using (Bool; true; false; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Label using (LabelId; EntryId)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.CCC.Codegen.StackDepth using (kind; entry-k; Depths; Owner; own; o-start)
open import Once.CCC.Codegen.RoomChecks using (room-checks; room-checks-def; re; reserve; room?; checks; boundary?; stretch; rsv-of; pick)
open import Once.CCC.Codegen.RoomChecksFacts using (ψ; φ; bump; module NoFall)
open import Once.CCC.Codegen.RoomReserve using (StartAt; re-same; re-inv; re-keep; start-back; module ReserveRun)

module Once.LinCore.StackTag {FS : FrameSemantics} where

open FlatMachine {FS}
open import Once.LinCore.StackBound {FS}
open NoFall {FS} using (FF; FF-room; leaves?)
open ReserveRun {FS} using (fetch-reserve)

private
  t≢f : true ≡ false → ⊥
  t≢f ()

  just-inj : ∀ {A : Set} {a b : A} → just a ≡ just b → a ≡ b
  just-inj refl = refl

  just≢nothing : ∀ {A : Set} {a : A} → just a ≡ nothing → ⊥
  just≢nothing ()

------------------------------------------------------------------------
-- 1. The scan's laws
------------------------------------------------------------------------

gf-cons : ∀ g x t p → Gf g (x ∷ t) (suc p) ≡ Gf (pickB (opens x) g) t p
gf-cons g x t zero    = refl
gf-cons g x t (suc p) = cong (pickB (opm (fetch t p))) (gf-cons g x t p)

gf-pre : ∀ g xs ys q {x} → fetch xs q ≡ just x → Gf g (xs ++ ys) q ≡ Gf g xs q
gf-pre g []       ys q       ()
gf-pre g (y ∷ xs) ys zero    e = refl
gf-pre g (y ∷ xs) ys (suc q) e =
  trans (gf-cons g y (xs ++ ys) q) (trans (gf-pre (pickB (opens y) g) xs ys q e) (sym (gf-cons g y xs q)))

gf-post : ∀ g xs ys q → Gf g (xs ++ ys) (length xs + q) ≡ Gf (Gf g xs (length xs)) ys q
gf-post g []       ys q = refl
gf-post g (y ∷ xs) ys q =
  trans (gf-cons g y (xs ++ ys) (length xs + q))
        (trans (gf-post (pickB (opens y) g) xs ys q) (cong (λ h → Gf h ys q) (sym (gf-cons g y xs (length xs)))))

private
  opm-all : ∀ {r} → All (λ i → opens i ≡ nothing) r → ∀ q → opm (fetch r q) ≡ nothing
  opm-all []       q       = refl
  opm-all (o ∷ a)  zero    = o
  opm-all (o ∷ a)  (suc q) = opm-all a q

-- past an opener, in code with no opener: its budget
gf-const : ∀ b {r} → All (λ i → opens i ≡ nothing) r → ∀ q → Gf b r q ≡ b
gf-const b a zero        = refl
gf-const b {r} a (suc q) = trans (cong (λ m → pickB m (Gf b r q)) (opm-all a q)) (gf-const b a q)

fetch-split : ∀ xs ys q {x} → fetch (xs ++ ys) q ≡ just x
            → fetch xs q ≡ just x ⊎ Σ ℕ (λ q′ → q ≡ length xs + q′ × fetch ys q′ ≡ just x)
fetch-split []       ys q       e = inj₂ (q , refl , e)
fetch-split (y ∷ xs) ys zero    e = inj₁ e
fetch-split (y ∷ xs) ys (suc q) e = up (fetch-split xs ys q e)
  where
    up : ∀ {x} → fetch xs q ≡ just x ⊎ Σ ℕ (λ q′ → q ≡ length xs + q′ × fetch ys q′ ≡ just x)
       → fetch (y ∷ xs) (suc q) ≡ just x ⊎ Σ ℕ (λ q′ → suc q ≡ length (y ∷ xs) + q′ × fetch ys q′ ≡ just x)
    up (inj₁ e′)              = inj₁ e′
    up (inj₂ (q′ , eq , e′)) = inj₂ (q′ , cong suc eq , e′)

------------------------------------------------------------------------
-- 2. What an instruction names, and a view of the instructions
------------------------------------------------------------------------

namesC : FlatCtrl → Maybe LabelId
namesC (c-label l)           = just l
namesC (c-jmp l)             = just l
namesC (c-branch-tag-zero l) = just l
{-# CATCHALL #-}
namesC _                     = nothing

-- the label a label, a jump or a branch names
names : AbstractInstr → Maybe LabelId
names (instr-ctrl c) = namesC c
{-# CATCHALL #-}
names _              = nothing

data IV : AbstractInstr → Set where
  iv-ctrl  : ∀ c → IV (instr-ctrl c)
  iv-room  : ∀ k → IV (instr-room k)
  iv-other : ∀ {i} → names i ≡ nothing → opens i ≡ nothing → room? i ≡ false → entry-k (kind i) ≡ false → IV i

ivView : ∀ i → IV i
ivView (instr-ctrl c)           = iv-ctrl c
ivView (instr-room k)           = iv-room k
ivView mov-to-output            = iv-other refl refl refl refl
ivView mov-to-input             = iv-other refl refl refl refl
ivView load-indirect            = iv-other refl refl refl refl
ivView load-indirect-suc        = iv-other refl refl refl refl
ivView (load-from-slot _)       = iv-other refl refl refl refl
ivView (store-at-slot _)        = iv-other refl refl refl refl
ivView store-indirect           = iv-other refl refl refl refl
ivView store-indirect-suc       = iv-other refl refl refl refl
ivView (lea-slot _)             = iv-other refl refl refl refl
ivView (restore-input _)        = iv-other refl refl refl refl
ivView (instr-alloc-stack _)    = iv-other refl refl refl refl
ivView (instr-dealloc-stack _)  = iv-other refl refl refl refl
ivView (instr-reclaim-to _)     = iv-other refl refl refl refl
ivView (instr-push-frame _)     = iv-other refl refl refl refl
ivView instr-pop-frame          = iv-other refl refl refl refl
ivView instr-call-closure       = iv-other refl refl refl refl
ivView (worklist-init _)        = iv-other refl refl refl refl
ivView (worklist-push _)        = iv-other refl refl refl refl
ivView (worklist-pop _)         = iv-other refl refl refl refl
ivView (worklist-check _)       = iv-other refl refl refl refl
ivView (instr-sigop _)          = iv-other refl refl refl refl
ivView (instr-load-const _ _)   = iv-other refl refl refl refl
ivView (instr-load-code-addr _) = iv-other refl refl refl refl
ivView instr-save-closure-reg   = iv-other refl refl refl refl
ivView (instr-load-tag-lit _)   = iv-other refl refl refl refl
ivView (instr-alloc-heap _)     = iv-other refl refl refl refl
ivView (instr-reg-op _)         = iv-other refl refl refl refl
ivView (instr-free-heap _)      = iv-other refl refl refl refl
ivView (load-at _)              = iv-other refl refl refl refl
ivView (store-at _)             = iv-other refl refl refl refl
ivView (addr-at _)              = iv-other refl refl refl refl
ivView (load-rec _)             = iv-other refl refl refl refl
ivView (store-rec _)            = iv-other refl refl refl refl

-- what names a label is no check
names-nr : ∀ x {l} → names x ≡ just l → room? x ≡ false
names-nr x n = go x (ivView x) n
  where
    go : ∀ y {l} → IV y → names y ≡ just l → room? y ≡ false
    go .(instr-ctrl c) (iv-ctrl c)        n = refl
    go .(instr-room k) (iv-room k)        ()
    go y               (iv-other nn _ _ _) n = ⊥-elim (just≢nothing (trans (sym n) nn))

------------------------------------------------------------------------
-- 3. ★ TAGS: where a block's label is named, the segment's budget is the block's
------------------------------------------------------------------------

module Tags (Lab : LabelId → ℕ → Set) (Bud : ℕ → ℕ) where

  Tag : ℕ → AbstractTrace → Set
  Tag g xs = ∀ q {x} l → fetch xs q ≡ just x → names x ≡ just l → Σ ℕ (λ j → Lab l j × Gf g xs q ≡ Bud j)

  tag-++ : ∀ g xs ys → Tag g xs → Tag (Gf g xs (length xs)) ys → Tag g (xs ++ ys)
  tag-++ g xs ys tx ty q {x} l e n = go (fetch-split xs ys q e)
    where
      go : fetch xs q ≡ just x ⊎ Σ ℕ (λ q′ → q ≡ length xs + q′ × fetch ys q′ ≡ just x)
         → Σ ℕ (λ j → Lab l j × Gf g (xs ++ ys) q ≡ Bud j)
      go (inj₁ e′) = let (j , lj , gj) = tx q l e′ n in j , lj , trans (gf-pre g xs ys q e′) gj
      go (inj₂ (q′ , eq , e′)) =
        let (j , lj , gj) = ty q′ l e′ n
        in j , lj , trans (cong (Gf g (xs ++ ys)) eq) (trans (gf-post g xs ys q′) gj)

  -- code that names nothing
  tag-free : ∀ g xs → (∀ q {x} → fetch xs q ≡ just x → names x ≡ nothing) → Tag g xs
  tag-free g xs nn q l e n = ⊥-elim (just≢nothing (trans (sym n) (nn q e)))

  -- a segment: its opener, then code with no opener whose names are block `j`'s
  tag-seg : ∀ g o b r j → opens o ≡ just b → names o ≡ nothing → All (λ i → opens i ≡ nothing) r
          → (∀ q {x} l → fetch r q ≡ just x → names x ≡ just l → Lab l j) → Bud j ≡ b
          → Tag g (o ∷ r)
  tag-seg g o b r j ob on a lab bj zero    l e n = ⊥-elim (just≢nothing (trans (sym n) (trans (cong names (just-inj (sym e))) on)))
  tag-seg g o b r j ob on a lab bj (suc q) l e n =
    j , lab q l e n , trans (gf-cons g o r q) (trans (cong (λ m → Gf (pickB m g) r q) ob) (trans (gf-const b a q) (sym bj)))

  -- ★ a jump lands in its own segment
  module Jumps (prog : AbstractTrace) (T : Tag 0 prog) (uniq : ∀ l {j j′} → Lab l j → Lab l j′ → j ≡ j′) where
    land : ∀ p n t {i} → fetch prog p ≡ just i → names i ≡ just n → find-label prog n ≡ just t → G prog t ≡ G prog p
    land p n t fi ni ft =
      let (j , lj , gp) = T p n fi ni
          (j′ , lj′ , gt) = T t n (find-label-sound prog n t ft) refl
      in trans gt (trans (cong Bud (sym (uniq n lj lj′))) (sym gp))

    jumps : ∀ p n t → fetch prog p ≡ just (instr-ctrl (c-jmp n)) → find-label prog n ≡ just t → G prog t ≡ G prog p
    jumps p n t fi ft = land p n t fi refl ft

    branches : ∀ p n t → fetch prog p ≡ just (instr-ctrl (c-branch-tag-zero n)) → find-label prog n ≡ just t → G prog t ≡ G prog p
    branches p n t fi ft = land p n t fi refl ft

------------------------------------------------------------------------
-- 4. Across the room checks
------------------------------------------------------------------------

private
  -- a check opens nothing: the scan skips it
  gf-after : ∀ (b : Bool) h k C p → Gf h (if b then instr-room k ∷ C else C) (bump b p) ≡ Gf h C p
  gf-after true  h k C p = gf-cons h (instr-room k) C p
  gf-after false h k C p = refl

G-checks : ∀ g (T : Depths) (o : Owner) t i → Gf g (checks T o t) (ψ t i) ≡ Gf g t i
G-checks g T o []      i       = refl
G-checks g T o (y ∷ t) zero    = refl
G-checks g T o (y ∷ t) (suc i) =
  trans (gf-cons g y _ (bump (boundary? y) (ψ t i)))
    (trans (gf-after (boundary? y) (pickB (opens y) g) (stretch T (own o y) t) (checks T (own o y) t) (ψ t i))
      (trans (G-checks (pickB (opens y) g) T (own o y) t i) (sym (gf-cons g y t i))))

G-reserve : ∀ g n t i → Gf g (reserve n t) i ≡ Gf g t i
G-reserve g n []      i       = refl
G-reserve g n (y ∷ t) zero    = refl
G-reserve g n (y ∷ t) (suc i) =
  trans (gf-cons g (re n y) (reserve n t) i)
    (trans (cong (λ m → Gf (pickB m g) (reserve n t) i) (re-inv opens (λ b r r′ → refl) n y))
      (trans (G-reserve (pickB (opens y) g) n t i) (sym (gf-cons g y t i))))

-- ★ the pass keeps the scan, at each instruction's new place
G-room : ∀ t i → G (room-checks t) (φ t i) ≡ G t i
G-room t i =
  trans (cong (λ P → G P (φ t i)) (room-checks-def t))
    (trans (G-reserve 0 (rsv-of t) (checks (pick t) o-start t) (φ t i)) (G-checks 0 (pick t) o-start t i))

-- what is not a check in the image with checks was the image's, in order
back-checks : ∀ (T : Depths) (o : Owner) t p {x} → fetch (checks T o t) p ≡ just x → room? x ≡ false
            → Σ ℕ (λ i → p ≡ ψ t i × fetch t i ≡ just x)
back-checks T o []      p       () r
back-checks T o (y ∷ t) zero    e  r = 0 , refl , e
back-checks T o (y ∷ t) (suc p) {x} e r =
  let (i , pe , fe) = after (boundary? y) p e in suc i , cong suc pe , fe
  where
    after : ∀ b p → fetch (if b then instr-room (stretch T (own o y) t) ∷ checks T (own o y) t else checks T (own o y) t) p ≡ just x
          → Σ ℕ (λ i → p ≡ bump b (ψ t i) × fetch t i ≡ just x)
    after true  zero    e′ = ⊥-elim (t≢f (trans (cong room? (just-inj e′)) r))
    after true  (suc p) e′ = let (i , pe , fe) = back-checks T (own o y) t p e′ r in i , cong suc pe , fe
    after false p       e′ = back-checks T (own o y) t p e′ r

private
  mmap-just : ∀ {f : AbstractInstr → AbstractInstr} (m : Maybe AbstractInstr) {x : AbstractInstr}
            → Data.Maybe.map f m ≡ just x → Σ AbstractInstr (λ y → m ≡ just y × f y ≡ x)
  mmap-just (just y) refl = y , refl , refl
    where import Data.Maybe

  room-re : ∀ n y {x} → re n y ≡ x → room? x ≡ false → room? y ≡ false
  room-re n y {x} e r = go y (re-same n y) e
    where
      go : ∀ z → StartAt z ⊎ re n z ≡ z → re n z ≡ x → room? z ≡ false
      go .(instr-ctrl (c-start b r′)) (inj₁ (b , r′ , refl)) e′ = refl
      go z                            (inj₂ s)               e′ = trans (cong room? (trans (sym s) e′)) r

-- ★ every instruction of the image with checks but a check is the image's, at `φ`
back-room : ∀ t p {x} → fetch (room-checks t) p ≡ just x → room? x ≡ false
          → Σ ℕ (λ i → p ≡ φ t i × Σ AbstractInstr (λ y → fetch t i ≡ just y × re (rsv-of t) y ≡ x))
back-room t p {x} e r =
  let C = checks (pick t) o-start t
      e₁ : Data.Maybe.map (re (rsv-of t)) (fetch C p) ≡ just x
      e₁ = trans (sym (fetch-reserve (rsv-of t) C p)) (trans (cong (λ P → fetch P p) (sym (room-checks-def t))) e)
      (y , fy , ry) = mmap-just (fetch C p) e₁
      (i , pe , fi) = back-checks (pick t) o-start t p fy (room-re (rsv-of t) y ry r)
  in i , pe , y , fi , ry
  where import Data.Maybe

φ-zero : ∀ t → φ t 0 ≡ 0
φ-zero []      = refl
φ-zero (y ∷ t) = refl

-- the start stays at 0
start-room : ∀ t → (∀ k b r → fetch t k ≡ just (instr-ctrl (c-start b r)) → k ≡ 0)
           → ∀ k b r → fetch (room-checks t) k ≡ just (instr-ctrl (c-start b r)) → k ≡ 0
start-room t st k b r e =
  let (i , pe , y , fy , ry) = back-room t k e refl
      (r′ , ys) = start-back (rsv-of t) y b r ry
  in trans pe (trans (cong (φ t) (st i b r′ (trans fy (cong just ys)))) (φ-zero t))

-- what is neither a check nor a start, the image had
keep-room : ∀ t k {x} → fetch (room-checks t) k ≡ just x → room? x ≡ false → (∀ b r → x ≡ instr-ctrl (c-start b r) → ⊥)
          → Σ ℕ (λ i → fetch t i ≡ just x)
keep-room t k e r ns =
  let (i , pe , y , fy , ry) = back-room t k e r
  in i , trans fy (cong just (re-keep (rsv-of t) y _ ry ns))

-- the tags cross the pass
module TagsRoom (Lab : LabelId → ℕ → Set) (Bud : ℕ → ℕ) where
  open Tags Lab Bud

  tag-room : ∀ t → Tag 0 t → Tag 0 (room-checks t)
  tag-room t T q {x} l e n =
    let (i , pe , y , fy , ry) = back-room t q e (names-nr x n)
        ny : names y ≡ just l
        ny = trans (sym (re-inv names (λ b r r′ → refl) (rsv-of t) y)) (trans (cong names ry) n)
        (j , lj , gj) = T i l fy ny
    in j , lj , trans (cong (G (room-checks t)) pe) (trans (G-room t i) gj)

------------------------------------------------------------------------
-- 5. The guard, in `NoFall`'s form (as `RunLow`'s, which is private there)
------------------------------------------------------------------------

GuardT : AbstractTrace → Set
GuardT src = ∀ p (ℓ : EntryId) (bb : ℕ) → fetch src p ≡ just (instr-ctrl (c-entry ℓ bb))
           → Σ ℕ (λ q → (p ≡ suc q)
                 × ((Σ LabelId (λ m → fetch src q ≡ just (instr-ctrl (c-jmp m))))
                    ⊎ (Σ ℕ (λ b → fetch src q ≡ just (instr-ctrl (c-ret b))))
                    ⊎ (fetch src q ≡ just (instr-ctrl c-leave))))

private
  is-entry : ∀ y → IV y → entry-k (kind y) ≡ true → Σ EntryId (λ m → Σ ℕ (λ b → y ≡ instr-ctrl (c-entry m b)))
  is-entry .(instr-ctrl (c-entry m b)) (iv-ctrl (c-entry m b)) _ = m , b , refl
  is-entry .(instr-ctrl (c-label _)) (iv-ctrl (c-label _)) ()
  is-entry .(instr-ctrl (c-jmp _)) (iv-ctrl (c-jmp _)) ()
  is-entry .(instr-ctrl (c-branch-tag-zero _)) (iv-ctrl (c-branch-tag-zero _)) ()
  is-entry .(instr-ctrl (c-ret _)) (iv-ctrl (c-ret _)) ()
  is-entry .(instr-ctrl (c-call-fn _)) (iv-ctrl (c-call-fn _)) ()
  is-entry .(instr-ctrl (c-start _ _)) (iv-ctrl (c-start _ _)) ()
  is-entry .(instr-ctrl c-leave) (iv-ctrl c-leave) ()
  is-entry .(instr-room _) (iv-room _) ()
  is-entry y (iv-other _ _ _ ne) e = ⊥-elim (t≢f (trans (sym e) ne))

  suc-inj : ∀ {a b : ℕ} → suc a ≡ suc b → a ≡ b
  suc-inj refl = refl

guard-ff : ∀ src → GuardT src → FF src
guard-ff src g q x f e =
  let (m , b , xe) = is-entry x (ivView x) e
      (q′ , sq , st) = g (suc q) m b (trans f (cong just xe))
  in go st (suc-inj sq)
  where
    go : ∀ {q′} → ((Σ LabelId (λ m → fetch src q′ ≡ just (instr-ctrl (c-jmp m))))
                  ⊎ (Σ ℕ (λ b → fetch src q′ ≡ just (instr-ctrl (c-ret b))))
                  ⊎ (fetch src q′ ≡ just (instr-ctrl c-leave)))
       → q ≡ q′ → Σ AbstractInstr (λ y → fetch src q ≡ just y × leaves? y ≡ true)
    go (inj₁ (m , fq))        refl = instr-ctrl (c-jmp m) , fq , refl
    go (inj₂ (inj₁ (b , fq))) refl = instr-ctrl (c-ret b) , fq , refl
    go (inj₂ (inj₂ fq))       refl = instr-ctrl c-leave , fq , refl

------------------------------------------------------------------------
-- 6. ★ THE SEGMENTS OF A ROOM-CHECKED PROGRAM, from its image's facts
------------------------------------------------------------------------

module SegRoom (Lab : LabelId → ℕ → Set) (Bud : ℕ → ℕ) (uniq : ∀ l {j j′} → Lab l j → Lab l j′ → j ≡ j′)
               (t : AbstractTrace)
               (st : ∀ k b r → fetch t k ≡ just (instr-ctrl (c-start b r)) → k ≡ 0)
               (gd : GuardT t)
               (tg : Tags.Tag Lab Bud 0 t)
               (no-alloc : ∀ k n → fetch t k ≡ just (instr-alloc-stack n) → ⊥)
               (no-dealloc : ∀ k n → fetch t k ≡ just (instr-dealloc-stack n) → ⊥)
               (no-push : ∀ k c → fetch t k ≡ just (instr-push-frame c) → ⊥)
               (no-pop : ∀ k → fetch t k ≡ just instr-pop-frame → ⊥) where
  open TagsRoom Lab Bud using (tag-room)
  open Tags.Jumps Lab Bud (room-checks t) (tag-room t tg) uniq using (jumps; branches)

  private
    ns : ∀ {x} → (∀ b r → x ≡ instr-ctrl (c-start b r) → ⊥) → ∀ b r → x ≡ instr-ctrl (c-start b r) → ⊥
    ns h = h

  seg : Seg (room-checks t)
  seg = record
    { start0   = start-room t st
    ; guard    = FF-room t (guard-ff t gd)
    ; jumps    = jumps
    ; branches = branches
    ; no-alloc   = λ k n e → let (i , fi) = keep-room t k e refl (λ _ _ ()) in no-alloc i n fi
    ; no-dealloc = λ k n e → let (i , fi) = keep-room t k e refl (λ _ _ ()) in no-dealloc i n fi
    ; no-push    = λ k c e → let (i , fi) = keep-room t k e refl (λ _ _ ()) in no-push i c fi
    ; no-pop     = λ k e → let (i , fi) = keep-room t k e refl (λ _ _ ()) in no-pop i fi
    }
