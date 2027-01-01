-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Emit.FramedMap — plan 0.159 step 4a (3e): THE MAP OF A PROGRAM MADE OF PIECES, what the lockstep of a
-- call and a return asks (`FramedLock.Map`). A piece is a stretch emitted as it is (`pl`), or a function emitted through its
-- frame register (`fr`): its entry, its entry's code, the register set, its body. The plain program (`code`) and the one
-- emitted (`emit`) have them in the same order and at the same pcs. Asked of each (`Ok`): a plain stretch jumps to labels of its
-- own, a framed function's entry code is straight and its body checked (`FramedTwin.bodyB`), their labels once in the program.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; s≤s; z≤n)
open import Once.Spec.Numerics using (TargetNum)
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.LinCore.Core.FlatTypes using (Lit)

module Once.LinCore.VCode.Emit.FramedMap (fmt : TargetNum) {FS : FrameSemantics} (ldConst : ∀ {b} → Lit b → AbstractInstr)
                                         (k : ℕ) (ro : RegOps) (H : CanonicalName → ℕ) where

open import Data.Nat.Properties using (+-assoc; +-suc; +-identityʳ; ≤-refl; ≤-reflexive; ≤-trans; m≤m+n; <-irrefl; +-cancelˡ-<; ≤-pred; n≤1+n)
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; length; concatMap)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.Maybe.Base using (just)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Label using (LabelId; EntryId)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open import Once.LinCore.Machine.LabelCount {FS} using (cnt; cnt-find)
open import Once.LinCore.VCode.Emit.Straight {FS} using (At; At-++ˡ; At-++ʳ; At-∷; fetch-++ˡ; fetch-++ʳ; module Straight)
open import Once.LinCore.VCode.Emit.Mates {FS} using (Mates; []; _∷_; mates-refl; mates-++; mates-len; find-eq; entry-eq)
open import Once.LinCore.Machine.JumpOf using (jump-of)
open import Once.LinCore.VCode.Emit.FramedStep fmt {FS} using (Frames)
open import Once.LinCore.VCode.Emit.FramedPush fmt {FS} using (own)
import Once.LinCore.VCode.Emit.FramedTwin
import Once.LinCore.VCode.Emit.FramedLock
open import Once.LinCore.VCode.Compile.Emit fmt using (module EmitAt)
open EmitAt ldConst k ro H using (viaF; rF)
open FlatMachine {FS} using (fetch; find-label; find-entry-sound; module FlatState)

private
  module FT (n : ℕ) = Once.LinCore.VCode.Emit.FramedTwin fmt {FS} ldConst k ro H n
  module FL (C R : AbstractTrace) = Once.LinCore.VCode.Emit.FramedLock fmt {FS} ldConst k ro H C R
  setR : AbstractInstr
  setR = instr-load (s-addr-slot 0) rF

data Piece : Set where
  pl : AbstractTrace → Piece
  fr : EntryId → ℕ → (hd t : AbstractTrace) → Piece

plainP emitP : Piece → AbstractTrace
plainP (pl t)        = t
plainP (fr e n hd t) = instr-ctrl (c-entry e n) ∷ hd ++ setR ∷ t
emitP  (pl t)        = t
emitP  (fr e n hd t) = instr-ctrl (c-entry e n) ∷ hd ++ setR ∷ concatMap viaF t

code emit : List Piece → AbstractTrace
code []       = []
code (p ∷ ps) = plainP p ++ code ps
emit []       = []
emit (p ∷ ps) = emitP p ++ emit ps

-- a label standing in a stretch
Has : AbstractTrace → LabelId → Set
Has t l = Σ ℕ λ p → fetch t p ≡ just (instr-ctrl (c-label l))

-- ★ what is asked of a piece of the program `C`
Ok : AbstractTrace → Piece → Set
Ok C (pl t)        = ∀ j {i l} → fetch t j ≡ just i → jump-of i ≡ just l → Has t l × cnt l C ≤ 1
Ok C (fr e n hd t) = All (FL.Head C C) hd × (FT.bodyB n t ≡ true) × (∀ l → Has t l → cnt l C ≤ 1)

private
  get : ∀ (t : AbstractTrace) j → j < length t → Σ AbstractInstr λ x → fetch t j ≡ just x
  get (x ∷ t) zero    _       = x , refl
  get (x ∷ t) (suc j) (s≤s l) = get t j l

  fetched : ∀ (t : AbstractTrace) p {i} → fetch t p ≡ just i → p < length t
  fetched (x ∷ t) zero    e = s≤s z≤n
  fetched (x ∷ t) (suc p) e = s≤s (fetched t p e)

  inj : ∀ {X : Set} {x y : X} → just x ≡ just y → x ≡ y
  inj refl = refl

  all-at : ∀ {P : AbstractInstr → Set} {t} → All P t → ∀ j {i} → fetch t j ≡ just i → P i
  all-at (p ∷ ps) zero    refl = p
  all-at (p ∷ ps) (suc j) e    = all-at ps j e

  -- within the first `n`, or past them
  split : ∀ n d → (d < n) ⊎ Σ ℕ λ d′ → d ≡ n + d′
  split zero    d       = inj₂ (d , refl)
  split (suc n) zero    = inj₁ (s≤s z≤n)
  split (suc n) (suc d) = up (split n d)
    where
      up : (d < n) ⊎ (Σ ℕ λ d′ → d ≡ n + d′) → (suc d < suc n) ⊎ Σ ℕ λ d′ → suc d ≡ suc n + d′
      up (inj₁ l)       = inj₁ (s≤s l)
      up (inj₂ (d′ , e)) = inj₂ (d′ , cong suc e)

  -- a framed function's body is none empty
  some : ∀ n t → FT.bodyB n t ≡ true → 0 < length t
  some n (x ∷ t) e = s≤s z≤n

  -- no entry stands in an entry's code or in a body
  no-entry-hd : ∀ {C R e b} → FL.Head C R (instr-ctrl (c-entry e b)) → ⊥
  no-entry-hd (s , _) = bad (Straight.s-ctrl s)
    where
      bad : 1 ≡ 0 → ⊥
      bad ()

  no-entry : ∀ n {t e b} → FT.Form n t (instr-ctrl (c-entry e b)) → ⊥
  no-entry n (Once.LinCore.VCode.Emit.FramedTwin.s-one ())
  no-entry n (Once.LinCore.VCode.Emit.FramedTwin.s-mv ())

code-++ : ∀ xs ys → code (xs ++ ys) ≡ code xs ++ code ys
code-++ []       ys = refl
code-++ (p ∷ xs) ys = trans (cong (plainP p ++_) (code-++ xs ys)) (sym (++-assoc (plainP p) (code xs) (code ys)))

emit-++ : ∀ xs ys → emit (xs ++ ys) ≡ emit xs ++ emit ys
emit-++ []       ys = refl
emit-++ (p ∷ xs) ys = trans (cong (emitP p ++_) (emit-++ xs ys)) (sym (++-assoc (emitP p) (emit xs) (emit ys)))

piece-mates : ∀ {C} p → Ok C p → Mates (plainP p) (emitP p)
piece-mates (pl t)        _           = mates-refl t
piece-mates (fr e n hd t) (_ , b , _) = (refl , refl) ∷ mates-++ (mates-refl hd) ((refl , refl) ∷ FT.body-mates n t (proj₁ (FT.body-ok n t b)))

mates : ∀ {C} ps → All (Ok C) ps → Mates (code ps) (emit ps)
mates []       []       = []
mates (p ∷ ps) (o ∷ os) = mates-++ (piece-mates p o) (mates ps os)

-- ★★ THE MAP
module _ (reg : regIn FS rF ≡ true) (ps : List Piece) (oks : All (Ok (code ps)) ps) where
  private
    C = code ps
    R = emit ps
    M : Mates C R
    M = mates ps oks

  -- where a piece stands
  data Spot (p : Piece) : Set where
    spot : ∀ pre post → ps ≡ pre ++ p ∷ post → Spot p

  base : ∀ {p} → Spot p → ℕ
  base (spot pre _ _) = length (code pre)

  record Framed : Set where
    constructor framed
    field
      {name}  : EntryId
      {words} : ℕ
      {hd t}  : AbstractTrace
      place   : Spot (fr name words hd t)

  Pl : ℕ → Set
  Pl pc = (Σ AbstractTrace λ t → Σ (Spot (pl t)) λ s → Σ ℕ λ j → (j < length t) × (pc ≡ base s + j)) ⊎ (length C ≤ pc)

  En Hd Bd : Framed → ℕ → Set
  En f pc = pc ≡ base (Framed.place f)
  Hd f pc = Σ ℕ λ j → (j < suc (length (Framed.hd f))) × (pc ≡ suc (base (Framed.place f)) + j)
  Bd f    = FT.In 0 (suc (suc (base (Framed.place f)) + length (Framed.hd f))) (length (Framed.t f))

  private
    module L = FL C R
    Go : ℕ → Set
    Go = L.Go Framed.words Pl En Hd Bd

    ok : ∀ {p} → Spot p → Ok C p
    ok {p} (spot pre post e) = look pre (subst (All (Ok C)) e oks)
      where
        look : ∀ xs → All (Ok C) (xs ++ p ∷ post) → Ok C p
        look []       (o ∷ _)  = o
        look (_ ∷ xs) (_ ∷ os) = look xs os

    at-C : ∀ {p} (s : Spot p) → At C (base s) (plainP p)
    at-C {p} (spot pre post e) =
      At-++ˡ C (length (code pre)) (plainP p) (code post)
        (subst (λ X → At X (length (code pre)) (plainP p ++ code post)) (sym (trans (cong code e) (code-++ pre (p ∷ post))))
               (λ j i f → fetch-++ʳ (code pre) (plainP p ++ code post) j i f))

    at-R : ∀ {p} (s : Spot p) → At R (base s) (emitP p)
    at-R {p} (spot pre post e) =
      At-++ˡ R (length (code pre)) (emitP p) (emit post)
        (subst (λ n → At R n (emitP p ++ emit post)) (mates-len (mates pre (front pre (subst (All (Ok C)) e oks))))
          (subst (λ X → At X (length (emit pre)) (emitP p ++ emit post)) (sym (trans (cong emit e) (emit-++ pre (p ∷ post))))
                 (λ j i f → fetch-++ʳ (emit pre) (emitP p ++ emit post) j i f)))
      where
        front : ∀ xs {ys} → All (Ok C) (xs ++ ys) → All (Ok C) xs
        front []       os       = []
        front (_ ∷ xs) (o ∷ os) = o ∷ front xs os

    same-at : ∀ a t j {i x} → At C a t → fetch t j ≡ just x → fetch C (a + j) ≡ just i → x ≡ i
    same-at a t j {x = x} A e f = inj (trans (sym (A j x e)) f)

    beyond : ∀ (X : AbstractTrace) {pc i} → length X ≤ pc → fetch X pc ≡ just i → ⊥
    beyond X le f = <-irrefl refl (≤-trans (fetched X _ f) le)

    -- past the pieces before, at the next one
    from : ∀ pre post → ps ≡ pre ++ post → Go (length (code pre))
    from pre [] e = inj₁ (inj₂ (≤-reflexive (cong (λ x → length (code x)) (trans e (++-identityʳ pre)))))
    from pre (pl [] ∷ post) e =
      subst Go (cong length (trans (code-++ pre (pl [] ∷ [])) (++-identityʳ (code pre))))
               (from (pre ++ pl [] ∷ []) post (trans e (sym (++-assoc pre (pl [] ∷ []) post))))
    from pre (pl (x ∷ t) ∷ post) e = inj₁ (inj₁ (x ∷ t , spot pre post e , 0 , s≤s z≤n , sym (+-identityʳ _)))
    from pre (fr e′ n hd t ∷ post) e = inj₂ (framed (spot pre post e) , refl)

    len-past : ∀ pre p → length (code (pre ++ p ∷ [])) ≡ length (code pre) + length (plainP p)
    len-past pre p = trans (cong length (code-++ pre (p ∷ []))) (trans (length-++ (code pre)) (cong (λ x → length (code pre) + length x) (++-identityʳ (plainP p))))

    past : ∀ {p} (s : Spot p) → Go (base s + length (plainP p))
    past {p} (spot pre post e) = subst Go (len-past pre p) (from (pre ++ p ∷ []) post (trans e (sym (++-assoc pre (p ∷ []) post))))

    -- ★ every pc is somewhere
    Where : ℕ → Set
    Where pc = Pl pc ⊎ Σ Framed λ f → En f pc ⊎ Hd f pc ⊎ Bd f pc

    within : ∀ {p} (s : Spot p) d → d < length (plainP p) → Where (base s + d)
    within {pl t}        s d       l = inj₁ (inj₁ (t , s , d , l , refl))
    within {fr e n hd t} s zero    l = inj₂ (framed s , inj₁ (+-identityʳ _))
    within {fr e n hd t} s (suc d) (s≤s l) = at (split (suc (length hd)) d)
      where
        at : (d < suc (length hd)) ⊎ (Σ ℕ λ d′ → d ≡ suc (length hd) + d′) → Where (base s + suc d)
        at (inj₁ lt)          = inj₂ (framed s , inj₂ (inj₁ (d , lt , +-suc (base s) d)))
        at (inj₂ (d′ , refl)) = inj₂ (framed s , inj₂ (inj₂ (d′ , lt′ , pc)))
          where
            lt′ : d′ < length t
            lt′ = +-cancelˡ-< (length hd) d′ (length t) (≤-pred (subst (suc (length hd) + d′ <_) (trans (length-++ hd) (+-suc (length hd) (length t))) l))
            pc : base s + suc (suc (length hd) + d′) ≡ suc (suc (base s) + length hd) + d′
            pc = trans (+-suc (base s) _) (cong suc (trans (+-suc (base s) (length hd + d′)) (cong suc (sym (+-assoc (base s) (length hd) d′)))))

    locate : ∀ pre post → ps ≡ pre ++ post → ∀ d → Where (length (code pre) + d)
    locate pre []         e d = inj₁ (inj₂ (≤-trans (≤-reflexive (cong (λ x → length (code x)) (trans e (++-identityʳ pre)))) (m≤m+n _ d)))
    locate pre (p ∷ post) e d = by (split (length (plainP p)) d)
      where
        by : (d < length (plainP p)) ⊎ (Σ ℕ λ d′ → d ≡ length (plainP p) + d′) → Where (length (code pre) + d)
        by (inj₁ l)          = within (spot pre post e) d l
        by (inj₂ (d′ , refl)) =
          subst Where (trans (cong (_+ d′) (len-past pre p)) (+-assoc (length (code pre)) (length (plainP p)) d′))
                (locate (pre ++ p ∷ []) post (trans e (sym (++-assoc pre (p ∷ []) post))) d′)

  -- ★ its parts, of a framed function
  private
    module Of (f : Framed) where
      open Framed f
      b = base place
      okF = ok place
      -- its code from its entry's on
      tl-C : At C (suc b) (hd ++ setR ∷ t)
      tl-C = At-∷ C b _ _ (at-C place)
      tl-R : At R (suc b) (hd ++ setR ∷ concatMap viaF t)
      tl-R = At-∷ R b _ _ (at-R place)
      bd-C : At C (suc (suc b + length hd)) t
      bd-C = At-∷ C _ _ _ (At-++ʳ C (suc b) hd (setR ∷ t) tl-C)
      bd-R : At R (suc (suc b + length hd)) (concatMap viaF t)
      bd-R = At-∷ R _ _ _ (At-++ʳ R (suc b) hd (setR ∷ concatMap viaF t) tl-R)

      -- an instruction of its entry's code
      hd-in : ∀ {pc i} → Hd f pc → fetch C pc ≡ just i → (fetch R pc ≡ just i) × ((L.Head i × Hd f (suc pc)) ⊎ ((i ≡ setR) × Bd f (suc pc)))
      hd-in {i = i} (j , l , refl) e = by (split (length hd) j)
        where
          by : (j < length hd) ⊎ (Σ ℕ λ d → j ≡ length hd + d) → (fetch R (suc b + j) ≡ just i) × ((L.Head i × Hd f (suc (suc b + j))) ⊎ ((i ≡ setR) × Bd f (suc (suc b + j))))
          by (inj₁ lt) =
            let (x , g) = get hd j lt
                q = same-at (suc b) (hd ++ setR ∷ t) j tl-C (fetch-++ˡ hd (setR ∷ t) j x g) e
            in tl-R j i (fetch-++ˡ hd _ j i (trans g (cong just q)))
             , inj₁ (subst L.Head q (all-at (proj₁ okF) j g) , suc j , s≤s lt , sym (+-suc (suc b) j))
          by (inj₂ (zero , refl)) =
            let q = same-at (suc b) (hd ++ setR ∷ t) (length hd + 0) tl-C (fetch-++ʳ hd (setR ∷ t) 0 setR refl) e
            in tl-R _ i (fetch-++ʳ hd _ 0 i (cong just q))
             , inj₂ (sym q , 0 , some words t (proj₁ (proj₂ okF)) , trans (cong (λ x → suc (suc b + x)) (+-identityʳ (length hd))) (sym (+-identityʳ _)))
          by (inj₂ (suc d , refl)) = ⊥-elim (<-irrefl refl (≤-trans (subst (suc (length hd) ≤_) (sym (+-suc (length hd) d)) (s≤s (m≤m+n (length hd) d))) (≤-pred l)))

  map : L.Map Framed.words Pl En Hd Bd
  map = record
    { labels  = find-eq M
    ; entries = entry-eq M
    ; plain   = plain
    ; on      = on
    ; lands   = lands
    ; enters  = λ {e} {j} q → enters (find-entry-sound C e j q)
    ; entry   = λ {f} → entry f
    ; head    = λ {f} → Of.hd-in f
    ; body    = λ f fs → FT.twin (Framed.words f) (own (FlatState.falloc fs)) C R _ (Framed.t f) M (Of.bd-C f) (Of.bd-R f)
                           (proj₁ (FT.body-ok (Framed.words f) (Framed.t f) (proj₁ (proj₂ (Of.okF f)))))
                           (proj₂ (FT.body-ok (Framed.words f) (Framed.t f) (proj₁ (proj₂ (Of.okF f)))))
                           (proj₂ (proj₂ (Of.okF f)))
    ; reg     = reg }
    where
      plain : ∀ {pc i} → Pl pc → fetch C pc ≡ just i → fetch R pc ≡ just i
      plain (inj₁ (t , s , j , l , refl)) e = let (x , g) = get t j l in at-R s j _ (trans g (cong just (same-at (base s) t j (at-C s) g e)))
      plain (inj₂ le) e = ⊥-elim (beyond C le e)

      on : ∀ {pc} → Pl pc → Go (suc pc)
      on (inj₁ (t , s , j , l , refl)) = by (split (length t) (suc j))
        where
          by : (suc j < length t) ⊎ (Σ ℕ λ d → suc j ≡ length t + d) → Go (suc (base s + j))
          by (inj₁ lt)          = inj₁ (inj₁ (t , s , suc j , lt , sym (+-suc (base s) j)))
          by (inj₂ (zero , q))  = subst Go (trans (cong (base s +_) (trans (sym (+-identityʳ (length t))) (sym q))) (+-suc (base s) j)) (past s)
          by (inj₂ (suc d , q)) = ⊥-elim (<-irrefl refl (≤-trans (≤-trans (s≤s (m≤m+n (length t) d)) (≤-reflexive (trans (sym (+-suc (length t) d)) (sym q)))) l))
      on (inj₂ le) = inj₁ (inj₂ (≤-trans le (n≤1+n _)))

      lands : ∀ {pc i l q} → Pl pc → fetch C pc ≡ just i → jump-of i ≡ just l → find-label C l ≡ just q → Go q
      lands {l = l} {q} (inj₁ (t , s , j , lt , refl)) e g w =
        let (x , f)       = get t j lt
            ((p , h) , c) = ok s j f (trans (cong jump-of (same-at (base s) t j (at-C s) f e)) g)
        in inj₁ (inj₁ (t , s , p , fetched t p h , inj (trans (sym w) (cnt-find l C 0 (base s + p) c (at-C s p _ h)))))
      lands (inj₂ le) e g w = ⊥-elim (beyond C le e)

      enters : ∀ {e j} → (Σ ℕ λ b → fetch C j ≡ just (instr-ctrl (c-entry e b))) → Go j
      enters {e} {j} (b , f) = by (locate [] ps refl j)
        where
          by : Where j → Go j
          by (inj₁ p)                     = inj₁ p
          by (inj₂ (g , inj₁ p))          = inj₂ (g , p)
          by (inj₂ (g , inj₂ (inj₁ p)))   = ⊥-elim (no (Of.hd-in g p f))
            where
              no : ∀ {X Y Z : Set} → X × ((L.Head (instr-ctrl (c-entry e b)) × Y) ⊎ ((instr-ctrl (c-entry e b) ≡ setR) × Z)) → ⊥
              no (_ , inj₁ (h , _))  = no-entry-hd {C} {R} h
              no (_ , inj₂ (() , _))
          by (inj₂ (g , inj₂ (inj₂ (d , l , refl)))) =
            let (x , h) = get (Framed.t g) d l
            in ⊥-elim (no-entry (Framed.words g) (subst (FT.Form (Framed.words g) (Framed.t g)) (same-at _ (Framed.t g) d (Of.bd-C g) h f)
                         (proj₁ (FT.body-ok (Framed.words g) (Framed.t g) (proj₁ (proj₂ (Of.okF g)))) d h)))

      entry : ∀ f {pc i} → En f pc → fetch C pc ≡ just i → (Σ EntryId λ e → i ≡ instr-ctrl (c-entry e (Framed.words f))) × (fetch R pc ≡ just i) × Hd f (suc pc)
      entry f refl e =
        let b = base (Framed.place f)
            z = +-identityʳ b
            q = same-at b (plainP (fr (Framed.name f) (Framed.words f) (Framed.hd f) (Framed.t f))) 0 (at-C (Framed.place f)) refl (trans (cong (fetch C) z) e)
        in (Framed.name f , sym q) , trans (sym (cong (fetch R) z)) (trans (at-R (Framed.place f) 0 _ refl) (cong just q)) , 0 , s≤s z≤n , cong suc (sym z)
