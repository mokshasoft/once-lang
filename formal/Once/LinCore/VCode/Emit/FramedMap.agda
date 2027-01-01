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

open import Data.Nat.Properties using (+-assoc; +-suc; +-identityʳ; ≤-refl; ≤-reflexive; ≤-trans; m≤m+n; <-irrefl; +-cancelˡ-<; +-cancelˡ-≡; +-monoʳ-<; ≤-pred; n≤1+n)
open import Data.Bool.Base using (true)
open import Data.List.Base using (List; []; _∷_; _++_; length; concatMap)
open import Data.List.Properties using (++-assoc; ++-identityʳ; length-++; ∷-injective)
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
module _ (ps : List Piece) (reg : ∀ pre {n w hd t post} → ps ≡ pre ++ fr n w hd t ∷ post → regIn FS rF ≡ true) (oks : All (Ok (code ps)) ps) where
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
    ; calls   = λ {e} {j} q → enters (find-entry-sound C e j q)
    ; entry   = λ {f} → entry f
    ; head    = λ {f} → Of.hd-in f
    ; body    = λ f A → FT.twin (Framed.words f) A C R _ (Framed.t f) M (Of.bd-C f) (Of.bd-R f)
                           (proj₁ (FT.body-ok (Framed.words f) (Framed.t f) (proj₁ (proj₂ (Of.okF f)))))
                           (proj₂ (FT.body-ok (Framed.words f) (Framed.t f) (proj₁ (proj₂ (Of.okF f)))))
                           (proj₂ (proj₂ (Of.okF f)))
    ; reg     = λ { (framed (spot pre _ e)) → reg pre e } }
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

  -- ★★ NO PC IS IN TWO PLACES
  private
    len-C : ∀ {p} (s : Spot p) d → d < length (plainP p) → base s + d < length C
    len-C {p} s d l = let (x , g) = get (plainP p) d l in fetched C (base s + d) (at-C s d x g)

    -- two stretches of the list sharing a place are one
    one : ∀ pre pre′ {p p′ post post′ d d′} → pre ++ p ∷ post ≡ pre′ ++ p′ ∷ post′ → d < length (plainP p) → d′ < length (plainP p′)
        → length (code pre) + d ≡ length (code pre′) + d′ → (pre ≡ pre′) × (p ≡ p′) × (post ≡ post′) × (d ≡ d′)
    one []        []         refl l l′ e = refl , refl , refl , e
    one []        (x ∷ pre′) refl l l′ e = ⊥-elim (clash (length-++ (plainP x)) e l)
      where
        clash : ∀ {a b c n d} → n ≡ a + b → d ≡ n + c → d < a → ⊥
        clash {a} {b} {c} refl refl l = <-irrefl refl (≤-trans l (≤-trans (m≤m+n a b) (m≤m+n (a + b) c)))
    one (x ∷ pre) []         refl l l′ e = ⊥-elim (clash (length-++ (plainP x)) (sym e) l′)
      where
        clash : ∀ {a b c n d} → n ≡ a + b → d ≡ n + c → d < a → ⊥
        clash {a} {b} {c} refl refl l = <-irrefl refl (≤-trans l (≤-trans (m≤m+n a b) (m≤m+n (a + b) c)))
    one (x ∷ pre) (x′ ∷ pre′) {d = d} {d′} q l l′ e =
      let (q₁ , q₂) = ∷-injective q
          (a , b , c , o) = one pre pre′ q₂ l l′
            (+-cancelˡ-≡ (length (plainP x)) _ _
              (trans (front x pre d) (trans e (trans (sym (front x′ pre′ d′)) (cong (λ z → length (plainP z) + (length (code pre′) + d′)) (sym q₁))))))
      in cong₂ _∷_ q₁ a , b , c , o
      where
        front : ∀ x pre d → length (plainP x) + (length (code pre) + d) ≡ length (plainP x ++ code pre) + d
        front x pre d = trans (sym (+-assoc (length (plainP x)) (length (code pre)) d)) (cong (_+ d) (sym (length-++ (plainP x))))

    -- a framed function's `d`th place
    At-of : Framed → ℕ → ℕ → Set
    At-of (framed {n} {w} {hd} {t} s) d pc = (d < length (plainP (fr n w hd t))) × (base s + d ≡ pc)

    here : ∀ f g {d d′ pc} → At-of f d pc → At-of g d′ pc → (f ≡ g) × (d ≡ d′)
    here (framed (spot pre post e)) (framed (spot pre′ post′ e′)) {d} {d′} (l , q) (l′ , q′) =
      by e e′ (one pre pre′ {d = d} {d′} (trans (sym e) e′) l l′ (trans q (sym q′)))
      where
        by : ∀ {pre pre′ post post′ n w hd t n′ w′ hd′ t′ d d′} (e : ps ≡ pre ++ fr n w hd t ∷ post) (e′ : ps ≡ pre′ ++ fr n′ w′ hd′ t′ ∷ post′)
           → (pre ≡ pre′) × (fr n w hd t ≡ fr n′ w′ hd′ t′) × (post ≡ post′) × (d ≡ d′) → (framed (spot pre post e) ≡ framed (spot pre′ post′ e′)) × (d ≡ d′)
        by e e′ (refl , refl , refl , q) = cong (λ z → framed (spot _ _ z)) (uip e e′) , q
          where
            uip : ∀ {A : Set} {x y : A} (a b : x ≡ y) → a ≡ b
            uip refl refl = refl

    bd-at : ∀ f {pc} → Bd f pc → Σ ℕ λ d → (suc (length (Framed.hd f)) < d) × At-of f d pc
    bd-at (framed {hd = hd} {t} s) (j , l , refl) =
      suc (suc (length hd)) + j , s≤s (s≤s (m≤m+n (length hd) j))
      , s≤s (subst (suc (length hd) + j <_) (sym (trans (length-++ hd) (+-suc (length hd) (length t)))) (s≤s (+-monoʳ-< (length hd) l)))
      , trans (+-suc (base s) _) (cong suc (trans (+-suc (base s) (length hd + j)) (cong suc (sym (+-assoc (base s) (length hd) j)))))

    hd-at : ∀ f {pc} → Hd f pc → Σ ℕ λ d → (0 < d) × (d < suc (suc (length (Framed.hd f)))) × At-of f d pc
    hd-at (framed {hd = hd} {t} s) (j , l , refl) =
      suc j , s≤s z≤n , s≤s l
      , s≤s (≤-trans l (subst (suc (length hd) ≤_) (sym (trans (length-++ hd) (+-suc (length hd) (length t)))) (s≤s (m≤m+n (length hd) (length t)))))
      , +-suc (base s) j

    in-C : ∀ f {d pc} → At-of f d pc → pc < length C
    in-C (framed s) (l , refl) = len-C s _ l

    pl-at : ∀ f {d pc} → At-of f d pc → Pl pc → ⊥
    pl-at f o (inj₂ le) = <-irrefl refl (≤-trans (in-C f o) le)
    pl-at (framed (spot pre post e)) {d} (l , q) (inj₁ (t , spot pre′ post′ e′ , j , l′ , q′)) =
      no (proj₁ (proj₂ (one pre pre′ {d = d} {j} (trans (sym e) e′) l l′ (trans q q′))))
      where
        no : ∀ {n w hd t u} → fr n w hd t ≡ pl u → ⊥
        no ()

  -- ★ a body's pc, an entry code's: of one function, and of nothing else
  bd-go : ∀ f {pc} → Bd f pc → Go pc → ⊥
  bd-go f b (inj₁ p)       = pl-at f (proj₂ (proj₂ (bd-at f b))) p
  bd-go f b (inj₂ (g , refl)) =
    let (d , l , o) = bd-at f b
        (_ , q)     = here f g o (s≤s z≤n , +-identityʳ (base (Framed.place g)))
    in no l q
    where
      no : ∀ {n d} → suc n < d → d ≡ 0 → ⊥
      no () refl

  bd-hd : ∀ f g {pc} → Bd f pc → Hd g pc → ⊥
  bd-hd f g b h =
    let (d , l , o)          = bd-at f b
        (d′ , z , l′ , o′) = hd-at g h
        (q , q′)             = here f g o o′
    in no q q′ l l′
    where
      no : ∀ {f g d d′} → f ≡ g → d ≡ d′ → suc (length (Framed.hd f)) < d → d′ < suc (suc (length (Framed.hd g))) → ⊥
      no refl refl a b = <-irrefl refl (≤-trans b a)

  bd-bd : ∀ f g {pc} → Bd f pc → Bd g pc → f ≡ g
  bd-bd f g b b′ = proj₁ (here f g (proj₂ (proj₂ (bd-at f b))) (proj₂ (proj₂ (bd-at g b′))))

  pl-hd : ∀ f {pc} → Pl pc → Hd f pc → ⊥
  pl-hd f p h = pl-at f (proj₂ (proj₂ (proj₂ (hd-at f h)))) p
