-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VShLBase — plan 0.159, D743 item 4 (the lowering's Shape,
-- O1–O4 of wave 4): ★ THE INVARIANT OF `VLower.lowC`/`lowI` RUNS.
--
-- A run of the builder from blocks `B` ends with `B ++ R` (`Run.fr`: it
-- touches no block it did not reserve, and fills every block it reserved),
-- and carries a GHOST scope per reserved block (`Ss`, the names defined on
-- every path into its head). Against ANY final block list `bs` and scope
-- `S` that agree with `R` and `Ss` at the run's labels (`AgB`, `AgS`), and
-- an outer fact `Ω` (a loop's head and exit, for its body's dispatch),
-- the run's code and its blocks are good (`GoodC`, `GoodR`): scoped over
-- `S` (`VShScope.Sc`), their jumps' targets in `bs` of their arity
-- (`codeT`), their direct calls checked (`callsC`), their sigops shaped
-- (`allI vopI`), their returns of `mr` words (`retC`), and each block's
-- parameters distinct. Names carried at a shape are in scope and of their
-- types' widths (`OkN`). Continuations are hypotheses of the same form
-- (`KH`, `KN`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Flat using (Base)

module Once.LinCore.VShLBase (fmt : TargetNum) (bw : Base → ℕ) {FS : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; take; drop)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum using (_⊎_; inj₁; inj₂)
open import Data.Unit using (⊤; tt)
import Data.List.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Flat using (Lit)
open import Once.LinCore.Core fmt using (LTy)
open import Once.LinCore.Values fmt bw using (wsz)
open import Once.LinCore.Image fmt bw
open import Once.LinCore.Keys fmt bw using (Univ; cty; allK)
open import Once.LinCore.Lower fmt bw using (nameOf; idx)
open import Once.LinCore.VCode fmt using (VFun; VBlock; vblock; module VBlock; VIns; VCode; _⨾_; jmp; brt; ret; leave)
open import Once.LinCore.VAlloc fmt using (memN; useI; defI; blockAt)
open import Once.LinCore.VCheckSound fmt using (codeT; tgtOK; callI; callsC; callOK; allI; retC; uniqB)
open import Once.LinCore.VPvDefd fmt using (Sub)
open import Once.LinCore.VPvValid fmt using (mem-++ˡ; mem-++ʳ)
open import Once.LinCore.VShScope fmt using (Sc; sc-weak; _⊆_; ⟨_⟩; mem-++′; sub-++ʳ; ⊆-++ˡ; ⊆-++ʳ; _∈ₙ_; ∈h; ∈t; ∈ₙ-mem)
open import Once.LinCore.VLower fmt bw
import Once.LinCore.EmitVop

-- a key's argument words (as `VShBF.argW`)
argWs : BSig → ℕ
argWs (bsig nothing  A B) = wsz A
argWs (bsig (just E) A B) = wsz E + wsz A

------------------------------------------------------------------------
-- 1. BOOLEANS AND CONTAINMENTS
------------------------------------------------------------------------

∧-i : ∀ {a b} → a ≡ true → b ≡ true → a ∧ b ≡ true
∧-i refl e = e

∨-r : ∀ a {b} → b ≡ true → a ∨ b ≡ true
∨-r true  _ = refl
∨-r false e = e

here-m : ∀ x xs → memN x (x ∷ xs) ≡ true
here-m x xs = ∈ₙ-mem {x} {x ∷ xs} ∈h

⊆-refl : ∀ {xs} → xs ⊆ xs
⊆-refl = ⟨ (λ n m → m) ⟩

⊆-tr : ∀ {xs ys zs} → xs ⊆ ys → ys ⊆ zs → xs ⊆ zs
⊆-tr ⟨ p ⟩ ⟨ q ⟩ = ⟨ (λ n m → q n (p n m)) ⟩

⊆-app : ∀ {xs ys D} → xs ⊆ D → ys ⊆ D → (xs ++ ys) ⊆ D
⊆-app {xs} {ys} {D} ⟨ p ⟩ ⟨ q ⟩ = ⟨ (λ n m → go n (mem-++′ n xs ys m)) ⟩
  where
    go : ∀ n → (memN n xs ≡ true) ⊎ (memN n ys ≡ true) → memN n D ≡ true
    go n (inj₁ a) = p n a
    go n (inj₂ b) = q n b

⊆-l : ∀ xs {ys D} → (xs ++ ys) ⊆ D → xs ⊆ D
⊆-l xs p = ⊆-tr (⊆-++ˡ xs) p

⊆-r : ∀ xs {ys D} → (xs ++ ys) ⊆ D → ys ⊆ D
⊆-r xs p = ⊆-tr ⟨ sub-++ʳ xs ⟩ p

⊆-take : ∀ k {xs D} → xs ⊆ D → take k xs ⊆ D
⊆-take k {xs} {D} p = ⊆-l (take k xs) (subst (_⊆ D) (sym (Data.List.Properties.take++drop≡id k xs)) p)

⊆-drop : ∀ k {xs D} → xs ⊆ D → drop k xs ⊆ D
⊆-drop k {xs} {D} p = ⊆-r (take k xs) (subst (_⊆ D) (sym (Data.List.Properties.take++drop≡id k xs)) p)

⊆-[] : ∀ {D} → [] ⊆ D
⊆-[] = ⟨ (λ n ()) ⟩

⊆-∷ : ∀ {x xs D} → memN x D ≡ true → xs ⊆ D → (x ∷ xs) ⊆ D
⊆-∷ {x} {xs} {D} m ⟨ p ⟩ = ⟨ (λ n q → go n (mem-++′ n (x ∷ []) xs q)) ⟩
  where
    one : ∀ n → memN n (x ∷ []) ≡ true → memN n D ≡ true
    one n q = go₁ (n ≡ᵇ x) refl q
      where
        go₁ : ∀ b → (n ≡ᵇ x) ≡ b → b ∨ false ≡ true → memN n D ≡ true
        go₁ true  e _ = subst (λ z → memN z D ≡ true) (sym (Data.Nat.Properties.≡ᵇ⇒≡ n x (subst Data.Bool.T (sym e) tt))) m
          where import Data.Bool
        go₁ false e ()
    go : ∀ n → (memN n (x ∷ []) ≡ true) ⊎ (memN n xs ≡ true) → memN n D ≡ true
    go n (inj₁ a) = one n a
    go n (inj₂ b) = p n b

mem-of : ∀ {x xs D} → (x ∷ xs) ⊆ D → memN x D ≡ true
mem-of {x} {xs} ⟨ p ⟩ = p x (here-m x xs)

-- a non-empty list's head, in scope
hd-in : ∀ {xs D m} → length xs ≡ suc m → xs ⊆ D → memN (hd xs) D ≡ true
hd-in {x ∷ xs} _ p = mem-of p

-- the defined names first
⊆-pre : ∀ ys {xs D} → xs ⊆ D → xs ⊆ (ys ++ D)
⊆-pre ys p = ⊆-++ʳ ys p

------------------------------------------------------------------------
-- 2. FRESH NAMES: consecutive, so distinct
------------------------------------------------------------------------

len-freshV : ∀ n c → length (proj₁ (freshV n c)) ≡ n
len-freshV zero    c = refl
len-freshV (suc n) c = cong suc (len-freshV n (suc c))

-- every fresh name from `c` is at least `c`
fresh-ge : ∀ n c x → memN x (proj₁ (freshV n c)) ≡ true → c ≤ x
fresh-ge zero    c x ()
fresh-ge (suc n) c x m = go (x ≡ᵇ c) refl m
  where
    go : ∀ b → (x ≡ᵇ c) ≡ b → b ∨ memN x (proj₁ (freshV n (suc c))) ≡ true → c ≤ x
    go true  e _ = Data.Nat.Properties.≤-reflexive (sym (Data.Nat.Properties.≡ᵇ⇒≡ x c (subst Data.Bool.T (sym e) tt)))
      where import Data.Bool
    go false e q = Data.Nat.Properties.≤-trans (Data.Nat.Properties.n≤1+n c) (fresh-ge n (suc c) x q)

private
  not-mem : ∀ n c → memN c (proj₁ (freshV n (suc c))) ≡ false
  not-mem n c = go (memN c (proj₁ (freshV n (suc c)))) refl
    where
      go : ∀ b → memN c (proj₁ (freshV n (suc c))) ≡ b → b ≡ false
      go true  e = Data.Empty.⊥-elim (Data.Nat.Properties.1+n≰n (fresh-ge n (suc c) c e))
        where import Data.Empty
      go false e = refl

uniq-freshV : ∀ n c → uniqB (proj₁ (freshV n c)) ≡ true
uniq-freshV zero    c = refl
uniq-freshV (suc n) c = subst (λ b → not b ∧ uniqB (proj₁ (freshV n (suc c))) ≡ true) (sym (not-mem n c)) (uniq-freshV n (suc c))

-- the counter after `n` names
freshV-end : ∀ n c → proj₂ (freshV n c) ≡ c + n
freshV-end zero    c = sym (Data.Nat.Properties.+-identityʳ c)
freshV-end (suc n) c = trans (freshV-end n (suc c)) (sym (Data.Nat.Properties.+-suc c n))

-- names in a row, in two parts
freshV-++ : ∀ m n c → proj₁ (freshV (m + n) c) ≡ proj₁ (freshV m c) ++ proj₁ (freshV n (proj₂ (freshV m c)))
freshV-++ zero    n c = refl
freshV-++ (suc m) n c = cong (c ∷_) (freshV-++ m n (suc c))

------------------------------------------------------------------------
-- 3. ★ THE INVARIANT, inside the program's universe
------------------------------------------------------------------------

module L (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open Lowering U ncty
  open Once.LinCore.EmitVop.VopShape fmt {FS} ldConst using (vopI)

  -- ★ a direct call of block `idx p`, of its key's widths, passes the check (`VShProg.callOK-at`
  -- with `VShBF.callee-all`, from `LowRet`): the call facts are owed under it, so `LowRet` itself
  -- is proved without it (no circularity)
  CallH : Set
  CallH = ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) as rs → length as ≡ argWs σ → length rs ≡ wsz (BSig.cod σ)
        → callOK VP (nameOf (idx p)) as rs ≡ true

  ----------------------------------------------------------------------
  -- names at a shape: in scope, of their types' widths
  ----------------------------------------------------------------------

  OkW : List ℕ → LTy → Nm → Set
  OkW D A n = n ⊆ D × length n ≡ wsz A

  OkA : List ℕ → ∀ {xs : List LTy} → All (λ _ → Nm) xs → Set
  OkA D {[]}     []       = ⊤
  OkA D {A ∷ xs} (n ∷ ns) = OkW D A n × OkA D ns

  OkN : ∀ {sh} → List ℕ → Nms sh → Set
  OkN D nm = OkA D (Nms.envN nm) × OkA D (Nms.opdN nm)

  SzA : ∀ {xs : List LTy} → All (λ _ → Nm) xs → Set
  SzA {[]}     []       = ⊤
  SzA {A ∷ xs} (n ∷ ns) = length n ≡ wsz A × SzA ns

  okA-wk : ∀ {D D′ xs} {ns : All (λ _ → Nm) xs} → D ⊆ D′ → OkA D ns → OkA D′ ns
  okA-wk {ns = []}     w tt              = tt
  okA-wk {ns = n ∷ ns} w ((s , l) , o)   = (⊆-tr s w , l) , okA-wk w o

  okN-wk : ∀ {D D′ sh} {nm : Nms sh} → D ⊆ D′ → OkN D nm → OkN D′ nm
  okN-wk w (e , o) = okA-wk w e , okA-wk w o

  okA-sz : ∀ {D xs} {ns : All (λ _ → Nm) xs} → OkA D ns → SzA ns
  okA-sz {ns = []}     tt            = tt
  okA-sz {ns = n ∷ ns} ((_ , l) , o) = l , okA-sz o

  okA-cat : ∀ {D xs} {ns : All (λ _ → Nm) xs} → OkA D ns → catA ns ⊆ D
  okA-cat {ns = []}     tt            = ⊆-[]
  okA-cat {ns = n ∷ ns} ((s , _) , o) = ⊆-app s (okA-cat o)

  cat-okA : ∀ {D xs} {ns : All (λ _ → Nm) xs} → SzA ns → catA ns ⊆ D → OkA D ns
  cat-okA {ns = []}     tt      s = tt
  cat-okA {ns = n ∷ ns} (l , z) s = (⊆-l n s , l) , cat-okA z (⊆-r n s)

  flat-ok : ∀ {D sh} {nm : Nms sh} → OkN D nm → flatN nm ⊆ D
  flat-ok (e , o) = ⊆-app (okA-cat e) (okA-cat o)

  -- two name lists at the same types: the same length in all
  szA-len : ∀ {xs} {ns ms : All (λ _ → Nm) xs} → SzA ns → SzA ms → length (catA ns) ≡ length (catA ms)
  szA-len {ns = []}     {[]}     _       _       = refl
  szA-len {ns = n ∷ ns} {m ∷ ms} (a , z) (b , y) =
    trans (Data.List.Properties.length-++ n) (trans (cong₂ _+_ (trans a (sym b)) (szA-len z y)) (sym (Data.List.Properties.length-++ m)))

  flat-len : ∀ {sh} {nm nm′ : Nms sh} → SzA (Nms.envN nm) × SzA (Nms.opdN nm) → SzA (Nms.envN nm′) × SzA (Nms.opdN nm′)
           → length (flatN nm) ≡ length (flatN nm′)
  flat-len {nm = e ∥ₙ o} {e′ ∥ₙ o′} (a , b) (c , d) =
    trans (Data.List.Properties.length-++ (catA e)) (trans (cong₂ _+_ (szA-len a c) (szA-len b d)) (sym (Data.List.Properties.length-++ (catA e′))))

  ----------------------------------------------------------------------
  -- ★ a good code, a good block, a good region
  ----------------------------------------------------------------------

  record GoodC (bs : List (VBlock ℕ)) (S : ℕ → List ℕ) (D : List ℕ) (c : VCode ℕ) : Set where
    constructor gc
    field
      sc : Sc S D c
      tg : codeT bs c ≡ true
      cl : CallH → callsC VP c ≡ true
      op : allI vopI c ≡ true
      rt : retC mr c ≡ true

  GoodB : List (VBlock ℕ) → (ℕ → List ℕ) → List ℕ → VBlock ℕ → Set
  GoodB bs S s b = uniqB (VBlock.params b) ≡ true × GoodC bs S (VBlock.params b ++ s) (VBlock.body b)

  data GoodR (bs : List (VBlock ℕ)) (S : ℕ → List ℕ) : List (VBlock ℕ) → List (List ℕ) → Set where
    []  : GoodR bs S [] []
    _∷_ : ∀ {b s R Ss} → GoodB bs S s b → GoodR bs S R Ss → GoodR bs S (b ∷ R) (s ∷ Ss)

  goodR-++ : ∀ {bs S R₁ Ss₁ R₂ Ss₂} → GoodR bs S R₁ Ss₁ → GoodR bs S R₂ Ss₂ → GoodR bs S (R₁ ++ R₂) (Ss₁ ++ Ss₂)
  goodR-++ []      g = g
  goodR-++ (b ∷ r) g = b ∷ goodR-++ r g

  good-leave : ∀ {bs S D} → GoodC bs S D leave
  good-leave = gc tt refl (λ _ → refl) refl refl

  good-wk : ∀ {bs S D D′ c} → D ⊆ D′ → GoodC bs S D c → GoodC bs S D′ c
  good-wk {S = S} {c = c} ⟨ w ⟩ (gc s t l o r) = gc (sc-weak S c w s) t l o r

  ----------------------------------------------------------------------
  -- ★ the final blocks and scopes at a run's labels
  ----------------------------------------------------------------------

  AgB : List (VBlock ℕ) → ℕ → List (VBlock ℕ) → Set
  AgB bs n []      = ⊤
  AgB bs n (b ∷ R) = blockAt bs n ≡ just b × AgB bs (suc n) R

  AgS : (ℕ → List ℕ) → ℕ → List (List ℕ) → Set
  AgS S n []       = ⊤
  AgS S n (s ∷ Ss) = S n ≡ s × AgS S (suc n) Ss

  agB-++ : ∀ bs n R₁ {R₂} → AgB bs n (R₁ ++ R₂) → AgB bs n R₁ × AgB bs (n + length R₁) R₂
  agB-++ bs n []       {R₂} a = tt , subst (λ m → AgB bs m R₂) (sym (Data.Nat.Properties.+-identityʳ n)) a
  agB-++ bs n (b ∷ R₁) {R₂} (e , a) =
    (e , proj₁ (agB-++ bs (suc n) R₁ a)) , subst (λ m → AgB bs m R₂) (sym (Data.Nat.Properties.+-suc n (length R₁))) (proj₂ (agB-++ bs (suc n) R₁ a))

  agS-++ : ∀ S n Ss₁ {Ss₂} → AgS S n (Ss₁ ++ Ss₂) → AgS S n Ss₁ × AgS S (n + length Ss₁) Ss₂
  agS-++ S n []        {Ss₂} a = tt , subst (λ m → AgS S m Ss₂) (sym (Data.Nat.Properties.+-identityʳ n)) a
  agS-++ S n (s ∷ Ss₁) {Ss₂} (e , a) =
    (e , proj₁ (agS-++ S (suc n) Ss₁ a)) , subst (λ m → AgS S m Ss₂) (sym (Data.Nat.Properties.+-suc n (length Ss₁))) (proj₂ (agS-++ S (suc n) Ss₁ a))

  agB-at : ∀ {bs n m R} → n ≡ m → AgB bs n R → AgB bs m R
  agB-at refl a = a

  agS-at : ∀ {S n m Ss} → n ≡ m → AgS S n Ss → AgS S m Ss
  agS-at refl a = a

  -- the whole list agrees with itself past its prefix
  agB-self : ∀ B R → AgB (B ++ R) (length B) R
  agB-self B []      = tt
  agB-self B (b ∷ R) = blk B , subst (λ X → AgB X (suc (length B)) R) (Data.List.Properties.++-assoc B (b ∷ []) R)
                                     (agB-at {bs = (B ++ b ∷ []) ++ R} (len-snoc B b) (agB-self (B ++ b ∷ []) R))
    where
      blk : ∀ B → blockAt (B ++ b ∷ R) (length B) ≡ just b
      blk []      = refl
      blk (x ∷ B) = blk B
      len-snoc : ∀ B b → length (B ++ b ∷ []) ≡ suc (length B)
      len-snoc []      b = refl
      len-snoc (x ∷ B) b = cong suc (len-snoc B b)

  lookupS : List (List ℕ) → ℕ → List ℕ
  lookupS []       l       = []
  lookupS (s ∷ Ss) zero    = s
  lookupS (s ∷ Ss) (suc l) = lookupS Ss l

  agS-self : ∀ Ss → AgS (lookupS Ss) 0 Ss
  agS-self Ss = go Ss 0 (λ l → refl)
    where
      go : ∀ Ss′ n → (∀ l → lookupS Ss (n + l) ≡ lookupS Ss′ l) → AgS (lookupS Ss) n Ss′
      go []        n h = tt
      go (s ∷ Ss′) n h = trans (cong (lookupS Ss) (sym (Data.Nat.Properties.+-identityʳ n))) (h 0)
                       , go Ss′ (suc n) (λ l → trans (cong (lookupS Ss) (sym (Data.Nat.Properties.+-suc n l))) (h (suc l)))

  ----------------------------------------------------------------------
  -- ★ A RUN of the builder from blocks `B`, its code at `D`
  ----------------------------------------------------------------------

  Wo : Set₁
  Wo = List (VBlock ℕ) → (ℕ → List ℕ) → Set

  record Run (Ω : Wo) (B : List (VBlock ℕ)) (D : List ℕ) (r : VCode ℕ × St) : Set where
    constructor run
    field
      R  : List (VBlock ℕ)
      Ss : List (List ℕ)
      ln : length Ss ≡ length R
      fr : St.blks (proj₂ r) ≡ B ++ R
      ok : ∀ bs S → Ω bs S → AgB bs (length B) R → AgS S (length B) Ss → GoodC bs S D (proj₁ r) × GoodR bs S R Ss

  -- ★ a continuation: on names at its shape in scope, for any state
  KH : ∀ {T} → Wo → List ℕ → Kont T → Set
  KH Ω Dk k = ∀ nT σ D → OkN D nT → Dk ⊆ D → Run Ω (St.blks σ) D (k nT σ)

  -- on `w` names in scope
  KN : Wo → List ℕ → ℕ → (Nm → St → VCode ℕ × St) → Set
  KN Ω Dk w kk = ∀ r σ D → length r ≡ w → r ⊆ D → Dk ⊆ D → Run Ω (St.blks σ) D (kk r σ)

  -- a run that emits a final code, no block
  run-none : ∀ {Ω B D c} σ → St.blks σ ≡ B → (∀ bs S → Ω bs S → GoodC bs S D c) → Run Ω B D (c , σ)
  run-none {B = B} σ e g =
    run [] [] refl (trans e (sym (Data.List.Properties.++-identityʳ B))) (λ bs S w _ _ → g bs S w , [])

  run-leave : ∀ {Ω D} σ → Run Ω (St.blks σ) D (leave , σ)
  run-leave σ = run-none σ refl (λ _ _ _ → good-leave)

  run-wk : ∀ {Ω B D D′ r} → D ⊆ D′ → Run Ω B D r → Run Ω B D′ r
  run-wk w (run R Ss ln fr ok) = run R Ss ln fr (λ bs S x a b → good-wk w (proj₁ (ok bs S x a b)) , proj₂ (ok bs S x a b))

  run-Ω : ∀ {Ω Ω′ : Wo} {B D r} → (∀ bs S → Ω′ bs S → Ω bs S) → Run Ω B D r → Run Ω′ B D r
  run-Ω f (run R Ss ln fr ok) = run R Ss ln fr (λ bs S x a b → ok bs S (f bs S x) a b)

  ----------------------------------------------------------------------
  -- ★ instructions before a code
  ----------------------------------------------------------------------

  GoodI : List ℕ → VIns ℕ → Set
  GoodI D i = useI i ⊆ D × (CallH → callI VP i ≡ true) × vopI i ≡ true

  GoodL : List ℕ → List (VIns ℕ) → Set
  GoodL D []       = ⊤
  GoodL D (i ∷ is) = GoodI D i × GoodL (defI i ++ D) is

  afterL : List ℕ → List (VIns ℕ) → List ℕ
  afterL D []       = D
  afterL D (i ∷ is) = afterL (defI i ++ D) is

  after-⊇ : ∀ D is → D ⊆ afterL D is
  after-⊇ D []       = ⊆-refl
  after-⊇ D (i ∷ is) = ⊆-tr (⊆-pre (defI i) ⊆-refl) (after-⊇ (defI i ++ D) is)

  good-seqI : ∀ {bs S} D is c → GoodL D is → GoodC bs S (afterL D is) c → GoodC bs S D (seqI is c)
  good-seqI D []       c _          g = g
  good-seqI D (i ∷ is) c (gi , gl) g =
    gc (proj₁ gi , GoodC.sc g′) (GoodC.tg g′) (λ ch → ∧-i (proj₁ (proj₂ gi) ch) (GoodC.cl g′ ch)) (∧-i (proj₂ (proj₂ gi)) (GoodC.op g′)) (GoodC.rt g′)
    where g′ = good-seqI (defI i ++ D) is c gl g

  pre-eq : ∀ is (r : VCode ℕ × St) → pre is r ≡ (seqI is (proj₁ r) , proj₂ r)
  pre-eq []       r = refl
  pre-eq (i ∷ is) r = cong (λ q → (i ⨾ proj₁ q) , proj₂ q) (pre-eq is r)

  run-seqI : ∀ {Ω B D} is c σ → GoodL D is → Run Ω B (afterL D is) (c , σ) → Run Ω B D (seqI is c , σ)
  run-seqI {D = D} is c σ g (run R Ss ln fr ok) =
    run R Ss ln fr (λ bs S x a b → good-seqI D is c g (proj₁ (ok bs S x a b)) , proj₂ (ok bs S x a b))

  run-pre : ∀ {Ω B D} is r → GoodL D is → Run Ω B (afterL D is) r → Run Ω B D (pre is r)
  run-pre {Ω} {B} {D} is r g h = subst (Run Ω B D) (sym (pre-eq is r)) (run-seqI is (proj₁ r) (proj₂ r) g h)

  -- the plain instructions: a load list, a store list
  goodL-++ : ∀ D is js → GoodL D is → GoodL (afterL D is) js → GoodL D (is ++ js)
  goodL-++ D []       js _        g = g
  goodL-++ D (i ∷ is) js (gi , g) h = gi , goodL-++ (defI i ++ D) is js g h

  after-++ : ∀ D is js → afterL D (is ++ js) ≡ afterL (afterL D is) js
  after-++ D []       js = refl
  after-++ D (i ∷ is) js = after-++ (defI i ++ D) is js

  ----------------------------------------------------------------------
  -- ★ blocks reserved and filled
  ----------------------------------------------------------------------

  ph : VBlock ℕ
  ph = vblock [] leave

  setAt-++ : ∀ (B : List (VBlock ℕ)) {xs} i b → setAt (B ++ xs) (length B + i) b ≡ B ++ setAt xs i b
  setAt-++ []      i b = refl
  setAt-++ (x ∷ B) i b = cong (x ∷_) (setAt-++ B i b)

  len-fr : ∀ {σ : St} {B R} → St.blks σ ≡ B ++ R → length (St.blks σ) ≡ length B + length R
  len-fr {B = B} e = trans (cong length e) (Data.List.Properties.length-++ B)

  -- a target there, of its arity
  tgt-of : ∀ bs l {b} as → blockAt bs l ≡ just b → length as ≡ length (VBlock.params b) → tgtOK bs l as ≡ true
  tgt-of bs l {b} as e q =
    subst (λ m → Data.Maybe.maybe′ (λ b′ → length as ≡ᵇ length (VBlock.params b′)) false m ≡ true) (sym e)
          (subst (λ n → (length as ≡ᵇ n) ≡ true) q (Once.LinCore.EmitNames.refl-ᵇ fmt (length as)))
    where import Data.Maybe
          import Once.LinCore.EmitNames
