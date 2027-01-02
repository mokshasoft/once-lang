-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.Lowering — plan 0.159, D744 item 4: ★ THE LOWERING'S RUN INVARIANT, WHAT THE CELL
-- TRAMPOLINES' RUNS READ OF IT (`VCode.Shape.CellTrampolines`, `VCode.Sim.Trampoline`).
--
-- In sections:
--   * § Invariant — the run invariant (`L`), the call hypothesis (`CH`);
--   * § FrameKit — the frame kit for its runs (`K`);
--   * § Node, § ListCopy, § Call — the constructs a trampoline's code is made of (`Mu`, `Cp`, `Cl`);
--   * § Obligations — a finished run's returns (`Rt`).
-- (Plan 0.159, ana: the whole lowering's induction, `Lw`, and the obligations over it, `Tp`, `Ob`, with the modules
-- reading them, `Shape.Trampolines`, `Shape.BlockFunction`, `Arm.Monoid.Shape*`, were off every root's path: the
-- root takes the program the passes leave as decided, `VCode.Check.Program.ProgOK`. Deleted as dead code.)
-- (D812: the program-level form, `VCode.Shape.LoweredProgram`, was dead code and is deleted.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ; suc; _+_; _≡ᵇ_; zero)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.VCode.Shape.Lowering (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; T; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; map)
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.Product.Base using (_×_; _,_; proj₁; proj₂; Σ)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
import Data.List.Properties
import Data.Nat.Properties
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax fmt using (LTy; LF; Kone; _⊕f_; Fn; many; One; _⊗t_)
open import Once.LinCore.Core.Values fmt bw using (wsz)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty; allK; module In)
open import Once.LinCore.Lower fmt bw using (nameOf; nameA; idx)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; module VBlock; VIns; VCode; _⨾_; leave; vtag; jmp; brt; valloc; vcall; vcallc; module VFun; ret)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; defI; blockAt)
open import Once.LinCore.VCode.Check.Soundness fmt using (codeT; tgtOK; callI; callsC; callOK; allI; retC; uniqB; retF)
open import Once.LinCore.VCode.Shape.Scope fmt using (Sc; _⊆_; ⟨_⟩; mem-++′; sub-++ʳ; ⊆-++ˡ; ⊆-++ʳ; ∈h; ∈ₙ-mem)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Compile.NullKeys fmt bw using (NullW; null-w; module NK)
import Once.LinCore.VCode.Emit.Vop
open import Data.Bool.Base using (true; false; _∨_; Bool)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using ([]; _∷_; length; List; _++_)
import Once.LinCore.VCode.Emit.Names
import Data.List
open import Once.LinCore.Image.Configurations fmt bw using (_∣_)
open import Data.Bool.ListAction using (all)

------------------------------------------------------------------------
-- § Invariant
--
-- (was `VShLBase`) — plan 0.159, D744 item 4 (the lowering's Shape,
-- O1–O4 of wave 4): ★ THE INVARIANT OF `VCode.Compile.Lower.lowC`/`lowI` RUNS.
--
-- A run of the builder from blocks `B` ends with `B ++ R` (`Run.fr`: it
-- touches no block it did not reserve, and fills every block it reserved),
-- and carries a GHOST scope per reserved block (`Ss`, the names defined on
-- every path into its head). Against ANY final block list `bs` and scope
-- `S` that agree with `R` and `Ss` at the run's labels (`AgB`, `AgS`), and
-- an outer fact `Ω` (a loop's head and exit, for its body's dispatch),
-- the run's code and its blocks are good (`GoodC`, `GoodR`): scoped over
-- `S` (`VCode.Shape.Scope.Sc`), their jumps' targets in `bs` of their arity
-- (`codeT`), their direct calls checked (`callsC`), their sigops shaped
-- (`allI vopI`), their returns of `mr` words (`retC`), and each block's
-- parameters distinct. Names carried at a shape are in scope and of their
-- types' widths (`OkN`). Continuations are hypotheses of the same form
-- (`KH`, `KN`).
------------------------------------------------------------------------

-- a key's argument words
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

------------------------------------------------------------------------
-- 3. ★ THE INVARIANT, inside the program's universe
------------------------------------------------------------------------

-- ★ the direct calls' check (`L.CallH`): a call of block `idx p`, and (plan 0.159 arm 3, foldl) a call of a key's
-- accumulator entry at the site (`Lowering.siteK`: the view's and the fold's operand words, then the accumulator's; the
-- closure's answer back) — of no return width (`L`'s `mr`), so one for every instance
module CH (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U) (VP : List (VFun ℕ)) where
  open Lowering U ncty

  record CallHR : Set where
    field
      blk : ∀ {σ} {κ : Key σ} (p : (σ , κ) ∈ allK U) as rs → length as ≡ argWs σ → length rs ≡ wsz (BSig.cod σ)
          → callOK VP (nameOf (idx p)) as rs ≡ true
      acc : ∀ {E X g B R} {κ : Key (bsig (just E) X (Fn many g B R))} (p : (_ , κ) ∈ allK U) {h} → accFn (idx p) κ ≡ just h
          → ∀ as rs → length as ≡ wsz E + wsz (X ⊗t B) → length rs ≡ wsz R → callOK VP (nameA (idx p)) as rs ≡ true

module L (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open Lowering U ncty
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FSm} ldConst using (vopI)

  -- ★ a direct call of block `idx p`, of its key's widths, passes the check
  -- (plan 0.159 arm 3, foldl) and a call of a key's accumulator entry at the site: `CH.CallHR`
  CallH : Set
  CallH = CH.CallHR U ncty VP

  -- … at block `j`, a call of signature `σ`'s widths
  CallAt : ℕ → BSig → Set
  CallAt j σ = CallH → ∀ as rs → length as ≡ argWs σ → length rs ≡ wsz (BSig.cod σ) → callOK VP (nameOf j) as rs ≡ true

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

  okA-wk : ∀ {D D′ xs} {ns : All (λ _ → Nm) xs} → D ⊆ D′ → OkA D ns → OkA D′ ns
  okA-wk {ns = []}     w tt              = tt
  okA-wk {ns = n ∷ ns} w ((s , l) , o)   = (⊆-tr s w , l) , okA-wk w o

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
          (subst (λ n → (length as ≡ᵇ n) ≡ true) q (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt (length as)))
    where import Data.Maybe
          import Once.LinCore.VCode.Emit.Names

------------------------------------------------------------------------
-- § FrameKit
--
-- (was `VShLKit`) — plan 0.159, D744 item 4 (the lowering's Shape):
-- ★ THE FRAME KIT for `VCode.Shape.Lowering (§ Invariant)`'s runs: a block list in normal form
-- `B ++ X` through reserves and fills (`res-fr`, `fill-at`), a sub-run's
-- agreement cut out of its parent's (`agB-sub`, `agS-sub`), and the plain
-- instruction lists the lowering emits (`ldN`, `stN`, tags), good at `D`.
------------------------------------------------------------------------

len-snoc : ∀ {A : Set} (B : List A) b → length (B ++ b ∷ []) ≡ suc (length B)
len-snoc []      b = refl
len-snoc (x ∷ B) b = cong suc (len-snoc B b)

+1 : ∀ n → n + 1 ≡ suc n
+1 n = Data.Nat.Properties.+-comm n 1

+2 : ∀ n → n + 2 ≡ suc (suc n)
+2 n = Data.Nat.Properties.+-comm n 2

+0 : ∀ n → n ≡ n + 0
+0 n = sym (Data.Nat.Properties.+-identityʳ n)

-- a list's names: among its head and its tail (a list's head and tail, whatever its length)
hd-drop : ∀ xs → xs ⊆ (hd xs ∷ Data.List.drop 1 xs)
hd-drop []       = ⟨ (λ n ()) ⟩
hd-drop (x ∷ xs) = ⊆-refl

-- (each name of the list is the last or among the rest: `initN` drops the last only)
cellOrd-⊇ : ∀ xs → xs ⊆ cellOrd xs
cellOrd-⊇ []       = ⊆-[]
cellOrd-⊇ (x ∷ xs) = ⟨ (λ n m → go x xs n m) ⟩
  where
    -- n among x ∷ xs: it is the last, or among the list without its last
    go : ∀ x xs n → memN n (x ∷ xs) ≡ true → memN n (lastN (x ∷ xs) ∷ initN (x ∷ xs)) ≡ true
    go x []       n m = m
    go x (y ∷ ys) n m = split (n ≡ᵇ x) refl m
      where
        split : ∀ b → (n ≡ᵇ x) ≡ b → b ∨ memN n (y ∷ ys) ≡ true → memN n (lastN (y ∷ ys) ∷ x ∷ initN (y ∷ ys)) ≡ true
        split true  e _ = ∨-r (n ≡ᵇ lastN (y ∷ ys)) (subst (λ b → b ∨ memN n (initN (y ∷ ys)) ≡ true) (sym e) refl)
        split false e q = shuffle (go y ys n q)
          where
            shuffle : memN n (lastN (y ∷ ys) ∷ initN (y ∷ ys)) ≡ true → memN n (lastN (y ∷ ys) ∷ x ∷ initN (y ∷ ys)) ≡ true
            shuffle q′ = or3 (n ≡ᵇ lastN (y ∷ ys)) q′
              where
                or3 : ∀ a → a ∨ memN n (initN (y ∷ ys)) ≡ true → a ∨ ((n ≡ᵇ x) ∨ memN n (initN (y ∷ ys))) ≡ true
                or3 true  _ = refl
                or3 false r = ∨-r (n ≡ᵇ x) r

------------------------------------------------------------------------

module K (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
         (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open Lowering U ncty

  ----------------------------------------------------------------------
  -- ★ the frame
  ----------------------------------------------------------------------

  res-fr : ∀ {σ : St} {B X} → St.blks σ ≡ B ++ X → St.blks (proj₂ (reserve σ)) ≡ B ++ (X ++ ph ∷ [])
  res-fr {B = B} {X} e = trans (cong (_++ ph ∷ []) e) (Data.List.Properties.++-assoc B X (ph ∷ []))

  fr-0 : ∀ (σ : St) → St.blks σ ≡ St.blks σ ++ []
  fr-0 σ = sym (Data.List.Properties.++-identityʳ (St.blks σ))

  fill-at : ∀ {σ : St} {B X} i b l → St.blks σ ≡ B ++ X → l ≡ length B + i → St.blks (fill l b σ) ≡ B ++ setAt X i b
  fill-at {σ} {B} {X} i b l e q = trans (cong₂ (λ z m → setAt z m b) e q) (setAt-++ B i b)

  -- a sub-run after `r₀`: the frame through it
  fr-then : ∀ {σ σ′ : St} {B X R} → St.blks σ ≡ B ++ X → St.blks σ′ ≡ St.blks σ ++ R → St.blks σ′ ≡ B ++ (X ++ R)
  fr-then {B = B} {X} {R} e e′ = trans e′ (trans (cong (_++ R) e) (Data.List.Properties.++-assoc B X R))

  agB-sub : ∀ {bs n m X} P R Q → AgB bs n X → X ≡ P ++ R ++ Q → m ≡ n + length P → AgB bs m R
  agB-sub {bs} {n} P R Q a refl refl = proj₁ (agB-++ bs (n + length P) R (proj₂ (agB-++ bs n P a)))

  agS-sub : ∀ {S n m X} P R Q → AgS S n X → X ≡ P ++ R ++ Q → m ≡ n + length P → AgS S m R
  agS-sub {S} {n} P R Q a refl refl = proj₁ (agS-++ S (n + length P) R (proj₂ (agS-++ S n P a)))

  -- a scope agreed: contained
  sc-of : ∀ {S : ℕ → List ℕ} {l D} → S l ≡ D → S l ⊆ D
  sc-of e = subst (λ x → x ⊆ _) (sym e) ⊆-refl

  -- a final block agreed at a label spelled otherwise
  blk-at : ∀ {bs l l′ b} → l ≡ l′ → blockAt bs l′ ≡ just b → blockAt bs l ≡ just b
  blk-at refl e = e

  scp-at : ∀ {S : ℕ → List ℕ} {l l′ D} → l ≡ l′ → S l′ ≡ D → S l ≡ D
  scp-at refl e = e

  ----------------------------------------------------------------------
  -- ★ plain instruction lists
  ----------------------------------------------------------------------

  -- loads from `p`: the loaded names defined
  ldN-ok : ∀ D p o ns → memN p D ≡ true → GoodL D (ldN p o ns)
  ldN-ok D p o []       m = tt
  ldN-ok D p o (n ∷ ns) m = (⊆-∷ m ⊆-[] , (λ _ → refl) , refl) , ldN-ok (n ∷ D) p (suc o) ns (∨-r (p ≡ᵇ n) m)

  ldN-def : ∀ D p o ns → ns ⊆ afterL D (ldN p o ns)
  ldN-def D p o []       = ⊆-[]
  ldN-def D p o (n ∷ ns) = ⊆-∷ (mem-after (n ∷ D) (ldN p (suc o) ns) n (here-m n D)) (ldN-def (n ∷ D) p (suc o) ns)
    where
      mem-after : ∀ D′ is x → memN x D′ ≡ true → memN x (afterL D′ is) ≡ true
      mem-after D′ is x m = _⊆_.get (after-⊇ D′ is) x m

  -- stores into `p`: nothing defined
  stN-ok : ∀ D p o ns → memN p D ≡ true → ns ⊆ D → GoodL D (stN p o ns)
  stN-ok D p o []       m s = tt
  stN-ok D p o (n ∷ ns) m s = (⊆-∷ m (⊆-∷ (mem-of s) ⊆-[]) , (λ _ → refl) , refl) , stN-ok D p (suc o) ns m (⊆-r (n ∷ []) s)

  stN-after : ∀ D p o ns → afterL D (stN p o ns) ≡ D
  stN-after D p o []       = refl
  stN-after D p o (n ∷ ns) = stN-after D p (suc o) ns

  -- tags: the tagged names defined
  tags-ok : ∀ D t ns → GoodL D (map (λ n → vtag n t) ns)
  tags-ok D t []       = tt
  tags-ok D t (n ∷ ns) = (⊆-[] , (λ _ → refl) , refl) , tags-ok (n ∷ D) t ns

  tags-def : ∀ D t ns → ns ⊆ afterL D (map (λ n → vtag n t) ns)
  tags-def D t []       = ⊆-[]
  tags-def D t (n ∷ ns) = ⊆-∷ (_⊆_.get (after-⊇ (n ∷ D) (map (λ n → vtag n t) ns)) n (here-m n D)) (tags-def (n ∷ D) t ns)

  freeIf-ok : ∀ D b p n → memN p D ≡ true → GoodL D (freeIf b p n)
  freeIf-ok D true  p n m = (⊆-∷ m ⊆-[] , (λ _ → refl) , refl) , tt
  freeIf-ok D false p n m = tt

  freeIf-after : ∀ D b p n → afterL D (freeIf b p n) ≡ D
  freeIf-after D true  p n = refl
  freeIf-after D false p n = refl

------------------------------------------------------------------------
-- § Node
--
-- (was `VShLMu`) — plan 0.159, D744 item 4 (the lowering's Shape):
-- ★ THE BRANCH AND JOIN (`VCode.Compile.Lower.branchJ`) AND A NODE'S LAYOUT (`muIn`,
-- `muOut`, `xchgL`) KEEP `VCode.Shape.Lowering (§ Invariant)`'s RUN INVARIANT. The branch reserves
-- its two sides and the join, each scoped by the names at the branch
-- (`Ss = D ∷ D ∷ D ∷ …`); a side's jump to the join is of the join's
-- arity, its scope there (`ΩJ`, from the final list's join block).
------------------------------------------------------------------------

-- ★ a μ's layout, by its layer: `1 + G` null-nil, else a cell
data LayV : LF → MuLay → Set where
  v-null : ∀ G → LayV (Kone ⊕f G) lay-null
  v-cell : ∀ {F} → LayV F lay-cell

module Mu (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty

  -- the join block at `J`, of `w` parameters, its scope among `D`
  JoinAt : List (VBlock ℕ) → (ℕ → List ℕ) → ℕ → ℕ → List ℕ → Set
  JoinAt bs S J w D = (Σ (VBlock ℕ) λ b → blockAt bs J ≡ just b × length (VBlock.params b) ≡ w) × S J ⊆ D

  ΩJ : Wo → ℕ → ℕ → List ℕ → Wo
  ΩJ Ω J w D bs S = Ω bs S × JoinAt bs S J w D

  -- a side of the branch, given the join's label
  ZH : Wo → ℕ → List ℕ → (ℕ → St → VCode ℕ × St) → Set
  ZH Ω w D z = ∀ J σ → Run (ΩJ Ω J w D) (St.blks σ) D (z J σ)

  -- a jump to the join, its `w` names defined
  jmpJ-ok : ∀ {bs S} {Ω : Wo} J w D D′ r → ΩJ Ω J w D bs S → length r ≡ w → r ⊆ D′ → D ⊆ D′ → GoodC bs S D′ (jmp J r)
  jmpJ-ok {bs} J w D D′ r (_ , ((b , eb , lb) , sJ)) lr sr dd = gc (sr , ⊆-tr sJ dd) (tgt-of bs J r eb (trans lr (sym lb))) (λ _ → refl) refl refl

  ----------------------------------------------------------------------
  -- ★ the branch and join
  ----------------------------------------------------------------------

  branchJ-ok : ∀ {Ω Dk D} t w z nz k σ → memN t D ≡ true → Dk ⊆ D → ZH Ω w D z → ZH Ω w D nz → KN Ω Dk w k
             → Run Ω (St.blks σ) D (branchJ t w z nz k σ)
  branchJ-ok {Ω} {Dk} {D} t w z nz k σ mt dk zh nzh kn = run R Ss lnR efin ok
    where
      B = St.blks σ
      σ₁ = proj₂ (reserve σ)
      σ₂ = proj₂ (reserve σ₁)
      σ₃ = proj₂ (reserve σ₂)
      L0 = length B
      L1 = proj₁ (reserve σ₁)
      J  = proj₁ (reserve σ₂)
      js = proj₁ (freshN w σ₃)
      σ₄ = proj₂ (freshN w σ₃)
      rz = z J σ₄
      Hz = zh J σ₄
      b0 = vblock [] (proj₁ rz)
      σ₅ = fill L0 b0 (proj₂ rz)
      rnz = nz J σ₅
      Hnz = nzh J σ₅
      b1 = vblock [] (proj₁ rnz)
      σ₆ = fill L1 b1 (proj₂ rnz)
      rk = k js σ₆
      Hk = kn js σ₆ (js ++ D) (len-freshV w (St.fresh σ₃)) (⊆-++ˡ js) (⊆-pre js dk)
      bJ = vblock js (proj₁ rk)
      Rz = Run.R Hz
      Rnz = Run.R Hnz
      Rk = Run.R Hk
      Sz = Run.Ss Hz
      Snz = Run.Ss Hnz
      Sk = Run.Ss Hk
      R = b0 ∷ b1 ∷ bJ ∷ ((Rz ++ Rnz) ++ Rk)
      Ss = D ∷ D ∷ D ∷ ((Sz ++ Snz) ++ Sk)
      len3 : ∀ {A C : Set} (x y : List A) (u v : List C) → length x ≡ length u → length y ≡ length v → length (x ++ y) ≡ length (u ++ v)
      len3 x y u v p q = trans (Data.List.Properties.length-++ x) (trans (cong₂′ p q) (sym (Data.List.Properties.length-++ u)))
        where
          cong₂′ : ∀ {a b c d : ℕ} → a ≡ c → b ≡ d → a + b ≡ c + d
          cong₂′ refl refl = refl
      lnR : length Ss ≡ length R
      lnR = cong (λ n → suc (suc (suc n))) (len3 (Sz ++ Snz) Sk (Rz ++ Rnz) Rk (len3 Sz Snz Rz Rnz (Run.ln Hz) (Run.ln Hnz)) (Run.ln Hk))
      e₁ : St.blks σ₁ ≡ B ++ (ph ∷ [])
      e₁ = res-fr {σ} {B} {[]} (fr-0 σ)
      e₂ : St.blks σ₂ ≡ B ++ (ph ∷ ph ∷ [])
      e₂ = res-fr {σ₁} {B} {ph ∷ []} e₁
      e₃ : St.blks σ₃ ≡ B ++ (ph ∷ ph ∷ ph ∷ [])
      e₃ = res-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂
      ez : St.blks (proj₂ rz) ≡ B ++ (ph ∷ ph ∷ ph ∷ Rz)
      ez = fr-then {σ₄} {proj₂ rz} {B} {ph ∷ ph ∷ ph ∷ []} {Rz} e₃ (Run.fr Hz)
      e₅ : St.blks σ₅ ≡ B ++ (b0 ∷ ph ∷ ph ∷ Rz)
      e₅ = fill-at {proj₂ rz} {B} {ph ∷ ph ∷ ph ∷ Rz} 0 b0 L0 ez (+0 L0)
      enz : St.blks (proj₂ rnz) ≡ B ++ (b0 ∷ ph ∷ ph ∷ (Rz ++ Rnz))
      enz = fr-then {σ₅} {proj₂ rnz} {B} {b0 ∷ ph ∷ ph ∷ Rz} {Rnz} e₅ (Run.fr Hnz)
      e₆ : St.blks σ₆ ≡ B ++ (b0 ∷ b1 ∷ ph ∷ (Rz ++ Rnz))
      e₆ = fill-at {proj₂ rnz} {B} {b0 ∷ ph ∷ ph ∷ (Rz ++ Rnz)} 1 b1 L1 enz (len-fr {σ₁} {B} {ph ∷ []} e₁)
      ek : St.blks (proj₂ rk) ≡ B ++ (b0 ∷ b1 ∷ ph ∷ ((Rz ++ Rnz) ++ Rk))
      ek = fr-then {σ₆} {proj₂ rk} {B} {b0 ∷ b1 ∷ ph ∷ (Rz ++ Rnz)} {Rk} e₆ (Run.fr Hk)
      efin : St.blks (fill J bJ (proj₂ rk)) ≡ B ++ R
      efin = fill-at {proj₂ rk} {B} {b0 ∷ b1 ∷ ph ∷ ((Rz ++ Rnz) ++ Rk)} 2 bJ J ek (len-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂)
      l1 : L1 ≡ suc (length B)
      l1 = trans (len-fr {σ₁} {B} {ph ∷ []} e₁) (+1 (length B))
      lJ : J ≡ suc (suc (length B))
      lJ = trans (len-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂) (+2 (length B))
      eqA : ∀ {A : Set} (x y z : List A) → (x ++ y) ++ z ≡ x ++ (y ++ z)
      eqA x y z = Data.List.Properties.++-assoc x y z
      ok : ∀ bs S → Ω bs S → AgB bs (length B) R → AgS S (length B) Ss → GoodC bs S D (brt t L0 [] L1 []) × GoodR bs S R Ss
      ok bs S wΩ (eb0 , eb1 , ebJ , aR) (s0 , s1 , sJ , sR) =
        gc (mt , (⊆-[] , sc-of {S = S} s0) , (⊆-[] , sc-of {S = S} (scp-at {S = S} l1 s1))) (∧-i (tgt-of bs L0 [] eb0 refl) (tgt-of bs L1 [] (blk-at {bs = bs} l1 eb1) refl)) (λ _ → refl) refl refl
        , ((refl , proj₁ Gz) ∷ (refl , proj₁ Gnz) ∷ (uniq-freshV w (St.fresh σ₃) , proj₁ Gk) ∷ goodR-++ (goodR-++ (proj₂ Gz) (proj₂ Gnz)) (proj₂ Gk))
        where
          aB : AgB bs (length B) R
          aB = eb0 , eb1 , ebJ , aR
          aS : AgS S (length B) Ss
          aS = s0 , s1 , sJ , sR
          wJ : ΩJ Ω J w D bs S
          wJ = wΩ , ((bJ , blk-at {bs = bs} lJ ebJ , len-freshV w (St.fresh σ₃)) , sc-of {S = S} (scp-at {S = S} lJ sJ))
          Gz = Run.ok Hz bs S wJ
                 (agB-sub (b0 ∷ b1 ∷ bJ ∷ []) Rz (Rnz ++ Rk) aB (cong (λ x → b0 ∷ b1 ∷ bJ ∷ x) (eqA Rz Rnz Rk)) (len-fr {σ₃} {B} {ph ∷ ph ∷ ph ∷ []} e₃))
                 (agS-sub (D ∷ D ∷ D ∷ []) Sz (Snz ++ Sk) aS (cong (λ x → D ∷ D ∷ D ∷ x) (eqA Sz Snz Sk)) (len-fr {σ₃} {B} {ph ∷ ph ∷ ph ∷ []} e₃))
          Gnz = Run.ok Hnz bs S wJ
                 (agB-sub (b0 ∷ b1 ∷ bJ ∷ Rz) Rnz Rk aB (cong (λ x → b0 ∷ b1 ∷ bJ ∷ x) (eqA Rz Rnz Rk)) (len-fr {σ₅} {B} {b0 ∷ ph ∷ ph ∷ Rz} e₅))
                 (agS-sub (D ∷ D ∷ D ∷ Sz) Snz Sk aS (cong (λ x → D ∷ D ∷ D ∷ x) (eqA Sz Snz Sk))
                   (trans (len-fr {σ₅} {B} {b0 ∷ ph ∷ ph ∷ Rz} e₅) (cong (λ n → length B + suc (suc (suc n))) (sym (Run.ln Hz)))))
          Gk = Run.ok Hk bs S wΩ
                 (agB-sub (b0 ∷ b1 ∷ bJ ∷ (Rz ++ Rnz)) Rk [] aB (cong (λ x → b0 ∷ b1 ∷ bJ ∷ ((Rz ++ Rnz) ++ x)) (sym (Data.List.Properties.++-identityʳ Rk))) (len-fr {σ₆} {B} {b0 ∷ b1 ∷ ph ∷ (Rz ++ Rnz)} e₆))
                 (agS-sub (D ∷ D ∷ D ∷ (Sz ++ Snz)) Sk [] aS (cong (λ x → D ∷ D ∷ D ∷ ((Sz ++ Snz) ++ x)) (sym (Data.List.Properties.++-identityʳ Sk)))
                   (trans (len-fr {σ₆} {B} {b0 ∷ b1 ∷ ph ∷ (Rz ++ Rnz)} e₆) (cong (λ n → length B + suc (suc (suc n))) (sym (len3 Sz Snz Rz Rnz (Run.ln Hz) (Run.ln Hnz))))))

  -- ★ two arms, each a block of its own, after a branch on `t` (`arms`; a case's, D804's exchange)
  arms-ok : ∀ {Ω D} t (f₁ f₂ : St → VCode ℕ × St) σ → memN t D ≡ true
          → (∀ σ′ → Run Ω (St.blks σ′) D (f₁ σ′)) → (∀ σ′ → Run Ω (St.blks σ′) D (f₂ σ′))
          → Run Ω (St.blks σ) D (arms t f₁ f₂ σ)
  arms-ok {Ω} {D} t f₁ f₂ σ mt h₁ h₂ = run R Ss lnR efin ok
    where
      B = St.blks σ
      l₁ = length B
      σ₁ = proj₂ (reserve σ)
      l₂ = proj₁ (reserve σ₁)
      σ₂ = proj₂ (reserve σ₁)
      a₁ = f₁ σ₂
      H₁ = h₁ σ₂
      b₁ = vblock [] (proj₁ a₁)
      σ₃ = fill l₁ b₁ (proj₂ a₁)
      a₂ = f₂ σ₃
      H₂ = h₂ σ₃
      b₂ = vblock [] (proj₁ a₂)
      R₁ = Run.R H₁
      R₂ = Run.R H₂
      R = b₁ ∷ b₂ ∷ (R₁ ++ R₂)
      Ss = D ∷ D ∷ (Run.Ss H₁ ++ Run.Ss H₂)
      lnR : length Ss ≡ length R
      lnR = cong (λ n → suc (suc n)) (trans (Data.List.Properties.length-++ (Run.Ss H₁))
              (trans (cong₂ _+_ (Run.ln H₁) (Run.ln H₂)) (sym (Data.List.Properties.length-++ R₁))))
      e₁ : St.blks σ₁ ≡ B ++ (ph ∷ [])
      e₁ = res-fr {σ} {B} {[]} (fr-0 σ)
      e₂ : St.blks σ₂ ≡ B ++ (ph ∷ ph ∷ [])
      e₂ = res-fr {σ₁} {B} {ph ∷ []} e₁
      ea₁ : St.blks (proj₂ a₁) ≡ B ++ (ph ∷ ph ∷ R₁)
      ea₁ = fr-then {σ₂} {proj₂ a₁} {B} {ph ∷ ph ∷ []} {R₁} e₂ (Run.fr H₁)
      e₃ : St.blks σ₃ ≡ B ++ (b₁ ∷ ph ∷ R₁)
      e₃ = fill-at {proj₂ a₁} {B} {ph ∷ ph ∷ R₁} 0 b₁ l₁ ea₁ (+0 l₁)
      ea₂ : St.blks (proj₂ a₂) ≡ B ++ (b₁ ∷ ph ∷ (R₁ ++ R₂))
      ea₂ = fr-then {σ₃} {proj₂ a₂} {B} {b₁ ∷ ph ∷ R₁} {R₂} e₃ (Run.fr H₂)
      efin : St.blks (fill l₂ b₂ (proj₂ a₂)) ≡ B ++ R
      efin = fill-at {proj₂ a₂} {B} {b₁ ∷ ph ∷ (R₁ ++ R₂)} 1 b₂ l₂ ea₂ (len-fr {σ₁} {B} {ph ∷ []} e₁)
      ll₂ : l₂ ≡ suc l₁
      ll₂ = trans (len-fr {σ₁} {B} {ph ∷ []} e₁) (+1 l₁)
      ok : ∀ bs S → Ω bs S → AgB bs l₁ R → AgS S l₁ Ss → GoodC bs S D (brt t l₁ [] l₂ []) × GoodR bs S R Ss
      ok bs S w (eb₁ , eb₂ , aR) (s₁ , s₂ , sR) =
        gc (mt , (⊆-[] , sc-of {S = S} s₁) , (⊆-[] , sc-of {S = S} (scp-at {S = S} ll₂ s₂)))
           (∧-i (tgt-of bs l₁ [] eb₁ refl) (tgt-of bs l₂ [] (blk-at {bs = bs} ll₂ eb₂) refl)) (λ _ → refl) refl refl
        , ((refl , proj₁ G₁) ∷ (refl , proj₁ G₂) ∷ goodR-++ (proj₂ G₁) (proj₂ G₂))
        where
          G₁ = Run.ok H₁ bs S w
                 (agB-sub (b₁ ∷ b₂ ∷ []) R₁ R₂ (eb₁ , eb₂ , aR) refl (len-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂))
                 (agS-sub (D ∷ D ∷ []) (Run.Ss H₁) (Run.Ss H₂) (s₁ , s₂ , sR) refl (len-fr {σ₂} {B} {ph ∷ ph ∷ []} e₂))
          G₂ = Run.ok H₂ bs S w
                 (agB-sub (b₁ ∷ b₂ ∷ R₁) R₂ [] (eb₁ , eb₂ , aR) (cong (λ z → b₁ ∷ b₂ ∷ (R₁ ++ z)) (sym (Data.List.Properties.++-identityʳ R₂)))
                    (len-fr {σ₃} {B} {b₁ ∷ ph ∷ R₁} e₃))
                 (agS-sub (D ∷ D ∷ Run.Ss H₁) (Run.Ss H₂) [] (s₁ , s₂ , sR) (cong (λ z → D ∷ D ∷ (Run.Ss H₁ ++ z)) (sym (Data.List.Properties.++-identityʳ (Run.Ss H₂))))
                    (trans (len-fr {σ₃} {B} {b₁ ∷ ph ∷ R₁} e₃) (cong (λ n → l₁ + suc (suc n)) (sym (Run.ln H₁)))))

  ----------------------------------------------------------------------
  -- ★ a node's layer read (`fr`: its cell freed)
  ----------------------------------------------------------------------

  private
    mem-after : ∀ D is x → memN x D ≡ true → memN x (afterL D is) ≡ true
    mem-after D is x m = _⊆_.get (after-⊇ D is) x m

    -- loads then a maybe-free: the loads' names after
    ldf-def : ∀ D p r fr n → r ⊆ afterL D (ldN p 0 r ++ freeIf fr p n)
    ldf-def D p r fr n = subst (r ⊆_) (sym (trans (after-++ D (ldN p 0 r) (freeIf fr p n)) (freeIf-after (afterL D (ldN p 0 r)) fr p n))) (ldN-def D p 0 r)

    ldf-ok : ∀ D p r fr n → memN p D ≡ true → GoodL D (ldN p 0 r ++ freeIf fr p n)
    ldf-ok D p r fr n m = goodL-++ D (ldN p 0 r) (freeIf fr p n) (ldN-ok D p 0 r m) (freeIf-ok (afterL D (ldN p 0 r)) fr p n (mem-after D (ldN p 0 r) p m))

  muOut-cell : ∀ {Ω Dk D} w fr p kk σ → memN p D ≡ true → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (muOut lay-cell w fr p kk σ)
  muOut-cell {Ω} {Dk} {D} w fr p kk σ mp dk kn =
    run-pre is (kk r σ′) (ldf-ok D p r fr (cellW lay-cell w) mp)
            (kn r σ′ (afterL D is) (len-freshV w (St.fresh σ)) (ldf-def D p r fr (cellW lay-cell w)) (⊆-tr dk (after-⊇ D is)))
    where
      r = proj₁ (freshN w σ)
      σ′ = proj₂ (freshN w σ)
      is = ldN p 0 r ++ freeIf fr p (cellW lay-cell w)

  muOut-null : ∀ {Ω Dk D} w fr p kk σ → memN p D ≡ true → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (muOut lay-null w fr p kk σ)
  muOut-null {Ω} {Dk} {D} w fr p kk σ mp dk kn = branchJ-ok p w _ _ kk σ mp dk nilH consH kn
    where
      -- (the branch's two sides, spelled as `muOut`'s)
      muOut-nil : ℕ → Nm × St → VCode ℕ × St
      muOut-nil J (r , σ′) = seqI (map (λ n → vtag n nullTag) r) (jmp J r) , σ′
      muOut-cons : ℕ → Nm × St → VCode ℕ × St
      muOut-cons J (r , σ′) = seqI (vtag (hd r) consTag ∷ ldN p 0 (cellOrd (Data.List.drop 1 r)) ++ freeIf fr p (cellW lay-null w)) (jmp J r) , σ′
      nilH : ZH Ω w D (λ J σ₁ → muOut-nil J (freshN w σ₁))
      nilH J σ₁ = run-none σ′ refl (λ bs S wJ → good-seqI D (map (λ n → vtag n nullTag) r) (jmp J r) (tags-ok D nullTag r)
                    (jmpJ-ok {Ω = Ω} J w D _ r wJ (len-freshV w (St.fresh σ₁)) (tags-def D nullTag r) (after-⊇ D (map (λ n → vtag n nullTag) r))))
        where
          r = proj₁ (freshN w σ₁)
          σ′ = proj₂ (freshN w σ₁)
      consH : ZH Ω w D (λ J σ₁ → muOut-cons J (freshN w σ₁))
      consH J σ₁ = run-none σ′ refl (λ bs S wJ → good-seqI D is (jmp J r) gl (jmpJ-ok {Ω = Ω} J w D _ r wJ (len-freshV w (St.fresh σ₁)) rin (after-⊇ D is)))
        where
          r = proj₁ (freshN w σ₁)
          σ′ = proj₂ (freshN w σ₁)
          xs = cellOrd (Data.List.drop 1 r)
          n = cellW lay-null w
          D₁ = hd r ∷ D
          is = vtag (hd r) consTag ∷ (ldN p 0 xs ++ freeIf fr p n)
          gl : GoodL D is
          gl = (⊆-[] , (λ _ → refl) , refl) , ldf-ok D₁ p xs fr n (∨-r (p ≡ᵇ hd r) mp)
          rin : r ⊆ afterL D is
          rin = ⊆-tr (hd-drop r) (⊆-∷ (mem-after D₁ (ldN p 0 xs ++ freeIf fr p n) (hd r) (here-m (hd r) D))
                                       (⊆-tr (cellOrd-⊇ (Data.List.drop 1 r)) (ldf-def D₁ p xs fr n)))

  ----------------------------------------------------------------------
  -- ★ a node from its layer's names
  ----------------------------------------------------------------------

  muIn-cell : ∀ {Ω Dk D} w ns kk σ → ns ⊆ D → Dk ⊆ D → KN Ω Dk 1 kk → Run Ω (St.blks σ) D (muIn lay-cell w ns kk σ)
  muIn-cell {Ω} {Dk} {D} w ns kk σ sn dk kn =
    run-pre is (kk r σ′) gl (subst (λ X → Run Ω (St.blks σ) X (kk r σ′)) (sym (stN-after (c ∷ D) c 0 ns))
                              (kn r σ′ (c ∷ D) refl (⊆-∷ (here-m c D) ⊆-[]) (⊆-pre (c ∷ []) dk)))
    where
      r = proj₁ (freshN 1 σ)
      σ′ = proj₂ (freshN 1 σ)
      c = hd r
      is = valloc c (cellW lay-cell w) ∷ stN c 0 ns
      gl : GoodL D is
      gl = (⊆-[] , (λ _ → refl) , refl) , stN-ok (c ∷ D) c 0 ns (here-m c D) (⊆-pre (c ∷ []) sn)

------------------------------------------------------------------------
-- § ListCopy
--
-- (was `VShLCopy`) — plan 0.159, D744 item 4 (the lowering's Shape):
-- ★ A LIST'S COPY AT ITS NULL-NIL LAYOUT (`VCode.Compile.Lower.copyL lay-null`, the
-- one `lcopy` takes: a `LoopL` layer is `1 + G`) KEEPS `VCode.Shape.Lowering (§ Invariant)`'s RUN
-- INVARIANT (`copyN-ok`). Its six blocks are scoped by the names at the
-- copy (`Ss = D ∷ …`); the loop's own state rides in parameters, fresh
-- consecutive names, so distinct (`uniq-freshV`). The payload is a word
-- or more (`w ∸ 1 ≡ suc m`: its link word read).
------------------------------------------------------------------------

module Cp (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty

  pref : ∀ P {D} → P ⊆ (P ++ D)
  pref P = ⊆-l P ⊆-refl

  ----------------------------------------------------------------------
  -- ★★ THE COPY LOOP (null-nil)
  ----------------------------------------------------------------------

------------------------------------------------------------------------
-- § Call
--
-- (was `VShLCall`) — plan 0.159, D744 item 4 (the lowering's Shape):
-- ★ CALLS, A CELL'S CODE WORDS, A LIST'S COPY KEEP `VCode.Shape.Lowering (§ Invariant)`'s RUN
-- INVARIANT: `callK-ok` (fresh result names, the call, the rest on them),
-- then each instruction (`call-ok` over `CallH`: a direct call of block
-- `idx p`, of its key's widths, passes the check).
------------------------------------------------------------------------

module Cl (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty
  open Cp U ncty ldConst VP mr using (pref)
  open Mu U ncty ldConst VP mr using (branchJ-ok; jmpJ-ok; ZH)
  open NK U ncty using (nullV)
  open In U using (IIn)

  -- the rest on the top operand renamed
  kn-top : ∀ {Ω Dk D Es A B S} (nm : Nms (Es ∣ A ∷ S)) (k : Kont (Es ∣ B ∷ S)) → KH Ω Dk k → OkN D nm → Dk ⊆ D
         → KN Ω D (wsz B) (λ rs → k (withTop nm rs))
  kn-top (v ∥ₙ (a ∷ o)) k kh (ov , (_ , oo)) dk rs σ D′ lr sr dd =
    kh (v ∥ₙ (rs ∷ o)) σ D′ (okA-wk dd ov , ((sr , lr) , okA-wk dd oo)) (⊆-tr dk dd)

  ----------------------------------------------------------------------
  -- ★ a call's result: fresh names, the call, the rest on them
  ----------------------------------------------------------------------

  callK-ok : ∀ {Ω Dk D} (i : Nm → VIns ℕ) w kk σ
           → (∀ rs → length rs ≡ w → GoodI D (i rs)) → (∀ rs → defI (i rs) ≡ rs)
           → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (callK i w kk σ)
  callK-ok {Ω} {Dk} {D} i w kk σ gi di dk kn =
    run-pre (i rs ∷ []) (kk rs (proj₂ (freshN w σ))) (gi rs lr , tt)
      (subst (λ Z → Run Ω (St.blks σ) (Z ++ D) (kk rs (proj₂ (freshN w σ)))) (sym (di rs))
             (kn rs (proj₂ (freshN w σ)) (rs ++ D) lr (pref rs {D}) (⊆-pre rs dk)))
    where
      rs = proj₁ (freshN w σ)
      lr : length rs ≡ w
      lr = len-freshV w (St.fresh σ)

  ----------------------------------------------------------------------
  -- ★ a call tested at the call (`nullC`): the null side the join at `nullRes`, the other the call, then the join
  ----------------------------------------------------------------------

  nullC-ok : ∀ {Ω Dk D} x nullRes (mk : Nm → VIns ℕ) w kk σ → memN x D ≡ true → length nullRes ≡ w → nullRes ⊆ D
           → (∀ rs → length rs ≡ w → GoodI D (mk rs)) → (∀ rs → defI (mk rs) ≡ rs)
           → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (nullC x nullRes mk w kk σ)
  nullC-ok {Ω} {Dk} {D} x nullRes mk w kk σ mx ln sn gi di dk kn =
    branchJ-ok x w (nullZ nullRes) (λ J σ₁ → nullNZ mk J (freshN w σ₁)) kk σ mx dk zH nzH kn
    where
      zH : ZH Ω w D (nullZ nullRes)
      zH J σ₁ = run-none σ₁ refl (λ bs S wJ → jmpJ-ok {Ω = Ω} J w D D nullRes wJ ln sn ⊆-refl)
      nzH : ZH Ω w D (λ J σ₁ → nullNZ mk J (freshN w σ₁))
      nzH J σ₁ = run-none (proj₂ (freshN w σ₁)) refl (λ bs S wJ →
                   good-seqI D (mk r ∷ []) (jmp J r) (gi r lr , tt)
                     (jmpJ-ok {Ω = Ω} J w D (defI (mk r) ++ D) r wJ lr
                        (subst (λ Z → r ⊆ (Z ++ D)) (sym (di r)) (pref r {D})) (⊆-pre (defI (mk r)) ⊆-refl)))
        where
          r = proj₁ (freshN w σ₁)
          lr : length r ≡ w
          lr = len-freshV w (St.fresh σ₁)

  ----------------------------------------------------------------------
  -- ★★ each call, at any block index whose call checks (`CallAt`)
  ----------------------------------------------------------------------

  callN-ok : ∀ {Ω Dk D Es A B S} (κ : Key (bsig nothing A B)) j (nm : Nms (Es ∣ A ∷ S)) (k : Kont (Es ∣ B ∷ S)) σ₀ m
           → CallAt j (bsig nothing A B) → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (callN nm κ j k σ₀ m)
  -- (G1) a flat free: the rest at no names
  callN-ok κ j nm k σ₀ (just (ffree w)) cj ok dk kh = kn-top nm k kh ok dk [] σ₀ _ refl ⊆-[] ⊆-refl
  callN-ok {Ω} {Dk} {D} {Es} {A} {B} κ j nm@(v ∥ₙ (a ∷ o)) k σ₀ nothing cj ok@(ov , ((sa , la) , oo)) dk kh = byB (nullK κ) refl
    where
      kn = kn-top nm k kh ok dk
      gi : ∀ rs → length rs ≡ wsz B → GoodI D (vcall (nameOf j) a rs)
      gi rs lr = sa , (λ ch → cj ch a rs la lr) , refl
      byW : NullW (bsig nothing A B) → Run Ω (St.blks σ₀) D (nullC (hd a) [] (vcall (nameOf j) a) (wsz B) (λ rs → k (withTop nm rs)) σ₀)
      byW (wa , wb) = nullC-ok (hd a) [] (vcall (nameOf j) a) (wsz B) _ σ₀ (hd-in (trans la wa) sa) (sym wb) ⊆-[] gi (λ _ → refl) ⊆-refl kn
      byB : ∀ b → nullK κ ≡ b
          → Run Ω (St.blks σ₀) D (if b then nullC (hd a) [] (vcall (nameOf j) a) (wsz B) (λ rs → k (withTop nm rs)) σ₀
                                  else callK (vcall (nameOf j) a) (wsz B) (λ rs → k (withTop nm rs)) σ₀)
      byB true  e = byW (null-w (nullV κ e))
      byB false e = callK-ok (vcall (nameOf j) a) (wsz B) _ σ₀ gi (λ _ → refl) ⊆-refl kn

  callJ-ok : ∀ {Ω Dk D E Es A B S} (κ : Key (bsig (just E) A B)) j (nm : Nms (E ∷ Es ∣ A ∷ S)) (k : Kont (E ∷ Es ∣ B ∷ S)) σ₀ m
           → CallAt j (bsig (just E) A B) → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (callJ nm κ j k σ₀ m)
  -- (G1) a flat copy: the rest at the view's names
  callJ-ok κ j nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (just (fcopy w)) cj ok@(((se , le) , ov) , oo) dk kh = kn-top nm k kh ok dk e σ₀ _ le se ⊆-refl
  callJ-ok {Ω} {Dk} {D} {E} {Es} {A} {B} κ j nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ nothing cj ok@(((se , le) , ov) , ((sa , la) , oo)) dk kh = byB (nullK κ) refl
    where
      kn = kn-top nm k kh ok dk
      gi : ∀ rs → length rs ≡ wsz B → GoodI D (vcall (nameOf j) (e ++ a) rs)
      gi rs lr = ⊆-app se sa , (λ ch → cj ch (e ++ a) rs (trans (Data.List.Properties.length-++ e) (cong₂ _+_ le la)) lr) , refl
      byW : NullW (bsig (just E) A B) → Run Ω (St.blks σ₀) D (nullC (hd e) e (vcall (nameOf j) (e ++ a)) (wsz B) (λ rs → k (withTop nm rs)) σ₀)
      byW (we , wb) = nullC-ok (hd e) e (vcall (nameOf j) (e ++ a)) (wsz B) _ σ₀ (hd-in (trans le we) se) (trans le (sym wb)) se gi (λ _ → refl) ⊆-refl kn
      byB : ∀ b → nullK κ ≡ b
          → Run Ω (St.blks σ₀) D (if b then nullC (hd e) e (vcall (nameOf j) (e ++ a)) (wsz B) (λ rs → k (withTop nm rs)) σ₀
                                  else callK (vcall (nameOf j) (e ++ a)) (wsz B) (λ rs → k (withTop nm rs)) σ₀)
      byB true  q = byW (null-w (nullV κ q))
      byB false q = callK-ok (vcall (nameOf j) (e ++ a)) (wsz B) _ σ₀ gi (λ _ → refl) ⊆-refl kn

  call-ok : ∀ {Ω Dk D σ Es S} (κ : Key σ) (ev : IIn (call {σ} {Es} {S} κ)) (nm : Nms (BSig.top σ ⊳ Es ∣ BSig.dom σ ∷ S))
            (k : Kont (BSig.top σ ⊳ Es ∣ BSig.cod σ ∷ S)) σ₀ → OkN D nm → Dk ⊆ D → KH Ω Dk k
          → Run Ω (St.blks σ₀) D (lowI nm (call κ) ev k σ₀)
  call-ok {σ = bsig nothing A B}  κ ev nm k σ₀ ok dk kh = callN-ok κ (idx ev) nm k σ₀ (flatK? κ) (λ ch → CH.CallHR.blk ch ev) ok dk kh
  call-ok {σ = bsig (just E) A B} κ ev nm k σ₀ ok dk kh = callJ-ok κ (idx ev) nm k σ₀ (flatK? κ) (λ ch → CH.CallHR.blk ch ev) ok dk kh

  -- a cell freed through its code word 3: nothing defined
  free-ok : ∀ {Ω Dk D Es X S} (v : All (λ _ → Nm) Es) a (o : All (λ _ → Nm) S) (k : Kont (Es ∣ One ∷ S)) σ₀
          → OkA D v → OkW D X a → wsz X ≡ 1 → OkA D o → Dk ⊆ D → KH Ω Dk k
          → Run Ω (St.blks σ₀) D (pre (vcallc (hd a) 3 a [] ∷ []) (k (v ∥ₙ ([] ∷ o)) σ₀))
  free-ok v a o k σ₀ ov (sa , la) w1 oo dk kh =
    run-pre (vcallc (hd a) 3 a [] ∷ []) (k (v ∥ₙ ([] ∷ o)) σ₀) ((⊆-∷ (hd-in (trans la w1) sa) sa , (λ _ → refl) , refl) , tt)
      (kh (v ∥ₙ ([] ∷ o)) σ₀ _ (ov , ((⊆-[] , refl) , oo)) dk)

  ----------------------------------------------------------------------
  -- ★★ a list's copy (`LoopL`: the null-nil layout, a payload word or more)
  ----------------------------------------------------------------------

------------------------------------------------------------------------
-- § Obligations
--
-- (was `VShLTop`) — a function the builder made from no blocks: its blocks are the run's region, good at the run's
-- ghost scopes (`run-good`); its returns, each block's and the entry's (`fun-ret`); a block's end, the result's words
-- returned (`kret-ok`).
------------------------------------------------------------------------

private
  ≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
  ≡ᵇ-refl zero    = refl
  ≡ᵇ-refl (suc n) = ≡ᵇ-refl n

-- a return of `w` names, at `just w`
ret-ok : ∀ (a : List ℕ) {w} → length a ≡ w → retC (just w) (ret a) ≡ true
ret-ok a refl = ≡ᵇ-refl (length a)

-- ★ a finished run's code and blocks, good at its own blocks; its returns (no frame or register file read: what a
-- caller of a trampoline takes, `Shape.CellTrampolines`)
module Rt (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open Lowering U ncty

  -- a check of every block of a region
  goodR-all : ∀ {bs S R Ss} (p : VBlock ℕ → Bool) → (∀ {s b} → GoodB bs S s b → p b ≡ true) → GoodR bs S R Ss → all p R ≡ true
  goodR-all p h []      = refl
  goodR-all p h (g ∷ r) = ∧-i (h g) (goodR-all p h r)

  run-good : ∀ {ps r} (h : Run (λ _ _ → ⊤) [] ps r)
           → GoodC (St.blks (proj₂ r)) (lookupS (Run.Ss h)) ps (proj₁ r) × GoodR (St.blks (proj₂ r)) (lookupS (Run.Ss h)) (St.blks (proj₂ r)) (Run.Ss h)
  run-good {ps} {r} (run R Ss ln fr ok) = proj₁ G , subst (λ z → GoodR bs S z Ss) (sym fr) (proj₂ G)
    where
      bs = St.blks (proj₂ r)
      S = lookupS Ss
      G = ok bs S tt (subst (λ z → AgB z 0 R) (sym fr) (agB-self [] R)) (agS-self Ss)

  -- ★ a function the builder made, from no blocks: its returns
  fun-ret : ∀ w x ps (r : VCode ℕ × St) → Run (λ _ _ → ⊤) [] ps r → retF mr (mkFunW w x ps r) ≡ true
  fun-ret w x ps r h = ∧-i (GoodC.rt (proj₁ (run-good h))) (goodR-all _ (λ g → GoodC.rt (proj₂ g)) (proj₂ (run-good h)))

  -- the block's end: the result's words returned
  kret-ok : ∀ {Es B} → mr ≡ just (wsz B) → KH (λ _ _ → ⊤) [] (λ (nT : Nms (Es ∣ B ∷ [])) σ → ret (topO nT) , σ)
  kret-ok {B = B} eq (v ∥ₙ (a ∷ [])) σ D (ov , ((sa , la) , tt)) _ =
    run-none σ refl (λ _ _ _ → gc sa refl (λ _ → refl) refl (subst (λ m → retC m (ret a) ≡ true) (sym eq) (ret-ok a la)))
