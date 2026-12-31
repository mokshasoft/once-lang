-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.Lowering — plan 0.159, D743 item 4: ★ THE LOWERING'S RUN INVARIANT, WHAT THE CELL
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
-- (D811: the program-level form, `VCode.Shape.LoweredProgram`, was dead code and is deleted.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_; _∸_; _⊓_)
open import Once.Spec.Numerics using (TargetNum)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.LinCore.Core.FlatTypes using (Base)
open import Data.Nat.Base using (ℕ; suc; _+_; _∸_; _≡ᵇ_; zero)
open import Once.IR.Semantics.Trace using (FFIAnswers)

module Once.LinCore.VCode.Shape.Lowering (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) {FSm : FrameSemantics} where

open import Data.Bool using (Bool; true; false; _∧_; _∨_; not; T; if_then_else_)
open import Data.Maybe using (Maybe; just; nothing)
open import Data.List using (List; []; _∷_; _++_; length; take; map; replicate)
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
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; module VBlock; VIns; VCode; _⨾_; leave; vtag; jmp; brt; valloc; vst; vcall; vcallc; module VFun; ret)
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
-- (was `VShLBase`) — plan 0.159, D743 item 4 (the lowering's Shape,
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

⊆-take : ∀ k {xs D} → xs ⊆ D → take k xs ⊆ D
⊆-take k {xs} {D} p = ⊆-l (take k xs) (subst (_⊆ D) (sym (Data.List.Properties.take++drop≡id k xs)) p)

⊆-drop : ∀ k {xs D} → xs ⊆ D → Data.List.drop k xs ⊆ D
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
-- (was `VShLKit`) — plan 0.159, D743 item 4 (the lowering's Shape):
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

-- a list's last word first: the same names
lastN-in : ∀ x xs → memN (lastN (x ∷ xs)) (x ∷ xs) ≡ true
lastN-in x []       = here-m x []
lastN-in x (y ∷ xs) = ∨-r (Data.Nat._≡ᵇ_ (lastN (y ∷ xs)) x) (lastN-in y xs)

initN-sub : ∀ x xs → initN (x ∷ xs) ⊆ (x ∷ xs)
initN-sub x []       = ⊆-[]
initN-sub x (y ∷ xs) = ⊆-∷ (here-m x (y ∷ xs)) (⊆-tr (initN-sub y xs) ⟨ (λ n m → ∨-r (n ≡ᵇ x) m) ⟩)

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

cellOrd-⊆ : ∀ xs → cellOrd xs ⊆ xs
cellOrd-⊆ []       = ⊆-[]
cellOrd-⊆ (x ∷ xs) = ⊆-∷ (lastN-in x xs) (initN-sub x xs)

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
-- (was `VShLMu`) — plan 0.159, D743 item 4 (the lowering's Shape):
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

  -- ★ two arms, each a block of its own, after a branch on `t` (`arms`; a case's, D803's exchange)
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

  muIn-null : ∀ {Ω Dk D} w′ ns kk σ → length ns ≡ suc w′ → ns ⊆ D → Dk ⊆ D → KN Ω Dk 1 kk → Run Ω (St.blks σ) D (muIn lay-null (suc w′) ns kk σ)
  muIn-null {Ω} {Dk} {D} w′ ns kk σ ln sn dk kn = branchJ-ok (hd ns) 1 _ _ kk σ (hd-in ln sn) dk nilH consH kn
    where
      muIn-nil : ℕ → Nm × St → VCode ℕ × St
      muIn-nil J (r , σ′) = vtag (hd r) nullTag ⨾ jmp J r , σ′
      muIn-cons : ℕ → Nm × St → VCode ℕ × St
      muIn-cons J (r , σ′) = seqI (valloc (hd r) (cellW lay-null (suc w′)) ∷ stN (hd r) 0 (cellOrd (take (suc w′ ∸ 1) (Data.List.drop 1 ns)))) (jmp J r) , σ′
      nilH : ZH Ω 1 D (λ J σ₁ → muIn-nil J (freshN 1 σ₁))
      nilH J σ₁ = run-none σ′ refl (λ bs S wJ → good-seqI D (vtag c nullTag ∷ []) (jmp J r) ((⊆-[] , (λ _ → refl) , refl) , tt)
                    (jmpJ-ok {Ω = Ω} J 1 D (c ∷ D) r wJ refl (⊆-∷ (here-m c D) ⊆-[]) (⊆-pre (c ∷ []) ⊆-refl)))
        where
          r = proj₁ (freshN 1 σ₁)
          σ′ = proj₂ (freshN 1 σ₁)
          c = hd r
      consH : ZH Ω 1 D (λ J σ₁ → muIn-cons J (freshN 1 σ₁))
      consH J σ₁ = run-none σ′ refl (λ bs S wJ → good-seqI D is (jmp J r) gl
                    (jmpJ-ok {Ω = Ω} J 1 D (afterL D is) r wJ refl rin (after-⊇ D is)))
        where
          r = proj₁ (freshN 1 σ₁)
          σ′ = proj₂ (freshN 1 σ₁)
          c = hd r
          xs = cellOrd (take (suc w′ ∸ 1) (Data.List.drop 1 ns))
          is = valloc c (cellW lay-null (suc w′)) ∷ stN c 0 xs
          gl : GoodL D is
          gl = (⊆-[] , (λ _ → refl) , refl)
             , stN-ok (c ∷ D) c 0 xs (here-m c D) (⊆-pre (c ∷ []) (⊆-tr (cellOrd-⊆ (take (suc w′ ∸ 1) (Data.List.drop 1 ns))) (⊆-take (suc w′ ∸ 1) (⊆-drop 1 sn))))
          rin : r ⊆ afterL D is
          rin = subst (r ⊆_) (sym (stN-after (c ∷ D) c 0 xs)) (⊆-∷ (here-m c D) ⊆-[])

-- the lengths of a split list's halves
len-take : ∀ a b (ns : List ℕ) → length ns ≡ a + b → length (Data.List.take a ns) ≡ a
len-take a b ns q = trans (Data.List.Properties.length-take a ns)
                          (trans (cong (a ⊓_) q) (Data.Nat.Properties.m≤n⇒m⊓n≡m (Data.Nat.Properties.m≤m+n a b)))

len-drop : ∀ a b (ns : List ℕ) → length ns ≡ a + b → length (Data.List.drop a ns) ≡ b
len-drop a b ns q = trans (Data.List.Properties.length-drop a ns) (trans (cong (_∸ a) q) (Data.Nat.Properties.m+n∸m≡n a b))

------------------------------------------------------------------------
-- § ListCopy
--
-- (was `VShLCopy`) — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ A LIST'S COPY AT ITS NULL-NIL LAYOUT (`VCode.Compile.Lower.copyL lay-null`, the
-- one `lcopy` takes: a `LoopL` layer is `1 + G`) KEEPS `VCode.Shape.Lowering (§ Invariant)`'s RUN
-- INVARIANT (`copyN-ok`). Its six blocks are scoped by the names at the
-- copy (`Ss = D ∷ …`); the loop's own state rides in parameters, fresh
-- consecutive names, so distinct (`uniq-freshV`). The payload is a word
-- or more (`w ∸ 1 ≡ suc m`: its link word read).
------------------------------------------------------------------------

-- `n` labels from `h`
upFrom : ℕ → ℕ → List ℕ
upFrom h zero    = []
upFrom h (suc n) = h ∷ upFrom (suc h) n

module Cp (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty

  -- `n` blocks reserved: the labels in a row, placeholders appended
  rsvN : ∀ n σ → proj₁ (reserveN n σ) ≡ upFrom (length (St.blks σ)) n × St.blks (proj₂ (reserveN n σ)) ≡ St.blks σ ++ replicate n ph
  rsvN zero    σ = refl , sym (Data.List.Properties.++-identityʳ (St.blks σ))
  rsvN (suc n) σ =
    cong (length (St.blks σ) ∷_) (trans (proj₁ ih) (cong (λ z → upFrom z n) (len-snoc (St.blks σ) ph)))
    , trans (proj₂ ih) (Data.List.Properties.++-assoc (St.blks σ) (ph ∷ []) (replicate n ph))
    where ih = rsvN n (proj₂ (reserve σ))

  -- a name list's first, when it has one
  nth0-in : ∀ {xs D m} → length xs ≡ suc m → xs ⊆ D → memN (nth xs 0) D ≡ true
  nth0-in {x ∷ xs} l s = mem-of s

  pref : ∀ P {D} → P ⊆ (P ++ D)
  pref P = ⊆-l P ⊆-refl

  mem-c : ∀ {x D} y → memN x D ≡ true → memN x (y ∷ D) ≡ true
  mem-c {x} {D} y m = mem-of (⊆-pre (y ∷ []) {x ∷ []} {D} (⊆-∷ m ⊆-[]))

  ----------------------------------------------------------------------
  -- ★★ THE COPY LOOP (null-nil)
  ----------------------------------------------------------------------

  copyN-ok : ∀ {Ω Dk D} e w m (k : Nm → St → VCode ℕ × St) σ → w ∸ 1 ≡ suc m → memN e D ≡ true → Dk ⊆ D
           → KN Ω Dk 1 k → Run Ω (St.blks σ) D (copyL lay-null e w k σ)
  copyN-ok {Ω} {Dk} {D} e w m k σ wm me dk kn = run R Ss lnR efin ok
    where
      wG = w ∸ 1
      cw = cellW lay-null w
      B = St.blks σ
      h = length B
      nsz = 11 + (wG + wG)
      ns = proj₁ (freshN nsz σ)
      σ₀ = proj₂ (freshN nsz σ)
      ls = proj₁ (reserveN 6 σ₀)
      σ₁ = proj₂ (reserveN 6 σ₀)
      rv = rsvN 6 σ₀
      r₀ = nth ns 0 ; c = nth ns 1 ; f = nth ns 2 ; pv = nth ns 3 ; s = nth ns 4
      f′ = nth ns 5 ; pv′ = nth ns 6 ; s′ = nth ns 7 ; c′ = nth ns 8 ; f″ = nth ns 9 ; x = nth ns 10
      xs = Data.List.take wG (Data.List.drop 11 ns)
      ys = Data.List.take wG (Data.List.drop (11 + wG) ns)
      L0 = nth ls 0 ; L1 = nth ls 1 ; L2 = nth ls 2 ; L3 = nth ls 3 ; L4 = nth ls 4 ; L5 = nth ls 5
      eq0 : L0 ≡ h
      eq0 = cong (λ z → nth z 0) (proj₁ rv)
      eq1 : L1 ≡ suc h
      eq1 = cong (λ z → nth z 1) (proj₁ rv)
      eq2 : L2 ≡ suc (suc h)
      eq2 = cong (λ z → nth z 2) (proj₁ rv)
      eq3 : L3 ≡ suc (suc (suc h))
      eq3 = cong (λ z → nth z 3) (proj₁ rv)
      eq4 : L4 ≡ suc (suc (suc (suc h)))
      eq4 = cong (λ z → nth z 4) (proj₁ rv)
      eq5 : L5 ≡ suc (suc (suc (suc (suc h))))
      eq5 = cong (λ z → nth z 5) (proj₁ rv)
      P  = f ∷ pv ∷ s ∷ []
      P′ = f′ ∷ pv′ ∷ s′ ∷ []
      IS₁ = ldN e 0 xs ++ valloc c cw ∷ stN c 0 xs
      IS₃ = ldN s′ 0 ys ++ valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []
      b0 = vblock [] (vtag r₀ nullTag ⨾ jmp L5 (r₀ ∷ []))
      b1 = vblock [] (seqI IS₁ (jmp L2 (c ∷ c ∷ nth xs cellLink ∷ [])))
      b2 = vblock P (brt s L4 (f ∷ []) L3 P)
      b3 = vblock P′ (seqI IS₃ (jmp L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ [])))
      b4 = vblock (f″ ∷ []) (jmp L5 (f″ ∷ []))
      σ₂ = fill L0 b0 σ₁
      σ₃ = fill L1 b1 σ₂
      σ₄ = fill L2 b2 σ₃
      σ₅ = fill L3 b3 σ₄
      σ₆ = fill L4 b4 σ₅
      H = kn (x ∷ []) σ₆ (x ∷ D) refl (pref (x ∷ [])) (⊆-pre (x ∷ []) dk)
      Rk = Run.R H
      b5 = vblock (x ∷ []) (proj₁ (k (x ∷ []) σ₆))
      R = b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ b5 ∷ Rk
      Ss = D ∷ D ∷ D ∷ D ∷ D ∷ D ∷ Run.Ss H
      lnR : length Ss ≡ length R
      lnR = cong (λ n → suc (suc (suc (suc (suc (suc n)))))) (Run.ln H)
      e₁ : St.blks σ₁ ≡ B ++ (ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ [])
      e₁ = proj₂ rv
      e₂ : St.blks σ₂ ≡ B ++ (b0 ∷ ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ [])
      e₂ = fill-at {σ₁} {B} {ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ []} 0 b0 L0 e₁ (trans eq0 (+0 h))
      e₃ : St.blks σ₃ ≡ B ++ (b0 ∷ b1 ∷ ph ∷ ph ∷ ph ∷ ph ∷ [])
      e₃ = fill-at {σ₂} {B} {b0 ∷ ph ∷ ph ∷ ph ∷ ph ∷ ph ∷ []} 1 b1 L1 e₂ (trans eq1 (Data.Nat.Properties.+-comm 1 h))
      e₄ : St.blks σ₄ ≡ B ++ (b0 ∷ b1 ∷ b2 ∷ ph ∷ ph ∷ ph ∷ [])
      e₄ = fill-at {σ₃} {B} {b0 ∷ b1 ∷ ph ∷ ph ∷ ph ∷ ph ∷ []} 2 b2 L2 e₃ (trans eq2 (Data.Nat.Properties.+-comm 2 h))
      e₅ : St.blks σ₅ ≡ B ++ (b0 ∷ b1 ∷ b2 ∷ b3 ∷ ph ∷ ph ∷ [])
      e₅ = fill-at {σ₄} {B} {b0 ∷ b1 ∷ b2 ∷ ph ∷ ph ∷ ph ∷ []} 3 b3 L3 e₄ (trans eq3 (Data.Nat.Properties.+-comm 3 h))
      e₆ : St.blks σ₆ ≡ B ++ (b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ [])
      e₆ = fill-at {σ₅} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ ph ∷ ph ∷ []} 4 b4 L4 e₅ (trans eq4 (Data.Nat.Properties.+-comm 4 h))
      ek : St.blks (proj₂ (k (x ∷ []) σ₆)) ≡ B ++ (b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ Rk)
      ek = fr-then {σ₆} {proj₂ (k (x ∷ []) σ₆)} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ []} {Rk} e₆ (Run.fr H)
      efin : St.blks (fill L5 b5 (proj₂ (k (x ∷ []) σ₆))) ≡ B ++ R
      efin = fill-at {proj₂ (k (x ∷ []) σ₆)} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ Rk} 5 b5 L5 ek (trans eq5 (Data.Nat.Properties.+-comm 5 h))
      -- the payloads' widths
      lns : length ns ≡ 11 + (wG + wG)
      lns = len-freshV nsz (St.fresh σ)
      lxs : length xs ≡ suc m
      lxs = trans (len-take wG wG (Data.List.drop 11 ns) (len-drop 11 (wG + wG) ns lns)) wm
      lys : length ys ≡ suc m
      lys = trans (len-take wG 0 (Data.List.drop (11 + wG) ns)
                     (trans (len-drop (11 + wG) wG ns (trans lns (sym (Data.Nat.Properties.+-assoc 11 wG wG))))
                            (sym (Data.Nat.Properties.+-identityʳ wG))))
                  wm
      ok : ∀ bs S → Ω bs S → AgB bs h R → AgS S h Ss → GoodC bs S D (brt e L0 [] L1 []) × GoodR bs S R Ss
      ok bs S wΩ (eb0 , eb1 , eb2 , eb3 , eb4 , eb5 , aR) (s0 , s1 , s2 , s3 , s4 , s5 , sR) =
        gc (me , (⊆-[] , sc-of {S = S} (scp-at {S = S} eq0 s0)) , (⊆-[] , sc-of {S = S} (scp-at {S = S} eq1 s1)))
           (∧-i (tgt-of bs L0 [] (blk-at {bs = bs} eq0 eb0) refl) (tgt-of bs L1 [] (blk-at {bs = bs} eq1 eb1) refl)) (λ _ → refl) refl refl
        , ((refl , g0) ∷ (refl , g1) ∷ (uniq-freshV 3 (suc (suc (St.fresh σ))) , g2) ∷ (uniq-freshV 3 (5 + St.fresh σ) , g3)
           ∷ (refl , g4) ∷ (refl , proj₁ GH) ∷ proj₂ GH)
        where
          S2 : S L2 ⊆ D
          S2 = sc-of {S = S} (scp-at {S = S} eq2 s2)
          S5 : S L5 ⊆ D
          S5 = sc-of {S = S} (scp-at {S = S} eq5 s5)
          bt2 = blk-at {bs = bs} eq2 eb2
          bt5 = blk-at {bs = bs} eq5 eb5
          GH = Run.ok H bs S wΩ
                 (agB-sub (b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ b5 ∷ []) Rk [] (eb0 , eb1 , eb2 , eb3 , eb4 , eb5 , aR)
                    (cong (λ z → b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ b5 ∷ z) (sym (Data.List.Properties.++-identityʳ Rk)))
                    (len-fr {σ₆} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ []} e₆))
                 (agS-sub (D ∷ D ∷ D ∷ D ∷ D ∷ D ∷ []) (Run.Ss H) [] (s0 , s1 , s2 , s3 , s4 , s5 , sR)
                    (cong (λ z → D ∷ D ∷ D ∷ D ∷ D ∷ D ∷ z) (sym (Data.List.Properties.++-identityʳ (Run.Ss H))))
                    (len-fr {σ₆} {B} {b0 ∷ b1 ∷ b2 ∷ b3 ∷ b4 ∷ ph ∷ []} e₆))
          -- Lnull
          g0 : GoodC bs S D (vtag r₀ nullTag ⨾ jmp L5 (r₀ ∷ []))
          g0 = gc (⊆-[] , (pref (r₀ ∷ []) , ⊆-pre (r₀ ∷ []) S5)) (tgt-of bs L5 (r₀ ∷ []) bt5 refl) (λ _ → refl) refl refl
          -- Lfirst
          D₁ = afterL D (ldN e 0 xs)
          j1 : GoodC bs S (c ∷ D₁) (jmp L2 (c ∷ c ∷ nth xs cellLink ∷ []))
          j1 = gc (⊆-∷ (here-m c D₁) (⊆-∷ (here-m c D₁) (⊆-∷ (mem-c {nth xs cellLink} {D₁} c (nth0-in lxs (ldN-def D e 0 xs))) ⊆-[]))
                  , ⊆-tr S2 (⊆-pre (c ∷ []) (after-⊇ D (ldN e 0 xs))))
                  (tgt-of bs L2 (c ∷ c ∷ nth xs cellLink ∷ []) bt2 refl) (λ _ → refl) refl refl
          a1 : afterL D IS₁ ≡ c ∷ D₁
          a1 = trans (after-++ D (ldN e 0 xs) (valloc c cw ∷ stN c 0 xs)) (stN-after (c ∷ D₁) c 0 xs)
          g1 : GoodC bs S D (seqI IS₁ (jmp L2 (c ∷ c ∷ nth xs cellLink ∷ [])))
          g1 = good-seqI D IS₁ _
                 (goodL-++ D (ldN e 0 xs) (valloc c cw ∷ stN c 0 xs) (ldN-ok D e 0 xs me)
                    ((⊆-[] , (λ _ → refl) , refl) , stN-ok (c ∷ D₁) c 0 xs (here-m c D₁) (⊆-pre (c ∷ []) (ldN-def D e 0 xs))))
                 (subst (λ Z → GoodC bs S Z (jmp L2 (c ∷ c ∷ nth xs cellLink ∷ []))) (sym a1) j1)
          -- L
          g2 : GoodC bs S (P ++ D) (brt s L4 (f ∷ []) L3 P)
          g2 = gc (mem-of (⊆-r (f ∷ pv ∷ []) (pref P {D}))
                  , (⊆-l (f ∷ []) (pref P {D}) , ⊆-pre P (sc-of {S = S} (scp-at {S = S} eq4 s4)))
                  , (pref P , ⊆-pre P (sc-of {S = S} (scp-at {S = S} eq3 s3))))
                  (∧-i (tgt-of bs L4 (f ∷ []) (blk-at {bs = bs} eq4 eb4) refl) (tgt-of bs L3 P (blk-at {bs = bs} eq3 eb3) refl)) (λ _ → refl) refl refl
          -- Lstep
          D₃ = P′ ++ D
          E₁ = afterL D₃ (ldN s′ 0 ys)
          ms′ : memN s′ D₃ ≡ true
          ms′ = mem-of (⊆-r (f′ ∷ pv′ ∷ []) (pref P′ {D}))
          mpv′ : memN pv′ E₁ ≡ true
          mpv′ = mem-of (⊆-tr (⊆-r (f′ ∷ []) (pref P′ {D})) (after-⊇ D₃ (ldN s′ 0 ys)))
          mf′ : memN f′ E₁ ≡ true
          mf′ = mem-of (⊆-tr (pref P′ {D}) (after-⊇ D₃ (ldN s′ 0 ys)))
          j3 : GoodC bs S (c′ ∷ E₁) (jmp L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ []))
          j3 = gc (⊆-∷ (mem-c {f′} {E₁} c′ mf′) (⊆-∷ (here-m c′ E₁) (⊆-∷ (mem-c {nth ys cellLink} {E₁} c′ (nth0-in lys (ldN-def D₃ s′ 0 ys))) ⊆-[]))
                  , ⊆-tr S2 (⊆-pre (c′ ∷ []) (⊆-tr (⊆-pre P′ ⊆-refl) (after-⊇ D₃ (ldN s′ 0 ys)))))
                  (tgt-of bs L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ []) bt2 refl) (λ _ → refl) refl refl
          a3 : afterL D₃ IS₃ ≡ c′ ∷ E₁
          a3 = trans (after-++ D₃ (ldN s′ 0 ys) (valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []))
                 (trans (after-++ (c′ ∷ E₁) (stN c′ 0 ys) (vst pv′ cellLink c′ ∷ [])) (stN-after (c′ ∷ E₁) c′ 0 ys))
          gv : GoodL (afterL (c′ ∷ E₁) (stN c′ 0 ys)) (vst pv′ cellLink c′ ∷ [])
          gv = subst (λ Z → GoodL Z (vst pv′ cellLink c′ ∷ [])) (sym (stN-after (c′ ∷ E₁) c′ 0 ys))
                 ((⊆-∷ (mem-c {pv′} {E₁} c′ mpv′) (⊆-∷ (here-m c′ E₁) ⊆-[]) , (λ _ → refl) , refl) , tt)
          g3 : GoodC bs S D₃ (seqI IS₃ (jmp L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ [])))
          g3 = good-seqI D₃ IS₃ _
                 (goodL-++ D₃ (ldN s′ 0 ys) (valloc c′ cw ∷ stN c′ 0 ys ++ vst pv′ cellLink c′ ∷ []) (ldN-ok D₃ s′ 0 ys ms′)
                    ((⊆-[] , (λ _ → refl) , refl)
                    , goodL-++ (c′ ∷ E₁) (stN c′ 0 ys) (vst pv′ cellLink c′ ∷ [])
                        (stN-ok (c′ ∷ E₁) c′ 0 ys (here-m c′ E₁) (⊆-pre (c′ ∷ []) (ldN-def D₃ s′ 0 ys))) gv))
                 (subst (λ Z → GoodC bs S Z (jmp L2 (f′ ∷ c′ ∷ nth ys cellLink ∷ []))) (sym a3) j3)
          -- Lend
          g4 : GoodC bs S (f″ ∷ D) (jmp L5 (f″ ∷ []))
          g4 = gc (pref (f″ ∷ []) , ⊆-pre (f″ ∷ []) S5) (tgt-of bs L5 (f″ ∷ []) bt5 refl) (λ _ → refl) refl refl

------------------------------------------------------------------------
-- § Call
--
-- (was `VShLCall`) — plan 0.159, D743 item 4 (the lowering's Shape):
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
  open Cp U ncty ldConst VP mr using (copyN-ok; pref)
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
