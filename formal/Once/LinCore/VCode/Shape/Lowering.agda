-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Shape.Lowering — plan 0.159, D743 item 4 (the
-- lowering's Shape, O1–O4 of wave 4): ★ THE LOWERING KEEPS ITS RUN INVARIANT,
-- AND WAVE 4'S FOUR OBLIGATIONS AT THE PROGRAM.
--
-- One concern, one mutual induction over `VCode.Compile.Lower.lowC`/`lowI`,
-- in sections (merged by T4b from the twelve modules wave 4's parallel agents
-- owned: `VShLBase`, `VShLKit`, `VShLOp`, `VShLMu`, `VShLPrim`, `VShLCopy`,
-- `VShLLoop`, `VShLCase`, `VShLCall`, `VShLow`, `VShLTop`, `VShLProg`; their
-- measured checks were 1–4 s each):
--   * § Invariant — the run invariant (`L`);
--   * § FrameKit — the frame kit for its runs (`K`);
--   * § Op, § Node, § Prim, § ListCopy, § Loop, § Case, § Call — each
--     construct keeps it (`Op`, `Mu`, `Pr`, `Cp`, `Lp`, `Cs`, `Cl`);
--   * § All — the lowering keeps it (`Lw`: `lowI-ok`, `lowC-ok`);
--   * § Obligations — a finished run's code, blocks and returns (`Rt`), O1–O4 over an abstract universe
--     (`Tp`, `Ob`).
-- (D811: the program-level form, `VCode.Shape.LoweredProgram`, was dead code and is deleted.)
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat using (ℕ; zero; suc; _+_; _≤_; _≡ᵇ_; _∸_; _⊔_; _⊓_)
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
open import Once.CCC.Machine.SMCore using (AbstractInstr; module AbstractExec; RegOps)
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.LinCore.Core.Syntax fmt using (LTy; Sig; sdom; scod; ⌜_⌝; flat; LF; Idf; Kone; Kzero; Kb; Kμ; _⊕f_; _⊗f_; Defs; LTm; LF∙; μt; Ct; Fn; many; ρl; ρl⁻; lul; lul⁻; lassoc; lassoc⁻; drop; lclo; lswap; ldist; linl; linr; lconst; lop; lIn; lOutμ; llam; llamω; llamωᶜ; lunf; lid; _∘l_; _⊗l_; lcase; lzero; lcata; liter; lapp; dup; lev; levω; lout; blift; bcopy; lend; _⊕t_; One; Nu; once; _⊗t_; LoopL; l-list; l-nat)
open import Once.LinCore.Core.Values fmt bw using (wsz; hdr)
open import Once.LinCore.Core.BoolSwap fmt using (SwapV; sw; nsw; swapV; isSwap)
open import Once.LinCore.Image.Machine fmt bw
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty; allK; univ; module In; module Program; module ProgramW)
open import Once.LinCore.Lower fmt bw using (nameOf; nameA; idx; opSig; lentW; cmpOf)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; vblock; module VBlock; VIns; VCode; _⨾_; leave; vtag; jmp; brt; valloc; vlit; vop; vz; vnz; vst; vfree; vcall; vcallc; module VFun; ret)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; useI; defI; blockAt)
open import Once.LinCore.VCode.Check.Soundness fmt using (codeT; tgtOK; callI; callsC; callOK; allI; retC; uniqB; retF)
open import Once.LinCore.VCode.Check.DefinedBeforeUse fmt using (Sub)
open import Once.LinCore.VCode.Check.Valid fmt using (mem-++ˡ; mem-++ʳ)
open import Once.LinCore.VCode.Shape.Scope fmt using (Sc; sc-weak; _⊆_; ⟨_⟩; mem-++′; sub-++ʳ; ⊆-++ˡ; ⊆-++ʳ; ∈h; ∈ₙ-mem; BlocksSc; closed-of)
open import Once.LinCore.VCode.Compile.Lower fmt bw
open import Once.LinCore.VCode.Compile.NullKeys fmt bw using (NullW; null-w; module NK)
import Once.LinCore.VCode.Emit.Vop
open import Data.Bool.Base using (true; false; _∨_; Bool)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.List.Base using ([]; _∷_; length; List; _++_)
open import Once.Spec.Type using (Type; b-Unit; b-Void; b-Int; b-Float; b-*; b-+; b-var; ∅ₖ)
import Once.Spec.Type
open import Once.SigOp.Info using (SigOpInfo; module SigOpInfo; SigOpSem; blockV; ffiV; callsV; emitsV; haltsV; primV)
open import Once.Arith.Prim using (p-add; p-sub; p-mul; p-div; p-mod; p-neg; p-fadd; p-fsub; p-fmul; p-fdiv; p-i2f; p-fneg; p-fcmp; p-cmp)
open import Once.Arith.SigOp.Compare using (cmp-of; cmp-block-info)
import Once.LinCore.VCode.Emit.Names
import Data.List
open import Once.LinCore.Image.Configurations fmt bw using (Sh; _∣_)
import Data.List.Relation.Unary.All
open import Data.List.Relation.Unary.Any using (here; there)
open import Once.LinCore.Image.NoCellPart fmt ans bw using (NoCellI; NoCellC; block-nc; comp-nc)
open import Data.Bool.ListAction using (all)
open import Once.CCC.Label using (e-fn)
import Once.LinCore.VCode.Check.FromShape
import Once.LinCore.VCode.Check.LivenessConverges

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

-- a key's argument words (as `VCode.Shape.BlockFunction.argW`)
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

-- names in a row, in two parts
freshV-++ : ∀ m n c → proj₁ (freshV (m + n) c) ≡ proj₁ (freshV m c) ++ proj₁ (freshV n (proj₂ (freshV m c)))
freshV-++ zero    n c = refl
freshV-++ (suc m) n c = cong (c ∷_) (freshV-++ m n (suc c))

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

  -- ★ a direct call of block `idx p`, of its key's widths, passes the check (`VShProg.callOK-at`
  -- with `VCode.Shape.BlockFunction.callee-all`, from `LowRet`): the call facts are owed under it, so `LowRet` itself
  -- is proved without it (no circularity)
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
-- § Op
--
-- (was `VShLOp`) — plan 0.159, D743 item 4 (the lowering's Shape,
-- `allIF vopI`): ★ A SIGOP'S `vop` IS SHAPED when its argument and answer
-- names have their types' widths (`vop-ok`); a comparison's block sigop
-- too, its answer one word (`vop-cmp-ok`), and a comparison's own answer
-- (`Bool`) is one word (`cmp-w`). A width is the machine's `tsize`
-- (`tsize-wsz`), and a base type's kind fixes the rest.
------------------------------------------------------------------------

open AbstractExec {FSm} using (tsize)

private
  T→≡ : ∀ b → T b → b ≡ true
  T→≡ true _ = refl


-- a base type's width is the machine's size
tsize-wsz : ∀ {A} (b : Once.Spec.Type.Base ∅ₖ A) → tsize A ≡ wsz ⌜ flat b ⌝
tsize-wsz (b-var {i = ()} _)
tsize-wsz b-Unit    = refl
tsize-wsz b-Void    = refl
tsize-wsz b-Int     = refl
tsize-wsz b-Float   = refl
tsize-wsz (b-* a b) = cong₂ _+_ (tsize-wsz a) (tsize-wsz b)
tsize-wsz (b-+ a b) = cong suc (cong₂ Data.Nat._⊔_ (tsize-wsz a) (tsize-wsz b))

-- ★ a comparison answers one word
cmp-w : ∀ {A B} (sm : SigOpSem A B) (b : Once.Spec.Type.Base ∅ₖ B) {o} → cmp-of sm ≡ just o → wsz ⌜ flat b ⌝ ≡ 1
cmp-w (blockV e p q)      b ()
cmp-w ffiV                b ()
cmp-w callsV              b ()
cmp-w (emitsV p)          b ()
cmp-w (haltsV p)          b ()
cmp-w (primV p-add)       b ()
cmp-w (primV p-sub)       b ()
cmp-w (primV p-mul)       b ()
cmp-w (primV p-div)       b ()
cmp-w (primV p-mod)       b ()
cmp-w (primV p-neg)       b ()
cmp-w (primV p-fadd)      b ()
cmp-w (primV p-fsub)      b ()
cmp-w (primV p-fmul)      b ()
cmp-w (primV p-fdiv)      b ()
cmp-w (primV p-i2f)       b ()
cmp-w (primV p-fneg)      b ()
cmp-w (primV (p-fcmp h o)) (b-+ b-Unit b-Unit) e = refl
cmp-w (primV (p-cmp o))    (b-+ b-Unit b-Unit) e = refl

module Op (ldConst : ∀ {b} → Lit b → AbstractInstr) where
  open Once.LinCore.VCode.Emit.Vop.VopShape fmt {FSm} ldConst using (argOKb; ansOKb; vopOK; vopI)
  open Once.LinCore.VCode.Emit.Vop.VopShape.V fmt {FSm} ldConst using (kind)

  argK : ∀ {A} (b b′ : Once.Spec.Type.Base ∅ₖ A) ns → length ns ≡ wsz ⌜ flat b ⌝ → argOKb A (kind b′) ns ≡ true
  argK b (b-var {i = ()} _) ns l
  argK b       b-Unit    ns l = refl
  argK b       b-Void    ns l = refl
  argK b-Int   b-Int     []       ()
  argK b-Int   b-Int     (x ∷ ns) l = refl
  argK b-Float b-Float   []       ()
  argK b-Float b-Float   (x ∷ ns) l = refl
  argK b (b-* x y) ns l = T→≡ _ (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-reflexive (trans (tsize-wsz b) (sym l))))
  argK b (b-+ x y) ns l = T→≡ _ (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-reflexive (trans (tsize-wsz b) (sym l))))

  ansK : ∀ {B} (b b′ : Once.Spec.Type.Base ∅ₖ B) rs → length rs ≡ wsz ⌜ flat b ⌝ → ansOKb B (kind b′) rs ≡ true
  ansK b (b-var {i = ()} _) rs l
  ansK b-Unit  b-Unit  []            l = refl
  ansK b-Unit  b-Unit  (x ∷ rs)      ()
  ansK b-Void  b-Void  []            l = refl
  ansK b-Void  b-Void  (x ∷ rs)      ()
  ansK b-Int   b-Int   []            ()
  ansK b-Int   b-Int   (x ∷ [])      l = refl
  ansK b-Int   b-Int   (x ∷ y ∷ rs)  ()
  ansK b-Float b-Float []            ()
  ansK b-Float b-Float (x ∷ [])      l = refl
  ansK b-Float b-Float (x ∷ y ∷ rs)  ()
  ansK {B} b (b-* x y) rs l = subst (λ n → (length rs ≡ᵇ n) ≡ true) (trans l (sym (tsize-wsz b))) (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt (length rs))
  ansK {B} b (b-+ x y) rs l = subst (λ n → (length rs ≡ᵇ n) ≡ true) (trans l (sym (tsize-wsz b))) (Once.LinCore.VCode.Emit.Names.refl-ᵇ fmt (length rs))

  -- ★ a sigop at its widths
  vop-ok : ∀ s ns rs → length ns ≡ wsz ⌜ sdom s ⌝ → length rs ≡ wsz ⌜ scod s ⌝ → vopOK s ns rs ≡ true
  vop-ok s ns rs la lr =
    ∧-i (argK (SigOpInfo.baseA (Sig.info s)) (SigOpInfo.baseA (Sig.info s)) ns la)
        (ansK (SigOpInfo.conB (Sig.info s)) (SigOpInfo.conB (Sig.info s)) rs lr)

  -- ★ a comparison's block sigop: the operands, one word answered
  vop-cmp-ok : ∀ s o ns a → length ns ≡ wsz ⌜ sdom s ⌝ → vopOK (opSig s (just o)) ns (a ∷ []) ≡ true
  vop-cmp-ok s o ns a la =
    ∧-i (argK (SigOpInfo.baseA (Sig.info s)) (SigOpInfo.baseA (cmp-block-info o)) ns la)
        (ansK b-Int (SigOpInfo.conB (cmp-block-info o)) (a ∷ []) refl)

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

lay-v : ∀ F → LayV F (muLay F)
lay-v Idf              = v-cell
lay-v Kone             = v-cell
lay-v Kzero            = v-cell
lay-v (Kb b)           = v-cell
lay-v (Kμ F)           = v-cell
lay-v (F ⊗f G)         = v-cell
lay-v (Idf ⊕f G)       = v-cell
lay-v (Kone ⊕f G)      = v-null G
lay-v (Kzero ⊕f G)     = v-cell
lay-v (Kb b ⊕f G)      = v-cell
lay-v (Kμ F ⊕f G)      = v-cell
lay-v ((F ⊕f H) ⊕f G)  = v-cell
lay-v ((F ⊗f H) ⊕f G)  = v-cell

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

------------------------------------------------------------------------
-- § Prim
--
-- (was `VShLPrim`) — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ A PRIM KEEPS `VCode.Shape.Lowering (§ Invariant)`'s RUN INVARIANT (`prim-ok`): a renaming hands
-- its continuation names of the result's width among the argument's; a
-- prim with code emits good instructions (`vtag`, `vlit`, a sigop shaped
-- by `VCode.Shape.Lowering (§ Op)`, a closure's header) and hands on fresh names it defined;
-- a node's construction and read are `VCode.Shape.Lowering (§ Node)`'s, at the layer's layout
-- (`muIn-ok`, `muOut-ok`, and the exchange `xchgL-ok`).
------------------------------------------------------------------------

-- widths of a layer at two equally wide arguments
wsz-LF : ∀ F {X Y} → wsz X ≡ wsz Y → wsz (LF∙ F X) ≡ wsz (LF∙ F Y)
wsz-LF Idf      e = e
wsz-LF Kone     e = refl
wsz-LF Kzero    e = refl
wsz-LF (Kb b)   e = refl
wsz-LF (Kμ G)   e = refl
wsz-LF (F ⊕f G) e = cong suc (cong₂ _⊔_ (wsz-LF F e) (wsz-LF G e))
wsz-LF (F ⊗f G) e = cong₂ _+_ (wsz-LF F e) (wsz-LF G e)

len-take : ∀ a b (ns : List ℕ) → length ns ≡ a + b → length (Data.List.take a ns) ≡ a
len-take a b ns q = trans (Data.List.Properties.length-take a ns)
                          (trans (cong (a ⊓_) q) (Data.Nat.Properties.m≤n⇒m⊓n≡m (Data.Nat.Properties.m≤m+n a b)))

len-drop : ∀ a b (ns : List ℕ) → length ns ≡ a + b → length (Data.List.drop a ns) ≡ b
len-drop a b ns q = trans (Data.List.Properties.length-drop a ns) (trans (cong (_∸ a) q) (Data.Nat.Properties.m+n∸m≡n a b))

rep-⊆ : ∀ {t D} n → memN t D ≡ true → replicate n t ⊆ D
rep-⊆ zero    m = ⊆-[]
rep-⊆ (suc n) m = ⊆-∷ m (rep-⊆ n m)

-- a sum's names: the tag, the payload, the padding
sumN-len : ∀ t ns M → length ns ≤ M → length (sumN t ns M) ≡ suc M
sumN-len t ns M le = cong suc (trans (Data.List.Properties.length-++ ns)
                                     (trans (cong (length ns +_) (Data.List.Properties.length-replicate (M ∸ length ns))) (Data.Nat.Properties.m+[n∸m]≡n le)))

sumN-⊆ : ∀ t ns M {D} → ns ⊆ D → sumN t ns M ⊆ (t ∷ D)
sumN-⊆ t ns M {D} s = ⊆-∷ (here-m t D) (⊆-app (⊆-pre (t ∷ []) s) (rep-⊆ (M ∸ length ns) (here-m t D)))

module Pr (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Mu U ncty ldConst VP mr
  open Lowering U ncty
  open In U using (PrimIn; inCc; inFc; inO)
  open Op ldConst using (vop-ok; vop-cmp-ok)
  open Univ using (lct)

  ----------------------------------------------------------------------
  -- ★ a node's layout, dispatched
  ----------------------------------------------------------------------

  muIn-ok : ∀ {Ω Dk D} F ns kk σ → length ns ≡ wsz (LF∙ F (μt F)) → ns ⊆ D → Dk ⊆ D → KN Ω Dk 1 kk
          → Run Ω (St.blks σ) D (muIn (muLay F) (wsz (LF∙ F (μt F))) ns kk σ)
  muIn-ok {Ω} {Dk} {D} F ns kk σ ln sn dk kn = go F (muLay F) (lay-v F) ln
    where
      go : ∀ F′ lay → LayV F′ lay → length ns ≡ wsz (LF∙ F′ (μt F′)) → Run Ω (St.blks σ) D (muIn lay (wsz (LF∙ F′ (μt F′))) ns kk σ)
      go _  _ (v-null G) l = muIn-null (wsz (LF∙ G (μt (Kone ⊕f G)))) ns kk σ l sn dk kn
      go F′ _ v-cell     l = muIn-cell (wsz (LF∙ F′ (μt F′))) ns kk σ sn dk kn

  muOut-ok : ∀ {Ω Dk D} lay w fr p kk σ → memN p D ≡ true → Dk ⊆ D → KN Ω Dk w kk → Run Ω (St.blks σ) D (muOut lay w fr p kk σ)
  muOut-ok lay-cell w fr p kk σ mp dk kn = muOut-cell w fr p kk σ mp dk kn
  muOut-ok lay-null w fr p kk σ mp dk kn = muOut-null w fr p kk σ mp dk kn

  -- a continuation on two name lists (the exchange's)
  KN2 : Wo → List ℕ → ℕ → ℕ → (Nm → Nm → St → VCode ℕ × St) → Set
  KN2 Ω Dk w₁ w₂ k = ∀ p r σ D → length p ≡ w₁ → length r ≡ w₂ → p ⊆ D → r ⊆ D → Dk ⊆ D → Run Ω (St.blks σ) D (k p r σ)

  private
    mem-after : ∀ D is x → memN x D ≡ true → memN x (afterL D is) ≡ true
    mem-after D is x m = _⊆_.get (after-⊇ D is) x m

  -- ★ (D803) the null-nil exchange's sides: the old node null (its layer the tag 0, the new node built, a
  -- jump to the join on the new node's and the old layer's names) ...
  xnNil-sh : ∀ {Ω D} w′ l J σ₁ → length l ≡ suc w′ → l ⊆ D
           → Run (ΩJ Ω J (suc (suc w′)) D) (St.blks σ₁) D (xnNil (suc w′) l J (freshN (suc w′) σ₁))
  xnNil-sh {Ω} {D} w′ l J σ₁ ll sl =
    let o = proj₁ (freshN (suc w′) σ₁) ; σ₂ = proj₂ (freshN (suc w′) σ₁)
        is = map (λ n → vtag n nullTag) o
    in run-pre is (muIn lay-null (suc w′) l (λ r σ₃ → jmp J (r ++ o) , σ₃) σ₂) (tags-ok D nullTag o)
         (muIn-null w′ l (λ r σ₃ → jmp J (r ++ o) , σ₃) σ₂ ll (⊆-tr sl (after-⊇ D is)) (⊆-app (tags-def D nullTag o) (after-⊇ D is))
            (λ r σ₃ D₂ lr sr d₂ → run-none σ₃ refl (λ bs S wJ →
               jmpJ-ok {Ω = Ω} J (suc (suc w′)) D D₂ (r ++ o) wJ
                 (trans (Data.List.Properties.length-++ r) (cong₂ _+_ lr (len-freshV (suc w′) (St.fresh σ₁)))) (⊆-app sr (⊆-l o d₂)) (⊆-r o d₂))))

  -- ... or a cell (its layer loaded, then on the new tag: the cell freed and the null node, or the new
  -- payload stored over the old, the node the same cell)
  xnCons-sh : ∀ {Ω D} w′ P l J σ₁ → memN P D ≡ true → length l ≡ suc w′ → l ⊆ D
            → Run (ΩJ Ω J (suc (suc w′)) D) (St.blks σ₁) D (xnCons (suc w′) P l J (freshN (suc w′) σ₁))
  xnCons-sh {Ω} {D} w′ P l J σ₁ mp ll sl =
    let w = suc w′
        o = proj₁ (freshN w σ₁) ; σ₂ = proj₂ (freshN w σ₁)
        xs = cellOrd (Data.List.drop 1 o) ; D₁ = hd o ∷ D
        is = vtag (hd o) consTag ∷ ldN P 0 xs
        D′ = afterL D is
        dD′ = after-⊇ D is
        mp′ = mem-after D is P mp
        oin : o ⊆ D′
        oin = ⊆-tr (hd-drop o) (⊆-∷ (mem-after D₁ (ldN P 0 xs) (hd o) (here-m (hd o) D)) (⊆-tr (cellOrd-⊇ (Data.List.drop 1 o)) (ldN-def D₁ P 0 xs)))
        lo : length (P ∷ o) ≡ suc w
        lo = cong suc (len-freshV w (St.fresh σ₁))
        ys = cellOrd (take (w ∸ 1) (Data.List.drop 1 l))
        ysin : ys ⊆ D′
        ysin = ⊆-tr (cellOrd-⊆ (take (w ∸ 1) (Data.List.drop 1 l))) (⊆-take (w ∸ 1) (⊆-drop 1 (⊆-tr sl dD′)))
    in run-pre is (arms (hd l) (λ σ₃ → xnFree w P J o (freshN 1 σ₃)) (xnKeep w P l J o) σ₂)
         ((⊆-[] , (λ _ → refl) , refl) , ldN-ok D₁ P 0 xs (∨-r (P ≡ᵇ hd o) mp))
         (arms-ok (hd l) (λ σ₃ → xnFree w P J o (freshN 1 σ₃)) (xnKeep w P l J o) σ₂ (mem-after D is (hd l) (hd-in ll sl))
            (λ σ′ → run-none (proj₂ (freshN 1 σ′)) refl (λ bs S wJ →
               good-seqI D′ (vfree P (cellW lay-null w) ∷ vtag (hd (proj₁ (freshN 1 σ′))) nullTag ∷ [])
                 (jmp J (proj₁ (freshN 1 σ′) ++ o))
                 ((⊆-∷ mp′ ⊆-[] , (λ _ → refl) , refl) , ((⊆-[] , (λ _ → refl) , refl) , tt))
                 (jmpJ-ok {Ω = Ω} J (suc w) D (hd (proj₁ (freshN 1 σ′)) ∷ D′) (proj₁ (freshN 1 σ′) ++ o) wJ lo
                    (⊆-∷ (here-m (hd (proj₁ (freshN 1 σ′))) D′) (⊆-pre (hd (proj₁ (freshN 1 σ′)) ∷ []) oin))
                    (⊆-pre (hd (proj₁ (freshN 1 σ′)) ∷ []) dD′))))
            (λ σ′ → run-none σ′ refl (λ bs S wJ →
               good-seqI D′ (stN P 0 ys) (jmp J (P ∷ o)) (stN-ok D′ P 0 ys mp′ ysin)
                 (subst (λ X → GoodC bs S X (jmp J (P ∷ o))) (sym (stN-after D′ P 0 ys))
                    (jmpJ-ok {Ω = Ω} J (suc w) D D′ (P ∷ o) wJ lo (⊆-∷ mp′ oin) dD′)))))

  -- ★ the null-nil exchange: a join over the node and the old layer (the continuation on them)
  xchgL-null : ∀ {Ω Dk D} w′ p l k σ → length p ≡ 1 → p ⊆ D → length l ≡ suc w′ → l ⊆ D → Dk ⊆ D
             → KN2 Ω Dk 1 (suc w′) k → Run Ω (St.blks σ) D (xchgL lay-null (suc w′) p l k σ)
  xchgL-null {Ω} {Dk} {D} w′ p l k σ lp sp ll sl dk kn =
    branchJ-ok (hd p) (suc (suc w′)) (λ J σ₁ → xnNil (suc w′) l J (freshN (suc w′) σ₁)) (λ J σ₁ → xnCons (suc w′) (hd p) l J (freshN (suc w′) σ₁))
      (λ js σ′ → k (take 1 js) (Data.List.drop 1 js) σ′) σ (hd-in lp sp) dk
      (λ J σ₁ → xnNil-sh w′ l J σ₁ ll sl) (λ J σ₁ → xnCons-sh w′ (hd p) l J σ₁ (hd-in lp sp) ll sl)
      (λ r σ′ D′ lr sr d → kn (take 1 r) (Data.List.drop 1 r) σ′ D′ (len-take 1 (suc w′) r lr) (len-drop 1 (suc w′) r lr) (⊆-take 1 sr) (⊆-drop 1 sr) d)

  -- ★ D505's exchange, at the layer's layout
  xchgL-ok : ∀ {Ω Dk D} F p l k σ → length p ≡ 1 → p ⊆ D → length l ≡ wsz (LF∙ F (μt F)) → l ⊆ D → Dk ⊆ D
           → KN2 Ω Dk 1 (wsz (LF∙ F (μt F))) k → Run Ω (St.blks σ) D (xchgL (muLay F) (wsz (LF∙ F (μt F))) p l k σ)
  xchgL-ok {Ω} {Dk} {D} F p l k σ lp sp ll sl dk kn = go F (muLay F) (lay-v F) ll kn
    where
      mp : memN (hd p) D ≡ true
      mp = hd-in lp sp
      go : ∀ F′ lay → LayV F′ lay → length l ≡ wsz (LF∙ F′ (μt F′)) → KN2 Ω Dk 1 (wsz (LF∙ F′ (μt F′))) k
         → Run Ω (St.blks σ) D (xchgL lay (wsz (LF∙ F′ (μt F′))) p l k σ)
      go F′ _ v-cell l′ kn′ =
        run-pre is (k p r σ′) gl (kn′ p r σ′ D′ lp (len-freshV w (St.fresh σ)) (⊆-tr sp (after-⊇ D is)) rin (⊆-tr dk (after-⊇ D is)))
        where
          w = wsz (LF∙ F′ (μt F′))
          r = proj₁ (freshN w σ)
          σ′ = proj₂ (freshN w σ)
          ld = ldN (hd p) 0 r
          is = ld ++ stN (hd p) 0 l
          D′ = afterL D is
          gl : GoodL D is
          gl = goodL-++ D ld (stN (hd p) 0 l) (ldN-ok D (hd p) 0 r mp)
                 (stN-ok (afterL D ld) (hd p) 0 l (mem-after D ld (hd p) mp) (⊆-tr sl (after-⊇ D ld)))
          rin : r ⊆ D′
          rin = subst (r ⊆_) (sym (trans (after-++ D ld (stN (hd p) 0 l)) (stN-after (afterL D ld) (hd p) 0 l))) (ldN-def D (hd p) 0 r)
      go _ _ (v-null G) l′ kn′ = xchgL-null (wsz (LF∙ G (μt (Kone ⊕f G)))) p l k σ lp sp l′ sl dk kn′

  ----------------------------------------------------------------------
  -- ★ code before the continuation
  ----------------------------------------------------------------------

  prim-code : ∀ {Ω Dk D w} is r f kk σ → GoodL D is → r ⊆ afterL D is → length r ≡ w → Dk ⊆ D → KN Ω Dk w kk
            → Run Ω (St.blks σ) D (pre is (kk r (record σ { fresh = f })))
  prim-code {D = D} is r f kk σ g s l dk kn = run-pre is _ g (kn r (record σ { fresh = f }) (afterL D is) l s (⊆-tr dk (after-⊇ D is)))

  -- a closure's header: its instructions good, the cell defined
  header-ok : ∀ D c w jb jc jf jo xs f → xs ⊆ D
            → GoodL D (proj₁ (header c w jb jc jf jo xs f)) × (c ∷ []) ⊆ afterL D (proj₁ (header c w jb jc jf jo xs f))
  header-ok D c w jb jc jf jo xs f s =
    ( (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m1 (⊆-∷ m1 ⊆-[]) , (λ _ → refl) , refl)
    , (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m2 (⊆-∷ (here-m n₁ D1) ⊆-[]) , (λ _ → refl) , refl)
    , (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m3 (⊆-∷ (here-m n₂ D2) ⊆-[]) , (λ _ → refl) , refl)
    , (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m4 (⊆-∷ (here-m n₃ D3) ⊆-[]) , (λ _ → refl) , refl)
    , (⊆-[] , (λ _ → refl) , refl)
    , (⊆-∷ m5 (⊆-∷ (here-m n₄ D4) ⊆-[]) , (λ _ → refl) , refl)
    , stN-ok D5 c hdr xs m5 (⊆-pre (n₄ ∷ n₃ ∷ n₂ ∷ n₁ ∷ c ∷ []) s) )
    , subst (λ X → (c ∷ []) ⊆ X) (sym (stN-after D5 c hdr xs)) (⊆-∷ m5 ⊆-[])
    where
      ns = proj₁ (freshV 4 f)
      n₁ = hd ns
      n₂ = hd (Data.List.drop 1 ns)
      n₃ = hd (Data.List.drop 2 ns)
      n₄ = hd (Data.List.drop 3 ns)
      D1 = c ∷ D
      D2 = n₁ ∷ D1
      D3 = n₂ ∷ D2
      D4 = n₃ ∷ D3
      D5 = n₄ ∷ D4
      m1 : memN c D1 ≡ true
      m1 = here-m c D
      m2 : memN c D2 ≡ true
      m2 = ∨-r (c ≡ᵇ n₁) m1
      m3 : memN c D3 ≡ true
      m3 = ∨-r (c ≡ᵇ n₂) m2
      m4 : memN c D4 ≡ true
      m4 = ∨-r (c ≡ᵇ n₃) m3
      m5 : memN c D5 ≡ true
      m5 = ∨-r (c ≡ᵇ n₄) m4

  hdr-code : ∀ {Ω Dk D} c w jb jc jf jo xs f kk σ → xs ⊆ D → Dk ⊆ D → KN Ω Dk 1 kk
           → Run Ω (St.blks σ) D (pre (proj₁ (header c w jb jc jf jo xs f)) (kk (c ∷ []) (record σ { fresh = proj₂ (header c w jb jc jf jo xs f) })))
  hdr-code {D = D} c w jb jc jf jo xs f kk σ s dk kn =
    prim-code (proj₁ (header c w jb jc jf jo xs f)) (c ∷ []) _ kk σ (proj₁ h) (proj₂ h) refl dk kn
    where h = header-ok D c w jb jc jf jo xs f s

  -- a sigop's code, by what `cmpOf` read
  op-code : ∀ {Ω Dk D} s ns kk σ m → cmpOf s ≡ m → length ns ≡ wsz ⌜ sdom s ⌝ → ns ⊆ D → Dk ⊆ D → KN Ω Dk (wsz ⌜ scod s ⌝) kk
          → Run Ω (St.blks σ) D (pre (proj₁ (opCode s ns (St.fresh σ) m)) (kk (proj₁ (proj₂ (opCode s ns (St.fresh σ) m)))
                                                                            (record σ { fresh = proj₂ (proj₂ (opCode s ns (St.fresh σ) m)) })))
  op-code {D = D} s ns kk σ nothing e ln sn dk kn =
    prim-code (vop s ns rs ∷ []) rs _ kk σ ((sn , (λ _ → refl) , vop-ok s ns rs ln (len-freshV (wsz ⌜ scod s ⌝) (St.fresh σ))) , tt) (⊆-++ˡ rs)
              (len-freshV (wsz ⌜ scod s ⌝) (St.fresh σ)) dk kn
    where rs = proj₁ (freshV (wsz ⌜ scod s ⌝) (St.fresh σ))
  op-code {D = D} s ns kk σ (just o) e ln sn dk kn =
    prim-code (vop (opSig s (just o)) ns (a ∷ []) ∷ vnz t a ∷ []) (t ∷ []) _ kk σ
              ((sn , (λ _ → refl) , vop-cmp-ok s o ns a ln) , (⊆-∷ (here-m a D) ⊆-[] , (λ _ → refl) , refl) , tt)
              (⊆-∷ (here-m t (a ∷ D)) ⊆-[]) (sym (cmp-w (SigOpInfo.sem (Sig.info s)) (SigOpInfo.conB (Sig.info s)) e)) dk kn
    where
      r = proj₁ (freshV 2 (St.fresh σ))
      a = hd r
      t = hd (Data.List.drop 1 r)

  -- the braiding of `Bool` (`Core.BoolSwap`): its tag flipped
  swap-ok : ∀ {Ω Dk D Γ A B C} (f : LTm Γ A C) (g : LTm Γ B C) (v : SwapV f g) → T (isSwap v) → ∀ a kk σ
          → OkW D (A ⊕t B) a → Dk ⊆ D → KN Ω Dk (wsz C) kk
          → Run Ω (St.blks σ) D (pre (proj₁ (swapL f g a (St.fresh σ) v)) (kk (proj₁ (proj₂ (swapL f g a (St.fresh σ) v)))
                                                                             (record σ { fresh = proj₂ (proj₂ (swapL f g a (St.fresh σ) v)) })))
  swap-ok {D = D} f g (sw _ _) _ a kk σ (s , l) dk kn =
    prim-code (vz t (hd a) ∷ []) (t ∷ []) _ kk σ ((⊆-∷ (hd-in l s) ⊆-[] , (λ _ → refl) , refl) , tt) (⊆-∷ (here-m t D) ⊆-[]) refl dk kn
    where t = hd (proj₁ (freshV 1 (St.fresh σ)))
  swap-ok f g nsw () a kk σ o dk kn

  ----------------------------------------------------------------------
  -- ★★ A PRIM
  ----------------------------------------------------------------------

  prim-ok : ∀ {Ω Dk D Γ} (ds : Defs Γ) {A B} (g : LTm Γ A B) (ev : PrimIn ds g) a kk σ → OkW D A a → Dk ⊆ D → KN Ω Dk (wsz B) kk
          → Run Ω (St.blks σ) D (primK ds g ev a kk σ (renP g a))
  -- renamings
  prim-ok {D = D} ds (ρl {A = A}) ev a kk σ (s , l) dk kn = kn a σ D (trans l (Data.Nat.Properties.+-identityʳ (wsz A))) s dk
  prim-ok {D = D} ds (ρl⁻ {A = A}) ev a kk σ (s , l) dk kn = kn a σ D (trans l (sym (Data.Nat.Properties.+-identityʳ (wsz A)))) s dk
  prim-ok {D = D} ds lul ev a kk σ (s , l) dk kn = kn a σ D l s dk
  prim-ok {D = D} ds lul⁻ ev a kk σ (s , l) dk kn = kn a σ D l s dk
  prim-ok {D = D} ds (lassoc {A = A} {B} {C}) ev a kk σ (s , l) dk kn = kn a σ D (trans l (Data.Nat.Properties.+-assoc (wsz A) (wsz B) (wsz C))) s dk
  prim-ok {D = D} ds (lassoc⁻ {A = A} {B} {C}) ev a kk σ (s , l) dk kn = kn a σ D (trans l (sym (Data.Nat.Properties.+-assoc (wsz A) (wsz B) (wsz C)))) s dk
  prim-ok {D = D} ds drop ev a kk σ (s , l) dk kn = kn [] σ D refl ⊆-[] dk
  prim-ok {D = D} ds (lclo F {l = l′} {X = X} p) ev a kk σ (s , l) dk kn = kn a σ D (trans l (wsz-LF F {X} {Ct l′ X} refl)) s dk
  prim-ok {D = D} ds (lswap {A = A} {B}) ev a kk σ (s , l) dk kn =
    kn (Data.List.drop (wsz A) a ++ Data.List.take (wsz A) a) σ D
       (trans (Data.List.Properties.length-++ (Data.List.drop (wsz A) a)) (cong₂ _+_ (len-drop (wsz A) (wsz B) a l) (len-take (wsz A) (wsz B) a l)))
       (⊆-app (⊆-drop (wsz A) s) (⊆-take (wsz A) s)) dk
  prim-ok {D = D} ds (ldist {X = X} {A} {B}) ev a kk σ (s , l) dk kn =
    kn (Data.List.take 1 (Data.List.drop wX a) ++ Data.List.take wX a ++ Data.List.drop (suc wX) a) σ D len
       (⊆-app (⊆-take 1 (⊆-drop wX s)) (⊆-app (⊆-take wX s) (⊆-drop (suc wX) s))) dk
    where
      wX = wsz X
      M = wsz A ⊔ wsz B
      l′ : length a ≡ suc wX + M
      l′ = trans l (Data.Nat.Properties.+-suc wX M)
      len : length (Data.List.take 1 (Data.List.drop wX a) ++ Data.List.take wX a ++ Data.List.drop (suc wX) a) ≡ suc ((wX + wsz A) ⊔ (wX + wsz B))
      len = trans (Data.List.Properties.length-++ (Data.List.take 1 (Data.List.drop wX a)))
                  (cong₂ _+_ (len-take 1 M (Data.List.drop wX a) (len-drop wX (suc M) a l))
                             (trans (Data.List.Properties.length-++ (Data.List.take wX a))
                                    (trans (cong₂ _+_ (len-take wX (suc M) a l) (len-drop (suc wX) M a l′))
                                           (Data.Nat.Properties.+-distribˡ-⊔ wX (wsz A) (wsz B)))))
  -- code
  prim-ok {D = D} ds (linl {A = A} {B}) ev a kk σ (s , l) dk kn =
    prim-code (vtag t 0 ∷ []) (sumN t a (wsz A ⊔ wsz B)) _ kk σ ((⊆-[] , (λ _ → refl) , refl) , tt) (sumN-⊆ t a _ s)
              (sumN-len t a _ (subst (_≤ (wsz A ⊔ wsz B)) (sym l) (Data.Nat.Properties.m≤m⊔n (wsz A) (wsz B)))) dk kn
    where t = hd (proj₁ (freshV 1 (St.fresh σ)))
  prim-ok {D = D} ds (linr {A = A} {B}) ev a kk σ (s , l) dk kn =
    prim-code (vtag t 1 ∷ []) (sumN t a (wsz A ⊔ wsz B)) _ kk σ ((⊆-[] , (λ _ → refl) , refl) , tt) (sumN-⊆ t a _ s)
              (sumN-len t a _ (subst (_≤ (wsz A ⊔ wsz B)) (sym l) (Data.Nat.Properties.m≤n⊔m (wsz A) (wsz B)))) dk kn
    where t = hd (proj₁ (freshV 1 (St.fresh σ)))
  prim-ok {D = D} ds (lconst v) ev a kk σ (s , l) dk kn =
    prim-code (vlit d v ∷ []) (d ∷ []) _ kk σ ((⊆-[] , (λ _ → refl) , refl) , tt) (⊆-∷ (here-m d D) ⊆-[]) refl dk kn
    where d = hd (proj₁ (freshV 1 (St.fresh σ)))
  prim-ok {D = D} ds (lop s) ev a kk σ (sa , l) dk kn = op-code s a kk σ (cmpOf s) refl l sa dk kn
  prim-ok {D = D} ds (lIn {F = F}) ev a kk σ (s , l) dk kn = muIn-ok F a kk σ l s dk kn
  prim-ok {D = D} ds (lOutμ {F = F}) ev a kk σ (s , l) dk kn = muOut-ok (muLay F) (wsz (LF∙ F (μt F))) true (hd a) kk σ (hd-in l s) dk kn
  prim-ok {D = D} ds (llam {X = X} b γ) (kb , x) a kk σ (s , l) dk kn =
    hdr-code c (wsz X) (idx kb) (idx (inCc x)) (idx (inFc x)) (idx kb) a (proj₂ r) kk σ s dk kn
    where
      r = freshV 1 (St.fresh σ)
      c = hd (proj₁ r)
  prim-ok {D = D} ds (llamω {g = g} {X = X} {A} {B} b γ) (kb , x , ko) a kk σ (s , l) dk kn =
    hdr-code c (wsz X) (lentW (lct U (Fn many g A B)) kb (idx ko)) (idx (inCc x)) (idx (inFc x)) (idx ko) a (proj₂ r) kk σ s dk kn
    where
      r = freshV 1 (St.fresh σ)
      c = hd (proj₁ r)
  prim-ok {D = D} ds (llamωᶜ {g = g} {X = X} {A} {B} b₀ γ) (kb , x , ko) a kk σ (s , l) dk kn =
    hdr-code c (wsz X) (lentW (lct U (Fn many g A B)) kb (idx ko)) (idx (inCc x)) (idx (inFc x)) (idx ko) a (proj₂ r) kk σ s dk kn
    where
      r = freshV 1 (St.fresh σ)
      c = hd (proj₁ r)
  prim-ok {D = D} ds (lunf {F = F} {S = S₀}) (n , o) a kk σ (s , l) dk kn =
    hdr-code c (wsz (cty (F , S₀))) (idx (inO o n)) (idx (inCc (ncty n))) (idx (inFc (ncty n))) (idx (inO o n)) a (proj₂ r) kk σ s dk kn
    where
      r = freshV 1 (St.fresh σ)
      c = hd (proj₁ r)
  prim-ok ds (lcase f g) ev a kk σ o dk kn = swap-ok f g (swapV f g) ev a kk σ o dk kn
  -- not a prim
  prim-ok ds lid           () a kk σ o dk kn
  prim-ok ds (f ∘l g)      () a kk σ o dk kn
  prim-ok ds (f ⊗l g)      () a kk σ o dk kn
  prim-ok ds lzero         () a kk σ o dk kn
  prim-ok ds (lcata F w alg) () a kk σ o dk kn
  prim-ok ds (liter f φ)   () a kk σ o dk kn
  prim-ok ds (lapp p)      () a kk σ o dk kn
  prim-ok ds dup           () a kk σ o dk kn
  prim-ok ds lev           () a kk σ o dk kn
  prim-ok ds levω          () a kk σ o dk kn
  prim-ok ds lout          () a kk σ o dk kn
  prim-ok ds (blift f)     () a kk σ o dk kn
  prim-ok ds bcopy         () a kk σ o dk kn
  prim-ok ds (lend b)      () a kk σ o dk kn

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
-- § Loop
--
-- (was `VShLLoop`) — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ THE LOOP KEEPS `VCode.Shape.Lowering (§ Invariant)`'s RUN INVARIANT (`loop-ok`), given its
-- round's code does (the hypothesis `IH`, the mutual induction's). The
-- head and the exit are scoped by the names at the loop (`Ss = D ∷ D ∷ …`);
-- their parameters are fresh in a row (`flat-freshS`), as many as the
-- shape's words (`flat-w`); the round's dispatch (`dispK`) jumps to both
-- with their arities, known from the final list (`LoopAt`).
------------------------------------------------------------------------

-- the words of a list of types
sumW : List LTy → ℕ
sumW []       = 0
sumW (A ∷ xs) = wsz A + sumW xs

shW : Sh → ℕ
shW sh = sumW (Sh.env sh) + sumW (Sh.ops sh)

module Lp (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty
  open In U using (CIn)

  ----------------------------------------------------------------------
  -- ★ fresh names over a shape
  ----------------------------------------------------------------------

  szA-sum : ∀ {xs} {ns : All (λ _ → Nm) xs} → SzA ns → length (catA ns) ≡ sumW xs
  szA-sum {ns = []}     tt      = refl
  szA-sum {ns = n ∷ ns} (l , z) = trans (Data.List.Properties.length-++ n) (cong₂ _+_ l (szA-sum z))

  flat-w : ∀ {sh} {nm : Nms sh} → SzA (Nms.envN nm) → SzA (Nms.opdN nm) → length (flatN nm) ≡ shW sh
  flat-w {nm = e ∥ₙ o} a b = trans (Data.List.Properties.length-++ (catA e)) (cong₂ _+_ (szA-sum a) (szA-sum b))

  freshA-blks : ∀ {xs} (ns : All (λ _ → Nm) xs) σ → St.blks (proj₂ (freshA ns σ)) ≡ St.blks σ
  freshA-blks []       σ = refl
  freshA-blks (n ∷ ns) σ = freshA-blks ns (proj₂ (freshN (length n) σ))

  freshS-blks : ∀ {sh} (nm : Nms sh) σ → St.blks (proj₂ (freshS nm σ)) ≡ St.blks σ
  freshS-blks (e ∥ₙ o) σ = trans (freshA-blks o (proj₂ (freshA e σ))) (freshA-blks e σ)

  freshA-sz : ∀ {xs} {ns : All (λ _ → Nm) xs} σ → SzA ns → SzA (proj₁ (freshA ns σ))
  freshA-sz {ns = []}     σ tt      = tt
  freshA-sz {ns = n ∷ ns} σ (l , z) = trans (len-freshV (length n) (St.fresh σ)) l , freshA-sz (proj₂ (freshN (length n) σ)) z

  -- the names in a row, and the counter after them
  freshA-row : ∀ {xs} (ns : All (λ _ → Nm) xs) σ
             → catA (proj₁ (freshA ns σ)) ≡ proj₁ (freshV (length (catA ns)) (St.fresh σ))
               × St.fresh (proj₂ (freshA ns σ)) ≡ proj₂ (freshV (length (catA ns)) (St.fresh σ))
  freshA-row []       σ = refl , refl
  freshA-row (n ∷ ns) σ =
    trans (cong (proj₁ (freshV (length n) (St.fresh σ)) ++_) (proj₁ ih))
          (trans (sym (freshV-++ (length n) (length (catA ns)) (St.fresh σ))) (cong (λ m → proj₁ (freshV m (St.fresh σ))) (sym ln)))
    , trans (proj₂ ih) (trans (freshV-end (length (catA ns)) (proj₂ (freshV (length n) (St.fresh σ))))
             (trans (cong (_+ length (catA ns)) (freshV-end (length n) (St.fresh σ)))
               (trans (Data.Nat.Properties.+-assoc (St.fresh σ) (length n) (length (catA ns)))
                 (trans (cong (St.fresh σ +_) (sym ln)) (sym (freshV-end (length (n ++ catA ns)) (St.fresh σ)))))))
    where
      ih = freshA-row ns (proj₂ (freshN (length n) σ))
      ln : length (n ++ catA ns) ≡ length n + length (catA ns)
      ln = Data.List.Properties.length-++ n {catA ns}

  flat-freshS : ∀ {sh} (nm : Nms sh) σ → flatN (proj₁ (freshS nm σ)) ≡ proj₁ (freshV (length (flatN nm)) (St.fresh σ))
  flat-freshS (e ∥ₙ o) σ =
    trans (cong₂ _++_ (proj₁ (freshA-row e σ)) (trans (proj₁ (freshA-row o σ₁)) (cong (λ c → proj₁ (freshV (length (catA o)) c)) (proj₂ (freshA-row e σ)))))
          (trans (sym (freshV-++ (length (catA e)) (length (catA o)) (St.fresh σ)))
                 (cong (λ m → proj₁ (freshV m (St.fresh σ))) (sym (Data.List.Properties.length-++ (catA e)))))
    where σ₁ = proj₂ (freshA e σ)

  -- fresh names at a sized shape: in scope where they are, of the widths
  ok-freshS : ∀ {sh} (nm : Nms sh) σ D → SzA (Nms.envN nm) → SzA (Nms.opdN nm) → flatN (proj₁ (freshS nm σ)) ⊆ D → OkN D (proj₁ (freshS nm σ))
  ok-freshS (e ∥ₙ o) σ D a b s =
    cat-okA (freshA-sz σ a) (⊆-l (catA (proj₁ (freshA e σ))) s) , cat-okA (freshA-sz (proj₂ (freshA e σ)) b) (⊆-r (catA (proj₁ (freshA e σ))) s)

  sz-freshS : ∀ {sh} (nm : Nms sh) σ → SzA (Nms.envN nm) → SzA (Nms.opdN nm)
            → SzA (Nms.envN (proj₁ (freshS nm σ))) × SzA (Nms.opdN (proj₁ (freshS nm σ)))
  sz-freshS (e ∥ₙ o) σ a b = freshA-sz σ a , freshA-sz (proj₂ (freshA e σ)) b

  len-freshS : ∀ {sh} (nm : Nms sh) σ → length (flatN (proj₁ (freshS nm σ))) ≡ length (flatN nm)
  len-freshS nm σ = trans (cong length (flat-freshS nm σ)) (len-freshV (length (flatN nm)) (St.fresh σ))

  ----------------------------------------------------------------------
  -- ★ the round's dispatch
  ----------------------------------------------------------------------

  -- the loop's head and exit in the final list, of their arities, scoped by `D`
  LoopAt : ℕ → Sh → Sh → List ℕ → Wo
  LoopAt h shA shB D bs S =
    (Σ (VBlock ℕ) λ b → blockAt bs h ≡ just b × length (VBlock.params b) ≡ shW shA)
    × (Σ (VBlock ℕ) λ b → blockAt bs (suc h) ≡ just b × length (VBlock.params b) ≡ shW shB)
    × S h ⊆ D × S (suc h) ⊆ D

  ΩL : Wo → ℕ → Sh → Sh → List ℕ → Wo
  ΩL Ω h shA shB D bs S = Ω bs S × LoopAt h shA shB D bs S

  payload-len : ∀ A B (ns : List ℕ) → length ns ≡ suc (wsz A ⊔ wsz B) → length (payload A ns) ≡ wsz A
  payload-len A B ns l = trans (Data.List.Properties.length-take (wsz A) (Data.List.drop 1 ns))
                               (trans (cong (wsz A ⊓_) (trans (Data.List.Properties.length-drop 1 ns) (cong (Data.Nat._∸ 1) l)))
                                      (Data.Nat.Properties.m≤n⇒m⊓n≡m (Data.Nat.Properties.m≤m⊔n (wsz A) (wsz B))))

  payload-len′ : ∀ A B (ns : List ℕ) → length ns ≡ suc (wsz B ⊔ wsz A) → length (payload A ns) ≡ wsz A
  payload-len′ A B ns l = trans (Data.List.Properties.length-take (wsz A) (Data.List.drop 1 ns))
                                (trans (cong (wsz A ⊓_) (trans (Data.List.Properties.length-drop 1 ns) (cong (Data.Nat._∸ 1) l)))
                                       (Data.Nat.Properties.m≤n⇒m⊓n≡m (Data.Nat.Properties.m≤n⊔m (wsz B) (wsz A))))

  payload-⊆ : ∀ A {ns D} → ns ⊆ D → payload A ns ⊆ D
  payload-⊆ A s = ⊆-take (wsz A) (⊆-drop 1 s)

  dispK-ok : ∀ {Ω D E Es A B S} h → KH (ΩL Ω h (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ B ∷ S) D) D (dispK {E} {Es} {A} {B} {S} h (suc h))
  dispK-ok {Ω} {D} {E} {Es} {A} {B} {S} h (v ∥ₙ (tn ∷ o)) σ D′ (ov , ((sT , lt) , oo)) dd =
    run-none σ refl (λ bs S′ w → gc (hd-in lt sT , (ax⊆ , ⊆-tr (proj₂ (proj₂ (proj₂ (proj₂ w)))) dd) , (ah⊆ , ⊆-tr (proj₁ (proj₂ (proj₂ (proj₂ w)))) dd))
                                    (∧-i (tgx bs S′ w) (tgh bs S′ w)) (λ _ → refl) refl refl)
    where
      ax = flatN {E ∷ Es ∣ B ∷ S} (v ∥ₙ (payload B tn ∷ o))
      ah = flatN {E ∷ Es ∣ A ∷ S} (v ∥ₙ (payload A tn ∷ o))
      ax⊆ : ax ⊆ D′
      ax⊆ = ⊆-app (okA-cat ov) (⊆-app (payload-⊆ B sT) (okA-cat oo))
      ah⊆ : ah ⊆ D′
      ah⊆ = ⊆-app (okA-cat ov) (⊆-app (payload-⊆ A sT) (okA-cat oo))
      lx : length ax ≡ shW (E ∷ Es ∣ B ∷ S)
      lx = flat-w {sh = E ∷ Es ∣ B ∷ S} {nm = v ∥ₙ (payload B tn ∷ o)} (okA-sz ov) (payload-len B A tn lt , okA-sz oo)
      lh : length ah ≡ shW (E ∷ Es ∣ A ∷ S)
      lh = flat-w {sh = E ∷ Es ∣ A ∷ S} {nm = v ∥ₙ (payload A tn ∷ o)} (okA-sz ov) (payload-len′ A B tn lt , okA-sz oo)
      tgx : ∀ bs S′ → ΩL Ω h (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ B ∷ S) D bs S′ → _
      tgx bs S′ (_ , _ , (b , eb , lb) , _) = tgt-of bs (suc h) ax eb (trans lx (sym lb))
      tgh : ∀ bs S′ → ΩL Ω h (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ B ∷ S) D bs S′ → _
      tgh bs S′ (_ , (b , eb , lb) , _) = tgt-of bs h ah eb (trans lh (sym lb))

  ----------------------------------------------------------------------
  -- ★★ THE LOOP
  ----------------------------------------------------------------------

  loop-ok : ∀ {Ω Dk D E Es A B S} {cnt : Bool} (nm : Nms (E ∷ Es ∣ A ∷ S)) (c : Codeᴵ (E ∷ Es ∣ A ∷ S) (E ∷ Es ∣ (B ⊕t A) ∷ S)) (ev : CIn c)
            (k : Kont (E ∷ Es ∣ B ∷ S)) σ
          → (IH : ∀ {Ω′ : Wo} {Dk′} nm′ (k′ : Kont (E ∷ Es ∣ (B ⊕t A) ∷ S)) σ′ D′ → OkN D′ nm′ → Dk′ ⊆ D′ → KH Ω′ Dk′ k′
                → Run Ω′ (St.blks σ′) D′ (lowC nm′ c ev k′ σ′))
          → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ) D (lowI nm (loop {cnt = cnt} c) ev k σ)
  loop-ok {Ω} {Dk} {D} {E} {Es} {A} {B} {S} nm c ev k σ IH okn dk kh = run R Ss lnR efin ok
    where
      shA = E ∷ Es ∣ A ∷ S
      shB = E ∷ Es ∣ B ∷ S
      Bl = St.blks σ
      h = length Bl
      σ₁ = proj₂ (reserve σ)
      σ₂ = proj₂ (reserve σ₁)
      x = proj₁ (reserve σ₁)
      hn = proj₁ (freshS nm σ₂)
      σ₃ = proj₂ (freshS nm σ₂)
      Dh = flatN hn ++ D
      zn = sz-freshS nm σ₂ (okA-sz (proj₁ okn)) (okA-sz (proj₂ okn))
      Hb = IH {ΩL Ω h shA shB D} {D} hn (dispK {E} {Es} {A} {B} {S} h (suc h)) σ₃ Dh
              (ok-freshS nm σ₂ Dh (okA-sz (proj₁ okn)) (okA-sz (proj₂ okn)) (⊆-++ˡ (flatN hn)))
              (⊆-pre (flatN hn) ⊆-refl) (dispK-ok {Ω} {D} {E} {Es} {A} {B} {S} h)
      r₄ = lowC hn c ev (dispK {E} {Es} {A} {B} {S} h (suc h)) σ₃
      bh = vblock (flatN hn) (proj₁ r₄)
      σ₄ = fill h bh (proj₂ r₄)
      an = withTop {B = B} hn (replicate (wsz B) 0)
      xn = proj₁ (freshS an σ₄)
      σ₅ = proj₂ (freshS an σ₄)
      Dx = flatN xn ++ D
      zan : SzA (Nms.envN an) × SzA (Nms.opdN an)
      zan = zsz hn (proj₁ zn) (proj₂ zn)
        where
          zsz : ∀ (n : Nms shA) → SzA (Nms.envN n) → SzA (Nms.opdN n) → SzA (Nms.envN (withTop {B = B} n (replicate (wsz B) 0))) × SzA (Nms.opdN (withTop {B = B} n (replicate (wsz B) 0)))
          zsz (e ∥ₙ (a ∷ o)) ze (_ , zo) = ze , (Data.List.Properties.length-replicate (wsz B) , zo)
      Hk = kh xn σ₅ Dx (ok-freshS an σ₄ Dx (proj₁ zan) (proj₂ zan) (⊆-++ˡ (flatN xn))) (⊆-pre (flatN xn) dk)
      r₆ = k xn σ₅
      bx = vblock (flatN xn) (proj₁ r₆)
      Rb = Run.R Hb
      Rk = Run.R Hk
      R = bh ∷ bx ∷ (Rb ++ Rk)
      Ss = D ∷ D ∷ (Run.Ss Hb ++ Run.Ss Hk)
      lnR : length Ss ≡ length R
      lnR = cong (λ n → suc (suc n)) (trans (Data.List.Properties.length-++ (Run.Ss Hb))
              (trans (cong₂ _+_ (Run.ln Hb) (Run.ln Hk)) (sym (Data.List.Properties.length-++ Rb))))
      e₁ : St.blks σ₁ ≡ Bl ++ (ph ∷ [])
      e₁ = res-fr {σ} {Bl} {[]} (fr-0 σ)
      e₂ : St.blks σ₂ ≡ Bl ++ (ph ∷ ph ∷ [])
      e₂ = res-fr {σ₁} {Bl} {ph ∷ []} e₁
      e₃ : St.blks σ₃ ≡ Bl ++ (ph ∷ ph ∷ [])
      e₃ = trans (freshS-blks nm σ₂) e₂
      eb : St.blks (proj₂ r₄) ≡ Bl ++ (ph ∷ ph ∷ Rb)
      eb = fr-then {σ₃} {proj₂ r₄} {Bl} {ph ∷ ph ∷ []} {Rb} e₃ (Run.fr Hb)
      e₄ : St.blks σ₄ ≡ Bl ++ (bh ∷ ph ∷ Rb)
      e₄ = fill-at {proj₂ r₄} {Bl} {ph ∷ ph ∷ Rb} 0 bh h eb (+0 h)
      e₅ : St.blks σ₅ ≡ Bl ++ (bh ∷ ph ∷ Rb)
      e₅ = trans (freshS-blks an σ₄) e₄
      ek : St.blks (proj₂ r₆) ≡ Bl ++ (bh ∷ ph ∷ (Rb ++ Rk))
      ek = fr-then {σ₅} {proj₂ r₆} {Bl} {bh ∷ ph ∷ Rb} {Rk} e₅ (Run.fr Hk)
      efin : St.blks (fill x bx (proj₂ r₆)) ≡ Bl ++ R
      efin = fill-at {proj₂ r₆} {Bl} {bh ∷ ph ∷ (Rb ++ Rk)} 1 bx x ek (len-fr {σ₁} {Bl} {ph ∷ []} e₁)
      lx : x ≡ suc h
      lx = trans (len-fr {σ₁} {Bl} {ph ∷ []} e₁) (+1 h)
      ok : ∀ bs S′ → Ω bs S′ → AgB bs h R → AgS S′ h Ss → GoodC bs S′ D (jmp h (flatN nm)) × GoodR bs S′ R Ss
      ok bs S′ wΩ (ebh , ebx , aR) (sh , sx , sR) =
        gc (flat-ok okn , sc-of {S = S′} sh) (tgt-of bs h (flatN nm) ebh (sym (len-freshS nm σ₂))) (λ _ → refl) refl refl
        , ((uq-h , proj₁ Gb) ∷ (uq-x , proj₁ Gk) ∷ goodR-++ (proj₂ Gb) (proj₂ Gk))
        where
          uq-h : uniqB (flatN hn) ≡ true
          uq-h = subst (λ z → uniqB z ≡ true) (sym (flat-freshS nm σ₂)) (uniq-freshV (length (flatN nm)) (St.fresh σ₂))
          uq-x : uniqB (flatN xn) ≡ true
          uq-x = subst (λ z → uniqB z ≡ true) (sym (flat-freshS an σ₄)) (uniq-freshV (length (flatN an)) (St.fresh σ₄))
          wL : ΩL Ω h shA shB D bs S′
          wL = wΩ , (bh , ebh , trans (len-freshS nm σ₂) (flat-w (okA-sz (proj₁ okn)) (okA-sz (proj₂ okn))))
                  , (bx , ebx , flat-w (proj₁ (sz-freshS an σ₄ (proj₁ zan) (proj₂ zan))) (proj₂ (sz-freshS an σ₄ (proj₁ zan) (proj₂ zan))))
                  , sc-of {S = S′} sh , sc-of {S = S′} sx
          Gb = Run.ok Hb bs S′ wL
                 (agB-sub (bh ∷ bx ∷ []) Rb Rk (ebh , ebx , aR) refl (len-fr {σ₃} {Bl} {ph ∷ ph ∷ []} e₃))
                 (agS-sub (D ∷ D ∷ []) (Run.Ss Hb) (Run.Ss Hk) (sh , sx , sR) refl (len-fr {σ₃} {Bl} {ph ∷ ph ∷ []} e₃))
          Gk = Run.ok Hk bs S′ wΩ
                 (agB-sub (bh ∷ bx ∷ Rb) Rk [] (ebh , ebx , aR) (cong (λ z → bh ∷ bx ∷ (Rb ++ z)) (sym (Data.List.Properties.++-identityʳ Rk)))
                    (len-fr {σ₅} {Bl} {bh ∷ ph ∷ Rb} e₅))
                 (agS-sub (D ∷ D ∷ Run.Ss Hb) (Run.Ss Hk) [] (sh , sx , sR) (cong (λ z → D ∷ D ∷ (Run.Ss Hb ++ z)) (sym (Data.List.Properties.++-identityʳ (Run.Ss Hk))))
                    (trans (len-fr {σ₅} {Bl} {bh ∷ ph ∷ Rb} e₅) (cong (λ n → h + suc (suc n)) (sym (Run.ln Hb)))))

------------------------------------------------------------------------
-- § Case
--
-- (was `VShLCase`) — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ A CASE KEEPS `VCode.Shape.Lowering (§ Invariant)`'s RUN INVARIANT (`case-ok`, `ecase-ok`),
-- given its arms' code does (the mutual induction's hypotheses). Each arm
-- is a block of no parameters, scoped by the names at the branch
-- (`arms-ok`: `Ss = D ∷ D ∷ …`); the branch reads the tag word.
------------------------------------------------------------------------

module Cs (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty
  open Lp U ncty ldConst VP mr using (payload-len; payload-len′; payload-⊆)
  open Mu U ncty ldConst VP mr using (arms-ok)
  open In U using (CIn)

  ----------------------------------------------------------------------
  -- ★★ the operand's case, the environment's
  ----------------------------------------------------------------------

  case-ok : ∀ {Ω Dk D Es A B S T} (nm : Nms (Es ∣ (A ⊕t B) ∷ S)) (c₁ : Codeᴵ (Es ∣ A ∷ S) T) (c₂ : Codeᴵ (Es ∣ B ∷ S) T) e₁ e₂ (k : Kont T) σ
          → (∀ nm′ σ′ D′ → OkN D′ nm′ → Dk ⊆ D′ → Run Ω (St.blks σ′) D′ (lowC nm′ c₁ e₁ k σ′))
          → (∀ nm′ σ′ D′ → OkN D′ nm′ → Dk ⊆ D′ → Run Ω (St.blks σ′) D′ (lowC nm′ c₂ e₂ k σ′))
          → OkN D nm → Dk ⊆ D → Run Ω (St.blks σ) D (lowC nm (case c₁ c₂) (e₁ , e₂) k σ)
  case-ok {Ω} {Dk} {D} {Es} {A} {B} {S} (v ∥ₙ (ab ∷ o)) c₁ c₂ e₁ e₂ k σ IH₁ IH₂ (ov , ((sab , lab) , oo)) dk =
    arms-ok (hd ab) (λ σ′ → lowC (v ∥ₙ (payload A ab ∷ o)) c₁ e₁ k σ′) (λ σ′ → lowC (v ∥ₙ (payload B ab ∷ o)) c₂ e₂ k σ′) σ (hd-in lab sab)
      (λ σ′ → IH₁ (v ∥ₙ (payload A ab ∷ o)) σ′ D (ov , ((payload-⊆ A sab , payload-len A B ab lab) , oo)) dk)
      (λ σ′ → IH₂ (v ∥ₙ (payload B ab ∷ o)) σ′ D (ov , ((payload-⊆ B sab , payload-len′ B A ab lab) , oo)) dk)

  ecase-ok : ∀ {Ω Dk D E₁ E₂ Es S T} (nm : Nms ((E₁ ⊕t E₂) ∷ Es ∣ S)) (c₁ : Codeᴵ (E₁ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T)
             (c₂ : Codeᴵ (E₂ ∷ (E₁ ⊕t E₂) ∷ Es ∣ S) T) e₁ e₂ (k : Kont T) σ
           → (∀ nm′ σ′ D′ → OkN D′ nm′ → Dk ⊆ D′ → Run Ω (St.blks σ′) D′ (lowC nm′ c₁ e₁ k σ′))
           → (∀ nm′ σ′ D′ → OkN D′ nm′ → Dk ⊆ D′ → Run Ω (St.blks σ′) D′ (lowC nm′ c₂ e₂ k σ′))
           → OkN D nm → Dk ⊆ D → Run Ω (St.blks σ) D (lowC nm (ecase c₁ c₂) (e₁ , e₂) k σ)
  ecase-ok {Ω} {Dk} {D} {E₁} {E₂} ((e ∷ v) ∥ₙ o) c₁ c₂ e₁ e₂ k σ IH₁ IH₂ (((se , le) , ov) , oo) dk =
    arms-ok (hd e) (λ σ′ → lowC ((payload E₁ e ∷ e ∷ v) ∥ₙ o) c₁ e₁ k σ′) (λ σ′ → lowC ((payload E₂ e ∷ e ∷ v) ∥ₙ o) c₂ e₂ k σ′) σ (hd-in le se)
      (λ σ′ → IH₁ ((payload E₁ e ∷ e ∷ v) ∥ₙ o) σ′ D (((payload-⊆ E₁ se , payload-len E₁ E₂ e le) , ((se , le) , ov)) , oo) dk)
      (λ σ′ → IH₂ ((payload E₂ e ∷ e ∷ v) ∥ₙ o) σ′ D (((payload-⊆ E₂ se , payload-len′ E₂ E₁ e le) , ((se , le) , ov)) , oo) dk)

------------------------------------------------------------------------
-- § Call
--
-- (was `VShLCall`) — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★ CALLS, A CELL'S CODE WORDS, A LIST'S COPY KEEP `VCode.Shape.Lowering (§ Invariant)`'s RUN
-- INVARIANT: `callK-ok` (fresh result names, the call, the rest on them),
-- then each instruction (`call-ok` over `CallH`: a direct call of block
-- `idx p`, of its key's widths, passes the check — `VShProg.callOK-at`
-- with `VCode.Shape.BlockFunction.callee-all`; `icall-ok`, `icallω-ok`, `iobs-ok`, `ccopy-ok`,
-- `ncopy-ok`, `cfree-ok`, `nfree-ok`, `lcopy-ok`).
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

  icall-ok : ∀ {Ω Dk D Es g A B S} ev (nm : Nms (Es ∣ (Fn once g A B ⊗t A) ∷ S)) (k : Kont (Es ∣ B ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm icall ev k σ₀)
  icall-ok {B = B} ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd a) 4 a) (wsz B) _ σ₀ (λ rs lr → ⊆-∷ (hd-in la sa) sa , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (ov , ((sa , la) , oo)) dk)

  icallω-ok : ∀ {Ω Dk D Es g A B S} ev (nm : Nms (Fn many g A B ∷ Es ∣ A ∷ S)) (k : Kont (Fn many g A B ∷ Es ∣ B ∷ S)) σ₀
            → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm icallω ev k σ₀)
  icallω-ok {B = B} ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd e) 1 (e ++ a)) (wsz B) _ σ₀ (λ rs lr → ⊆-∷ (hd-in le se) (⊆-app se sa) , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)

  iobs-ok : ∀ {Ω Dk D Γ} (ds : Defs Γ) {Es F S} ev (nm : Nms (Es ∣ Nu F ∷ S)) (k : Kont (Es ∣ LF∙ F (Nu F) ∷ S)) σ₀
          → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm (iobs ds) ev k σ₀)
  iobs-ok ds {F = F} ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd a) 1 a) (wsz (LF∙ F (Nu F))) _ σ₀ (λ rs lr → ⊆-∷ (hd-in la sa) sa , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (ov , ((sa , la) , oo)) dk)

  ccopy-ok : ∀ {Ω Dk D Es κ g A B S} ev (nm : Nms (Fn κ g A B ∷ Es ∣ One ∷ S)) (k : Kont (Fn κ g A B ∷ Es ∣ Fn κ g A B ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm ccopy ev k σ₀)
  ccopy-ok ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd e) 2 e) 1 _ σ₀ (λ rs lr → ⊆-∷ (hd-in le se) se , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)

  ncopy-ok : ∀ {Ω Dk D Es F S} ev (nm : Nms (Nu F ∷ Es ∣ One ∷ S)) (k : Kont (Nu F ∷ Es ∣ Nu F ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm ncopy ev k σ₀)
  ncopy-ok ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    callK-ok (vcallc (hd e) 2 e) 1 _ σ₀ (λ rs lr → ⊆-∷ (hd-in le se) se , (λ _ → refl) , refl) (λ _ → refl) ⊆-refl
      (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)

  -- a cell freed through its code word 3: nothing defined
  free-ok : ∀ {Ω Dk D Es X S} (v : All (λ _ → Nm) Es) a (o : All (λ _ → Nm) S) (k : Kont (Es ∣ One ∷ S)) σ₀
          → OkA D v → OkW D X a → wsz X ≡ 1 → OkA D o → Dk ⊆ D → KH Ω Dk k
          → Run Ω (St.blks σ₀) D (pre (vcallc (hd a) 3 a [] ∷ []) (k (v ∥ₙ ([] ∷ o)) σ₀))
  free-ok v a o k σ₀ ov (sa , la) w1 oo dk kh =
    run-pre (vcallc (hd a) 3 a [] ∷ []) (k (v ∥ₙ ([] ∷ o)) σ₀) ((⊆-∷ (hd-in (trans la w1) sa) sa , (λ _ → refl) , refl) , tt)
      (kh (v ∥ₙ ([] ∷ o)) σ₀ _ (ov , ((⊆-[] , refl) , oo)) dk)

  cfree-ok : ∀ {Ω Dk D Es κ g A B S} ev (nm : Nms (Es ∣ Fn κ g A B ∷ S)) (k : Kont (Es ∣ One ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm cfree ev k σ₀)
  cfree-ok {κ = κ} {g} {A} {B} ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , (oa , oo)) dk kh = free-ok {X = Fn κ g A B} v a o k σ₀ ov oa refl oo dk kh

  nfree-ok : ∀ {Ω Dk D Es F S} ev (nm : Nms (Es ∣ Nu F ∷ S)) (k : Kont (Es ∣ One ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm nfree ev k σ₀)
  nfree-ok {F = F} ev nm@(v ∥ₙ (a ∷ o)) k σ₀ (ov , (oa , oo)) dk kh = free-ok {X = Nu F} v a o k σ₀ ov oa refl oo dk kh

  ----------------------------------------------------------------------
  -- ★★ a list's copy (`LoopL`: the null-nil layout, a payload word or more)
  ----------------------------------------------------------------------

  lcopy-ok : ∀ {Ω Dk D Es F S} (l : LoopL F) ev (nm : Nms (μt F ∷ Es ∣ One ∷ S)) (k : Kont (μt F ∷ Es ∣ μt F ∷ S)) σ₀
           → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ₀) D (lowI nm (lcopy l) ev k σ₀)
  lcopy-ok {F = F} l-list ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    copyN-ok (hd e) (wsz (LF∙ F (μt F))) 1 (λ rs → k (withTop nm rs)) σ₀ refl (hd-in le se) ⊆-refl (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)
  lcopy-ok {F = F} l-nat ev nm@((e ∷ v) ∥ₙ (a ∷ o)) k σ₀ (((se , le) , ov) , ((sa , la) , oo)) dk kh =
    copyN-ok (hd e) (wsz (LF∙ F (μt F))) 0 (λ rs → k (withTop nm rs)) σ₀ refl (hd-in le se) ⊆-refl (kn-top nm k kh (((se , le) , ov) , ((sa , la) , oo)) dk)

------------------------------------------------------------------------
-- § All
--
-- (was `VShLow`) — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★★ THE LOWERING KEEPS `VCode.Shape.Lowering (§ Invariant)`'s RUN INVARIANT (`lowI-ok`, `lowC-ok`,
-- one mutual induction over the image code): at names in scope of their
-- types' widths (`OkN`), a continuation that does (`KH`), every code a
-- cell-free image code lowers to (`NoCellC`: a trampoline's cell part is
-- never in a block) is scoped, its targets of their arities, its calls
-- checked under `CallH`, its vops passing, its returns of `mr`'s width, and so
-- is every block it adds. The plumbing is names only; the rest is the
-- `VShL*` lemmas'.
------------------------------------------------------------------------

module Lw (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open K U ncty ldConst VP mr
  open Lowering U ncty
  open In U using (IIn; CIn)
  open Pr U ncty ldConst VP mr using (muOut-ok; xchgL-ok; prim-ok)
  open Lp U ncty ldConst VP mr using (loop-ok)
  open Cs U ncty ldConst VP mr using (case-ok; ecase-ok)
  open Cl U ncty ldConst VP mr using (kn-top; callK-ok; call-ok; icall-ok; icallω-ok; iobs-ok; ccopy-ok; ncopy-ok; cfree-ok; nfree-ok; lcopy-ok)

  -- an entry's names, found
  okA-lookup : ∀ {D xs T} {ns : All (λ _ → Nm) xs} → OkA D ns → (q : T ∈ xs) → OkW D T (Data.List.Relation.Unary.All.lookup ns q)
  okA-lookup {ns = n ∷ ns} (o , os) (here refl) = o
  okA-lookup {ns = n ∷ ns} (o , os) (there q)   = okA-lookup os q

  len-cat : ∀ (a b : List ℕ) {m n} → length a ≡ m → length b ≡ n → length (a ++ b) ≡ m + n
  len-cat a b la lb = trans (Data.List.Properties.length-++ a) (cong₂ _+_ la lb)

  ----------------------------------------------------------------------
  -- ★★ THE MUTUAL INDUCTION
  ----------------------------------------------------------------------

  lowI-ok : ∀ {Ω Dk D sh sh′} (i : Insᴵ sh sh′) (nm : Nms sh) (ev : IIn i) (k : Kont sh′) σ
          → NoCellI i → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ) D (lowI nm i ev k σ)
  lowC-ok : ∀ {Ω Dk D sh T} (c : Codeᴵ sh T) (nm : Nms sh) (ev : CIn c) (k : Kont T) σ
          → NoCellC c → OkN D nm → Dk ⊆ D → KH Ω Dk k → Run Ω (St.blks σ) D (lowC nm c ev k σ)
  -- (plan 0.159 arm 3, foldl) the accumulator site, by the lowering's views: the default, else one call of the entry
  lowSV-ok : ∀ {Ω Dk D sh sh′ T} (i : Insᴵ sh sh′) (c : Codeᴵ sh′ T) (nm : Nms sh) (ei : IIn i) (ec : CIn c) (k : Kont T) σ
           → NoCellI i → NoCellC c → OkN D nm → Dk ⊆ D → KH Ω Dk k → (v : UpV i) → Run Ω (St.blks σ) D (lowSV nm i c ei ec k σ v)
  siteAV-ok : ∀ {Ω Dk D Es A B S T} (c : Codeᴵ (Es ∣ A ∷ B ∷ S) T) (nm : Nms (Es ∣ (A ⊗t B) ∷ S)) (ec : CIn c) (k : Kont T) σ
            → NoCellC c → OkN D nm → Dk ⊆ D → KH Ω Dk k → ∀ {d} → Run Ω (St.blks σ) D d → (v : CaV c)
            → Run Ω (St.blks σ) D (siteAV nm c ec k σ d v)
  siteBV-ok : ∀ {Ω Dk D Es B S T σ′} (κ : Key σ′) (κ∈ : (σ′ , κ) ∈ allK U) (c : Codeᴵ (BSig.top σ′ ⊳ Es ∣ BSig.cod σ′ ∷ B ∷ S) T)
              (nm : Nms (BSig.top σ′ ⊳ Es ∣ (BSig.dom σ′ ⊗t B) ∷ S)) (ec : CIn c) (k : Kont T) σ
            → NoCellC c → OkN D nm → Dk ⊆ D → KH Ω Dk k → ∀ {d} → Run Ω (St.blks σ) D d → (v : SgV σ′)
            → Run Ω (St.blks σ) D (siteBV nm κ κ∈ c ec k σ d v)
  siteCV-ok : ∀ {Ω Dk D E Es X C B S T} (κ : Key (bsig (just E) X C)) (κ∈ : (_ , κ) ∈ allK U) (c : Codeᴵ (E ∷ Es ∣ C ∷ B ∷ S) T)
              (nm : Nms (E ∷ Es ∣ (X ⊗t B) ∷ S)) (ec : CIn c) (k : Kont T) σ
            → NoCellC c → OkN D nm → Dk ⊆ D → KH Ω Dk k → ∀ {d} → Run Ω (St.blks σ) D d → (v : PoV c)
            → Run Ω (St.blks σ) D (siteCV nm (topE nm) κ (idx κ∈) c ec k σ d v)
  siteK-ok : ∀ {Ω Dk D E Es X g B R S T} (κ : Key (bsig (just E) X (Fn many g B R))) (κ∈ : (_ , κ) ∈ allK U) (c : Codeᴵ (E ∷ Es ∣ R ∷ S) T)
             (nm : Nms (E ∷ Es ∣ (X ⊗t B) ∷ S)) (ec : CIn c) (k : Kont T) σ
           → NoCellC c → OkN D nm → Dk ⊆ D → KH Ω Dk k → ∀ m → accFn (idx κ∈) κ ≡ m → ∀ {d} → Run Ω (St.blks σ) D d
           → Run Ω (St.blks σ) D (siteK nm (topE nm) (idx κ∈) c ec k σ m d)

  -- plumbing
  lowI-ok {D = D} (unpair {A = A} {B}) (v ∥ₙ (ab ∷ o)) ev k σ nc (ov , ((sab , lab) , oo)) dk kh =
    kh _ σ D (ov , ((⊆-take (wsz A) sab , len-take (wsz A) (wsz B) ab lab) , ((⊆-drop (wsz A) sab , len-drop (wsz A) (wsz B) ab lab) , oo))) dk
  lowI-ok {D = D} pair (v ∥ₙ (a ∷ b ∷ o)) ev k σ nc (ov , ((sa , la) , ((sb , lb) , oo))) dk kh =
    kh _ σ D (ov , ((⊆-app sa sb , len-cat a b la lb) , oo)) dk
  lowI-ok {D = D} swap (v ∥ₙ (a ∷ b ∷ o)) ev k σ nc (ov , (oa , (ob , oo))) dk kh = kh _ σ D (ov , (ob , (oa , oo))) dk
  lowI-ok {D = D} unit (v ∥ₙ o) ev k σ nc (ov , oo) dk kh = kh _ σ D (ov , ((⊆-[] , refl) , oo)) dk
  lowI-ok {D = D} untag (v ∥ₙ (a ∷ o)) ev k σ nc (ov , (oa , oo)) dk kh = kh _ σ D (ov , (oa , oo)) dk
  lowI-ok {D = D} untag₁ (v ∥ₙ (a ∷ o)) ev k σ nc (ov , (oa , oo)) dk kh = kh _ σ D (ov , (oa , oo)) dk
  lowI-ok {D = D} tag₁ (v ∥ₙ (a ∷ o)) ev k σ nc (ov , (oa , oo)) dk kh = kh _ σ D (ov , (oa , oo)) dk
  lowI-ok {D = D} oncify (v ∥ₙ (a ∷ o)) ev k σ nc (ov , (oa , oo)) dk kh = kh _ σ D (ov , (oa , oo)) dk
  lowI-ok {D = D} (elend {X = X} {A}) ((e ∷ v) ∥ₙ (xa ∷ o)) ev k σ nc (((se , le) , ov) , ((sxa , lxa) , oo)) dk kh =
    kh _ σ D ((((⊆-app se (⊆-take (wsz X) sxa) , len-cat e (Data.List.take (wsz X) xa) le (len-take (wsz X) (wsz A) xa lxa)) , ((se , le) , ov)))
             , ((⊆-drop (wsz X) sxa , len-drop (wsz X) (wsz A) xa lxa) , oo)) dk
  lowI-ok {D = D} (eunlend {E = E} {X = X}) ((ex ∷ e ∷ v) ∥ₙ (b ∷ o)) ev k σ nc (((sex , lex) , (oe , ov)) , ((sb , lb) , oo)) dk kh =
    kh _ σ D ((oe , ov) , ((⊆-app (⊆-drop (wsz E) sex) sb , len-cat (Data.List.drop (wsz E) ex) b (len-drop (wsz E) (wsz X) ex lex) lb) , oo)) dk
  lowI-ok {D = D} elift (v ∥ₙ o) ev k σ nc (ov , oo) dk kh = kh _ σ D (((⊆-[] , refl) , ov) , oo) dk
  lowI-ok {D = D} (efst {E₁ = E₁} {E₂}) ((e ∷ v) ∥ₙ o) ev k σ nc (((se , le) , ov) , oo) dk kh =
    kh _ σ D (((⊆-take (wsz E₁) se , len-take (wsz E₁) (wsz E₂) e le) , ((se , le) , ov)) , oo) dk
  lowI-ok {D = D} (esnd {E₁ = E₁} {E₂}) ((e ∷ v) ∥ₙ o) ev k σ nc (((se , le) , ov) , oo) dk kh =
    kh _ σ D (((⊆-drop (wsz E₁) se , len-drop (wsz E₁) (wsz E₂) e le) , ((se , le) , ov)) , oo) dk
  lowI-ok {D = D} eapp ((e ∷ v) ∥ₙ o) ev k σ nc ((oe , ov) , oo) dk kh = kh _ σ D ((oe , (oe , ov)) , oo) dk
  lowI-ok {D = D} epop ((e ∷ v) ∥ₙ o) ev k σ nc ((oe , ov) , oo) dk kh = kh _ σ D (ov , oo) dk
  lowI-ok {D = D} eword ((e ∷ v) ∥ₙ (u ∷ o)) ev k σ nc ((oe , ov) , (ou , oo)) dk kh = kh _ σ D ((oe , ov) , (oe , oo)) dk
  lowI-ok {D = D} (epair {E = E} {Y} p q) ((x ∷ v) ∥ₙ o) ev k σ nc (((sx , lx) , ov) , oo) dk kh =
    kh _ σ D (((⊆-app sx (⊆-drop (wsz Y) (proj₁ ol)) , len-cat x (Data.List.drop (wsz Y) (Data.List.Relation.Unary.All.lookup v q)) lx (len-drop (wsz Y) (wsz E) (Data.List.Relation.Unary.All.lookup v q) (proj₂ ol))) , ((sx , lx) , ov)) , oo) dk
    where ol = okA-lookup ov q
  -- a prim
  lowI-ok {D = D} (prim ds g) nm@(v ∥ₙ (a ∷ o)) ev k σ nc ok@(ov , (oa , oo)) dk kh =
    prim-ok ds g ev a (λ r → k (v ∥ₙ (r ∷ o))) σ oa ⊆-refl (kn-top nm k kh ok dk)
  -- a node's layer read
  lowI-ok {D = D} (eout {F = F}) ((e ∷ v) ∥ₙ o) ev k σ nc (((se , le) , ov) , oo) dk kh =
    muOut-ok (muLay F) (wsz (LF∙ F (μt F))) false (hd e) (λ r → k ((r ∷ e ∷ v) ∥ₙ o)) σ (hd-in le se) ⊆-refl
      (λ r σ′ D′ lr sr dd → kh ((r ∷ e ∷ v) ∥ₙ o) σ′ D′ (((sr , lr) , okA-wk {xs = μt F ∷ _} {ns = e ∷ v} dd ((se , le) , ov)) , okA-wk dd oo) (⊆-tr dk dd))
  lowI-ok {D = D} (eoutq {F = F}) ((e ∷ v) ∥ₙ o) ev k σ nc (((se , le) , ov) , oo) dk kh =
    muOut-ok (muLay F) (wsz (LF∙ F (μt F))) false (hd e) (λ r → k ((r ∷ e ∷ v) ∥ₙ o)) σ (hd-in le se) ⊆-refl
      (λ r σ′ D′ lr sr dd → kh ((r ∷ e ∷ v) ∥ₙ o) σ′ D′ (((sr , lr) , okA-wk {xs = μt F ∷ _} {ns = e ∷ v} dd ((se , le) , ov)) , okA-wk dd oo) (⊆-tr dk dd))
  -- the exchange
  lowI-ok {D = D} (xchg {F = F} refl) (v ∥ₙ (p ∷ l ∷ o)) ev k σ nc (ov , ((sp , lp) , ((sl , ll) , oo))) dk kh =
    xchgL-ok F p l (λ p′ old σ′ → k (v ∥ₙ (p′ ∷ old ∷ o)) σ′) σ lp sp ll sl ⊆-refl
      (λ p′ r σ′ D′ lp′ lr sp′ sr dd → kh (v ∥ₙ (p′ ∷ r ∷ o)) σ′ D′ (okA-wk dd ov , ((sp′ , lp′) , ((sr , lr) , okA-wk dd oo))) (⊆-tr dk dd))
  -- calls, a cell's code words, a list's copy
  lowI-ok (call κ) nm ev k σ nc ok dk kh = call-ok κ ev nm k σ ok dk kh
  lowI-ok icall nm ev k σ nc ok dk kh = icall-ok ev nm k σ ok dk kh
  lowI-ok icallω nm ev k σ nc ok dk kh = icallω-ok ev nm k σ ok dk kh
  lowI-ok (iobs ds) nm ev k σ nc ok dk kh = iobs-ok ds ev nm k σ ok dk kh
  lowI-ok ccopy nm ev k σ nc ok dk kh = ccopy-ok ev nm k σ ok dk kh
  lowI-ok ncopy nm ev k σ nc ok dk kh = ncopy-ok ev nm k σ ok dk kh
  lowI-ok cfree nm ev k σ nc ok dk kh = cfree-ok ev nm k σ ok dk kh
  lowI-ok nfree nm ev k σ nc ok dk kh = nfree-ok ev nm k σ ok dk kh
  lowI-ok (lcopy l) nm ev k σ nc ok dk kh = lcopy-ok l ev nm k σ ok dk kh
  -- the loop
  lowI-ok (loop {cnt = cnt} c) nm ev k σ nc ok dk kh =
    loop-ok {cnt = cnt} nm c ev k σ (λ nm′ k′ σ′ D′ ok′ dk′ kh′ → lowC-ok c nm′ ev k′ σ′ nc ok′ dk′ kh′) ok dk kh
  -- `stuck` lowers to `leave`; a trampoline's cell part is not here
  lowI-ok stuck nm ev k σ nc ok dk kh = run-leave σ
  lowI-ok open1 nm ev k σ () ok dk kh
  lowI-ok openω nm ev k σ () ok dk kh
  lowI-ok nopen nm ev k σ () ok dk kh
  lowI-ok copen nm ev k σ () ok dk kh
  lowI-ok reclose nm ev k σ () ok dk kh
  lowI-ok fopen nm ev k σ () ok dk kh

  lowC-ok {D = D} end nm ev k σ nc ok dk kh = kh nm σ D ok dk
  lowC-ok halted nm ev k σ () ok dk kh
  lowC-ok (i ⨾ c) nm (ei , ec) k σ (ni , nc) ok dk kh = lowSV-ok i c nm ei ec k σ ni nc ok dk kh (upV i)
  lowC-ok (case c₁ c₂) nm (e₁ , e₂) k σ (n₁ , n₂) ok dk kh =
    case-ok nm c₁ c₂ e₁ e₂ k σ (λ nm′ σ′ D′ ok′ dk′ → lowC-ok c₁ nm′ e₁ k σ′ n₁ ok′ dk′ kh)
                               (λ nm′ σ′ D′ ok′ dk′ → lowC-ok c₂ nm′ e₂ k σ′ n₂ ok′ dk′ kh) ok dk
  lowC-ok (ecase c₁ c₂) nm (e₁ , e₂) k σ (n₁ , n₂) ok dk kh =
    ecase-ok nm c₁ c₂ e₁ e₂ k σ (λ nm′ σ′ D′ ok′ dk′ → lowC-ok c₁ nm′ e₁ k σ′ n₁ ok′ dk′ kh)
                                (λ nm′ σ′ D′ ok′ dk′ → lowC-ok c₂ nm′ e₂ k σ′ n₂ ok′ dk′ kh) ok dk

  lowSV-ok _ c nm e₀ ec k σ ni nc ok dk kh up-u =
    siteAV-ok c nm ec k σ nc ok dk kh
      (lowI-ok unpair nm e₀ (λ nm′ σ′ → lowC nm′ c ec k σ′) σ ni ok dk (λ nT σ′ D′ ok′ dk′ → lowC-ok c nT ec k σ′ nc ok′ dk′ kh)) (caV c)
  lowSV-ok i c nm ei ec k σ ni nc ok dk kh up-o =
    lowI-ok i nm ei (λ nm′ σ′ → lowC nm′ c ec k σ′) σ ni ok dk (λ nT σ′ D′ ok′ dk′ → lowC-ok c nT ec k σ′ nc ok′ dk′ kh)

  siteAV-ok _ nm ec k σ nc ok dk kh rd (ca-k {σ = s} κ c) = siteBV-ok κ (proj₁ ec) c nm (proj₂ ec) k σ (proj₂ nc) ok dk kh rd (sgV s)
  siteAV-ok c nm ec k σ nc ok dk kh rd ca-o               = rd

  siteBV-ok κ κ∈ c nm ec k σ nc ok dk kh rd (sg-j E X C) = siteCV-ok κ κ∈ c nm ec k σ nc ok dk kh rd (poV c)
  siteBV-ok κ κ∈ c nm ec k σ nc ok dk kh rd sg-o         = rd

  siteCV-ok κ κ∈ _ nm ec k σ nc ok dk kh rd (po-k c) =
    siteK-ok κ κ∈ c nm (proj₂ (proj₂ (proj₂ ec))) k σ (proj₂ (proj₂ (proj₂ nc))) ok dk kh (accFn (idx κ∈) κ) refl rd
  siteCV-ok κ κ∈ c nm ec k σ nc ok dk kh rd po-o   = rd

  siteK-ok {Ω} {Dk} {D} {E} {Es} {X} {g} {B} {R} κ κ∈ c nm@((e ∷ v) ∥ₙ (a ∷ o)) ec k σ nc ok@(((se , le) , ov) , ((sa , la) , oo)) dk kh
           (just h) q rd =
    callK-ok (vcall (nameA (idx κ∈)) (e ++ a)) (wsz R) _ σ
      (λ rs lr → ⊆-app se sa , (λ ch → CH.CallHR.acc ch κ∈ q (e ++ a) rs (trans (Data.List.Properties.length-++ e) (cong₂ _+_ le la)) lr) , refl)
      (λ _ → refl) ⊆-refl
      (kn-top nm (λ nm′ σ′ → lowC nm′ c ec k σ′) (λ nT σ′ D′ ok′ dk′ → lowC-ok c nT ec k σ′ nc ok′ dk′ kh) ok dk)
  siteK-ok κ κ∈ c ((e ∷ v) ∥ₙ (a ∷ o)) ec k σ nc ok dk kh nothing q rd = rd

------------------------------------------------------------------------
-- § Obligations
--
-- (was `VShLTop`) — plan 0.159, D743 item 4 (the lowering's Shape):
-- ★★★ THE FOUR OBLIGATIONS of wave 4's shape report, over an ABSTRACT
-- universe `U` and program `VP` (D700):
--   (O1) `lowSh`  : every key's image-code function has `Shape`, given
--                   `CallH` (the direct calls' check);
--   (O2) `lowRet` : its returns are its key's result words (no `CallH`:
--                   no circularity, `CallH` is built from `lowRet`);
--   (O3) `mainSh` : main's `Shape` (given `CallH`), main a variable code;
--   (O4) `mainRet`: main returns nothing.
-- A function the builder made from no blocks (`fun-ok`): its blocks are
-- the run's region, scoped at the run's ghost scopes (`lookupS Ss`), so
-- `closed-of` gives `Closed`; the rest is each check, entry and blocks.
-- A trampoline key's code starts with its cell part: `leave` (`blk-run`).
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

  -- a region's block at a label: good at the label's ghost scope
  goodR-at : ∀ {bs S R Ss} → GoodR bs S R Ss → ∀ l {b} → blockAt R l ≡ just b → GoodB bs S (lookupS Ss l) b
  goodR-at (g ∷ r) zero    refl = g
  goodR-at (g ∷ r) (suc l) e    = goodR-at r l e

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

module Tp (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (VP : List (VFun ℕ)) (mr : Maybe ℕ) where
  open L U ncty ldConst VP mr
  open Rt U ncty ldConst VP mr using (goodR-at; goodR-all; run-good; fun-ret; kret-ok)
  open Lowering U ncty
  open Once.LinCore.VCode.Check.FromShape.Sh fmt {FSm} ldConst VP using (Shape)

  -- ★★ a function the builder made, from no blocks: its shape (under `CallH`), its returns
  fun-ok : ∀ w x ps (r : VCode ℕ × St) → Run (λ _ _ → ⊤) [] ps r → (CallH → Shape (mkFunW w x ps r)) × retF mr (mkFunW w x ps r) ≡ true
  fun-ok w x ps r h =
    (λ ch → closed-of (mkFunW w x ps r) S bsc (GoodC.sc GC) , uq , tg , ∧-i (GoodC.cl GC ch) (goodR-all _ (λ g → GoodC.cl (proj₂ g) ch) gR) , ai)
    , fun-ret w x ps r h
    where
      bs = St.blks (proj₂ r)
      S = lookupS (Run.Ss h)
      GC = proj₁ (run-good h)
      gR = proj₂ (run-good h)
      bsc : BlocksSc S bs
      bsc l e = GoodC.sc (proj₂ (goodR-at gR l e))
      uq = goodR-all (λ b → uniqB (VBlock.params b)) proj₁ gR
      tg = ∧-i (GoodC.tg GC) (goodR-all (λ b → codeT bs (VBlock.body b)) (λ g → GoodC.tg (proj₂ g)) gR)
      ai = ∧-i (GoodC.op GC) (goodR-all _ (λ g → GoodC.op (proj₂ g)) gR)

  -- main's end: the leave
  kleave-ok : ∀ {T} → KH (λ _ _ → ⊤) [] (λ (_ : Nms T) σ → leave , σ)
  kleave-ok nT σ D _ _ = run-leave σ

  open Lw U ncty ldConst VP mr using (lowC-ok)

  -- ★ a key's code at its block's names: a trampoline's cell part `leave`, every other cell-free
  blk-run : ∀ {σ} (κ : Key σ) (ev : In.CIn U (blockᴵ κ)) nm σ₀ D → mr ≡ just (wsz (BSig.cod σ)) → OkN D nm
          → Run (λ _ _ → ⊤) (St.blks σ₀) D (lowC nm (blockᴵ κ) ev (λ nT σ → ret (topO nT) , σ) σ₀)
  blk-run κ@(kbody1 _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kbodyω _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kfold _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kbfold _ _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kobs _ _ _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kcopy _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run κ@(kfree _) ev nm σ₀ D eq ok = lowC-ok (blockᴵ κ) nm ev _ σ₀ (block-nc κ tt) ok ⊆-[] (kret-ok eq)
  blk-run (ktr1 _ _ _) ev nm σ₀ D eq ok = run-leave σ₀
  blk-run (ktrω _ _ _) ev nm σ₀ D eq ok = run-leave σ₀
  blk-run (ktro _ _ _) ev nm σ₀ D eq ok = run-leave σ₀
  blk-run (ktrc _ _) ev nm σ₀ D eq ok = run-leave σ₀
  blk-run (ktrf _ _) ev nm σ₀ D eq ok = run-leave σ₀

  -- ★★ a key's block function
  block-ok : ∀ {σ} j (κ : Key σ) e → mr ≡ just (wsz (BSig.cod σ))
           → (CallH → Shape (lowBlock j κ e)) × retF mr (lowBlock j κ e) ≡ true
  block-ok {bsig nothing A B} j κ e eq =
    fun-ok 1 (e-fn (nameOf j)) r₁ _ (blk-run κ e ([] ∥ₙ (r₁ ∷ [])) (proj₂ (freshN (wsz A) st₀)) r₁ eq
                                      (tt , ((⊆-refl , len-freshV (wsz A) (St.fresh st₀)) , tt)))
    where r₁ = proj₁ (freshN (wsz A) st₀)
  block-ok {bsig (just E) A B} j κ e eq =
    fun-ok 1 (e-fn (nameOf j)) (r₁ ++ q₁) _
      (blk-run κ e ((r₁ ∷ []) ∥ₙ (q₁ ∷ [])) (proj₂ (freshN (wsz A) (proj₂ (freshN (wsz E) st₀)))) (r₁ ++ q₁) eq
         (((⊆-l r₁ {q₁} ⊆-refl , len-freshV (wsz E) (St.fresh st₀)) , tt)
         , ((⊆-r r₁ {q₁} ⊆-refl , len-freshV (wsz A) (St.fresh (proj₂ (freshN (wsz E) st₀)))) , tt)))
    where
      r₁ = proj₁ (freshN (wsz E) st₀)
      q₁ = proj₁ (freshN (wsz A) (proj₂ (freshN (wsz E) st₀)))

  -- ★★ main: any cell-free code from the start's names, its end the leave
  main-ok : ∀ x {T} (c : Codeᴵ (One ∷ [] ∣ One ∷ []) T) ev → NoCellC c
          → (CallH → Shape (mkFunW 0 x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀)))
            × retF mr (mkFunW 0 x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀)) ≡ true
  main-ok x c ev nc =
    fun-ok 0 x [] _ (lowC-ok c (([] ∷ []) ∥ₙ ([] ∷ [])) ev _ st₀ nc (((⊆-[] , refl) , tt) , ((⊆-[] , refl) , tt)) ⊆-[] kleave-ok)

------------------------------------------------------------------------
-- ★★★ THE OBLIGATIONS, each at its own return width
------------------------------------------------------------------------

module Ob (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) (VP : List (VFun ℕ)) where
  open Lowering U ncty
  open Once.LinCore.VCode.Check.FromShape.Sh fmt {FSm} ldConst VP using (Shape)
  -- (`CallH` does not read the return width: any instance's)
  open L U ncty ldConst VP nothing using (CallH)

  -- (O2)
  lowRet : ∀ {σ} j (κ : Key σ) e → retF (just (wsz (BSig.cod σ))) (lowBlock j κ e) ≡ true
  lowRet {σ} j κ e = proj₂ (Tp.block-ok U ncty ldConst k ro VP (just (wsz (BSig.cod σ))) j κ e refl)

  -- (O1)
  lowSh : CallH → ∀ {σ} j (κ : Key σ) e → Shape (lowBlock j κ e)
  lowSh ch {σ} j κ e = proj₁ (Tp.block-ok U ncty ldConst k ro VP (just (wsz (BSig.cod σ))) j κ e refl) ch

  -- (O3), (O4): main, its code a variable (a user substitutes `ProgramV.mainV`'s, D700)
  mainSh : CallH → ∀ x {T} (c : Codeᴵ (One ∷ [] ∣ One ∷ []) T) ev → NoCellC c
         → Shape (mkFunW 0 x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀))
  mainSh ch x c ev nc = proj₁ (Tp.main-ok U ncty ldConst k ro VP nothing x c ev nc) ch

  mainRet : ∀ x {T} (c : Codeᴵ (One ∷ [] ∣ One ∷ []) T) ev → NoCellC c
          → retF nothing (mkFunW 0 x [] (lowC (([] ∷ []) ∥ₙ ([] ∷ [])) c ev (λ _ σ → leave , σ) st₀)) ≡ true
  mainRet x c ev nc = proj₂ (Tp.main-ok U ncty ldConst k ro VP nothing x c ev nc)
