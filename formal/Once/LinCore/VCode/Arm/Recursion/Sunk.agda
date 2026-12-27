-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Sunk — plan 0.159 arm 2 B (R4c): ★ AN EXPRESSION'S CODE WITH ITS NODE WORDS'
-- LOADS SUNK (D822, `TreeRecCode.sinkL`): each field load of the node cell is just before the first instruction that
-- reads its name, the rest after the code. Its run gives what `Expr.EX.Run.xrun` gives: the answer's words in its names,
-- every field now loaded, the names below `c` that are no field's kept, the memory's registers alone changed (`RO`).
--
-- The run follows the expression (`xrunP`, `xrun` with the loads pending): an op's loads are the pending fields among its
-- operands, which run just before it; an operand's name is a word's or a field's (`PG`), a field's word once loaded.
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; zero; suc; _+_; _<_; _≤_; _≡ᵇ_; s≤s; z≤n)
import Data.Nat
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; not; _∧_; _∨_; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length; map; filterᵇ)
open import Data.Bool.ListAction using (any)
import Data.List.Properties
open import Data.List.Relation.Unary.All using (All; []; _∷_)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing; maybe′)
import Data.Maybe.Properties
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Empty using (⊥; ⊥-elim)
open import Relation.Nullary using (¬_)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; Lit)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Once.CCC.Machine.SMCore
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Sunk (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Values fmt bw using (Id)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV)
import Data.List.Membership.DecPropositional
import Relation.Nullary
import Relation.Nullary.Decidable
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.Words fmt ans bw using (module Rel)
open import Once.LinCore.VCode.Syntax fmt using (VFun; VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc; vfreec; vpush; vpop; vpushz;
  vtake; vgive; vbump; vbumpt; vfits; vroom; vkeep; vcallt; module Machine; module Step)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
import Once.LinCore.VCode.Machine.LoadCell
import Once.LinCore.VCode.Trace.Residue
import Once.LinCore.VCode.Arm.Monoid.Loop
import Once.LinCore.VCode.Arm.Monoid.Trace
import Once.LinCore.VCode.Sim.Names
import Once.LinCore.VCode.Arm.Recursion.Expr
open import Once.LinCore.VCode.Arm.Recursion.Expr fmt ans bw using (isn; ∧₁; ∧₂; isW)
open import Once.LinCore.Core.Syntax fmt using (Sig; sig; sdom; scod; ⌜_⌝; toF; lit)
open import Once.LinCore.Core.Meaning fmt ans using (opF)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase; mpair; mone; mvF; wsz)
import Data.Bool.Properties
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-unit; m-pair; m-inl; m-inr; m-var; m-hidden; m-app; m-lit; m-op;
  m-lam1; m-lamω; m-lamωᶜ; m-ct; m-in; m-condˡ; m-condʳ)
open import Once.LinCore.CoreOpt.Rewrite fmt using (isAdd; isMul)
open import Once.LinCore.Lower fmt bw using (cmpOf; opSig)
open import Once.Arith.SigOp.Compare using (CmpAt)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (freshV)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS; σS₀)
open import Once.LinCore.VCode.Arm.Recursion.Cut fmt ans bw using (Mts; BH)
open import Once.LinCore.Core.Syntax fmt using (LTy)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ; ∈-++⁻)
open import Once.IR.Semantics.Trace using (ret)

------------------------------------------------------------------------
-- 1. Lists
------------------------------------------------------------------------

-- (`filterᵇ` one step: by its predicate's answer)
filterᵇ-∷ : ∀ {A : Set} (p : A → Bool) x xs → filterᵇ p (x ∷ xs) ≡ (if p x then x ∷ filterᵇ p xs else filterᵇ p xs)
filterᵇ-∷ p x xs = by (p x) refl
  where
    by : ∀ t → p x ≡ t → filterᵇ p (x ∷ xs) ≡ (if t then x ∷ filterᵇ p xs else filterᵇ p xs)
    by true  q = Data.List.Properties.filter-accept (λ y → Relation.Nullary.Decidable.T? (p y)) (subst Data.Bool.Base.T (sym q) tt)
    by false q = Data.List.Properties.filter-reject (λ y → Relation.Nullary.Decidable.T? (p y)) (subst Data.Bool.Base.T q)

filter-map : ∀ {A B : Set} (p : B → Bool) (f : A → B) xs → filterᵇ p (map f xs) ≡ map f (filterᵇ (λ x → p (f x)) xs)
filter-map p f []       = refl
filter-map p f (x ∷ xs) =
  trans (filterᵇ-∷ p (f x) (map f xs)) (trans (by (p (f x))) (cong (map f) (sym (filterᵇ-∷ (λ y → p (f y)) x xs))))
  where
    by : ∀ t → (if t then f x ∷ filterᵇ p (map f xs) else filterᵇ p (map f xs))
             ≡ map f (if t then x ∷ filterᵇ (λ x → p (f x)) xs else filterᵇ (λ x → p (f x)) xs)
    by true  = cong (f x ∷_) (filter-map p f xs)
    by false = filter-map p f xs

filter-none : ∀ {A : Set} (xs : List A) → filterᵇ (λ _ → false) xs ≡ []
filter-none []       = refl
filter-none (x ∷ xs) = trans (filterᵇ-∷ (λ _ → false) x xs) (filter-none xs)

filter-all : ∀ {A : Set} (xs : List A) → filterᵇ (λ _ → true) xs ≡ xs
filter-all []       = refl
filter-all (x ∷ xs) = trans (filterᵇ-∷ (λ _ → true) x xs) (cong (x ∷_) (filter-all xs))

------------------------------------------------------------------
-- lists
------------------------------------------------------------------

filter-in : ∀ {A : Set} {x : A} (p : A → Bool) {xs} → x ∈ xs → p x ≡ true → x ∈ filterᵇ p xs
filter-in p {y ∷ ys} (here refl) q =
  subst (_ ∈_) (sym (filterᵇ-∷ p y ys)) (subst (λ t → _ ∈ (if t then y ∷ filterᵇ p ys else filterᵇ p ys)) (sym q) (here refl))
filter-in p {y ∷ ys} (there m) q = subst (_ ∈_) (sym (filterᵇ-∷ p y ys)) (by (p y))
  where
    by : ∀ t → _ ∈ (if t then y ∷ filterᵇ p ys else filterᵇ p ys)
    by true  = there (filter-in p m q)
    by false = filter-in p m q

filter-sub : ∀ {A : Set} {Q : A → Set} (p : A → Bool) {xs} → All Q xs → All Q (filterᵇ p xs)
filter-sub p {[]} [] = []
filter-sub {Q = Q} p {y ∷ ys} (q ∷ qs) = subst (All Q) (sym (filterᵇ-∷ p y ys)) (by (p y))
  where
    by : ∀ t → All _ (if t then y ∷ filterᵇ p ys else filterᵇ p ys)
    by true  = q ∷ filter-sub p qs
    by false = filter-sub p qs

≡ᵇ-refl : ∀ n → (n ≡ᵇ n) ≡ true
≡ᵇ-refl zero    = refl
≡ᵇ-refl (suc n) = ≡ᵇ-refl n

any-in : ∀ {n ns} → n ∈ ns → any (n ≡ᵇ_) ns ≡ true
any-in {n} {x ∷ xs} (here refl) = cong (Data.Bool.Base._∨ any (n ≡ᵇ_) xs) (≡ᵇ-refl n)
any-in {n} {x ∷ xs} (there m) = trans (cong ((n ≡ᵇ x) ∨_) (any-in m)) (Data.Bool.Properties.∨-zeroʳ (n ≡ᵇ x))


------------------------------------------------------------------------
-- 2. The loads, the code's instructions, the run
------------------------------------------------------------------------

module SL {FS : FrameSemantics} (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (wordOf : ∀ {b} → ⟦ b ⟧b → StoredValue FS) (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ)
          (Pv : List (VFun ℕ)) where
  open Rel {FS} U wordOf using (W; cellLoc; cellPtr; VW; vone; vpair; vbase; vw-len)
  open Step {FS} {ℕ} Data.Nat._≟_ ldConst using (Env; Mem; mem; module Mem; set; sets; gets; pureW)
  open Machine {FS} {ℕ} Data.Nat._≟_ ldConst fr using (VState; vstate; stepS; stepsS; Susp)
  open Lowering U ncty using (seqI; cellOff; readsF; module TreeRecCode; svCE; svCL; svC2; svCat; svOp; svOpC; svVar; opCode)
  open Once.LinCore.VCode.Arm.Recursion.Expr.EX fmt ans bw {FS} U ncty wordOf ldConst fr Pv
    using (plainS; plainE; BelowE; seqI-++; gets-∷; gets-inv; gets-++; gets-1; all-up; all-++; ne-ge; varW; res-w; CLv; cl-sw; cl-no; clv;
           swapOp; OpC; XOut; module XOut; testS; TestV; module TestV; testV; t≢f; ∨-r)
  module EXR = Once.LinCore.VCode.Arm.Recursion.Expr.EX.Run fmt ans bw {FS} U ncty wordOf ldConst fr Pv
  open Once.LinCore.VCode.Machine.LoadCell.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (ldM; ld-step; outM; LitOK; lit-step)
  open Once.LinCore.VCode.Trace.Residue.VR fmt {FS} ldConst fr Pv using (Tr; tr-0; tr-1; tr-+; steps-+; res-at; ResL; LoadOK)
  open Once.LinCore.VCode.Arm.Monoid.Loop.L fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (Kept)
  open Once.LinCore.VCode.Arm.Monoid.Trace.T fmt ans bw {FS} U ncty wordOf ldConst fr Pv using (load-ok)
  open Once.LinCore.VCode.Sim.Names.N fmt ans bw {FS} ldConst using (set-hit; set-miss; sets-miss; freshV-ge; freshV-end; freshV-below; gets-sets-fresh)

  -- (D866) the words of values, one each: shared by every path's words (the join's invariant reads both paths')
  data VWs : List (Σ LTy MV) → List W → Set where
    []  : VWs [] []
    _∷_ : ∀ {A} {v : MV A} {avs w ws} → (∀ {rd} → VW rd v (w ∷ [])) → VWs avs ws → VWs ((A , v) ∷ avs) (w ∷ ws)

  -- ★ the memory's registers alone changed
  record RO (m m′ : Mem) : Set where
    constructor ro′
    field
      rg : Registers FS
      rl : Mem.loc m′ ≡ record (Mem.loc m) { regs = rg }
      ra : Mem.alloc m′ ≡ Mem.alloc m

  ro-refl : ∀ m → RO m m
  ro-refl m = ro′ (LocState.regs (Mem.loc m)) refl refl

  ro-trans : ∀ {m₀ m₁ m₂} → RO m₀ m₁ → RO m₁ m₂ → RO m₀ m₂
  ro-trans (ro′ r₁ l₁ a₁) (ro′ r₂ l₂ a₂) = ro′ r₂ (trans l₂ (cong (λ L → record L { regs = r₂ }) l₁)) (trans a₂ a₁)

  ro-ld : ∀ m x w → RO m (ldM m x w)
  ro-ld m x w = ro′ _ refl refl

  ro-out : ∀ m w → RO m (outM m w)
  ro-out m w = ro′ _ refl refl

  ro-stk : ∀ {m m′} → RO m m′ → LocState.stackMem (Mem.loc m′) ≡ LocState.stackMem (Mem.loc m)
  ro-stk (ro′ r l a) = cong LocState.stackMem l

  ro-hp : ∀ {m m′} → RO m m′ → ∀ l → LocState.heapMem (Mem.loc m′) l ≡ LocState.heapMem (Mem.loc m) l
  ro-hp (ro′ r l a) hl = cong (λ L → LocState.heapMem L hl) l

  ro-hlt : ∀ {m m′} → RO m m′ → LocState.halted (Mem.loc m′) ≡ LocState.halted (Mem.loc m)
  ro-hlt (ro′ r l a) = cong LocState.halted l

  ro-kept : ∀ {m m′} → RO m m′ → LocState.halted (Mem.loc m) ≡ false → Kept m m′
  ro-kept R@(ro′ r l a) h = record { k-heap = ro-hp R ; k-al = a ; k-hlt = trans (ro-hlt R) h
                                  ; k-log = cong LocState.ev-log l ; k-flt = cong LocState.faulted l ; k-lft = cong LocState.left l }

  -- a load's residue (a word read where it lies: the load's)
  resL : ∀ {e m p j} c → LoadOK e m p j → ResL p j c e m
  resL (vop _ _ _ ⨾ _)      lo = lo
  resL (vmov _ _ ⨾ _)       lo = tt
  resL (vld _ _ _ ⨾ _)      lo = tt
  resL (vst _ _ _ ⨾ _)      lo = tt
  resL (vaddr _ _ _ ⨾ _)    lo = tt
  resL (valloc _ _ ⨾ _)     lo = tt
  resL (vfree _ _ ⨾ _)      lo = tt
  resL (vlit _ _ ⨾ _)       lo = tt
  resL (vtag _ _ ⨾ _)       lo = tt
  resL (vcode _ _ ⨾ _)      lo = tt
  resL (vnz _ _ ⨾ _)        lo = tt
  resL (vz _ _ ⨾ _)         lo = tt
  resL (vcall _ _ _ ⨾ _)    lo = tt
  resL (vcallc _ _ _ _ ⨾ _) lo = tt
  resL (vfreec _ _ _ ⨾ _)   lo = tt
  resL (vpush _ ⨾ _)        lo = tt
  resL (vpop _ ⨾ _)         lo = tt
  resL (vpushz _ _ ⨾ _)     lo = tt
  resL (vtake _ _ ⨾ _)      lo = tt
  resL (vgive _ _ ⨾ _)      lo = tt
  resL (vbump _ _ ⨾ _)      lo = tt
  resL (vbumpt _ _ ⨾ _)     lo = tt
  resL (vfits ⨾ _)          lo = tt
  resL (vroom _ ⨾ _)        lo = tt
  resL (vkeep _ ⨾ _)        lo = tt
  resL (vcallt _ _ _ ⨾ _)   lo = tt
  resL (jmp _ _)            lo = tt
  resL (brt _ _ _ _ _)      lo = tt
  resL (ret _)              lo = tt
  resL leave                lo = tt

  -- (the symbols an expression reads)
  VarsIn : (ℕ → Set) → SV → Set
  VarsIn R (sv-var k)    = R k
  VarsIn R (sv-pair a b) = VarsIn R a × VarsIn R b
  VarsIn R (sv-op s a)   = VarsIn R a
  {-# CATCHALL #-}
  VarsIn R e             = ⊤

  -- ★ the node's fields: field `j`'s word `fw j` at its offset of the cell `ci`, loaded into `fb + j` from the pointer
  -- at `xT`
  module Ld (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV)
            (fb : ℕ) (ci : Id) (fw : ℕ → W) where
    module TR = TreeRecCode own xT wC w ks g nils nodes

    ldF : ℕ → VIns ℕ
    ldF j = vld (fb + j) xT (cellOff wC j)

    -- (field `j`'s load is wanted by `i`)
    wj : VIns ℕ → ℕ → Bool
    wj i j = TR.wanted? i (ldF j)

    -- the code with the loads of `ls` sunk, its loads after (`TR.sinkL` split)
    skI : List ℕ → List (VIns ℕ) → List (VIns ℕ)
    rsI : List ℕ → List (VIns ℕ) → List ℕ
    skI ls []       = []
    skI ls (i ∷ is) = map ldF (filterᵇ (wj i) ls) ++ i ∷ skI (filterᵇ (λ j → not (wj i j)) ls) is
    rsI ls []       = ls
    rsI ls (i ∷ is) = rsI (filterᵇ (λ j → not (wj i j)) ls) is

    sink-split : ∀ ls is → TR.sinkL (map ldF ls) is ≡ skI ls is ++ map ldF (rsI ls is)
    sink-split ls []       = sym (Data.List.Properties.++-identityˡ (map ldF ls))
    sink-split ls (i ∷ is) =
      trans (cong₂ (λ a b → a ++ i ∷ TR.sinkL b is) (filter-map (TR.wanted? i) ldF ls) (filter-map (λ l → not (TR.wanted? i l)) ldF ls))
        (trans (cong (λ t → map ldF (filterᵇ (wj i) ls) ++ i ∷ t) (sink-split (filterᵇ (λ j → not (wj i j)) ls) is))
               (sym (Data.List.Properties.++-assoc (map ldF (filterᵇ (wj i) ls)) (i ∷ skI (filterᵇ (λ j → not (wj i j)) ls) is) _)))

    skI-++ : ∀ ls xs ys → skI ls (xs ++ ys) ≡ skI ls xs ++ skI (rsI ls xs) ys
    skI-++ ls []       ys = refl
    skI-++ ls (i ∷ xs) ys =
      trans (cong (λ t → map ldF (filterᵇ (wj i) ls) ++ i ∷ t) (skI-++ _ xs ys))
            (sym (Data.List.Properties.++-assoc (map ldF (filterᵇ (wj i) ls)) (i ∷ skI (filterᵇ (λ j → not (wj i j)) ls) xs) _))

    rsI-++ : ∀ ls xs ys → rsI ls (xs ++ ys) ≡ rsI (rsI ls xs) ys
    rsI-++ ls []       ys = refl
    rsI-++ ls (i ∷ xs) ys = rsI-++ _ xs ys

    -- (an instruction that reads nothing wants no load)
    skI-lit : ∀ ls {b} c (z : Lit b) → skI ls (vlit c z ∷ []) ≡ vlit c z ∷ []
    skI-lit ls c z = cong (λ t → map ldF t ++ vlit c z ∷ []) (filter-none ls)

    rsI-lit : ∀ ls {b} c (z : Lit b) → rsI ls (vlit c z ∷ []) ≡ ls
    rsI-lit ls c z = filter-all ls

    ------------------------------------------------------------------
    -- the loads' run
    ------------------------------------------------------------------

    -- every field of `ls` at its offset; the pointer at `xT`
    -- (`FA` the node's fields, `P0` those of them this code reads)
    module Fields (FA P0 : List ℕ) (p0fa : ∀ {j} → j ∈ P0 → j ∈ FA) where
      CellW : Mem → Set
      CellW m = ∀ {j} → j ∈ P0 → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j)) ≡ just (fw j)

      cellW-ro : ∀ {m m′} → RO m m′ → CellW m → CellW m′
      cellW-ro R C jm = trans (ro-hp R _) (C jm)

      -- (field names: `fb + j`, `j` in `FA`)
      NF : ℕ → Set
      NF n = ∀ {j} → j ∈ FA → ¬ (n ≡ fb + j)

      record LdOut (frm : ℕ) (bl : List (VBlock ℕ)) (k : VCode ℕ) (st : List Susp) (e₀ : Env) (m : Mem) (ls : List ℕ) : Set where
        field
          e′  : Env
          m′  : Mem
          run : stepsS Pv (length ls) (vstate frm bl (seqI (map ldF ls) k) e₀ m st) ≡ vstate frm bl k e′ m′ st
          hit : ∀ {j} → j ∈ ls → e′ (fb + j) ≡ just (fw j)
          old : ∀ n → (∀ {j} → j ∈ ls → ¬ (n ≡ fb + j)) → e′ n ≡ e₀ n
          ro  : RO m m′
          tr  : Tr (length ls) (vstate frm bl (seqI (map ldF ls) k) e₀ m st)

      -- (a name of two fields is one field's)
      fb-inj : ∀ {i j} → fb + i ≡ fb + j → i ≡ j
      fb-inj = Data.Nat.Properties.+-cancelˡ-≡ fb _ _

      ld-run : ∀ frm bl k st (e₀ : Env) m ls → All (_∈ P0) ls → e₀ xT ≡ just (cellPtr ci) → (∀ {j} → j ∈ ls → ¬ (xT ≡ fb + j))
             → CellW m → LocState.halted (Mem.loc m) ≡ false → LdOut frm bl k st e₀ m ls
      ld-run frm bl k st e₀ m [] _ ex nx C h = record { e′ = e₀ ; m′ = m ; run = refl ; hit = λ () ; old = λ _ _ → refl ; ro = ro-refl m ; tr = tr-0 }
      ld-run frm bl k st e₀ m (j ∷ ls) (jp ∷ ps) ex nx C h =
        record
          { e′ = LdOut.e′ R ; m′ = LdOut.m′ R
          ; run = trans (steps-+ 1 (length ls) σ₀) (trans (cong (stepsS Pv (length ls)) S1) (LdOut.run R))
          ; hit = hit′
          ; old = λ n ne → trans (LdOut.old R n (λ jm → ne (there jm))) (set-miss e₀ (fb + j) (fw j) n (ne (here refl)))
          ; ro = ro-trans (ro-ld m (cellPtr ci) (fw j)) (LdOut.ro R)
          ; tr = tr-+ {1} (tr-1 (λ _ → res-at σ₀ refl (resL (seqI (map ldF ls) k) (load-ok e₀ m xT ci (cellOff wC j) ex (C jp)))))
                      (subst (Tr (length ls)) (sym S1) (LdOut.tr R)) }
        where
          σ₀ = vstate frm bl (ldF j ⨾ seqI (map ldF ls) k) e₀ m st
          e₁ = set e₀ (fb + j) (fw j)
          m₁ = ldM m (cellPtr ci) (fw j)
          S1 : stepsS Pv 1 σ₀ ≡ vstate frm bl (seqI (map ldF ls) k) e₁ m₁ st
          S1 = ld-step frm bl (seqI (map ldF ls) k) st (fb + j) xT (cellOff wC j) ci e₀ m ex (C jp) h
          R = ld-run frm bl k st e₁ m₁ ls ps (trans (set-miss e₀ (fb + j) (fw j) xT (nx (here refl))) ex) (λ jm → nx (there jm))
                     (cellW-ro (ro-ld m (cellPtr ci) (fw j)) C) h
          hit′ : ∀ {i} → i ∈ j ∷ ls → LdOut.e′ R (fb + i) ≡ just (fw i)
          hit′ {i} (there im) = LdOut.hit R im
          hit′ {i} (here refl) = by (Data.List.Membership.DecPropositional._∈?_ Data.Nat._≟_ i ls)
            where
              by : Relation.Nullary.Dec (i ∈ ls) → LdOut.e′ R (fb + i) ≡ just (fw i)
              by (Relation.Nullary.yes im) = LdOut.hit R im
              by (Relation.Nullary.no ni)  = trans (LdOut.old R (fb + i) (λ jm eq → ni (subst (_∈ ls) (sym (fb-inj eq)) jm))) (set-hit e₀ (fb + i) (fw i))

      rsI-sub : ∀ {Q : ℕ → Set} ls is → All Q ls → All Q (rsI ls is)
      rsI-sub ls []       a = a
      rsI-sub ls (i ∷ is) a = rsI-sub _ is (filter-sub (λ j → not (wj i j)) a)

      ------------------------------------------------------------------
      -- ★★ the expression's run, its loads pending
      ------------------------------------------------------------------
      module XR (lok : LitOK) (oV : OpC) (ss : Syms) (en : ℕ → Maybe ℕ) (R : ℕ → Set) where
        open EXR lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) using (opT; cmpT; cmp-run)

        FBelow : ℕ → Set
        FBelow c = ∀ {j} → j ∈ FA → fb + j < c

        -- (a name from `c` on is no field's)
        nf-ge : ∀ {c n} → FBelow c → c ≤ n → NF n
        nf-ge f le jp eq = Data.Nat.Properties.<-irrefl (sym eq) (Data.Nat.Properties.<-≤-trans (f jp) le)

        -- a name: a word's, or field `j`'s, its word `fw j`
        PGr : Env → ℕ → W → Set
        PGr e r w = (e r ≡ just w × NF r) ⊎ (Σ ℕ λ j → (r ≡ fb + j) × (j ∈ P0) × (fw j ≡ w))

        data PG (e : Env) : List ℕ → List W → Set where
          []  : PG e [] []
          _∷_ : ∀ {r rs w ws} → PGr e r w → PG e rs ws → PG e (r ∷ rs) (w ∷ ws)

        EnvP : Env → Set
        EnvP e = ∀ {k b h n} → R k → (k , (b , h)) ∈ ss → en k ≡ just n → PGr e n (wordOf h)

        -- every field not pending loaded
        LdOK : Env → List ℕ → Set
        LdOK e ls = ∀ {j} → j ∈ P0 → ¬ (j ∈ ls) → e (fb + j) ≡ just (fw j)

        pgr-keep : ∀ {e e′ r w c} → PGr e r w → r < c → (∀ n → n < c → NF n → e′ n ≡ e n) → PGr e′ r w
        pgr-keep (inj₁ (er , nf)) lt kp = inj₁ (trans (kp _ lt nf) er , nf)
        pgr-keep (inj₂ f) lt kp = inj₂ f

        pg-keep : ∀ {e e′ rs ws c} → PG e rs ws → All (_< c) rs → (∀ n → n < c → NF n → e′ n ≡ e n) → PG e′ rs ws
        pg-keep [] [] kp = []
        pg-keep (p ∷ ps) (l ∷ ls) kp = pgr-keep p l kp ∷ pg-keep ps ls kp

        pg-++ : ∀ {e rs ws rs′ ws′} → PG e rs ws → PG e rs′ ws′ → PG e (rs ++ rs′) (ws ++ ws′)
        pg-++ [] q = q
        pg-++ (p ∷ ps) q = p ∷ pg-++ ps q

        -- (the names' words, every field among them loaded)
        pg-gets : ∀ {e eL rs ws} → PG e rs ws → (∀ n → NF n → eL n ≡ e n)
                → (∀ {j} → j ∈ P0 → fb + j ∈ rs → eL (fb + j) ≡ just (fw j)) → gets eL rs ≡ just ws
        pg-gets [] kp fh = refl
        pg-gets {eL = eL} (_∷_ {r} {rs} (inj₁ (er , nf)) p) kp fh =
          gets-∷ eL r rs (trans (kp r nf) er) (pg-gets p kp (λ jp m → fh jp (there m)))
        pg-gets {eL = eL} (_∷_ {rs = rs} (inj₂ (j , refl , jp , fwj)) p) kp fh =
          gets-∷ eL _ rs (trans (fh jp (here refl)) (cong just fwj)) (pg-gets p kp (λ jp′ m → fh jp′ (there m)))

        gets-pg : ∀ {e rs ws} → gets e rs ≡ just ws → All NF rs → PG e rs ws
        gets-pg {e} {[]} refl [] = []
        gets-pg {e} {r ∷ rs} q (nf ∷ nfs) =
          let (w , ws′ , er , eg , ew) = gets-inv e r rs q
          in subst (PG e (r ∷ rs)) (sym ew) (inj₁ (er , nf) ∷ gets-pg eg nfs)

        -- ★ the state a stretch starts from
        record Pre (e₀ : Env) (m : Mem) (c : ℕ) (ls : List ℕ) : Set where
          field
            envp : EnvP e₀
            bel  : BelowE en c
            fbb  : FBelow c
            ldok : LdOK e₀ ls
            lsP  : All (_∈ P0) ls
            ptr  : e₀ xT ≡ just (cellPtr ci)
            xnf  : NF xT
            xlt  : xT < c
            cw   : CellW m
            hlt  : LocState.halted (Mem.loc m) ≡ false

        record XP (frm : ℕ) (bl : List (VBlock ℕ)) (k : VCode ℕ) (st : List Susp) (e₀ : Env) (m : Mem) (c : ℕ)
                  {A} (v : MV A) (is : List (VIns ℕ)) (rs : List ℕ) (c′ : ℕ) (ls : List ℕ) : Set where
          field
            N    : ℕ
            e′   : Env
            m′   : Mem
            run  : stepsS Pv N (vstate frm bl (seqI (skI ls is) k) e₀ m st) ≡ vstate frm bl k e′ m′ st
            ws   : List W
            pg   : PG e′ rs ws
            val  : ∀ {rd} → VW rd v ws
            keep : ∀ n → n < c → NF n → e′ n ≡ e₀ n
            ldk  : LdOK e′ (rsI ls is)
            ro   : RO m m′
            tr   : Tr N (vstate frm bl (seqI (skI ls is) k) e₀ m st)
            rsB  : All (_< c′) rs
            up   : c ≤ c′

        -- the state after a stretch
        pre-next : ∀ {frm bl k st e₀ m c A} {v : MV A} {is rs c′ ls} → Pre e₀ m c ls → (O : XP frm bl k st e₀ m c v is rs c′ ls)
                 → Pre (XP.e′ O) (XP.m′ O) c′ (rsI ls is)
        pre-next {is = is} {ls = ls} P O = record
          { envp = λ rk mb ek → pgr-keep (Pre.envp P rk mb ek) (Pre.bel P ek) (XP.keep O)
          ; bel = λ ek → Data.Nat.Properties.<-≤-trans (Pre.bel P ek) (XP.up O)
          ; fbb = λ jp → Data.Nat.Properties.<-≤-trans (Pre.fbb P jp) (XP.up O)
          ; ldok = XP.ldk O
          ; lsP = rsI-sub ls is (Pre.lsP P)
          ; ptr = trans (XP.keep O xT (Pre.xlt P) (Pre.xnf P)) (Pre.ptr P)
          ; xnf = Pre.xnf P
          ; xlt = Data.Nat.Properties.<-≤-trans (Pre.xlt P) (XP.up O)
          ; cw = cellW-ro (XP.ro O) (Pre.cw P)
          ; hlt = trans (ro-hlt (XP.ro O)) (Pre.hlt P) }

        just-outP : ∀ {frm bl k st e₀ m c A} {v : MV A} {is rs c′ is′ rs′ c″ ls} → just (is′ , rs′ , c″) ≡ just (is , rs , c′)
                  → XP frm bl k st e₀ m c v is′ rs′ c″ ls → XP frm bl k st e₀ m c v is rs c′ ls
        just-outP refl O = O

        revalP : ∀ {frm bl k st e₀ m c A A′} {v : MV A} {v′ : MV A′} {is rs c′ ls} (O : XP frm bl k st e₀ m c v is rs c′ ls)
               → (∀ {rd} → VW rd v (XP.ws O) → VW rd v′ (XP.ws O)) → XP frm bl k st e₀ m c v′ is rs c′ ls
        revalP O f = record
          { N = XP.N O ; e′ = XP.e′ O ; m′ = XP.m′ O ; run = XP.run O ; ws = XP.ws O ; pg = XP.pg O ; val = f (XP.val O)
          ; keep = XP.keep O ; ldk = XP.ldk O ; ro = XP.ro O ; tr = XP.tr O ; rsB = XP.rsB O ; up = XP.up O }

        -- ★ two stretches
        pairXP : ∀ {frm bl k st e₀ m c A B} {va : MV A} {vb : MV B} {isa rsa ca isb rsb cb ls}
               → (Oa : XP frm bl (seqI (skI (rsI ls isa) isb) k) st e₀ m c va isa rsa ca ls)
               → XP frm bl k st (XP.e′ Oa) (XP.m′ Oa) ca vb isb rsb cb (rsI ls isa)
               → XP frm bl k st e₀ m c (mpair va vb) (isa ++ isb) (rsa ++ rsb) cb ls
        pairXP {frm} {bl} {k} {st} {e₀} {m} {isa = isa} {rsa} {isb = isb} {rsb} {ls = ls} Oa Ob = record
          { N = XP.N Oa + XP.N Ob ; e′ = XP.e′ Ob ; m′ = XP.m′ Ob
          ; run = trans (cong (λ cd → stepsS Pv (XP.N Oa + XP.N Ob) (vstate frm bl cd e₀ m st)) CD)
                    (trans (steps-+ (XP.N Oa) (XP.N Ob) _) (trans (cong (stepsS Pv (XP.N Ob)) (XP.run Oa)) (XP.run Ob)))
          ; ws = XP.ws Oa ++ XP.ws Ob
          ; pg = pg-++ (pg-keep (XP.pg Oa) (XP.rsB Oa) (XP.keep Ob)) (XP.pg Ob)
          ; val = vpair (XP.val Oa) (XP.val Ob)
          ; keep = λ n lt nf → trans (XP.keep Ob n (Data.Nat.Properties.<-≤-trans lt (XP.up Oa)) nf) (XP.keep Oa n lt nf)
          ; ldk = subst (LdOK (XP.e′ Ob)) (sym (rsI-++ ls isa isb)) (XP.ldk Ob)
          ; ro = ro-trans (XP.ro Oa) (XP.ro Ob)
          ; tr = subst (λ cd → Tr (XP.N Oa + XP.N Ob) (vstate frm bl cd e₀ m st)) (sym CD)
                   (tr-+ (XP.tr Oa) (subst (Tr (XP.N Ob)) (sym (XP.run Oa)) (XP.tr Ob)))
          ; rsB = all-++ (all-up (XP.rsB Oa) (XP.up Ob)) (XP.rsB Ob)
          ; up = Data.Nat.Properties.≤-trans (XP.up Oa) (XP.up Ob) }
          where
            CD : seqI (skI ls (isa ++ isb)) k ≡ seqI (skI ls isa) (seqI (skI (rsI ls isa) isb) k)
            CD = trans (cong (λ is → seqI is k) (skI-++ ls isa isb)) (seqI-++ (skI ls isa) (skI (rsI ls isa) isb) k)

        unitP : ∀ {frm bl k st e₀ m c ls} → Pre e₀ m c ls → XP frm bl k st e₀ m c mone [] [] c ls
        unitP {m = m} P = record
          { N = 0 ; e′ = _ ; m′ = m ; run = refl ; ws = [] ; pg = [] ; val = vone ; keep = λ _ _ _ → refl ; ldk = Pre.ldok P
          ; ro = ro-refl m ; tr = tr-0 ; rsB = [] ; up = Data.Nat.Properties.≤-refl }

        -- ★ a literal's load
        litP : ∀ {frm bl k st e₀ m c ls} {b} (z : Lit b) → Pre e₀ m c ls → XP frm bl k st e₀ m c (mbase (lit z)) (vlit c z ∷ []) (c ∷ []) (suc c) ls
        litP {frm} {bl} {k} {st} {e₀} {m} {c} {ls} z P = record
          { N = 1 ; e′ = e₁ ; m′ = outM m wz
          ; run = trans (cong (λ is → stepsS Pv 1 (vstate frm bl (seqI is k) e₀ m st)) (skI-lit ls c z))
                        (lit-step frm bl k st c z e₀ m (Pre.hlt P) (lok z m (Pre.hlt P)))
          ; ws = wz ∷ [] ; pg = inj₁ (set-hit e₀ c wz , nf-ge (Pre.fbb P) Data.Nat.Properties.≤-refl) ∷ [] ; val = vbase
          ; keep = λ n lt _ → set-miss e₀ c wz n (λ eq → Data.Nat.Properties.<-irrefl eq lt)
          ; ldk = subst (LdOK e₁) (sym (rsI-lit ls c z))
                    (λ jp nj → trans (set-miss e₀ c wz _ (λ eq → Data.Nat.Properties.<-irrefl eq (Pre.fbb P (p0fa jp)))) (Pre.ldok P jp nj))
          ; ro = ro-out m wz
          ; tr = subst (λ is → Tr 1 (vstate frm bl (seqI is k) e₀ m st)) (sym (skI-lit ls c z))
                   (tr-1 (λ _ → res-at (vstate frm bl (vlit c z ⨾ k) e₀ m st) refl tt))
          ; rsB = Data.Nat.Properties.n<1+n c ∷ [] ; up = Data.Nat.Properties.n≤1+n c }
          where
            wz = wordOf (lit z)
            e₁ = set e₀ c wz

        -- ★ a block after its operands' stretch: the pending fields its first instruction reads loaded, then the block
        -- (`T`, a stretch of its own from the loaded state, its machine by registers only); the block's other
        -- instructions want no load
        ldThen : ∀ {frm bl k st e₀ m c ls A B} {x : MV A} {w : MV B} {isx rsx cx} (iv : VIns ℕ) (js : List (VIns ℕ)) {rs′ c″}
               → Pre e₀ m c ls
               → (Ox : XP frm bl (seqI (skI (rsI ls isx) (iv ∷ js)) k) st e₀ m c x isx rsx cx ls)
               → (∀ {j} → fb + j ∈ rsx → wj iv j ≡ true)
               → skI (filterᵇ (λ j → not (wj iv j)) (rsI ls isx)) js ≡ js
               → rsI (filterᵇ (λ j → not (wj iv j)) (rsI ls isx)) js ≡ filterᵇ (λ j → not (wj iv j)) (rsI ls isx)
               → All (cx ≤_) rs′
               → (∀ eL mL → gets eL rsx ≡ just (XP.ws Ox) → LocState.halted (Mem.loc mL) ≡ false
                  → Σ (XOut frm bl k st eL mL cx w (iv ∷ js) rs′ c″) λ O → RO mL (XOut.m′ O))
               → XP frm bl k st e₀ m c w (isx ++ iv ∷ js) rs′ c″ ls
        ldThen {frm} {bl} {k} {st} {e₀} {m} {c} {ls} {isx = isx} {rsx} {cx} iv js P Ox rd skp rsp fr T = record
          { N = XP.N Ox + (length Wl + XOut.N O) ; e′ = XOut.e′ O ; m′ = XOut.m′ O
          ; run = trans (cong (λ cd → stepsS Pv (XP.N Ox + (length Wl + XOut.N O)) (vstate frm bl cd e₀ m st)) CD)
                    (trans (steps-+ (XP.N Ox) (length Wl + XOut.N O) _)
                      (trans (cong (stepsS Pv (length Wl + XOut.N O)) (XP.run Ox))
                        (trans (cong (λ cd → stepsS Pv (length Wl + XOut.N O) (vstate frm bl cd (XP.e′ Ox) (XP.m′ Ox) st)) SQ)
                          (trans (steps-+ (length Wl) (XOut.N O) _) (trans (cong (stepsS Pv (XOut.N O)) (LdOut.run LR)) (XOut.run O))))))
          ; ws = XOut.ws O
          ; pg = gets-pg (XOut.get O) (Data.List.Relation.Unary.All.map (λ {n} le {j} → nf-ge (Pre.fbb P′) le {j}) fr)
          ; val = XOut.val O
          ; keep = λ n lt nf → trans (XOut.keep O n (Data.Nat.Properties.<-≤-trans lt (XP.up Ox))) (trans (lold n nf) (XP.keep Ox n lt nf))
          ; ldk = subst (LdOK (XOut.e′ O)) (sym (trans (rsI-++ ls isx (iv ∷ js)) rsp)) ldk′
          ; ro = ro-trans (XP.ro Ox) (ro-trans (LdOut.ro LR) (proj₂ OT))
          ; tr = subst (λ cd → Tr (XP.N Ox + (length Wl + XOut.N O)) (vstate frm bl cd e₀ m st)) (sym CD)
                   (tr-+ (XP.tr Ox) (subst (Tr (length Wl + XOut.N O)) (sym (XP.run Ox))
                     (subst (λ cd → Tr (length Wl + XOut.N O) (vstate frm bl cd (XP.e′ Ox) (XP.m′ Ox) st)) (sym SQ)
                       (tr-+ (LdOut.tr LR) (subst (Tr (XOut.N O)) (sym (LdOut.run LR)) (XOut.tr O))))))
          ; rsB = XOut.rsB O
          ; up = Data.Nat.Properties.≤-trans (XP.up Ox) (XOut.up O) }
          where
            ls₁ = rsI ls isx
            Wl  = filterᵇ (wj iv) ls₁
            P′ = pre-next P Ox
            WP : All (_∈ P0) Wl
            WP = filter-sub (wj iv) (Pre.lsP P′)
            LR = ld-run frm bl (seqI (iv ∷ js) k) st (XP.e′ Ox) (XP.m′ Ox) Wl WP (Pre.ptr P′)
                        (λ jm → Pre.xnf P′ (p0fa (Data.List.Relation.Unary.All.lookup WP jm))) (Pre.cw P′) (Pre.hlt P′)
            lold : ∀ n → NF n → LdOut.e′ LR n ≡ XP.e′ Ox n
            lold n nf = LdOut.old LR n (λ jm → nf (p0fa (Data.List.Relation.Unary.All.lookup WP jm)))
            -- (a field the block reads: loaded now, or before)
            fh : ∀ {j} → j ∈ P0 → fb + j ∈ rsx → LdOut.e′ LR (fb + j) ≡ just (fw j)
            fh {j} jp jr = by (Data.List.Membership.DecPropositional._∈?_ Data.Nat._≟_ j Wl)
              where
                by : Relation.Nullary.Dec (j ∈ Wl) → LdOut.e′ LR (fb + j) ≡ just (fw j)
                by (Relation.Nullary.yes jw) = LdOut.hit LR jw
                by (Relation.Nullary.no nw)  =
                  trans (LdOut.old LR (fb + j) (λ jm eq → nw (subst (_∈ Wl) (sym (fb-inj eq)) jm)))
                        (XP.ldk Ox jp (λ jl → nw (filter-in (wj iv) jl (rd jr))))
            OT = T (LdOut.e′ LR) (LdOut.m′ LR) (pg-gets (XP.pg Ox) lold fh) (trans (ro-hlt (LdOut.ro LR)) (Pre.hlt P′))
            O  = proj₁ OT
            SQ : seqI (skI ls₁ (iv ∷ js)) k ≡ seqI (map ldF Wl) (seqI (iv ∷ js) k)
            SQ = trans (cong (λ t → seqI (map ldF Wl ++ iv ∷ t) k) skp) (seqI-++ (map ldF Wl) (iv ∷ js) k)
            CD : seqI (skI ls (isx ++ iv ∷ js)) k ≡ seqI (skI ls isx) (seqI (skI ls₁ (iv ∷ js)) k)
            CD = trans (cong (λ is → seqI is k) (skI-++ ls isx (iv ∷ js))) (seqI-++ (skI ls isx) (skI ls₁ (iv ∷ js)) k)
            ldk′ : LdOK (XOut.e′ O) (filterᵇ (λ j → not (wj iv j)) ls₁)
            ldk′ {j} jp nj = trans (XOut.keep O (fb + j) (Pre.fbb P′ (p0fa jp))) (by (wj iv j) refl)
              where
                by : ∀ t → wj iv j ≡ t → LdOut.e′ LR (fb + j) ≡ just (fw j)
                by t q = byW (Data.List.Membership.DecPropositional._∈?_ Data.Nat._≟_ j Wl)
                  where
                    byW : Relation.Nullary.Dec (j ∈ Wl) → LdOut.e′ LR (fb + j) ≡ just (fw j)
                    byW (Relation.Nullary.yes jw) = LdOut.hit LR jw
                    byW (Relation.Nullary.no nw)  =
                      trans (LdOut.old LR (fb + j) (λ jm eq → nw (subst (_∈ Wl) (sym (fb-inj eq)) jm)))
                            (XP.ldk Ox jp (λ jl → byT t q jl))
                      where
                        byT : ∀ t → wj iv j ≡ t → j ∈ ls₁ → ⊥
                        byT true  q′ jl = nw (filter-in (wj iv) jl q′)
                        byT false q′ jl = nj (filter-in (λ j → not (wj iv j)) jl (cong not q′))

        -- ★ an op after its operands' stretch: the pending fields it reads loaded, then the op
        opXP : ∀ {frm bl k st e₀ m c ls} (s : Sig) {x : MV ⌜ sdom s ⌝} {isx rsx cx}
             → Pre e₀ m c ls
             → (Ox : XP frm bl (seqI (skI (rsI ls isx) (vop s rsx (proj₁ (freshV (wsz ⌜ scod s ⌝) cx)) ∷ [])) k) st e₀ m c x isx rsx cx ls)
             → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → cmpOf s ≡ nothing → pureW s ≡ true → isW (scod s) ≡ true
             → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
             → XP frm bl k st e₀ m c w (isx ++ vop s rsx (proj₁ (freshV (wsz ⌜ scod s ⌝) cx)) ∷ [])
                  (proj₁ (freshV (wsz ⌜ scod s ⌝) cx)) (proj₂ (freshV (wsz ⌜ scod s ⌝) cx)) ls
        opXP {frm} {bl} {k} {st} s {x} {rsx = rsx} {cx} P Ox eo ec pw pws eB ew =
          ldThen (vop s rsx (proj₁ (freshV (wsz ⌜ scod s ⌝) cx))) [] P Ox any-in refl refl (freshV-ge (wsz ⌜ scod s ⌝) cx)
            (λ eL mL g h → opT s x eo ec pw pws eB ew frm bl k st eL mL rsx cx g (XP.val Ox) h , ro-refl mL)

        -- (H6) ★ a comparison after its operands' stretch: the pending fields its compare reads loaded, then the compare
        -- block (its truth reads no field)
        cmpXP : ∀ {frm bl k st e₀ m c ls} (s : Sig) (o : CmpAt (Sig.sA s)) {x : MV ⌜ sdom s ⌝} {isx rsx cx}
              → Pre e₀ m c ls
              → (Ox : XP frm bl (seqI (skI (rsI ls isx) (vop (opSig s (just o)) rsx (cx ∷ []) ∷ vnz (suc cx) cx ∷ [])) k) st e₀ m c x isx rsx cx ls)
              → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → cmpOf s ≡ just o → pureW (opSig s (just o)) ≡ true
              → ∀ {B} {w : MV B} → (∀ {rd ws} → VW rd (mvF (scod s) y₀) ws → VW rd w ws)
              → XP frm bl k st e₀ m c w (isx ++ vop (opSig s (just o)) rsx (cx ∷ []) ∷ vnz (suc cx) cx ∷ []) (suc cx ∷ []) (suc (suc cx)) ls
        cmpXP {frm} {bl} {k} {st} {ls = ls} s o {x} {isx} {rsx} {cx} P Ox eo ec pw fv =
          ldThen (vop (opSig s (just o)) rsx (cx ∷ [])) (vnz (suc cx) cx ∷ []) P Ox any-in
            (cong (λ t → map ldF t ++ vnz (suc cx) cx ∷ []) (filter-none L₂)) (filter-all L₂) (Data.Nat.Properties.n≤1+n cx ∷ [])
            (λ eL mL g h → let R = cmp-run s o x eo ec pw frm bl k st eL mL rsx cx g (XP.val Ox) h
                               G = proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ (proj₂ R)))))))
                           in cmpT s o x eo ec pw fv frm bl k st eL mL rsx cx g (XP.val Ox) h , ro′ (proj₁ G) (proj₁ (proj₂ G)) (proj₂ (proj₂ G)))
          where
            L₂ = filterᵇ (λ j → not (wj (vop (opSig s (just o)) rsx (cx ∷ [])) j)) (rsI ls isx)

        -- (H6) a test: its operands' stretch (by the run handed in), then the compare block
        RunP : SV → ∀ {A} → MV A → ℕ → ∀ frm bl st → Env → Mem → List ℕ → Set
        RunP sx x c frm bl st e₀ m ls = ∀ {isx rsx cx} → svCE sx en c ≡ just (isx , rsx , cx) → ∀ k′ → XP frm bl k′ st e₀ m c x isx rsx cx ls

        cmpPP : ∀ s {sx} {x : MV ⌜ sdom s ⌝} → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → testS s ≡ true
              → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
              → ∀ c {is rs c′} → svOp s (svCL s sx en c) ≡ just (is , rs , c′)
              → ∀ {e₀ m ls} → Pre e₀ m c ls → ∀ frm bl k st → RunP sx x c frm bl st e₀ m ls
              → XP frm bl k st e₀ m c w is rs c′ ls
        cmpPP s {sx} {x} eo ts eB ew c q {e₀} {m} {ls} P frm bl k st rx = by (clv s sx) q
          where
            T = testV s ts
            o = TestV.o T
            by : CLv s sx → svOp s (svCL s sx en c) ≡ just _ → XP frm bl k st e₀ m c _ _ _ _ ls
            by (cl-sw l b hsw) _ = ⊥-elim (t≢f (trans (sym hsw) (TestV.nsw T)))
            by (cl-no hc) q′ = byX (svCE sx en c) refl (trans (cong (svOp s) (sym (hc en c))) q′)
              where
                byX : ∀ rx′ → svCE sx en c ≡ rx′ → svOp s rx′ ≡ just _ → XP frm bl k st e₀ m c _ _ _ _ ls
                byX nothing _ ()
                byX (just (isx , rsx , cx)) eqx q″ =
                  just-outP (trans (sym (cong (λ mo → svOpC (opCode s rsx cx mo) isx) (TestV.ec T))) q″)
                    (cmpXP s o P (rx eqx (seqI (skI (rsI ls isx) (vop (opSig s (just o)) rsx (cx ∷ []) ∷ vnz (suc cx) cx ∷ [])) k))
                           eo (TestV.ec T) (TestV.pw T) (TestV.fv T eB ew))

        private
          ec-of : ∀ s → plainS s ≡ true → cmpOf s ≡ nothing
          ec-of s ps = isn (cmpOf s) (∧₁ _ ps)
          pw-of : ∀ s → plainS s ≡ true → pureW s ≡ true
          pw-of s ps = ∧₁ (pureW s) (∧₂ (Data.Maybe.Base.is-nothing (cmpOf s)) ps)
          pws-of : ∀ s → plainS s ≡ true → isW (scod s) ≡ true
          pws-of s ps = ∧₂ (pureW s) (∧₂ (Data.Maybe.Base.is-nothing (cmpOf s)) ps)

        mutual
          -- ★★ THE EXPRESSION'S RUN, ITS FIELDS' LOADS SUNK
          xrunP : ∀ {e A} {v : MV A} → Mt (σS ss) e A v → ∀ c {is rs c′} → svCE e en c ≡ just (is , rs , c′) → plainE e ≡ true
                → VarsIn R e → ∀ {e₀ m ls} → Pre e₀ m c ls → ∀ frm bl k st → XP frm bl k st e₀ m c v is rs c′ ls
          xrunP m-unit c refl _ _ P frm bl k st = unitP P
          xrunP (m-pair {a = a} ma mb) c q pl (ra , rb) P frm bl k st = pairCP ma mb c _ refl q (∧₁ (plainE a) pl) (∧₂ (plainE a) pl) ra rb P frm bl k st
          xrunP (m-var {k = kv} sv) c q _ rk P frm bl k st = varCP sv rk c (en kv) refl q P frm bl k st
          xrunP (m-lit {z = z}) c refl _ _ P frm bl k st = litP z P
          xrunP (m-op {s = s} {sx = sx} eB mt eo ew) c q pl rx {ls = ls} P frm bl k st = byT (plainS s) refl
            where
              pt = ∧₁ (plainS s ∨ testS s) pl
              px = ∧₂ (plainS s ∨ testS s) pl
              byT : ∀ b → plainS s ≡ b → XP frm bl k st _ _ c _ _ _ _ _
              byT false eP = cmpPP s {sx} eo (∨-r (plainS s) eP pt) eB ew c q P frm bl k st (λ eqx k′ → xrunP mt c eqx px rx P frm bl k′ st)
              byT true  ps = by (clv s sx) q
               where
                by : CLv s sx → svOp s (svCL s sx en c) ≡ just _ → XP frm bl k st _ _ c _ _ _ _ _
                by (cl-no hc)      q′ = opPP s mt eo ps px eB ew c (svCE sx en c) refl (trans (cong (svOp s) (sym (hc en c))) q′) rx P frm bl k st
                by (cl-sw l b hsw) q′ = swCP s l b hsw refl refl mt eo ps px eB ew c
                                          (trans (cong (λ t → svOp s (if t then svC2 (svCE b en c) (sv-lit l) en else svC2 (svCE (sv-lit l) en c) b en)) (sym hsw)) q′)
                                          (proj₂ rx) P frm bl k st
          xrunP (m-inl _)   c () _ _ P frm bl k st
          xrunP (m-inr _)   c () _ _ P frm bl k st
          xrunP m-hidden    c () _ _ P frm bl k st
          xrunP (m-app _ _ _)    c () _ _ P frm bl k st
          xrunP (m-lam1 _)  c () _ _ P frm bl k st
          xrunP (m-lamω _)  c () _ _ P frm bl k st
          xrunP (m-lamωᶜ _) c () _ _ P frm bl k st
          xrunP (m-ct _)    c () _ _ P frm bl k st
          xrunP (m-in _)    c () _ _ P frm bl k st
          xrunP (m-condˡ _ _) c () _ _ P frm bl k st
          xrunP (m-condʳ _ _) c () _ _ P frm bl k st

          swCP : ∀ s {bl′} (l : Lit bl′) b → (isAdd s ∨ isMul s) ≡ true → ∀ {D} {xD : MV D} {x : MV ⌜ sdom s ⌝} (eD : ⌜ sdom s ⌝ ≡ D)
               → subst MV eD x ≡ xD → Mt (σS ss) (sv-pair (sv-lit l) b) D xD
               → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → plainS s ≡ true → plainE b ≡ true
               → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
               → ∀ c {is rs c′} → svOp s (svC2 (svCE b en c) (sv-lit l) en) ≡ just (is , rs , c′)
               → VarsIn R b → ∀ {e₀ m ls} → Pre e₀ m c ls → ∀ frm bl k st → XP frm bl k st e₀ m c w is rs c′ ls
          swCP s l b hsw eD ex (m-pair m-lit mb) eo ps pb eB ew c q rb {e₀} {m} {ls} P frm bl k st = byB (svCE b en c) refl q
            where
              SW = swapOp s hsw l eD ex eo
              byB : ∀ rb → svCE b en c ≡ rb → svOp s (svC2 rb (sv-lit l) en) ≡ just _ → XP frm bl k st e₀ m c _ _ _ _ ls
              byB nothing _ ()
              byB (just (isb , rsb , cb)) eqb q′ =
                just-outP (trans (sym (cong (λ mo → svOpC (opCode s (rsb ++ cb ∷ []) (suc cb) mo) (isb ++ vlit cb l ∷ [])) (ec-of s ps))) q′)
                  (opXP s P (revalP Pr (proj₂ (proj₂ SW))) (proj₁ (proj₂ SW)) (ec-of s ps) (pw-of s ps) (pws-of s ps) eB ew)
                where
                  iv  = vop s (rsb ++ cb ∷ []) (proj₁ (freshV (wsz ⌜ scod s ⌝) (suc cb)))
                  kop = seqI (skI (rsI ls (isb ++ vlit cb l ∷ [])) (iv ∷ [])) k
                  Ob  = xrunP mb c eqb pb rb P frm bl (seqI (skI (rsI ls isb) (vlit cb l ∷ [])) kop) st
                  Pr  = pairXP Ob (litP l (pre-next P Ob))

          opPP : ∀ s {sx} {x : MV ⌜ sdom s ⌝} → Mt (σS ss) sx ⌜ sdom s ⌝ x
               → ∀ {y₀} → opF s (toF (sdom s) (er x)) ≡ ret y₀ → plainS s ≡ true → plainE sx ≡ true
               → ∀ {B} (eB : ⌜ scod s ⌝ ≡ B) {w : MV B} → er w ≡ er (subst MV eB (mvF (scod s) y₀))
               → ∀ c {is rs c′} → ∀ rx → svCE sx en c ≡ rx → svOp s rx ≡ just (is , rs , c′)
               → VarsIn R sx → ∀ {e₀ m ls} → Pre e₀ m c ls → ∀ frm bl k st → XP frm bl k st e₀ m c w is rs c′ ls
          opPP s mt eo ps px eB ew c nothing _ () _ P frm bl k st
          opPP s {x = x} mt eo ps px eB ew c (just (isx , rsx , cx)) eqx q vx {ls = ls} P frm bl k st =
            just-outP (trans (sym (cong (λ mo → svOpC (opCode s rsx cx mo) isx) (ec-of s ps))) q)
              (opXP s P (xrunP mt c eqx px vx P frm bl (seqI (skI (rsI ls isx) (vop s rsx (proj₁ (freshV (wsz ⌜ scod s ⌝) cx)) ∷ [])) k) st)
                    eo (ec-of s ps) (pw-of s ps) (pws-of s ps) eB ew)

          pairCP : ∀ {a b A B} {va : MV A} {vb : MV B} → Mt (σS ss) a A va → Mt (σS ss) b B vb
                 → ∀ c {is rs c′} → ∀ ra → svCE a en c ≡ ra → svC2 ra b en ≡ just (is , rs , c′) → plainE a ≡ true → plainE b ≡ true
                 → VarsIn R a → VarsIn R b → ∀ {e₀ m ls} → Pre e₀ m c ls → ∀ frm bl k st → XP frm bl k st e₀ m c (mpair va vb) is rs c′ ls
          pairCP ma mb c nothing _ () pa pb _ _ P frm bl k st
          pairCP {b = b} ma mb c (just (isa , rsa , ca)) eqa q pa pb ra rb P frm bl k st =
            pairBP ma mb c eqa (svCE b en ca) refl q pa pb ra rb P frm bl k st

          pairBP : ∀ {a b A B} {va : MV A} {vb : MV B} → Mt (σS ss) a A va → Mt (σS ss) b B vb
                 → ∀ c {isa rsa ca is rs c′} → svCE a en c ≡ just (isa , rsa , ca) → ∀ rb → svCE b en ca ≡ rb
                 → svCat isa rsa rb ≡ just (is , rs , c′) → plainE a ≡ true → plainE b ≡ true
                 → VarsIn R a → VarsIn R b → ∀ {e₀ m ls} → Pre e₀ m c ls → ∀ frm bl k st → XP frm bl k st e₀ m c (mpair va vb) is rs c′ ls
          pairBP ma mb c eqa nothing _ () pa pb _ _ P frm bl k st
          pairBP ma mb c {isa} {rsa} {ca} eqa (just (isb , rsb , cb)) eqb refl pa pb ra rb {ls = ls} P frm bl k st =
            pairXP Oa (xrunP mb ca eqb pb rb (pre-next P Oa) frm bl k st)
            where
              Oa = xrunP ma c eqa pa ra P frm bl (seqI (skI (rsI ls isa) isb) k) st

          varCP : ∀ {kv A} {v : MV A} → σS₀ ss kv A (er v) → R kv → ∀ c {is rs c′} → ∀ mx → en kv ≡ mx → svVar mx c ≡ just (is , rs , c′)
                → ∀ {e₀ m ls} → Pre e₀ m c ls → ∀ frm bl k st → XP frm bl k st e₀ m c v is rs c′ ls
          varCP sv rk c nothing _ () P frm bl k st
          varCP (_ , (b , hv) , mb′ , at) rk c (just n) ek refl {e₀} {m} P frm bl k st = record
            { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; ws = wordOf hv ∷ [] ; pg = Pre.envp P rk mb′ ek ∷ [] ; val = varW at
            ; keep = λ _ _ _ → refl ; ldk = Pre.ldok P ; ro = ro-refl m ; tr = tr-0 ; rsB = Pre.bel P ek ∷ [] ; up = Data.Nat.Properties.≤-refl }

        -- ★★ THE WHOLE: the code with its loads sunk (`TR.sinkL`), the leftover loads after it run: the answer's words in
        -- its names, every field loaded
        record XS (frm : ℕ) (bl : List (VBlock ℕ)) (k : VCode ℕ) (st : List Susp) (e₀ : Env) (m : Mem) (c : ℕ)
                  {A} (v : MV A) (is : List (VIns ℕ)) (rs : List ℕ) (c′ : ℕ) (ls : List ℕ) : Set where
          field
            N    : ℕ
            e′   : Env
            m′   : Mem
            run  : stepsS Pv N (vstate frm bl (seqI (TR.sinkL (map ldF ls) is) k) e₀ m st) ≡ vstate frm bl k e′ m′ st
            ws   : List W
            get  : gets e′ rs ≡ just ws
            val  : ∀ {rd} → VW rd v ws
            keep : ∀ n → n < c → NF n → e′ n ≡ e₀ n
            ldk  : LdOK e′ []
            pgS  : PG e′ rs ws
            ro   : RO m m′
            tr   : Tr N (vstate frm bl (seqI (TR.sinkL (map ldF ls) is) k) e₀ m st)
            rsB  : All (_< c′) rs
            up   : c ≤ c′

        xrunS : ∀ {e A} {v : MV A} → Mt (σS ss) e A v → ∀ c {is rs c′} → svCE e en c ≡ just (is , rs , c′) → plainE e ≡ true
              → VarsIn R e → ∀ {e₀ m ls} → Pre e₀ m c ls → ∀ frm bl k st → XS frm bl k st e₀ m c v is rs c′ ls
        xrunS d c {is} {rs} {c′} eq pl vr {e₀} {m} {ls} P frm bl k st = record
          { N = XP.N O + length ls′ ; e′ = LdOut.e′ LR ; m′ = LdOut.m′ LR
          ; run = trans (cong (λ cd → stepsS Pv (XP.N O + length ls′) (vstate frm bl cd e₀ m st)) CD)
                    (trans (steps-+ (XP.N O) (length ls′) _) (trans (cong (stepsS Pv (length ls′)) (XP.run O)) (LdOut.run LR)))
          ; ws = XP.ws O
          ; get = pg-gets (XP.pg O) lold (λ jp _ → all-ld jp)
          ; val = XP.val O
          ; keep = λ n lt nf → trans (lold n nf) (XP.keep O n lt nf)
          ; ldk = λ jp _ → all-ld jp
          ; pgS = pg-keep (XP.pg O) (XP.rsB O) (λ n _ nf → lold n nf)
          ; ro = ro-trans (XP.ro O) (LdOut.ro LR)
          ; tr = subst (λ cd → Tr (XP.N O + length ls′) (vstate frm bl cd e₀ m st)) (sym CD)
                   (tr-+ (XP.tr O) (subst (Tr (length ls′)) (sym (XP.run O)) (LdOut.tr LR)))
          ; rsB = XP.rsB O ; up = XP.up O }
          where
            ls′ = rsI ls is
            O  = xrunP d c eq pl vr P frm bl (seqI (map ldF ls′) k) st
            P′ = pre-next P O
            LR = ld-run frm bl k st (XP.e′ O) (XP.m′ O) ls′ (Pre.lsP P′) (Pre.ptr P′)
                        (λ jm → Pre.xnf P′ (p0fa (Data.List.Relation.Unary.All.lookup (Pre.lsP P′) jm))) (Pre.cw P′) (Pre.hlt P′)
            lold : ∀ n → NF n → LdOut.e′ LR n ≡ XP.e′ O n
            lold n nf = LdOut.old LR n (λ jm → nf (p0fa (Data.List.Relation.Unary.All.lookup (Pre.lsP P′) jm)))
            all-ld : ∀ {j} → j ∈ P0 → LdOut.e′ LR (fb + j) ≡ just (fw j)
            all-ld {j} jp = by (Data.List.Membership.DecPropositional._∈?_ Data.Nat._≟_ j ls′)
              where
                by : Relation.Nullary.Dec (j ∈ ls′) → LdOut.e′ LR (fb + j) ≡ just (fw j)
                by (Relation.Nullary.yes jl) = LdOut.hit LR jl
                by (Relation.Nullary.no nl)  = trans (LdOut.old LR (fb + j) (λ jm eq → nl (subst (_∈ ls′) (sym (fb-inj eq)) jm))) (XP.ldk O jp nl)
            CD : seqI (TR.sinkL (map ldF ls) is) k ≡ seqI (skI ls is) (seqI (map ldF ls′) k)
            CD = trans (cong (λ is′ → seqI is′ k) (sink-split ls is)) (seqI-++ (skI ls is) (map ldF ls′) k)

    ------------------------------------------------------------------
    -- the symbols an expression reads (`readsF`)
    ------------------------------------------------------------------

    any-sound : ∀ {k} xs → any (k ≡ᵇ_) xs ≡ true → k ∈ xs
    any-sound {k} (x ∷ xs) q = by (k ≡ᵇ x) refl
      where
        by : ∀ t → (k ≡ᵇ x) ≡ t → k ∈ x ∷ xs
        by true  e = here (Data.Nat.Properties.≡ᵇ⇒≡ k x (subst Data.Bool.Base.T (sym e) tt))
        by false e = there (any-sound xs (trans (sym (cong (_∨ any (k ≡ᵇ_) xs) e)) q))

    any-false : ∀ {k} xs → ¬ (k ∈ xs) → any (k ≡ᵇ_) xs ≡ false
    any-false {k} [] _ = refl
    any-false {k} (x ∷ xs) nk = by (k ≡ᵇ x) refl
      where
        by : ∀ t → (k ≡ᵇ x) ≡ t → (k ≡ᵇ x) ∨ any (k ≡ᵇ_) xs ≡ false
        by true  e = ⊥-elim (nk (here (Data.Nat.Properties.≡ᵇ⇒≡ k x (subst Data.Bool.Base.T (sym e) tt))))
        by false e = trans (cong (_∨ any (k ≡ᵇ_) xs) e) (any-false xs (λ m → nk (there m)))

    filter-out : ∀ {A : Set} {x : A} (p : A → Bool) xs → x ∈ filterᵇ p xs → (x ∈ xs) × (p x ≡ true)
    filter-out p (y ∷ ys) m = by (p y) refl (subst (_ ∈_) (filterᵇ-∷ p y ys) m)
      where
        by : ∀ t → p y ≡ t → _ ∈ (if t then y ∷ filterᵇ p ys else filterᵇ p ys) → (_ ∈ y ∷ ys) × (p _ ≡ true)
        by true  e (here refl) = here refl , e
        by true  e (there m′)  = let (a , b) = filter-out p ys m′ in there a , b
        by false e m′          = let (a , b) = filter-out p ys m′ in there a , b

    rf-mono : ∀ e acc {k} → k ∈ acc → k ∈ readsF e acc
    rf-mono (sv-var i) acc {k} m = by (any (i ≡ᵇ_) acc)
      where
        by : ∀ t → k ∈ (if t then acc else acc ++ i ∷ [])
        by true  = m
        by false = ∈-++⁺ˡ m
    rf-mono (sv-pair a b) acc m = rf-mono b _ (rf-mono a acc m)
    rf-mono (sv-op s a)   acc m = rf-mono a acc m
    rf-mono sv-unit acc m = m
    rf-mono (sv-inl _) acc m = m
    rf-mono (sv-inr _) acc m = m
    rf-mono sv-hidden acc m = m
    rf-mono (sv-lit _) acc m = m
    rf-mono (sv-lam1 _ _ _) acc m = m
    rf-mono (sv-lamω _ _ _) acc m = m
    rf-mono (sv-lamωᶜ _ _ _) acc m = m
    rf-mono (sv-ct _) acc m = m
    rf-mono (sv-in _) acc m = m
    rf-mono (sv-cond _ _ _) acc m = m
    rf-mono (sv-app _ _) acc m = m

    rf-var : ∀ i acc → i ∈ readsF (sv-var i) acc
    rf-var i acc = by (any (i ≡ᵇ_) acc) refl
      where
        by : ∀ t → any (i ≡ᵇ_) acc ≡ t → i ∈ (if t then acc else acc ++ i ∷ [])
        by true  q = any-sound acc q
        by false q = ∈-++⁺ʳ acc (here refl)

    vin-mono : ∀ {R R′ : ℕ → Set} → (∀ {k} → R k → R′ k) → ∀ e → VarsIn R e → VarsIn R′ e
    vin-mono f (sv-var k) r = f r
    vin-mono f (sv-pair a b) (ra , rb) = vin-mono f a ra , vin-mono f b rb
    vin-mono f (sv-op s a) r = vin-mono f a r
    vin-mono f sv-unit r = tt
    vin-mono f (sv-inl _) r = tt
    vin-mono f (sv-inr _) r = tt
    vin-mono f sv-hidden r = tt
    vin-mono f (sv-lit _) r = tt
    vin-mono f (sv-lam1 _ _ _) r = tt
    vin-mono f (sv-lamω _ _ _) r = tt
    vin-mono f (sv-lamωᶜ _ _ _) r = tt
    vin-mono f (sv-ct _) r = tt
    vin-mono f (sv-in _) r = tt
    vin-mono f (sv-cond _ _ _) r = tt
    vin-mono f (sv-app _ _) r = tt

    rf-vars : ∀ e acc → VarsIn (λ k → k ∈ readsF e acc) e
    rf-vars (sv-var i) acc = rf-var i acc
    rf-vars (sv-pair a b) acc = vin-mono (rf-mono b (readsF a acc)) a (rf-vars a acc) , rf-vars b (readsF a acc)
    rf-vars (sv-op s a) acc = rf-vars a acc
    rf-vars sv-unit acc = tt
    rf-vars (sv-inl _) acc = tt
    rf-vars (sv-inr _) acc = tt
    rf-vars sv-hidden acc = tt
    rf-vars (sv-lit _) acc = tt
    rf-vars (sv-lam1 _ _ _) acc = tt
    rf-vars (sv-lamω _ _ _) acc = tt
    rf-vars (sv-lamωᶜ _ _ _) acc = tt
    rf-vars (sv-ct _) acc = tt
    rf-vars (sv-in _) acc = tt
    rf-vars (sv-cond _ _ _) acc = tt
    rf-vars (sv-app _ _) acc = tt

    -- (a symbol a derivation reads is one of its symbols)
    rf-keys : ∀ {ss e A v} → Mt (σS ss) e A v → ∀ acc {k} → k ∈ readsF e acc → (k ∈ acc) ⊎ (Σ BH λ bh → (k , bh) ∈ ss)
    rf-keys (m-var {k = kv} (_ , bh , mb , _)) acc {k} m = by (any (kv ≡ᵇ_) acc) m
      where
        by : ∀ t → k ∈ (if t then acc else acc ++ kv ∷ []) → (k ∈ acc) ⊎ (Σ BH λ bh → (k , bh) ∈ _)
        by true  m′ = inj₁ m′
        by false m′ = byS (∈-++⁻ acc m′)
          where
            byS : (k ∈ acc) ⊎ (k ∈ kv ∷ []) → (k ∈ acc) ⊎ (Σ BH λ bh → (k , bh) ∈ _)
            byS (inj₁ a) = inj₁ a
            byS (inj₂ (here refl)) = inj₂ (bh , mb)
    rf-keys (m-pair {a = a} ma mb) acc m = byB (rf-keys mb (readsF a acc) m)
      where
        byB : _ ⊎ _ → _
        byB (inj₁ ma′) = rf-keys ma acc ma′
        byB (inj₂ k)   = inj₂ k
    rf-keys (m-op eB mt eo ew) acc m = rf-keys mt acc m
    rf-keys m-unit acc m = inj₁ m
    rf-keys m-lit acc m = inj₁ m
    rf-keys (m-inl _) acc m = inj₁ m
    rf-keys (m-inr _) acc m = inj₁ m
    rf-keys m-hidden acc m = inj₁ m
    rf-keys (m-lam1 _) acc m = inj₁ m
    rf-keys (m-lamω _) acc m = inj₁ m
    rf-keys (m-lamωᶜ _) acc m = inj₁ m
    rf-keys (m-ct _) acc m = inj₁ m
    rf-keys (m-in _) acc m = inj₁ m
    rf-keys (m-condˡ _ _) acc m = inj₁ m
    rf-keys (m-condʳ _ _) acc m = inj₁ m

    ------------------------------------------------------------------
    -- ★★ A LIST OF EXPRESSIONS' WORDS (`TR.words`): each its code with its new fields' loads sunk
    ------------------------------------------------------------------

    -- (`Rd`: the symbols the expressions read)
    module Words (FA : List ℕ) (lok : LitOK) (oV : OpC) (ss : Syms) (hs : List ℕ) (Rd : ℕ → Set) where
      en : ℕ → Maybe ℕ
      en = TR.env fb hs

      NFa : ℕ → Set
      NFa n = ∀ {j} → j ∈ FA → ¬ (n ≡ fb + j)

      -- the fields loaded after the expressions
      haveOf : List ℕ → List SV → List ℕ
      haveOf have []       = have
      haveOf have (e ∷ es) = haveOf (have ++ TR.newOf have e) es

      have-sub : ∀ have es {j} → j ∈ have → j ∈ haveOf have es
      have-sub have []       m = m
      have-sub have (e ∷ es) m = have-sub (have ++ TR.newOf have e) es (∈-++⁺ˡ m)

      record WPre (e₀ : Env) (m : Mem) (fr : ℕ) (have : List ℕ) : Set where
        field
          hf    : ∀ {j} → j ∈ have → e₀ (fb + j) ≡ just (fw j)
          hFA   : All (_∈ FA) have
          sym-f : ∀ {k b h} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ true → (fw k ≡ wordOf h) × (k ∈ FA)
          sym-n : ∀ {k b h n} → (k , (b , h)) ∈ ss → Rd k → (k Data.Nat.<ᵇ TR.a₀) ≡ false → en k ≡ just n → (e₀ n ≡ just (wordOf h)) × NFa n
          bel   : BelowE en fr
          fbb   : ∀ {j} → j ∈ FA → fb + j < fr
          ptr   : e₀ xT ≡ just (cellPtr ci)
          xnf   : NFa xT
          xlt   : xT < fr
          cw    : ∀ {j} → j ∈ FA → LocState.heapMem (Mem.loc m) (cellLoc ci (cellOff wC j)) ≡ just (fw j)
          hlt   : LocState.halted (Mem.loc m) ≡ false

      -- the names: a word's, or a loaded field's
      data PGs (e : Env) (hv : List ℕ) : List ℕ → List W → Set where
        []  : PGs e hv [] []
        _∷_ : ∀ {r rs w ws} → ((e r ≡ just w × NFa r) ⊎ (Σ ℕ λ j → (r ≡ fb + j) × (j ∈ hv) × (fw j ≡ w))) → PGs e hv rs ws
            → PGs e hv (r ∷ rs) (w ∷ ws)

      record WOut (frm : ℕ) (bl : List (VBlock ℕ)) (k : VCode ℕ) (st : List Susp) (e₀ : Env) (m : Mem) (fr : ℕ)
                  (avs : List (Σ LTy MV)) (is : List (VIns ℕ)) (rs : List ℕ) (fr′ : ℕ) (hv : List ℕ) : Set where
        field
          N    : ℕ
          e′   : Env
          m′   : Mem
          run  : stepsS Pv N (vstate frm bl (seqI is k) e₀ m st) ≡ vstate frm bl k e′ m′ st
          ws   : List W
          pgs  : PGs e′ hv rs ws
          vals : VWs avs ws
          keep : ∀ n → n < fr → NFa n → e′ n ≡ e₀ n
          ldk  : ∀ {j} → j ∈ hv → e′ (fb + j) ≡ just (fw j)
          hFA′ : All (_∈ FA) hv
          ro   : RO m m′
          tr   : Tr N (vstate frm bl (seqI is k) e₀ m st)
          rsB  : All (_< fr′) rs
          up   : fr ≤ fr′

      -- ★ the names' words
      wout-gets : ∀ {frm bl k st e₀ m fr avs is rs fr′ hv} (O : WOut frm bl k st e₀ m fr avs is rs fr′ hv) → gets (WOut.e′ O) rs ≡ just (WOut.ws O)
      wout-gets O = go (WOut.pgs O)
        where
          go : ∀ {rs ws} → PGs (WOut.e′ O) _ rs ws → gets (WOut.e′ O) rs ≡ just ws
          go [] = refl
          go (_∷_ {r} {rs} (inj₁ (er , _)) p) = gets-∷ (WOut.e′ O) r rs er (go p)
          go (_∷_ {rs = rs} (inj₂ (j , refl , jh , fwj)) p) = gets-∷ (WOut.e′ O) _ rs (trans (WOut.ldk O jh) (cong just fwj)) (go p)

      -- (a field this expression reads is the node's)
      private
        p0fa-of : ∀ have e {A} {v : MV A} → Mt (σS ss) e A v → (∀ {k} → k ∈ readsF e [] → Rd k) → ∀ {e₀ m fr} → WPre e₀ m fr have
                → ∀ {j} → j ∈ have ++ TR.newOf have e → j ∈ FA
        p0fa-of have e d re P {j} m = by (∈-++⁻ have m)
          where
            by : (j ∈ have) ⊎ (j ∈ TR.newOf have e) → j ∈ FA
            by (inj₁ mh) = Data.List.Relation.Unary.All.lookup (WPre.hFA P) mh
            by (inj₂ mn) = byK (rf-keys d [] (proj₁ fo))
              where
                fo = filter-out (λ i → (i Data.Nat.<ᵇ TR.a₀) ∧ not (any (i ≡ᵇ_) have)) (readsF e []) mn
                byK : (j ∈ []) ⊎ (Σ BH λ bh → (j , bh) ∈ ss) → j ∈ FA
                byK (inj₁ ())
                byK (inj₂ ((b , h) , mk)) = proj₂ (WPre.sym-f P mk (re (proj₁ fo)) (∧₁ (j Data.Nat.<ᵇ TR.a₀) (proj₂ fo)))

        just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
        just-inj refl = refl

      mutual
        wordsRun : ∀ have es avs fr {is rs fr′} → Mts ss es avs → All (λ e → plainE e ≡ true) es → All (λ e → ∀ {k} → k ∈ readsF e [] → Rd k) es
                 → TR.words fb hs have es fr ≡ just (is , rs , fr′)
                 → ∀ {e₀ m} → WPre e₀ m fr have → ∀ frm bl k st → WOut frm bl k st e₀ m fr avs is rs fr′ (haveOf have es)
        wordsRun have [] [] fr Mts.[] [] [] refl {e₀} {m} P frm bl k st = record
          { N = 0 ; e′ = e₀ ; m′ = m ; run = refl ; ws = [] ; pgs = [] ; vals = [] ; keep = λ _ _ _ → refl ; ldk = WPre.hf P
          ; hFA′ = WPre.hFA P ; ro = ro-refl m ; tr = tr-0 ; rsB = [] ; up = Data.Nat.Properties.≤-refl }
        wordsRun have (e ∷ es) ((A , v) ∷ avs) fr (d Mts.∷ ds) (pe ∷ pes) (re ∷ res) q P frm bl k st =
          wCons have e es v avs fr d ds pe pes re res (svCE e en fr) refl q P frm bl k st

        wCons : ∀ have e es {A} (v : MV A) avs fr {is rs fr′} → Mt (σS ss) e A v → Mts ss es avs → plainE e ≡ true
              → All (λ e → plainE e ≡ true) es → (∀ {k} → k ∈ readsF e [] → Rd k) → All (λ e → ∀ {k} → k ∈ readsF e [] → Rd k) es
              → ∀ r → svCE e en fr ≡ r → TR.oneW fb hs have e es r ≡ just (is , rs , fr′)
              → ∀ {e₀ m} → WPre e₀ m fr have → ∀ frm bl k st
              → WOut frm bl k st e₀ m fr ((A , v) ∷ avs) is rs fr′ (haveOf (have ++ TR.newOf have e) es)
        wCons have e es v avs fr d ds pe pes re res nothing _ () P frm bl k st
        wCons have e es v avs fr d ds pe pes re res (just (is₁ , [] , fr₁)) _ () P frm bl k st
        wCons have e es v avs fr d ds pe pes re res (just (is₁ , v₁ ∷ v₂ ∷ vs , fr₁)) _ () P frm bl k st
        wCons have e es v avs fr d ds pe pes re res (just (is₁ , v₁ ∷ [] , fr₁)) eq q P frm bl k st =
          wRest have e es v avs fr d ds pe pes re res is₁ v₁ fr₁ eq (TR.words fb hs (have ++ TR.newOf have e) es fr₁) refl q P frm bl k st

        wRest : ∀ have e es {A} (v : MV A) avs fr {is rs fr′} → Mt (σS ss) e A v → Mts ss es avs → plainE e ≡ true
              → All (λ e → plainE e ≡ true) es → (∀ {k} → k ∈ readsF e [] → Rd k) → All (λ e → ∀ {k} → k ∈ readsF e [] → Rd k) es
              → ∀ is₁ v₁ fr₁ → svCE e en fr ≡ just (is₁ , v₁ ∷ [] , fr₁)
              → ∀ r → TR.words fb hs (have ++ TR.newOf have e) es fr₁ ≡ r
              → Data.Maybe.Base.map (λ q → TR.sinkL (map ldF (TR.newOf have e)) is₁ ++ proj₁ q , v₁ ∷ proj₁ (proj₂ q) , proj₂ (proj₂ q)) r
                ≡ just (is , rs , fr′)
              → ∀ {e₀ m} → WPre e₀ m fr have → ∀ frm bl k st
              → WOut frm bl k st e₀ m fr ((A , v) ∷ avs) is rs fr′ (haveOf (have ++ TR.newOf have e) es)
        wRest have e es v avs fr d ds pe pes re res is₁ v₁ fr₁ eq nothing _ () P frm bl k st
        wRest have e es {A} v avs fr d ds pe pes re res is₁ v₁ fr₁ eq (just (is₂ , rs₂ , fr₂)) eqr refl {e₀} {m} P frm bl k st = record
          { N = XS.N O + WOut.N R ; e′ = WOut.e′ R ; m′ = WOut.m′ R
          ; run = trans (cong (λ cd → stepsS Pv (XS.N O + WOut.N R) (vstate frm bl cd e₀ m st)) (seqI-++ (TR.sinkL (map ldF new) is₁) is₂ k))
                    (trans (steps-+ (XS.N O) (WOut.N R) _) (trans (cong (stepsS Pv (WOut.N R)) (XS.run O)) (WOut.run R)))
          ; ws = proj₁ H1 ∷ WOut.ws R
          ; pgs = hd′ (proj₂ (proj₂ H1)) ∷ WOut.pgs R
          ; vals = (λ {rd} → subst (VW rd v) (proj₁ (proj₂ H1)) (XS.val O)) ∷ WOut.vals R
          ; keep = λ n lt nf → trans (WOut.keep R n (Data.Nat.Properties.<-≤-trans lt (XS.up O)) nf) (XS.keep O n lt nf)
          ; ldk = WOut.ldk R
          ; hFA′ = WOut.hFA′ R
          ; ro = ro-trans (XS.ro O) (WOut.ro R)
          ; tr = subst (λ cd → Tr (XS.N O + WOut.N R) (vstate frm bl cd e₀ m st)) (sym (seqI-++ (TR.sinkL (map ldF new) is₁) is₂ k))
                   (tr-+ (XS.tr O) (subst (Tr (WOut.N R)) (sym (XS.run O)) (WOut.tr R)))
          ; rsB = Data.Nat.Properties.<-≤-trans (rsB1 (XS.rsB O)) (WOut.up R) ∷ WOut.rsB R
          ; up = Data.Nat.Properties.≤-trans (XS.up O) (WOut.up R) }
          where
            new = TR.newOf have e
            P0  = have ++ new
            p0fa : ∀ {j} → j ∈ P0 → j ∈ FA
            p0fa = p0fa-of have e d re P
            module X = Fields.XR FA P0 p0fa lok (λ {s} {x} {y₀} → oV {s} {x} {y₀}) ss en (λ k → k ∈ readsF e [])
            open X using (XS)
            pre : X.Pre e₀ m fr new
            pre = record
              { envp = envp′
              ; bel = WPre.bel P ; fbb = WPre.fbb P
              ; ldok = λ {j} jp nj → byL (∈-++⁻ have jp) nj
              ; lsP = Data.List.Relation.Unary.All.tabulate (λ jm → ∈-++⁺ʳ have jm)
              ; ptr = WPre.ptr P ; xnf = WPre.xnf P ; xlt = WPre.xlt P
              ; cw = λ jp → WPre.cw P (p0fa jp) ; hlt = WPre.hlt P }
              where
                byL : ∀ {j} → (j ∈ have) ⊎ (j ∈ new) → ¬ (j ∈ new) → e₀ (fb + j) ≡ just (fw j)
                byL (inj₁ mh) _  = WPre.hf P mh
                byL (inj₂ mn) nn = ⊥-elim (nn mn)
                envp′ : X.EnvP e₀
                envp′ {k} {b} {h} {n} rk mb ek = byK (k Data.Nat.<ᵇ TR.a₀) refl
                  where
                    byK : ∀ t → (k Data.Nat.<ᵇ TR.a₀) ≡ t → X.PGr e₀ n (wordOf h)
                    byK false qf = let (en′ , nf) = WPre.sym-n P mb (re rk) qf ek in inj₁ (en′ , nf)
                    byK true  qt = inj₂ (k , just-inj (trans (sym ek) (cong (λ t → if t then just (fb + k) else (if k Data.Nat.<ᵇ TR.b₀ then just (TR.sym + k) else TR.heldAt hs (k Data.Nat.∸ TR.b₀))) qt)) , kin , proj₁ (WPre.sym-f P mb (re rk) qt))
                      where
                        kin : k ∈ P0
                        kin = byH (Data.List.Membership.DecPropositional._∈?_ Data.Nat._≟_ k have)
                          where
                            byH : Relation.Nullary.Dec (k ∈ have) → k ∈ P0
                            byH (Relation.Nullary.yes kh) = ∈-++⁺ˡ kh
                            byH (Relation.Nullary.no nh)  =
                              ∈-++⁺ʳ have (filter-in (λ i → (i Data.Nat.<ᵇ TR.a₀) ∧ not (any (i ≡ᵇ_) have)) rk
                                (cong₂ (λ a b → a ∧ not b) qt (any-false have nh)))
            O = X.xrunS d fr eq pe (rf-vars e []) pre frm bl (seqI is₂ k) st
            pre′ : WPre (XS.e′ O) (XS.m′ O) fr₁ P0
            pre′ = record
              { hf = λ jp → XS.ldk O jp (λ ())
              ; hFA = Data.List.Relation.Unary.All.tabulate p0fa
              ; sym-f = WPre.sym-f P
              ; sym-n = λ mb rk qf ek → let (en′ , nf) = WPre.sym-n P mb rk qf ek in trans (XS.keep O _ (WPre.bel P ek) nf) en′ , nf
              ; bel = λ ek → Data.Nat.Properties.<-≤-trans (WPre.bel P ek) (XS.up O)
              ; fbb = λ jp → Data.Nat.Properties.<-≤-trans (WPre.fbb P jp) (XS.up O)
              ; ptr = trans (XS.keep O xT (WPre.xlt P) (WPre.xnf P)) (WPre.ptr P)
              ; xnf = WPre.xnf P
              ; xlt = Data.Nat.Properties.<-≤-trans (WPre.xlt P) (XS.up O)
              ; cw = λ jp → trans (ro-hp (XS.ro O) _) (WPre.cw P jp)
              ; hlt = trans (ro-hlt (XS.ro O)) (WPre.hlt P) }
            R = wordsRun P0 es avs fr₁ ds pes res eqr pre′ frm bl k st
            H1 : Σ W λ w → (XS.ws O ≡ w ∷ []) × X.PGr (XS.e′ O) v₁ w
            H1 = hd (XS.pgS O)
              where
                hd : ∀ {ws} → X.PG (XS.e′ O) (v₁ ∷ []) ws → Σ W λ w → (ws ≡ w ∷ []) × X.PGr (XS.e′ O) v₁ w
                hd (p X.∷ X.[]) = _ , refl , p
            rsB1 : All (_< fr₁) (v₁ ∷ []) → v₁ < fr₁
            rsB1 (l ∷ []) = l
            hd′ : X.PGr (XS.e′ O) v₁ (proj₁ H1)
                → ((WOut.e′ R v₁ ≡ just (proj₁ H1)) × NFa v₁) ⊎ (Σ ℕ λ j → (v₁ ≡ fb + j) × (j ∈ haveOf P0 es) × (fw j ≡ proj₁ H1))
            hd′ (inj₁ (er , nf)) = inj₁ (trans (WOut.keep R v₁ (rsB1 (XS.rsB O)) nf) er , nf)
            hd′ (inj₂ (j , eqj , jp , fwj)) = inj₂ (j , eqj , have-sub P0 es jp , fwj)
