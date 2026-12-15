-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson
------------------------------------------------------------------------
-- Once.LinCore.VCode.Check.Soundness (was `VCheckSound`, T4b):
-- Plan 0.159 R3b D588: THE CHECKER'S SOUNDNESS, from its Bool to the facts
-- the emission's proof uses. `checkF k f col m ≡ true` (`VCode.Compile.Check`) gives:
-- the entry's conflicts apart and its parameters' colours distinct (a callee's
-- `apE`/`pdist`), its names defined before use (`dfE`), and at every call in
-- the function the names live across it outside the registers (`Cross`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Once.Spec.Numerics using (TargetNum)

module Once.LinCore.VCode.Check.Soundness (fmt : TargetNum) where

open import Data.Nat using (ℕ; zero; suc; _+_; _⊓_; _≡ᵇ_; _<ᵇ_; _≤ᵇ_)
open import Data.Maybe using (Maybe; just; nothing)
import Data.Nat.Properties
import Data.Maybe
import Data.List
import Relation.Nullary
open import Once.Spec.Name using (CanonicalName)
open import Once.CCC.Label using (EntryId; e-fn; _≟ᴱ_)
open import Data.Bool using (Bool; true; false; not; _∧_; _∨_; if_then_else_; T)
open import Data.Bool.ListAction using (all)
open import Data.List using (List; []; _∷_; _++_; foldr; concatMap)
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Sum.Base using (inj₁; inj₂)
open import Data.Unit.Base using (tt)
open import Data.Empty using (⊥)
import Relation.Binary.Definitions
import Once.LinCore.VCode.Syntax
import Once.LinCore.VCode.Compile.Emit
import Once.LinCore.VCode.Compile.Check
open import Once.LinCore.Core.FlatTypes using (Lit)
open import Once.CCC.Machine.SMCore using (AbstractInstr)
open import Once.CCC.Machine.SMCore using (RegOps)
open import Once.CCC.FrameSemantics using (FrameSemantics)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; _≢_; refl; sym; cong; subst)
open import Once.LinCore.VCode.Syntax fmt using (VFun; module VFun; VBlock; module VBlock; VCode; VIns; _⨾_; jmp; brt; ret; leave;
  vmov; vld; vst; vaddr; valloc; vfree; vfreec; vlit; vtag; vcode; vop; vnz; vz; vcall; vcallc)
open import Once.LinCore.VCode.Compile.Alloc fmt using (memN; unionN; minusN; pairs; module Walk; lookupL; paramsOf; livesF; blkG; blockAt; graphOf; module Graph)
open import Once.LinCore.VCode.Compile.Check fmt using (apart; checkF; definedF; fixB; subN; module Defd)
open import Once.LinCore.VCode.Emit.Names fmt using (mem-unionʳ; mem-unionˡ)
open import Once.LinCore.VCode.Emit.Placed fmt using (Suffix; here; there; BlockIn; bhere; bthere; Pos)

----------------------------------------------------------------------
-- Bool and list facts
----------------------------------------------------------------------

∧-l : ∀ {a b} → a ∧ b ≡ true → a ≡ true
∧-l {true} _ = refl

∧-r : ∀ {a b} → a ∧ b ≡ true → b ≡ true
∧-r {true} e = e

all-++ : ∀ {A : Set} (p : A → Bool) xs {ys} → all p (xs ++ ys) ≡ true → all p xs ≡ true × all p ys ≡ true
all-++ p []       e = refl , e
all-++ p (x ∷ xs) e = pair (∧-l {p x} e) (all-++ p xs (∧-r {p x} e))
  where
    pair : ∀ {b c d} → b ≡ true → c ≡ true × d ≡ true → b ∧ c ≡ true × d ≡ true
    pair refl (refl , q) = refl , q

private
  eqb : ∀ {a b} → (a ≡ᵇ b) ≡ true → a ≡ b
  eqb {a} {b} e = Data.Nat.Properties.≡ᵇ⇒≡ a b (subst T (sym e) tt)

-- an element's property, from the list's
all-mem : ∀ (p : ℕ → Bool) xs n → all p xs ≡ true → memN n xs ≡ true → p n ≡ true
all-mem p []       n a ()
all-mem p (x ∷ xs) n a m = go (n ≡ᵇ x) refl m
  where
    go : ∀ b → (n ≡ᵇ x) ≡ b → b ∨ memN n xs ≡ true → p n ≡ true
    go true  e _ = subst (λ z → p z ≡ true) (sym (eqb e)) (∧-l {p x} a)
    go false e q = all-mem p xs n (∧-r {p x} a) q

private
  apartE : (ℕ → ℕ) → ℕ × ℕ → Bool
  apartE col e = not (col (proj₁ e) ≡ᵇ col (proj₂ e))

  pairs-in : ∀ col x ys y → all (apartE col) (concatMap (λ y′ → if x ≡ᵇ y′ then [] else (x , y′) ∷ []) ys) ≡ true
           → memN y ys ≡ true → (x ≡ᵇ y) ≡ false → apartE col (x , y) ≡ true
  pairs-in col x []        y a ()
  pairs-in col x (y′ ∷ ys) y a m xy = go (y ≡ᵇ y′) refl m
    where
      h = λ y″ → if x ≡ᵇ y″ then [] else (x , y″) ∷ []
      sp = all-++ (apartE col) (h y′) a
      go : ∀ b → (y ≡ᵇ y′) ≡ b → b ∨ memN y ys ≡ true → apartE col (x , y) ≡ true
      go true  e _ = here′ (subst (λ z → all (apartE col) (if x ≡ᵇ z then [] else (x , z) ∷ []) ≡ true) (sym (eqb e)) (proj₁ sp))
        where
          here′ : all (apartE col) (if x ≡ᵇ y then [] else (x , y) ∷ []) ≡ true → apartE col (x , y) ≡ true
          here′ q = ∧-l {apartE col (x , y)} (subst (λ b → all (apartE col) (if b then [] else (x , y) ∷ []) ≡ true) xy q)
      go false e q = pairs-in col x ys y (proj₂ sp) q xy

-- ★ two names of the lists, not equal: apart colours, when the pairs are
pairs-apart : ∀ col xs ys x y → apart col (pairs xs ys) ≡ true → memN x xs ≡ true → memN y ys ≡ true → (x ≡ᵇ y) ≡ false
            → col x ≢ col y
pairs-apart col xs ys x y a mx my xy cq = absurd (pairs-go xs a mx)
  where
    tT : ∀ {b} → T b → b ≡ true
    tT {true} _ = refl
    bad : false ≡ true → ⊥
    bad ()
    absurd : apartE col (x , y) ≡ true → ⊥
    absurd q = bad (subst (λ b → not b ≡ true) (tT (Data.Nat.Properties.≡⇒≡ᵇ (col x) (col y) cq)) q)
    inner = λ x′ → concatMap (λ y′ → if x′ ≡ᵇ y′ then [] else (x′ , y′) ∷ []) ys
    pairs-go : ∀ xs′ → all (apartE col) (concatMap inner xs′) ≡ true → memN x xs′ ≡ true → apartE col (x , y) ≡ true
    pairs-go []        a′ ()
    pairs-go (x′ ∷ xs′) a′ m = go (x ≡ᵇ x′) refl m
      where
        sp = all-++ (apartE col) (inner x′) a′
        go : ∀ b → (x ≡ᵇ x′) ≡ b → b ∨ memN x xs′ ≡ true → apartE col (x , y) ≡ true
        go true  e _ = pairs-in col x ys y (subst (λ z → all (apartE col) (inner z) ≡ true) (sym (eqb e)) (proj₁ sp)) my xy
        go false e q = pairs-go xs′ (proj₂ sp) q

-- a name not another: their test false
neb : ∀ {a b} → a ≢ b → (a ≡ᵇ b) ≡ false
neb {a} {b} ne = go (a ≡ᵇ b) refl
  where
    go : ∀ x → (a ≡ᵇ b) ≡ x → (a ≡ᵇ b) ≡ false
    go true  e = Data.Empty.⊥-elim (ne (eqb e))
      where import Data.Empty
    go false e = e

-- at least `k`: not below it
ge-not-lt : ∀ a b → (a ≤ᵇ b) ≡ true → (b <ᵇ a) ≡ false
ge-not-lt a b e = go (b <ᵇ a) refl
  where
    go : ∀ x → (b <ᵇ a) ≡ x → (b <ᵇ a) ≡ false
    go true  q = Data.Empty.⊥-elim (Data.Nat.Properties.≤⇒≯ (Data.Nat.Properties.≤ᵇ⇒≤ a b (subst T (sym e) tt))
                                                            (Data.Nat.Properties.<ᵇ⇒< b a (subst T (sym q) tt)))
      where import Data.Empty
    go false q = q

-- a fold of unions over the blocks: its start's names, and each block's
module UnionFold (X : VBlock ℕ → List ℕ) where
  U : List ℕ → List (VBlock ℕ) → List ℕ
  U acc bs = foldr (λ b a → unionN (X b) a) acc bs

  u-base : ∀ n acc bs → memN n acc ≡ true → memN n (U acc bs) ≡ true
  u-base n acc []       m = m
  u-base n acc (b ∷ bs) m = mem-unionʳ n (X b) (U acc bs) (u-base n acc bs m)

  u-elem : ∀ n acc {b} bs → BlockIn b bs → memN n (X b) ≡ true → memN n (U acc bs) ≡ true
  u-elem n acc {b} (b ∷ bs) bhere       m = mem-unionˡ n (X b) (U acc bs) m
  u-elem n acc (b′ ∷ bs)    (bthere bi) m = mem-unionʳ n (X b′) (U acc bs) (u-elem n acc bs bi m)

----------------------------------------------------------------------
-- ★★ THE CHECK'S CONSEQUENCES, for one function
----------------------------------------------------------------------

module Sound (k cs : ℕ) (f : VFun ℕ) (col : ℕ → ℕ) (m : ℕ) (ok : checkF k cs f col m ≡ true) where
  private
    bs = VFun.blocks f
    ps = VFun.params f
  LI : ℕ → List ℕ
  LI = lookupL (livesF f)
  Pm : ℕ → List ℕ
  Pm = paramsOf bs
  open Walk LI Pm using (walk; cross; xcross)

  -- the check's parts
  private
    A₁ = fixB LI Pm 0 bs
    A₂ = apart col (Graph.confl (graphOf f))
    A₃ = all (λ n → k ≤ᵇ col n) (Graph.cross (graphOf f))
    A₃ˣ = all (λ n → (cs ⊓ k) ≤ᵇ col n) (Graph.xcross (graphOf f))
    A₄ = all (λ n → col n <ᵇ m) (Graph.names (graphOf f))

  fix-ok : A₁ ≡ true
  fix-ok = ∧-l {A₁} ok
  apart-ok : A₂ ≡ true
  apart-ok = ∧-l {A₂} (∧-r {A₁} ok)
  cross-ok : A₃ ≡ true
  cross-ok = ∧-l {A₃} (∧-r {A₂} (∧-r {A₁} ok))
  xcross-ok : A₃ˣ ≡ true
  xcross-ok = ∧-l {A₃ˣ} (∧-r {A₃} (∧-r {A₂} (∧-r {A₁} ok)))
  names-ok : A₄ ≡ true
  names-ok = ∧-l {A₄} (∧-r {A₃ˣ} (∧-r {A₃} (∧-r {A₂} (∧-r {A₁} ok))))
  def-ok : definedF f ≡ true
  def-ok = ∧-r {A₄} (∧-r {A₃ˣ} (∧-r {A₃} (∧-r {A₂} (∧-r {A₁} ok))))

  private
    ap = λ (e : ℕ × ℕ) → not (col (proj₁ e) ≡ᵇ col (proj₂ e))
    wE = walk (VFun.entry f)
    c₁ = all-++ ap (pairs ps (proj₁ wE)) apart-ok
    c₂ = all-++ ap (pairs ps ps) (proj₂ c₁)
    c₃ = all-++ ap (proj₂ wE) (proj₂ c₂)

  -- ★ the entry's: its conflicts apart, its parameters' colours distinct, its names defined before use
  apE : apart col (proj₂ (walk (VFun.entry f))) ≡ true
  apE = proj₁ c₃

  pdist : ∀ d d′ → memN d ps ≡ true → memN d′ ps ≡ true → d′ ≢ d → col d′ ≢ col d
  pdist d d′ md md′ ne = pairs-apart col ps ps d′ d (proj₁ c₂) md′ md (neb ne)

  dfE : Defd.codeD LI Pm ps (VFun.entry f) ≡ true
  dfE = ∧-l def-ok

  -- ★ a call in the function: the names live across it in slots
  private
    open UnionFold (λ b → cross (VBlock.body b)) using (U; u-base; u-elem)

    cross-tail : ∀ n i c → memN n (cross c) ≡ true → memN n (cross (i ⨾ c)) ≡ true
    cross-tail n (vcall g as rs) c q        = mem-unionʳ n (minusN (proj₁ (walk c)) rs) (cross c) q
    cross-tail n (vcallc x w as rs) c q     = mem-unionʳ n (minusN (proj₁ (walk c)) rs) (cross c) q
    cross-tail n (vmov d s) c q             = mem-unionʳ n [] (cross c) q
    cross-tail n (vld d p j) c q            = mem-unionʳ n [] (cross c) q
    cross-tail n (vst p j s) c q            = mem-unionʳ n [] (cross c) q
    cross-tail n (vaddr d p j) c q          = mem-unionʳ n [] (cross c) q
    cross-tail n (valloc d j) c q           = mem-unionʳ n [] (cross c) q
    cross-tail n (vfree p j) c q            = mem-unionʳ n [] (cross c) q
    cross-tail n (vfreec f′ l j) c q        = mem-unionʳ n [] (cross c) q
    cross-tail n (vlit d v) c q             = mem-unionʳ n [] (cross c) q
    cross-tail n (vtag d t) c q             = mem-unionʳ n [] (cross c) q
    cross-tail n (vcode d ℓ) c q            = mem-unionʳ n [] (cross c) q
    cross-tail n (vop s′ as rs) c q         = mem-unionʳ n [] (cross c) q
    cross-tail n (vnz d s) c q              = mem-unionʳ n [] (cross c) q
    cross-tail n (vz d s) c q               = mem-unionʳ n [] (cross c) q

    cross-suffix : ∀ {c c₀} n → Suffix c c₀ → memN n (cross c) ≡ true → memN n (cross c₀) ≡ true
    cross-suffix n here             q = q
    cross-suffix n (there {i} {c} s) q = cross-suffix n s (cross-tail n i c q)

    in-graph : ∀ {c} n → Pos f c → memN n (cross c) ≡ true → memN n (Graph.cross (graphOf f)) ≡ true
    in-graph n (inj₁ s)            q = u-base n (cross (VFun.entry f)) bs (cross-suffix n s q)
    in-graph n (inj₂ (b , bi , s)) q = u-elem n (cross (VFun.entry f)) bs bi (cross-suffix n s q)

    slot : ∀ n → memN n (Graph.cross (graphOf f)) ≡ true → (col n <ᵇ k) ≡ false
    slot n q = ge-not-lt k (col n) (all-mem (λ x → k ≤ᵇ col x) (Graph.cross (graphOf f)) n cross-ok q)

  cross-call : ∀ {fn as rs c} → Pos f (vcall fn as rs ⨾ c)
             → ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false
  cross-call {fn} {as} {rs} {c} p n q = slot n (in-graph n p (mem-unionˡ n (minusN (proj₁ (walk c)) rs) (cross c) q))

  cross-callc : ∀ {x w as rs c} → Pos f (vcallc x w as rs ⨾ c)
              → ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → (col n <ᵇ k) ≡ false
  cross-callc {x} {w} {as} {rs} {c} p n q = slot n (in-graph n p (mem-unionˡ n (minusN (proj₁ (walk c)) rs) (cross c) q))

  -- ★ plan 0.166 (D785): a SigOp in the function: the names live across it above the caller-saved block
  private
    module UX = UnionFold (λ b → xcross (VBlock.body b))

    xcross-tail : ∀ n i c → memN n (xcross c) ≡ true → memN n (xcross (i ⨾ c)) ≡ true
    xcross-tail n (vop s′ as rs) c q        = mem-unionʳ n (minusN (proj₁ (walk c)) rs) (xcross c) q
    xcross-tail n (vcall g as rs) c q       = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vcallc x w as rs) c q    = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vmov d s) c q            = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vld d p j) c q           = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vst p j s) c q           = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vaddr d p j) c q         = mem-unionʳ n [] (xcross c) q
    xcross-tail n (valloc d j) c q          = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vfree p j) c q           = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vfreec f′ l j) c q       = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vlit d v) c q            = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vtag d t) c q            = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vcode d ℓ) c q           = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vnz d s) c q             = mem-unionʳ n [] (xcross c) q
    xcross-tail n (vz d s) c q              = mem-unionʳ n [] (xcross c) q

    xcross-suffix : ∀ {c c₀} n → Suffix c c₀ → memN n (xcross c) ≡ true → memN n (xcross c₀) ≡ true
    xcross-suffix n here             q = q
    xcross-suffix n (there {i} {c} s) q = xcross-suffix n s (xcross-tail n i c q)

    in-graphˣ : ∀ {c} n → Pos f c → memN n (xcross c) ≡ true → memN n (Graph.xcross (graphOf f)) ≡ true
    in-graphˣ n (inj₁ s)            q = UX.u-base n (xcross (VFun.entry f)) bs (xcross-suffix n s q)
    in-graphˣ n (inj₂ (b , bi , s)) q = UX.u-elem n (xcross (VFun.entry f)) bs bi (xcross-suffix n s q)

  cross-sig : ∀ {s′ as rs c} → Pos f (vop s′ as rs ⨾ c)
            → ∀ n → memN n (minusN (proj₁ (walk c)) rs) ≡ true → ((cs ⊓ k) ≤ᵇ col n) ≡ true
  cross-sig {s′} {as} {rs} {c} p n q =
    all-mem (λ x → (cs ⊓ k) ≤ᵇ col x) (Graph.xcross (graphOf f)) n xcross-ok
      (in-graphˣ n p (mem-unionˡ n (minusN (proj₁ (walk c)) rs) (xcross c) q))

  ----------------------------------------------------------------------
  -- ★ (D589) a block's facts: block `l` of the function, `b`
  ----------------------------------------------------------------------

  private
    off : ∀ l l₀ → suc l + l₀ ≡ l + suc l₀
    off l l₀ = sym (Data.Nat.Properties.+-suc l l₀)

    -- the blocks' conflicts at offset `l₀`: block `l`'s head pairs and body's
    blk-apart : ∀ l₀ bs′ l {b} → blockAt bs′ l ≡ just b → apart col (proj₁ (blkG LI Pm l₀ bs′)) ≡ true
              → apart col (pairs (VBlock.params b) (LI (l + l₀))) ≡ true × apart col (proj₂ (walk (VBlock.body b))) ≡ true
    blk-apart l₀ (b′ ∷ bs′) zero    refl a =
      let s₁ = all-++ ap (pairs (VBlock.params b′) (LI l₀)) a
          s₀ = all-++ ap (pairs (VBlock.params b′) (VBlock.params b′)) (proj₂ s₁)
          s₂ = all-++ ap (proj₂ (walk (VBlock.body b′))) (proj₂ s₀)
      in proj₁ s₁ , proj₁ s₂
    blk-apart l₀ (b′ ∷ bs′) (suc l) {b} e a =
      let s₁ = all-++ ap (pairs (VBlock.params b′) (LI l₀)) a
          s₀ = all-++ ap (pairs (VBlock.params b′) (VBlock.params b′)) (proj₂ s₁)
          s₂ = all-++ ap (proj₂ (walk (VBlock.body b′))) (proj₂ s₀)
          r  = blk-apart (suc l₀) bs′ l e (proj₂ s₂)
      in subst (λ j → apart col (pairs (VBlock.params b) (LI j)) ≡ true) (sym (off l l₀)) (proj₁ r) , proj₂ r

    blk-fix : ∀ l₀ bs′ l {b} → blockAt bs′ l ≡ just b → fixB LI Pm l₀ bs′ ≡ true
            → subN (proj₁ (walk (VBlock.body b))) (LI (l + l₀)) ≡ true
    blk-fix l₀ (b′ ∷ bs′) zero    refl q = ∧-l q
    blk-fix l₀ (b′ ∷ bs′) (suc l) {b} e q =
      subst (λ j → subN (proj₁ (walk (VBlock.body b))) (LI j) ≡ true) (sym (off l l₀)) (blk-fix (suc l₀) bs′ l e (∧-r {subN (proj₁ (walk (VBlock.body b′))) (LI l₀)} q))

    blk-def : ∀ l₀ bs′ l {b} → blockAt bs′ l ≡ just b → Defd.blocksD LI Pm l₀ bs′ ≡ true
            → Defd.codeD LI Pm (unionN (VBlock.params b) (LI (l + l₀))) (VBlock.body b) ≡ true
    blk-def l₀ (b′ ∷ bs′) zero    refl q = ∧-l q
    blk-def l₀ (b′ ∷ bs′) (suc l) {b} e q =
      subst (λ j → Defd.codeD LI Pm (unionN (VBlock.params b) (LI j)) (VBlock.body b) ≡ true) (sym (off l l₀))
        (blk-def (suc l₀) bs′ l e (∧-r {Defd.codeD LI Pm (unionN (VBlock.params b′) (LI l₀)) (VBlock.body b′)} q))

    +0 : ∀ l → l + 0 ≡ l
    +0 l = Data.Nat.Properties.+-identityʳ l

    blkA : ∀ {l b} → blockAt bs l ≡ just b
         → apart col (pairs (VBlock.params b) (LI l)) ≡ true × apart col (proj₂ (walk (VBlock.body b))) ≡ true
    blkA {l} {b} e =
      let r = blk-apart 0 bs l e (proj₂ c₃)
      in subst (λ j → apart col (pairs (VBlock.params b) (LI j)) ≡ true) (+0 l) (proj₁ r) , proj₂ r

  -- ★ its body's conflicts apart
  apartB : ∀ {l b} → blockAt bs l ≡ just b → apart col (proj₂ (walk (VBlock.body b))) ≡ true
  apartB e = proj₂ (blkA e)

  -- ★ its parameters coloured apart from what is live at its head
  headB : ∀ {l b} → blockAt bs l ≡ just b
        → ∀ p n → memN p (VBlock.params b) ≡ true → memN n (LI l) ≡ true → p ≢ n → col p ≢ col n
  headB {l} {b} e p n mp mn ne = pairs-apart col (VBlock.params b) (LI l) p n (proj₁ (blkA e)) mp mn (neb ne)

  -- ★ what its body needs live, live at its head (the liveness a fixpoint)
  subB : ∀ {l b} → blockAt bs l ≡ just b → ∀ n → memN n (proj₁ (walk (VBlock.body b))) ≡ true → memN n (LI l) ≡ true
  subB {l} {b} e n q = all-mem (λ x → memN x (LI l)) (proj₁ (walk (VBlock.body b))) n (subst (λ j → subN (proj₁ (walk (VBlock.body b))) (LI j) ≡ true) (+0 l) (blk-fix 0 bs l e fix-ok)) q

  -- ★ its names defined before use, its parameters and its head's live names defined
  defdB : ∀ {l b} → blockAt bs l ≡ just b → Defd.codeD LI Pm (unionN (VBlock.params b) (LI l)) (VBlock.body b) ≡ true
  defdB {l} {b} e = subst (λ j → Defd.codeD LI Pm (unionN (VBlock.params b) (LI j)) (VBlock.body b) ≡ true) (+0 l) (blk-def 0 bs l e (∧-r {Defd.codeD LI Pm ps (VFun.entry f)} def-ok))

  -- ★ its parameters, as the layout names them
  pm-eq : ∀ {l b} → blockAt bs l ≡ just b → Pm l ≡ VBlock.params b
  pm-eq {l} e = cong (Data.Maybe.maybe′ VBlock.params []) e
    where import Data.Maybe

-- the VCode machine's block lookup is the allocator's
blockAt-eq : ∀ {FS : FrameSemantics} (_≟_ : Relation.Binary.Definitions.DecidableEquality ℕ)
             (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) bs l
           → Once.LinCore.VCode.Syntax.Machine.blockAt fmt {FS} {ℕ} _≟_ ldConst fr bs l ≡ blockAt bs l
blockAt-eq _≟_ ldConst fr []       l       = refl
blockAt-eq _≟_ ldConst fr (b ∷ bs) zero    = refl
blockAt-eq {FS} _≟_ ldConst fr (b ∷ bs) (suc l) = blockAt-eq {FS} _≟_ ldConst fr bs l

----------------------------------------------------------------------
-- ★★ (D590) THE VALIDATION: the check of the layout EMITTED (VEmit's colours, clamped), and every block's
-- parameters unique — the obligation over the program (R5's pipeline refuses a program it fails; CompCert-style)
----------------------------------------------------------------------

uniqB : List ℕ → Bool
uniqB []       = true
uniqB (p ∷ ps) = not (memN p ps) ∧ uniqB ps

-- a property of every block, at a block found
all-at : ∀ (p : VBlock ℕ → Bool) bs l {b} → all p bs ≡ true → blockAt bs l ≡ just b → p b ≡ true
all-at p (b′ ∷ bs) zero    a refl = ∧-l {p b′} a
all-at p (b′ ∷ bs) (suc l) a e    = all-at p bs l (∧-r {p b′} a) e

-- ★ (D599) the control's targets: each jump's and branch arm's block there, its arguments its parameters' count
tgtOK : List (VBlock ℕ) → ℕ → List ℕ → Bool
tgtOK bs l as = Data.Maybe.maybe′ (λ b → Data.List.length as ≡ᵇ Data.List.length (VBlock.params b)) false (blockAt bs l)

codeT : List (VBlock ℕ) → VCode ℕ → Bool
codeT bs (i ⨾ c)             = codeT bs c
codeT bs (jmp l as)          = tgtOK bs l as
codeT bs (brt t l₀ a₀ l₁ a₁) = tgtOK bs l₀ a₀ ∧ tgtOK bs l₁ a₁
codeT bs (ret xs)            = true
codeT bs leave               = true

targetsF : VFun ℕ → Bool
targetsF f = codeT (VFun.blocks f) (VFun.entry f) ∧ all (λ b → codeT (VFun.blocks f) (VBlock.body b)) (VFun.blocks f)

-- a target checked: its block found, the arity
tgt-at : ∀ bs l as → tgtOK bs l as ≡ true → Σ (VBlock ℕ) λ b → blockAt bs l ≡ just b × Data.List.length as ≡ Data.List.length (VBlock.params b)
tgt-at bs l as q = go (blockAt bs l) refl q
  where
    go : ∀ mb → blockAt bs l ≡ mb → Data.Maybe.maybe′ (λ b → Data.List.length as ≡ᵇ Data.List.length (VBlock.params b)) false mb ≡ true
       → Σ (VBlock ℕ) λ b → blockAt bs l ≡ just b × Data.List.length as ≡ Data.List.length (VBlock.params b)
    go (just b) e q′ = b , e , Data.Nat.Properties.≡ᵇ⇒≡ (Data.List.length as) (Data.List.length (VBlock.params b)) (subst T (sym q′) tt)
    go nothing  e ()

-- the check down a code's suffixes
codeT-suffix : ∀ bs {c c₀} → Suffix c c₀ → codeT bs c₀ ≡ true → codeT bs c ≡ true
codeT-suffix bs here      q = q
codeT-suffix bs (there s) q = codeT-suffix bs s q

-- every block's code checked: a block in the list
all-in : ∀ (p : VBlock ℕ → Bool) {b} bs → BlockIn b bs → all p bs ≡ true → p b ≡ true
all-in p (b ∷ bs)  bhere      a = ∧-l {p b} a
all-in p (b′ ∷ bs) (bthere i) a = all-in p bs i (∧-r {p b′} a)

-- ★ a code placed in a function the check passes: its control's targets there
codeT-pos : ∀ f {c} → Pos f c → targetsF f ≡ true → codeT (VFun.blocks f) c ≡ true
codeT-pos f (inj₁ s)             q = codeT-suffix (VFun.blocks f) s (∧-l {codeT (VFun.blocks f) (VFun.entry f)} q)
codeT-pos f (inj₂ (b , bi , s))  q =
  codeT-suffix (VFun.blocks f) s (all-in (λ b → codeT (VFun.blocks f) (VBlock.body b)) (VFun.blocks f) bi (∧-r {codeT (VFun.blocks f) (VFun.entry f)} q))

-- ★ (D604) the direct calls: each target among the program's functions, its parameters the arguments' count
lookupF : List (VFun ℕ) → EntryId → Maybe (VFun ℕ)
lookupF []       x = nothing
lookupF (f ∷ fs) x = if Relation.Nullary.does (VFun.name f ≟ᴱ x) then just f else lookupF fs x

lookupF-eq : ∀ {FS : FrameSemantics} (_≟_ : Relation.Binary.Definitions.DecidableEquality ℕ)
             (ldConst : ∀ {b} → Lit b → AbstractInstr) (fr : VFun ℕ → ℕ) VP x
           → Once.LinCore.VCode.Syntax.Machine.findFn fmt {FS} {ℕ} _≟_ ldConst fr VP x ≡ lookupF VP x
lookupF-eq _≟_ ldConst fr []       x = refl
lookupF-eq {FS} _≟_ ldConst fr (f ∷ fs) x =
  cong (if Relation.Nullary.does (VFun.name f ≟ᴱ x) then just f else_) (lookupF-eq {FS} _≟_ ldConst fr fs x)

-- ★ (D606) a function's returns: each of arity `n` (`just n`), or none at all (`nothing`: main, which never returns)
retC : Maybe ℕ → VCode ℕ → Bool
retC mn (i ⨾ c)             = retC mn c
retC mn (jmp l as)          = true
retC mn (brt t l₀ a₀ l₁ a₁) = true
retC mn (ret xs)            = Data.Maybe.maybe′ (λ n → Data.List.length xs ≡ᵇ n) false mn
retC mn leave               = true

retF : Maybe ℕ → VFun ℕ → Bool
retF mn f = retC mn (VFun.entry f) ∧ all (λ b → retC mn (VBlock.body b)) (VFun.blocks f)

-- what a return placed in a function the check passes meets
RetAt : Maybe ℕ → ℕ → Set
RetAt nothing  a = ⊥
RetAt (just n) a = a ≡ n

private
  retC-suffix : ∀ mn {c c₀} → Suffix c c₀ → retC mn c₀ ≡ true → retC mn c ≡ true
  retC-suffix mn here      q = q
  retC-suffix mn (there s) q = retC-suffix mn s q

  ret-ok : ∀ mn xs → retC mn (ret xs) ≡ true → RetAt mn (Data.List.length xs)
  ret-ok nothing  xs ()
  ret-ok (just n) xs q = Data.Nat.Properties.≡ᵇ⇒≡ (Data.List.length xs) n (subst T (sym q) tt)

ret-at : ∀ mn f {xs} → Pos f (ret xs) → retF mn f ≡ true → RetAt mn (Data.List.length xs)
ret-at mn f {xs} (inj₁ s)            q = ret-ok mn xs (retC-suffix mn s (∧-l {retC mn (VFun.entry f)} q))
ret-at mn f {xs} (inj₂ (b , bi , s)) q =
  ret-ok mn xs (retC-suffix mn s (all-in (λ b → retC mn (VBlock.body b)) (VFun.blocks f) bi (∧-r {retC mn (VFun.entry f)} q)))

-- ★ (D778 stage B) a function whose returns all return `n` words: its largest return (`Emit.retsF`) at most `n`;
-- so a callee that keeps the area's address (its largest does not fit) is called with results that do not fit
module RetsBound (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (retsC; retsF; inRegsN)

  retsC-le : ∀ n c → retC (just n) c ≡ true → retsC c Data.Nat.≤ n
  retsC-le n (i ⨾ c)             q = retsC-le n c q
  retsC-le n (jmp l as)          q = Data.Nat.z≤n
  retsC-le n (brt t l₀ a₀ l₁ a₁) q = Data.Nat.z≤n
  retsC-le n (ret xs)            q = Data.Nat.Properties.≤-reflexive (Data.Nat.Properties.≡ᵇ⇒≡ (Data.List.length xs) n (subst T (sym q) tt))
  retsC-le n leave               q = Data.Nat.z≤n

  retsB-le : ∀ n bs (acc : ℕ) → acc Data.Nat.≤ n → all (λ b → retC (just n) (VBlock.body b)) bs ≡ true
           → foldr (λ b a → retsC (VBlock.body b) Data.Nat.⊔ a) acc bs Data.Nat.≤ n
  retsB-le n []       acc la q = la
  retsB-le n (b ∷ bs) acc la q =
    Data.Nat.Properties.⊔-lub (retsC-le n (VBlock.body b) (∧-l {retC (just n) (VBlock.body b)} q)) (retsB-le n bs acc la (∧-r {retC (just n) (VBlock.body b)} q))

  retsF-le : ∀ n f → retF (just n) f ≡ true → retsF f Data.Nat.≤ n
  retsF-le n f q = retsB-le n (VFun.blocks f) (retsC (VFun.entry f)) (retsC-le n (VFun.entry f) (∧-l {retC (just n) (VFun.entry f)} q))
                     (∧-r {retC (just n) (VFun.entry f)} q)

  t-true : ∀ {b} → T b → b ≡ true
  t-true {true} _ = refl

  tf-absurd : ∀ {A : Set} → true ≡ false → A
  tf-absurd ()

  keeps-go : ∀ n f → retF (just n) f ≡ true → inRegsN (retsF f) ≡ false → ∀ b → inRegsN n ≡ b → inRegsN n ≡ false
  keeps-go n f q kf false e = e
  keeps-go n f q kf true  e =
    tf-absurd (Relation.Binary.PropositionalEquality.Core.trans
                (sym (t-true (Data.Nat.Properties.≤⇒≤ᵇ (Data.Nat.Properties.≤-trans (retsF-le n f q) (Data.Nat.Properties.≤ᵇ⇒≤ n k (subst T (sym e) tt))))))
                kf)

  -- a callee keeping the address: the call's results do not fit
  keeps-rs : ∀ n f → retF (just n) f ≡ true → inRegsN (retsF f) ≡ false → inRegsN n ≡ false
  keeps-rs n f q kf = keeps-go n f q kf (inRegsN n) refl

callOK : List (VFun ℕ) → CanonicalName → List ℕ → List ℕ → Bool
callOK VP g as rs = Data.Maybe.maybe′ (λ F → (Data.List.length as ≡ᵇ Data.List.length (VFun.params F)) ∧ retF (just (Data.List.length rs)) F) false (lookupF VP (e-fn g))


callI : List (VFun ℕ) → VIns ℕ → Bool
callI VP (vcall g as rs) = callOK VP g as rs
{-# CATCHALL #-}
callI VP i               = true

callsC : List (VFun ℕ) → VCode ℕ → Bool
callsC VP (i ⨾ c)             = callI VP i ∧ callsC VP c
callsC VP (jmp l as)          = true
callsC VP (brt t l₀ a₀ l₁ a₁) = true
callsC VP (ret xs)            = true
callsC VP leave               = true

callsF : List (VFun ℕ) → VFun ℕ → Bool
callsF VP f = callsC VP (VFun.entry f) ∧ all (λ b → callsC VP (VBlock.body b)) (VFun.blocks f)

callsC-suffix : ∀ VP {c c₀} → Suffix c c₀ → callsC VP c₀ ≡ true → callsC VP c ≡ true
callsC-suffix VP here                q = q
callsC-suffix VP (there {i} {c} s)   q = ∧-r {callI VP i} (callsC-suffix VP s q)

-- ★ a direct call placed in a function the check passes: its target found, of its arity, its returns the call's results'
call-at : ∀ VP f {g as rs c} → Pos f (vcall g as rs ⨾ c) → callsF VP f ≡ true
        → Σ (VFun ℕ) λ F → lookupF VP (e-fn g) ≡ just F × Data.List.length as ≡ Data.List.length (VFun.params F)
                          × retF (just (Data.List.length rs)) F ≡ true
call-at VP f {g} {as} {rs} {c} p q = tgt (∧-l {callOK VP g as rs} (at p))
  where
    at : Pos f (vcall g as rs ⨾ c) → callsC VP (vcall g as rs ⨾ c) ≡ true
    at (inj₁ s)            = callsC-suffix VP s (∧-l {callsC VP (VFun.entry f)} q)
    at (inj₂ (b , bi , s)) = callsC-suffix VP s (all-in (λ b → callsC VP (VBlock.body b)) (VFun.blocks f) bi (∧-r {callsC VP (VFun.entry f)} q))
    Ok : VFun ℕ → Bool
    Ok F = (Data.List.length as ≡ᵇ Data.List.length (VFun.params F)) ∧ retF (just (Data.List.length rs)) F
    tgt : callOK VP g as rs ≡ true → Σ (VFun ℕ) λ F → lookupF VP (e-fn g) ≡ just F × Data.List.length as ≡ Data.List.length (VFun.params F)
                                                      × retF (just (Data.List.length rs)) F ≡ true
    tgt q′ = go (lookupF VP (e-fn g)) refl q′
      where
        go : ∀ mF → lookupF VP (e-fn g) ≡ mF → Data.Maybe.maybe′ Ok false mF ≡ true
           → Σ (VFun ℕ) λ F → lookupF VP (e-fn g) ≡ just F × Data.List.length as ≡ Data.List.length (VFun.params F)
                             × retF (just (Data.List.length rs)) F ≡ true
        go (just F) e r = F , e
                        , Data.Nat.Properties.≡ᵇ⇒≡ (Data.List.length as) (Data.List.length (VFun.params F))
                            (subst T (sym (∧-l {Data.List.length as ≡ᵇ Data.List.length (VFun.params F)} r)) tt)
                        , ∧-r {Data.List.length as ≡ᵇ Data.List.length (VFun.params F)} r
        go nothing  e ()

-- ★ (D608) a per-instruction check over a function's code, and at an instruction placed in it
allI : (VIns ℕ → Bool) → VCode ℕ → Bool
allI p (i ⨾ c)             = p i ∧ allI p c
allI p (jmp l as)          = true
allI p (brt t l₀ a₀ l₁ a₁) = true
allI p (ret xs)            = true
allI p leave               = true

allIF : (VIns ℕ → Bool) → VFun ℕ → Bool
allIF p f = allI p (VFun.entry f) ∧ all (λ b → allI p (VBlock.body b)) (VFun.blocks f)

private
  allI-suffix : ∀ p {c c₀} → Suffix c c₀ → allI p c₀ ≡ true → allI p c ≡ true
  allI-suffix p here                q = q
  allI-suffix p (there {i} {c} s)   q = ∧-r {p i} (allI-suffix p s q)

allI-at : ∀ p f {i c} → Pos f (i ⨾ c) → allIF p f ≡ true → p i ≡ true
allI-at p f {i} {c} (inj₁ s)            q = ∧-l {p i} (allI-suffix p s (∧-l {allI p (VFun.entry f)} q))
allI-at p f {i} {c} (inj₂ (b , bi , s)) q =
  ∧-l {p i} (allI-suffix p s (all-in (λ b → allI p (VBlock.body b)) (VFun.blocks f) bi (∧-r {allI p (VFun.entry f)} q)))

-- ★ (D653) a check of each instruction with the code after it, and at an instruction placed in the function
allS : (VIns ℕ → VCode ℕ → Bool) → VCode ℕ → Bool
allS p (i ⨾ c)             = p i c ∧ allS p c
allS p (jmp l as)          = true
allS p (brt t l₀ a₀ l₁ a₁) = true
allS p (ret xs)            = true
allS p leave               = true

allSF : (VIns ℕ → VCode ℕ → Bool) → VFun ℕ → Bool
allSF p f = allS p (VFun.entry f) ∧ all (λ b → allS p (VBlock.body b)) (VFun.blocks f)

private
  allS-suffix : ∀ p {c c₀} → Suffix c c₀ → allS p c₀ ≡ true → allS p c ≡ true
  allS-suffix p here                q = q
  allS-suffix p (there {i} {c} s)   q = ∧-r {p i c} (allS-suffix p s q)

allS-at : ∀ p f {i c} → Pos f (i ⨾ c) → allSF p f ≡ true → p i c ≡ true
allS-at p f {i} {c} (inj₁ s)            q = ∧-l {p i c} (allS-suffix p s (∧-l {allS p (VFun.entry f)} q))
allS-at p f {i} {c} (inj₂ (b , bi , s)) q =
  ∧-l {p i c} (allS-suffix p s (all-in (λ b → allS p (VBlock.body b)) (VFun.blocks f) bi (∧-r {allS p (VFun.entry f)} q)))

module Valid (ldConst : ∀ {b} → Lit b → AbstractInstr) (k : ℕ) (ro : RegOps) where
  open Once.LinCore.VCode.Compile.Emit.Emit fmt ldConst k ro using (colOf)

  -- the colours the check counts to: every clamped colour below it
  mOf : VFun ℕ → ℕ
  mOf f = suc (proj₂ (Once.LinCore.VCode.Compile.Check.allocV fmt k (RegOps.sig-clob ro) f))

  validF : VFun ℕ → Bool
  validF f = checkF k (RegOps.sig-clob ro) f (colOf f) (mOf f) ∧ (all (λ b → uniqB (VBlock.params b)) (VFun.blocks f) ∧ targetsF f)

  module OfValid (f : VFun ℕ) (ok : validF f ≡ true) where
    -- the check's facts at this function, as one named instance (plan 0.152 A(2b)): importers use `OfValid.S`
    module S = Sound k (RegOps.sig-clob ro) f (colOf f) (mOf f) (∧-l {checkF k (RegOps.sig-clob ro) f (colOf f) (mOf f)} ok)

    uniqAt : ∀ {l b} → blockAt (VFun.blocks f) l ≡ just b → uniqB (VBlock.params b) ≡ true
    uniqAt {l} e = all-at (λ b → uniqB (VBlock.params b)) (VFun.blocks f) l
                     (∧-l {all (λ b → uniqB (VBlock.params b)) (VFun.blocks f)} (∧-r {checkF k (RegOps.sig-clob ro) f (colOf f) (mOf f)} ok)) e

    targetsOK : targetsF f ≡ true
    targetsOK = ∧-r {all (λ b → uniqB (VBlock.params b)) (VFun.blocks f)} (∧-r {checkF k (RegOps.sig-clob ro) f (colOf f) (mOf f)} ok)
