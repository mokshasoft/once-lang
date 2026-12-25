-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.CCC.Codegen.AllocOutlineSizes — the call mode's sizes (D482).
--
-- The routines are made for the program's distinct sizes (`dsizes P`): each is
-- one of the outlined program's sizes (its routine's), each is one word at
-- least (a size is an allocation's or a free's, `AllocMinI`), and every size of
-- the program is among them.
------------------------------------------------------------------------

open import Once.CCC.FrameSemantics using (FrameSemantics)

module Once.CCC.Codegen.AllocOutlineSizes {FS : FrameSemantics} where

open import Data.List using (List; []; _∷_; _++_; map)
open import Data.Bool.Base using (false; true)
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-deduplicate⁺; ∈-deduplicate⁻)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.List.Relation.Unary.All using (All)
import Data.List.Relation.Unary.All
open import Data.Maybe.Base using (just)
open import Data.Nat using (ℕ; zero; suc; _≤_)
import Data.Nat.Properties
open import Data.Product.Base using (Σ; _×_; _,_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.CCC.Machine.SMCore
open import Once.CCC.Machine.AllocMin using (AllocMinI)
open import Once.CCC.Machine.Flat using (module FlatMachine)
open FlatMachine {FS} using (fetch)
open import Once.CCC.Codegen.AllocExpand using (prim-routines; skip; skip-label; outline; site-call)
open import Once.CCC.Codegen.AllocExpandClasses using (size-of; sizes; dsizes; Sz)
open import Once.CCC.Codegen.AllocExpandClasses using (module Fetch)

------------------------------------------------------------------------
-- An instruction's size, viewed
------------------------------------------------------------------------

data SizeV : AbstractInstr → Set where
  szv-a    : ∀ {ar} k → SizeV (instr-alloc-heap ar k)
  szv-f    : ∀ k → SizeV (instr-free-heap k)
  szv-c    : ∀ k {cf cl} → SizeV (instr-free-chain k cf cl)
  -- (plan 0.159: a loop's hold on a size's list)
  szv-l    : ∀ {o} k → size-of (instr-list o) ≡ k ∷ [] → SizeV (instr-list o)
  szv-none : ∀ {i} → size-of i ≡ [] → SizeV i

size-view : ∀ i → SizeV i
size-view (instr-load _ _) = szv-none refl
size-view (instr-store _ _) = szv-none refl
size-view instr-call-closure                 = szv-none refl
size-view (instr-sigop si)                   = szv-none refl
size-view instr-save-closure-reg             = szv-none refl
size-view (instr-alloc-heap ar k)               = szv-a k
size-view (instr-reg-op op)                  = szv-none refl
size-view (instr-free-heap k)                = szv-f k
size-view (instr-room k)                     = szv-none refl
size-view (instr-ctrl (c-label l))           = szv-none refl
size-view (instr-ctrl (c-jmp l))             = szv-none refl
size-view (instr-ctrl (c-branch-tag-zero l)) = szv-none refl
size-view (instr-ctrl (c-entry e b))         = szv-none refl
size-view (instr-ctrl (c-call-fn f))         = szv-none refl
size-view (instr-ctrl (c-ret b))             = szv-none refl
size-view (instr-ctrl (c-start b rsv))           = szv-none refl
size-view (instr-ctrl c-leave)               = szv-none refl
size-view (instr-ctrl (c-branch-reg r z l))  = szv-none refl
size-view (instr-free-chain k cf cl)               = szv-c k
size-view (instr-list (l-take _ k))          = szv-l k refl
size-view (instr-list (l-give _ k))          = szv-l k refl
size-view (instr-list (l-bump _ k))          = szv-l k refl
size-view (instr-list (l-bumpt _ k))         = szv-l k refl
size-view (instr-list l-fits)                = szv-none refl
size-view (instr-list (l-room _))            = szv-none refl
size-view (instr-list (l-link _ _))          = szv-none refl
size-view (instr-ctrl (c-push _)) = szv-none refl
size-view (instr-ctrl (c-pop _)) = szv-none refl
size-view (instr-ctrl (c-push-at _ _)) = szv-none refl
size-view (instr-ctrl (c-keep _)) = szv-none refl
size-view (instr-ctrl (c-call-top _)) = szv-none refl

sizes-++ : ∀ xs ys → sizes (xs ++ ys) ≡ sizes xs ++ sizes ys
sizes-++ []       ys = refl
sizes-++ (x ∷ xs) ys = trans (cong (size-of x ++_) (sizes-++ xs ys)) (sym (Data.List.Properties.++-assoc (size-of x) (sizes xs) (sizes ys)))
  where import Data.List.Properties

-- a size of the program is one of its instructions'
SizeAt : AbstractTrace → ℕ → ℕ → Set
SizeAt P k n = Σ AbstractInstr λ i → (fetch P n ≡ just i) × (size-of i ≡ k ∷ [])

size-at : ∀ P k → k ∈ sizes P → Σ ℕ (SizeAt P k)
size-at []      k ()
size-at (x ∷ P) k m = at (size-view x) m
  where
    later : k ∈ sizes P → Σ ℕ (SizeAt (x ∷ P) k)
    later m′ = let (n , e) = size-at P k m′ in suc n , e
    head : ∀ {k′} → size-of x ≡ k′ ∷ [] → k ∈ size-of x ++ sizes P → Σ ℕ (SizeAt (x ∷ P) k)
    head e m₀ = first (subst (λ z → k ∈ z ++ sizes P) e m₀) e
      where
        first : ∀ {k′} → k ∈ k′ ∷ sizes P → size-of x ≡ k′ ∷ [] → Σ ℕ (SizeAt (x ∷ P) k)
        first (here refl) e′ = 0 , x , refl , e′
        first (there m′)  _  = later m′
    at : SizeV x → k ∈ size-of x ++ sizes P → Σ ℕ (SizeAt (x ∷ P) k)
    at (szv-a k′)    = head refl
    at (szv-f k′)    = head refl
    at (szv-c k′)    = head refl
    at (szv-l k′ e)  = head e
    at (szv-none e) m′ = later (subst (λ z → k ∈ z ++ sizes P) e m′)

-- ★ the routines' sizes are the outlined program's
routine-sizes : ∀ ks k → k ∈ ks → k ∈ sizes (prim-routines ks)
routine-sizes (k′ ∷ ks) k (here refl) = here refl
routine-sizes (k′ ∷ ks) k (there m)   = there (there (routine-sizes ks k m))

outline-sz : ∀ ks b rsv T k → k ∈ ks → Sz (outline ks (instr-ctrl (c-start b rsv) ∷ T)) k
outline-sz ks b rsv T k m =
  subst (k ∈_) (sym (sizes-++ (skip ks) (map site-call T)))
    (∈-++⁺ˡ (subst (k ∈_) (sym (sizes-++ (prim-routines ks) (instr-ctrl (c-label skip-label) ∷ []))) (∈-++⁺ˡ (routine-sizes ks k m))))

-- an instruction's size is one word at least, by the allocation discipline
size-min : ∀ {i k} → SizeV i → AllocMinI i → size-of i ≡ k ∷ [] → 1 ≤ k
size-min (szv-a k)    m refl = m
size-min (szv-f k)    m refl = m
size-min (szv-c k)    m refl = m
size-min (szv-l {o} k e) m e′ = list-min o m e′
  where
    list-min : ∀ o {k} → AllocMinI (instr-list o) → size-of (instr-list o) ≡ k ∷ [] → 1 ≤ k
    list-min (l-take _ k)  m refl = m
    list-min (l-give _ k)  m refl = m
    list-min (l-bump _ k)  m refl = m
    list-min (l-bumpt _ k) m refl = m
    list-min l-fits        m ()
    list-min (l-room _)    m ()
size-min (szv-none e) m e′ = ⊥-elim (cons-nil (trans (sym e′) e))
  where
    cons-nil : ∀ {k : ℕ} {ks} → k ∷ ks ≡ [] → ⊥
    cons-nil ()

-- ★ the program's distinct sizes: one word at least
dsizes-pos : ∀ P → All AllocMinI P → ∀ k → k ∈ dsizes P → 1 ≤ k
dsizes-pos P am k m = pos (size-at P k (∈-deduplicate⁻ Data.Nat.Properties._≟_ (sizes P) m))
  where
    lk : ∀ n {i} → fetch P n ≡ just i → AllocMinI i
    lk n {i} f = Data.List.Relation.Unary.All.lookup am (fetch-∈ P n f)
      where
        fetch-∈ : ∀ (xs : AbstractTrace) n′ {j} → fetch xs n′ ≡ just j → j ∈ xs
        fetch-∈ (x ∷ xs) zero    refl = here refl
        fetch-∈ (x ∷ xs) (suc n′) e   = there (fetch-∈ xs n′ e)
    pos : Σ ℕ (SizeAt P k) → 1 ≤ k
    pos (n , i , f , e) = size-min (size-view i) (lk n f) e

-- ★ every size of the program is among them
in-dsizes : ∀ P n k → (Σ AbstractReg λ ar → fetch P n ≡ just (instr-alloc-heap ar k)) ⊎ (fetch P n ≡ just (instr-free-heap k)) → k ∈ dsizes P
in-dsizes P n k (inj₁ (r , f)) = ∈-deduplicate⁺ Data.Nat.Properties._≟_ (Fetch.sz-alloc {FS} P n false r k f)
in-dsizes P n k (inj₂ f) = ∈-deduplicate⁺ Data.Nat.Properties._≟_ (Fetch.sz-free {FS} P n k f)

-- …a chain free's too (D640)
in-dsizes-chain : ∀ P n k {cf cl} → fetch P n ≡ just (instr-free-chain k cf cl) → k ∈ dsizes P
in-dsizes-chain P n k f = ∈-deduplicate⁺ Data.Nat.Properties._≟_ (Fetch.sz-chain {FS} P n k f)

-- …and a push function's bump's (D833 option a: inline, its class's head popped first)
in-dsizes-bumpt : ∀ P n r k → fetch P n ≡ just (instr-list (l-bumpt r k)) → k ∈ dsizes P
in-dsizes-bumpt P n r k f = ∈-deduplicate⁺ Data.Nat.Properties._≟_ (Fetch.sz-alloc {FS} P n true r k f)
