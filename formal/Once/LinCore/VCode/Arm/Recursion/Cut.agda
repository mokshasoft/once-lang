-- SPDX-License-Identifier: AGPL-3.0-or-later
-- Copyright (C) 2025-2026 Jonas Claesson

------------------------------------------------------------------------
-- Once.LinCore.VCode.Arm.Recursion.Cut — plan 0.159 arm 2 B (R4c): ★ D822'S CUTS KEEP THE VALUE
-- (`TreeRecCode.cutK`/`cutsK`). An expression with its cuts for child `k` replaced by fresh symbols (`bs + j`, the `j`th
-- cut) stands for the same value where those symbols stand for the cuts' values (`cutSyms`); each cut is a word
-- (`bh-of`: a symbol, or a binary word op's answer), its value read off its derivation (`CV`).
------------------------------------------------------------------------

{-# OPTIONS --guardedness #-}

open import Data.Nat.Base using (ℕ; suc; _+_; _≡ᵇ_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
import Data.Nat.Properties
open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.List.Base using (List; []; _∷_; _++_; length)
import Data.List.Properties
open import Data.List.Membership.Propositional using (_∈_)
open import Data.List.Membership.Propositional.Properties using (∈-++⁺ˡ; ∈-++⁺ʳ)
open import Data.List.Relation.Unary.Any using (here; there)
open import Data.Maybe.Base using (Maybe; just; nothing)
import Data.Maybe.Base
open import Data.Product.Base using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.Empty using (⊥; ⊥-elim)
import Data.List.Relation.Unary.Unique.Propositional
open import Data.List.Relation.Unary.AllPairs.Core using (_∷_)
import Data.List.Relation.Unary.All
import Data.Bool.Base
open import Relation.Binary.PropositionalEquality.Core using (_≡_; refl; sym; trans; cong; subst)
open import Once.Spec.Numerics using (TargetNum)
open import Once.IR.Semantics.Trace using (FFIAnswers)
open import Once.LinCore.Core.FlatTypes using (Base; ⟦_⟧b; int)
open import Once.SigOp.Info using (SigOpSem; mk-info'; primV)
open import Once.Spec.Type using (b-Int; b-*)
open import Once.Spec.Name using (CanonicalName)

module Once.LinCore.VCode.Arm.Recursion.Cut (fmt : TargetNum) (ans : FFIAnswers) (bw : Base → ℕ) where

open import Once.LinCore.Core.Syntax fmt using (Sig; sig; sdom; scod; ⌜_⌝; LTy; Bt)
open import Once.LinCore.Core.Values fmt bw using (MV; mbase)
open import Once.LinCore.Events.Semantics fmt ans bw using (er)
open import Once.LinCore.CoreOpt.Normalise fmt using (SV; sv-unit; sv-pair; sv-inl; sv-inr; sv-var; sv-hidden; sv-lit; sv-op;
  sv-lam1; sv-lamω; sv-lamωᶜ; sv-ct; sv-in; sv-cond; sv-app)
open import Once.LinCore.CoreOpt.NormaliseSound fmt ans bw using (Mt; m-unit; m-pair; m-inl; m-inr; m-var; m-hidden; m-app; m-lit; m-op;
  m-lam1; m-lamω; m-lamωᶜ; m-ct; m-in; m-condˡ; m-condʳ)
open import Once.LinCore.Image.Universe fmt bw using (Univ; cty)
open import Once.LinCore.VCode.Compile.Lower fmt bw using (module Lowering)
open import Once.LinCore.VCode.Arm.Recursion.CoreRun fmt ans bw using (Syms; σS; σS₀; atW)
open import Once.LinCore.VCode.Arm.Recursion.Range fmt ans using (IsBin; bin-01; bin-10; binView; binS; IsCmp; is-cmp; cmpView; cmpS; rngS)
open import Once.Arith.Prim using (p-cmp)
open import Once.LinCore.VCode.Arm.Recursion.Fold0 fmt ans bw using (rngE; ∧₁; ∧₂)

------------------------------------------------------------------------
-- 1. More symbols, the same value
------------------------------------------------------------------------

mt-mono : ∀ {ss ss′ : Syms} → (∀ {x} → x ∈ ss → x ∈ ss′) → ∀ {e A v} → Mt (σS ss) e A v → Mt (σS ss′) e A v
mt-mono s m-unit = m-unit
mt-mono s (m-pair a b) = m-pair (mt-mono s a) (mt-mono s b)
mt-mono s (m-inl a) = m-inl (mt-mono s a)
mt-mono s (m-inr b) = m-inr (mt-mono s b)
mt-mono s (m-var (n , bh , m , a)) = m-var (n , bh , s m , a)
mt-mono s m-hidden = m-hidden
mt-mono s m-lit = m-lit
mt-mono s (m-op eB ma eo ew) = m-op eB (mt-mono s ma) eo ew
mt-mono s (m-lam1 a) = m-lam1 (mt-mono s a)
mt-mono s (m-lamω a) = m-lamω (mt-mono s a)
mt-mono s (m-lamωᶜ a) = m-lamωᶜ (mt-mono s a)
mt-mono s (m-ct a) = m-ct (mt-mono s a)
mt-mono s (m-in a) = m-in (mt-mono s a)
mt-mono s (m-condˡ c a) = m-condˡ (mt-mono s c) (mt-mono s a)
mt-mono s (m-condʳ c b) = m-condʳ (mt-mono s c) (mt-mono s b)

------------------------------------------------------------------------
-- 2. The cuts' symbols
------------------------------------------------------------------------

BH : Set
BH = Σ Base ⟦_⟧b

-- a word's entry
toBH : (A : LTy) → MV A → Maybe BH
toBH (Bt b) (mbase h) = just (b , h)
{-# CATCHALL #-}
toBH A v = nothing

atW-of : ∀ A (v : MV A) {bh} → toBH A v ≡ just bh → atW (proj₂ bh) A (er v)
atW-of (Bt b) (mbase h) refl = refl

-- the `j`th cut at `bs + j`
cutSyms : ℕ → List BH → Syms
cutSyms bs []        = []
cutSyms bs (bh ∷ us) = (bs , bh) ∷ cutSyms (suc bs) us

cut-last : ∀ bs us bh → (bs + length us , bh) ∈ cutSyms bs (us ++ bh ∷ [])
cut-last bs []        bh = here (cong (λ n → n , bh) (Data.Nat.Properties.+-identityʳ bs))
cut-last bs (u ∷ us)  bh = there (subst (λ n → (n , bh) ∈ cutSyms (suc bs) (us ++ bh ∷ [])) (sym (Data.Nat.Properties.+-suc bs (length us))) (cut-last (suc bs) us bh))

cut-pre : ∀ bs us vs {x} → x ∈ cutSyms bs us → x ∈ cutSyms bs (us ++ vs)
cut-pre bs (u ∷ us) vs (here q)  = here q
cut-pre bs (u ∷ us) vs (there m) = there (cut-pre (suc bs) us vs m)

-- the cuts, each with its value, a word
data CV (ss : Syms) : List SV → List BH → Set where
  cv[] : CV ss [] []
  cv∷  : ∀ {c cs bh us A} {v : MV A} → Mt (σS ss) c A v → toBH A v ≡ just bh → CV ss cs us → CV ss (c ∷ cs) (bh ∷ us)

cv-snoc : ∀ {ss cs us c bh A} {v : MV A} → CV ss cs us → Mt (σS ss) c A v → toBH A v ≡ just bh → CV ss (cs ++ c ∷ []) (us ++ bh ∷ [])
cv-snoc cv[] d q = cv∷ d q cv[]
cv-snoc (cv∷ d′ q′ cv) d q = cv∷ d′ q′ (cv-snoc cv d q)

cv-len : ∀ {ss cs us} → CV ss cs us → length cs ≡ length us
cv-len cv[] = refl
cv-len (cv∷ _ _ cv) = cong suc (cv-len cv)

------------------------------------------------------------------------
-- 3. A cut is a word
------------------------------------------------------------------------

private
  -- a binary word op's answer is a word
  bin-bh : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsBin e → ∀ {B′} (w : MV B′) (eB : ⌜ scod (sig (mk-info' n e bA cB)) ⌝ ≡ B′)
         → Σ BH λ bh → toBH B′ w ≡ just bh
  bin-bh n e (b-* b-Int b-Int) {b-Int} (bin-01 o) (mbase u) refl = (int , u) , refl
  bin-bh n e (b-* b-Int b-Int) {b-Int} (bin-10 o) (mbase u) refl = (int , u) , refl

  var-bh : ∀ {ss k A} (v : MV A) → σS₀ ss k A (er v) → Σ BH λ bh → toBH A v ≡ just bh
  var-bh {A = Bt b} (mbase h) _ = (b , h) , refl
  var-bh {A = LTy.One} v (_ , _ , _ , ())
  var-bh {A = LTy.Zero} v (_ , _ , _ , ())
  var-bh {A = _ LTy.⊗t _} v (_ , _ , _ , ())
  var-bh {A = _ LTy.⊕t _} v (_ , _ , _ , ())
  var-bh {A = LTy.Ct _ _} v (_ , _ , _ , ())
  var-bh {A = LTy.Fn _ _ _ _} v (_ , _ , _ , ())
  var-bh {A = LTy.Nu _} v (_ , _ , _ , ())
  var-bh {A = LTy.μt _} v (_ , _ , _ , ())

-- (H6) not a comparison, not a test (whose answers, a truth and a pick, are not taken as one word)
NotCmp : SV → Set
NotCmp e = (∀ {s a} → e ≡ sv-op s a → cmpS s ≡ false) × (∀ {c a b} → e ≡ sv-cond c a b → ⊥)

-- (a symbol, a literal, a binary word op: a word)
bh-of : ∀ {ss e A v} → Mt (σS ss) e A v → rngE e ≡ true → NotCmp e → (∀ {a b} → e ≡ sv-pair a b → ⊥) → (e ≡ sv-unit → ⊥) → Σ BH λ bh → toBH A v ≡ just bh
bh-of (m-var {v = v} x) _ _ _ _ = var-bh v x
bh-of (m-lit {b} {z}) _ _ _ _ = _ , refl
bh-of {v = w} (m-op {s = sig (mk-info' n e bA cB)} eB ma eo ew) q nc _ _ = by (binView e) refl
  where
    by : ∀ m → binView e ≡ m → Σ BH λ bh → toBH _ w ≡ just bh
    by (just ib) _ = bin-bh n e bA ib w eB
    by nothing eq = ⊥-elim (absurd (trans (sym (trans (cong (λ m → Data.Maybe.Base.is-just m ∨ Data.Maybe.Base.is-just (cmpView e)) eq) (proj₁ nc refl)))
                                          (∧₁ (rngS (sig (mk-info' n e bA cB))) q)))
      where absurd : false ≡ true → ⊥
            absurd ()
bh-of m-unit _ _ _ nu = ⊥-elim (nu refl)
bh-of (m-pair _ _) _ _ np _ = ⊥-elim (np refl)
bh-of (m-inl _) () _ _ _
bh-of (m-inr _) () _ _ _
bh-of m-hidden () _ _ _
bh-of (m-app _ _ _) () _ _ _
bh-of (m-lam1 _) () _ _ _
bh-of (m-lamω _) () _ _ _
bh-of (m-lamωᶜ _) () _ _ _
bh-of (m-ct _) () _ _ _
bh-of (m-in _) () _ _ _
bh-of (m-condˡ _ _) _ nc _ _ = ⊥-elim (proj₂ nc refl)
bh-of (m-condʳ _ _) _ nc _ _ = ⊥-elim (proj₂ nc refl)

------------------------------------------------------------------------
-- 4. ★★ The cuts keep the value
------------------------------------------------------------------------

-- a list of expressions, each with its value
data Mts (ss : Syms) : List SV → List (Σ LTy MV) → Set where
  []  : Mts ss [] []
  _∷_ : ∀ {e es A v avs} → Mt (σS ss) e A v → Mts ss es avs → Mts ss (e ∷ es) ((A , v) ∷ avs)

mts-mono : ∀ {ss ss′ : Syms} → (∀ {x} → x ∈ ss → x ∈ ss′) → ∀ {es avs} → Mts ss es avs → Mts ss′ es avs
mts-mono s [] = []
mts-mono s (d ∷ ds) = mt-mono s d ∷ mts-mono s ds

rngL : List SV → Bool
rngL []       = true
rngL (e ∷ es) = rngE e ∧ rngL es

-- ★ the symbols with fresh ones from `bs`, each a word's (the cuts', the held words')
module XS (ss : Syms) (bs : ℕ) where
  -- the symbols with the cuts'
  Ext : List BH → Syms
  Ext us = ss ++ cutSyms bs us

  pre-ext : ∀ us vs {x} → x ∈ Ext us → x ∈ Ext (us ++ vs)
  pre-ext us vs m = by (Data.List.Membership.Propositional.Properties.∈-++⁻ ss m)
    where
      open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
      by : _ ⊎ _ → _
      by (inj₁ m₁) = ∈-++⁺ˡ m₁
      by (inj₂ m₂) = ∈-++⁺ʳ ss (cut-pre bs us vs m₂)

  ext-assoc : ∀ us vs₁ vs₂ {x} → x ∈ Ext (us ++ vs₁) → x ∈ Ext (us ++ (vs₁ ++ vs₂))
  ext-assoc us vs₁ vs₂ m = subst (λ l → _ ∈ Ext l) (Data.List.Properties.++-assoc us vs₁ vs₂) (pre-ext (us ++ vs₁) vs₂ m)

  record CutR (cs : List SV) (us : List BH) (r : SV × List SV) {A} (v : MV A) : Set where
    field
      vs : List BH
      cv : CV ss (proj₂ r) (us ++ vs)
      mt : Mt (σS (Ext (us ++ vs))) (proj₁ r) A v

  ∧f : ∀ b → b ∧ false ≡ false
  ∧f true  = refl
  ∧f false = refl

  ff : false ≡ true → ⊥
  ff ()

  -- …over a list of expressions
  record CutsR (cs : List SV) (us : List BH) (r : List SV × List SV) (avs : List (Σ LTy MV)) : Set where
    field
      vs  : List BH
      cv  : CV ss (proj₂ r) (us ++ vs)
      mts : Mts (Ext (us ++ vs)) (proj₁ r) avs

  -- a cut of a word: its symbol
  wordCut : ∀ {e A v} (d : Mt (σS ss) e A v) → rngE e ≡ true → NotCmp e → (∀ {a b} → e ≡ sv-pair a b → ⊥) → (e ≡ sv-unit → ⊥)
          → ∀ cs us → CV ss cs us → CutR cs us (sv-var (bs + length cs) , cs ++ e ∷ []) v
  wordCut {A = A} {v} d re nc′ np′ nu′ cs us cv =
    let (bh , ebh) = bh-of d re nc′ np′ nu′
    in record { vs = bh ∷ [] ; cv = cv-snoc cv d ebh
              ; mt = m-var (0 , bh , ∈-++⁺ʳ ss (subst (λ n → (n , bh) ∈ cutSyms bs (us ++ bh ∷ [])) (cong (bs +_) (sym (cv-len cv))) (cut-last bs us bh))
                           , atW-of A v ebh) }


-- (H6) ★ no comparison held whole: `cut`'s holds, each a word (decided: a truth is no held word); `const`, `early`
-- the tree recursion's (`TreeRecCode`)
heldEP : (SV → Bool) → (SV → Bool) → Bool → SV → Bool
heldEP co ea ops (sv-pair a b) = heldEP co ea ops a ∧ heldEP co ea ops b
heldEP co ea ops (sv-op s a)   = if co a then true else (if ops ∧ ea a then not (cmpS s) else heldEP co ea ops a)
{-# CATCHALL #-}
heldEP co ea ops e             = true

heldLP : (SV → Bool) → (SV → Bool) → Bool → List SV → Bool
heldLP co ea ops []       = true
heldLP co ea ops (e ∷ es) = heldEP co ea ops e ∧ heldLP co ea ops es

-- a node's expressions split: each in range, held words either way
splitOK : (SV → Bool) → (SV → Bool) → List SV → Bool
splitOK co ea es = rngL es ∧ (heldLP co ea true es ∧ heldLP co ea false es)

module CK (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV)
          (ss : Syms) (hb : Bool) (k bs : ℕ) where
  open Lowering U ncty using (module TreeRecCode)
  module TR = TreeRecCode own xT wC w ks g nils nodes
  open XS ss bs

  private
    np : ∀ {e} → TR.wordV (TR.nilOf k e) ≡ true → ∀ {a b} → e ≡ sv-pair a b → ⊥
    np q refl = ff q

    nu : ∀ {e} → TR.cutsAt hb k e ≡ true → e ≡ sv-unit → ⊥
    nu q refl = ff (trans (sym (∧f hb)) q)

    -- (H6) a comparison is neither an add nor a multiply: no fold makes it a word
    foldOp-cmp : ∀ n o bA {cB} x → TR.wordV (TR.foldOp (sig (mk-info' n (primV (p-cmp o)) bA cB)) x) ≡ false
    foldOp-cmp n o bA (sv-pair _ _) = refl
    foldOp-cmp n o bA sv-unit = refl
    foldOp-cmp n o bA (sv-inl _) = refl
    foldOp-cmp n o bA (sv-inr _) = refl
    foldOp-cmp n o bA (sv-var _) = refl
    foldOp-cmp n o bA sv-hidden = refl
    foldOp-cmp n o bA (sv-lit _) = refl
    foldOp-cmp n o bA (sv-op _ _) = refl
    foldOp-cmp n o bA (sv-lam1 _ _ _) = refl
    foldOp-cmp n o bA (sv-lamω _ _ _) = refl
    foldOp-cmp n o bA (sv-lamωᶜ _ _ _) = refl
    foldOp-cmp n o bA (sv-ct _) = refl
    foldOp-cmp n o bA (sv-in _) = refl
    foldOp-cmp n o bA (sv-cond _ _ _) = refl
    foldOp-cmp n o bA (sv-app _ _) = refl

    cmp-nw : ∀ n {A B} (e : SigOpSem A B) bA {cB} → IsCmp e → ∀ a → TR.wordV (TR.nilOf k (sv-op (sig (mk-info' n e bA cB)) a)) ≡ false
    cmp-nw n _ bA (is-cmp o) a = foldOp-cmp n o bA (TR.fold0 (TR.subK k a))

    -- …so what is cut whole as a word is not a comparison
    nckO : ∀ {e} → TR.wordV (TR.nilOf k e) ≡ true → ∀ {s a} → e ≡ sv-op s a → cmpS s ≡ false
    nckO qw {sig (mk-info' n e bA cB)} {a} refl = byc (cmpView e) refl
      where
        byc : ∀ m → cmpView e ≡ m → Data.Maybe.Base.is-just (cmpView e) ≡ false
        byc nothing  q = cong Data.Maybe.Base.is-just q
        byc (just ic) _ = ⊥-elim (ff (trans (sym (cmp-nw n e bA ic a)) qw))

    nck : ∀ {e} → TR.wordV (TR.nilOf k e) ≡ true → NotCmp e
    nck qw = nckO qw , λ { refl → ff qw }


  mutual
    cutK-mt : ∀ {e A v} (d : Mt (σS ss) e A v) → rngE e ≡ true → ∀ cs us → CV ss cs us → CutR cs us (TR.cutK hb k bs e cs) v
    cutK-mt {e} {A} {v} d re cs us cv = by (TR.cutsAt hb k e) refl (TR.wordV (TR.nilOf k e)) refl
      where
        by : ∀ c → TR.cutsAt hb k e ≡ c → ∀ wv → TR.wordV (TR.nilOf k e) ≡ wv
           → CutR cs us (if not c then (e , cs) else (if wv then (sv-var (bs + length cs) , cs ++ e ∷ []) else TR.cutIn hb k bs e cs)) v
        by false qc wv qw = record { vs = [] ; cv = subst (CV ss cs) (sym (Data.List.Properties.++-identityʳ us)) cv ; mt = mt-mono ∈-++⁺ˡ d }
        by true  qc true  qw = wordCut d re (nck qw) (np qw) (nu qc) cs us cv
        by true  qc false qw = cutIn-mt d re qc cs us cv

    cutIn-mt : ∀ {e A v} (d : Mt (σS ss) e A v) → rngE e ≡ true → TR.cutsAt hb k e ≡ true → ∀ cs us → CV ss cs us
             → CutR cs us (TR.cutIn hb k bs e cs) v
    cutIn-mt (m-pair {a = a} {b = b} da db) re qc cs us cv =
      let r₁ = cutK-mt da (∧₁ (rngE a) re) cs us cv
          r₂ = cutK-mt db (∧₂ (rngE a) re) (proj₂ (TR.cutK hb k bs a cs)) (us ++ CutR.vs r₁) (CutR.cv r₁)
      in record { vs = CutR.vs r₁ ++ CutR.vs r₂
                ; cv = subst (CV ss _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.cv r₂)
                ; mt = m-pair (mt-mono (ext-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.mt r₁))
                              (subst (λ l → Mt (σS (Ext l)) _ _ _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.mt r₂)) }
    cutIn-mt (m-op {s = s} eB ma eo ew) re qc cs us cv =
      let r = cutK-mt ma (∧₂ (rngS s) re) cs us cv in record { vs = CutR.vs r ; cv = CutR.cv r ; mt = m-op eB (CutR.mt r) eo ew }
    cutIn-mt d@(m-var x) re qc cs us cv = wordCut d re ((λ ()) , (λ ())) (λ ()) (λ ()) cs us cv
    cutIn-mt m-lit re qc cs us cv = ⊥-elim (ff (trans (sym (∧f hb)) qc))
    cutIn-mt m-unit re qc cs us cv = ⊥-elim (ff (trans (sym (∧f hb)) qc))
    cutIn-mt (m-inl _) () qc cs us cv
    cutIn-mt (m-inr _) () qc cs us cv
    cutIn-mt m-hidden () qc cs us cv
    cutIn-mt (m-app _ _ _) () qc cs us cv
    cutIn-mt (m-lam1 _) () qc cs us cv
    cutIn-mt (m-lamω _) () qc cs us cv
    cutIn-mt (m-lamωᶜ _) () qc cs us cv
    cutIn-mt (m-ct _) () qc cs us cv
    cutIn-mt (m-in _) () qc cs us cv
    cutIn-mt (m-condˡ _ _) re qc cs us cv = ⊥-elim (ff (trans (sym (∧f hb)) qc))
    cutIn-mt (m-condʳ _ _) re qc cs us cv = ⊥-elim (ff (trans (sym (∧f hb)) qc))

  cutsK-mt : ∀ {es avs} → Mts ss es avs → rngL es ≡ true → ∀ cs us → CV ss cs us → CutsR cs us (TR.cutsK hb k bs es cs) avs
  cutsK-mt [] _ cs us cv = record { vs = [] ; cv = subst (CV ss cs) (sym (Data.List.Properties.++-identityʳ us)) cv ; mts = [] }
  cutsK-mt (_∷_ {e = e} {es = es} d ds) re cs us cv =
    let r₁ = cutK-mt d (∧₁ (rngE e) re) cs us cv
        r₂ = cutsK-mt ds (∧₂ (rngE e) re) (proj₂ (TR.cutK hb k bs e cs)) (us ++ CutR.vs r₁) (CutR.cv r₁)
    in record { vs = CutR.vs r₁ ++ CutsR.vs r₂
              ; cv = subst (CV ss _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutsR.cv r₂)
              ; mts = mt-mono (ext-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutR.mt r₁)
                      ∷ subst (λ l → Mts (Ext l) _ _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutsR.mts r₂) }

------------------------------------------------------------------------
-- 5. A symbol stands for one value (its key is unique)
------------------------------------------------------------------------

Keyed : Syms → Set
Keyed ss = Data.List.Relation.Unary.Unique.Propositional.Unique (Data.List.Base.map proj₁ ss)

var-entry : ∀ {ss i A} {v : MV A} → σS₀ ss i A (er v) → Σ BH λ bh → (i , bh) ∈ ss × toBH A v ≡ just bh
var-entry {A = Bt b} {mbase h} (n , bh , m , at) = bh , m , cong just at
var-entry {A = LTy.One} (_ , _ , _ , ())
var-entry {A = LTy.Zero} (_ , _ , _ , ())
var-entry {A = _ LTy.⊗t _} (_ , _ , _ , ())
var-entry {A = _ LTy.⊕t _} (_ , _ , _ , ())
var-entry {A = LTy.Ct _ _} (_ , _ , _ , ())
var-entry {A = LTy.Fn _ _ _ _} (_ , _ , _ , ())
var-entry {A = LTy.Nu _} (_ , _ , _ , ())
var-entry {A = LTy.μt _} (_ , _ , _ , ())

uniq-key : ∀ {ss : Syms} → Keyed ss → ∀ {i x y} → (i , x) ∈ ss → (i , y) ∈ ss → x ≡ y
uniq-key (a ∷ u) (here refl) (here refl) = refl
uniq-key (a ∷ u) (here refl) (there m) =
  ⊥-elim (Data.List.Relation.Unary.All.lookup a (Data.List.Membership.Propositional.Properties.∈-map⁺ proj₁ m) refl)
uniq-key (a ∷ u) (there m) (here refl) =
  ⊥-elim (Data.List.Relation.Unary.All.lookup a (Data.List.Membership.Propositional.Properties.∈-map⁺ proj₁ m) refl)
uniq-key (a ∷ u) (there m) (there m′) = uniq-key u m m′

-- two derivations of one symbol: one entry
same-var : ∀ {ss} → Keyed ss → ∀ {i A A′} {v : MV A} {v′ : MV A′} {bh′} → Mt (σS ss) (sv-var i) A v → Mt (σS ss) (sv-var i) A′ v′
         → toBH A′ v′ ≡ just bh′ → toBH A v ≡ just bh′
same-var ky (m-var x) (m-var x′) e′ =
  let (bh , m , e) = var-entry x ; (bh₂ , m₂ , e₂) = var-entry x′
  in trans e (cong just (trans (uniq-key ky m m₂) (just-inj (trans (sym e₂) e′))))
  where
    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

------------------------------------------------------------------------
-- 5b. ★★ A pick's cuts keep the value (`TreeRecCode.cutX`/`cutsX`, plan 0.159 height B): only the leaves the join
-- carries are cut, a symbol cut twice one name (`idxV`); so a symbol stands for one value (`Keyed`)
------------------------------------------------------------------------

module CX (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV)
          (ss : Syms) (ky : Keyed ss) (k bs : ℕ) where
  open Lowering U ncty using (module TreeRecCode)
  module TR = TreeRecCode own xT wC w ks g nils nodes
  open XS ss bs

  private
    just-inj′ : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj′ refl = refl

    -- (the first cut of a symbol: its index, the symbol's value, the cut's name)
    At : ℕ → ℕ → List BH → ℕ → Set
    At v j us m = Σ LTy λ A′ → Σ (MV A′) λ v′ → Σ BH λ bh′
                → Mt (σS ss) (sv-var v) A′ v′ × (toBH A′ v′ ≡ just bh′) × ((bs + m , bh′) ∈ cutSyms (bs + j) us)

    idx-split : ∀ c v j cs → (Σ ℕ λ u → (c ≡ sv-var u) × (TR.idxV v j (c ∷ cs) ≡ (if u ≡ᵇ v then just j else TR.idxV v (suc j) cs)))
                           ⊎ (TR.idxV v j (c ∷ cs) ≡ TR.idxV v (suc j) cs)
    idx-split (sv-var u) v j cs = inj₁ (u , refl , refl)
    idx-split sv-unit v j cs = inj₂ refl
    idx-split (sv-pair _ _) v j cs = inj₂ refl
    idx-split (sv-inl _) v j cs = inj₂ refl
    idx-split (sv-inr _) v j cs = inj₂ refl
    idx-split sv-hidden v j cs = inj₂ refl
    idx-split (sv-lit _) v j cs = inj₂ refl
    idx-split (sv-op _ _) v j cs = inj₂ refl
    idx-split (sv-lam1 _ _ _) v j cs = inj₂ refl
    idx-split (sv-lamω _ _ _) v j cs = inj₂ refl
    idx-split (sv-lamωᶜ _ _ _) v j cs = inj₂ refl
    idx-split (sv-ct _) v j cs = inj₂ refl
    idx-split (sv-in _) v j cs = inj₂ refl
    idx-split (sv-cond _ _ _) v j cs = inj₂ refl
    idx-split (sv-app _ _) v j cs = inj₂ refl

    shift : ∀ j us {m bh′} → (bs + m , bh′) ∈ cutSyms (bs + suc j) us → (bs + m , bh′) ∈ cutSyms (suc (bs + j)) us
    shift j us {m} {bh′} x = subst (λ n → (bs + m , bh′) ∈ cutSyms n us) (Data.Nat.Properties.+-suc bs j) x

    mutual
      idx-at : ∀ v j {cs us} → CV ss cs us → ∀ {m} → TR.idxV v j cs ≡ just m → At v j us m
      idx-at v j cv[] ()
      idx-at v j (cv∷ {c = c} {cs = cs} d e cv) q = idx-cons v j d e cv (idx-split c v j cs) q

      idx-cons : ∀ v j {c cs bh us A} {w : MV A} → Mt (σS ss) c A w → toBH A w ≡ just bh → CV ss cs us → ∀ {m}
               → ((Σ ℕ λ u → (c ≡ sv-var u) × (TR.idxV v j (c ∷ cs) ≡ (if u ≡ᵇ v then just j else TR.idxV v (suc j) cs)))
                  ⊎ (TR.idxV v j (c ∷ cs) ≡ TR.idxV v (suc j) cs))
               → TR.idxV v j (c ∷ cs) ≡ just m → At v j (bh ∷ us) m
      idx-cons v j d e cv (inj₁ (u , refl , e₁)) q = idx-var v j u (u ≡ᵇ v) refl d e cv (trans (sym e₁) q)
      idx-cons v j {us = us} d e cv (inj₂ e₂) q =
        let (A′ , v′ , bh′ , d′ , e′ , m′) = idx-at v (suc j) cv (trans (sym e₂) q) in A′ , v′ , bh′ , d′ , e′ , there (shift j us m′)

      idx-var : ∀ v j u b → (u ≡ᵇ v) ≡ b → ∀ {cs bh us A} {w : MV A} → Mt (σS ss) (sv-var u) A w → toBH A w ≡ just bh → CV ss cs us
              → ∀ {m} → (if b then just j else TR.idxV v (suc j) cs) ≡ just m → At v j (bh ∷ us) m
      idx-var v j u true eb {bh = bh} {A = A} {w} d e cv q =
        A , w , bh , subst (λ x → Mt (σS ss) (sv-var x) A w) (Data.Nat.Properties.≡ᵇ⇒≡ u v (subst Data.Bool.Base.T (sym eb) _)) d , e
          , here (cong (λ n → bs + n , bh) (sym (just-inj′ q)))
      idx-var v j u false eb {us = us} d e cv q =
        let (A′ , v′ , bh′ , d′ , e′ , m′) = idx-at v (suc j) cv q in A′ , v′ , bh′ , d′ , e′ , there (shift j us m′)

    -- a symbol's cut: the name of its first cut, or a new one
    leaf-by : ∀ {i A v} cs r → TR.idxV i 0 cs ≡ r → (d : Mt (σS ss) (sv-var i) A v) → rngE (sv-var i) ≡ true → ∀ us → CV ss cs us
            → CutR cs us (Data.Maybe.Base.maybe′ (λ j → sv-var (bs + j) , cs) (sv-var (bs + length cs) , cs ++ sv-var i ∷ []) r) v
    leaf-by cs nothing  q d re us cv = wordCut d re ((λ ()) , (λ ())) (λ ()) (λ ()) cs us cv
    leaf-by {i} {A} {v} cs (just j) q d re us cv =
      let (A′ , v′ , bh′ , d′ , e′ , m′) = idx-at i 0 cv q
      in record { vs = [] ; cv = subst (CV ss cs) (sym (Data.List.Properties.++-identityʳ us)) cv
                ; mt = m-var (0 , bh′ , ∈-++⁺ʳ ss (cut-pre bs us [] (subst (λ n → (bs + j , bh′) ∈ cutSyms n us) (Data.Nat.Properties.+-identityʳ bs) m′))
                             , atW-of A v (same-var ky d d′ e′)) }

  mutual
    cutX-mt : ∀ {e A v} (d : Mt (σS ss) e A v) → rngE e ≡ true → ∀ cs us → CV ss cs us → CutR cs us (TR.cutX k bs e cs) v
    cutX-mt {e} d re cs us cv = cutX-by (TR.cutsAt true k e) refl d re cs us cv

    cutX-by : ∀ {e A v} c → TR.cutsAt true k e ≡ c → (d : Mt (σS ss) e A v) → rngE e ≡ true → ∀ cs us → CV ss cs us
            → CutR cs us (if not c then (e , cs) else TR.cutXIn k bs e cs) v
    cutX-by false qc d re cs us cv = record { vs = [] ; cv = subst (CV ss cs) (sym (Data.List.Properties.++-identityʳ us)) cv ; mt = mt-mono ∈-++⁺ˡ d }
    cutX-by true  qc d re cs us cv = cutXIn-mt d re qc cs us cv

    cutXIn-mt : ∀ {e A v} (d : Mt (σS ss) e A v) → rngE e ≡ true → TR.cutsAt true k e ≡ true → ∀ cs us → CV ss cs us
              → CutR cs us (TR.cutXIn k bs e cs) v
    cutXIn-mt (m-pair {a = a} {b = b} da db) re qc cs us cv =
      let r₁ = cutX-mt da (∧₁ (rngE a) re) cs us cv
          r₂ = cutX-mt db (∧₂ (rngE a) re) (proj₂ (TR.cutX k bs a cs)) (us ++ CutR.vs r₁) (CutR.cv r₁)
      in record { vs = CutR.vs r₁ ++ CutR.vs r₂
                ; cv = subst (CV ss _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.cv r₂)
                ; mt = m-pair (mt-mono (ext-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.mt r₁))
                              (subst (λ l → Mt (σS (Ext l)) _ _ _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.mt r₂)) }
    cutXIn-mt (m-op {s = s} eB ma eo ew) re qc cs us cv =
      let r = cutX-mt ma (∧₂ (rngS s) re) cs us cv in record { vs = CutR.vs r ; cv = CutR.cv r ; mt = m-op eB (CutR.mt r) eo ew }
    cutXIn-mt d@(m-var x) re qc cs us cv = leaf-by cs _ refl d re us cv
    cutXIn-mt m-lit re qc cs us cv = ⊥-elim (ff qc)
    cutXIn-mt m-unit re qc cs us cv = ⊥-elim (ff qc)
    cutXIn-mt (m-inl _) () qc cs us cv
    cutXIn-mt (m-inr _) () qc cs us cv
    cutXIn-mt m-hidden () qc cs us cv
    cutXIn-mt (m-app _ _ _) () qc cs us cv
    cutXIn-mt (m-lam1 _) () qc cs us cv
    cutXIn-mt (m-lamω _) () qc cs us cv
    cutXIn-mt (m-lamωᶜ _) () qc cs us cv
    cutXIn-mt (m-ct _) () qc cs us cv
    cutXIn-mt (m-in _) () qc cs us cv
    cutXIn-mt (m-condˡ _ _) re qc cs us cv = ⊥-elim (ff qc)
    cutXIn-mt (m-condʳ _ _) re qc cs us cv = ⊥-elim (ff qc)

  cutsX-mt : ∀ {es avs} → Mts ss es avs → rngL es ≡ true → ∀ cs us → CV ss cs us → CutsR cs us (TR.cutsX k bs es cs) avs
  cutsX-mt [] _ cs us cv = record { vs = [] ; cv = subst (CV ss cs) (sym (Data.List.Properties.++-identityʳ us)) cv ; mts = [] }
  cutsX-mt (_∷_ {e = e} {es = es} d ds) re cs us cv =
    let r₁ = cutX-mt d (∧₁ (rngE e) re) cs us cv
        r₂ = cutsX-mt ds (∧₂ (rngE e) re) (proj₂ (TR.cutX k bs e cs)) (us ++ CutR.vs r₁) (CutR.cv r₁)
    in record { vs = CutR.vs r₁ ++ CutsR.vs r₂
              ; cv = subst (CV ss _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutsR.cv r₂)
              ; mts = mt-mono (ext-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutR.mt r₁)
                      ∷ subst (λ l → Mts (Ext l) _ _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutsR.mts r₂) }

------------------------------------------------------------------------
-- 6. ★★ The held words keep the value (`TreeRecCode.split`: `cut`, `cuts`, `hold`)
------------------------------------------------------------------------

module SP (U : Univ) (ncty : ∀ {F S} → (F , S) ∈ Univ.nus U → cty (F , S) ∈ Univ.cts U)
          (own : Bool) (xT wC w : ℕ) (ks : List ℕ) (g : CanonicalName) (nils nodes : List SV)
          (ss : Syms) (ky : Keyed ss) where
  open Lowering U ncty using (module TreeRecCode; isField)
  module TR = TreeRecCode own xT wC w ks g nils nodes
  open XS ss TR.b₀

  private
    isField-inv : ∀ i u → isField i u ≡ true → u ≡ sv-var i
    isField-inv i (sv-var k) q = cong sv-var (sym (Data.Nat.Properties.≡ᵇ⇒≡ i k (subst Data.Bool.Base.T (sym q) _)))
    isField-inv i sv-unit ()
    isField-inv i (sv-pair _ _) ()
    isField-inv i (sv-inl _) ()
    isField-inv i (sv-inr _) ()
    isField-inv i sv-hidden ()
    isField-inv i (sv-lit _) ()
    isField-inv i (sv-op _ _) ()
    isField-inv i (sv-lam1 _ _ _) ()
    isField-inv i (sv-lamω _ _ _) ()
    isField-inv i (sv-lamωᶜ _ _ _) ()
    isField-inv i (sv-ct _) ()
    isField-inv i (sv-in _) ()
    isField-inv i (sv-cond _ _ _) ()
    isField-inv i (sv-app _ _) ()

    just-inj : ∀ {X : Set} {a b : X} → just a ≡ just b → a ≡ b
    just-inj refl = refl

  -- (no other expression is held already)
  sameH-nv : ∀ e u → (∀ {i} → e ≡ sv-var i → ⊥) → TR.sameH e u ≡ false
  sameH-nv (sv-var i) u nv = ⊥-elim (nv refl)
  sameH-nv sv-unit u nv = refl
  sameH-nv (sv-pair _ _) u nv = refl
  sameH-nv (sv-inl _) u nv = refl
  sameH-nv (sv-inr _) u nv = refl
  sameH-nv sv-hidden u nv = refl
  sameH-nv (sv-lit _) u nv = refl
  sameH-nv (sv-op _ _) u nv = refl
  sameH-nv (sv-lam1 _ _ _) u nv = refl
  sameH-nv (sv-lamω _ _ _) u nv = refl
  sameH-nv (sv-lamωᶜ _ _ _) u nv = refl
  sameH-nv (sv-ct _) u nv = refl
  sameH-nv (sv-in _) u nv = refl
  sameH-nv (sv-cond _ _ _) u nv = refl
  sameH-nv (sv-app _ _) u nv = refl

  held-no : ∀ e → (∀ {i} → e ≡ sv-var i → ⊥) → ∀ k hs → TR.heldIx e k hs ≡ nothing
  held-no e nv k [] = refl
  held-no e nv k (u ∷ hs) = trans (cong (λ t → if t then just k else TR.heldIx e (suc k) hs) (sameH-nv e u nv)) (held-no e nv (suc k) hs)

  -- a symbol held already: its held word's entry
  held-at : ∀ {i A v} → Mt (σS ss) (sv-var i) A v → ∀ k₀ hs us → CV ss hs us → ∀ {k} → TR.heldIx (sv-var i) k₀ hs ≡ just k
          → Σ BH λ bh → (TR.b₀ + k , bh) ∈ cutSyms (TR.b₀ + k₀) us × toBH A v ≡ just bh
  held-at dv k₀ [] us cv ()
  held-at {i} dv k₀ (u ∷ hs) (bh′ ∷ us) (cv∷ du ebh cv) {k} q = by (isField i u) refl q
    where
      by : ∀ t → isField i u ≡ t → (if t then just k₀ else TR.heldIx (sv-var i) (suc k₀) hs) ≡ just k
         → Σ BH λ bh → (TR.b₀ + k , bh) ∈ cutSyms (TR.b₀ + k₀) (bh′ ∷ us) × toBH _ _ ≡ just bh
      by true  qf q′ = bh′ , here (cong (λ n → TR.b₀ + n , bh′) (sym (just-inj q′)))
                     , same-var ky dv (subst (λ e → Mt (σS ss) e _ _) (isField-inv i u qf) du) ebh
      by false qf q′ = let (bh , m , e) = held-at dv (suc k₀) hs us cv q′
                       in bh , there (subst (λ n → (TR.b₀ + k , bh) ∈ cutSyms n us) (Data.Nat.Properties.+-suc TR.b₀ k₀) m) , e

  -- ★ `hold`: a held symbol's word, or a new held word
  hold-mt : ∀ {e A v} (d : Mt (σS ss) e A v) → rngE e ≡ true → NotCmp e → (∀ {a b} → e ≡ sv-pair a b → ⊥) → (e ≡ sv-unit → ⊥)
          → ∀ hs us → CV ss hs us → CutR hs us (TR.hold e hs) v
  hold-mt {e} {A} {v} d re nc np nu hs us cv = by (TR.heldIx e 0 hs) refl
    where
      by : ∀ m → TR.heldIx e 0 hs ≡ m → CutR hs us (TR.holdAt e hs m) v
      by nothing  q = wordCut d re nc np nu hs us cv
      by (just k) q = byV d q
        where
          byV : ∀ {e′} → Mt (σS ss) e′ A v → TR.heldIx e′ 0 hs ≡ just k → CutR hs us (TR.holdAt e′ hs (just k)) v
          nj : just k ≡ nothing → ⊥
          nj ()
          byV dv@(m-var {k = i} x) q′ =
            let (bh , m , ebh) = held-at dv 0 hs us cv q′
            in record { vs = [] ; cv = subst (CV ss hs) (sym (Data.List.Properties.++-identityʳ us)) cv
                      ; mt = m-var (0 , bh , ∈-++⁺ʳ ss (subst (λ n → (TR.b₀ + k , bh) ∈ cutSyms n (us ++ [])) (Data.Nat.Properties.+-identityʳ TR.b₀)
                                         (cut-pre (TR.b₀ + 0) us [] m)) , atW-of A v ebh) }
          byV (m-op _ _ _ _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-pair _ _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV m-unit q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-inl _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-inr _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV m-hidden q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-app _ _ _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV m-lit q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-lam1 _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-lamω _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-lamωᶜ _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-ct _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-in _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-condˡ _ _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))
          byV (m-condʳ _ _) q′ = ⊥-elim (nj (trans (sym q′) (held-no _ (λ ()) 0 hs)))

  private
    noCut : ∀ {e A v} → Mt (σS ss) e A v → ∀ hs us → CV ss hs us → CutR hs us (e , hs) v
    noCut d hs us cv = record { vs = [] ; cv = subst (CV ss hs) (sym (Data.List.Properties.++-identityʳ us)) cv ; mt = mt-mono ∈-++⁺ˡ d }

  heldE : Bool → SV → Bool
  heldE = heldEP TR.const TR.early

  heldL : Bool → List SV → Bool
  heldL = heldLP TR.const TR.early

  private
    not-t : ∀ b → not b ≡ true → b ≡ false
    not-t false _ = refl

  -- ★ `cut`: the held words (a symbol before the last child's answer, or with `ops` an op known before it), each a
  -- held symbol
  cutH-mt : ∀ ops {e A v} (d : Mt (σS ss) e A v) → rngE e ≡ true → heldE ops e ≡ true → ∀ hs us → CV ss hs us → CutR hs us (TR.cut ops e hs) v
  cutH-mt ops {A = A} {v} d@(m-var {k = i} x) re he hs us cv = by (i Data.Nat.Base.<ᵇ TR.aₗ)
    where
      by : ∀ t → CutR hs us (if t then TR.hold (sv-var i) hs else (sv-var i , hs)) v
      by true  = hold-mt d re ((λ ()) , (λ ())) (λ ()) (λ ()) hs us cv
      by false = noCut d hs us cv
  cutH-mt ops (m-pair {a = a} {b = b} da db) re he hs us cv =
    let r₁ = cutH-mt ops da (∧₁ (rngE a) re) (∧₁ (heldE ops a) he) hs us cv
        r₂ = cutH-mt ops db (∧₂ (rngE a) re) (∧₂ (heldE ops a) he) (proj₂ (TR.cut ops a hs)) (us ++ CutR.vs r₁) (CutR.cv r₁)
    in record { vs = CutR.vs r₁ ++ CutR.vs r₂
              ; cv = subst (CV ss _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.cv r₂)
              ; mt = m-pair (mt-mono (ext-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.mt r₁))
                            (subst (λ l → Mt (σS (Ext l)) _ _ _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutR.vs r₂)) (CutR.mt r₂)) }
  cutH-mt ops {A = A} {v} d@(m-op {s = s} {sx = a} eB ma eo ew) re he hs us cv = by (TR.const a) (ops ∧ TR.early a) he
    where
      by : ∀ c t → (if c then true else (if t then not (cmpS s) else heldE ops a)) ≡ true
         → CutR hs us (if c then (sv-op s a , hs) else (if t then TR.hold (sv-op s a) hs else (sv-op s (proj₁ (TR.cut ops a hs)) , proj₂ (TR.cut ops a hs)))) v
      by true  t     _ = noCut d hs us cv
      by false true  h = hold-mt d re ((λ { refl → not-t (cmpS s) h }) , (λ ())) (λ ()) (λ ()) hs us cv
      by false false h = let r = cutH-mt ops ma (∧₂ (rngS s) re) h hs us cv in record { vs = CutR.vs r ; cv = CutR.cv r ; mt = m-op eB (CutR.mt r) eo ew }
  cutH-mt ops d@m-lit re he hs us cv = noCut d hs us cv
  cutH-mt ops d@m-unit re he hs us cv = noCut d hs us cv
  cutH-mt ops (m-inl _) () he hs us cv
  cutH-mt ops (m-inr _) () he hs us cv
  cutH-mt ops m-hidden () he hs us cv
  cutH-mt ops (m-app _ _ _) () he hs us cv
  cutH-mt ops (m-lam1 _) () he hs us cv
  cutH-mt ops (m-lamω _) () he hs us cv
  cutH-mt ops (m-lamωᶜ _) () he hs us cv
  cutH-mt ops (m-ct _) () he hs us cv
  cutH-mt ops (m-in _) () he hs us cv
  cutH-mt ops d@(m-condˡ _ _) re he hs us cv = noCut d hs us cv
  cutH-mt ops d@(m-condʳ _ _) re he hs us cv = noCut d hs us cv

  cutsH-mt : ∀ ops {es avs} → Mts ss es avs → rngL es ≡ true → heldL ops es ≡ true → ∀ hs us → CV ss hs us → CutsR hs us (TR.cuts ops es hs) avs
  cutsH-mt ops [] _ _ hs us cv = record { vs = [] ; cv = subst (CV ss hs) (sym (Data.List.Properties.++-identityʳ us)) cv ; mts = [] }
  cutsH-mt ops (_∷_ {e = e} d ds) re he hs us cv =
    let r₁ = cutH-mt ops d (∧₁ (rngE e) re) (∧₁ (heldE ops e) he) hs us cv
        r₂ = cutsH-mt ops ds (∧₂ (rngE e) re) (∧₂ (heldE ops e) he) (proj₂ (TR.cut ops e hs)) (us ++ CutR.vs r₁) (CutR.cv r₁)
    in record { vs = CutR.vs r₁ ++ CutsR.vs r₂
              ; cv = subst (CV ss _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutsR.cv r₂)
              ; mts = mt-mono (ext-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutR.mt r₁)
                      ∷ subst (λ l → Mts (Ext l) _ _) (Data.List.Properties.++-assoc us (CutR.vs r₁) (CutsR.vs r₂)) (CutsR.mts r₂) }

  -- ★★ the split the node function takes (the fewer held words of the two): the answer's expressions over the held
  -- symbols, the held words each a word's value
  split-mt : ∀ {avs} → Mts ss nodes avs → splitOK TR.const TR.early nodes ≡ true → CutsR [] [] TR.split avs
  split-mt {avs} ds sN = by (Data.List.Base.length (proj₂ (TR.cuts false nodes [])) Data.Nat.Base.<ᵇ Data.List.Base.length (proj₂ (TR.cuts true nodes [])))
    where
      by : ∀ t → CutsR [] [] (if t then TR.cuts false nodes [] else TR.cuts true nodes []) avs
      re = ∧₁ (rngL nodes) sN
      hN = ∧₂ (rngL nodes) sN
      by true  = cutsH-mt false ds re (∧₂ (heldL true nodes) hN) [] [] cv[]
      by false = cutsH-mt true ds re (∧₁ (heldL true nodes) hN) [] [] cv[]
